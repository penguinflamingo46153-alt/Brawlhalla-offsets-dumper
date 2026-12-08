#define WIN32_LEAN_AND_MEAN
#define NOMINMAX
#include <Windows.h>

#include <algorithm>
#include <atomic>
#include <cctype>
#include <cstdint>
#include <cstdio>
#include <cstdarg>
#include <cstring>
#include <cwchar>
#include <deque>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

// ============================================================================
//  Offsets dumper v2
//  ------------------------------------------------------------------
//  Instead of reading the live (lazy / GC-able) TraitsBindings cache, this
//  build extracts the raw AVM2 ABC bytecode that owns each PoolObject
//  (PoolObject -> ScriptBuffer -> data/length), parses it, and COMPUTES
//  every class field offset with the same deterministic slot-layout rules
//  the AVM itself uses:
//
//      [0x20 header][parent instance][u32 pool][atom pool][double pool]
//
//  Output: Offsets.json (written next to the DLL) with, for every class,
//  pretty-printed one member per line:
//    fields   -> name, type (exactly as written in ActionScript: Number,
//                uint, flash.display::BitmapData, Vector.<int>, ...),
//                kind, slot_id, offset, and - when the live TraitsBindings
//                cache exists - the runtime's own sst / bind / runtime_offset
//    function -> name, kind (method|getter|setter), trait_index (order of
//                the trait within the class's trait list - the same field
//                the Rust dumper's Trait::trait_index carries), and bind
//                when the live TraitsBindings cache exists
//
//  NOTE on trait_index vs the runtime binding id: method disp ids do NOT
//  exist in the ABC (the compiler writes 0 - avmplus skips it with
//  "disp id (never used)" and assigns ids at link time with its own
//  methodCount chain, see Traits::buildBindings), so a runtime `id` can
//  only come from the running game's TraitsBindings. trait_index is the
//  static equivalent the Rust source uses instead. The
//  counts.live_enrichment block still reports every stage of the live
//  read (lookup_miss / tb_fail / header_fail / quads / merged).
//
//  Filters (see the g_include* switches below): builtin flash.* classes,
//  classes with no declared fields, and timeline MovieClip subclass trees
//  (the huge a_* export junk whose only field is `var a:Array`) are all
//  rejected by default so the JSON contains the real game classes.
//
//  Types are the ABC declared types - no internal pool labels (u32/atom/
//  double) are printed anywhere in the JSON.
//
//  End key = stop + unload.
// ============================================================================

static HMODULE g_module = nullptr;
static std::atomic<bool> g_stop{ false };
static FILE* g_logFile = nullptr;

static std::uintptr_t g_airBase = 0;
static std::uintptr_t g_airEnd = 0;

// --- output filters ---------------------------------------------------------
// false = keep the dump clean (recommended); flip to true for full dumps.
static bool g_includeBuiltinClasses = false;  // flash.*, mx.*, adobe.*, Object...
static bool g_includeEmptyClasses = false;    // classes that declare no fields
static bool g_includeMovieClipDerived = false; // timeline MovieClip subclasses
                                               // (a_* classes with a lone
                                               // `var a:Array`) - rejected

static void Log(const char* fmt, ...)
{
    char buffer[4096]{};

    va_list args;
    va_start(args, fmt);
    _vsnprintf_s(buffer, sizeof(buffer), _TRUNCATE, fmt, args);
    va_end(args);

    std::fputs(buffer, stdout);
    std::fflush(stdout);

    if (g_logFile)
    {
        std::fputs(buffer, g_logFile);
        std::fflush(g_logFile);
    }
}

static bool ShouldStop()
{
    if (g_stop.load(std::memory_order_relaxed))
        return true;

    if (GetAsyncKeyState(VK_END) & 0x8000)
    {
        g_stop.store(true, std::memory_order_relaxed);
        return true;
    }

    return false;
}

static std::wstring GetModuleDir()
{
    wchar_t path[MAX_PATH]{};
    if (!g_module || !GetModuleFileNameW(g_module, path, MAX_PATH))
        return L"";

    wchar_t* slash1 = wcsrchr(path, L'\\');
    wchar_t* slash2 = wcsrchr(path, L'/');
    wchar_t* slash = slash1;
    if (!slash || (slash2 && slash2 > slash))
        slash = slash2;

    if (slash)
        *(slash + 1) = L'\0';
    else
        path[0] = L'\0';

    return path;
}

static void OpenConsoleAndLog()
{
    AllocConsole();

    FILE* consoleOut = nullptr;
    freopen_s(&consoleOut, "CONOUT$", "w", stdout);
    freopen_s(&consoleOut, "CONOUT$", "w", stderr);

    std::wstring path = GetModuleDir();
    if (path.empty())
    {
        fopen_s(&g_logFile, "avm_dump.txt", "w");
        return;
    }

    path += L"avm_dump.txt";
    _wfopen_s(&g_logFile, path.c_str(), L"w");
}

static std::string g_warningBuffer;   // warnings mirrored into Offsets.json
static int g_warningCount = 0;
static int g_warningDropped = 0;

// per-category warning counters (printed in the final log so a big
// warnings number can be decoded at a glance)
static unsigned g_warnDuplicate = 0;
static unsigned g_warnSizeMismatch = 0;
static unsigned g_warnParentUnknown = 0;
static unsigned g_warnOffsetMismatch = 0;
static unsigned g_warnParse = 0;

static void Warn(const char* fmt, ...)
{
    char buffer[1024]{};
    va_list args;
    va_start(args, fmt);
    _vsnprintf_s(buffer, sizeof(buffer), _TRUNCATE, fmt, args);
    va_end(args);

    ++g_warningCount;
    if (g_warningBuffer.size() < 128 * 1024)
    {
        g_warningBuffer += buffer;
        g_warningBuffer += "\n";
        Log("[warn] %s\n", buffer);
    }
    else
    {
        ++g_warningDropped;
    }
}

// ============================================================================
//  Memory helpers
// ============================================================================

template<typename T>
static bool ReadMemory(std::uintptr_t address, T& result)
{
    if (!address)
        return false;

    SIZE_T bytesRead = 0;
    return ReadProcessMemory(
        GetCurrentProcess(),
        reinterpret_cast<LPCVOID>(address),
        &result,
        sizeof(T),
        &bytesRead) && bytesRead == sizeof(T);
}

static bool LooksLikeUserPointer(std::uintptr_t address)
{
    return address >= 0x10000 && address < 0x0000800000000000ull;
}

static bool IsReadablePointer(std::uintptr_t address, std::size_t bytes = 1)
{
    if (!LooksLikeUserPointer(address) || bytes == 0)
        return false;

    MEMORY_BASIC_INFORMATION mbi{};
    if (!VirtualQuery(reinterpret_cast<LPCVOID>(address), &mbi, sizeof(mbi)))
        return false;

    if (mbi.State != MEM_COMMIT || (mbi.Protect & PAGE_GUARD) ||
        (mbi.Protect & PAGE_NOACCESS))
        return false;

    const auto regionBase = reinterpret_cast<std::uintptr_t>(mbi.BaseAddress);
    const auto regionEnd = regionBase + mbi.RegionSize;

    if (regionEnd < regionBase || address > regionEnd)
        return false;

    return bytes <= regionEnd - address;
}

static bool InitializeAirModuleRange(HMODULE air)
{
    const auto base = reinterpret_cast<std::uintptr_t>(air);

    IMAGE_DOS_HEADER dos{};
    if (!ReadMemory(base, dos) || dos.e_magic != IMAGE_DOS_SIGNATURE)
        return false;

    IMAGE_NT_HEADERS64 nt{};
    if (!ReadMemory(base + static_cast<std::uintptr_t>(dos.e_lfanew), nt) ||
        nt.Signature != IMAGE_NT_SIGNATURE)
        return false;

    g_airBase = base;
    g_airEnd = base + nt.OptionalHeader.SizeOfImage;
    return g_airEnd > g_airBase;
}

// ============================================================================
//  Runtime structure offsets (pool walk + live size fallback)
// ============================================================================

namespace EngineOff
{
    constexpr std::uintptr_t GCHeapSlotRva = 0x1218E08;
    constexpr std::uintptr_t GCHeapCollectors = 0xA688;
    constexpr std::uintptr_t GCToAvmCore = 0x870;

    constexpr std::uintptr_t CoreLivePools = 0x78;
    constexpr std::uintptr_t NodeNext = 0x38;
    constexpr std::uintptr_t NodeWeakPool = 0x40;
    constexpr std::uintptr_t WeakRefObject = 0x00;

    constexpr std::uintptr_t PoolCore = 0x08;
    constexpr std::uintptr_t PoolClasses = 0x140;
    constexpr std::uintptr_t PoolScripts = 0x150;
    constexpr std::uintptr_t PoolMethods = 0x160;
}

namespace AvmStringOff
{
    constexpr std::uintptr_t DependentOffset = 0x08;
    constexpr std::uintptr_t Data = 0x10;
    constexpr std::uintptr_t Master = 0x18;
    constexpr std::uintptr_t Metadata = 0x20;
}

namespace TraitsOff
{
    constexpr std::uintptr_t Core = 0x08;
    constexpr std::uintptr_t Base = 0x10;
    constexpr std::uintptr_t Pool = 0x78;
    constexpr std::uintptr_t ITraits = 0x80;
    constexpr std::uintptr_t Namespace = 0x88;
    constexpr std::uintptr_t Name = 0x90;

    // total instance size (Tamarin Traits::m_instanceSize on this AIR build)
    constexpr std::uintptr_t InstanceSize = 0xF8;
}

namespace NamespaceOff
{
    constexpr std::uintptr_t UriAndType = 0x18;
    constexpr std::uintptr_t TypeMask = 0x7;
}

// TraitsBindings (live runtime cache) - used only to enrich the ABC output
// with the runtime's own slotId / sst / bind / disp-id values.
namespace TraitsBindingsOff
{
    constexpr std::uintptr_t Owner = 0x10;
    constexpr std::uintptr_t Bindings = 0x20;
    constexpr std::uintptr_t SlotCount = 0x28;
    constexpr std::uintptr_t MethodCount = 0x2C;
    constexpr std::uintptr_t SlotInfo0 = 0x38;
    constexpr std::uintptr_t SlotStride = 0x10;
}

namespace MultinameHashtableOff
{
    constexpr std::uintptr_t Quads = 0x08;
    constexpr std::uintptr_t Size = 0x10;
    constexpr std::uintptr_t NumQuads = 0x14;

    constexpr std::uintptr_t QuadArray = 0x10;
    constexpr std::uintptr_t QuadStride = 0x20;
}

// ============================================================================
//  Live AVM string / namespace / traits name readers
// ============================================================================

static bool ResolveAvmString8Data(
    std::uintptr_t stringObject,
    std::uintptr_t& resolvedData,
    std::uint32_t depth = 0)
{
    resolvedData = 0;

    if (!stringObject || depth >= 8)
        return false;

    std::uint64_t offsetRaw = 0;
    std::uintptr_t directData = 0;
    std::uintptr_t master = 0;

    if (!ReadMemory(stringObject + AvmStringOff::DependentOffset, offsetRaw) ||
        !ReadMemory(stringObject + AvmStringOff::Data, directData) ||
        !ReadMemory(stringObject + AvmStringOff::Master, master))
        return false;

    if (directData && IsReadablePointer(directData))
    {
        resolvedData = directData;
        return true;
    }

    if (!IsReadablePointer(master))
        return false;

    std::uintptr_t masterData = 0;
    if (!ResolveAvmString8Data(master, masterData, depth + 1))
        return false;

    const auto offset = static_cast<std::uintptr_t>(
        static_cast<std::uint32_t>(offsetRaw & 0xFFFFFFFFull));

    const auto candidate = masterData + offset;
    if (candidate < masterData || !IsReadablePointer(candidate))
        return false;

    resolvedData = candidate;
    return true;
}

static bool ReadAvmString8(std::uintptr_t stringObject, std::string& output)
{
    output.clear();

    if (!stringObject)
        return false;

    std::uint64_t metadata = 0;
    if (!ReadMemory(stringObject + AvmStringOff::Metadata, metadata))
        return false;

    const auto length = static_cast<std::uint32_t>(metadata & 0xFFFFFFFFull);
    constexpr std::uint32_t kMaxStringLength = 1024 * 1024;

    if (length > kMaxStringLength)
        return false;

    if (!length)
        return true;

    std::uintptr_t data = 0;
    if (!ResolveAvmString8Data(stringObject, data) ||
        !IsReadablePointer(data, length))
        return false;

    std::vector<char> buffer(length);
    SIZE_T got = 0;

    if (!ReadProcessMemory(
        GetCurrentProcess(),
        reinterpret_cast<LPCVOID>(data),
        buffer.data(),
        length,
        &got) || got != length)
        return false;

    output.assign(buffer.begin(), buffer.end());
    return true;
}

enum class NamespaceType : std::uint32_t
{
    Public = 0,
    Protected = 1,
    PackageInternal = 2,
    Private = 3,
    Explicit = 4,
    StaticProtected = 5,
};

static bool ReadNamespace(
    std::uintptr_t namespaceObject,
    std::string& uri,
    NamespaceType* type = nullptr)
{
    uri.clear();

    if (!namespaceObject)
    {
        if (type)
            *type = NamespaceType::Public;
        return true;
    }

    std::uintptr_t tagged = 0;
    if (!ReadMemory(namespaceObject + NamespaceOff::UriAndType, tagged))
        return false;

    if (type)
        *type = static_cast<NamespaceType>(tagged & NamespaceOff::TypeMask);

    const auto uriString = tagged & ~NamespaceOff::TypeMask;
    if (!uriString)
        return true;

    return ReadAvmString8(uriString, uri);
}

static std::string QualifiedName(const std::string& ns, const std::string& name)
{
    return ns.empty() ? name : ns + "::" + name;
}

static bool ReadTraitsQualifiedName(std::uintptr_t traits, std::string& output)
{
    output.clear();

    std::uintptr_t nameObject = 0;
    std::uintptr_t nsObject = 0;

    if (!ReadMemory(traits + TraitsOff::Name, nameObject) || !nameObject ||
        !ReadMemory(traits + TraitsOff::Namespace, nsObject))
        return false;

    std::string name;
    std::string ns;

    if (!ReadAvmString8(nameObject, name))
        return false;

    if (!ReadNamespace(nsObject, ns))
        ns.clear();

    output = QualifiedName(ns, name);
    return true;
}

static bool IsAirCodeOrDataPointer(std::uintptr_t address)
{
    return g_airBase && g_airEnd && address >= g_airBase && address < g_airEnd;
}

static std::uintptr_t g_traitsBindingsVtable = 0;

static bool ValidateTraitsBindings(std::uintptr_t tb, std::uintptr_t ownerTraits)
{
    if (!IsReadablePointer(tb, 0x38))
        return false;

    std::uintptr_t cppVtable = 0;
    std::uintptr_t owner = 0;
    std::uintptr_t bindings = 0;
    std::uint32_t slotCount = 0;
    std::uint32_t methodCount = 0;

    if (!ReadMemory(tb + 0x00, cppVtable) ||
        !ReadMemory(tb + TraitsBindingsOff::Owner, owner) ||
        !ReadMemory(tb + TraitsBindingsOff::Bindings, bindings) ||
        !ReadMemory(tb + TraitsBindingsOff::SlotCount, slotCount) ||
        !ReadMemory(tb + TraitsBindingsOff::MethodCount, methodCount))
        return false;

    if (!IsAirCodeOrDataPointer(cppVtable) || owner != ownerTraits ||
        slotCount > 0x10000 || methodCount > 0x10000)
        return false;

    if (bindings && !IsReadablePointer(bindings))
        return false;

    if (g_traitsBindingsVtable && cppVtable != g_traitsBindingsVtable)
        return false;

    return true;
}

static bool ResolveCachedTraitsBindings(std::uintptr_t traits, std::uintptr_t& tb)
{
    tb = 0;

    std::uintptr_t cache = 0;
    if (!ReadMemory(traits + 0xC8, cache) || !cache)
        return false;

    if (ValidateTraitsBindings(cache, traits))
    {
        tb = cache;
    }
    else
    {
        std::uintptr_t object = 0;
        if (!ReadMemory(cache + EngineOff::WeakRefObject, object) ||
            !ValidateTraitsBindings(object, traits))
            return false;

        tb = object;
    }

    if (!g_traitsBindingsVtable)
        ReadMemory(tb + 0x00, g_traitsBindingsVtable);

    return true;
}

static bool ReadBindingTableHeader(
    std::uintptr_t tb,
    std::uintptr_t& quadContainer,
    std::uint32_t& size,
    std::uint32_t& numQuads)
{
    quadContainer = 0;
    size = 0;
    numQuads = 0;

    std::uintptr_t hashtable = 0;
    if (!ReadMemory(tb + TraitsBindingsOff::Bindings, hashtable) ||
        !IsReadablePointer(hashtable))
        return false;

    if (!ReadMemory(hashtable + MultinameHashtableOff::Quads, quadContainer) ||
        !ReadMemory(hashtable + MultinameHashtableOff::Size, size) ||
        !ReadMemory(hashtable + MultinameHashtableOff::NumQuads, numQuads))
        return false;

    return IsReadablePointer(quadContainer) &&
        numQuads > 0 && numQuads <= 0x40000 && size <= numQuads;
}

// ============================================================================
//  GC list walking (collect pools + live instance sizes as ABC fallback)
// ============================================================================

struct BasicListView
{
    std::uint32_t count;
    std::uint32_t capacity;
    std::uintptr_t items;
    std::uint32_t iteratorCount;
    bool holes;
    std::uint8_t padding[3];
    std::uint32_t cursor;
};
static_assert(sizeof(BasicListView) == 0x20);

static bool GetGCListInfo(
    std::uintptr_t pool,
    std::uintptr_t listOffset,
    std::uint32_t& count,
    std::uintptr_t& entries)
{
    count = 0;
    entries = 0;

    const auto list = pool + listOffset;

    std::uintptr_t data = 0;
    if (!ReadMemory(list + 0x00, data) ||
        !ReadMemory(list + 0x08, count))
        return false;

    if (count > 1'000'000)
        return false;

    if (!data)
        return count == 0;

    entries = data + 0x10;
    return IsReadablePointer(entries);
}

static std::vector<std::uintptr_t> g_pools;
static std::unordered_map<std::string, std::uint64_t> g_liveSizes;
static std::unordered_map<std::string, std::uintptr_t> g_traitsByQname;
static std::unordered_set<std::uintptr_t> g_seenTraits;
static std::uint32_t g_liveClassCount = 0;
static std::uint32_t g_liveSizeRejected = 0;

// Live TraitsBindings values per class/member (runtime truth: the old
// dumper's slotId / sst / bind / id numbers).
struct LiveField
{
    bool ok = false;
    std::uint32_t slotId = 0;
    std::uint32_t sst = 0;
    std::uint64_t bind = 0;
    std::uint64_t runtimeOffset = 0;
};

struct LiveFunc
{
    bool ok = false;
    std::uint64_t bind = 0;
};

static std::unordered_map<std::string,
    std::unordered_map<std::string, LiveField>> g_liveFields;
static std::unordered_map<std::string,
    std::unordered_map<std::string, LiveFunc>> g_liveFuncs;
static std::uint32_t g_liveMemberClasses = 0;

// class-traits side of the live walk (tb fallback when the instance-traits
// cache is absent) + enrichment stage counters: they pin-point exactly where
// the live path stops (lookup / tb resolve / header / merge).
static std::unordered_map<std::string, std::uintptr_t> g_classTraitsByQname;
static std::uint32_t g_enrLookupMiss = 0;
static std::uint32_t g_enrTbFail = 0;
static std::uint32_t g_enrHeaderFail = 0;
static std::uint32_t g_enrQuadsRead = 0;
static std::uint32_t g_enrFieldsFound = 0;
static std::uint32_t g_enrFuncsFound = 0;
static std::uint32_t g_enrFieldsMerged = 0;
static std::uint32_t g_enrFuncsMerged = 0;

// Read one class's runtime binding table: for var/const bindings grab the
// packed slot-info (slotId + sst + byte offset), for method/getter/setter
// bindings grab the raw binding word ((id << 3) | kind, exactly like the
// dumper). Called only for classes that survive the output filters
// (cheap: hundreds, not hundreds of thousands).
static void CollectLiveMembers(std::uintptr_t traits,
    std::uintptr_t classTraits, const std::string& qname)
{
    std::uintptr_t tb = 0;
    if (!ResolveCachedTraitsBindings(traits, tb) &&
        !(classTraits && classTraits != traits &&
          ResolveCachedTraitsBindings(classTraits, tb)))
    {
        ++g_enrTbFail;
        if (g_enrTbFail <= 3)
            Log("[!] enrichment: TraitsBindings resolve failed for '%s' "
                "(traits=%p classTraits=%p)\n",
                qname.c_str(),
                reinterpret_cast<void*>(traits),
                reinterpret_cast<void*>(classTraits));
        return;
    }

    std::uintptr_t quadContainer = 0;
    std::uint32_t size = 0;
    std::uint32_t numQuads = 0;
    if (!ReadBindingTableHeader(tb, quadContainer, size, numQuads))
    {
        ++g_enrHeaderFail;
        if (g_enrHeaderFail <= 3)
            Log("[!] enrichment: binding table header rejected for '%s'\n",
                qname.c_str());
        return;
    }
    g_enrQuadsRead += numQuads;

    auto& fields = g_liveFields[qname];
    auto& funcs = g_liveFuncs[qname];
    const auto quads = quadContainer + MultinameHashtableOff::QuadArray;

    for (std::uint32_t i = 0; i < numQuads; ++i)
    {
        if (ShouldStop())
            return;

        const auto e = quads +
            static_cast<std::uintptr_t>(i) * MultinameHashtableOff::QuadStride;

        std::uintptr_t nameObject = 0;
        std::uintptr_t bindingRaw = 0;

        if (!ReadMemory(e + 0x00, nameObject) || !nameObject)
            continue;
        if (!ReadMemory(e + 0x10, bindingRaw) || !bindingRaw)
            continue;

        std::string name;
        if (!ReadAvmString8(nameObject, name) || name.empty())
            continue;

        const unsigned kind = static_cast<unsigned>(bindingRaw & 7);
        const auto id = static_cast<std::uint32_t>(bindingRaw >> 3);

        if (kind == 2 || kind == 3)   // var / const
        {
            const auto slotInfo = tb + TraitsBindingsOff::SlotInfo0 +
                static_cast<std::uintptr_t>(id) * TraitsBindingsOff::SlotStride;

            std::uint64_t offsetAndSst = 0;
            if (!ReadMemory(slotInfo + 0x08, offsetAndSst))
                continue;

            LiveField f;
            f.ok = true;
            f.slotId = id;
            f.sst = static_cast<std::uint32_t>(offsetAndSst & 0xF);
            f.runtimeOffset = (offsetAndSst >> 4) * 4;
            f.bind = bindingRaw;
            fields[name] = f;
            ++g_enrFieldsFound;
        }
        else if (kind == 1 || kind == 5 || kind == 6 || kind == 7)
        {
            LiveFunc fn;
            fn.ok = true;
            fn.bind = bindingRaw;
            funcs[name] = fn;
            ++g_enrFuncsFound;
        }
    }

    if (!fields.empty() || !funcs.empty())
        ++g_liveMemberClasses;
}

static bool SanityInstanceSize(std::uint64_t s)
{
    return s >= 0x20 && s <= 0x40000 && (s & 7) == 0;
}

// Quietly record every class qname + its live instance size (fallback for
// parent sizes that the ABC chain cannot provide, and for cross-checking
// the computed layouts).
static void CollectPoolLive(std::uintptr_t core, std::uintptr_t pool)
{
    std::uintptr_t poolCore = 0;
    if (!ReadMemory(pool + EngineOff::PoolCore, poolCore) || poolCore != core)
        return;

    std::uint32_t classCount = 0;
    std::uint32_t scriptCount = 0;
    std::uint32_t methodCount = 0;
    std::uintptr_t classEntries = 0;
    std::uintptr_t scriptEntries = 0;
    std::uintptr_t methodEntries = 0;

    if (!GetGCListInfo(pool, EngineOff::PoolClasses, classCount, classEntries) ||
        !GetGCListInfo(pool, EngineOff::PoolScripts, scriptCount, scriptEntries) ||
        !GetGCListInfo(pool, EngineOff::PoolMethods, methodCount, methodEntries))
        return;

    for (std::uint32_t i = 0; i < classCount; ++i)
    {
        if (ShouldStop())
            return;

        std::uintptr_t classTraits = 0;
        if (!ReadMemory(classEntries +
            static_cast<std::uintptr_t>(i) * sizeof(std::uintptr_t),
            classTraits) || !classTraits)
            continue;

        std::uintptr_t instanceTraits = 0;
        if (!ReadMemory(classTraits + TraitsOff::ITraits, instanceTraits) ||
            !instanceTraits)
            continue;

        if (!g_seenTraits.insert(instanceTraits).second)
            continue;

        std::string qname;
        if (!ReadTraitsQualifiedName(instanceTraits, qname) || qname.empty())
            continue;

        ++g_liveClassCount;

        g_traitsByQname.emplace(qname, instanceTraits);
        g_classTraitsByQname.emplace(qname, classTraits);

        // instance size: u32 at +0xF8 on this AIR build (the dumper reads
        // it as u32 too - an 8-byte read pulls in the neighbouring field
        // and fails the sanity check for every class)
        std::uint32_t size32 = 0;
        if (!ReadMemory(instanceTraits + TraitsOff::InstanceSize, size32) ||
            !SanityInstanceSize(size32))
        {
            std::uint32_t alt = 0;
            if (ReadMemory(classTraits + TraitsOff::InstanceSize, alt) &&
                SanityInstanceSize(alt))
            {
                size32 = alt;
            }
            else
            {
                ++g_liveSizeRejected;
                continue;
            }
        }

        g_liveSizes.emplace(std::move(qname),
            static_cast<std::uint64_t>(size32));
    }
}

static void WalkCore(std::uintptr_t core)
{
    std::uintptr_t node = 0;
    if (!ReadMemory(core + EngineOff::CoreLivePools, node))
        return;

    std::unordered_set<std::uintptr_t> seenNodes;
    std::unordered_set<std::uintptr_t> seenPools;

    while (node && seenNodes.insert(node).second)
    {
        if (ShouldStop() || seenNodes.size() > 100000)
            break;

        std::uintptr_t next = 0;
        std::uintptr_t weak = 0;
        std::uintptr_t pool = 0;

        if (!ReadMemory(node + EngineOff::NodeNext, next))
            break;

        if (ReadMemory(node + EngineOff::NodeWeakPool, weak) && weak &&
            ReadMemory(weak + EngineOff::WeakRefObject, pool) && pool &&
            seenPools.insert(pool).second)
        {
            g_pools.push_back(pool);
            CollectPoolLive(core, pool);
        }

        node = next;
    }
}

static void DumpAllCores(std::uintptr_t heap)
{
    BasicListView collectors{};
    if (!ReadMemory(heap + EngineOff::GCHeapCollectors, collectors))
    {
        Log("[!] Failed to read GCHeap collectors\n");
        return;
    }

    if (collectors.count > collectors.capacity ||
        collectors.capacity > 0x10000 ||
        (!collectors.items && collectors.count))
    {
        Log("[!] Invalid collectors list: count=%u capacity=%u items=%p\n",
            collectors.count, collectors.capacity,
            reinterpret_cast<void*>(collectors.items));
        return;
    }

    const std::uint32_t limit = collectors.holes
        ? collectors.capacity
        : collectors.count;

    std::unordered_set<std::uintptr_t> seenCores;

    for (std::uint32_t i = 0; i < limit; ++i)
    {
        if (ShouldStop())
            return;

        std::uintptr_t gc = 0;
        if (!ReadMemory(collectors.items +
            static_cast<std::uintptr_t>(i) * sizeof(std::uintptr_t), gc) || !gc)
            continue;

        std::uintptr_t core = 0;
        if (!ReadMemory(gc + EngineOff::GCToAvmCore, core) || !core)
            continue;

        if (seenCores.insert(core).second)
            WalkCore(core);
    }
}

// ============================================================================
//  ABC extraction from PoolObject -> ScriptBuffer
// ============================================================================

// Field offsets inside PoolObject / ScriptBuffer for THIS AIR build family.
// Every candidate is fully self-validated below (pointer + abcStart==data+4
// + ABC header), so a wrong guess can never produce a bogus file.
static bool TryExtractAt(
    std::uintptr_t pool,
    std::uintptr_t codeFieldOffset,
    std::vector<unsigned char>& out)
{
    std::uintptr_t code = 0;
    if (!ReadMemory(pool + codeFieldOffset, code))
        return false;
    if (!IsReadablePointer(code, 0x18))
        return false;

    std::uintptr_t abcStart = 0;
    if (!ReadMemory(pool + codeFieldOffset + 8, abcStart))
        return false;

    std::uintptr_t data = 0;
    std::uintptr_t length = 0;
    if (!ReadMemory(code + 0x08, data))
        return false;
    if (!ReadMemory(code + 0x10, length))
        return false;

    if (!LooksLikeUserPointer(data))
        return false;
    if (length < 16 || length > (256ull << 20))   // 16 bytes .. 256 MB
        return false;
    if (abcStart != data + 4)
        return false;

    unsigned char header[4]{};
    SIZE_T got = 0;
    if (!ReadProcessMemory(GetCurrentProcess(), reinterpret_cast<LPCVOID>(data),
        header, 4, &got) || got != 4)
        return false;

    // ABC major=46, minor<=16 (little endian).
    // Runtime-extracted buffers are typically 16/46 (0x10 00 2E 00) but some
    // compilers emit 0/46 (0x00 00 2E 00) - accept both.
    if (header[1] != 0x00 || header[2] != 0x2E || header[3] != 0x00 ||
        header[0] > 0x10)
        return false;

    const size_t total = static_cast<size_t>(length);
    out.resize(total);

    size_t pos = 0;
    while (pos < total)
    {
        if (ShouldStop())
            return false;

        const size_t chunk = (std::min)(total - pos, size_t(0x100000));
        SIZE_T gotChunk = 0;
        if (!ReadProcessMemory(
            GetCurrentProcess(),
            reinterpret_cast<LPCVOID>(data + pos),
            out.data() + pos,
            chunk,
            &gotChunk) || gotChunk != chunk)
        {
            return false;
        }
        pos += chunk;
    }

    return true;
}

static bool ExtractPoolAbc(
    std::uintptr_t pool,
    std::vector<unsigned char>& out,
    std::uintptr_t& codeFieldUsed)
{
    out.clear();
    codeFieldUsed = 0;

    // PoolObject layout can shift between AIR builds: scan a bounded window
    // of candidate ScriptBuffer field offsets. The triple validation above
    // makes false positives practically impossible.
    for (std::uintptr_t off = 0xF0; off <= 0x170; off += 8)
    {
        if (ShouldStop())
            return false;

        std::vector<unsigned char> tmp;
        if (TryExtractAt(pool, off, tmp))
        {
            out.swap(tmp);
            codeFieldUsed = off;
            return true;
        }
    }

    return false;
}

// ============================================================================
//  AVM2 ABC parser  (format verified against the official avmplus
//  abcFormat-46-16 spec + the validated brawlhalla-dumper parser)
// ============================================================================

struct AbcTrait
{
    std::uint8_t kind = 0;     // 0 slot,1 method,2 getter,3 setter,4 class,5 function,6 const
    std::uint8_t attrs = 0;
    std::uint32_t name = 0;
    std::uint32_t slotId = 0;
    std::uint32_t typeIdx = 0;
    std::uint32_t dispId = 0;
    std::uint32_t methodIdx = 0;
    std::uint32_t classIdx = 0;
};

struct AbcInstance
{
    std::uint32_t name = 0;
    std::uint32_t superName = 0;
    std::uint8_t flags = 0;
    std::uint32_t iinit = 0;
    std::vector<std::uint32_t> interfaces;
    std::vector<AbcTrait> traits;
};

struct AbcClass
{
    std::uint32_t cinit = 0;
    std::vector<AbcTrait> traits;
};

struct AbcMn
{
    std::uint8_t kind = 0;
    std::uint32_t a = 0;
    std::uint32_t b = 0;
    std::vector<std::uint32_t> params;
};

struct AbcNs
{
    std::uint8_t kind = 0;
    std::uint32_t nameIdx = 0;
};

struct AbcFile
{
    std::vector<std::string> strings;
    std::vector<AbcNs> namespaces;
    std::vector<std::vector<std::uint32_t>> nsSets;
    std::vector<AbcMn> multinames;
    std::vector<AbcInstance> instances;
    std::vector<AbcClass> classes;
    size_t bytesRead = 0;
};

struct AbcReader
{
    const unsigned char* d;
    size_t n;
    size_t i;
    bool ok;
    std::string err;

    AbcReader(const unsigned char* data, size_t len)
        : d(data), n(len), i(0), ok(true) {}

    bool fail(const char* what)
    {
        if (ok)
        {
            char b[160];
            snprintf(b, sizeof(b), "%s at 0x%zX", what, i);
            err = b;
            ok = false;
        }
        return false;
    }

    bool u30(std::uint32_t& v)
    {
        if (!ok)
            return false;
        v = 0;
        for (int b = 0; b < 5; ++b)
        {
            if (i >= n)
                return fail("eof-u30");
            const unsigned char c = d[i++];
            if (b == 4)
            {
                // 30-bit value; tolerate AIR-style junk in the high nibble
                v |= static_cast<std::uint32_t>(c & 0x0F) << 28;
                return true;
            }
            v |= static_cast<std::uint32_t>(c & 0x7F) << (b * 7);
            if ((c & 0x80) == 0)
                return true;
        }
        return true;
    }

    bool u8v(std::uint8_t& v)
    {
        if (!ok)
            return false;
        if (i >= n)
            return fail("eof-u8");
        v = d[i++];
        return true;
    }

    bool u16v(std::uint16_t& v)
    {
        if (!ok)
            return false;
        if (i + 2 > n)
            return fail("eof-u16");
        v = static_cast<std::uint16_t>(d[i] | (d[i + 1] << 8));
        i += 2;
        return true;
    }

    bool skip(size_t k)
    {
        if (!ok)
            return false;
        if (k > n - i)
            return fail("eof-skip");
        i += k;
        return true;
    }
};

// The default-value tail of slot/const traits: vindex (u30) then, only when
// nonzero, value_kind (u8).
static bool ReadSlotDefaultValue(AbcReader& r)
{
    std::uint32_t vindex = 0;
    if (!r.u30(vindex))
        return false;
    if (vindex)
    {
        std::uint8_t vkind = 0;
        if (!r.u8v(vkind))
            return false;
    }
    return true;
}

static bool ParseTraits(
    AbcReader& r,
    std::uint32_t count,
    std::vector<AbcTrait>& out)
{
    if (count > 65536)
        return r.fail("too-many-traits");

    out.reserve(out.size() + count);

    for (std::uint32_t t = 0; t < count; ++t)
    {
        AbcTrait tr;

        if (!r.u30(tr.name))
            return false;

        std::uint8_t kindByte = 0;
        if (!r.u8v(kindByte))
            return false;

        tr.kind = kindByte & 0x0F;
        tr.attrs = kindByte >> 4;

        switch (tr.kind)
        {
        case 0:  // slot
        case 6:  // const
            if (!r.u30(tr.slotId) || !r.u30(tr.typeIdx) ||
                !ReadSlotDefaultValue(r))
                return false;
            break;
        case 1:  // method
        case 2:  // getter
        case 3:  // setter
            if (!r.u30(tr.dispId) || !r.u30(tr.methodIdx))
                return false;
            break;
        case 4:  // class
            if (!r.u30(tr.slotId) || !r.u30(tr.classIdx))
                return false;
            break;
        case 5:  // function
            if (!r.u30(tr.slotId) || !r.u30(tr.methodIdx))
                return false;
            break;
        default:
            return r.fail("bad-trait-kind");
        }

        if (tr.attrs & 0x4)
        {
            std::uint32_t metaCount = 0;
            if (!r.u30(metaCount))
                return false;
            if (metaCount > 4096)
                return r.fail("too-many-trait-metadata");
            for (std::uint32_t m = 0; m < metaCount; ++m)
            {
                std::uint32_t tmp = 0;
                if (!r.u30(tmp))
                    return false;
            }
        }

        out.push_back(tr);
    }

    return true;
}

// (ReadSlotDefaultValue is defined above ParseTraits)

static bool ParseAbc(const std::vector<unsigned char>& buf, AbcFile& out, std::string& err)
{
    AbcReader r(buf.data(), buf.size());

    std::uint16_t minor = 0, major = 0;
    if (!r.u16v(minor) || !r.u16v(major))
    {
        err = r.err;
        return false;
    }
    if (major != 46)
    {
        char b[96];
        snprintf(b, sizeof(b), "unsupported abc version %u/%u", major, minor);
        err = b;
        return false;
    }

    // ---- constant pools (count includes reserved index 0) ----------------
    std::uint32_t cnt = 0;

    // int pool: variable-length s32
    if (!r.u30(cnt)) { err = r.err; return false; }
    if (cnt > (1u << 22)) { err = "int-pool-too-big"; return false; }
    for (std::uint32_t k = 1; k < cnt; ++k)
    {
        std::uint32_t tmp = 0;
        if (!r.u30(tmp)) { err = r.err; return false; }
    }

    // uint pool: variable-length u32
    if (!r.u30(cnt)) { err = r.err; return false; }
    if (cnt > (1u << 22)) { err = "uint-pool-too-big"; return false; }
    for (std::uint32_t k = 1; k < cnt; ++k)
    {
        std::uint32_t tmp = 0;
        if (!r.u30(tmp)) { err = r.err; return false; }
    }

    // double pool: 8 raw little-endian bytes each
    if (!r.u30(cnt)) { err = r.err; return false; }
    if (cnt > (1u << 22)) { err = "double-pool-too-big"; return false; }
    if (!r.skip(static_cast<size_t>(cnt > 0 ? cnt - 1 : 0) * 8))
    {
        err = r.err;
        return false;
    }

    // string pool
    if (!r.u30(cnt)) { err = r.err; return false; }
    if (cnt > (1u << 22)) { err = "string-pool-too-big"; return false; }
    out.strings.reserve(cnt);
    out.strings.emplace_back("");   // index 0 = empty
    for (std::uint32_t k = 1; k < cnt; ++k)
    {
        std::uint32_t len = 0;
        if (!r.u30(len)) { err = r.err; return false; }
        if (len > r.n - r.i) { err = "eof-string"; return false; }
        out.strings.emplace_back(
            reinterpret_cast<const char*>(r.d + r.i), len);
        r.i += len;
    }

    // namespace pool
    if (!r.u30(cnt)) { err = r.err; return false; }
    if (cnt > (1u << 22)) { err = "ns-pool-too-big"; return false; }
    out.namespaces.reserve(cnt);
    out.namespaces.push_back(AbcNs{ 0, 0 });   // index 0
    for (std::uint32_t k = 1; k < cnt; ++k)
    {
        AbcNs ns;
        if (!r.u8v(ns.kind) || !r.u30(ns.nameIdx)) { err = r.err; return false; }
        if (ns.nameIdx >= out.strings.size()) { err = "ns-string-index"; return false; }
        out.namespaces.push_back(ns);
    }

    // namespace-set pool
    if (!r.u30(cnt)) { err = r.err; return false; }
    if (cnt > (1u << 22)) { err = "nsset-pool-too-big"; return false; }
    out.nsSets.reserve(cnt);
    out.nsSets.push_back({});   // index 0
    for (std::uint32_t k = 1; k < cnt; ++k)
    {
        std::uint32_t memberCount = 0;
        if (!r.u30(memberCount)) { err = r.err; return false; }
        if (memberCount > 4096) { err = "nsset-too-big"; return false; }
        std::vector<std::uint32_t> set;
        set.reserve(memberCount);
        for (std::uint32_t m = 0; m < memberCount; ++m)
        {
            std::uint32_t idx = 0;
            if (!r.u30(idx)) { err = r.err; return false; }
            if (idx >= out.namespaces.size()) { err = "nsset-ns-index"; return false; }
            set.push_back(idx);
        }
        out.nsSets.push_back(std::move(set));
    }

    // multiname pool
    if (!r.u30(cnt)) { err = r.err; return false; }
    if (cnt > (1u << 22)) { err = "mn-pool-too-big"; return false; }
    out.multinames.reserve(cnt);
    out.multinames.push_back(AbcMn{});   // index 0 = Any "*"
    for (std::uint32_t k = 1; k < cnt; ++k)
    {
        AbcMn mn;
        if (!r.u8v(mn.kind)) { err = r.err; return false; }

        switch (mn.kind)
        {
        case 0x07: case 0x0D:   // QName / QNameA
            if (!r.u30(mn.a) || !r.u30(mn.b)) { err = r.err; return false; }
            break;
        case 0x0F: case 0x10:   // RTQName / RTQNameA
            if (!r.u30(mn.a)) { err = r.err; return false; }
            break;
        case 0x11: case 0x12:   // RTQNameL / RTQNameLA (no payload)
            break;
        case 0x09: case 0x0E:   // Multiname / MultinameA
            if (!r.u30(mn.a) || !r.u30(mn.b)) { err = r.err; return false; }
            break;
        case 0x1B: case 0x1C:   // MultinameL / MultinameLA
            if (!r.u30(mn.a)) { err = r.err; return false; }
            break;
        case 0x1D:              // TypeName
        {
            std::uint32_t paramCount = 0;
            if (!r.u30(mn.a) || !r.u30(paramCount)) { err = r.err; return false; }
            if (paramCount > 1024) { err = "typename-params-too-big"; return false; }
            mn.params.reserve(paramCount);
            for (std::uint32_t p = 0; p < paramCount; ++p)
            {
                std::uint32_t tmp = 0;
                if (!r.u30(tmp)) { err = r.err; return false; }
                mn.params.push_back(tmp);
            }
            break;
        }
        default:
        {
            char b[96];
            snprintf(b, sizeof(b), "unknown multiname kind 0x%02X", mn.kind);
            err = b;
            return false;
        }
        }

        out.multinames.push_back(std::move(mn));
    }

    // ---- method infos (skipped structurally) -----------------------------
    if (!r.u30(cnt)) { err = r.err; return false; }
    if (cnt > (1u << 22)) { err = "method-count-too-big"; return false; }
    const std::uint32_t methodCount = cnt;
    for (std::uint32_t m = 0; m < methodCount; ++m)
    {
        std::uint32_t paramCount = 0, ret = 0, nameIdx = 0;
        if (!r.u30(paramCount) || !r.u30(ret)) { err = r.err; return false; }
        if (paramCount > 1024) { err = "method-params-too-big"; return false; }
        for (std::uint32_t p = 0; p < paramCount; ++p)
        {
            std::uint32_t tmp = 0;
            if (!r.u30(tmp)) { err = r.err; return false; }
        }
        if (!r.u30(nameIdx)) { err = r.err; return false; }

        std::uint8_t flags = 0;
        if (!r.u8v(flags)) { err = r.err; return false; }

        if (flags & 0x08)   // HAS_OPTIONAL
        {
            std::uint32_t optCount = 0;
            if (!r.u30(optCount)) { err = r.err; return false; }
            if (optCount > 1024) { err = "method-optional-too-big"; return false; }
            for (std::uint32_t o = 0; o < optCount; ++o)
            {
                std::uint32_t valueIndex = 0;
                std::uint8_t valueKind = 0;
                if (!r.u30(valueIndex) || !r.u8v(valueKind)) { err = r.err; return false; }
            }
        }
        if (flags & 0x80)   // HAS_PARAM_NAMES
        {
            for (std::uint32_t p = 0; p < paramCount; ++p)
            {
                std::uint32_t tmp = 0;
                if (!r.u30(tmp)) { err = r.err; return false; }
            }
        }
    }

    // ---- metadata (skipped structurally; items are interleaved k/v) ------
    if (!r.u30(cnt)) { err = r.err; return false; }
    if (cnt > (1u << 20)) { err = "metadata-count-too-big"; return false; }
    for (std::uint32_t md = 0; md < cnt; ++md)
    {
        std::uint32_t nameIdx = 0, itemCount = 0;
        if (!r.u30(nameIdx) || !r.u30(itemCount)) { err = r.err; return false; }
        if (itemCount > 4096) { err = "metadata-items-too-big"; return false; }
        for (std::uint32_t it = 0; it < itemCount; ++it)
        {
            std::uint32_t key = 0, value = 0;
            if (!r.u30(key) || !r.u30(value)) { err = r.err; return false; }
        }
    }

    // ---- instances + classes ---------------------------------------------
    if (!r.u30(cnt)) { err = r.err; return false; }
    if (cnt > (1u << 20)) { err = "class-count-too-big"; return false; }
    const std::uint32_t classCount = cnt;

    out.instances.reserve(classCount);
    for (std::uint32_t c = 0; c < classCount; ++c)
    {
        AbcInstance inst;
        std::uint8_t flags = 0;
        if (!r.u30(inst.name) || !r.u30(inst.superName) || !r.u8v(flags))
        {
            err = r.err;
            return false;
        }
        inst.flags = flags;

        if (flags & 0x08)   // CLASS_PROTECTED_NS
        {
            std::uint32_t prot = 0;
            if (!r.u30(prot)) { err = r.err; return false; }
        }

        std::uint32_t ifaceCount = 0;
        if (!r.u30(ifaceCount)) { err = r.err; return false; }
        if (ifaceCount > 1024) { err = "iface-count-too-big"; return false; }
        inst.interfaces.reserve(ifaceCount);
        for (std::uint32_t t = 0; t < ifaceCount; ++t)
        {
            std::uint32_t tmp = 0;
            if (!r.u30(tmp)) { err = r.err; return false; }
            inst.interfaces.push_back(tmp);
        }

        if (!r.u30(inst.iinit)) { err = r.err; return false; }
        if (inst.iinit >= methodCount && methodCount > 0)
        {
            err = "iinit-out-of-range";
            return false;
        }

        std::uint32_t traitCount = 0;
        if (!r.u30(traitCount)) { err = r.err; return false; }
        if (!ParseTraits(r, traitCount, inst.traits))
        {
            err = r.err;
            return false;
        }

        out.instances.push_back(std::move(inst));
    }

    // ClassInfo[class_count] follows directly - the format has NO second
    // count here (class_count was read once before the instances).
    out.classes.reserve(classCount);
    for (std::uint32_t c = 0; c < classCount; ++c)
    {
        AbcClass cls;
        if (!r.u30(cls.cinit)) { err = r.err; return false; }
        if (cls.cinit >= methodCount && methodCount > 0)
        {
            err = "cinit-out-of-range";
            return false;
        }

        std::uint32_t traitCount = 0;
        if (!r.u30(traitCount)) { err = r.err; return false; }
        if (!ParseTraits(r, traitCount, cls.traits))
        {
            err = r.err;
            return false;
        }

        out.classes.push_back(std::move(cls));
    }

    // ---- scripts (init + traits) ------------------------------------------
    if (!r.u30(cnt)) { err = r.err; return false; }
    if (cnt > (1u << 16)) { err = "script-count-too-big"; return false; }
    for (std::uint32_t s = 0; s < cnt; ++s)
    {
        std::uint32_t init = 0, traitCount = 0;
        if (!r.u30(init) || !r.u30(traitCount)) { err = r.err; return false; }
        std::vector<AbcTrait> scratch;
        if (!ParseTraits(r, traitCount, scratch))
        {
            err = r.err;
            return false;
        }
    }

    // ---- method bodies (skipped structurally) ------------------------------
    if (!r.u30(cnt)) { err = r.err; return false; }
    if (cnt > (1u << 22)) { err = "body-count-too-big"; return false; }
    for (std::uint32_t b = 0; b < cnt; ++b)
    {
        std::uint32_t method = 0, maxStack = 0, maxRegs = 0;
        std::uint32_t scopeDepth = 0, maxScope = 0, codeLen = 0;
        if (!r.u30(method) || !r.u30(maxStack) || !r.u30(maxRegs) ||
            !r.u30(scopeDepth) || !r.u30(maxScope) || !r.u30(codeLen))
        {
            err = r.err;
            return false;
        }
        if (codeLen > (16u << 20)) { err = "code-too-big"; return false; }
        if (!r.skip(codeLen)) { err = r.err; return false; }

        std::uint32_t excCount = 0;
        if (!r.u30(excCount)) { err = r.err; return false; }
        if (excCount > 65536) { err = "exceptions-too-big"; return false; }
        for (std::uint32_t e = 0; e < excCount; ++e)
        {
            std::uint32_t tmp = 0;
            for (int f = 0; f < 5; ++f)
            {
                if (!r.u30(tmp)) { err = r.err; return false; }
            }
        }

        std::uint32_t traitCount = 0;
        if (!r.u30(traitCount)) { err = r.err; return false; }
        std::vector<AbcTrait> scratch;
        if (!ParseTraits(r, traitCount, scratch))
        {
            err = r.err;
            return false;
        }
    }

    if (!r.ok)
    {
        err = r.err;
        return false;
    }

    out.bytesRead = r.i;

    if (r.i != r.n)
    {
        char b[128];
        snprintf(b, sizeof(b), "trailing-bytes:%zu", r.n - r.i);
        // not fatal - some paddings exist; surface as warning text
        err = std::string("warn:") + b;
        return true;
    }

    return true;
}

// ============================================================================
//  Name resolution (canonical AS3-style rendering)
// ============================================================================

static std::string AbcNsName(const AbcFile& f, std::uint32_t idx)
{
    if (idx == 0 || idx >= f.namespaces.size())
        return "";

    const AbcNs& ns = f.namespaces[idx];
    const std::string base =
        (ns.nameIdx < f.strings.size()) ? f.strings[ns.nameIdx] : "";

    switch (ns.kind)
    {
    case 0x08:  // Namespace
    case 0x05:  // PrivateNamespace
    case 0x16:  // PackageNamespace
    case 0x17:  // PackageInternalNamespace
    case 0x19:  // ExplicitNamespace
        return base;
    case 0x18:  // ProtectedNamespace
    case 0x1A:  // StaticProtectedNamespace
        return base.empty() ? "protected" : ("protected::" + base);
    default:
        return base;
    }
}

static std::string AbcNsSetName(const AbcFile& f, std::uint32_t idx)
{
    if (idx == 0 || idx >= f.nsSets.size())
        return "";

    const auto& set = f.nsSets[idx];
    std::string out;
    for (size_t k = 0; k < set.size(); ++k)
    {
        if (k)
            out += "|";
        out += AbcNsName(f, set[k]);
    }
    return out;
}

static std::string AbcMnName(const AbcFile& f, std::uint32_t idx, int depth = 0)
{
    if (idx == 0)
        return "*";

    if (idx >= f.multinames.size() || depth > 8)
    {
        char b[64];
        snprintf(b, sizeof(b), "<unresolved-multiname:%u>", idx);
        return b;
    }

    const AbcMn& mn = f.multinames[idx];

    switch (mn.kind)
    {
    case 0x07: case 0x0D:   // QName / QNameA
    {
        const std::string ns = AbcNsName(f, mn.a);
        const std::string name =
            (mn.b < f.strings.size()) ? f.strings[mn.b] : "";
        return ns.empty() ? name : (ns + "::" + name);
    }
    case 0x0F: case 0x10:   // RTQName / RTQNameA
        return (mn.a < f.strings.size()) ? f.strings[mn.a] : "";
    case 0x11: case 0x12:   // RTQNameL / RTQNameLA
        return "@";
    case 0x09: case 0x0E:   // Multiname / MultinameA
    {
        const std::string name =
            (mn.a < f.strings.size()) ? f.strings[mn.a] : "";
        const std::string ns = AbcNsSetName(f, mn.b);
        return ns.empty() ? name : (ns + "::" + name);
    }
    case 0x1B: case 0x1C:   // MultinameL / MultinameLA
    {
        const std::string ns = AbcNsSetName(f, mn.a);
        return ns.empty() ? "*" : (ns + "::*");
    }
    case 0x1D:              // TypeName  ->  Vector.<int>
    {
        const std::string base = AbcMnName(f, mn.a, depth + 1);
        std::string params;
        for (size_t p = 0; p < mn.params.size(); ++p)
        {
            if (p)
                params += ",";
            params += AbcMnName(f, mn.params[p], depth + 1);
        }
        return base + ".<" + params + ">";
    }
    default:
        return "<mn>";
    }
}

// ============================================================================
//  Layout computation (Tamarin slot layout - mirrors the AVM's own rules)
// ============================================================================

// Declared type -> storage pool. Printed type in the JSON stays the source
// type; the pool is internal-only and never serialized.
//   int / uint / Boolean -> 4-byte slot, Number -> 8-byte, everything else
//   (objects, String, Vector.<T>, user classes) -> 8-byte reference slot.
static int ClassifyPool(const std::string& type)
{
    if (type == "uint" || type == "int" || type == "Boolean")
        return 0;   // 4-byte
    if (type == "Number")
        return 2;   // 8-byte double
    return 1;       // 8-byte reference
}

struct FieldOut
{
    std::string name;
    std::string type;
    std::string kind;    // var | const | class | function
    int pool = 1;
    std::uint32_t idx = 0;
    std::uint64_t offset = 0;
    bool offOk = false;

    // ABC-declared slot id (0 = auto-assign)
    std::uint32_t slotId = 0;

    // live TraitsBindings enrichment (runtime truth)
    bool live = false;
    std::uint32_t sst = 0;
    std::uint64_t bind = 0;
    std::uint64_t runtimeOffset = 0;
};

struct FuncOut
{
    std::string name;
    std::string kind;        // method | getter | setter
    std::uint32_t traitIndex = 0;  // order within the class's trait list
                                   // (same field the Rust dumper's
                                   //  Trait::trait_index carries)

    // live TraitsBindings enrichment
    bool live = false;
    std::uint64_t bind = 0;
};

struct ClassOut
{
    std::string qname;
    std::string super;
    std::vector<std::string> interfaces;
    std::vector<FieldOut> fields;
    std::vector<FuncOut> functions;
    std::uint32_t u32c = 0;
    std::uint32_t atomc = 0;
    std::uint32_t dblc = 0;
    std::uint64_t u32Start = 0;
    std::uint64_t atomStart = 0;
    std::uint64_t dblStart = 0;
    std::uint64_t size = 0;
    bool sizeOk = false;
    bool parentKnown = true;
    bool hidden = false;
    std::string source;   // abc | abc+live_match | live | unresolved
    size_t abcIndex = 0;
};

static std::deque<ClassOut> g_classes;                 // stable addresses
static std::unordered_map<std::string, ClassOut*> g_byName;
static std::unordered_map<std::string, std::pair<std::uint64_t, int>> g_memo;
static std::unordered_set<std::string> g_inStack;

static std::uint32_t g_cntBuiltin = 0;
static std::uint32_t g_cntEmpty = 0;
static std::uint32_t g_cntMovieClip = 0;

// Is this class (transitively) derived from flash.display::MovieClip?
// Timeline/exported movie-clip classes form huge trees rooted at MovieClip;
// real gameplay classes do not. Memoized with a cycle guard.
static std::unordered_map<std::string, int> g_mcCache;  // 0=no 1=yes 2=in-progress

static bool IsMovieClipDerived(const std::string& q, int depth = 0)
{
    if (depth > 64)
        return false;

    auto it = g_mcCache.find(q);
    if (it != g_mcCache.end())
        return it->second == 1;

    g_mcCache[q] = 2;   // in-progress: breaks cycles

    bool derived = false;
    auto gi = g_byName.find(q);
    if (gi != g_byName.end())
    {
        const ClassOut* c = gi->second;
        if (c->super == "flash.display::MovieClip")
            derived = true;
        else if (!c->super.empty() && c->super != "Object" && c->super != q)
            derived = IsMovieClipDerived(c->super, depth + 1);
    }

    g_mcCache[q] = derived ? 1 : 0;
    return derived;
}

// Drop "duplicate qname" warnings whose renamed class ended up hidden
// (the flood of a_HandFist01a_Glove #2..#N noise).
static void PruneHiddenDuplicateWarnings()
{
    if (g_warningBuffer.empty())
        return;

    std::string out;
    out.reserve(g_warningBuffer.size());
    size_t pos = 0;

    while (pos < g_warningBuffer.size())
    {
        size_t nl = g_warningBuffer.find('\n', pos);
        if (nl == std::string::npos)
            nl = g_warningBuffer.size();

        const std::string line = g_warningBuffer.substr(pos, nl - pos);
        bool drop = false;

        if (line.rfind("duplicate qname ", 0) == 0)
        {
            const size_t arrow = line.find(" -> '");
            if (arrow != std::string::npos)
            {
                const size_t start = arrow + 5;
                const size_t end = line.find('\'', start);
                if (end != std::string::npos)
                {
                    const std::string renamed = line.substr(start, end - start);
                    auto gi = g_byName.find(renamed);
                    if (gi != g_byName.end() && gi->second->hidden)
                        drop = true;
                }
            }
        }

        if (drop)
        {
            if (g_warningCount > 0)
                --g_warningCount;
            if (g_warnDuplicate > 0)
                --g_warnDuplicate;   // dropped lines are duplicate qnames
        }
        else
        {
            out += line;
            out += '\n';
        }

        pos = nl + 1;
    }

    g_warningBuffer.swap(out);
}

static bool IsBuiltinQName(const std::string& q)
{
    static const char* kPrefixes[] = {
        "flash.", "mx.", "fl.", "adobe.", "avmplus.",
        "shell.", "__AS3__.", "org.osmf.", "spark."
    };
    static const char* kExact[] = {
        "Object", "Class", "Function", "Array", "String", "Number",
        "int", "uint", "Boolean", "Date", "RegExp", "XML", "XMLList",
        "Namespace", "QName", "Vector", "Math", "JSON", "Error",
        "ArgumentError", "TypeError", "ReferenceError", "RangeError",
        "SecurityError", "EvalError", "URIError", "VerifyError",
        "DefinitionError", "MatchError", "AllocationError",
        "AnimationEvent", "Event", "IEventDispatcher", "IDisposable"
    };

    const size_t sep = q.find("::");
    if (sep != std::string::npos)
    {
        const std::string uri = q.substr(0, sep);
        for (const char* p : kPrefixes)
        {
            if (uri.rfind(p, 0) == 0)
                return true;
        }
        return false;
    }

    for (const char* e : kExact)
    {
        if (q == e)
            return true;
    }
    return false;
}

// Resolve a class's instance size (and, as a side effect, all of its field
// offsets) using:
//   1) Object header            -> 0x20
//   2) parent chain inside ABC  -> computed recursively
//   3) live Traits size map     -> Traits+0xF8 read during the pool walk
static std::pair<std::uint64_t, bool> ResolveSize(const std::string& q, int depth)
{
    auto mi = g_memo.find(q);
    if (mi != g_memo.end())
        return { mi->second.first, mi->second.second == 1 };

    if (depth > 32 || g_inStack.count(q))
        return { 0, false };

    ClassOut* cb = nullptr;
    auto it = g_byName.find(q);
    if (it != g_byName.end())
        cb = it->second;

    if (!cb)
    {
        // not a class we parsed (builtin from another ABC, or unknown):
        // fall back to the live size captured during the pool walk
        auto lv = g_liveSizes.find(q);
        if (lv != g_liveSizes.end())
            return { lv->second, true };
        return { 0, false };
    }

    g_inStack.insert(q);

    std::uint64_t parent = 0x20;   // ScriptObject header for Object-based roots
    bool parentOk = true;

    if (!cb->super.empty() && cb->super != "Object")
    {
        auto pr = ResolveSize(cb->super, depth + 1);
        if (pr.second)
        {
            parent = pr.first;
        }
        else
        {
            parentOk = false;
            parent = 0x20;
        }
    }

    // pool boundaries (8-byte alignment between pools)
    const std::uint64_t u32Start = parent;
    const std::uint64_t atomStart =
        (u32Start + static_cast<std::uint64_t>(cb->u32c) * 4 + 7) & ~7ull;
    const std::uint64_t dblStart =
        atomStart + static_cast<std::uint64_t>(cb->atomc) * 8;
    const std::uint64_t size =
        (dblStart + static_cast<std::uint64_t>(cb->dblc) * 8 + 7) & ~7ull;

    cb->u32Start = u32Start;
    cb->atomStart = atomStart;
    cb->dblStart = dblStart;
    cb->parentKnown = parentOk;
    cb->size = size;
    cb->sizeOk = parentOk;

    for (auto& fo : cb->fields)
    {
        if (!parentOk)
        {
            fo.offOk = false;
            continue;
        }
        const std::uint64_t base =
            (fo.pool == 0) ? u32Start :
            (fo.pool == 1) ? atomStart : dblStart;
        const std::uint64_t stride = (fo.pool == 0) ? 4 : 8;
        fo.offset = base + static_cast<std::uint64_t>(fo.idx) * stride;
        fo.offOk = true;
    }

    // live cross-check / fallback
    cb->source = "abc";
    auto lv = g_liveSizes.find(q);
    if (lv != g_liveSizes.end())
    {
        if (parentOk)
        {
            if (lv->second == size)
            {
                cb->source = "abc+live_match";
            }
            else
            {
                ++g_warnSizeMismatch;
                Warn("size mismatch %s: abc=0x%llX live=0x%llX",
                    q.c_str(),
                    static_cast<unsigned long long>(size),
                    static_cast<unsigned long long>(lv->second));
            }
        }
        else
        {
            // parent chain unknown - trust the runtime size for the class
            // itself, but its field offsets stay unreliable
            cb->size = lv->second;
            cb->sizeOk = true;
            cb->source = "live";
        }
    }
    else if (!parentOk)
    {
        cb->source = "unresolved";
        ++g_warnParentUnknown;
        Warn("parent size unknown for %s (super=%s)",
            q.c_str(), cb->super.empty() ? "<none>" : cb->super.c_str());
    }

    g_inStack.erase(q);
    g_memo[q] = { cb->size, cb->sizeOk ? 1 : 2 };
    return { cb->size, cb->sizeOk };
}

// Build ClassOut entries for every instance in every parsed ABC.
static void BuildClasses(const std::vector<AbcFile>& parsed)
{
    for (size_t ai = 0; ai < parsed.size(); ++ai)
    {
        const AbcFile& f = parsed[ai];

        for (const AbcInstance& inst : f.instances)
        {
            if (ShouldStop())
                return;

            ClassOut c;
            c.abcIndex = ai;
            c.qname = AbcMnName(f, inst.name);
            c.super = inst.superName ? AbcMnName(f, inst.superName) : "";
            for (std::uint32_t ifi : inst.interfaces)
                c.interfaces.push_back(AbcMnName(f, ifi));

            std::uint32_t u = 0, a = 0, d = 0;

            // avmplus SlotIdCalcer replication: ABC slot ids are 1-based
            // (0 = auto-assign), the runtime id is id-1 for explicit ids
            // and the running count for auto ones. The live TraitsBindings
            // merge overwrites these with the runtime truth anyway.
            std::uint32_t slotCalc = 0;
            auto calcSlotId = [&slotCalc](std::uint32_t abcId) -> std::uint32_t
            {
                if (abcId)
                {
                    if (slotCalc < abcId)
                        slotCalc = abcId;
                    return abcId - 1;
                }
                return slotCalc++;
            };

            for (size_t ti = 0; ti < inst.traits.size(); ++ti)
            {
                const AbcTrait& tr = inst.traits[ti];
                switch (tr.kind)
                {
                case 1:   // method
                case 2:   // getter
                case 3:   // setter
                {
                    FuncOut fn;
                    fn.name = AbcMnName(f, tr.name);
                    fn.kind = (tr.kind == 1) ? "method" :
                              (tr.kind == 2) ? "getter" : "setter";
                    fn.traitIndex = static_cast<std::uint32_t>(ti);
                    c.functions.push_back(std::move(fn));
                    break;
                }
                case 0:   // slot  -> var
                case 6:   // const
                {
                    FieldOut fo;
                    fo.name = AbcMnName(f, tr.name);
                    fo.type = AbcMnName(f, tr.typeIdx);
                    fo.kind = (tr.kind == 0) ? "var" : "const";
                    fo.pool = ClassifyPool(fo.type);
                    fo.idx = (fo.pool == 0) ? u++ : (fo.pool == 2) ? d++ : a++;
                    fo.slotId = calcSlotId(tr.slotId);
                    c.fields.push_back(std::move(fo));
                    break;
                }
                case 4:   // nested class slot
                {
                    FieldOut fo;
                    fo.name = AbcMnName(f, tr.name);
                    fo.type = (tr.classIdx < f.instances.size())
                        ? AbcMnName(f, f.instances[tr.classIdx].name)
                        : "Class";
                    fo.kind = "class";
                    fo.pool = 1;
                    fo.idx = a++;
                    fo.slotId = calcSlotId(tr.slotId);
                    c.fields.push_back(std::move(fo));
                    break;
                }
                case 5:   // function slot
                {
                    FieldOut fo;
                    fo.name = AbcMnName(f, tr.name);
                    fo.type = "Function";
                    fo.kind = "function";
                    fo.pool = 1;
                    fo.idx = a++;
                    fo.slotId = calcSlotId(tr.slotId);
                    c.fields.push_back(std::move(fo));
                    break;
                }
                default:
                    break;
                }
            }

            c.u32c = u;
            c.atomc = a;
            c.dblc = d;

            if (IsBuiltinQName(c.qname))
            {
                ++g_cntBuiltin;
                c.hidden = !g_includeBuiltinClasses;
            }
            else if (c.fields.empty())
            {
                ++g_cntEmpty;
                c.hidden = !g_includeEmptyClasses;
            }

            // deduplicate obfuscated short qnames across ABC blocks
            std::string key = c.qname;
            if (g_byName.count(key))
            {
                int n = 2;
                std::string alt;
                do
                {
                    alt = c.qname + " #" + std::to_string(n++);
                } while (g_byName.count(alt));

                ++g_warnDuplicate;
                Warn("duplicate qname '%s' -> '%s'", c.qname.c_str(), alt.c_str());
                c.qname = alt;
                key = alt;
            }

            g_classes.push_back(std::move(c));
            g_byName[key] = &g_classes.back();
        }
    }
}

// ============================================================================
//  Offsets.json writer
// ============================================================================

static std::string JsonEscape(const std::string& s)
{
    std::string o;
    o.reserve(s.size() + 8);
    for (unsigned char ch : s)
    {
        switch (ch)
        {
        case '"':  o += "\\\""; break;
        case '\\': o += "\\\\"; break;
        case '\n': o += "\\n"; break;
        case '\r': o += "\\r"; break;
        case '\t': o += "\\t"; break;
        default:
            if (ch < 0x20)
            {
                char b[8];
                snprintf(b, sizeof(b), "\\u%04x", ch);
                o += b;
            }
            else
            {
                o += static_cast<char>(ch);
            }
            break;
        }
    }
    return o;
}

static std::string Hex(std::uint64_t v)
{
    char b[32];
    snprintf(b, sizeof(b), "0x%llX", static_cast<unsigned long long>(v));
    return b;
}

static bool WriteOffsetsJson(
    const std::vector<std::pair<std::uintptr_t, size_t>>& abcFiles)
{
    // stable output order
    std::vector<ClassOut*> out;
    out.reserve(g_classes.size());
    for (ClassOut& c : g_classes)
    {
        if (!c.hidden)
            out.push_back(&c);
    }
    std::sort(out.begin(), out.end(),
        [](const ClassOut* a, const ClassOut* b) { return a->qname < b->qname; });

    std::string j;
    j.reserve(1 << 20);

    j += "{\n";
    j += "  \"schema_version\": \"1\",\n";
    j += "  \"kind\": \"abc_offsets\",\n";
    j += "  \"air_base\": \"" + Hex(g_airBase) + "\",\n";
    j += "  \"air_end\": \"" + Hex(g_airEnd) + "\",\n";

    {
        char b[1024];
        snprintf(b, sizeof(b),
            "  \"pools_scanned\": %zu,\n"
            "  \"abc_extracted\": %zu,\n"
            "  \"classes_total\": %zu,\n"
            "  \"classes_written\": %zu,\n"
            "  \"skipped_builtin\": %u,\n"
            "  \"skipped_empty\": %u,\n"
            "  \"skipped_movieclip_derived\": %u,\n"
            "  \"live_classes_seen\": %u,\n"
            "  \"live_sizes_accepted\": %zu,\n"
            "  \"live_member_classes\": %u,\n"
            "  \"live_enrichment\": {\n"
            "    \"lookup_miss\": %u,\n"
            "    \"tb_fail\": %u,\n"
            "    \"header_fail\": %u,\n"
            "    \"quads_read\": %u,\n"
            "    \"fields_found\": %u,\n"
            "    \"functions_found\": %u,\n"
            "    \"fields_merged\": %u,\n"
            "    \"functions_merged\": %u\n"
            "  },\n",
            g_pools.size(),
            abcFiles.size(),
            g_classes.size(),
            out.size(),
            g_cntBuiltin,
            g_cntEmpty,
            g_cntMovieClip,
            g_liveClassCount,
            g_liveSizes.size(),
            g_liveMemberClasses,
            g_enrLookupMiss,
            g_enrTbFail,
            g_enrHeaderFail,
            g_enrQuadsRead,
            g_enrFieldsFound,
            g_enrFuncsFound,
            g_enrFieldsMerged,
            g_enrFuncsMerged);
        j += b;
    }

    j += "  \"abc_files\": [";
    for (size_t i = 0; i < abcFiles.size(); ++i)
    {
        if (i)
            j += ", ";
        char b[96];
        snprintf(b, sizeof(b), "{\"pool\": \"%s\", \"bytes\": %zu}",
            Hex(abcFiles[i].first).c_str(), abcFiles[i].second);
        j += b;
    }
    j += "],\n";

    j += "  \"warnings\": [";
    {
        bool first = true;
        size_t pos = 0;
        while (pos < g_warningBuffer.size())
        {
            size_t nl = g_warningBuffer.find('\n', pos);
            if (nl == std::string::npos)
                nl = g_warningBuffer.size();
            if (nl > pos)
            {
                if (!first)
                    j += ", ";
                j += "\"" + JsonEscape(g_warningBuffer.substr(pos, nl - pos)) + "\"";
                first = false;
            }
            pos = nl + 1;
        }
        if (g_warningDropped > 0)
        {
            char b[64];
            snprintf(b, sizeof(b), "\"... %d more warnings dropped\"",
                g_warningDropped);
            if (!first)
                j += ", ";
            j += b;
        }
    }
    j += "],\n";

    j += "  \"classes\": [\n";

    for (size_t ci = 0; ci < out.size(); ++ci)
    {
        const ClassOut& c = *out[ci];
        j += "    {\n";
        j += "      \"qname\": \"" + JsonEscape(c.qname) + "\",\n";
        j += "      \"super\": \"" + JsonEscape(c.super) + "\",\n";

        j += "      \"interfaces\": [";
        for (size_t k = 0; k < c.interfaces.size(); ++k)
        {
            if (k)
                j += ", ";
            j += "\"" + JsonEscape(c.interfaces[k]) + "\"";
        }
        j += "],\n";

        if (c.sizeOk)
        {
            j += "      \"instance_size\": \"" + Hex(c.size) + "\",\n";
            char b[48];
            snprintf(b, sizeof(b), "%llu",
                static_cast<unsigned long long>(c.size));
            j += "      \"instance_size_dec\": " + std::string(b) + ",\n";
        }
        else
        {
            j += "      \"instance_size\": null,\n";
            j += "      \"instance_size_dec\": null,\n";
        }

        j += "      \"parent_size_known\": ";
        j += c.parentKnown ? "true" : "false";
        j += ",\n";
        j += "      \"size_source\": \"" + JsonEscape(c.source) + "\",\n";

        j += "      \"fields\": [\n";
        for (size_t k = 0; k < c.fields.size(); ++k)
        {
            const FieldOut& f = c.fields[k];

            j += "        {\n";
            j += "          \"name\": \"" + JsonEscape(f.name) + "\",\n";
            j += "          \"type\": \"" + JsonEscape(f.type) + "\",\n";
            j += "          \"kind\": \"" + f.kind + "\",\n";

            char b[128];
            snprintf(b, sizeof(b), "          \"slot_id\": %u", f.slotId);
            j += b;

            if (f.live)
            {
                snprintf(b, sizeof(b),
                    ",\n          \"sst\": %u", f.sst);
                j += b;
                snprintf(b, sizeof(b),
                    ",\n          \"bind\": \"%s\"", Hex(f.bind).c_str());
                j += b;
            }

            j += ",\n";
            if (f.offOk)
            {
                j += "          \"offset\": \"" + Hex(f.offset) + "\",\n";
                snprintf(b, sizeof(b),
                    "          \"offset_dec\": %llu",
                    static_cast<unsigned long long>(f.offset));
                j += b;
            }
            else
            {
                j += "          \"offset\": null,\n";
                j += "          \"offset_dec\": null";
            }

            if (f.live)
            {
                snprintf(b, sizeof(b),
                    ",\n          \"runtime_offset\": \"%s\"",
                    Hex(f.runtimeOffset).c_str());
                j += b;
            }

            j += "\n        }";
            j += (k + 1 < c.fields.size()) ? ",\n" : "\n";
        }
        j += "      ],\n";

        j += "      \"function\": [\n";
        for (size_t k = 0; k < c.functions.size(); ++k)
        {
            const FuncOut& fn = c.functions[k];
            j += "        {\n";
            j += "          \"name\": \"" + JsonEscape(fn.name) + "\",\n";
            j += "          \"kind\": \"" + fn.kind + "\",\n";

            char b[96];
            snprintf(b, sizeof(b), "          \"trait_index\": %u",
                fn.traitIndex);
            j += b;

            if (fn.live)
            {
                snprintf(b, sizeof(b),
                    ",\n          \"bind\": \"%s\"", Hex(fn.bind).c_str());
                j += b;
            }

            j += "\n        }";
            j += (k + 1 < c.functions.size()) ? ",\n" : "\n";
        }
        j += "      ]\n";

        j += (ci + 1 < out.size()) ? "    },\n" : "    }\n";
    }

    j += "  ]\n";
    j += "}\n";

    // write next to the DLL (fallback: working directory)
    std::wstring wide = GetModuleDir();
    FILE* fp = nullptr;
    if (!wide.empty())
    {
        wide += L"Offsets.json";
        _wfopen_s(&fp, wide.c_str(), L"wb");
    }
    if (!fp)
        fopen_s(&fp, "Offsets.json", "wb");

    if (!fp)
    {
        Log("[!] Could not open Offsets.json for writing\n");
        return false;
    }

    std::fwrite(j.data(), 1, j.size(), fp);
    std::fclose(fp);
    return true;
}

// Attach live TraitsBindings values (slotId / sst / bind / runtime id) to
// the ABC-derived members of every emitted class.
static void MergeLiveMembers()
{
    for (ClassOut& c : g_classes)
    {
        if (c.hidden)
            continue;

        auto fit = g_liveFields.find(c.qname);
        if (fit != g_liveFields.end())
        {
            for (FieldOut& fo : c.fields)
            {
                auto m = fit->second.find(fo.name);
                if (m == fit->second.end() || !m->second.ok)
                    continue;

                const LiveField& lf = m->second;
                fo.live = true;
                fo.slotId = lf.slotId;      // runtime slot id wins
                fo.sst = lf.sst;
                fo.bind = lf.bind;
                fo.runtimeOffset = lf.runtimeOffset;
                ++g_enrFieldsMerged;

                if (fo.offOk && lf.runtimeOffset != fo.offset)
                {
                    ++g_warnOffsetMismatch;
                    Warn("offset mismatch %s.%s: abc=0x%llX runtime=0x%llX",
                        c.qname.c_str(), fo.name.c_str(),
                        static_cast<unsigned long long>(fo.offset),
                        static_cast<unsigned long long>(lf.runtimeOffset));
                }
            }
        }

        auto git = g_liveFuncs.find(c.qname);
        if (git != g_liveFuncs.end())
        {
            for (FuncOut& fn : c.functions)
            {
                auto m = git->second.find(fn.name);
                if (m == git->second.end() || !m->second.ok)
                    continue;

                fn.live = true;
                fn.bind = m->second.bind;
                ++g_enrFuncsMerged;
            }
        }
    }
}

// ============================================================================
//  Pipeline: extract -> parse -> build -> resolve -> write
// ============================================================================

static void RunOffsetsPipeline()
{
    Log("[+] pools collected: %zu (live classes: %zu, sizes: %zu)\n",
        g_pools.size(), g_liveClassCount, g_liveSizes.size());

    // ---- 1) extract ABC from every pool ----------------------------------
    std::vector<std::vector<unsigned char>> abcs;
    std::vector<std::pair<std::uintptr_t, size_t>> abcFiles;

    for (size_t pi = 0; pi < g_pools.size(); ++pi)
    {
        if (ShouldStop())
            return;

        std::vector<unsigned char> buf;
        std::uintptr_t codeOff = 0;
        if (ExtractPoolAbc(g_pools[pi], buf, codeOff))
        {
            Log("[+] ABC from pool[%zu] %p (ScriptBuffer field +0x%llX): %zu bytes\n",
                pi, reinterpret_cast<void*>(g_pools[pi]),
                static_cast<unsigned long long>(codeOff), buf.size());
            abcFiles.emplace_back(g_pools[pi], buf.size());
            abcs.push_back(std::move(buf));
        }
    }

    if (abcs.empty())
        Log("[!] No ABC could be extracted from any pool "
            "(is the game fully loaded?)\n");

    // ---- 2) parse ---------------------------------------------------------
    std::vector<AbcFile> parsed;
    parsed.reserve(abcs.size());

    for (size_t ai = 0; ai < abcs.size(); ++ai)
    {
        if (ShouldStop())
            return;

        AbcFile f;
        std::string err;
        if (ParseAbc(abcs[ai], f, err))
        {
            if (err.rfind("warn:", 0) == 0)
            {
                ++g_warnParse;
                Warn("abc[%zu]: %s", ai, err.c_str() + 5);
            }

            Log("[+] parsed abc[%zu]: %zu classes, %zu strings, "
                "%zu multinames, consumed %zu/%zu bytes\n",
                ai, f.instances.size(), f.strings.size(),
                f.multinames.size(), f.bytesRead, abcs[ai].size());

            parsed.push_back(std::move(f));
        }
        else
        {
            ++g_warnParse;
            Warn("abc[%zu] parse failed: %s", ai, err.c_str());
        }
    }

    // ---- 3) build classes + 4) resolve sizes/offsets ---------------------
    BuildClasses(parsed);

    // reject timeline MovieClip subclass trees (a_* export junk)
    if (!g_includeMovieClipDerived)
    {
        for (ClassOut& c : g_classes)
        {
            if (c.hidden)
                continue;
            if (IsMovieClipDerived(c.qname))
            {
                c.hidden = true;
                ++g_cntMovieClip;
            }
        }
    }
    PruneHiddenDuplicateWarnings();

    // live TraitsBindings enrichment (runtime slotId/sst/bind/id) for the
    // classes that will actually be emitted
    if (g_liveClassCount == 0)
    {
        Log("[!] live walk found no classes - the ABC data will be static "
            "only (id/bind need the game running)\n");
    }

    for (ClassOut& c : g_classes)
    {
        if (ShouldStop())
            return;
        if (c.hidden)
            continue;

        auto it = g_traitsByQname.find(c.qname);
        if (it == g_traitsByQname.end())
        {
            // dedup-renamed classes ("name #2") keep their original live key
            const auto cut = c.qname.rfind(" #");
            if (cut != std::string::npos)
                it = g_traitsByQname.find(c.qname.substr(0, cut));
        }
        if (it == g_traitsByQname.end())
        {
            ++g_enrLookupMiss;
            if (g_enrLookupMiss <= 3)
                Log("[!] enrichment: no live traits for qname '%s'\n",
                    c.qname.c_str());
            continue;
        }

        std::uintptr_t classTraits = 0;
        auto ct = g_classTraitsByQname.find(it->first);
        if (ct != g_classTraitsByQname.end())
            classTraits = ct->second;

        CollectLiveMembers(it->second, classTraits, c.qname);
    }

    Log("[+] live enrichment: classes=%u lookup_miss=%u tb_fail=%u "
        "header_fail=%u quads=%u fields=%u funcs=%u\n",
        g_liveMemberClasses, g_enrLookupMiss, g_enrTbFail,
        g_enrHeaderFail, g_enrQuadsRead, g_enrFieldsFound, g_enrFuncsFound);
    if (g_liveClassCount > 0 && g_liveMemberClasses == 0)
    {
        Log("[!] live TraitsBindings resolved for 0 classes - run the DLL "
            "inside Brawlhalla.exe with the game fully loaded\n");
    }

    for (ClassOut& c : g_classes)
    {
        if (ShouldStop())
            return;
        ResolveSize(c.qname, 0);
    }

    MergeLiveMembers();

    // ---- 5) write ---------------------------------------------------------
    if (WriteOffsetsJson(abcFiles))
    {
        std::wstring wide = GetModuleDir();
        if (wide.empty())
            Log("[+] Offsets.json written (working directory)\n");
        else
        {
            std::string narrow(wide.begin(), wide.end());
            Log("[+] Offsets.json written: %sOffsets.json\n", narrow.c_str());
        }
    }
}

// ============================================================================
//  Entry points
// ============================================================================

static DWORD WINAPI MainThread(LPVOID)
{
    OpenConsoleAndLog();

    HMODULE air = nullptr;
    while (!air && !ShouldStop())
    {
        air = GetModuleHandleW(L"Adobe AIR.dll");
        if (!air)
            Sleep(100);
    }

    if (!air || ShouldStop())
        goto unload;

    if (!InitializeAirModuleRange(air))
    {
        Log("[!] Failed to initialize Adobe AIR.dll module range\n");
        goto unload;
    }

    Log("[+] Adobe AIR.dll: %p - %p\n",
        reinterpret_cast<void*>(g_airBase),
        reinterpret_cast<void*>(g_airEnd));

    {
        const auto heapSlot = g_airBase + EngineOff::GCHeapSlotRva;
        std::uintptr_t heap = 0;

        while (!ShouldStop() && (!ReadMemory(heapSlot, heap) || !heap))
            Sleep(100);

        if (!heap || ShouldStop())
            goto unload;

        Log("[+] GCHeap slot: %p\n", reinterpret_cast<void*>(heapSlot));
        Log("[+] GCHeap:      %p\n", reinterpret_cast<void*>(heap));

        DumpAllCores(heap);

        if (!ShouldStop())
            RunOffsetsPipeline();
    }

    Log("\n============================================================\n");
    if (g_warningCount)
        Log("[=] warnings: %d (duplicate=%u size=%u parent=%u "
            "offset=%u parse=%u)\n",
            g_warningCount, g_warnDuplicate, g_warnSizeMismatch,
            g_warnParentUnknown, g_warnOffsetMismatch, g_warnParse);
    Log("[=] pools: %zu | abc files: done | classes: %zu "
        "(builtin skip: %u, empty skip: %u, movieclip skip: %u)\n",
        g_pools.size(), g_classes.size(),
        g_cntBuiltin, g_cntEmpty, g_cntMovieClip);
    Log("[=] live classes seen: %u (accepted sizes: %zu, rejected: %u)\n",
        g_liveClassCount, g_liveSizes.size(), g_liveSizeRejected);
    Log("[=] live enrichment: classes=%u lookup_miss=%u tb_fail=%u "
        "header_fail=%u quads=%u fields=%u funcs=%u merged=%u/%u\n",
        g_liveMemberClasses, g_enrLookupMiss, g_enrTbFail,
        g_enrHeaderFail, g_enrQuadsRead, g_enrFieldsFound,
        g_enrFuncsFound, g_enrFieldsMerged, g_enrFuncsMerged);
    Log("============================================================\n");
    Log("[+] Press END to unload.\n");

    while (!ShouldStop())
        Sleep(100);

unload:
    if (g_logFile)
    {
        std::fclose(g_logFile);
        g_logFile = nullptr;
    }

    FreeConsole();

    if (g_module)
        FreeLibraryAndExitThread(g_module, 0);

    return 0;
}

BOOL APIENTRY DllMain(HMODULE module, DWORD reason, LPVOID)
{
    if (reason == DLL_PROCESS_ATTACH)
    {
        DisableThreadLibraryCalls(module);
        g_module = module;

        HANDLE thread = CreateThread(
            nullptr,
            0,
            MainThread,
            nullptr,
            0,
            nullptr);

        if (thread)
            CloseHandle(thread);
    }

    return TRUE;
}
