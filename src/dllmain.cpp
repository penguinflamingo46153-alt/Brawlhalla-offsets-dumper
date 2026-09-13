#define WIN32_LEAN_AND_MEAN
#include <Windows.h>

#include <algorithm>
#include <atomic>
#include <cctype>
#include <cstdint>
#include <cstdio>
#include <cstdarg>
#include <cstring>
#include <cwchar>
#include <string>
#include <unordered_set>
#include <vector>
#include <utility>


using Atom = std::uintptr_t;
using Binding = std::intptr_t;

static HMODULE g_module = nullptr;
static std::atomic<bool> g_stop{ false };
static FILE* g_logFile = nullptr;

static std::uintptr_t g_airBase = 0;
static std::uintptr_t g_airEnd = 0;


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

static void OpenConsoleAndLog()
{
    AllocConsole();

    FILE* consoleOut = nullptr;
    freopen_s(&consoleOut, "CONOUT$", "w", stdout);
    freopen_s(&consoleOut, "CONOUT$", "w", stderr);

    wchar_t path[MAX_PATH]{};
    if (!g_module || !GetModuleFileNameW(g_module, path, MAX_PATH))
    {
        fopen_s(&g_logFile, "avm_dump.txt", "w");
        return;
    }

    wchar_t* slash1 = wcsrchr(path, L'\\');
    wchar_t* slash2 = wcsrchr(path, L'/');
    wchar_t* slash = slash1;
    if (!slash || (slash2 && slash2 > slash))
        slash = slash2;

    if (slash)
        *(slash + 1) = L'\0';
    else
        path[0] = L'\0';

    wcscat_s(path, MAX_PATH, L"avm_dump.txt");
    _wfopen_s(&g_logFile, path, L"w");
}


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

static bool IsAirCodeOrDataPointer(std::uintptr_t address)
{
    return g_airBase && g_airEnd && address >= g_airBase && address < g_airEnd;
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
    constexpr std::uintptr_t Init = 0xA0;

    constexpr std::uintptr_t TbRef = 0xC8;
    constexpr std::uintptr_t TmRef = 0xD0;
    constexpr std::uintptr_t DeclaringScope = 0xD8;

    constexpr std::uintptr_t BuiltinType = 0xFC;
    constexpr std::uintptr_t PosType = 0xFD;
    constexpr std::uintptr_t Flags = 0x100;
}

namespace ScriptObjectOff
{
    constexpr std::uintptr_t VTable = 0x10;
}

namespace VTableOff
{
    constexpr std::uintptr_t Toplevel = 0x08;
    constexpr std::uintptr_t Init = 0x10;
    constexpr std::uintptr_t Base = 0x18;
    constexpr std::uintptr_t IVTable = 0x20;
    constexpr std::uintptr_t Traits = 0x28;
    constexpr std::uintptr_t CreateInstanceProc = 0x30;

    constexpr std::uintptr_t Methods = 0x78;
}

namespace TraitsBindingsOff
{
    constexpr std::uintptr_t Owner = 0x10;
    constexpr std::uintptr_t Base = 0x18;
    constexpr std::uintptr_t Bindings = 0x20;
    constexpr std::uintptr_t SlotCount = 0x28;
    constexpr std::uintptr_t MethodCount = 0x2C;
    constexpr std::uintptr_t SlotSize = 0x30;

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

namespace NamespaceOff
{
    constexpr std::uintptr_t UriAndType = 0x18;
    constexpr std::uintptr_t TypeMask = 0x7;
}

namespace AirRva
{
    constexpr std::uintptr_t ToplevelGetProperty = 0x0C3C00;
    constexpr std::uintptr_t ToplevelSetProperty = 0x0C46D8;
    constexpr std::uintptr_t ToplevelGetBinding = 0x134004;
    constexpr std::uintptr_t ToplevelToVTable = 0x135010;

    constexpr std::uintptr_t CallPropertyBinding = 0x133E0C;
}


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

static bool ResolveCachedTraitsBindings(
    std::uintptr_t traits,
    std::uintptr_t& tb)
{
    tb = 0;

    std::uintptr_t cache = 0;
    if (!ReadMemory(traits + TraitsOff::TbRef, cache) || !cache)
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

struct ResolvedBinding
{
    std::uintptr_t binding = 0;
    std::uintptr_t nameObject = 0;
    std::uintptr_t namespaceObject = 0;
    std::string name;
    std::string namespaceUri;
};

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

static bool ResolveBindingByName(
    std::uintptr_t traits,
    const char* wantedName,
    const char* wantedNamespace,
    ResolvedBinding& result)
{
    result = {};

    if (!wantedName || !*wantedName)
        return false;

    std::uintptr_t tb = 0;
    if (!ResolveCachedTraitsBindings(traits, tb))
        return false;

    std::uintptr_t quadContainer = 0;
    std::uint32_t size = 0;
    std::uint32_t numQuads = 0;
    if (!ReadBindingTableHeader(tb, quadContainer, size, numQuads))
        return false;

    const auto quads = quadContainer + MultinameHashtableOff::QuadArray;
    bool found = false;

    for (std::uint32_t i = 0; i < numQuads; ++i)
    {
        const auto e = quads +
            static_cast<std::uintptr_t>(i) * MultinameHashtableOff::QuadStride;

        std::uintptr_t nameObject = 0;
        std::uintptr_t nsObject = 0;
        std::uintptr_t binding = 0;

        if (!ReadMemory(e + 0x00, nameObject) || !nameObject)
            continue;

        ReadMemory(e + 0x08, nsObject);
        ReadMemory(e + 0x10, binding);

        std::string name;
        if (!ReadAvmString8(nameObject, name) || name != wantedName)
            continue;

        std::string ns;
        ReadNamespace(nsObject, ns);

        if (wantedNamespace && ns != wantedNamespace)
            continue;

        if (found && !wantedNamespace)
            return false;

        result.binding = binding;
        result.nameObject = nameObject;
        result.namespaceObject = nsObject;
        result.name = std::move(name);
        result.namespaceUri = std::move(ns);
        found = true;
    }

    return found;
}


struct RuntimeObjectView
{
    std::uintptr_t object = 0;
    std::uintptr_t vtable = 0;
    std::uintptr_t toplevel = 0;
    std::uintptr_t traits = 0;
};

static bool ResolveRuntimeObject(
    std::uintptr_t object,
    RuntimeObjectView& out,
    std::uintptr_t expectedCore = 0)
{
    out = {};

    if (!IsReadablePointer(object, ScriptObjectOff::VTable + sizeof(void*)))
        return false;

    std::uintptr_t vtable = 0;
    std::uintptr_t toplevel = 0;
    std::uintptr_t traits = 0;

    if (!ReadMemory(object + ScriptObjectOff::VTable, vtable) ||
        !IsReadablePointer(vtable, VTableOff::Methods) ||
        !ReadMemory(vtable + VTableOff::Toplevel, toplevel) ||
        !ReadMemory(vtable + VTableOff::Traits, traits) ||
        !IsReadablePointer(toplevel) || !IsReadablePointer(traits))
        return false;

    if (expectedCore)
    {
        std::uintptr_t core = 0;
        if (!ReadMemory(traits + TraitsOff::Core, core) || core != expectedCore)
            return false;
    }

    out.object = object;
    out.vtable = vtable;
    out.toplevel = toplevel;
    out.traits = traits;
    return true;
}

static bool GetMethodEnvById(
    std::uintptr_t vtable,
    std::uint32_t methodId,
    std::uintptr_t& methodEnv)
{
    methodEnv = 0;

    const auto slot = vtable + VTableOff::Methods +
        static_cast<std::uintptr_t>(methodId) * sizeof(std::uintptr_t);

    return ReadMemory(slot, methodEnv) && IsReadablePointer(methodEnv);
}

static Atom ObjectToAtom(std::uintptr_t scriptObject)
{
    return scriptObject | static_cast<Atom>(1);
}

struct MultinameRaw
{
    std::uintptr_t name = 0;
    std::uintptr_t ns = 0;
    std::int32_t flags = 0;
    std::uint32_t nextIndex = 0;
};
static_assert(sizeof(MultinameRaw) == 0x18);

static MultinameRaw MakeQName(const ResolvedBinding& binding)
{
    MultinameRaw mn{};
    mn.name = binding.nameObject;
    mn.ns = binding.namespaceObject;
    mn.flags = 0x02;
    mn.nextIndex = 0;
    return mn;
}


class AirRuntimeApi
{
public:
    using ToVTableFn = std::uintptr_t(__fastcall*)(std::uintptr_t, Atom);
    using GetBindingFn = Binding(__fastcall*)(
        std::uintptr_t, std::uintptr_t, const MultinameRaw*);
    using GetPropertyFn = Atom(__fastcall*)(
        std::uintptr_t, Atom, const MultinameRaw*, std::uintptr_t);
    using SetPropertyFn = void(__fastcall*)(
        std::uintptr_t, Atom, const MultinameRaw*, Atom, std::uintptr_t);

    using CallPropertyBindingFn = Atom(__fastcall*)(
        std::uintptr_t,
        Atom,
        const MultinameRaw*,
        int,
        Atom*,
        std::uintptr_t,
        Binding);

    bool Initialize(std::uintptr_t airBase)
    {
        if (!airBase)
            return false;

        toVTable = reinterpret_cast<ToVTableFn>(
            airBase + AirRva::ToplevelToVTable);
        getBinding = reinterpret_cast<GetBindingFn>(
            airBase + AirRva::ToplevelGetBinding);
        getProperty = reinterpret_cast<GetPropertyFn>(
            airBase + AirRva::ToplevelGetProperty);
        setProperty = reinterpret_cast<SetPropertyFn>(
            airBase + AirRva::ToplevelSetProperty);
        callPropertyBinding = reinterpret_cast<CallPropertyBindingFn>(
            airBase + AirRva::CallPropertyBinding);

        return toVTable && getBinding && getProperty &&
            setProperty && callPropertyBinding;
    }

    ToVTableFn toVTable = nullptr;
    GetBindingFn getBinding = nullptr;
    GetPropertyFn getProperty = nullptr;
    SetPropertyFn setProperty = nullptr;
    CallPropertyBindingFn callPropertyBinding = nullptr;
};

static AirRuntimeApi g_airApi;
static std::atomic<DWORD> g_registeredAvmThread{ 0 };

static void RegisterCurrentThreadAsAvmThread()
{
    g_registeredAvmThread.store(GetCurrentThreadId(), std::memory_order_release);
}

static bool CanExecuteAvm()
{
    const DWORD id = g_registeredAvmThread.load(std::memory_order_acquire);
    return id != 0 && id == GetCurrentThreadId();
}

struct AvmCallResult
{
    bool ok = false;
    Atom value = 0;
};

static AvmCallResult RuntimeGetProperty(
    std::uintptr_t object,
    const ResolvedBinding& member)
{
    AvmCallResult result{};
    if (!CanExecuteAvm() || !g_airApi.getProperty)
        return result;

    RuntimeObjectView view{};
    if (!ResolveRuntimeObject(object, view))
        return result;

    auto mn = MakeQName(member);
    result.value = g_airApi.getProperty(
        view.toplevel,
        ObjectToAtom(object),
        &mn,
        view.vtable);
    result.ok = true;
    return result;
}

static bool RuntimeSetProperty(
    std::uintptr_t object,
    const ResolvedBinding& member,
    Atom value)
{
    if (!CanExecuteAvm() || !g_airApi.setProperty)
        return false;

    RuntimeObjectView view{};
    if (!ResolveRuntimeObject(object, view))
        return false;

    auto mn = MakeQName(member);
    g_airApi.setProperty(
        view.toplevel,
        ObjectToAtom(object),
        &mn,
        value,
        view.vtable);
    return true;
}

static AvmCallResult RuntimeCallMethod(
    std::uintptr_t object,
    const ResolvedBinding& method,
    const Atom* args,
    int argc)
{
    AvmCallResult result{};

    if (!CanExecuteAvm() || !g_airApi.callPropertyBinding || argc < 0)
        return result;

    if ((method.binding & 7) != 1)
        return result;

    RuntimeObjectView view{};
    if (!ResolveRuntimeObject(object, view))
        return result;

    std::vector<Atom> atomv(static_cast<std::size_t>(argc) + 1);
    atomv[0] = ObjectToAtom(object);

    for (int i = 0; i < argc; ++i)
        atomv[static_cast<std::size_t>(i) + 1] = args ? args[i] : 0;

    auto mn = MakeQName(method);
    result.value = g_airApi.callPropertyBinding(
        view.toplevel,
        ObjectToAtom(object),
        &mn,
        argc,
        atomv.data(),
        view.vtable,
        static_cast<Binding>(method.binding));
    result.ok = true;
    return result;
}


static const char* BindingKindName(unsigned kind)
{
    switch (kind)
    {
    case 1: return "method";
    case 2: return "var";
    case 3: return "const";
    case 4: return "kind4";
    case 5: return "getter";
    case 6: return "setter";
    case 7: return "getset";
    default: return "unknown";
    }
}

static bool DumpMembers(std::uintptr_t traits)
{
    std::uintptr_t tb = 0;
    if (!ResolveCachedTraitsBindings(traits, tb))
        return false;

    std::uintptr_t quadContainer = 0;
    std::uint32_t bindingCount = 0;
    std::uint32_t numQuads = 0;
    if (!ReadBindingTableHeader(tb, quadContainer, bindingCount, numQuads))
        return false;

    std::uint32_t slotCount = 0;
    std::uint32_t methodCount = 0;
    ReadMemory(tb + TraitsBindingsOff::SlotCount, slotCount);
    ReadMemory(tb + TraitsBindingsOff::MethodCount, methodCount);

    Log("      TraitsBindings: slots=%u methods=%u bindings=%u\n",
        slotCount, methodCount, bindingCount);

    const auto quads = quadContainer + MultinameHashtableOff::QuadArray;

    for (std::uint32_t i = 0; i < numQuads; ++i)
    {
        if (ShouldStop())
            return false;

        const auto e = quads +
            static_cast<std::uintptr_t>(i) * MultinameHashtableOff::QuadStride;

        std::uintptr_t nameObject = 0;
        std::uintptr_t nsObject = 0;
        std::uintptr_t binding = 0;

        if (!ReadMemory(e + 0x00, nameObject) || !nameObject)
            continue;

        ReadMemory(e + 0x08, nsObject);
        ReadMemory(e + 0x10, binding);

        std::string name;
        if (!ReadAvmString8(nameObject, name))
            continue;

        std::string ns;
        ReadNamespace(nsObject, ns);

        const auto qn = QualifiedName(ns, name);
        const unsigned kind = static_cast<unsigned>(binding & 7);
        const auto id = static_cast<std::uint32_t>(binding >> 3);

        if (kind == 2 || kind == 3)
        {
            const auto slotInfo = tb + TraitsBindingsOff::SlotInfo0 +
                static_cast<std::uintptr_t>(id) * TraitsBindingsOff::SlotStride;

            std::uintptr_t slotType = 0;
            std::uint32_t offsetAndSst = 0;

            ReadMemory(slotInfo + 0x00, slotType);
            ReadMemory(slotInfo + 0x08, offsetAndSst);

            const std::uint32_t byteOffset = (offsetAndSst >> 4) * 4;
            const std::uint32_t storageType = offsetAndSst & 0xF;

            std::string typeName = "*";
            if (slotType)
            {
                std::string resolved;
                if (ReadTraitsQualifiedName(slotType, resolved) && !resolved.empty())
                    typeName = std::move(resolved);
            }

            Log("        %-6s %-52s @0x%-5X : %-24s "
                "(slotId=%u sst=%u bind=0x%llX)\n",
                BindingKindName(kind),
                qn.c_str(),
                byteOffset,
                typeName.c_str(),
                id,
                storageType,
                static_cast<unsigned long long>(binding));
        }
        else
        {
            Log("        %-6s %-52s (id=%u bind=0x%llX)\n",
                BindingKindName(kind),
                qn.c_str(),
                id,
                static_cast<unsigned long long>(binding));
        }
    }

    return true;
}

static std::unordered_set<std::uintptr_t> g_seenTraits;
static std::uint32_t g_uniqueClasses = 0;
static std::uint32_t g_classesWithBindings = 0;
static std::uint32_t g_classesWithoutCachedBindings = 0;
static std::uint32_t g_filteredClasses = 0;

static bool ContainsKeywordIgnoreCase(const std::string& text, const std::string& keyword)
{
    if (keyword.empty())
        return true;

    if (text.size() < keyword.size())
        return false;

    auto it = std::search(
        text.begin(), text.end(),
        keyword.begin(), keyword.end(),
        [](char a, char b)
        {
            return std::tolower(static_cast<unsigned char>(a)) ==
                   std::tolower(static_cast<unsigned char>(b));
        });

    return it != text.end();
}

static bool ShouldFilterClass(const std::string& className)
{
    return ContainsKeywordIgnoreCase(className, "movie");
}

static void DumpPool(std::uintptr_t core, std::uintptr_t pool)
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

    Log("\n[Pool %p] classes=%u scripts=%u methods=%u\n",
        reinterpret_cast<void*>(pool), classCount, scriptCount, methodCount);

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

        std::string className;
        if (!ReadTraitsQualifiedName(instanceTraits, className) || className.empty())
            className = "<unnamed>";

        if (ShouldFilterClass(className))
        {
            ++g_filteredClasses;
            continue;
        }

        ++g_uniqueClasses;

        std::uintptr_t baseTraits = 0;
        ReadMemory(instanceTraits + TraitsOff::Base, baseTraits);

        std::string baseName;
        if (baseTraits)
            ReadTraitsQualifiedName(baseTraits, baseName);

        std::uint8_t builtinType = 0;
        std::uint8_t posType = 0;
        std::uint32_t flags = 0;
        ReadMemory(instanceTraits + TraitsOff::BuiltinType, builtinType);
        ReadMemory(instanceTraits + TraitsOff::PosType, posType);
        ReadMemory(instanceTraits + TraitsOff::Flags, flags);

        Log("  === class %s ===\n", className.c_str());
        Log("      itraits=%p base=%s builtin=%u posType=%u flags=%08X\n",
            reinterpret_cast<void*>(instanceTraits),
            baseName.empty() ? "<none>" : baseName.c_str(),
            builtinType,
            posType,
            flags);

        if (DumpMembers(instanceTraits))
        {
            ++g_classesWithBindings;
        }

    }
}

static void WalkCore(std::uintptr_t core)
{
    Log("\n[+] AvmCore: %p\n", reinterpret_cast<void*>(core));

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
            DumpPool(core, pool);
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
            collectors.count,
            collectors.capacity,
            reinterpret_cast<void*>(collectors.items));
        return;
    }

    Log("[+] Collectors: count=%u capacity=%u holes=%s\n",
        collectors.count,
        collectors.capacity,
        collectors.holes ? "true" : "false");

    const std::uint32_t limit = collectors.holes
        ? collectors.capacity
        : collectors.count;

    std::unordered_set<std::uintptr_t> seenCores;

    for (std::uint32_t i = 0; i < limit; ++i)
    {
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

    if (!g_airApi.Initialize(g_airBase))
    {
        Log("[!] Failed to bind AIR runtime API\n");
        goto unload;
    }

    Log("[+] Adobe AIR.dll: %p - %p\n",
        reinterpret_cast<void*>(g_airBase),
        reinterpret_cast<void*>(g_airEnd));

    Log("[+] Runtime API bound:\n");
    Log("      Toplevel::getproperty       = %p\n",
        reinterpret_cast<void*>(g_airBase + AirRva::ToplevelGetProperty));
    Log("      Toplevel::setproperty       = %p\n",
        reinterpret_cast<void*>(g_airBase + AirRva::ToplevelSetProperty));
    Log("      Toplevel::getBinding        = %p\n",
        reinterpret_cast<void*>(g_airBase + AirRva::ToplevelGetBinding));
    Log("      Toplevel::toVTable          = %p\n",
        reinterpret_cast<void*>(g_airBase + AirRva::ToplevelToVTable));
    Log("      callproperty(binding)       = %p\n",
        reinterpret_cast<void*>(g_airBase + AirRva::CallPropertyBinding));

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
    }

    Log("\n============================================================\n");
    Log("[=] unique instance Traits:       %u\n", g_uniqueClasses);
    Log("[=] classes with cached bindings: %u\n", g_classesWithBindings);
    Log("[=] cache unavailable:            %u\n", g_classesWithoutCachedBindings);
    Log("[=] filtered out (movie):         %u\n", g_filteredClasses);
    Log("[=] TraitsBindings C++ vtable:    %p\n",
        reinterpret_cast<void*>(g_traitsBindingsVtable));
    Log("============================================================\n");
    Log("[+] Runtime bridge is bound but execution is disabled until an AVM-thread hook registers the thread.\n");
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
