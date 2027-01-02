"""Addresses of proved code in a linked ELF, as the Lean checkers verify them.

`inspect_elf` runs `check-linked-elf-{x64,arm}` on the ELF, which fails unless the linked bytes are
the proved bytes, and reads the addresses it prints. The size of each function and the expected
`.rodata` bytes (the round constants and, on AArch64, the framed context)
come from the reference object assembled from `rustc/asm/sphincs-<arch>.s`. On
x86-64, the instruction sizes come from `llvm-objdump` on the linked ELF, with the `nop`s of one
alignment directive merged into one site, as Kraken's `.nopalign` is one directive.
"""

import importlib.util
import pathlib
import re
import struct
import subprocess
import tempfile

RUN_DIR = pathlib.Path(__file__).resolve().parent
PKG_DIR = RUN_DIR.parent

WRAPPER_FUNCS = ("sphincs_verify_bool", "sphincs_verify_checked")
CORE_FUNC_COUNT = 9
# The `.rodata` tables by byte length, as `check-linked-elf-*` prints them: the 24 Keccak-f round
# constants and (AArch64 only) the 20-byte framed context.
RC_LEN, FRAME_LEN = 192, 20
ARCH_SUFFIX = {"x86_64": "x64", "aarch64": "arm"}
ARCH_NS = {"x86_64": "X64", "aarch64": "Arm"}


# The `.rodata` tables per architecture.
TABLES = {"x86_64": ("rc",), "aarch64": ("rc", "frame")}


def statement_sizes(arch):
    """The sizes of `SphincsAsm.Statement.<arch>` that the checks use, evaluated by `lake env lean` in the
    built project: `pk`, `msg` and `sig` (bytes), `stack` (`sphincsStackSize`) and `wrapper_stack`
    (`wrapperStackSize`)."""
    ns = "SphincsAsm.Statement"
    names = [f"{ns}.pkSize", f"{ns}.msgSize", f"{ns}.sigSize", f"{ns}.{ARCH_NS[arch]}.sphincsStackSize",
             f"{ns}.{ARCH_NS[arch]}.wrapperStackSize"]
    src = f"import Bridge.{ns}.{ARCH_NS[arch]}\n#eval IO.println s!\"{' '.join('{' + n + '}' for n in names)}\"\n"
    with tempfile.TemporaryDirectory() as td:
        f = pathlib.Path(td) / "sizes.lean"
        f.write_text(src)
        out = subprocess.run(["lake", "env", "lean", str(f)], cwd=PKG_DIR, capture_output=True, text=True, check=True)
    pk, msg, sig, stack, wrapper = map(int, out.stdout.split())
    return {"pk": pk, "msg": msg, "sig": sig, "stack": stack, "wrapper_stack": wrapper}


def load_compare():
    spec = importlib.util.spec_from_file_location("compare", PKG_DIR / "ingest/compare.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def checker_bin(arch, *, vm=False):
    family = "check-linked-elf-vm" if vm else "check-linked-elf"
    name = f"{family}-{ARCH_SUFFIX[arch]}"
    project = PKG_DIR.with_name("lean_vm_asm") if vm else PKG_DIR
    path = project / ".lake/build/bin" / name
    if vm and not path.is_file():
        raise SystemExit(f"missing {path}; build {name} with formal/lake-build.py first")
    if not path.exists():
        subprocess.run(["lake", "build", name], cwd=PKG_DIR, check=True)
    return path


def checked_layout(arch, elf_path, checker_args=(), *, vm=False, checker=None):
    """Run the Lean checker (leanSPHINCS's, or with `vm` the leanVM verifier's), returning its named
    code, rodata (address and size) and GOT. Fails if the checker rejects the ELF."""
    checker = pathlib.Path(checker).resolve() if checker else checker_bin(arch, vm=vm)
    res = subprocess.run([str(checker), *checker_args, str(elf_path)], capture_output=True, text=True)
    if res.returncode != 0:
        raise SystemExit(f"{checker.name} rejected {elf_path}:\n{res.stdout}{res.stderr}")
    code, rodata, got = {}, {}, {}
    for line in res.stdout.splitlines():
        m = re.match(r"^\s+(code|rodata|got)\s+(\S+):\s+(0x[0-9a-fA-F]+)(?:\s+\((\d+) B\))?$", line)
        if not m:
            continue
        kind, name, va = m.group(1), m.group(2), int(m.group(3), 16)
        if kind == "code":
            code[name] = va
        elif kind == "rodata":
            rodata[name] = (va, int(m.group(4)))
        else:
            got[name] = va
    return code, rodata, got


def run_checker(arch, elf_path, checker_args=()):
    """The checker's addresses, with rodata keyed by byte length."""
    code, rodata, got = checked_layout(arch, elf_path, checker_args)
    return code, {size: va for va, size in rodata.values()}, got


def reference(arch, clang, asm_path=None):
    """Function sizes and the `.rodata` tables (`TABLES`) of the reference object."""
    asm_path = pathlib.Path(asm_path) if asm_path else PKG_DIR.parents[1] / f"Bridge/rustc/asm/sphincs-{arch}.s"
    cmp = load_compare()
    with tempfile.TemporaryDirectory() as tmp:
        obj = pathlib.Path(tmp) / "ref.o"
        subprocess.run([clang, f"--target={arch}-unknown-linux-musl", "-c", str(asm_path), "-o", str(obj)], check=True)
        ref = cmp.Elf(str(obj))
    sizes = {}
    for name, shndx in ref.functions().items():
        sym = [s for s in ref.syms if s["name"] == name and s["shndx"] == shndx and s["value"] == 0]
        sizes[name] = sym[0]["size"] if sym and sym[0]["size"] else ref.secs[shndx]["size"]
    tables = {}
    for s in ref.secs:
        n = len(s["data"])
        if n == RC_LEN and struct.unpack_from("<Q", s["data"], 0)[0] == 1:
            tables["rc"] = s["data"]
        elif n == FRAME_LEN and arch == "aarch64" and b"leanSPHINCS:" in s["data"]:
            tables["frame"] = s["data"]
    want = TABLES[arch]
    missing = [k for k in want if k not in tables]
    if missing:
        raise SystemExit(f"no {', '.join(missing)} table in the object of {asm_path}")
    return sizes, tables


def x64_instr_sizes(elf_path, vaddr, size, objdump):
    """The byte size of each instruction site of the function at `vaddr`."""
    out = subprocess.check_output(
        [objdump, "-d", f"--start-address={vaddr:#x}", f"--stop-address={vaddr + size:#x}", str(elf_path)],
        text=True,
    )
    merged = []
    for line in out.splitlines():
        m = re.match(r"^\s*([0-9a-f]+):\s+((?:[0-9a-f]{2}\s)+)\s*(.*)$", line)
        if not m:
            continue
        nbytes = len(m.group(2).split())
        text = m.group(3).strip()
        is_nop = text.startswith("nop") or text.startswith("data16 nop")
        if is_nop and merged and merged[-1][1]:
            merged[-1] = (merged[-1][0] + nbytes, True)
        else:
            merged.append((nbytes, is_nop))
    sizes = [n for n, _ in merged]
    if sum(sizes) != size:
        raise SystemExit(f"x86-64 disassembly size mismatch at {vaddr:#x}: sum={sum(sizes)} != size={size}")
    return sizes


def inspect_elf(arch, elf_path, clang, objdump, checker_args=(), asm_path=None):
    """The checked layout of the nine proved core functions in `elf_path`.

    Returns `(funcs, rodata, got_slots, fn_sizes, wrappers, tables)`: `funcs` maps each core
    function (every code entry the checker prints but the wrappers) to `(vaddr, size)`, `rodata`
    the tables `rc` (and `frame` on AArch64) to their vaddrs, `got_slots` (on x86-64) each
    GOT-called function to its slot, `fn_sizes` (on x86-64) each core function to its instruction
    sizes, `wrappers` each checked wrapper to its vaddr, and `tables` holds the expected bytes of
    the rodata tables."""
    code, ro, got = run_checker(arch, elf_path, checker_args)
    sizes, tables = reference(arch, clang, asm_path)
    funcs = {name: (code[name], sizes[name]) for name in code if name not in WRAPPER_FUNCS}
    if len(funcs) != CORE_FUNC_COUNT:
        raise SystemExit(f"expected {CORE_FUNC_COUNT} core functions, the checker printed {sorted(funcs)}")
    rodata = {k: ro[len(v)] for k, v in tables.items()}
    wrappers = {name: code[name] for name in WRAPPER_FUNCS if name in code}
    got_slots = {name: got[name] for name in ("memcpy", "memset") if name in got}
    fn_sizes = {}
    if arch == "x86_64":
        for name, (vaddr, size) in funcs.items():
            fn_sizes[name] = x64_instr_sizes(elf_path, vaddr, size, objdump)
    return funcs, rodata, got_slots, fn_sizes, wrappers, tables


def elf_type(elf_path):
    """`(e_type, e_machine, first PT_LOAD vaddr - offset)` of a little-endian ELF64 file."""
    data = pathlib.Path(elf_path).read_bytes()
    if data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1:
        raise SystemExit(f"not a 64-bit little-endian ELF: {elf_path}")
    etype, machine, _, _, phoff, _, _, _, phentsize, phnum = struct.unpack_from("<HHIQQQIHHH", data, 16)
    for i in range(phnum):
        p_type, _, p_offset, p_vaddr = struct.unpack_from("<IIQQ", data, phoff + i * phentsize)
        if p_type == 1:
            return etype, machine, p_vaddr - p_offset
    raise SystemExit(f"no PT_LOAD segment in {elf_path}")


def site_names(funcs, fn_sizes, arch):
    """Each instruction site of the core functions: vaddr -> `symbol+0xoffset`."""
    out = {}
    for name, (vaddr, size) in funcs.items():
        steps = fn_sizes[name] if arch == "x86_64" else [4] * (size // 4)
        off = 0
        for n in steps:
            out[vaddr + off] = f"{name}+{off:#x}"
            off += n
    return out


def check_sites(path, all_sites, executed, update=False):
    """Compares the sites of `all_sites` (vaddr -> name) that `executed` misses with the committed
    list at `path`: one name per line, after comment lines that start with `#`. Fails on any
    difference. With `update`, writes the list instead, keeping the comment lines."""
    path = pathlib.Path(path)
    missed = sorted((n for va, n in all_sites.items() if va not in executed), key=site_key)
    lines = path.read_text().splitlines() if path.exists() else []
    if update:
        header = [l for l in lines if l.startswith("#")]
        path.write_text("".join(f"{l}\n" for l in header + missed))
        print(f"wrote {len(missed)} unexecuted sites to {path}")
        return len(missed)
    want = [l.strip() for l in lines if l.strip() and not l.startswith("#")]
    if missed != sorted(want, key=site_key):
        gained = sorted(set(want) - set(missed), key=site_key)
        lost = sorted(set(missed) - set(want), key=site_key)
        raise SystemExit(
            f"executed sites differ from {path}:\n"
            f"  newly unexecuted ({len(lost)}): {lost}\n"
            f"  newly executed ({len(gained)}): {gained}"
        )
    print(f"OK coverage: {len(all_sites) - len(missed)}/{len(all_sites)} sites executed, "
          f"{len(missed)} unexecuted as listed in {path.name}")
    return len(missed)


def site_key(name):
    sym, off = name.rsplit("+", 1)
    return sym, int(off, 16)
