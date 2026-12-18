#!/usr/bin/env python3
"""The alignment directives inside the functions of a rustc assembly file that pad zero bytes.

Usage: zero_aligns.py ASM TARGET-ARCH WRITER [CLANG]   (TARGET-ARCH: x86_64 or aarch64)

Prints, for each function, a line `SYMBOL COUNT ZERO,...`: the number of its body `.p2align`
directives (between `SYMBOL:` and its `.Lfunc_end`), and the zero-based indices of those that pad
zero bytes when the assembler lays the function out from the start of its own section. The
function's section is aligned at least as strictly as each of its `.p2align`s, so the padding
does not depend on where the linker places the section. A function without such a directive is
not listed. The ingestion (`RustcIngest`) drops the listed directives. The header names WRITER, the
`wrappers.sh` that commits the output (`Proofs/lean_sig_asm/ingest/wrappers.sh` or
`Proofs/lean_vm_asm/ingest/wrappers.sh`) and that, under `--check`, derives it again and fails if the
committed file differs.
"""
import pathlib, re, subprocess, sys, tempfile

asm, arch, writer = sys.argv[1], sys.argv[2], sys.argv[3]
clang = sys.argv[4] if len(sys.argv) > 4 else "clang"
lines = pathlib.Path(asm).read_text().split("\n")

out, sites = [], []  # sites: (symbol, index in symbol, marker id)
fn, count = None, {}
for i, raw in enumerate(lines):
    l = raw.strip()
    m = re.match(r"^([A-Za-z_][\w$.]*):$", l)
    if m and not m.group(1).startswith(".L") and i + 1 < len(lines) and lines[i + 1].strip().startswith(".Lfunc_begin"):
        fn = m.group(1)
        count[fn] = 0
    elif l.startswith(".Lfunc_end"):
        fn = None
    if fn and re.match(r"^\.p2align\b", l):
        k = len(sites)
        sites.append((fn, count[fn], k, l))
        count[fn] += 1
        out += [f"ZA{k}s:", raw, f"ZA{k}e:"]
    else:
        out.append(raw)

with tempfile.TemporaryDirectory() as t:
    src, obj = pathlib.Path(t) / "a.s", pathlib.Path(t) / "a.o"
    src.write_text("\n".join(out))
    subprocess.run([clang, f"--target={arch}-unknown-linux-musl", "-c", str(src), "-o", str(obj)], check=True)
    syms = subprocess.run(["llvm-objdump", "-t", str(obj)], capture_output=True, text=True, check=True).stdout
    secs = subprocess.run(["llvm-readelf", "-S", "-W", str(obj)], capture_output=True, text=True, check=True).stdout

where = {}
for l in syms.splitlines():
    m = re.match(r"^([0-9a-f]+)\s+\S+\s+(?:\S\s+)?(\S+)\s+[0-9a-f]+\s+(ZA\d+[se])$", l)
    if m:
        where[m.group(3)] = (int(m.group(1), 16), m.group(2))
align = {}
for l in secs.splitlines():
    m = re.match(r"^\s*\[\s*\d+\]\s+(\S+)\s+\S+\s+[0-9a-f]+\s+[0-9a-f]+\s+[0-9a-f]+\s+\S+\s+\S*\s+\d+\s+\d+\s+(\d+)$", l)
    if m:
        align[m.group(1)] = int(m.group(2))

zeros = {}
for fn, idx, k, l in sites:
    if f"ZA{k}s" not in where or f"ZA{k}e" not in where:
        sys.exit(f"{fn}: the offset of its alignment directive {idx} is not in the object")
    (s, sec), (e, sec2) = where[f"ZA{k}s"], where[f"ZA{k}e"]
    if sec != sec2:
        sys.exit(f"{fn}: alignment directive {idx} straddles sections")
    arg = l.split(None, 1)[1].split(",")[0].strip()
    if not arg.isdigit():
        sys.exit(f"{fn}: unsupported alignment {l}")
    if align.get(sec, 0) < 2 ** int(arg):
        sys.exit(f"{fn}: section {sec} is aligned {align.get(sec)}, less than {l}")
    if e == s:
        zeros.setdefault(fn, []).append(idx)
print(f"# Written by {writer} from zero_aligns.py; `wrappers.sh --check` fails when it is stale.")
print("# SYMBOL COUNT ZERO-PAD-INDICES: a function's body alignment directives, and those that pad zero bytes.")
for fn, c in count.items():
    if c:
        print(f"{fn} {c} {','.join(map(str, zeros.get(fn, []))) or '-'}")
