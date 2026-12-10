#!/usr/bin/env python3
"""Write the per-function files of `SphincsAsm/Witness/BytesArm/` from a static AArch64 ELF.

  python3 -I run/bytes_arm_witness.py ELF CODE_ADDRS RODATA_ADDRS OUT_DIR

`ELF` is a static AArch64 link of `sphincs_verify` (`run/empirical-check.sh` builds one), and
`CODE_ADDRS` and `RODATA_ADDRS` are the comma-separated addresses that `run-bytes-arm ELF` prints for
it: the nine functions, then the three tables and the six labels of `NativeRustcArm.deadLabels`.

The script writes the bytes of the file (`Elf.lean`) and, for each function, its bytes, one theorem per chunk of `CHUNK` directives that the
Lean kernel checks with `matchArmChunk`, and the theorem that `matchArmProgram` accepts the bytes.
The kernel checks every theorem: a wrong byte or address here fails the build.
"""

import struct
import sys

CHUNK = 32          # directives per chunk
PER_FILE = 10       # chunks per file

# (short name, the program, its directives, its instructions): `closedSpec.codeFns`, in order.
FNS = [
    ("verify", "Sphincs.SphincsVerify.code", 1506, 1486),
    ("memcpy", "Common.Memcpy.code", 24, 19),
    ("memset", "Common.Memset.code", 24, 19),
    ("keccakF", "Common.KeccakF.code", 230, 228),
    ("update", "Common.Update.code", 95, 90),
    ("finalize", "Common.Finalize.code", 104, 101),
    ("hash", "Common.Hash.code", 60, 59),
    ("wots", "Sphincs.WotsLeaf.code", 893, 876),
    ("tree", "Sphincs.TreeFold.code", 94, 92),
]

NS = "SphincsAsm.Witness.BytesArm"
OPEN = ("open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine\n"
        "open NativeRustc.Binary.Arm SphincsAsm.Statement.BytesArm\n")


def segments(elf: bytes):
    phoff = struct.unpack_from("<Q", elf, 0x20)[0]
    phentsize, phnum = struct.unpack_from("<HH", elf, 0x36)
    out = []
    for i in range(phnum):
        t, _fl, off, va, _pa, fsz, _msz, _al = struct.unpack_from("<IIQQQQQQ", elf, phoff + i * phentsize)
        if t == 1:
            out.append((va, off, fsz))
    return out


def read(elf: bytes, segs, va: int, n: int) -> bytes:
    for v, o, f in segs:
        if v <= va and va + n <= v + f:
            return elf[o + va - v:o + va - v + n]
    raise SystemExit(f"address {va:#x} is in no loaded segment")


def header(imports, doc):
    return ("module\n\n" + "".join(f"public import {m}\n" for m in imports) + "\n/-!\n" + doc +
            "\nWritten by `run/bytes_arm_witness.py`.\n-/\n\n@[expose] public section\n\nnamespace " + NS +
            "\n\n" + OPEN + "\n")


FOOTER = "\nend " + NS + "\n\nend\n"


def main() -> None:
    elf_path, code_s, rodata_s, out = sys.argv[1:5]
    elf = open(elf_path, "rb").read()
    segs = segments(elf)
    code = [int(x, 0) for x in code_s.split(",")]
    rodata = [int(x, 0) for x in rodata_s.split(",")]
    assert len(code) == len(FNS)

    with open(f"{out}/Layout.lean", "w") as f:
        f.write(header(["SphincsAsm.BytesArm"],
                       "# The layout of a static AArch64 link of `sphincs_verify`\n"))
        f.write("/-- The layout that `run-bytes-arm` finds in the static AArch64 ELF. -/\n"
                "def lay : ArmElfLayout where\n"
                f"  codeAddrs := [{', '.join(map(str, code))}]\n"
                f"  rodataAddrs := [{', '.join(map(str, rodata))}]\n\n"
                "/-- The layout passes the structural checks. -/\n"
                "theorem lay_structuralOk : lay.structuralOk closedSpec = true := by decide +kernel\n\n"
                "/-- The label table of the layout. -/\n"
                "abbrev lk : Label → Option Nat := tableLookup (lay.labelTable closedSpec)\n")
        f.write(FOOTER)

    # The file as the functions' bytes with the bytes between them, in file order, so that each
    # function's slice of the file follows from a lemma about `++` and the kernel does not index
    # into the whole file.
    def file_off(va: int) -> int:
        for v, o, f in segs:
            if v <= va < v + f:
                return o + va - v
        raise SystemExit(f"address {va:#x} is in no loaded segment")
    order = sorted(range(len(FNS)), key=lambda i: code[i])
    parts, pos, gaps = [], 0, []
    for i in order:
        off = file_off(code[i])
        assert off >= pos, "functions overlap"
        if off > pos:
            gaps.append(elf[pos:off])
            parts.append(f"elfGap{len(gaps) - 1}")
        parts.append(f"{FNS[i][0]}Bytes")
        pos = off + 4 * FNS[i][3]
    if pos < len(elf):
        gaps.append(elf[pos:])
        parts.append(f"elfGap{len(gaps) - 1}")
    with open(f"{out}/Elf.lean", "w") as f:
        f.write(header([f"{NS}.F{i}Bytes" for i in range(len(FNS))] + ["Elf.Arm.Loader"],
                       "# The bytes of the ELF file\n\nThe file is the bytes of the nine functions "
                       "(`F0Bytes` to `F8Bytes`) and the bytes between them,\nin file order.\n"))
        f.write("open NativeRustc.Binary.Elf64\n\n")
        for k, g in enumerate(gaps):
            f.write(f"/-- {len(g)} bytes of the file that are in none of the nine functions. -/\n"
                    f"def elfGap{k} : ByteArray := ⟨#[{', '.join(map(str, g))}]⟩\n\n")
        f.write(f"/-- The {len(elf)} bytes of the file. -/\n"
                f"def elfBytes : ByteArray :=\n  {' ++ '.join(parts)}\n\n")
        f.write("/-- The middle of three byte arrays is a slice of the three. -/\n"
                "theorem sliceBytes_mid (pre mid post : ByteArray) :\n"
                "    sliceBytes (pre ++ (mid ++ post)) pre.size mid.size = some mid := by\n"
                "  have h : pre.size + mid.size ≤ (pre ++ (mid ++ post)).size := by\n"
                "    simp only [ByteArray.size_append]\n"
                "    omega\n"
                "  simp only [sliceBytes, h, ↓reduceIte, Option.some.injEq]\n"
                "  rw [← ByteArray.append_assoc, ByteArray.extract_append]\n"
                "  simp [ByteArray.size_append]\n"
                "  have h2 := ByteArray.extract_append_size_add (a := pre) (b := mid) (i := 0) (j := mid.size)\n"
                "  rw [Nat.add_zero, ByteArray.extract_zero_size] at h2\n"
                "  exact h2\n\n")
        for i in order:
            name = FNS[i][0]
            k = parts.index(f"{name}Bytes")
            assert 0 < k < len(parts) - 1, "a function at the start or the end of the file"
            pre = " ++ ".join(parts[:k])
            post = " ++ ".join(parts[k + 1:])
            f.write(f"/-- The bytes of the file before `{name}Bytes`. -/\n"
                    f"def {name}Pre : ByteArray :=\n  {pre}\n\n"
                    f"/-- The bytes of the file after `{name}Bytes`. -/\n"
                    f"def {name}Post : ByteArray :=\n  {post}\n\n"
                    "set_option maxRecDepth 1000000 in\n"
                    f"theorem {name}Pre_size : {name}Pre.size = {file_off(code[i])} := by decide +kernel\n\n"
                    f"/-- The file holds `{name}Bytes` at the file offset {file_off(code[i])}. -/\n"
                    f"theorem {name}_slice : sliceBytes elfBytes {file_off(code[i])} {name}Bytes.size = some {name}Bytes := by\n"
                    f"  have h : elfBytes = {name}Pre ++ ({name}Bytes ++ {name}Post) := by\n"
                    f"    simp only [elfBytes, {name}Pre, {name}Post, ByteArray.append_assoc]\n"
                    f"  rw [h, ← {name}Pre_size]\n"
                    f"  exact sliceBytes_mid _ _ _\n\n")
        f.write("set_option maxRecDepth 1000000 in\n"
                f"theorem elfBytes_size : elfBytes.size = {len(elf)} := by decide +kernel\n")
        f.write(FOOTER)

    for i, (name, prog, ndir, ninstr) in enumerate(FNS):
        b = read(elf, segs, code[i], 4 * ninstr)
        m = (ndir + CHUNK - 1) // CHUNK
        with open(f"{out}/F{i}Bytes.lean", "w") as f:
            f.write(header([NS + ".Layout"], f"# The bytes of `{prog}` in the ELF\n"))
            f.write(f"/-- The {len(b)} bytes at {code[i]:#x}. -/\n"
                    f"def {name}Bytes : ByteArray := ⟨#[{', '.join(map(str, b))}]⟩\n\n"
                    f"/-- The address of the bytes. -/\nabbrev {name}Addr : Nat := {code[i]}\n\n"
                    "set_option maxRecDepth 100000 in\n"
                    f"theorem {name}_size : {name}Bytes.size = {len(b)} := by decide +kernel\n\n"
                    "set_option maxRecDepth 100000 in\n"
                    f"theorem {name}_count : {name}Bytes.size = countArmInstrs {prog} * 4 := by decide +kernel\n\n"
                    "set_option maxRecDepth 100000 in\n"
                    f"theorem {name}_len : ({prog}).length ≤ {m} * {CHUNK} := by decide +kernel\n")
            f.write(FOOTER)
        parts = []
        for j, lo in enumerate(range(0, m, PER_FILE)):
            parts.append(f"{NS}.F{i}P{j}")
            with open(f"{out}/F{i}P{j}.lean", "w") as f:
                f.write(header([f"{NS}.F{i}Bytes"], f"# Chunks of `{prog}` against its bytes\n"))
                for k in range(lo, min(lo + PER_FILE, m)):
                    f.write("set_option maxRecDepth 100000 in\n"
                            f"theorem {name}_chunk{k} : matchArmChunk {name}Bytes {name}Addr {prog} lk {CHUNK} {k} = true := by\n"
                            "  decide +kernel\n\n")
                f.write(FOOTER.lstrip("\n"))
        with open(f"{out}/F{i}.lean", "w") as f:
            f.write(header(parts + ["Elf.Arm.ByteMachine.Match"], f"# `matchArmProgram` accepts the bytes of `{prog}`\n"))
            f.write(f"/-- `matchArmProgram` accepts the bytes of `{prog}` at their address, under the label table\n"
                    "of the layout, with no label left unresolved and no relaxed `ADRP` pair. -/\n"
                    f"theorem {name}_ok :\n"
                    f"    matchArmProgram {name}Bytes {name}Addr {prog} lk (fun _ => false) false = .ok () :=\n"
                    f"  matchArmStrict_iff.mp <| matchArmStrict_of_chunks {CHUNK} {m} {name}_count {name}_len fun k hk =>\n"
                    "    match k, hk with\n")
            for k in range(m):
                f.write(f"    | {k}, _ => {name}_chunk{k}\n")
            f.write(f"    | k + {m}, h => absurd h (by omega)\n")
            f.write(FOOTER)


if __name__ == "__main__":
    main()
