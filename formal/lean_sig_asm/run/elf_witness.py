#!/usr/bin/env python3
"""Generate a concrete Lean 4 `Host` witness from a linked Linux ELF binary.

Usage:
  elf_witness.py --arch {x86_64,aarch64} [--scheme {sphincs,xmss}, default xmss] --elf PATH --out PATH [options]

Verifies the linked ELF against the proved assembly of the scheme (reusing `check-linked-elf.py`),
extracts exact virtual addresses, per-instruction byte sizes, `.rodata` addresses, and (on x86-64)
GOT slot addresses, and emits a standalone Lean module that:
  1. Constructs a concrete Kraken `Host` instance from the real linked ELF's address-sorted
     sections separated by `.word` gap fillers (8 for leanSPHINCS, 7 for leanXMSS,
     optionally shifted by a live ASLR `--load-bias` or `--snapshot` JSON).
  2. Discharges `addr_determines_offset` and the six `Placed` hypotheses.
  3. Instantiates `SphincsVerifier.verify_correct` and `SphincsVerifier.verify_confined`
     (`XmssVerifier.` with `--scheme xmss`) on the real linked ELF.
  4. Exhibits concrete `MachineData` non-vacuity witnesses (from `--snapshot`, `--kat-hex`,
     or default synthetic state) and optional adversarial `--edge-layouts` witnesses
     (aliased buffers, exact `2^64` boundaries, zero-gap adjacency, and unaligned x86-64 stack).
"""

import argparse
import importlib.util
import json
import os
import pathlib
import re
import struct
import subprocess
import sys
import tempfile


def load_checker():
    checker_path = pathlib.Path(__file__).resolve().with_name("check-linked-elf.py")
    spec = importlib.util.spec_from_file_location("check_linked_elf", checker_path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def extract_x64_instr_sizes(elf_path, vaddr, rsize, objdump):
    """Return merged per-instruction byte sizes matching Kraken's `.nopalign` directives."""
    out = subprocess.check_output(
        [
            objdump,
            "-d",
            f"--start-address={vaddr:#x}",
            f"--stop-address={vaddr + rsize:#x}",
            str(elf_path),
        ],
        text=True,
    )
    raw = []
    for line in out.splitlines():
        m = re.match(r"^\s*([0-9a-f]+):\s+((?:[0-9a-f]{2}\s)+)\s*(.*)$", line)
        if m:
            nbytes = len(m.group(2).split())
            text = m.group(3).strip()
            is_nop = text.startswith("nop") or text.startswith("data16 nop")
            raw.append((nbytes, is_nop))
    # Merge consecutive nop instructions emitted by a single `.p2align` directive.
    merged = []
    for nbytes, is_nop in raw:
        if is_nop and merged and merged[-1][1]:
            merged[-1] = (merged[-1][0] + nbytes, True)
        else:
            merged.append((nbytes, is_nop))
    sizes = [n for n, _ in merged]
    if sum(sizes) != rsize:
        raise SystemExit(f"x86-64 disassembly size mismatch at {vaddr:#x}: sum={sum(sizes)} != rsize={rsize}")
    return sizes


def count_instr_directives(asm_lines, name):
    """The `.instr` directives the ingest makes of function `name`: its instructions and its
    in-body `.p2align`s (Kraken `.align`), from its label to its `.Lfunc_end` label."""
    try:
        start = asm_lines.index(f"{name}:")
    except ValueError:
        raise SystemExit(f"no label {name}: in the reference assembly")
    count = 0
    for line in asm_lines[start + 1 :]:
        s = line.split("#", 1)[0].strip()
        if s.startswith(".Lfunc_end"):
            return count
        if s and not s.endswith(":") and (not s.startswith(".") or s.startswith(".p2align")):
            count += 1
    raise SystemExit(f"{name}: no .Lfunc_end label in the reference assembly")


def inspect_elf(cle, arch, asm_path, elf_path, clang, objdump, scheme="sphincs"):
    target = f"{arch}-unknown-linux-musl"
    with tempfile.TemporaryDirectory() as tmp:
        ref_obj = pathlib.Path(tmp) / f"ref-{arch}.o"
        subprocess.run(
            [clang, f"--target={target}", "-c", str(asm_path), "-o", str(ref_obj)],
            check=True,
        )
        ref = cle.Elf(ref_obj)
        linked = cle.Elf(elf_path)
        checked = cle.SCHEMES[scheme]
        if not cle.check_linked_elf(ref, linked, **checked):
            raise SystemExit(f"check-linked-elf.py rejected {elf_path}")

        entry_syms = [s for s in linked.syms if s["name"] == checked["entry"] and s["shndx"] != cle.SHN_UNDEF]
        entry_vaddr = entry_syms[0]["value"]
        ref_fns = ref.ref_functions()

        rc_shndx = None
        lh_shndx = None
        for idx, s in enumerate(ref.secs):
            if len(s["data"]) == 24 and struct.unpack("<3Q", s["data"]) == (8, 8, 10):
                lh_shndx = idx
            if len(s["data"]) == 192 and struct.unpack_from("<Q", s["data"], 0)[0] == 1:
                rc_shndx = idx
        if rc_shndx is None or (SCHEMES[scheme]["layer_heights"] and lh_shndx is None):
            raise SystemExit("failed to identify roundConstants / layerHeights rodata sections in ref.o")

        funcs = {}
        rodata = {}
        got_slots = {}

        def visit_func(name, vaddr):
            if name.endswith(cle.PANIC_SUFFIXES) or name in funcs:
                return
            shndx = ref_fns[name]
            rsym = [s for s in ref.syms if s["name"] == name and s["shndx"] == shndx and s["value"] == 0]
            rbytes_full = ref.secs[shndx]["data"]
            rsize = rsym[0]["size"] if rsym and rsym[0]["size"] else len(rbytes_full)
            rrels = {o: entries for o, entries in ref.sec_relocs.get(shndx, {}).items() if o < rsize}
            lbytes, _ = linked.read_vaddr(vaddr, rsize)
            funcs[name] = (vaddr, rsize)

            if arch == "x86_64":
                for off, entries in sorted(rrels.items()):
                    rtype, symidx, addend = entries[0]
                    disp32, = struct.unpack_from("<i", lbytes, off)
                    target_info = ref.ref_target(symidx, addend)
                    if rtype in (cle.R_X86_64_GOTPCREL, cle.R_X86_64_GOTPCRELX, cle.R_X86_64_REX_GOTPCRELX):
                        callee = target_info[1]
                        got_vaddr = vaddr + off + disp32 - addend
                        if linked.etype == cle.ET_DYN:
                            _, _, target_vaddr = linked.dyn_relocs[got_vaddr]
                        else:
                            slot_bytes, _ = linked.read_vaddr(got_vaddr, 8)
                            target_vaddr, = struct.unpack("<Q", slot_bytes)
                        got_slots[callee] = got_vaddr
                        visit_func(callee, target_vaddr)
                    elif rtype in (cle.R_X86_64_PLT32, cle.R_X86_64_PC32):
                        if target_info[0] == "func":
                            visit_func(target_info[1], vaddr + off + disp32 - addend)
                        elif target_info[0] == "data":
                            ref_shndx, sec_off_plus_a = target_info[1], target_info[2]
                            target_vaddr = vaddr + off + 4 + disp32
                            base_vaddr = target_vaddr - (sec_off_plus_a + 4)
                            if ref_shndx == rc_shndx:
                                rodata["rc"] = base_vaddr
                            elif ref_shndx == lh_shndx:
                                rodata["lh"] = base_vaddr
            else:
                adrp_pages = {}
                for off in range(0, len(lbytes), 4):
                    lw, = struct.unpack_from("<I", lbytes, off)
                    entries = rrels.get(off)
                    if not entries:
                        continue
                    rtype, symidx, addend = entries[0]
                    target_info = ref.ref_target(symidx, addend)
                    if rtype in (cle.R_AARCH64_CALL26, cle.R_AARCH64_JUMP26):
                        imm26 = cle.sign_extend(lw & 0x03FFFFFF, 26)
                        visit_func(target_info[1], vaddr + off + imm26 * 4)
                    elif rtype == cle.R_AARCH64_ADR_PREL_PG_HI21:
                        rd = lw & 0x1F
                        immlo = (lw >> 29) & 0x3
                        immhi = (lw >> 5) & 0x7FFFF
                        imm21 = cle.sign_extend((immhi << 2) | immlo, 21)
                        page = ((vaddr + off) & ~0xFFF) + (imm21 << 12)
                        adrp_pages[rd] = (page, target_info)
                    elif rtype in cle.AARCH64_LO12_SHIFT:
                        rn = (lw >> 5) & 0x1F
                        page, _ = adrp_pages[rn]
                        imm12 = (lw >> 10) & 0xFFF
                        target_vaddr = page + (imm12 << cle.AARCH64_LO12_SHIFT[rtype])
                        if target_info[0] == "data":
                            base_vaddr = target_vaddr - target_info[2]
                            if target_info[1] == rc_shndx:
                                rodata["rc"] = base_vaddr
                            elif target_info[1] == lh_shndx:
                                rodata["lh"] = base_vaddr
                        elif target_info[0] == "func":
                            visit_func(target_info[1], target_vaddr)

        visit_func(checked["entry"], entry_vaddr)

        fn_sizes = {}
        if arch == "x86_64":
            asm_lines = pathlib.Path(asm_path).read_text().splitlines()
            for name, (vaddr, rsize) in funcs.items():
                sizes = extract_x64_instr_sizes(elf_path, vaddr, rsize, objdump)
                count = count_instr_directives(asm_lines, name)
                if len(sizes) != count:
                    raise SystemExit(
                        f"{name}: {len(sizes)} instruction sizes in the ELF, {count} instruction directives in {asm_path}"
                    )
                fn_sizes[name] = sizes

        return funcs, rodata, got_slots, fn_sizes


def shift_addresses(funcs, rodata, got_slots, load_bias):
    if load_bias == 0:
        return funcs, rodata, got_slots
    funcs2 = {k: (v + load_bias, sz) for k, (v, sz) in funcs.items()}
    rodata2 = {k: v + load_bias for k, v in rodata.items()}
    got2 = {k: v + load_bias for k, v in got_slots.items()}
    return funcs2, rodata2, got2


def format_byte_defs(prefix, bs, expected_len, chunk_size=32):
    """Emit a 2-level chunked `List UInt8`, length lemma, and `Vector UInt8` without deep literals."""
    if len(bs) != expected_len:
        raise SystemExit(f"{prefix}: expected {expected_len} bytes, got {len(bs)}")
    if bs == b"\x00" * expected_len:
        return (
            f"private def {prefix}List : List UInt8 := List.replicate {expected_len} 0\n"
            f"private theorem {prefix}List_len : {prefix}List.length = {expected_len} := List.length_replicate\n"
            f"private def {prefix}Vec : Vector UInt8 {expected_len} := Vector.replicate {expected_len} 0\n"
            f"private theorem {prefix}Vec_toList : {prefix}Vec.toList = {prefix}List := by simp [{prefix}Vec, {prefix}List]\n"
        )
    if len(bs) <= chunk_size:
        items = ", ".join(str(b) for b in bs)
        return (
            f"private def {prefix}List : List UInt8 := [{items}]\n"
            f"private theorem {prefix}List_len : {prefix}List.length = {expected_len} := rfl\n"
            f"private def {prefix}Vec : Vector UInt8 {expected_len} :=\n"
            f"  ⟨{prefix}List.toArray, by rw [List.size_toArray]; exact {prefix}List_len⟩\n"
            f"private theorem {prefix}Vec_toList : {prefix}Vec.toList = {prefix}List :=\n"
            f"  List.toList_toArray\n"
        )
    lines = []
    chunk_names = []
    chunk_lens = []
    for idx in range(0, len(bs), chunk_size):
        cid = idx // chunk_size
        cname = f"{prefix}C{cid}"
        chunk = bs[idx : idx + chunk_size]
        items = ", ".join(str(b) for b in chunk)
        lines.append(f"private def {cname} : List UInt8 := [{items}]")
        lines.append(f"private theorem {cname}_len : {cname}.length = {len(chunk)} := rfl")
        chunk_names.append(cname)
        chunk_lens.append(len(chunk))
    group_size = 16
    group_names = []
    for gidx in range(0, len(chunk_names), group_size):
        gid = gidx // group_size
        gname = f"{prefix}G{gid}"
        gchunks = chunk_names[gidx : gidx + group_size]
        gtotal = sum(chunk_lens[gidx : gidx + group_size])
        lines.append(f"private def {gname} : List UInt8 := [{', '.join(gchunks)}].flatten")
        rws = ", ".join(f"{c}_len" for c in gchunks)
        lines.append(
            f"private theorem {gname}_len : {gname}.length = {gtotal} := by\n"
            f"  simp only [{gname}, List.length_flatten, List.map_cons, List.map_nil, {rws}]\n"
            f"  rfl"
        )
        group_names.append(gname)
    lines.append(f"private def {prefix}List : List UInt8 := [{', '.join(group_names)}].flatten")
    grws = ", ".join(f"{g}_len" for g in group_names)
    lines.append(
        f"private theorem {prefix}List_len : {prefix}List.length = {expected_len} := by\n"
        f"  simp only [{prefix}List, List.length_flatten, List.map_cons, List.map_nil, {grws}]\n"
        f"  rfl"
    )
    lines.append(
        f"private def {prefix}Vec : Vector UInt8 {expected_len} :=\n"
        f"  ⟨{prefix}List.toArray, by rw [List.size_toArray]; exact {prefix}List_len⟩"
    )
    lines.append(
        f"private theorem {prefix}Vec_toList : {prefix}Vec.toList = {prefix}List :=\n"
        f"  List.toList_toArray"
    )
    return "\n".join(lines) + "\n"


COMMON_STORE_HELPERS = """
private def storeBytes (d : DataMem) (base : BitVec 64) (bs : List UInt8) : DataMem :=
  (bs.zipIdx).foldl (fun m (b, i) => m.insert (base + BitVec.ofNat 64 i) b) d

private theorem get?_storeBytes_inside (d : DataMem) (base : BitVec 64) (bs : List UInt8)
    (hno : bs.length ≤ 2 ^ 64) {i : Nat} (hi : i < bs.length) :
    (storeBytes d base bs).get? (base + BitVec.ofNat 64 i) = some bs[i] := by
  have hgen : ∀ (l : List (UInt8 × Nat)) (m : DataMem) (p : BitVec 64),
      (∀ x ∈ l, x.2 < 2 ^ 64) → (l.map Prod.snd).Nodup →
      (∀ (b : UInt8) (k : Nat), (b, k) ∈ l → p = base + BitVec.ofNat 64 k →
        (l.foldl (fun acc (b', i') => acc.insert (base + BitVec.ofNat 64 i') b') m).get? p = some b) := by
    intro l
    induction l with
    | nil => intro _ _ _ _ _ _ hmem; cases hmem
    | cons hd tl ih =>
      intro m p hlt hnd b k hmem hp
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with hEq | htl
      · rcases hd with ⟨b', k'⟩
        cases hEq
        subst hp
        have hnot : ∀ x ∈ tl, base + BitVec.ofNat 64 x.2 ≠ base + BitVec.ofNat 64 k := by
          intro x hx heq
          have hbv : BitVec.ofNat 64 x.2 = BitVec.ofNat 64 k := by
            have := congrArg (fun z => z - base) heq
            simpa using this
          have hxlt := hlt x (List.mem_cons_of_mem _ hx)
          have hklt := hlt (b, k) List.mem_cons_self
          have hnat : x.2 = k := by
            have := congrArg BitVec.toNat hbv
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hklt] at this
            exact this
          exact hnd.1 (hnat ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
        have hkeep : ∀ (l' : List (UInt8 × Nat)) (m' : DataMem),
            (∀ x ∈ l', base + BitVec.ofNat 64 x.2 ≠ base + BitVec.ofNat 64 k) →
            (l'.foldl (fun acc (b', i') => acc.insert (base + BitVec.ofNat 64 i') b') m').get?
              (base + BitVec.ofNat 64 k) = m'.get? (base + BitVec.ofNat 64 k) := by
          intro l'
          induction l' with
          | nil => intro _ _; rfl
          | cons y ys ihy =>
            intro m' hy
            simp only [List.foldl_cons]
            rw [ihy _ (fun x hx => hy x (List.mem_cons_of_mem _ hx))]
            simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
            have hne : (base + BitVec.ofNat 64 y.2 == base + BitVec.ofNat 64 k) = false :=
              beq_false_of_ne (hy y List.mem_cons_self)
            simp [hne]
        simp only [List.foldl_cons]
        rw [hkeep tl _ hnot]
        simp [Std.ExtHashMap.get?_eq_getElem?]
      · simp only [List.foldl_cons]
        exact ih _ p (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) hnd.2 b k htl hp
  have hzip_mem : (bs[i], i) ∈ bs.zipIdx := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hi], by simp⟩
  exact hgen bs.zipIdx d (base + BitVec.ofNat 64 i)
    (fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      simp only [List.length_zipIdx] at hj
      simp only [List.getElem_zipIdx, Nat.zero_add]
      omega)
    (by
      rw [show bs.zipIdx.map Prod.snd = List.range bs.length by
        apply List.ext_getElem (by simp)
        intro j h1 h2; simp]
      exact List.nodup_range)
    bs[i] i hzip_mem rfl

private theorem get?_storeBytes_outside (d : DataMem) (base : BitVec 64) (bs : List UInt8)
    (hno : base.toNat + bs.length ≤ 2 ^ 64) {p : BitVec 64}
    (hout : p.toNat < base.toNat ∨ base.toNat + bs.length ≤ p.toNat) :
    (storeBytes d base bs).get? p = d.get? p := by
  have hne : ∀ x ∈ bs.zipIdx, base + BitVec.ofNat 64 x.2 ≠ p := by
    intro x hx heq
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_zipIdx] at hj
    simp only [List.getElem_zipIdx, Nat.zero_add] at heq
    have hnat := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + j < 2 ^ 64)] at hnat
    omega
  have hkeep : ∀ (l : List (UInt8 × Nat)) (m : DataMem),
      (∀ x ∈ l, base + BitVec.ofNat 64 x.2 ≠ p) →
      (l.foldl (fun acc (b', i') => acc.insert (base + BitVec.ofNat 64 i') b') m).get? p = m.get? p := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons y ys ih =>
      intro m hy
      simp only [List.foldl_cons]
      rw [ih _ (fun x hx => hy x (List.mem_cons_of_mem _ hx))]
      simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
      have hbf : (base + BitVec.ofNat 64 y.2 == p) = false := beq_false_of_ne (hy y List.mem_cons_self)
      simp [hbf]
  exact hkeep bs.zipIdx d hne

private def storeZeros (d : DataMem) (base : BitVec 64) (n : Nat) : DataMem :=
  storeBytes d base (List.replicate n 0)

private theorem bytesAt_of_storeBytes (d : DataMem) (base : BitVec 64) (bs : List UInt8)
    (hno : bs.length ≤ 2 ^ 64) : BytesAt (storeBytes d base bs) base bs :=
  fun _ hi => get?_storeBytes_inside d base bs hno hi

private theorem bytesAt_of_storeZeros (d : DataMem) (base : BitVec 64) (n : Nat)
    (hno : n ≤ 2 ^ 64) : BytesAt (storeZeros d base n) base (List.replicate n 0) :=
  bytesAt_of_storeBytes d base (List.replicate n 0) (by simpa using hno)

private theorem bytesAt_storeBytes_other {d : DataMem} {a base : BitVec 64} {bs bs' : List UInt8}
    (h : BytesAt d a bs) (hnoA : a.toNat + bs.length ≤ 2 ^ 64)
    (hnoB : base.toNat + bs'.length ≤ 2 ^ 64)
    (hdisj : a.toNat + bs.length ≤ base.toNat ∨ base.toNat + bs'.length ≤ a.toNat) :
    BytesAt (storeBytes d base bs') a bs := by
  intro i hi
  rw [get?_storeBytes_outside d base bs' hnoB (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.toNat + i < 2 ^ 64)]
    omega)]
  exact h i hi

private theorem bytesAt_storeZeros_other {d : DataMem} {a base : BitVec 64} {bs : List UInt8} {n : Nat}
    (h : BytesAt d a bs) (hnoA : a.toNat + bs.length ≤ 2 ^ 64)
    (hnoB : base.toNat + n ≤ 2 ^ 64)
    (hdisj : a.toNat + bs.length ≤ base.toNat ∨ base.toNat + n ≤ a.toNat) :
    BytesAt (storeZeros d base n) a bs :=
  bytesAt_storeBytes_other h hnoA (by simpa using hnoB) (by simpa using hdisj)

private theorem bytesAt_subslice {d : DataMem} {a : BitVec 64} {bs : List UInt8}
    (h : BytesAt d a bs) {off len : Nat} (hle : off + len ≤ bs.length) :
    BytesAt d (a + BitVec.ofNat 64 off) ((bs.drop off).take len) := by
  intro i hi
  have hiLen : i < len := by
    simp only [List.length_take, List.length_drop] at hi; omega
  have hidx : off + i < bs.length := by omega
  have haddr : (a + BitVec.ofNat 64 off) + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (off + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [haddr, h (off + i) hidx]
  simp [List.getElem_take, List.getElem_drop]
"""


KECCAK_FNS = [
    ("_RNvCsndc0WgnAaH_9keccak2568keccak_f", "Common.KeccakF.code", "keccakF"),
    ("_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update", "Common.Update.code", "update"),
    ("_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize", "Common.Finalize.code", "finalize"),
]
MEM_FNS = [("memcpy", "Common.Memcpy.code", "memcpy"), ("memset", "Common.Memset.code", "memset")]

# Per-scheme facts of the end theorems in `NativeRustc{X64,Arm}/{Sphincs,Xmss}.lean`; `lean_sizes`
# adds the sizes those files state. A function is (linked symbol, Lean program, name of its
# `placed_*` theorem); `callees` are those the scheme adds to the five common ones, in the order
# the end theorem binds them (after the verifier).
SCHEMES = {
    "sphincs": dict(
        module="Sphincs",
        ns="SphincsVerifier",
        entry=("sphincs_verify", "Sphincs.SphincsVerify.code", "sphincs"),
        entry_label="Sphincs.SphincsVerify.entryLabel",
        callees=[],
        stack="sphincsStackSize",
        layer_heights=True,
        verify="_root_.Sphincs.verifyWithKeccak",
        disjoint={"x86_64": "SphincsVerifier.Disjoint", "aarch64": "SphincsVerifier.Disjoint"},
        arm_open="open NativeRustcArm NativeRustcArm.SphincsVerifier",
    ),
    "xmss": dict(
        module="Xmss",
        ns="XmssVerifier",
        entry=("xmss_verify", "Xmss.XmssVerify.code", "xmss"),
        entry_label="Xmss.XmssVerify.entryLabel",
        callees=[],
        stack="xmssStackSize",
        layer_heights=False,
        verify="_root_.LeanXmss.verifyWithKeccak",
        disjoint={"x86_64": "XmssVerifier.Disjoint", "aarch64": "XmssVerifier.Disjoint"},
        arm_open="open NativeRustcArm NativeRustcArm.XmssVerifier",
    ),
}


def lean_sizes(S, arch):
    """The scheme's stack and signature sizes, read from the file that states its end theorem."""
    lib = {"x86_64": "NativeRustcX64", "aarch64": "NativeRustcArm"}[arch]
    lean = pathlib.Path(__file__).resolve().parents[1] / lib / f"{S['module']}.lean"
    text = lean.read_text()

    def nat(pattern):
        m = re.search(pattern, text, re.M)
        if not m:
            raise SystemExit(f"{lean}: no match for {pattern}")
        return int(m.group(1))

    return dict(
        stack_size=nat(rf"^theorem {S['stack']}_eq : {S['stack']} = (\d+) := rfl$"),
        sig_size=nat(r"^abbrev sigSize : Nat := (\d+)$"),
    )


def section_fns(S):
    """The scheme's functions in the witness's section order (section `i` holds function `i`)."""
    return MEM_FNS + [S["entry"]] + KECCAK_FNS + S["callees"]


def placed_theorems(S, idx_of):
    return "\n".join(
        f"theorem placed_{name} : Placed {code} (flatOffsetOf realSecs {idx_of[sym]}) :=\n"
        f"  placed_real (m := {idx_of[sym]}) (by decide)"
        for sym, code, name in section_fns(S)
    )


def placement_theorems(S):
    """`placed_*` theorem names in the order the end theorem binds its placements."""
    return [f"placed_{fn[2]}" for fn in [S["entry"]] + S["callees"] + MEM_FNS + KECCAK_FNS]


def lean_comment_safe(text):
    """`text` with no `/-` or `-/`, either of which would open or close a Lean block comment."""
    return re.sub(r"(?<=/)-|(?<=-)/", lambda m: "\\" + m.group(0), str(text))


def st(hyp, args, stmt=None, fn="storeBytes", mid="_ _", pre=""):
    """One store of a `store_chain`: `fn <previous memory> args`, proving `hyp : BytesAt dmem stmt`."""
    return (hyp, fn, args, args if stmt is None else stmt, mid, pre)


def store_chain(p, stores):
    """The data memory `{p}_dmem` built by `stores` in order, and for each store the proof that its
    bytes are still there after the later ones (which the layout keeps apart from it)."""
    n = len(stores)
    other = "bytesAt_storeBytes_other b{} (by omega) (by omega) (by omega)"

    def mem(k):
        return f"{p}_dmem" if k == n else f"{p}_d{k}"

    defs = [f"private def {p}_d0 : DataMem := {{}}"]
    proofs = {}
    for k, (hyp, fn, args, stmt, mid, pre) in enumerate(stores, 1):
        defs.append(f"private def {mem(k)} : DataMem := {fn} {mem(k - 1)} {args}")
        first = ("bytesAt_of_storeZeros" if fn == "storeZeros" else "bytesAt_of_storeBytes") + " _ _ _ (by omega)"
        if k == n:
            proofs[hyp] = f"  have {hyp} : BytesAt {p}_dmem {stmt} :=\n    {first}\n"
            continue
        lines = [f"  have {hyp} : BytesAt {p}_dmem {stmt} := by\n{pre}    have b{k} : BytesAt {mem(k)} {mid} := {first}"]
        lines += [f"    have b{j} : BytesAt {mem(j)} {mid} := {other.format(j - 1)}" for j in range(k + 1, n)]
        lines.append(f"    exact {other.format(n - 1)}")
        proofs[hyp] = "\n".join(lines) + "\n"
    return "\n" + "\n".join(defs) + "\n", proofs


def subslice_proof(p, hyp, reg, expr, off, size):
    """`{p}_{reg}` points `off` bytes into the signature buffer, whose bytes there are `expr`."""
    return f"""  have {hyp} : BytesAt {p}_dmem {p}_{reg}.toBitVec {expr} := by
    have hs := bytesAt_subslice hsigB (off := {off}) (len := {size}) (by rw [hsigListLen]; omega)
    have ha : {p}_{reg}.toBitVec = {p}_sig.toBitVec + BitVec.ofNat 64 {off} := by decide
    rw [ha]; unfold {expr}; exact hs
"""


def emit_x64_case(
    S,
    case_name,
    rc_vaddr,
    lh_vaddr,
    got_memcpy,
    got_memset,
    rsp_addr,
    ret_addr,
    pk_addr,
    msg_addr,
    sig_addr,
    pk_expr,
    msg_expr,
    sig_expr,
    pk_len_thm,
    msg_len_thm,
    sig_len_thm,
    pk_vec_expr,
    msg_vec_expr,
    sig_vec_expr,
    pk_vec_eq,
    msg_vec_eq,
    sig_vec_eq,
    aliased_mode=None,
):
    """Emit a self-contained concrete `MachineData` witness theorem block for x86-64."""
    p = case_name
    stk, stk_size, sig_size = S["stack"], S["stack_size"], S["sig_size"]
    dis = S["disjoint"]["x86_64"]
    lh = lh_vaddr is not None
    stk_low = rsp_addr - stk_size
    stk_lo = f"({p}_rsp.toBitVec - BitVec.ofNat 64 {stk})"
    stack = st("hstackLowB", f"{stk_lo} {stk}", f"{stk_lo}\n      (List.replicate {stk} 0)", fn="storeZeros",
               pre=f"    have hlen : (List.replicate {stk} (0 : UInt8)).length = {stk} := List.length_replicate\n")
    ret = st("hretB", f"{p}_rsp.toBitVec (wordBytes (UInt64.ofBitVec {p}_ret.toBitVec))", mid=f"{p}_rsp.toBitVec _")
    tables = [st("hrcB", f"({rc_vaddr:#x} : BitVec 64) roundConstsBytes")]
    if lh:
        tables.append(st("hlhB", f"({lh_vaddr:#x} : BitVec 64) layerHeightsBytes"))
    pk = st("hpkB", f"{p}_pk.toBitVec {pk_expr}")
    msg = st("hmsgB", f"{p}_msg.toBitVec {msg_expr}")
    sig = st("hsigB", f"{p}_sig.toBitVec {sig_expr}")
    gots = [
        st(hyp, f"({addr:#x} : BitVec 64) {val}", f"({addr:#x} : BitVec 64)\n      {val}")
        for hyp, addr, val in (
            ("hgot1B", got_memcpy, '(Int.toBytes 8 (Labels.label "memcpy").toBitVec.toInt)'),
            ("hgot2B", got_memset, '(Int.toBytes 8 (Labels.label "memset").toBitVec.toInt)'),
        )
    ]
    if aliased_mode is None:
        inputs = [pk, msg, sig]
        dmem_defs, proofs = store_chain(p, [stack, ret] + tables + inputs + gots)
    else:
        pk_off, msg_off = aliased_mode
        inputs = [sig, pk, msg]
        dmem_defs, proofs = store_chain(p, [stack, ret] + tables + [sig] + gots)
        proofs["hpkB"] = subslice_proof(p, "hpkB", "pk", pk_expr, pk_off, "pkSize")
        proofs["hmsgB"] = subslice_proof(p, "hmsgB", "msg", msg_expr, msg_off, "msgSize")
    buf_proofs = "\n" + "".join(proofs[s[0]] for s in [ret, stack] + tables + inputs + gots)
    span = f"({stk} + retAddrSize)"
    lh_prem = f"    ReadOnlyBuf {p}_state.dmem layerHeightsAddr layerHeightsBytes {p}_state {span} ∧\n" if lh else ""
    lh_len = "  have hlhLen : layerHeightsBytes.length = 24 := layerHeightsBytes_length\n" if lh else ""
    lh_nat = f"  have hlhToNat : ({lh_vaddr:#x} : BitVec 64).toNat = {lh_vaddr:#x} := rfl\n" if lh else ""
    lh_goal = f"""  · refine ⟨by rw [hdmem, real_lhAddr]; exact hlhB, by rw [real_lhAddr]; unfold NoWrap; omega,
      by rw [real_lhAddr]; unfold {dis} Apart stackBottomAddr stackBelow; rw [hrsp]; omega⟩
""" if lh else ""
    lh_region = "\n      (layerHeightsAddr, layerHeightsSize)," if lh else ""
    hs = [f"h{i}" for i in range(1, 9 if lh else 8)]
    holes = ", ".join(["?_"] * (len(hs) - 2))
    return f"""
private def {p}_pk : UInt64 := {pk_addr:#x}
private def {p}_msg : UInt64 := {msg_addr:#x}
private def {p}_sig : UInt64 := {sig_addr:#x}
private def {p}_rsp : UInt64 := {rsp_addr:#x}
private def {p}_ret : Int64 := Int64.ofBitVec ({ret_addr:#x} : UInt64).toBitVec
{dmem_defs}
private def {p}_state : MachineData :=
  {{ regs := {{ rsp := {p}_rsp, rdi := {p}_pk, rsi := {p}_msg, rdx := {p}_sig }},
     dmem := {p}_dmem }}

private theorem {p}_premises :
    StackOk {p}_state {stk} ∧
    BytesAt {p}_state.dmem (rspOf {p}_state) (wordBytes (UInt64.ofBitVec {p}_ret.toBitVec)) ∧
    ReadOnlyBuf {p}_state.dmem roundConstsAddr roundConstsBytes {p}_state ({stk} + retAddrSize) ∧
{lh_prem}    ReadOnlyBuf {p}_state.dmem (reg {p}_state .rdi) {pk_vec_expr}.toList {p}_state ({stk} + retAddrSize) ∧
    ReadOnlyBuf {p}_state.dmem (reg {p}_state .rsi) {msg_vec_expr}.toList {p}_state ({stk} + retAddrSize) ∧
    ReadOnlyBuf {p}_state.dmem (reg {p}_state .rdx) {sig_vec_expr}.toList {p}_state ({stk} + retAddrSize) ∧
    GotSlotsOk {p}_state {stk} ["memcpy", "memset"] := by
  have hrcLen : roundConstsBytes.length = 192 := roundConstsSize_eq
{lh_len}  have hgot1Len : (Int.toBytes 8 (Labels.label "memcpy").toBitVec.toInt).length = 8 := Int.toBytes_length _ _
  have hgot2Len : (Int.toBytes 8 (Labels.label "memset").toBitVec.toInt).length = 8 := Int.toBytes_length _ _
  have hretLen : (wordBytes (UInt64.ofBitVec {p}_ret.toBitVec)).length = 8 := by decide
  have hpkListLen : {pk_expr}.length = pkSize := {pk_len_thm}
  have hmsgListLen : {msg_expr}.length = msgSize := {msg_len_thm}
  have hsigListLen : {sig_expr}.length = sigSize := {sig_len_thm}
  have hpkVecEq : {pk_vec_expr}.toList = {pk_expr} := {pk_vec_eq}
  have hmsgVecEq : {msg_vec_expr}.toList = {msg_expr} := {msg_vec_eq}
  have hsigVecEq : {sig_vec_expr}.toList = {sig_expr} := {sig_vec_eq}
  have hdmem : {p}_state.dmem = {p}_dmem := rfl
  have hrsp : rspOf {p}_state = {p}_rsp.toBitVec := rfl
  have hrdi : reg {p}_state .rdi = {p}_pk.toBitVec := rfl
  have hrsi : reg {p}_state .rsi = {p}_msg.toBitVec := rfl
  have hrdx : reg {p}_state .rdx = {p}_sig.toBitVec := rfl
  have hstkToNat : ({p}_rsp.toBitVec - BitVec.ofNat 64 {stk}).toNat = {stk_low:#x} := by
    rw [{stk}_eq]; decide
  have hrspToNat : {p}_rsp.toBitVec.toNat = {rsp_addr:#x} := rfl
  have hpkToNat : {p}_pk.toBitVec.toNat = {pk_addr:#x} := rfl
  have hmsgToNat : {p}_msg.toBitVec.toNat = {msg_addr:#x} := rfl
  have hsigToNat : {p}_sig.toBitVec.toNat = {sig_addr:#x} := rfl
  have hrcToNat : ({rc_vaddr:#x} : BitVec 64).toNat = {rc_vaddr:#x} := rfl
{lh_nat}  have hgot1ToNat : ({got_memcpy:#x} : BitVec 64).toNat = {got_memcpy:#x} := rfl
  have hgot2ToNat : ({got_memset:#x} : BitVec 64).toNat = {got_memset:#x} := rfl
  have hstkSz : {stk} = {stk_size} := {stk}_eq
  have hretSz : retAddrSize = 8 := rfl
  have hpkSz : pkSize = 32 := rfl
  have hmsgSz : msgSize = 32 := rfl
  have hsigSz : sigSize = {sig_size} := rfl
{buf_proofs}
  have hStackOk : StackOk {p}_state {stk} := by
    refine ⟨by rw [hrsp]; omega, by rw [hrsp]; omega, fun i hi => ?_⟩
    rw [hrsp, hdmem]
    by_cases hlt : i < {stk}
    · have hb := hstackLowB i (by simpa using hlt)
      rw [hb]; rfl
    · have hj : i - {stk} < 8 := by omega
      have haddr : ({p}_rsp.toBitVec - BitVec.ofNat 64 {stk}) + BitVec.ofNat 64 i =
          {p}_rsp.toBitVec + BitVec.ofNat 64 (i - {stk}) := by
        have hsplit : BitVec.ofNat 64 i = BitVec.ofNat 64 {stk} + BitVec.ofNat 64 (i - {stk}) := by
          rw [← BitVec.ofNat_add, Nat.add_sub_of_le (by omega)]
        rw [hsplit, ← BitVec.add_assoc, BitVec.sub_add_cancel]
      have hb := hretB (i - {stk}) (by rw [hretLen]; exact hj)
      rw [haddr, hb]; rfl
  refine ⟨hStackOk, by rw [hdmem, hrsp]; exact hretB, {holes}⟩
  · refine ⟨by rw [hdmem, real_rcAddr]; exact hrcB, by rw [real_rcAddr]; unfold NoWrap; omega,
      by rw [real_rcAddr]; unfold {dis} Apart stackBottomAddr stackBelow; rw [hrsp]; omega⟩
{lh_goal}  · refine ⟨by rw [hdmem, hrdi, hpkVecEq]; exact hpkB, by rw [hrdi, hpkVecEq]; unfold NoWrap; omega,
      by rw [hrdi, hpkVecEq]; unfold {dis} Apart stackBottomAddr stackBelow; rw [hrsp]; omega⟩
  · refine ⟨by rw [hdmem, hrsi, hmsgVecEq]; exact hmsgB, by rw [hrsi, hmsgVecEq]; unfold NoWrap; omega,
      by rw [hrsi, hmsgVecEq]; unfold {dis} Apart stackBottomAddr stackBelow; rw [hrsp]; omega⟩
  · refine ⟨by rw [hdmem, hrdx, hsigVecEq]; exact hsigB, by rw [hrdx, hsigVecEq]; unfold NoWrap; omega,
      by rw [hrdx, hsigVecEq]; unfold {dis} Apart stackBottomAddr stackBelow; rw [hrsp]; omega⟩
  · refine ⟨fun l hl => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact ⟨by rw [hdmem]; exact hgot1B, by change NoWrap ({got_memcpy:#x} : BitVec 64) 8; unfold NoWrap; omega,
          by change Apart ({got_memcpy:#x} : BitVec 64) 8 (rspOf {p}_state - BitVec.ofNat 64 {stk}) ({stk} + 8)
             rw [hrsp]; unfold Apart; omega,
          fun _ ha => nomatch ha⟩
      · exact ⟨by rw [hdmem]; exact hgot2B, by change NoWrap ({got_memset:#x} : BitVec 64) 8; unfold NoWrap; omega,
          by change Apart ({got_memset:#x} : BitVec 64) 8 (rspOf {p}_state - BitVec.ofNat 64 {stk}) ({stk} + 8)
             rw [hrsp]; unfold Apart; omega,
          fun _ ha => nomatch ha⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.Pairwise.nil, and_true, forall_eq]
      refine ⟨?_, fun _ h => h.elim⟩
      change Apart ({got_memcpy:#x} : BitVec 64) 8 ({got_memset:#x} : BitVec 64) 8
      unfold Apart; omega

theorem {p}_correct :
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = {p}_ret ∧
        rspOf finalState.data = rspOf {p}_state + 8#64 ∧
        reg finalState.data .rax = (if {S['verify']} ⟨{pk_vec_expr}⟩ ⟨{msg_vec_expr}⟩ ⟨{sig_vec_expr}⟩ then 1 else 0) ∧
        SameOutside {p}_state.dmem finalState.data.dmem
          (InRange (stackBottomAddr {p}_state {stk}) {stk}) ∧
        CalleeSavedAndMemKept {p}_state finalState.data ∧
        finalState.data.zmms = {p}_state.zmms ∧
        finalState.data.df = {p}_state.df)
      ⟨{p}_state, label NativeRustcX64.{S['entry_label']}⟩ := by
  obtain ⟨{', '.join(hs)}⟩ := {p}_premises
  exact real_elf_verify_correct {pk_vec_expr} {msg_vec_expr} {sig_vec_expr}
    {p}_state {p}_ret {' '.join(hs)}

theorem {p}_confined :
    let allowedRegions := [
      (stackBottomAddr {p}_state {stk}, {stk} + retAddrSize),
      (reg {p}_state .rdi, pkSize), (reg {p}_state .rsi, msgSize), (reg {p}_state .rdx, sigSize),
      (roundConstsAddr, roundConstsSize),{lh_region}
      (gotAddr "memcpy", gotSlotSize), (gotAddr "memset", gotSlotSize)]
    let confinedState := {{ {p}_state with dmem := restrictMemory {p}_state.dmem allowedRegions }}
    (∀ addr, ¬ InRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = {p}_ret ∧
        rspOf finalState.data = rspOf confinedState + 8#64 ∧
        reg finalState.data .rax = (if {S['verify']} ⟨{pk_vec_expr}⟩ ⟨{msg_vec_expr}⟩ ⟨{sig_vec_expr}⟩ then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottomAddr confinedState {stk}) {stk}) ∧
        CalleeSavedAndMemKept confinedState finalState.data ∧
        finalState.data.zmms = confinedState.zmms ∧
        finalState.data.df = confinedState.df)
      ⟨confinedState, label NativeRustcX64.{S['entry_label']}⟩ := by
  obtain ⟨{', '.join(hs)}⟩ := {p}_premises
  exact real_elf_verify_confined {pk_vec_expr} {msg_vec_expr} {sig_vec_expr}
    {p}_state {p}_ret {' '.join(hs)}
"""


def emit_arm64_case(
    S,
    case_name,
    rc_vaddr,
    lh_vaddr,
    sp_addr,
    ret_addr,
    pk_addr,
    msg_addr,
    sig_addr,
    pk_expr,
    msg_expr,
    sig_expr,
    pk_len_thm,
    msg_len_thm,
    sig_len_thm,
    pk_vec_expr,
    msg_vec_expr,
    sig_vec_expr,
    pk_vec_eq,
    msg_vec_eq,
    sig_vec_eq,
    aliased_mode=None,
):
    """Emit a self-contained concrete `MachineData` witness theorem block for AArch64."""
    p = case_name
    stk, stk_size, sig_size = S["stack"], S["stack_size"], S["sig_size"]
    dis = S["disjoint"]["aarch64"]
    lh = lh_vaddr is not None
    stk_low = sp_addr - stk_size
    stk_lo = f"({p}_sp.toBitVec - BitVec.ofNat 64 {stk})"
    stack = st("hstackLowB", f"{stk_lo} {stk}", f"{stk_lo}\n      (List.replicate {stk} 0)", fn="storeZeros",
               pre=f"    have hlen : (List.replicate {stk} (0 : UInt8)).length = {stk} := List.length_replicate\n")
    tables = [st("hrcB", f"({rc_vaddr:#x} : BitVec 64) roundConstsBytes")]
    if lh:
        tables.append(st("hlhB", f"({lh_vaddr:#x} : BitVec 64) layerHeightsBytes"))
    sig = st("hsigB", f"{p}_sig.toBitVec {sig_expr}")
    msg = st("hmsgB", f"{p}_msg.toBitVec {msg_expr}")
    pk = st("hpkB", f"{p}_pk.toBitVec {pk_expr}")
    if aliased_mode is None:
        order = [stack] + tables + [sig, msg, pk]
        dmem_defs, proofs = store_chain(p, order)
    else:
        pk_off, msg_off = aliased_mode
        # The signature goes before the last table: `{p}_state.dmem = {p}_dmem := rfl` unfolds
        # the outermost store, and exceeds the recursion depth if that is the whole signature.
        order = [stack] + tables[:-1] + [sig] + tables[-1:]
        dmem_defs, proofs = store_chain(p, order)
        proofs["hpkB"] = subslice_proof(p, "hpkB", "pk", pk_expr, pk_off, "pkSize")
        proofs["hmsgB"] = subslice_proof(p, "hmsgB", "msg", msg_expr, msg_off, "msgSize")
        order = order + [pk, msg]
    buf_proofs = "\n" + "".join(proofs[s[0]] for s in order)
    lh_prem = f"    ReadOnlyBuf {p}_state.dmem layerHeightsAddr layerHeightsBytes {p}_state {stk} ∧\n" if lh else ""
    lh_len = "  have hlhLen : layerHeightsBytes.length = 24 := layerHeightsBytes_length\n" if lh else ""
    lh_nat = f"  have hlhToNat : ({lh_vaddr:#x} : BitVec 64).toNat = {lh_vaddr:#x} := rfl\n" if lh else ""
    lh_goal = f"""  · refine ⟨by rw [hdmem, real_lhAddr]; exact hlhB, by rw [real_lhAddr]; unfold NoWrap; omega,
      by rw [real_lhAddr]; unfold {dis} Apart stackBottomAddr stackBelow; rw [hsp]; omega⟩
""" if lh else ""
    lh_region = ",\n      (layerHeightsAddr, layerHeightsSize)" if lh else ""
    hs = [f"h{i}" for i in range(1, 8 if lh else 7)]
    holes = ", ".join(["?_"] * (len(hs) - 2))
    return f"""
private def {p}_pk : UInt64 := {pk_addr:#x}
private def {p}_msg : UInt64 := {msg_addr:#x}
private def {p}_sig : UInt64 := {sig_addr:#x}
private def {p}_sp : UInt64 := {sp_addr:#x}
private def {p}_ret : UInt64 := {ret_addr:#x}
{dmem_defs}
private def {p}_state : MachineData :=
  {{ regs := {{ SP := {p}_sp, X0 := {p}_pk, X1 := {p}_msg, X2 := {p}_sig, X30 := {p}_ret }},
     dmem := {p}_dmem }}

private theorem {p}_premises :
    retOf {p}_state ≠ label NativeRustcArm.{S['entry_label']} ∧
    StackOk {p}_state {stk} ∧
    ReadOnlyBuf {p}_state.dmem roundConstsAddr roundConstsBytes {p}_state {stk} ∧
{lh_prem}    ReadOnlyBuf {p}_state.dmem {p}_state.regs.X0.toBitVec {pk_vec_expr}.toList {p}_state {stk} ∧
    ReadOnlyBuf {p}_state.dmem {p}_state.regs.X1.toBitVec {msg_vec_expr}.toList {p}_state {stk} ∧
    ReadOnlyBuf {p}_state.dmem {p}_state.regs.X2.toBitVec {sig_vec_expr}.toList {p}_state {stk} := by
  have hrcLen : roundConstsBytes.length = 192 := roundConstsSize_eq
{lh_len}  have hpkListLen : {pk_expr}.length = pkSize := {pk_len_thm}
  have hmsgListLen : {msg_expr}.length = msgSize := {msg_len_thm}
  have hsigListLen : {sig_expr}.length = sigSize := {sig_len_thm}
  have hpkVecEq : {pk_vec_expr}.toList = {pk_expr} := {pk_vec_eq}
  have hmsgVecEq : {msg_vec_expr}.toList = {msg_expr} := {msg_vec_eq}
  have hsigVecEq : {sig_vec_expr}.toList = {sig_expr} := {sig_vec_eq}
  have hdmem : {p}_state.dmem = {p}_dmem := rfl
  have hsp : {p}_state.regs.SP = {p}_sp := rfl
  have hx0 : {p}_state.regs.X0 = {p}_pk := rfl
  have hx1 : {p}_state.regs.X1 = {p}_msg := rfl
  have hx2 : {p}_state.regs.X2 = {p}_sig := rfl
  have hstkToNat : ({p}_sp.toBitVec - BitVec.ofNat 64 {stk}).toNat = {stk_low:#x} := by
    rw [{stk}_eq]; decide
  have hspToNat : {p}_sp.toNat = {sp_addr:#x} := rfl
  have hpkToNat : {p}_pk.toBitVec.toNat = {pk_addr:#x} := rfl
  have hmsgToNat : {p}_msg.toBitVec.toNat = {msg_addr:#x} := rfl
  have hsigToNat : {p}_sig.toBitVec.toNat = {sig_addr:#x} := rfl
  have hrcToNat : ({rc_vaddr:#x} : BitVec 64).toNat = {rc_vaddr:#x} := rfl
{lh_nat}  have hstkSz : {stk} = {stk_size} := {stk}_eq
  have hpkSz : pkSize = 32 := rfl
  have hmsgSz : msgSize = 32 := rfl
  have hsigSz : sigSize = {sig_size} := rfl
{buf_proofs}
  have hStackOk : StackOk {p}_state {stk} := by
    refine ⟨by rw [hsp]; omega, by rw [hsp]; omega, fun i hi => ?_⟩
    rw [hsp, hdmem]
    have hb := hstackLowB i (by simpa using hi)
    rw [hb]; rfl
  have hRet : retOf {p}_state ≠ label NativeRustcArm.{S['entry_label']} := by
    intro h
    have h' := congrArg Int64.toBitVec h
    rw [real_entryAddr] at h'
    revert h'
    decide
  refine ⟨hRet, hStackOk, {holes}⟩
  · refine ⟨by rw [hdmem, real_rcAddr]; exact hrcB, by rw [real_rcAddr]; unfold NoWrap; omega,
      by rw [real_rcAddr]; unfold {dis} Apart stackBottomAddr stackBelow; rw [hsp]; omega⟩
{lh_goal}  · refine ⟨by rw [hdmem, hx0, hpkVecEq]; exact hpkB, by rw [hx0, hpkVecEq]; unfold NoWrap; omega,
      by rw [hx0, hpkVecEq]; unfold {dis} Apart stackBottomAddr stackBelow; rw [hsp]; omega⟩
  · refine ⟨by rw [hdmem, hx1, hmsgVecEq]; exact hmsgB, by rw [hx1, hmsgVecEq]; unfold NoWrap; omega,
      by rw [hx1, hmsgVecEq]; unfold {dis} Apart stackBottomAddr stackBelow; rw [hsp]; omega⟩
  · refine ⟨by rw [hdmem, hx2, hsigVecEq]; exact hsigB, by rw [hx2, hsigVecEq]; unfold NoWrap; omega,
      by rw [hx2, hsigVecEq]; unfold {dis} Apart stackBottomAddr stackBelow; rw [hsp]; omega⟩

theorem {p}_correct :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun finalState ↦
        finalState.pc = returnAddrOf {p}_state ∧
        finalState.data.regs.X0 = (if {S['verify']} ⟨{pk_vec_expr}⟩ ⟨{msg_vec_expr}⟩ ⟨{sig_vec_expr}⟩ then 1 else 0) ∧
        SameOutside {p}_state.dmem finalState.data.dmem
          (InRange (stackBottomAddr {p}_state {stk}) {stk}) ∧
        CalleeSavedAndMemKept {p}_state finalState.data)
      ⟨{p}_state, label NativeRustcArm.{S['entry_label']}⟩ := by
  obtain ⟨{', '.join(hs)}⟩ := {p}_premises
  exact real_elf_verify_correct {pk_vec_expr} {msg_vec_expr} {sig_vec_expr}
    {p}_state {' '.join(hs)}

theorem {p}_confined :
    let allowedRegions := [
      (stackBottomAddr {p}_state {stk}, {stk}),
      ({p}_state.regs.X0.toBitVec, pkSize), ({p}_state.regs.X1.toBitVec, msgSize),
      ({p}_state.regs.X2.toBitVec, sigSize),
      (roundConstsAddr, roundConstsSize){lh_region}]
    let confinedState := {{ {p}_state with dmem := restrictMemory {p}_state.dmem allowedRegions }}
    (∀ addr, ¬ InRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun finalState ↦
        finalState.pc = returnAddrOf confinedState ∧
        finalState.data.regs.X0 = (if {S['verify']} ⟨{pk_vec_expr}⟩ ⟨{msg_vec_expr}⟩ ⟨{sig_vec_expr}⟩ then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottomAddr confinedState {stk}) {stk}) ∧
        CalleeSavedAndMemKept confinedState finalState.data)
      ⟨confinedState, label NativeRustcArm.{S['entry_label']}⟩ := by
  obtain ⟨{', '.join(hs)}⟩ := {p}_premises
  exact real_elf_verify_confined {pk_vec_expr} {msg_vec_expr} {sig_vec_expr}
    {p}_state {' '.join(hs)}
"""


def emit_x64_lean(
    S,
    elf_path,
    funcs,
    rodata,
    got_slots,
    fn_sizes,
    pk_bytes,
    msg_bytes,
    sig_bytes,
    rsp_addr=0x70000000,
    ret_addr=0x12345678,
    pk_addr=0x10000000,
    msg_addr=0x10001000,
    sig_addr=0x10002000,
    edge_layouts=False,
):
    fns = section_fns(S)
    stk, stk_size, sig_size = S["stack"], S["stack_size"], S["sig_size"]
    lh = S["layer_heights"]
    def fmt_list(xs):
        return "[" + ", ".join(str(x) for x in xs) + "]"

    rc_vaddr = rodata["rc"]
    lh_vaddr = rodata["lh"] if lh else None
    got_memcpy = got_slots["memcpy"]
    got_memset = got_slots["memset"]

    size_defs = []
    raw_secs = []
    for idx, (sym, lean_code, _) in enumerate(fns):
        vaddr, _ = funcs[sym]
        sizes = fn_sizes[sym]
        size_defs.append(f"private def instrSizes{idx} : List Nat := {fmt_list(sizes)}")
        size_defs.append(
            f"private theorem instrSizes{idx}_fit : instrSizesFit {lean_code} instrSizes{idx} = true := by decide +kernel")
        raw_secs.append((
            vaddr,
            sym,
            f"  {{ vaddr := {vaddr:#x}, prog := {lean_code}, dirSizes := instrSizeList {lean_code} instrSizes{idx}, byteLen := instrByteLen {lean_code} instrSizes{idx} }}",
        ))
    raw_secs.append((
        rc_vaddr,
        "rc",
        f"  {{ vaddr := {rc_vaddr:#x}, prog := [.label roundConstantsLabel, .byteArray ⟨rcBytes.toArray⟩], dirSizes := [1, 1], byteLen := 192 }}",
    ))
    if lh:
        raw_secs.append((
            lh_vaddr,
            "lh",
            f"  {{ vaddr := {lh_vaddr:#x}, prog := [.label layerHeightsLabel, .byteArray ⟨SphincsVerifier.layerHeightsBytes.toArray⟩], dirSizes := [1, 1], byteLen := 24 }}",
        ))
    raw_secs.sort(key=lambda t: t[0])
    idx_of = {key: i for i, (_, key, _) in enumerate(raw_secs)}
    sec_entries = [entry for _, _, entry in raw_secs]

    byte_defs = (
        format_byte_defs("wPk", pk_bytes, 32)
        + format_byte_defs("wMsg", msg_bytes, 32)
        + format_byte_defs("wSig", sig_bytes, sig_size)
    )

    primary_case = emit_x64_case(
        S, "real_elf_primary",
        rc_vaddr, lh_vaddr, got_memcpy, got_memset,
        rsp_addr, ret_addr, pk_addr, msg_addr, sig_addr,
        "wPkList", "wMsgList", "wSigList",
        "wPkList_len", "wMsgList_len", "wSigList_len",
        "wPkVec", "wMsgVec", "wSigVec",
        "wPkVec_toList", "wMsgVec_toList", "wSigVec_toList",
    )

    extra_blocks = []
    extra_axioms = [
        "#print axioms real_elf_verify_correct",
        "#print axioms real_elf_verify_confined",
        "#print axioms real_elf_primary_correct",
        "#print axioms real_elf_primary_confined",
    ]

    if edge_layouts:
        # 1. Aliased read-only inputs: pk == msg == sig[0..32] AND subslice pk == sig[16..48], msg == sig[48..80]
        extra_blocks.append("""
private def edgeAliasPkList : List UInt8 := (wSigList.drop 0).take pkSize
private theorem edgeAliasPkList_len : edgeAliasPkList.length = pkSize := by
  simp only [edgeAliasPkList, List.length_take, List.length_drop, wSigList_len]; decide
private def edgeAliasPkVec : Vector UInt8 pkSize :=
  ⟨edgeAliasPkList.toArray, by rw [List.size_toArray]; exact edgeAliasPkList_len⟩
private theorem edgeAliasPkVec_toList : edgeAliasPkVec.toList = edgeAliasPkList :=
  List.toList_toArray

private def edgeSubPkList : List UInt8 := (wSigList.drop 16).take pkSize
private theorem edgeSubPkList_len : edgeSubPkList.length = pkSize := by
  simp only [edgeSubPkList, List.length_take, List.length_drop, wSigList_len]; decide
private def edgeSubPkVec : Vector UInt8 pkSize :=
  ⟨edgeSubPkList.toArray, by rw [List.size_toArray]; exact edgeSubPkList_len⟩
private theorem edgeSubPkVec_toList : edgeSubPkVec.toList = edgeSubPkList :=
  List.toList_toArray

private def edgeSubMsgList : List UInt8 := (wSigList.drop 48).take msgSize
private theorem edgeSubMsgList_len : edgeSubMsgList.length = msgSize := by
  simp only [edgeSubMsgList, List.length_take, List.length_drop, wSigList_len]; decide
private def edgeSubMsgVec : Vector UInt8 msgSize :=
  ⟨edgeSubMsgList.toArray, by rw [List.size_toArray]; exact edgeSubMsgList_len⟩
private theorem edgeSubMsgVec_toList : edgeSubMsgVec.toList = edgeSubMsgList :=
  List.toList_toArray
""")
        extra_blocks.append(emit_x64_case(
            S, "real_elf_edge_aliased",
            rc_vaddr, lh_vaddr, got_memcpy, got_memset,
            0x70000000, 0x12345678, 0x10002000, 0x10002000, 0x10002000,
            "edgeAliasPkList", "edgeAliasPkList", "wSigList",
            "edgeAliasPkList_len", "edgeAliasPkList_len", "wSigList_len",
            "edgeAliasPkVec", "edgeAliasPkVec", "wSigVec",
            "edgeAliasPkVec_toList", "edgeAliasPkVec_toList", "wSigVec_toList",
            aliased_mode=(0, 0),
        ))
        extra_blocks.append(emit_x64_case(
            S, "real_elf_edge_subslice_alias",
            rc_vaddr, lh_vaddr, got_memcpy, got_memset,
            0x70000000, 0x12345678, 0x10002010, 0x10002030, 0x10002000,
            "edgeSubPkList", "edgeSubMsgList", "wSigList",
            "edgeSubPkList_len", "edgeSubMsgList_len", "wSigList_len",
            "edgeSubPkVec", "edgeSubMsgVec", "wSigVec",
            "edgeSubPkVec_toList", "edgeSubMsgVec_toList", "wSigVec_toList",
            aliased_mode=(16, 48),
        ))
        # 2. Exact 2^64 upper boundary for stack (rsp + 8 == 2^64) + zero-gap pk/msg/sig directly below stackBottom
        high_rsp = (1 << 64) - 8
        high_stk_low = high_rsp - stk_size
        extra_blocks.append(emit_x64_case(
            S, "real_elf_edge_high_stack",
            rc_vaddr, lh_vaddr, got_memcpy, got_memset,
            high_rsp, 0x12345678, high_stk_low - 32, high_stk_low - 64, high_stk_low - 64 - sig_size,
            "wPkList", "wMsgList", "wSigList",
            "wPkList_len", "wMsgList_len", "wSigList_len",
            "wPkVec", "wMsgVec", "wSigVec",
            "wPkVec_toList", "wMsgVec_toList", "wSigVec_toList",
        ))
        # 3. Exact 2^64 upper boundary for NoWrap on sig (sig + sigSize == 2^64) + zero-gap adjacent stack
        high_sig = (1 << 64) - sig_size
        extra_blocks.append(emit_x64_case(
            S, "real_elf_edge_high_sig",
            rc_vaddr, lh_vaddr, got_memcpy, got_memset,
            high_sig - 8, 0x12345678, high_sig - 8 - stk_size - 32, high_sig - 8 - stk_size - 64, high_sig,
            "wPkList", "wMsgList", "wSigList",
            "wPkList_len", "wMsgList_len", "wSigList_len",
            "wPkVec", "wMsgVec", "wSigVec",
            "wPkVec_toList", "wMsgVec_toList", "wSigVec_toList",
        ))
        # 4. Unaligned x86-64 stack (rsp % 16 == 1) with zero-gap pk below stackBottom and msg at rsp + 8
        unaligned_rsp = 0x70000001
        extra_blocks.append(emit_x64_case(
            S, "real_elf_edge_unaligned_stack",
            rc_vaddr, lh_vaddr, got_memcpy, got_memset,
            unaligned_rsp, 0x12345678, unaligned_rsp - stk_size - 32, unaligned_rsp + 8, unaligned_rsp + 8 + 32,
            "wPkList", "wMsgList", "wSigList",
            "wPkList_len", "wMsgList_len", "wSigList_len",
            "wPkVec", "wMsgVec", "wSigVec",
            "wPkVec_toList", "wMsgVec_toList", "wSigVec_toList",
        ))
        for name in (
            "real_elf_edge_aliased",
            "real_elf_edge_subslice_alias",
            "real_elf_edge_high_stack",
            "real_elf_edge_high_sig",
            "real_elf_edge_unaligned_stack",
        ):
            extra_axioms.append(f"#print axioms {name}_correct")
            extra_axioms.append(f"#print axioms {name}_confined")

    lh_addr_thm = f"""theorem real_lhAddr : layerHeightsAddr = ({lh_vaddr:#x} : BitVec 64) := by
  have hp := placed_real (m := {idx_of['lh']}) (by decide)
  have hlab := hp.label (j := 0) (l := layerHeightsLabel) rfl
  have haddr := flatSecsOk_addrOf realLayout (ConstExpr.int64 0) realSecs rfl realSecs_ok (m := {idx_of['lh']}) (by decide)
  change (Labels.label layerHeightsLabel).toBitVec = _
  rw [hlab, Nat.add_zero]
  change ((Kraken.Layout.apply realLayout (flattenProg (ConstExpr.int64 0) realSecs)).addrOf (flatOffsetOf realSecs {idx_of['lh']})).toBitVec = _
  rw [haddr]
  decide

""" if lh else ""
    lh_hyp = (
        f"    (hLayerHeights : ReadOnlyBuf initState.dmem layerHeightsAddr layerHeightsBytes initState ({stk} + retAddrSize))\n"
        if lh else ""
    )
    lh_region = "\n      (layerHeightsAddr, layerHeightsSize)," if lh else ""
    lh_arg = " hLayerHeights" if lh else ""
    args = [f"_ {thm}" for thm in placement_theorems(S)]
    placed = "\n".join("    " + " ".join(args[i : i + 3]) for i in range(0, len(args), 3))

    return f"""import NativeRustcX64.{S['module']}
import Elf.ElfWitness

/-!
# Concrete x86-64 Real-ELF Witness (`{lean_comment_safe(elf_path)}`)

Auto-generated by `formal/lean_sig_asm/run/elf_witness.py`.
-/

namespace RealElfWitnessX64

open NativeRustc NativeRustc.ElfWitness
open NativeRustcX64 NativeRustcX64.{S['ns']} LeanVM.Protocol.KeccakHash

private def instrByteLen : Program → List Nat → Nat
  | [], _ => 0
  | .instr _ :: ds, s :: ss => max 1 s + instrByteLen ds ss
  | .instr _ :: ds, [] => 1 + instrByteLen ds []
  | .byteArray bs :: ds, ss => bs.data.size + instrByteLen ds ss
  | .word n _ :: ds, ss => n + instrByteLen ds ss
  | .label _ :: ds, ss => instrByteLen ds ss

{chr(10).join(size_defs)}

private def realSecs : List (FlatSec Instr ConstExpr) := [
{("," + chr(10)).join(sec_entries)}
]

private def realProg : Program := flattenProg (ConstExpr.int64 0) realSecs

@[instance_reducible]
private def realLayout : Layout :=
  let tree := NatTree.ofList (flattenDirSizes realSecs)
  {{ start := flatStartAddr realSecs,
     instrSize := fun i => max 1 (tree.get i),
     instrSize_pos := fun i => Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left 1 _) }}

private def realGotSlot (l : Kraken.Label) : Int64 :=
  if l == "memcpy" then Int64.ofBitVec ({got_memcpy:#x} : UInt64).toBitVec
  else if l == "memset" then Int64.ofBitVec ({got_memset:#x} : UInt64).toBitVec
  else 0

set_option maxRecDepth 20000 in
private theorem realSecs_ok : flatSecsOk realLayout realSecs 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem realLabels_nodup : (progLabels realProg).Nodup :=
  nodup_of_labelKeys (allDistinct_sound (by decide +kernel))

instance realHost : Host where
  prog := realProg
  layout := realLayout
  gotSlot := realGotSlot
  addr_determines_offset :=
    flatSecsOk_addr_determines_offset realLayout (ConstExpr.int64 0) realSecs (by decide) rfl realSecs_ok

private theorem placed_real {{m : Nat}} (hm : m < realSecs.length) :
    Placed realSecs[m].prog (flatOffsetOf realSecs m) := by
  have hinf : realSecs[m].prog.IsInfixAt realProg (flatOffsetOf realSecs m) :=
    flat_isInfixAt (ConstExpr.int64 0) realSecs m hm
  refine ⟨hinf, fun j hj => ?_⟩
  cases hdj : realSecs[m].prog[j] with
  | label l =>
    obtain ⟨t, ht⟩ := hinf
    have hlen : (realProg.drop (flatOffsetOf realSecs m)).length = realSecs[m].prog.length + t.length := by
      rw [← ht, List.length_append]
    rw [List.length_drop] at hlen
    have hidx : flatOffsetOf realSecs m + j < realProg.length := by omega
    have hval : realProg[flatOffsetOf realSecs m + j] = .label l := by
      have h1 : (realProg.drop (flatOffsetOf realSecs m))[j]'(by rw [List.length_drop]; omega) =
          realProg[flatOffsetOf realSecs m + j] := List.getElem_drop
      have h2 : (realProg.drop (flatOffsetOf realSecs m))[j]'(by rw [List.length_drop]; omega) =
          (realSecs[m].prog ++ t)[j]'(by rw [List.length_append]; omega) := by grind
      rw [← h1, h2, List.getElem_append_left hj, hdj]
    exact findIdx?_label_of_nodup realProg realLabels_nodup hidx hval
  | instr _ => trivial
  | byteArray _ => trivial
  | word _ _ => trivial

{placed_theorems(S, idx_of)}

theorem real_rcAddr : roundConstsAddr = ({rc_vaddr:#x} : BitVec 64) := by
  have hp := placed_real (m := {idx_of['rc']}) (by decide)
  have hlab := hp.label (j := 0) (l := roundConstantsLabel) rfl
  have haddr := flatSecsOk_addrOf realLayout (ConstExpr.int64 0) realSecs rfl realSecs_ok (m := {idx_of['rc']}) (by decide)
  change (Labels.label roundConstantsLabel).toBitVec = _
  rw [hlab, Nat.add_zero]
  change ((Kraken.Layout.apply realLayout (flattenProg (ConstExpr.int64 0) realSecs)).addrOf (flatOffsetOf realSecs {idx_of['rc']})).toBitVec = _
  rw [haddr]
  decide

{lh_addr_thm}theorem real_elf_verify_correct
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (retAddr : Int64)
    (hStackOk : StackOk initState {stk})
    (hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState ({stk} + retAddrSize))
{lh_hyp}    (hPkBuf : ReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList initState ({stk} + retAddrSize))
    (hMsgBuf : ReadOnlyBuf initState.dmem (reg initState .rsi) msgBytes.toList initState ({stk} + retAddrSize))
    (hSigBuf : ReadOnlyBuf initState.dmem (reg initState .rdx) sigBytes.toList initState ({stk} + retAddrSize))
    (hGotSlots : GotSlotsOk initState {stk} ["memcpy", "memset"]) :
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf initState + 8#64 ∧
        reg finalState.data .rax = (if {S['verify']} ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        SameOutside initState.dmem finalState.data.dmem
          (InRange (stackBottomAddr initState {stk}) {stk}) ∧
        CalleeSavedAndMemKept initState finalState.data ∧
        finalState.data.zmms = initState.zmms ∧
        finalState.data.df = initState.df)
      ⟨initState, label NativeRustcX64.{S['entry_label']}⟩ :=
  @{S['ns']}.verify_correct realHost
{placed}
    pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
    hRoundConsts{lh_arg} hPkBuf hMsgBuf hSigBuf hGotSlots

theorem real_elf_verify_confined
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (retAddr : Int64)
    (hStackOk : StackOk initState {stk})
    (hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState ({stk} + retAddrSize))
{lh_hyp}    (hPkBuf : ReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList initState ({stk} + retAddrSize))
    (hMsgBuf : ReadOnlyBuf initState.dmem (reg initState .rsi) msgBytes.toList initState ({stk} + retAddrSize))
    (hSigBuf : ReadOnlyBuf initState.dmem (reg initState .rdx) sigBytes.toList initState ({stk} + retAddrSize))
    (hGotSlots : GotSlotsOk initState {stk} ["memcpy", "memset"]) :
    let allowedRegions := [
      (stackBottomAddr initState {stk}, {stk} + retAddrSize),
      (reg initState .rdi, pkSize), (reg initState .rsi, msgSize), (reg initState .rdx, sigSize),
      (roundConstsAddr, roundConstsSize),{lh_region}
      (gotAddr "memcpy", gotSlotSize), (gotAddr "memset", gotSlotSize)]
    let confinedState := {{ initState with dmem := restrictMemory initState.dmem allowedRegions }}
    (∀ addr, ¬ InRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf confinedState + 8#64 ∧
        reg finalState.data .rax = (if {S['verify']} ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottomAddr confinedState {stk}) {stk}) ∧
        CalleeSavedAndMemKept confinedState finalState.data ∧
        finalState.data.zmms = confinedState.zmms ∧
        finalState.data.df = confinedState.df)
      ⟨confinedState, label NativeRustcX64.{S['entry_label']}⟩ :=
  @{S['ns']}.verify_confined realHost
{placed}
    pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
    hRoundConsts{lh_arg} hPkBuf hMsgBuf hSigBuf hGotSlots

{COMMON_STORE_HELPERS}
{byte_defs}
{primary_case}
{"".join(extra_blocks)}
{chr(10).join(extra_axioms)}

end RealElfWitnessX64
"""


def emit_arm64_lean(
    S,
    elf_path,
    funcs,
    rodata,
    pk_bytes,
    msg_bytes,
    sig_bytes,
    sp_addr=0x70000000,
    ret_addr=0x12345678,
    pk_addr=0x10000000,
    msg_addr=0x10001000,
    sig_addr=0x10002000,
    edge_layouts=False,
):
    fns = section_fns(S)
    stk, stk_size, sig_size = S["stack"], S["stack_size"], S["sig_size"]
    lh = S["layer_heights"]
    rc_vaddr = rodata["rc"]
    lh_vaddr = rodata["lh"] if lh else None
    entry_vaddr = funcs[S["entry"][0]][0]
    raw_secs = []
    for sym, lean_code, _ in fns:
        vaddr, rsize = funcs[sym]
        raw_secs.append((
            vaddr,
            sym,
            f"  {{ vaddr := {vaddr:#x}, prog := {lean_code}, dirSizes := [], byteLen := {rsize} }}",
        ))
    raw_secs.append((
        rc_vaddr,
        "rc",
        f"  {{ vaddr := {rc_vaddr:#x}, prog := [.label roundConstantsLabel, .byteArray ⟨rcBytes.toArray⟩], dirSizes := [], byteLen := 192 }}",
    ))
    if lh:
        raw_secs.append((
            lh_vaddr,
            "lh",
            f"  {{ vaddr := {lh_vaddr:#x}, prog := [.label layerHeightsLabel, .byteArray ⟨SphincsVerifier.layerHeightsBytes.toArray⟩], dirSizes := [], byteLen := 24 }}",
        ))
    raw_secs.sort(key=lambda t: t[0])
    idx_of = {key: i for i, (_, key, _) in enumerate(raw_secs)}
    sec_entries = [entry for _, _, entry in raw_secs]

    byte_defs = (
        format_byte_defs("wPk", pk_bytes, 32)
        + format_byte_defs("wMsg", msg_bytes, 32)
        + format_byte_defs("wSig", sig_bytes, sig_size)
    )

    primary_case = emit_arm64_case(
        S, "real_elf_primary",
        rc_vaddr, lh_vaddr,
        sp_addr, ret_addr, pk_addr, msg_addr, sig_addr,
        "wPkList", "wMsgList", "wSigList",
        "wPkList_len", "wMsgList_len", "wSigList_len",
        "wPkVec", "wMsgVec", "wSigVec",
        "wPkVec_toList", "wMsgVec_toList", "wSigVec_toList",
    )

    extra_blocks = []
    extra_axioms = [
        "#print axioms real_elf_verify_correct",
        "#print axioms real_elf_verify_confined",
        "#print axioms real_elf_primary_correct",
        "#print axioms real_elf_primary_confined",
    ]

    if edge_layouts:
        extra_blocks.append("""
private def edgeAliasPkList : List UInt8 := (wSigList.drop 0).take pkSize
private theorem edgeAliasPkList_len : edgeAliasPkList.length = pkSize := by
  simp only [edgeAliasPkList, List.length_take, List.length_drop, wSigList_len]; decide
private def edgeAliasPkVec : Vector UInt8 pkSize :=
  ⟨edgeAliasPkList.toArray, by rw [List.size_toArray]; exact edgeAliasPkList_len⟩
private theorem edgeAliasPkVec_toList : edgeAliasPkVec.toList = edgeAliasPkList :=
  List.toList_toArray

private def edgeSubPkList : List UInt8 := (wSigList.drop 16).take pkSize
private theorem edgeSubPkList_len : edgeSubPkList.length = pkSize := by
  simp only [edgeSubPkList, List.length_take, List.length_drop, wSigList_len]; decide
private def edgeSubPkVec : Vector UInt8 pkSize :=
  ⟨edgeSubPkList.toArray, by rw [List.size_toArray]; exact edgeSubPkList_len⟩
private theorem edgeSubPkVec_toList : edgeSubPkVec.toList = edgeSubPkList :=
  List.toList_toArray

private def edgeSubMsgList : List UInt8 := (wSigList.drop 48).take msgSize
private theorem edgeSubMsgList_len : edgeSubMsgList.length = msgSize := by
  simp only [edgeSubMsgList, List.length_take, List.length_drop, wSigList_len]; decide
private def edgeSubMsgVec : Vector UInt8 msgSize :=
  ⟨edgeSubMsgList.toArray, by rw [List.size_toArray]; exact edgeSubMsgList_len⟩
private theorem edgeSubMsgVec_toList : edgeSubMsgVec.toList = edgeSubMsgList :=
  List.toList_toArray
""")
        extra_blocks.append(emit_arm64_case(
            S, "real_elf_edge_aliased",
            rc_vaddr, lh_vaddr,
            0x70000000, 0x12345678, 0x10002000, 0x10002000, 0x10002000,
            "edgeAliasPkList", "edgeAliasPkList", "wSigList",
            "edgeAliasPkList_len", "edgeAliasPkList_len", "wSigList_len",
            "edgeAliasPkVec", "edgeAliasPkVec", "wSigVec",
            "edgeAliasPkVec_toList", "edgeAliasPkVec_toList", "wSigVec_toList",
            aliased_mode=(0, 0),
        ))
        extra_blocks.append(emit_arm64_case(
            S, "real_elf_edge_subslice_alias",
            rc_vaddr, lh_vaddr,
            0x70000000, 0x12345678, 0x10002010, 0x10002030, 0x10002000,
            "edgeSubPkList", "edgeSubMsgList", "wSigList",
            "edgeSubPkList_len", "edgeSubMsgList_len", "wSigList_len",
            "edgeSubPkVec", "edgeSubMsgVec", "wSigVec",
            "edgeSubPkVec_toList", "edgeSubMsgVec_toList", "wSigVec_toList",
            aliased_mode=(16, 48),
        ))
        high_sp = (1 << 64) - 16
        high_stk_low = high_sp - stk_size
        extra_blocks.append(emit_arm64_case(
            S, "real_elf_edge_high_stack",
            rc_vaddr, lh_vaddr,
            high_sp, 0x12345678, high_stk_low - 32, high_stk_low - 64, high_stk_low - 64 - sig_size,
            "wPkList", "wMsgList", "wSigList",
            "wPkList_len", "wMsgList_len", "wSigList_len",
            "wPkVec", "wMsgVec", "wSigVec",
            "wPkVec_toList", "wMsgVec_toList", "wSigVec_toList",
        ))
        high_sig = (1 << 64) - sig_size
        high_sp2 = (high_sig // 16) * 16
        extra_blocks.append(emit_arm64_case(
            S, "real_elf_edge_high_sig",
            rc_vaddr, lh_vaddr,
            high_sp2, 0x12345678, high_sp2 - stk_size - 32, high_sp2 - stk_size - 64, high_sig,
            "wPkList", "wMsgList", "wSigList",
            "wPkList_len", "wMsgList_len", "wSigList_len",
            "wPkVec", "wMsgVec", "wSigVec",
            "wPkVec_toList", "wMsgVec_toList", "wSigVec_toList",
        ))
        for name in (
            "real_elf_edge_aliased",
            "real_elf_edge_subslice_alias",
            "real_elf_edge_high_stack",
            "real_elf_edge_high_sig",
        ):
            extra_axioms.append(f"#print axioms {name}_correct")
            extra_axioms.append(f"#print axioms {name}_confined")

    lh_addr_thm = f"""theorem real_lhAddr : layerHeightsAddr = ({lh_vaddr:#x} : BitVec 64) := by
  have hp := placed_real (m := {idx_of['lh']}) (by decide)
  have hlab := hp.label (j := 0) (l := layerHeightsLabel) rfl
  have haddr := flatSecsOk_addrOf realLayout (ConstExpr.int64 0) realSecs rfl realSecs_ok (m := {idx_of['lh']}) (by decide)
  change (Labels.label layerHeightsLabel).toBitVec = _
  rw [hlab, Nat.add_zero]
  change ((Kraken.Layout.apply realLayout (flattenProg (ConstExpr.int64 0) realSecs)).addrOf (flatOffsetOf realSecs {idx_of['lh']})).toBitVec = _
  rw [haddr]
  decide

""" if lh else ""
    lh_hyp = (
        f"    (hLayerHeights : ReadOnlyBuf initState.dmem layerHeightsAddr layerHeightsBytes initState {stk})\n"
        if lh else ""
    )
    lh_region = ",\n      (layerHeightsAddr, layerHeightsSize)" if lh else ""
    lh_arg = " hLayerHeights" if lh else ""
    thms = placement_theorems(S)
    placed = "    " + " ".join("_" for _ in thms) + "\n    " + " ".join(thms)

    return f"""import NativeRustcArm.{S['module']}
import Elf.ElfWitness

/-!
# Concrete AArch64 Real-ELF Witness (`{lean_comment_safe(elf_path)}`)

Auto-generated by `formal/lean_sig_asm/run/elf_witness.py`.
-/

namespace RealElfWitnessArm

open NativeRustc NativeRustc.ElfWitness
{S['arm_open']}

private def realSecs : List (FlatSec Instr ConstExpr) := [
{("," + chr(10)).join(sec_entries)}
]

private def realProg : Program := flattenProg (ConstExpr.int64 0) realSecs

@[instance_reducible]
private def realLayout : Layout :=
  {{ start := flatStartAddr realSecs,
     instrSize := fun _ => 4,
     instrSize_pos := fun _ => by decide }}

set_option maxRecDepth 20000 in
private theorem realSecs_ok : flatSecsOk realLayout realSecs 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem realLabels_nodup : (progLabels realProg).Nodup :=
  nodup_of_labelKeys (allDistinct_sound (by decide +kernel))

instance realHost : NativeRustcArm.Host where
  prog := realProg
  layout := realLayout
  addr_determines_offset :=
    flatSecsOk_addr_determines_offset realLayout (ConstExpr.int64 0) realSecs (by decide) rfl realSecs_ok

private theorem placed_real {{m : Nat}} (hm : m < realSecs.length) :
    Placed realSecs[m].prog (flatOffsetOf realSecs m) := by
  have hinf : realSecs[m].prog.IsInfixAt realProg (flatOffsetOf realSecs m) :=
    flat_isInfixAt (ConstExpr.int64 0) realSecs m hm
  refine ⟨hinf, fun j hj => ?_⟩
  cases hdj : realSecs[m].prog[j] with
  | label l =>
    obtain ⟨t, ht⟩ := hinf
    have hlen : (realProg.drop (flatOffsetOf realSecs m)).length = realSecs[m].prog.length + t.length := by
      rw [← ht, List.length_append]
    rw [List.length_drop] at hlen
    have hidx : flatOffsetOf realSecs m + j < realProg.length := by omega
    have hval : realProg[flatOffsetOf realSecs m + j] = .label l := by
      have h1 : (realProg.drop (flatOffsetOf realSecs m))[j]'(by rw [List.length_drop]; omega) =
          realProg[flatOffsetOf realSecs m + j] := List.getElem_drop
      have h2 : (realProg.drop (flatOffsetOf realSecs m))[j]'(by rw [List.length_drop]; omega) =
          (realSecs[m].prog ++ t)[j]'(by rw [List.length_append]; omega) := by grind
      rw [← h1, h2, List.getElem_append_left hj, hdj]
    exact findIdx?_label_of_nodup realProg realLabels_nodup hidx hval
  | instr _ => trivial
  | byteArray _ => trivial
  | word _ _ => trivial

{placed_theorems(S, idx_of)}

theorem real_rcAddr : roundConstsAddr = ({rc_vaddr:#x} : BitVec 64) := by
  have hp := placed_real (m := {idx_of['rc']}) (by decide)
  have hlab := hp.label (j := 0) (l := roundConstantsLabel) rfl
  have haddr := flatSecsOk_addrOf realLayout (ConstExpr.int64 0) realSecs rfl realSecs_ok (m := {idx_of['rc']}) (by decide)
  change (Labels.label roundConstantsLabel).toBitVec = _
  rw [hlab, Nat.add_zero]
  change ((Kraken.Layout.apply realLayout (flattenProg (ConstExpr.int64 0) realSecs)).addrOf (flatOffsetOf realSecs {idx_of['rc']})).toBitVec = _
  rw [haddr]
  decide

{lh_addr_thm}theorem real_entryAddr :
    (label NativeRustcArm.{S['entry_label']}).toBitVec = ({entry_vaddr:#x} : BitVec 64) := by
  have hlab := placed_{S['entry'][2]}.label (j := 0) (l := {S['entry_label']}) {S['entry_label'].rsplit('.', 1)[0]}.entry_at
  have haddr := flatSecsOk_addrOf realLayout (ConstExpr.int64 0) realSecs rfl realSecs_ok (m := {idx_of[S['entry'][0]]}) (by decide)
  change (Labels.label {S['entry_label']}).toBitVec = _
  rw [hlab, Nat.add_zero]
  change ((Kraken.Layout.apply realLayout (flattenProg (ConstExpr.int64 0) realSecs)).addrOf (flatOffsetOf realSecs {idx_of[S['entry'][0]]})).toBitVec = _
  rw [haddr]
  decide

theorem real_elf_verify_correct
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData)
    (hRet : retOf initState ≠ label NativeRustcArm.{S['entry_label']})
    (hStackOk : StackOk initState {stk})
    (hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState {stk})
{lh_hyp}    (hPkBuf : ReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList initState {stk})
    (hMsgBuf : ReadOnlyBuf initState.dmem initState.regs.X1.toBitVec msgBytes.toList initState {stk})
    (hSigBuf : ReadOnlyBuf initState.dmem initState.regs.X2.toBitVec sigBytes.toList initState {stk}) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun finalState ↦
        finalState.pc = returnAddrOf initState ∧
        finalState.data.regs.X0 = (if {S['verify']} ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        SameOutside initState.dmem finalState.data.dmem
          (InRange (stackBottomAddr initState {stk}) {stk}) ∧
        CalleeSavedAndMemKept initState finalState.data)
      ⟨initState, label NativeRustcArm.{S['entry_label']}⟩ :=
  @{S['ns']}.verify_correct realHost
{placed}
    pkBytes msgBytes sigBytes initState hRet hStackOk
    hRoundConsts{lh_arg} hPkBuf hMsgBuf hSigBuf

theorem real_elf_verify_confined
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData)
    (hRet : retOf initState ≠ label NativeRustcArm.{S['entry_label']})
    (hStackOk : StackOk initState {stk})
    (hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState {stk})
{lh_hyp}    (hPkBuf : ReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList initState {stk})
    (hMsgBuf : ReadOnlyBuf initState.dmem initState.regs.X1.toBitVec msgBytes.toList initState {stk})
    (hSigBuf : ReadOnlyBuf initState.dmem initState.regs.X2.toBitVec sigBytes.toList initState {stk}) :
    let allowedRegions := [
      (stackBottomAddr initState {stk}, {stk}),
      (initState.regs.X0.toBitVec, pkSize), (initState.regs.X1.toBitVec, msgSize),
      (initState.regs.X2.toBitVec, sigSize),
      (roundConstsAddr, roundConstsSize){lh_region}]
    let confinedState := {{ initState with dmem := restrictMemory initState.dmem allowedRegions }}
    (∀ addr, ¬ InRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun finalState ↦
        finalState.pc = returnAddrOf confinedState ∧
        finalState.data.regs.X0 = (if {S['verify']} ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottomAddr confinedState {stk}) {stk}) ∧
        CalleeSavedAndMemKept confinedState finalState.data)
      ⟨confinedState, label NativeRustcArm.{S['entry_label']}⟩ :=
  @{S['ns']}.verify_confined realHost
{placed}
    pkBytes msgBytes sigBytes initState hRet hStackOk
    hRoundConsts{lh_arg} hPkBuf hMsgBuf hSigBuf

{COMMON_STORE_HELPERS}
{byte_defs}
{primary_case}
{"".join(extra_blocks)}
{chr(10).join(extra_axioms)}

end RealElfWitnessArm
"""


def load_kat_hex(path):
    lines = [l.strip() for l in pathlib.Path(path).read_text().splitlines() if l.strip()]
    if len(lines) < 2:
        raise SystemExit(f"expected at least 2 hex lines in {path}")
    pk = bytes.fromhex(lines[0])
    sig = bytes.fromhex(lines[1])
    msg = bytes((7 * i + 3) % 256 for i in range(32))
    return pk, msg, sig


def main():
    parser = argparse.ArgumentParser(description="Emit a concrete Lean Host witness for a linked ELF binary")
    parser.add_argument("--arch", required=True, choices=("x86_64", "aarch64"))
    parser.add_argument("--scheme", default="xmss", choices=sorted(SCHEMES), help="Verifier to witness")
    parser.add_argument("--elf", required=True, help="Path to linked Linux ELF binary")
    parser.add_argument("--out", help="Output Lean witness path")
    parser.add_argument("--asm", help="Reference assembly (default formal/lean_sig_asm/rustc/asm/signatures-{arch}.s)")
    parser.add_argument("--clang", default=os.environ.get("CLANG", "clang"))
    parser.add_argument("--objdump", default=os.environ.get("OBJDUMP", "llvm-objdump"))
    parser.add_argument("--load-bias", default="0", help="Hex or decimal ASLR load bias to add to ELF vaddrs")
    parser.add_argument("--snapshot", help="Live snapshot JSON from capture_live_snapshot.py")
    parser.add_argument("--kat-hex", help="known_answer.hex file supplying real valid (pk, msg, sig) bytes")
    parser.add_argument("--edge-layouts", action="store_true", help="Also emit adversarial edge-layout witnesses")
    parser.add_argument("--emit-layout-json", help="Export verified section layout JSON for concrete Kraken runners")
    args = parser.parse_args()

    if not args.out and not args.emit_layout_json:
        raise SystemExit("pass at least one of --out or --emit-layout-json")
    S = dict(SCHEMES[args.scheme])
    S.update(lean_sizes(S, args.arch))

    repo_root = pathlib.Path(__file__).resolve().parents[3]
    asm_path = (
        pathlib.Path(args.asm)
        if args.asm
        else repo_root / "formal/lean_sig_asm/rustc/asm" / f"signatures-{args.arch}.s"
    )
    cle = load_checker()
    funcs, rodata, got_slots, fn_sizes = inspect_elf(
        cle, args.arch, asm_path, pathlib.Path(args.elf), args.clang, args.objdump, scheme=args.scheme
    )

    load_bias = int(args.load_bias, 0)
    pk_bytes = b"\x00" * 32
    msg_bytes = b"\x00" * 32
    sig_bytes = b"\x00" * S["sig_size"]
    rsp_addr = 0x70000000
    ret_addr = 0x12345678
    pk_addr = 0x10000000
    msg_addr = 0x10001000
    sig_addr = 0x10002000

    if args.kat_hex:
        pk_bytes, msg_bytes, sig_bytes = load_kat_hex(args.kat_hex)

    if args.snapshot:
        snap = json.loads(pathlib.Path(args.snapshot).read_text())
        if snap["arch"] != args.arch:
            raise SystemExit(f"snapshot arch {snap['arch']} != --arch {args.arch}")
        load_bias = int(snap["load_bias"])
        pk_bytes = bytes.fromhex(snap["pk_hex"])
        msg_bytes = bytes.fromhex(snap["msg_hex"])
        sig_bytes = bytes.fromhex(snap["sig_hex"])
        regs = snap["regs_entry"]
        if args.arch == "x86_64":
            rsp_addr = int(regs["rsp"])
            pk_addr = int(regs["rdi"])
            msg_addr = int(regs["rsi"])
            sig_addr = int(regs["rdx"])
            ret_addr = int(snap["ret_addr"])
        else:
            rsp_addr = int(regs["sp"])
            pk_addr = int(regs["x0"])
            msg_addr = int(regs["x1"])
            sig_addr = int(regs["x2"])
            ret_addr = int(regs["x30"])

    funcs, rodata, got_slots = shift_addresses(funcs, rodata, got_slots, load_bias)

    if args.snapshot and args.arch == "x86_64":
        snap = json.loads(pathlib.Path(args.snapshot).read_text())
        if any(snap["live_rodata"][k] != rodata[k] for k in (("rc", "lh") if S["layer_heights"] else ("rc",))):
            raise SystemExit("snapshot live_rodata addresses disagree with shifted ELF layout")
        for sym in ("memcpy", "memset"):
            if snap["live_got_addrs"][sym] != got_slots[sym]:
                raise SystemExit(f"snapshot live GOT addr for {sym} disagrees with shifted ELF layout")
            if snap["live_got_vals"][sym] != funcs[sym][0]:
                raise SystemExit(f"snapshot live GOT target for {sym} disagrees with shifted ELF layout")

    if args.emit_layout_json:
        fn_order = [sym for sym, _, _ in section_fns(S)]
        layout_obj = {
            "arch": args.arch,
            "elf_path": str(pathlib.Path(args.elf).resolve()),
            "load_bias": load_bias,
            "funcs": {
                sym: {
                    "vaddr": funcs[sym][0],
                    "size": funcs[sym][1],
                    "instr_sizes": fn_sizes[sym] if args.arch == "x86_64" else [],
                }
                for sym in fn_order
            },
            "rodata": rodata,
            "got_slots": got_slots,
        }
        lp = pathlib.Path(args.emit_layout_json)
        lp.parent.mkdir(parents=True, exist_ok=True)
        lp.write_text(json.dumps(layout_obj, indent=2))
        print(f"Wrote {args.arch} layout JSON to {lp}")

    if args.out:
        if args.arch == "x86_64":
            src = emit_x64_lean(
                S, args.elf, funcs, rodata, got_slots, fn_sizes,
                pk_bytes, msg_bytes, sig_bytes,
                rsp_addr=rsp_addr, ret_addr=ret_addr,
                pk_addr=pk_addr, msg_addr=msg_addr, sig_addr=sig_addr,
                edge_layouts=args.edge_layouts,
            )
        else:
            src = emit_arm64_lean(
                S, args.elf, funcs, rodata,
                pk_bytes, msg_bytes, sig_bytes,
                sp_addr=rsp_addr, ret_addr=ret_addr,
                pk_addr=pk_addr, msg_addr=msg_addr, sig_addr=sig_addr,
                edge_layouts=args.edge_layouts,
            )
        out_path = pathlib.Path(args.out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(src)
        print(f"Wrote concrete {args.arch} Host witness to {out_path}")


if __name__ == "__main__":
    main()
