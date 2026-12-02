#!/usr/bin/env python3
"""Generate a concrete Lean 4 `Host` witness from a linked Linux ELF binary.

Usage:
  elf_witness.py --arch {x86_64,aarch64} --elf PATH --out PATH [options]

Verifies the linked ELF against the proved leanSPHINCS assembly (reusing `check-linked-elf.py`),
extracts exact virtual addresses, per-instruction byte sizes, `.rodata` addresses, and (on x86-64)
GOT slot addresses, and emits a standalone Lean module that:
  1. Constructs a concrete Kraken `Host` instance from the real linked ELF's 8 address-sorted
     sections separated by `.word` gap fillers (optionally shifted by a live ASLR `--load-bias`
     or `--snapshot` JSON).
  2. Discharges `addr_determines_offset` and all 6 `Placed` hypotheses.
  3. Instantiates `SphincsVerifier.verify_correct` and `SphincsVerifier.verify_confined` on the
     real linked ELF.
  4. Exhibits concrete `MachineData` non-vacuity witnesses (from `--snapshot`, `--kat-hex`, or
     default synthetic state) and optional adversarial `--edge-layouts` witnesses (aliased buffers,
     exact `2^64` boundaries, zero-gap adjacency, and unaligned x86-64 stack).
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


def inspect_elf(cle, arch, asm_path, elf_path, clang, objdump):
    target = f"{arch}-unknown-linux-musl"
    with tempfile.TemporaryDirectory() as tmp:
        ref_obj = pathlib.Path(tmp) / f"ref-{arch}.o"
        subprocess.run(
            [clang, f"--target={target}", "-c", str(asm_path), "-o", str(ref_obj)],
            check=True,
        )
        ref = cle.Elf(ref_obj)
        linked = cle.Elf(elf_path)
        if not cle.check_linked_elf(ref, linked):
            raise SystemExit(f"check-linked-elf.py rejected {elf_path}")

        entry_syms = [
            s for s in linked.syms
            if s["name"] in ("sphincs_verify", "__leanvm_proved_sphincs_verify") and s["shndx"] != cle.SHN_UNDEF
        ]
        entry_vaddr = entry_syms[0]["value"]
        ref_fns = ref.ref_functions()

        rc_shndx = None
        lh_shndx = None
        for idx, s in enumerate(ref.secs):
            if len(s["data"]) == 24 and struct.unpack("<3Q", s["data"]) == (8, 8, 10):
                lh_shndx = idx
            if len(s["data"]) == 192 and struct.unpack_from("<Q", s["data"], 0)[0] == 1:
                rc_shndx = idx
        if rc_shndx is None or lh_shndx is None:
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

        visit_func("sphincs_verify", entry_vaddr)

        fn_sizes = {}
        if arch == "x86_64":
            for name, (vaddr, rsize) in funcs.items():
                fn_sizes[name] = extract_x64_instr_sizes(elf_path, vaddr, rsize, objdump)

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


def emit_x64_case(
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
    stk_low = rsp_addr - 22304
    if aliased_mode is None:
        dmem_defs = f"""
private def {p}_d0 : DataMem := {{}}
private def {p}_d1 : DataMem := storeZeros {p}_d0 ({p}_rsp.toBitVec - BitVec.ofNat 64 sphincsStackSize) sphincsStackSize
private def {p}_d2 : DataMem := storeBytes {p}_d1 {p}_rsp.toBitVec (wordBytes (UInt64.ofBitVec {p}_ret.toBitVec))
private def {p}_d3 : DataMem := storeBytes {p}_d2 ({rc_vaddr:#x} : BitVec 64) roundConstsBytes
private def {p}_d4 : DataMem := storeBytes {p}_d3 ({lh_vaddr:#x} : BitVec 64) layerHeightsBytes
private def {p}_d5 : DataMem := storeBytes {p}_d4 {p}_pk.toBitVec {pk_expr}
private def {p}_d6 : DataMem := storeBytes {p}_d5 {p}_msg.toBitVec {msg_expr}
private def {p}_d7 : DataMem := storeBytes {p}_d6 {p}_sig.toBitVec {sig_expr}
private def {p}_d8 : DataMem := storeBytes {p}_d7 ({got_memcpy:#x} : BitVec 64) (Int.toBytes 8 (Labels.label "memcpy").toBitVec.toInt)
private def {p}_dmem : DataMem := storeBytes {p}_d8 ({got_memset:#x} : BitVec 64) (Int.toBytes 8 (Labels.label "memset").toBitVec.toInt)
"""
        buf_proofs = f"""
  have hretB : BytesAt {p}_dmem {p}_rsp.toBitVec (wordBytes (UInt64.ofBitVec {p}_ret.toBitVec)) := by
    have b2 : BytesAt {p}_d2 {p}_rsp.toBitVec _ := bytesAt_of_storeBytes _ _ _ (by omega)
    have b3 : BytesAt {p}_d3 {p}_rsp.toBitVec _ := bytesAt_storeBytes_other b2 (by omega) (by omega) (by omega)
    have b4 : BytesAt {p}_d4 {p}_rsp.toBitVec _ := bytesAt_storeBytes_other b3 (by omega) (by omega) (by omega)
    have b5 : BytesAt {p}_d5 {p}_rsp.toBitVec _ := bytesAt_storeBytes_other b4 (by omega) (by omega) (by omega)
    have b6 : BytesAt {p}_d6 {p}_rsp.toBitVec _ := bytesAt_storeBytes_other b5 (by omega) (by omega) (by omega)
    have b7 : BytesAt {p}_d7 {p}_rsp.toBitVec _ := bytesAt_storeBytes_other b6 (by omega) (by omega) (by omega)
    have b8 : BytesAt {p}_d8 {p}_rsp.toBitVec _ := bytesAt_storeBytes_other b7 (by omega) (by omega) (by omega)
    exact bytesAt_storeBytes_other b8 (by omega) (by omega) (by omega)
  have hstackLowB : BytesAt {p}_dmem ({p}_rsp.toBitVec - BitVec.ofNat 64 sphincsStackSize)
      (List.replicate sphincsStackSize 0) := by
    have hlen : (List.replicate sphincsStackSize (0 : UInt8)).length = sphincsStackSize := List.length_replicate
    have b1 : BytesAt {p}_d1 _ _ := bytesAt_of_storeZeros _ _ _ (by omega)
    have b2 : BytesAt {p}_d2 _ _ := bytesAt_storeBytes_other b1 (by omega) (by omega) (by omega)
    have b3 : BytesAt {p}_d3 _ _ := bytesAt_storeBytes_other b2 (by omega) (by omega) (by omega)
    have b4 : BytesAt {p}_d4 _ _ := bytesAt_storeBytes_other b3 (by omega) (by omega) (by omega)
    have b5 : BytesAt {p}_d5 _ _ := bytesAt_storeBytes_other b4 (by omega) (by omega) (by omega)
    have b6 : BytesAt {p}_d6 _ _ := bytesAt_storeBytes_other b5 (by omega) (by omega) (by omega)
    have b7 : BytesAt {p}_d7 _ _ := bytesAt_storeBytes_other b6 (by omega) (by omega) (by omega)
    have b8 : BytesAt {p}_d8 _ _ := bytesAt_storeBytes_other b7 (by omega) (by omega) (by omega)
    exact bytesAt_storeBytes_other b8 (by omega) (by omega) (by omega)
  have hrcB : BytesAt {p}_dmem ({rc_vaddr:#x} : BitVec 64) roundConstsBytes := by
    have b3 : BytesAt {p}_d3 _ _ := bytesAt_of_storeBytes _ _ _ (by omega)
    have b4 : BytesAt {p}_d4 _ _ := bytesAt_storeBytes_other b3 (by omega) (by omega) (by omega)
    have b5 : BytesAt {p}_d5 _ _ := bytesAt_storeBytes_other b4 (by omega) (by omega) (by omega)
    have b6 : BytesAt {p}_d6 _ _ := bytesAt_storeBytes_other b5 (by omega) (by omega) (by omega)
    have b7 : BytesAt {p}_d7 _ _ := bytesAt_storeBytes_other b6 (by omega) (by omega) (by omega)
    have b8 : BytesAt {p}_d8 _ _ := bytesAt_storeBytes_other b7 (by omega) (by omega) (by omega)
    exact bytesAt_storeBytes_other b8 (by omega) (by omega) (by omega)
  have hlhB : BytesAt {p}_dmem ({lh_vaddr:#x} : BitVec 64) layerHeightsBytes := by
    have b4 : BytesAt {p}_d4 _ _ := bytesAt_of_storeBytes _ _ _ (by omega)
    have b5 : BytesAt {p}_d5 _ _ := bytesAt_storeBytes_other b4 (by omega) (by omega) (by omega)
    have b6 : BytesAt {p}_d6 _ _ := bytesAt_storeBytes_other b5 (by omega) (by omega) (by omega)
    have b7 : BytesAt {p}_d7 _ _ := bytesAt_storeBytes_other b6 (by omega) (by omega) (by omega)
    have b8 : BytesAt {p}_d8 _ _ := bytesAt_storeBytes_other b7 (by omega) (by omega) (by omega)
    exact bytesAt_storeBytes_other b8 (by omega) (by omega) (by omega)
  have hpkB : BytesAt {p}_dmem {p}_pk.toBitVec {pk_expr} := by
    have b5 : BytesAt {p}_d5 _ _ := bytesAt_of_storeBytes _ _ _ (by omega)
    have b6 : BytesAt {p}_d6 _ _ := bytesAt_storeBytes_other b5 (by omega) (by omega) (by omega)
    have b7 : BytesAt {p}_d7 _ _ := bytesAt_storeBytes_other b6 (by omega) (by omega) (by omega)
    have b8 : BytesAt {p}_d8 _ _ := bytesAt_storeBytes_other b7 (by omega) (by omega) (by omega)
    exact bytesAt_storeBytes_other b8 (by omega) (by omega) (by omega)
  have hmsgB : BytesAt {p}_dmem {p}_msg.toBitVec {msg_expr} := by
    have b6 : BytesAt {p}_d6 _ _ := bytesAt_of_storeBytes _ _ _ (by omega)
    have b7 : BytesAt {p}_d7 _ _ := bytesAt_storeBytes_other b6 (by omega) (by omega) (by omega)
    have b8 : BytesAt {p}_d8 _ _ := bytesAt_storeBytes_other b7 (by omega) (by omega) (by omega)
    exact bytesAt_storeBytes_other b8 (by omega) (by omega) (by omega)
  have hsigB : BytesAt {p}_dmem {p}_sig.toBitVec {sig_expr} := by
    have b7 : BytesAt {p}_d7 _ _ := bytesAt_of_storeBytes _ _ _ (by omega)
    have b8 : BytesAt {p}_d8 _ _ := bytesAt_storeBytes_other b7 (by omega) (by omega) (by omega)
    exact bytesAt_storeBytes_other b8 (by omega) (by omega) (by omega)
  have hgot1B : BytesAt {p}_dmem ({got_memcpy:#x} : BitVec 64)
      (Int.toBytes 8 (Labels.label "memcpy").toBitVec.toInt) := by
    have b8 : BytesAt {p}_d8 _ _ := bytesAt_of_storeBytes _ _ _ (by omega)
    exact bytesAt_storeBytes_other b8 (by omega) (by omega) (by omega)
  have hgot2B : BytesAt {p}_dmem ({got_memset:#x} : BitVec 64)
      (Int.toBytes 8 (Labels.label "memset").toBitVec.toInt) :=
    bytesAt_of_storeBytes _ _ _ (by omega)
"""
    else:
        pk_off, msg_off = aliased_mode
        dmem_defs = f"""
private def {p}_d0 : DataMem := {{}}
private def {p}_d1 : DataMem := storeZeros {p}_d0 ({p}_rsp.toBitVec - BitVec.ofNat 64 sphincsStackSize) sphincsStackSize
private def {p}_d2 : DataMem := storeBytes {p}_d1 {p}_rsp.toBitVec (wordBytes (UInt64.ofBitVec {p}_ret.toBitVec))
private def {p}_d3 : DataMem := storeBytes {p}_d2 ({rc_vaddr:#x} : BitVec 64) roundConstsBytes
private def {p}_d4 : DataMem := storeBytes {p}_d3 ({lh_vaddr:#x} : BitVec 64) layerHeightsBytes
private def {p}_d5 : DataMem := storeBytes {p}_d4 {p}_sig.toBitVec {sig_expr}
private def {p}_d6 : DataMem := storeBytes {p}_d5 ({got_memcpy:#x} : BitVec 64) (Int.toBytes 8 (Labels.label "memcpy").toBitVec.toInt)
private def {p}_dmem : DataMem := storeBytes {p}_d6 ({got_memset:#x} : BitVec 64) (Int.toBytes 8 (Labels.label "memset").toBitVec.toInt)
"""
        buf_proofs = f"""
  have hretB : BytesAt {p}_dmem {p}_rsp.toBitVec (wordBytes (UInt64.ofBitVec {p}_ret.toBitVec)) := by
    have b2 : BytesAt {p}_d2 {p}_rsp.toBitVec _ := bytesAt_of_storeBytes _ _ _ (by omega)
    have b3 : BytesAt {p}_d3 {p}_rsp.toBitVec _ := bytesAt_storeBytes_other b2 (by omega) (by omega) (by omega)
    have b4 : BytesAt {p}_d4 {p}_rsp.toBitVec _ := bytesAt_storeBytes_other b3 (by omega) (by omega) (by omega)
    have b5 : BytesAt {p}_d5 {p}_rsp.toBitVec _ := bytesAt_storeBytes_other b4 (by omega) (by omega) (by omega)
    have b6 : BytesAt {p}_d6 {p}_rsp.toBitVec _ := bytesAt_storeBytes_other b5 (by omega) (by omega) (by omega)
    exact bytesAt_storeBytes_other b6 (by omega) (by omega) (by omega)
  have hstackLowB : BytesAt {p}_dmem ({p}_rsp.toBitVec - BitVec.ofNat 64 sphincsStackSize)
      (List.replicate sphincsStackSize 0) := by
    have hlen : (List.replicate sphincsStackSize (0 : UInt8)).length = sphincsStackSize := List.length_replicate
    have b1 : BytesAt {p}_d1 _ _ := bytesAt_of_storeZeros _ _ _ (by omega)
    have b2 : BytesAt {p}_d2 _ _ := bytesAt_storeBytes_other b1 (by omega) (by omega) (by omega)
    have b3 : BytesAt {p}_d3 _ _ := bytesAt_storeBytes_other b2 (by omega) (by omega) (by omega)
    have b4 : BytesAt {p}_d4 _ _ := bytesAt_storeBytes_other b3 (by omega) (by omega) (by omega)
    have b5 : BytesAt {p}_d5 _ _ := bytesAt_storeBytes_other b4 (by omega) (by omega) (by omega)
    have b6 : BytesAt {p}_d6 _ _ := bytesAt_storeBytes_other b5 (by omega) (by omega) (by omega)
    exact bytesAt_storeBytes_other b6 (by omega) (by omega) (by omega)
  have hrcB : BytesAt {p}_dmem ({rc_vaddr:#x} : BitVec 64) roundConstsBytes := by
    have b3 : BytesAt {p}_d3 _ _ := bytesAt_of_storeBytes _ _ _ (by omega)
    have b4 : BytesAt {p}_d4 _ _ := bytesAt_storeBytes_other b3 (by omega) (by omega) (by omega)
    have b5 : BytesAt {p}_d5 _ _ := bytesAt_storeBytes_other b4 (by omega) (by omega) (by omega)
    have b6 : BytesAt {p}_d6 _ _ := bytesAt_storeBytes_other b5 (by omega) (by omega) (by omega)
    exact bytesAt_storeBytes_other b6 (by omega) (by omega) (by omega)
  have hlhB : BytesAt {p}_dmem ({lh_vaddr:#x} : BitVec 64) layerHeightsBytes := by
    have b4 : BytesAt {p}_d4 _ _ := bytesAt_of_storeBytes _ _ _ (by omega)
    have b5 : BytesAt {p}_d5 _ _ := bytesAt_storeBytes_other b4 (by omega) (by omega) (by omega)
    have b6 : BytesAt {p}_d6 _ _ := bytesAt_storeBytes_other b5 (by omega) (by omega) (by omega)
    exact bytesAt_storeBytes_other b6 (by omega) (by omega) (by omega)
  have hsigB : BytesAt {p}_dmem {p}_sig.toBitVec {sig_expr} := by
    have b5 : BytesAt {p}_d5 _ _ := bytesAt_of_storeBytes _ _ _ (by omega)
    have b6 : BytesAt {p}_d6 _ _ := bytesAt_storeBytes_other b5 (by omega) (by omega) (by omega)
    exact bytesAt_storeBytes_other b6 (by omega) (by omega) (by omega)
  have hpkB : BytesAt {p}_dmem {p}_pk.toBitVec {pk_expr} := by
    have hs := bytesAt_subslice hsigB (off := {pk_off}) (len := pkSize) (by rw [hsigListLen]; omega)
    have ha : {p}_pk.toBitVec = {p}_sig.toBitVec + BitVec.ofNat 64 {pk_off} := by decide
    rw [ha]; unfold {pk_expr}; exact hs
  have hmsgB : BytesAt {p}_dmem {p}_msg.toBitVec {msg_expr} := by
    have hs := bytesAt_subslice hsigB (off := {msg_off}) (len := msgSize) (by rw [hsigListLen]; omega)
    have ha : {p}_msg.toBitVec = {p}_sig.toBitVec + BitVec.ofNat 64 {msg_off} := by decide
    rw [ha]; unfold {msg_expr}; exact hs
  have hgot1B : BytesAt {p}_dmem ({got_memcpy:#x} : BitVec 64)
      (Int.toBytes 8 (Labels.label "memcpy").toBitVec.toInt) := by
    have b6 : BytesAt {p}_d6 _ _ := bytesAt_of_storeBytes _ _ _ (by omega)
    exact bytesAt_storeBytes_other b6 (by omega) (by omega) (by omega)
  have hgot2B : BytesAt {p}_dmem ({got_memset:#x} : BitVec 64)
      (Int.toBytes 8 (Labels.label "memset").toBitVec.toInt) :=
    bytesAt_of_storeBytes _ _ _ (by omega)
"""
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
    StackOk {p}_state sphincsStackSize ∧
    BytesAt {p}_state.dmem (rspOf {p}_state) (wordBytes (UInt64.ofBitVec {p}_ret.toBitVec)) ∧
    ReadOnlyBuf {p}_state.dmem roundConstsAddr roundConstsBytes {p}_state (sphincsStackSize + retAddrSize) ∧
    ReadOnlyBuf {p}_state.dmem layerHeightsAddr layerHeightsBytes {p}_state (sphincsStackSize + retAddrSize) ∧
    ReadOnlyBuf {p}_state.dmem (reg {p}_state .rdi) {pk_vec_expr}.toList {p}_state (sphincsStackSize + retAddrSize) ∧
    ReadOnlyBuf {p}_state.dmem (reg {p}_state .rsi) {msg_vec_expr}.toList {p}_state (sphincsStackSize + retAddrSize) ∧
    ReadOnlyBuf {p}_state.dmem (reg {p}_state .rdx) {sig_vec_expr}.toList {p}_state (sphincsStackSize + retAddrSize) ∧
    GotSlotsOk {p}_state sphincsStackSize ["memcpy", "memset"] := by
  have hrcLen : roundConstsBytes.length = 192 := roundConstsSize_eq
  have hlhLen : layerHeightsBytes.length = 24 := layerHeightsBytes_length
  have hgot1Len : (Int.toBytes 8 (Labels.label "memcpy").toBitVec.toInt).length = 8 := Int.toBytes_length _ _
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
  have hstkToNat : ({p}_rsp.toBitVec - BitVec.ofNat 64 sphincsStackSize).toNat = {stk_low:#x} := by
    rw [sphincsStackSize_eq]; decide
  have hrspToNat : {p}_rsp.toBitVec.toNat = {rsp_addr:#x} := rfl
  have hpkToNat : {p}_pk.toBitVec.toNat = {pk_addr:#x} := rfl
  have hmsgToNat : {p}_msg.toBitVec.toNat = {msg_addr:#x} := rfl
  have hsigToNat : {p}_sig.toBitVec.toNat = {sig_addr:#x} := rfl
  have hrcToNat : ({rc_vaddr:#x} : BitVec 64).toNat = {rc_vaddr:#x} := rfl
  have hlhToNat : ({lh_vaddr:#x} : BitVec 64).toNat = {lh_vaddr:#x} := rfl
  have hgot1ToNat : ({got_memcpy:#x} : BitVec 64).toNat = {got_memcpy:#x} := rfl
  have hgot2ToNat : ({got_memset:#x} : BitVec 64).toNat = {got_memset:#x} := rfl
  have hstkSz : sphincsStackSize = 22304 := sphincsStackSize_eq
  have hretSz : retAddrSize = 8 := rfl
  have hpkSz : pkSize = 32 := rfl
  have hmsgSz : msgSize = 32 := rfl
  have hsigSz : sigSize = 7740 := rfl
{buf_proofs}
  have hStackOk : StackOk {p}_state sphincsStackSize := by
    refine ⟨by rw [hrsp]; omega, by rw [hrsp]; omega, fun i hi => ?_⟩
    rw [hrsp, hdmem]
    by_cases hlt : i < sphincsStackSize
    · have hb := hstackLowB i (by simpa using hlt)
      rw [hb]; rfl
    · have hj : i - sphincsStackSize < 8 := by omega
      have haddr : ({p}_rsp.toBitVec - BitVec.ofNat 64 sphincsStackSize) + BitVec.ofNat 64 i =
          {p}_rsp.toBitVec + BitVec.ofNat 64 (i - sphincsStackSize) := by
        have hsplit : BitVec.ofNat 64 i = BitVec.ofNat 64 sphincsStackSize + BitVec.ofNat 64 (i - sphincsStackSize) := by
          rw [← BitVec.ofNat_add, Nat.add_sub_of_le (by omega)]
        rw [hsplit, ← BitVec.add_assoc, BitVec.sub_add_cancel]
      have hb := hretB (i - sphincsStackSize) (by rw [hretLen]; exact hj)
      rw [haddr, hb]; rfl
  refine ⟨hStackOk, by rw [hdmem, hrsp]; exact hretB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by rw [hdmem, real_rcAddr]; exact hrcB, by rw [real_rcAddr]; unfold NoWrap; omega,
      by rw [real_rcAddr]; unfold SphincsVerifier.Disjoint Apart stackBottomAddr stackBelow; rw [hrsp]; omega⟩
  · refine ⟨by rw [hdmem, real_lhAddr]; exact hlhB, by rw [real_lhAddr]; unfold NoWrap; omega,
      by rw [real_lhAddr]; unfold SphincsVerifier.Disjoint Apart stackBottomAddr stackBelow; rw [hrsp]; omega⟩
  · refine ⟨by rw [hdmem, hrdi, hpkVecEq]; exact hpkB, by rw [hrdi, hpkVecEq]; unfold NoWrap; omega,
      by rw [hrdi, hpkVecEq]; unfold SphincsVerifier.Disjoint Apart stackBottomAddr stackBelow; rw [hrsp]; omega⟩
  · refine ⟨by rw [hdmem, hrsi, hmsgVecEq]; exact hmsgB, by rw [hrsi, hmsgVecEq]; unfold NoWrap; omega,
      by rw [hrsi, hmsgVecEq]; unfold SphincsVerifier.Disjoint Apart stackBottomAddr stackBelow; rw [hrsp]; omega⟩
  · refine ⟨by rw [hdmem, hrdx, hsigVecEq]; exact hsigB, by rw [hrdx, hsigVecEq]; unfold NoWrap; omega,
      by rw [hrdx, hsigVecEq]; unfold SphincsVerifier.Disjoint Apart stackBottomAddr stackBelow; rw [hrsp]; omega⟩
  · refine ⟨fun l hl => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact ⟨by rw [hdmem]; exact hgot1B, by change NoWrap ({got_memcpy:#x} : BitVec 64) 8; unfold NoWrap; omega,
          by change Apart ({got_memcpy:#x} : BitVec 64) 8 (rspOf {p}_state - BitVec.ofNat 64 sphincsStackSize) (sphincsStackSize + 8)
             rw [hrsp]; unfold Apart; omega,
          fun _ ha => nomatch ha⟩
      · exact ⟨by rw [hdmem]; exact hgot2B, by change NoWrap ({got_memset:#x} : BitVec 64) 8; unfold NoWrap; omega,
          by change Apart ({got_memset:#x} : BitVec 64) 8 (rspOf {p}_state - BitVec.ofNat 64 sphincsStackSize) (sphincsStackSize + 8)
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
        reg finalState.data .rax = (if _root_.Sphincs.verifyWithKeccak
          (Native.SphincsVerifier.decodePk {pk_vec_expr}.toList)
          (Native.SphincsVerifier.decodeMsg {msg_vec_expr}.toList)
          (Native.SphincsVerifier.decodeSig {sig_vec_expr}.toList) then 1 else 0) ∧
        SameOutside {p}_state.dmem finalState.data.dmem
          (InRange (stackBottomAddr {p}_state sphincsStackSize) sphincsStackSize) ∧
        CalleeSavedAndMemKept {p}_state finalState.data ∧
        finalState.data.zmms = {p}_state.zmms ∧
        finalState.data.df = {p}_state.df)
      ⟨{p}_state, label NativeRustcX64.Sphincs.SphincsVerify.entryLabel⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := {p}_premises
  exact real_elf_verify_correct {pk_vec_expr} {msg_vec_expr} {sig_vec_expr}
    {p}_state {p}_ret h1 h2 h3 h4 h5 h6 h7 h8

theorem {p}_confined :
    let allowedRegions := [
      (stackBottomAddr {p}_state sphincsStackSize, sphincsStackSize + retAddrSize),
      (reg {p}_state .rdi, pkSize), (reg {p}_state .rsi, msgSize), (reg {p}_state .rdx, sigSize),
      (roundConstsAddr, roundConstsSize),
      (layerHeightsAddr, layerHeightsSize),
      (gotAddr "memcpy", gotSlotSize), (gotAddr "memset", gotSlotSize)]
    let confinedState := {{ {p}_state with dmem := restrictMemory {p}_state.dmem allowedRegions }}
    (∀ addr, ¬ InRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = {p}_ret ∧
        rspOf finalState.data = rspOf confinedState + 8#64 ∧
        reg finalState.data .rax = (if _root_.Sphincs.verifyWithKeccak
          (Native.SphincsVerifier.decodePk {pk_vec_expr}.toList)
          (Native.SphincsVerifier.decodeMsg {msg_vec_expr}.toList)
          (Native.SphincsVerifier.decodeSig {sig_vec_expr}.toList) then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottomAddr confinedState sphincsStackSize) sphincsStackSize) ∧
        CalleeSavedAndMemKept confinedState finalState.data ∧
        finalState.data.zmms = confinedState.zmms ∧
        finalState.data.df = confinedState.df)
      ⟨confinedState, label NativeRustcX64.Sphincs.SphincsVerify.entryLabel⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := {p}_premises
  exact real_elf_verify_confined {pk_vec_expr} {msg_vec_expr} {sig_vec_expr}
    {p}_state {p}_ret h1 h2 h3 h4 h5 h6 h7 h8
"""


def emit_arm64_case(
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
    stk_low = sp_addr - 22192
    if aliased_mode is None:
        dmem_defs = f"""
private def {p}_d0 : DataMem := {{}}
private def {p}_d1 : DataMem := storeZeros {p}_d0 ({p}_sp.toBitVec - BitVec.ofNat 64 sphincsStackSize) sphincsStackSize
private def {p}_d2 : DataMem := storeBytes {p}_d1 ({rc_vaddr:#x} : BitVec 64) roundConstsBytes
private def {p}_d3 : DataMem := storeBytes {p}_d2 ({lh_vaddr:#x} : BitVec 64) layerHeightsBytes
private def {p}_d4 : DataMem := storeBytes {p}_d3 {p}_sig.toBitVec {sig_expr}
private def {p}_d5 : DataMem := storeBytes {p}_d4 {p}_msg.toBitVec {msg_expr}
private def {p}_dmem : DataMem := storeBytes {p}_d5 {p}_pk.toBitVec {pk_expr}
"""
        buf_proofs = f"""
  have hstackLowB : BytesAt {p}_dmem ({p}_sp.toBitVec - BitVec.ofNat 64 sphincsStackSize)
      (List.replicate sphincsStackSize 0) := by
    have hlen : (List.replicate sphincsStackSize (0 : UInt8)).length = sphincsStackSize := List.length_replicate
    have b1 : BytesAt {p}_d1 _ _ := bytesAt_of_storeZeros _ _ _ (by omega)
    have b2 : BytesAt {p}_d2 _ _ := bytesAt_storeBytes_other b1 (by omega) (by omega) (by omega)
    have b3 : BytesAt {p}_d3 _ _ := bytesAt_storeBytes_other b2 (by omega) (by omega) (by omega)
    have b4 : BytesAt {p}_d4 _ _ := bytesAt_storeBytes_other b3 (by omega) (by omega) (by omega)
    have b5 : BytesAt {p}_d5 _ _ := bytesAt_storeBytes_other b4 (by omega) (by omega) (by omega)
    exact bytesAt_storeBytes_other b5 (by omega) (by omega) (by omega)
  have hrcB : BytesAt {p}_dmem ({rc_vaddr:#x} : BitVec 64) roundConstsBytes := by
    have b2 : BytesAt {p}_d2 _ _ := bytesAt_of_storeBytes _ _ _ (by omega)
    have b3 : BytesAt {p}_d3 _ _ := bytesAt_storeBytes_other b2 (by omega) (by omega) (by omega)
    have b4 : BytesAt {p}_d4 _ _ := bytesAt_storeBytes_other b3 (by omega) (by omega) (by omega)
    have b5 : BytesAt {p}_d5 _ _ := bytesAt_storeBytes_other b4 (by omega) (by omega) (by omega)
    exact bytesAt_storeBytes_other b5 (by omega) (by omega) (by omega)
  have hlhB : BytesAt {p}_dmem ({lh_vaddr:#x} : BitVec 64) layerHeightsBytes := by
    have b3 : BytesAt {p}_d3 _ _ := bytesAt_of_storeBytes _ _ _ (by omega)
    have b4 : BytesAt {p}_d4 _ _ := bytesAt_storeBytes_other b3 (by omega) (by omega) (by omega)
    have b5 : BytesAt {p}_d5 _ _ := bytesAt_storeBytes_other b4 (by omega) (by omega) (by omega)
    exact bytesAt_storeBytes_other b5 (by omega) (by omega) (by omega)
  have hsigB : BytesAt {p}_dmem {p}_sig.toBitVec {sig_expr} := by
    have b4 : BytesAt {p}_d4 _ _ := bytesAt_of_storeBytes _ _ _ (by omega)
    have b5 : BytesAt {p}_d5 _ _ := bytesAt_storeBytes_other b4 (by omega) (by omega) (by omega)
    exact bytesAt_storeBytes_other b5 (by omega) (by omega) (by omega)
  have hmsgB : BytesAt {p}_dmem {p}_msg.toBitVec {msg_expr} := by
    have b5 : BytesAt {p}_d5 _ _ := bytesAt_of_storeBytes _ _ _ (by omega)
    exact bytesAt_storeBytes_other b5 (by omega) (by omega) (by omega)
  have hpkB : BytesAt {p}_dmem {p}_pk.toBitVec {pk_expr} :=
    bytesAt_of_storeBytes _ _ _ (by omega)
"""
    else:
        pk_off, msg_off = aliased_mode
        dmem_defs = f"""
private def {p}_d0 : DataMem := {{}}
private def {p}_d1 : DataMem := storeZeros {p}_d0 ({p}_sp.toBitVec - BitVec.ofNat 64 sphincsStackSize) sphincsStackSize
private def {p}_d2 : DataMem := storeBytes {p}_d1 ({rc_vaddr:#x} : BitVec 64) roundConstsBytes
private def {p}_d3 : DataMem := storeBytes {p}_d2 {p}_sig.toBitVec {sig_expr}
private def {p}_dmem : DataMem := storeBytes {p}_d3 ({lh_vaddr:#x} : BitVec 64) layerHeightsBytes
"""
        buf_proofs = f"""
  have hstackLowB : BytesAt {p}_dmem ({p}_sp.toBitVec - BitVec.ofNat 64 sphincsStackSize)
      (List.replicate sphincsStackSize 0) := by
    have hlen : (List.replicate sphincsStackSize (0 : UInt8)).length = sphincsStackSize := List.length_replicate
    have b1 : BytesAt {p}_d1 _ _ := bytesAt_of_storeZeros _ _ _ (by omega)
    have b2 : BytesAt {p}_d2 _ _ := bytesAt_storeBytes_other b1 (by omega) (by omega) (by omega)
    have b3 : BytesAt {p}_d3 _ _ := bytesAt_storeBytes_other b2 (by omega) (by omega) (by omega)
    exact bytesAt_storeBytes_other b3 (by omega) (by omega) (by omega)
  have hrcB : BytesAt {p}_dmem ({rc_vaddr:#x} : BitVec 64) roundConstsBytes := by
    have b2 : BytesAt {p}_d2 _ _ := bytesAt_of_storeBytes _ _ _ (by omega)
    have b3 : BytesAt {p}_d3 _ _ := bytesAt_storeBytes_other b2 (by omega) (by omega) (by omega)
    exact bytesAt_storeBytes_other b3 (by omega) (by omega) (by omega)
  have hsigB : BytesAt {p}_dmem {p}_sig.toBitVec {sig_expr} := by
    have b3 : BytesAt {p}_d3 _ _ := bytesAt_of_storeBytes _ _ _ (by omega)
    exact bytesAt_storeBytes_other b3 (by omega) (by omega) (by omega)
  have hlhB : BytesAt {p}_dmem ({lh_vaddr:#x} : BitVec 64) layerHeightsBytes :=
    bytesAt_of_storeBytes _ _ _ (by omega)
  have hpkB : BytesAt {p}_dmem {p}_pk.toBitVec {pk_expr} := by
    have hs := bytesAt_subslice hsigB (off := {pk_off}) (len := pkSize) (by rw [hsigListLen]; omega)
    have ha : {p}_pk.toBitVec = {p}_sig.toBitVec + BitVec.ofNat 64 {pk_off} := by decide
    rw [ha]; unfold {pk_expr}; exact hs
  have hmsgB : BytesAt {p}_dmem {p}_msg.toBitVec {msg_expr} := by
    have hs := bytesAt_subslice hsigB (off := {msg_off}) (len := msgSize) (by rw [hsigListLen]; omega)
    have ha : {p}_msg.toBitVec = {p}_sig.toBitVec + BitVec.ofNat 64 {msg_off} := by decide
    rw [ha]; unfold {msg_expr}; exact hs
"""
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
    StackOk {p}_state sphincsStackSize ∧
    ReadOnlyBuf {p}_state.dmem roundConstsAddr roundConstsBytes {p}_state sphincsStackSize ∧
    ReadOnlyBuf {p}_state.dmem layerHeightsAddr layerHeightsBytes {p}_state sphincsStackSize ∧
    ReadOnlyBuf {p}_state.dmem {p}_state.regs.X0.toBitVec {pk_vec_expr}.toList {p}_state sphincsStackSize ∧
    ReadOnlyBuf {p}_state.dmem {p}_state.regs.X1.toBitVec {msg_vec_expr}.toList {p}_state sphincsStackSize ∧
    ReadOnlyBuf {p}_state.dmem {p}_state.regs.X2.toBitVec {sig_vec_expr}.toList {p}_state sphincsStackSize := by
  have hrcLen : roundConstsBytes.length = 192 := roundConstsSize_eq
  have hlhLen : layerHeightsBytes.length = 24 := layerHeightsBytes_length
  have hpkListLen : {pk_expr}.length = pkSize := {pk_len_thm}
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
  have hstkToNat : ({p}_sp.toBitVec - BitVec.ofNat 64 sphincsStackSize).toNat = {stk_low:#x} := by
    rw [sphincsStackSize_eq]; decide
  have hspToNat : {p}_sp.toNat = {sp_addr:#x} := rfl
  have hpkToNat : {p}_pk.toBitVec.toNat = {pk_addr:#x} := rfl
  have hmsgToNat : {p}_msg.toBitVec.toNat = {msg_addr:#x} := rfl
  have hsigToNat : {p}_sig.toBitVec.toNat = {sig_addr:#x} := rfl
  have hrcToNat : ({rc_vaddr:#x} : BitVec 64).toNat = {rc_vaddr:#x} := rfl
  have hlhToNat : ({lh_vaddr:#x} : BitVec 64).toNat = {lh_vaddr:#x} := rfl
  have hstkSz : sphincsStackSize = 22192 := sphincsStackSize_eq
  have hpkSz : pkSize = 32 := rfl
  have hmsgSz : msgSize = 32 := rfl
  have hsigSz : sigSize = 7740 := rfl
{buf_proofs}
  have hStackOk : StackOk {p}_state sphincsStackSize := by
    refine ⟨by rw [hsp]; omega, by rw [hsp]; omega, fun i hi => ?_⟩
    rw [hsp, hdmem]
    have hb := hstackLowB i (by simpa using hi)
    rw [hb]; rfl
  refine ⟨hStackOk, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by rw [hdmem, real_rcAddr]; exact hrcB, by rw [real_rcAddr]; unfold NoWrap; omega,
      by rw [real_rcAddr]; unfold SphincsVerifier.Disjoint Apart stackBottomAddr stackBelow; rw [hsp]; omega⟩
  · refine ⟨by rw [hdmem, real_lhAddr]; exact hlhB, by rw [real_lhAddr]; unfold NoWrap; omega,
      by rw [real_lhAddr]; unfold SphincsVerifier.Disjoint Apart stackBottomAddr stackBelow; rw [hsp]; omega⟩
  · refine ⟨by rw [hdmem, hx0, hpkVecEq]; exact hpkB, by rw [hx0, hpkVecEq]; unfold NoWrap; omega,
      by rw [hx0, hpkVecEq]; unfold SphincsVerifier.Disjoint Apart stackBottomAddr stackBelow; rw [hsp]; omega⟩
  · refine ⟨by rw [hdmem, hx1, hmsgVecEq]; exact hmsgB, by rw [hx1, hmsgVecEq]; unfold NoWrap; omega,
      by rw [hx1, hmsgVecEq]; unfold SphincsVerifier.Disjoint Apart stackBottomAddr stackBelow; rw [hsp]; omega⟩
  · refine ⟨by rw [hdmem, hx2, hsigVecEq]; exact hsigB, by rw [hx2, hsigVecEq]; unfold NoWrap; omega,
      by rw [hx2, hsigVecEq]; unfold SphincsVerifier.Disjoint Apart stackBottomAddr stackBelow; rw [hsp]; omega⟩

theorem {p}_correct :
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = returnAddrOf {p}_state ∧
        finalState.data.regs.X0 = (if _root_.Sphincs.verifyWithKeccak
          (Native.SphincsVerifier.decodePk {pk_vec_expr}.toList)
          (Native.SphincsVerifier.decodeMsg {msg_vec_expr}.toList)
          (Native.SphincsVerifier.decodeSig {sig_vec_expr}.toList) then 1 else 0) ∧
        SameOutside {p}_state.dmem finalState.data.dmem
          (InRange (stackBottomAddr {p}_state sphincsStackSize) sphincsStackSize) ∧
        CalleeSavedAndMemKept {p}_state finalState.data)
      ⟨{p}_state, label NativeRustcArm.Sphincs.SphincsVerify.entryLabel⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := {p}_premises
  exact real_elf_verify_correct {pk_vec_expr} {msg_vec_expr} {sig_vec_expr}
    {p}_state h1 h2 h3 h4 h5 h6

theorem {p}_confined :
    let allowedRegions := [
      (stackBottomAddr {p}_state sphincsStackSize, sphincsStackSize),
      ({p}_state.regs.X0.toBitVec, pkSize), ({p}_state.regs.X1.toBitVec, msgSize),
      ({p}_state.regs.X2.toBitVec, sigSize),
      (roundConstsAddr, roundConstsSize),
      (layerHeightsAddr, layerHeightsSize)]
    let confinedState := {{ {p}_state with dmem := restrictMemory {p}_state.dmem allowedRegions }}
    (∀ addr, ¬ InRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = returnAddrOf confinedState ∧
        finalState.data.regs.X0 = (if _root_.Sphincs.verifyWithKeccak
          (Native.SphincsVerifier.decodePk {pk_vec_expr}.toList)
          (Native.SphincsVerifier.decodeMsg {msg_vec_expr}.toList)
          (Native.SphincsVerifier.decodeSig {sig_vec_expr}.toList) then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottomAddr confinedState sphincsStackSize) sphincsStackSize) ∧
        CalleeSavedAndMemKept confinedState finalState.data)
      ⟨confinedState, label NativeRustcArm.Sphincs.SphincsVerify.entryLabel⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := {p}_premises
  exact real_elf_verify_confined {pk_vec_expr} {msg_vec_expr} {sig_vec_expr}
    {p}_state h1 h2 h3 h4 h5 h6
"""


def emit_x64_lean(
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
    fn_order = [
        ("memcpy", "Common.Memcpy.code"),
        ("memset", "Common.Memset.code"),
        ("sphincs_verify", "Sphincs.SphincsVerify.code"),
        ("_RNvCsndc0WgnAaH_9keccak2568keccak_f", "Common.KeccakF.code"),
        ("_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update", "Common.Update.code"),
        ("_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize", "Common.Finalize.code"),
    ]
    def fmt_list(xs):
        return "[" + ", ".join(str(x) for x in xs) + "]"

    rc_vaddr = rodata["rc"]
    lh_vaddr = rodata["lh"]
    got_memcpy = got_slots["memcpy"]
    got_memset = got_slots["memset"]

    size_defs = []
    raw_secs = []
    for idx, (sym, lean_code) in enumerate(fn_order):
        vaddr, rsize = funcs[sym]
        sizes = fn_sizes[sym]
        size_defs.append(f"private def instrSizes{idx} : List Nat := {fmt_list(sizes)}")
        raw_secs.append((
            vaddr,
            sym,
            f"  {{ vaddr := {vaddr:#x}, prog := {lean_code}, dirSizes := instrSizeList {lean_code} instrSizes{idx}, byteLen := {rsize} }}",
        ))
    raw_secs.append((
        rc_vaddr,
        "rc",
        f"  {{ vaddr := {rc_vaddr:#x}, prog := [.label roundConstantsLabel, .byteArray ⟨rcBytes.toArray⟩], dirSizes := [1, 1], byteLen := 192 }}",
    ))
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
        + format_byte_defs("wSig", sig_bytes, 7740)
    )

    primary_case = emit_x64_case(
        "real_elf_primary",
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
            "real_elf_edge_aliased",
            rc_vaddr, lh_vaddr, got_memcpy, got_memset,
            0x70000000, 0x12345678, 0x10002000, 0x10002000, 0x10002000,
            "edgeAliasPkList", "edgeAliasPkList", "wSigList",
            "edgeAliasPkList_len", "edgeAliasPkList_len", "wSigList_len",
            "edgeAliasPkVec", "edgeAliasPkVec", "wSigVec",
            "edgeAliasPkVec_toList", "edgeAliasPkVec_toList", "wSigVec_toList",
            aliased_mode=(0, 0),
        ))
        extra_blocks.append(emit_x64_case(
            "real_elf_edge_subslice_alias",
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
        high_stk_low = high_rsp - 22304
        extra_blocks.append(emit_x64_case(
            "real_elf_edge_high_stack",
            rc_vaddr, lh_vaddr, got_memcpy, got_memset,
            high_rsp, 0x12345678, high_stk_low - 32, high_stk_low - 64, high_stk_low - 64 - 7740,
            "wPkList", "wMsgList", "wSigList",
            "wPkList_len", "wMsgList_len", "wSigList_len",
            "wPkVec", "wMsgVec", "wSigVec",
            "wPkVec_toList", "wMsgVec_toList", "wSigVec_toList",
        ))
        # 3. Exact 2^64 upper boundary for NoWrap on sig (sig + 7740 == 2^64) + zero-gap adjacent stack
        high_sig = (1 << 64) - 7740
        extra_blocks.append(emit_x64_case(
            "real_elf_edge_high_sig",
            rc_vaddr, lh_vaddr, got_memcpy, got_memset,
            high_sig - 8, 0x12345678, high_sig - 8 - 22304 - 32, high_sig - 8 - 22304 - 64, high_sig,
            "wPkList", "wMsgList", "wSigList",
            "wPkList_len", "wMsgList_len", "wSigList_len",
            "wPkVec", "wMsgVec", "wSigVec",
            "wPkVec_toList", "wMsgVec_toList", "wSigVec_toList",
        ))
        # 4. Unaligned x86-64 stack (rsp % 16 == 1) with zero-gap pk below stackBottom and msg at rsp + 8
        unaligned_rsp = 0x70000001
        extra_blocks.append(emit_x64_case(
            "real_elf_edge_unaligned_stack",
            rc_vaddr, lh_vaddr, got_memcpy, got_memset,
            unaligned_rsp, 0x12345678, unaligned_rsp - 22304 - 32, unaligned_rsp + 8, unaligned_rsp + 8 + 32,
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

    safe_elf_path = str(elf_path).replace("/-", "/ -").replace("-/", "- /")
    return f"""import SphincsAsm.X64
import NativeRustcX64.Sphincs
import Elf.ElfWitness

/-!
# Concrete x86-64 Real-ELF Witness (`{safe_elf_path}`)

Auto-generated by `formal/lean_sig_asm/run/elf_witness.py`.
-/

namespace RealElfWitnessX64

open NativeRustc NativeRustc.ElfWitness
open NativeRustcX64 NativeRustcX64.SphincsVerifier LeanVM.Protocol.KeccakHash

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

theorem placed_memcpy : Placed Common.Memcpy.code (flatOffsetOf realSecs {idx_of['memcpy']}) :=
  placed_real (m := {idx_of['memcpy']}) (by decide)
theorem placed_memset : Placed Common.Memset.code (flatOffsetOf realSecs {idx_of['memset']}) :=
  placed_real (m := {idx_of['memset']}) (by decide)
theorem placed_sphincs : Placed Sphincs.SphincsVerify.code (flatOffsetOf realSecs {idx_of['sphincs_verify']}) :=
  placed_real (m := {idx_of['sphincs_verify']}) (by decide)
theorem placed_keccakF : Placed Common.KeccakF.code (flatOffsetOf realSecs {idx_of['_RNvCsndc0WgnAaH_9keccak2568keccak_f']}) :=
  placed_real (m := {idx_of['_RNvCsndc0WgnAaH_9keccak2568keccak_f']}) (by decide)
theorem placed_update : Placed Common.Update.code (flatOffsetOf realSecs {idx_of['_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update']}) :=
  placed_real (m := {idx_of['_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update']}) (by decide)
theorem placed_finalize : Placed Common.Finalize.code (flatOffsetOf realSecs {idx_of['_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize']}) :=
  placed_real (m := {idx_of['_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize']}) (by decide)

theorem real_rcAddr : roundConstsAddr = ({rc_vaddr:#x} : BitVec 64) := by
  have hp := placed_real (m := {idx_of['rc']}) (by decide)
  have hlab := hp.label (j := 0) (l := roundConstantsLabel) rfl
  have haddr := flatSecsOk_addrOf realLayout (ConstExpr.int64 0) realSecs rfl realSecs_ok (m := {idx_of['rc']}) (by decide)
  change (Labels.label roundConstantsLabel).toBitVec = _
  rw [hlab, Nat.add_zero]
  change ((Kraken.Layout.apply realLayout (flattenProg (ConstExpr.int64 0) realSecs)).addrOf (flatOffsetOf realSecs {idx_of['rc']})).toBitVec = _
  rw [haddr]
  decide

theorem real_lhAddr : layerHeightsAddr = ({lh_vaddr:#x} : BitVec 64) := by
  have hp := placed_real (m := {idx_of['lh']}) (by decide)
  have hlab := hp.label (j := 0) (l := layerHeightsLabel) rfl
  have haddr := flatSecsOk_addrOf realLayout (ConstExpr.int64 0) realSecs rfl realSecs_ok (m := {idx_of['lh']}) (by decide)
  change (Labels.label layerHeightsLabel).toBitVec = _
  rw [hlab, Nat.add_zero]
  change ((Kraken.Layout.apply realLayout (flattenProg (ConstExpr.int64 0) realSecs)).addrOf (flatOffsetOf realSecs {idx_of['lh']})).toBitVec = _
  rw [haddr]
  decide

theorem real_elf_verify_correct
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (retAddr : Int64)
    (hStackOk : StackOk initState sphincsStackSize)
    (hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState (sphincsStackSize + retAddrSize))
    (hLayerHeights : ReadOnlyBuf initState.dmem layerHeightsAddr layerHeightsBytes initState (sphincsStackSize + retAddrSize))
    (hPkBuf : ReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList initState (sphincsStackSize + retAddrSize))
    (hMsgBuf : ReadOnlyBuf initState.dmem (reg initState .rsi) msgBytes.toList initState (sphincsStackSize + retAddrSize))
    (hSigBuf : ReadOnlyBuf initState.dmem (reg initState .rdx) sigBytes.toList initState (sphincsStackSize + retAddrSize))
    (hGotSlots : GotSlotsOk initState sphincsStackSize ["memcpy", "memset"]) :
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf initState + 8#64 ∧
        reg finalState.data .rax = (if _root_.Sphincs.verifyWithKeccak
          (Native.SphincsVerifier.decodePk pkBytes.toList)
          (Native.SphincsVerifier.decodeMsg msgBytes.toList)
          (Native.SphincsVerifier.decodeSig sigBytes.toList) then 1 else 0) ∧
        SameOutside initState.dmem finalState.data.dmem
          (InRange (stackBottomAddr initState sphincsStackSize) sphincsStackSize) ∧
        CalleeSavedAndMemKept initState finalState.data ∧
        finalState.data.zmms = initState.zmms ∧
        finalState.data.df = initState.df)
      ⟨initState, label NativeRustcX64.Sphincs.SphincsVerify.entryLabel⟩ :=
  @SphincsAsm.X64.theorems_hold.verifyCorrect realHost
    _ placed_sphincs _ placed_memcpy _ placed_memset
    _ placed_keccakF _ placed_update _ placed_finalize
    pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
    hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf hGotSlots

theorem real_elf_verify_confined
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (retAddr : Int64)
    (hStackOk : StackOk initState sphincsStackSize)
    (hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState (sphincsStackSize + retAddrSize))
    (hLayerHeights : ReadOnlyBuf initState.dmem layerHeightsAddr layerHeightsBytes initState (sphincsStackSize + retAddrSize))
    (hPkBuf : ReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList initState (sphincsStackSize + retAddrSize))
    (hMsgBuf : ReadOnlyBuf initState.dmem (reg initState .rsi) msgBytes.toList initState (sphincsStackSize + retAddrSize))
    (hSigBuf : ReadOnlyBuf initState.dmem (reg initState .rdx) sigBytes.toList initState (sphincsStackSize + retAddrSize))
    (hGotSlots : GotSlotsOk initState sphincsStackSize ["memcpy", "memset"]) :
    let allowedRegions := [
      (stackBottomAddr initState sphincsStackSize, sphincsStackSize + retAddrSize),
      (reg initState .rdi, pkSize), (reg initState .rsi, msgSize), (reg initState .rdx, sigSize),
      (roundConstsAddr, roundConstsSize),
      (layerHeightsAddr, layerHeightsSize),
      (gotAddr "memcpy", gotSlotSize), (gotAddr "memset", gotSlotSize)]
    let confinedState := {{ initState with dmem := restrictMemory initState.dmem allowedRegions }}
    (∀ addr, ¬ InRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf confinedState + 8#64 ∧
        reg finalState.data .rax = (if _root_.Sphincs.verifyWithKeccak
          (Native.SphincsVerifier.decodePk pkBytes.toList)
          (Native.SphincsVerifier.decodeMsg msgBytes.toList)
          (Native.SphincsVerifier.decodeSig sigBytes.toList) then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottomAddr confinedState sphincsStackSize) sphincsStackSize) ∧
        CalleeSavedAndMemKept confinedState finalState.data ∧
        finalState.data.zmms = confinedState.zmms ∧
        finalState.data.df = confinedState.df)
      ⟨confinedState, label NativeRustcX64.Sphincs.SphincsVerify.entryLabel⟩ :=
  @SphincsAsm.X64.theorems_hold.verifyConfined realHost
    _ placed_sphincs _ placed_memcpy _ placed_memset
    _ placed_keccakF _ placed_update _ placed_finalize
    pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
    hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf hGotSlots

{COMMON_STORE_HELPERS}
{byte_defs}
{primary_case}
{"".join(extra_blocks)}
{chr(10).join(extra_axioms)}

end RealElfWitnessX64
"""


def emit_arm64_lean(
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
    fn_order = [
        ("memcpy", "Common.Memcpy.code"),
        ("memset", "Common.Memset.code"),
        ("sphincs_verify", "Sphincs.SphincsVerify.code"),
        ("_RNvCsndc0WgnAaH_9keccak2568keccak_f", "Common.KeccakF.code"),
        ("_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update", "Common.Update.code"),
        ("_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize", "Common.Finalize.code"),
    ]
    rc_vaddr = rodata["rc"]
    lh_vaddr = rodata["lh"]
    raw_secs = []
    for sym, lean_code in fn_order:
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
        + format_byte_defs("wSig", sig_bytes, 7740)
    )

    primary_case = emit_arm64_case(
        "real_elf_primary",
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
            "real_elf_edge_aliased",
            rc_vaddr, lh_vaddr,
            0x70000000, 0x12345678, 0x10002000, 0x10002000, 0x10002000,
            "edgeAliasPkList", "edgeAliasPkList", "wSigList",
            "edgeAliasPkList_len", "edgeAliasPkList_len", "wSigList_len",
            "edgeAliasPkVec", "edgeAliasPkVec", "wSigVec",
            "edgeAliasPkVec_toList", "edgeAliasPkVec_toList", "wSigVec_toList",
            aliased_mode=(0, 0),
        ))
        extra_blocks.append(emit_arm64_case(
            "real_elf_edge_subslice_alias",
            rc_vaddr, lh_vaddr,
            0x70000000, 0x12345678, 0x10002010, 0x10002030, 0x10002000,
            "edgeSubPkList", "edgeSubMsgList", "wSigList",
            "edgeSubPkList_len", "edgeSubMsgList_len", "wSigList_len",
            "edgeSubPkVec", "edgeSubMsgVec", "wSigVec",
            "edgeSubPkVec_toList", "edgeSubMsgVec_toList", "wSigVec_toList",
            aliased_mode=(16, 48),
        ))
        high_sp = (1 << 64) - 16
        high_stk_low = high_sp - 22192
        extra_blocks.append(emit_arm64_case(
            "real_elf_edge_high_stack",
            rc_vaddr, lh_vaddr,
            high_sp, 0x12345678, high_stk_low - 32, high_stk_low - 64, high_stk_low - 64 - 7740,
            "wPkList", "wMsgList", "wSigList",
            "wPkList_len", "wMsgList_len", "wSigList_len",
            "wPkVec", "wMsgVec", "wSigVec",
            "wPkVec_toList", "wMsgVec_toList", "wSigVec_toList",
        ))
        high_sig = (1 << 64) - 7740
        high_sp2 = (high_sig // 16) * 16
        extra_blocks.append(emit_arm64_case(
            "real_elf_edge_high_sig",
            rc_vaddr, lh_vaddr,
            high_sp2, 0x12345678, high_sp2 - 22192 - 32, high_sp2 - 22192 - 64, high_sig,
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

    safe_elf_path = str(elf_path).replace("/-", "/ -").replace("-/", "- /")
    return f"""import SphincsAsm.Arm
import NativeRustcArm.Sphincs
import Elf.ElfWitness

/-!
# Concrete AArch64 Real-ELF Witness (`{safe_elf_path}`)

Auto-generated by `formal/lean_sig_asm/run/elf_witness.py`.
-/

namespace RealElfWitnessArm

open NativeRustc NativeRustc.ElfWitness
open NativeRustcArm NativeRustcArm.SphincsVerifier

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

theorem placed_memcpy : Placed Common.Memcpy.code (flatOffsetOf realSecs {idx_of['memcpy']}) :=
  placed_real (m := {idx_of['memcpy']}) (by decide)
theorem placed_memset : Placed Common.Memset.code (flatOffsetOf realSecs {idx_of['memset']}) :=
  placed_real (m := {idx_of['memset']}) (by decide)
theorem placed_sphincs : Placed Sphincs.SphincsVerify.code (flatOffsetOf realSecs {idx_of['sphincs_verify']}) :=
  placed_real (m := {idx_of['sphincs_verify']}) (by decide)
theorem placed_keccakF : Placed Common.KeccakF.code (flatOffsetOf realSecs {idx_of['_RNvCsndc0WgnAaH_9keccak2568keccak_f']}) :=
  placed_real (m := {idx_of['_RNvCsndc0WgnAaH_9keccak2568keccak_f']}) (by decide)
theorem placed_update : Placed Common.Update.code (flatOffsetOf realSecs {idx_of['_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update']}) :=
  placed_real (m := {idx_of['_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update']}) (by decide)
theorem placed_finalize : Placed Common.Finalize.code (flatOffsetOf realSecs {idx_of['_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize']}) :=
  placed_real (m := {idx_of['_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize']}) (by decide)

theorem real_rcAddr : roundConstsAddr = ({rc_vaddr:#x} : BitVec 64) := by
  have hp := placed_real (m := {idx_of['rc']}) (by decide)
  have hlab := hp.label (j := 0) (l := roundConstantsLabel) rfl
  have haddr := flatSecsOk_addrOf realLayout (ConstExpr.int64 0) realSecs rfl realSecs_ok (m := {idx_of['rc']}) (by decide)
  change (Labels.label roundConstantsLabel).toBitVec = _
  rw [hlab, Nat.add_zero]
  change ((Kraken.Layout.apply realLayout (flattenProg (ConstExpr.int64 0) realSecs)).addrOf (flatOffsetOf realSecs {idx_of['rc']})).toBitVec = _
  rw [haddr]
  decide

theorem real_lhAddr : layerHeightsAddr = ({lh_vaddr:#x} : BitVec 64) := by
  have hp := placed_real (m := {idx_of['lh']}) (by decide)
  have hlab := hp.label (j := 0) (l := layerHeightsLabel) rfl
  have haddr := flatSecsOk_addrOf realLayout (ConstExpr.int64 0) realSecs rfl realSecs_ok (m := {idx_of['lh']}) (by decide)
  change (Labels.label layerHeightsLabel).toBitVec = _
  rw [hlab, Nat.add_zero]
  change ((Kraken.Layout.apply realLayout (flattenProg (ConstExpr.int64 0) realSecs)).addrOf (flatOffsetOf realSecs {idx_of['lh']})).toBitVec = _
  rw [haddr]
  decide

theorem real_elf_verify_correct
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (hStackOk : StackOk initState sphincsStackSize)
    (hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState sphincsStackSize)
    (hLayerHeights : ReadOnlyBuf initState.dmem layerHeightsAddr layerHeightsBytes initState sphincsStackSize)
    (hPkBuf : ReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList initState sphincsStackSize)
    (hMsgBuf : ReadOnlyBuf initState.dmem initState.regs.X1.toBitVec msgBytes.toList initState sphincsStackSize)
    (hSigBuf : ReadOnlyBuf initState.dmem initState.regs.X2.toBitVec sigBytes.toList initState sphincsStackSize) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun finalState ↦
        finalState.pc = returnAddrOf initState ∧
        finalState.data.regs.X0 = (if _root_.Sphincs.verifyWithKeccak
          (Native.SphincsVerifier.decodePk pkBytes.toList)
          (Native.SphincsVerifier.decodeMsg msgBytes.toList)
          (Native.SphincsVerifier.decodeSig sigBytes.toList) then 1 else 0) ∧
        SameOutside initState.dmem finalState.data.dmem
          (InRange (stackBottomAddr initState sphincsStackSize) sphincsStackSize) ∧
        CalleeSavedAndMemKept initState finalState.data)
      ⟨initState, label NativeRustcArm.Sphincs.SphincsVerify.entryLabel⟩ :=
  @SphincsAsm.Arm.theorems_hold.verifyCorrect realHost
    _ _ _ _ _ _
    placed_sphincs placed_memcpy placed_memset placed_keccakF placed_update placed_finalize
    pkBytes msgBytes sigBytes initState hStackOk
    hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf

theorem real_elf_verify_confined
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (hStackOk : StackOk initState sphincsStackSize)
    (hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState sphincsStackSize)
    (hLayerHeights : ReadOnlyBuf initState.dmem layerHeightsAddr layerHeightsBytes initState sphincsStackSize)
    (hPkBuf : ReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList initState sphincsStackSize)
    (hMsgBuf : ReadOnlyBuf initState.dmem initState.regs.X1.toBitVec msgBytes.toList initState sphincsStackSize)
    (hSigBuf : ReadOnlyBuf initState.dmem initState.regs.X2.toBitVec sigBytes.toList initState sphincsStackSize) :
    let allowedRegions := [
      (stackBottomAddr initState sphincsStackSize, sphincsStackSize),
      (initState.regs.X0.toBitVec, pkSize), (initState.regs.X1.toBitVec, msgSize),
      (initState.regs.X2.toBitVec, sigSize),
      (roundConstsAddr, roundConstsSize),
      (layerHeightsAddr, layerHeightsSize)]
    let confinedState := {{ initState with dmem := restrictMemory initState.dmem allowedRegions }}
    (∀ addr, ¬ InRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun finalState ↦
        finalState.pc = returnAddrOf confinedState ∧
        finalState.data.regs.X0 = (if _root_.Sphincs.verifyWithKeccak
          (Native.SphincsVerifier.decodePk pkBytes.toList)
          (Native.SphincsVerifier.decodeMsg msgBytes.toList)
          (Native.SphincsVerifier.decodeSig sigBytes.toList) then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottomAddr confinedState sphincsStackSize) sphincsStackSize) ∧
        CalleeSavedAndMemKept confinedState finalState.data)
      ⟨confinedState, label NativeRustcArm.Sphincs.SphincsVerify.entryLabel⟩ :=
  @SphincsAsm.Arm.theorems_hold.verifyConfined realHost
    _ _ _ _ _ _
    placed_sphincs placed_memcpy placed_memset placed_keccakF placed_update placed_finalize
    pkBytes msgBytes sigBytes initState hStackOk
    hRoundConsts hLayerHeights hPkBuf hMsgBuf hSigBuf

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
    parser.add_argument("--elf", required=True, help="Path to linked Linux ELF binary")
    parser.add_argument("--out", help="Output Lean witness path")
    parser.add_argument("--asm", help="Path to signatures-{arch}.s")
    parser.add_argument("--clang", default=os.environ.get("CLANG", "clang"))
    parser.add_argument("--objdump", default=os.environ.get("OBJDUMP", "llvm-objdump"))
    parser.add_argument("--load-bias", default="0", help="Hex or decimal ASLR load bias to add to ELF vaddrs")
    parser.add_argument("--snapshot", help="Live snapshot JSON from capture_live_snapshot.py")
    parser.add_argument("--kat-hex", help="known_answer.hex file supplying real valid (pk, msg, sig) bytes")
    parser.add_argument("--edge-layouts", action="store_true", help="Also emit adversarial edge-layout witnesses")
    parser.add_argument("--emit-layout-json", help="Export verified 8-section layout JSON for concrete Kraken runners")
    args = parser.parse_args()

    if not args.out and not args.emit_layout_json:
        raise SystemExit("pass at least one of --out or --emit-layout-json")

    repo_root = pathlib.Path(__file__).resolve().parents[3]
    asm_path = (
        pathlib.Path(args.asm)
        if args.asm
        else repo_root / "formal/lean_sig_asm/rustc/asm" / f"signatures-{args.arch}.s"
    )
    cle = load_checker()
    funcs, rodata, got_slots, fn_sizes = inspect_elf(
        cle, args.arch, asm_path, pathlib.Path(args.elf), args.clang, args.objdump
    )

    load_bias = int(args.load_bias, 0)
    pk_bytes = b"\x00" * 32
    msg_bytes = b"\x00" * 32
    sig_bytes = b"\x00" * 7740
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
        if snap["live_rodata"]["rc"] != rodata["rc"] or snap["live_rodata"]["lh"] != rodata["lh"]:
            raise SystemExit("snapshot live_rodata addresses disagree with shifted ELF layout")
        for sym in ("memcpy", "memset"):
            if snap["live_got_addrs"][sym] != got_slots[sym]:
                raise SystemExit(f"snapshot live GOT addr for {sym} disagrees with shifted ELF layout")
            if snap["live_got_vals"][sym] != funcs[sym][0]:
                raise SystemExit(f"snapshot live GOT target for {sym} disagrees with shifted ELF layout")

    if args.emit_layout_json:
        fn_order = [
            "memcpy",
            "memset",
            "sphincs_verify",
            "_RNvCsndc0WgnAaH_9keccak2568keccak_f",
            "_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update",
            "_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize",
        ]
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
                args.elf, funcs, rodata, got_slots, fn_sizes,
                pk_bytes, msg_bytes, sig_bytes,
                rsp_addr=rsp_addr, ret_addr=ret_addr,
                pk_addr=pk_addr, msg_addr=msg_addr, sig_addr=sig_addr,
                edge_layouts=args.edge_layouts,
            )
        else:
            src = emit_arm64_lean(
                args.elf, funcs, rodata,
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
