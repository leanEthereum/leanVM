#!/usr/bin/env python3
"""Generate a concrete Lean 4 `Host` witness from a linked Linux ELF binary.

Usage:
  elf_witness.py --arch {x86_64,aarch64} [--scheme {sphincs,xmss}] --elf PATH --out PATH [options]

Verifies the linked ELF with the Lean checker `check-linked-elf-{x64,arm}` (`linked_layout.py`),
reads exact virtual addresses, per-instruction byte sizes, `.rodata` addresses, and (on x86-64)
GOT slot addresses, and emits a standalone Lean module that:
  1. Constructs a concrete Kraken `Host` instance from the real linked ELF's address-sorted
     sections separated by `.word` gap fillers (optionally shifted by a live ASLR `--load-bias`
     or `--snapshot` JSON).
  2. Discharges `addr_determines_offset` and the `Placed` hypotheses of the nine functions.
  3. Instantiates the fields `verifyCorrect` and `verifyConfined` of `SphincsAsm.{X64,Arm}.theorems_hold`
     on the real linked ELF.
  4. Exhibits concrete `MachineData` non-vacuity witnesses (from `--snapshot`, `--kat-hex`, or
     default synthetic state) and optional adversarial `--edge-layouts` witnesses (aliased buffers,
     exact `2^64` boundaries, zero-gap adjacency, and unaligned x86-64 stack).

The steps above are `--scheme sphincs` (the default). `--scheme xmss` (`xmss_witness.py`) does the
same for `xmss_verify` and its six callees with `check-linked-elf.py --scheme xmss`, and
instantiates `NativeRustc{X64,Arm}.XmssVerifier.verify_correct` and `verify_confined`.
"""

import argparse
import json
import os
import pathlib
import sys


sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import linked_layout  # noqa: E402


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


SIZES = {}


def holds_chain(p, stores, indent="  "):
    """`have` lines proving `BytesAt {p}_dmem ADDR BYTES` for every store of `stores`, a list of
    `(have_name, addr_expr, bytes_expr)` in store order whose `k`th store defines `{p}_d{k+1}`:
    each is written by its own store and kept by every later one."""
    out = []
    n = len(stores)
    for j, (hname, addr, bs) in enumerate(stores):
        out.append(f"{indent}have {hname} : BytesAt {p}_dmem {addr} {bs} := by")
        first = f"bytesAt_of_storeZeros" if j == 0 else "bytesAt_of_storeBytes"
        if j == n - 1:
            out.append(f"{indent}  exact {first} _ _ _ (by omega)")
            continue
        out.append(f"{indent}  have b : BytesAt {p}_d{j + 1} _ _ := {first} _ _ _ (by omega)")
        for k in range(j + 1, n - 1):
            out.append(f"{indent}  have b : BytesAt {p}_d{k + 1} _ _ := bytesAt_storeBytes_other b (by omega) (by omega) (by omega)")
        out.append(f"{indent}  exact bytesAt_storeBytes_other b (by omega) (by omega) (by omega)")
    return "\n".join(out)


ARM_VERIFY_ARGS = "placed_sphincs placed_memcpy placed_memset placed_keccakF placed_update placed_finalize placed_hash placed_wots placed_tree"


def emit_arm64_case(
    case_name,
    rc_vaddr,
    frame_vaddr,
    sp_addr,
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
    stk_low = sp_addr - SIZES['stack']
    stack = (f"hstackLowB", f"({p}_sp.toBitVec - BitVec.ofNat 64 sphincsStackSize)", "(List.replicate sphincsStackSize 0)")
    rc = ("hrcB", f"({rc_vaddr:#x} : BitVec 64)", "roundConstsBytes")
    frame = ("hframeB", f"({frame_vaddr:#x} : BitVec 64)", "frameBytes")
    sig = ("hsigB", f"{p}_sig.toBitVec", sig_expr)
    msg = ("hmsgB", f"{p}_msg.toBitVec", msg_expr)
    pk = ("hpkB", f"{p}_pk.toBitVec", pk_expr)
    if aliased_mode is None:
        stores = [stack, rc, frame, sig, msg, pk]
        dmem_defs = f"""
private def {p}_d0 : DataMem := {{}}
private def {p}_d1 : DataMem := storeZeros {p}_d0 ({p}_sp.toBitVec - BitVec.ofNat 64 sphincsStackSize) sphincsStackSize
private def {p}_d2 : DataMem := storeBytes {p}_d1 ({rc_vaddr:#x} : BitVec 64) roundConstsBytes
private def {p}_d3 : DataMem := storeBytes {p}_d2 ({frame_vaddr:#x} : BitVec 64) frameBytes
private def {p}_d4 : DataMem := storeBytes {p}_d3 {p}_sig.toBitVec {sig_expr}
private def {p}_d5 : DataMem := storeBytes {p}_d4 {p}_msg.toBitVec {msg_expr}
private def {p}_dmem : DataMem := storeBytes {p}_d5 {p}_pk.toBitVec {pk_expr}
"""
        buf_proofs = holds_chain(p, stores)
    else:
        pk_off, msg_off = aliased_mode
        stores = [stack, rc, frame, sig]
        dmem_defs = f"""
private def {p}_d0 : DataMem := {{}}
private def {p}_d1 : DataMem := storeZeros {p}_d0 ({p}_sp.toBitVec - BitVec.ofNat 64 sphincsStackSize) sphincsStackSize
private def {p}_d2 : DataMem := storeBytes {p}_d1 ({rc_vaddr:#x} : BitVec 64) roundConstsBytes
private def {p}_d3 : DataMem := storeBytes {p}_d2 ({frame_vaddr:#x} : BitVec 64) frameBytes
private def {p}_dmem : DataMem := storeBytes {p}_d3 {p}_sig.toBitVec {sig_expr}
"""
        buf_proofs = holds_chain(p, stores) + f"""
  have hpkB : BytesAt {p}_dmem {p}_pk.toBitVec {pk_expr} := by
    have hs := bytesAt_subslice hsigB (off := {pk_off}) (len := pkSize) (by rw [hsigListLen]; omega)
    have ha : {p}_pk.toBitVec = {p}_sig.toBitVec + BitVec.ofNat 64 {pk_off} := by decide
    rw [ha]; unfold {pk_expr}; exact hs
  have hmsgB : BytesAt {p}_dmem {p}_msg.toBitVec {msg_expr} := by
    have hs := bytesAt_subslice hsigB (off := {msg_off}) (len := msgSize) (by rw [hsigListLen]; omega)
    have ha : {p}_msg.toBitVec = {p}_sig.toBitVec + BitVec.ofNat 64 {msg_off} := by decide
    rw [ha]; unfold {msg_expr}; exact hs"""
    ro = lambda addr, bs, h, name: (
        f"  · refine ⟨by rw [hdmem, {name}]; exact {h}, by rw [{name}]; unfold NoWrap; omega,\n"
        f"      by rw [{name}]; unfold Apart stackBottom; rw [hsp]; omega⟩")
    inp = lambda reg, vec_eq, h: (
        f"  · refine ⟨by rw [hdmem, {reg}, {vec_eq}]; exact {h}, by rw [{reg}, {vec_eq}]; unfold NoWrap; omega,\n"
        f"      by rw [{reg}, {vec_eq}]; unfold Apart stackBottom; rw [hsp]; omega⟩")
    vc = "SphincsAsm.Statement.Arm.verifyCodes"
    return f"""
private def {p}_pk : UInt64 := {pk_addr:#x}
private def {p}_msg : UInt64 := {msg_addr:#x}
private def {p}_sig : UInt64 := {sig_addr:#x}
private def {p}_sp : UInt64 := {sp_addr:#x}
private def {p}_ret : UInt64 :=
  UInt64.ofBitVec (BitVec.ofInt 64 (NativeRustcArm.Host.addrOf NativeRustcArm.Host.prog.length).toInt)
{dmem_defs}
private def {p}_state : MachineData :=
  {{ regs := {{ SP := {p}_sp, X0 := {p}_pk, X1 := {p}_msg, X2 := {p}_sig, X30 := {p}_ret }},
     dmem := {p}_dmem }}

-- `rfl` unfolds the entry memory of the aliased layouts, which takes the deeper recursion.
set_option maxRecDepth 100000 in
private theorem {p}_premises :
    RetOutside {p}_state {vc} ∧
    StackOk {p}_state sphincsStackSize ∧
    ReadOnlyBuf {p}_state.dmem roundConstsAddr roundConstsBytes {p}_state sphincsStackSize ∧
    ReadOnlyBuf {p}_state.dmem frameAddr frameBytes {p}_state sphincsStackSize ∧
    ReadOnlyBuf {p}_state.dmem {p}_state.regs.X0.toBitVec {pk_vec_expr}.toList {p}_state sphincsStackSize ∧
    ReadOnlyBuf {p}_state.dmem {p}_state.regs.X1.toBitVec {msg_vec_expr}.toList {p}_state sphincsStackSize ∧
    ReadOnlyBuf {p}_state.dmem {p}_state.regs.X2.toBitVec {sig_vec_expr}.toList {p}_state sphincsStackSize := by
  have hrcLen : roundConstsBytes.length = 192 := by decide +kernel
  have hstackLen : (List.replicate sphincsStackSize (0 : UInt8)).length = sphincsStackSize := List.length_replicate
  have hframeLen : frameBytes.length = 20 := by decide +kernel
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
  have hstkSz : sphincsStackSize = {SIZES['stack']} := rfl
  have hstkToNat : ({p}_sp.toBitVec - BitVec.ofNat 64 sphincsStackSize).toNat = {stk_low:#x} := by
    rw [hstkSz]; decide
  have hspToNat : {p}_sp.toNat = {sp_addr:#x} := rfl
  have hpkToNat : {p}_pk.toBitVec.toNat = {pk_addr:#x} := rfl
  have hmsgToNat : {p}_msg.toBitVec.toNat = {msg_addr:#x} := rfl
  have hsigToNat : {p}_sig.toBitVec.toNat = {sig_addr:#x} := rfl
  have hrcToNat : ({rc_vaddr:#x} : BitVec 64).toNat = {rc_vaddr:#x} := rfl
  have hframeToNat : ({frame_vaddr:#x} : BitVec 64).toNat = {frame_vaddr:#x} := rfl
  have hpkSz : pkSize = {SIZES['pk']} := rfl
  have hmsgSz : msgSize = {SIZES['msg']} := rfl
  have hsigSz : sigSize = {SIZES['sig']} := rfl
{buf_proofs}
  have hStackOk : StackOk {p}_state sphincsStackSize := by
    refine ⟨by rw [hsp]; omega, by rw [hsp]; omega, fun i hi => ?_⟩
    rw [hsp, hdmem]
    have hb := hstackLowB i (by simpa using hi)
    rw [hb]; rfl
  have hRet : RetOutside {p}_state {vc} :=
    SphincsAsm.Arm.retOutside_of_end (retOf_ofInt _ _ rfl) real_codes_end
  refine ⟨hRet, hStackOk, ?_, ?_, ?_, ?_, ?_⟩
{ro(rc_vaddr, "", "hrcB", "real_rcAddr")}
{ro(frame_vaddr, "", "hframeB", "real_frameAddr")}
{inp("hx0", "hpkVecEq", "hpkB")}
{inp("hx1", "hmsgVecEq", "hmsgB")}
{inp("hx2", "hsigVecEq", "hsigB")}

theorem {p}_correct :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun finalState ↦
        finalState.pc = retOf {p}_state ∧
        finalState.data.regs.X0 = (if _root_.Sphincs.verify ⟨{pk_vec_expr}⟩ ⟨{msg_vec_expr}⟩ ⟨{sig_vec_expr}⟩ then 1 else 0) ∧
        SameOutside {p}_state.dmem finalState.data.dmem
          (InRange (stackBottom {p}_state sphincsStackSize) sphincsStackSize) ∧
        Saved {p}_state finalState.data)
      ⟨{p}_state, Kraken.label! NativeRustcArm.Sphincs.SphincsVerify.entryLabel⟩ := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := {p}_premises
  exact @SphincsAsm.Arm.theorems_hold.verifyCorrect realHost _ _ _ _ _ _ _ _ _
    {ARM_VERIFY_ARGS}
    {pk_vec_expr} {msg_vec_expr} {sig_vec_expr}
    {p}_state h0 h1 h2 h3 h4 h5 h6

theorem {p}_confined :
    let allowedRegions := [
      (stackBottom {p}_state sphincsStackSize, sphincsStackSize),
      ({p}_state.regs.X0.toBitVec, pkSize), ({p}_state.regs.X1.toBitVec, msgSize),
      ({p}_state.regs.X2.toBitVec, sigSize),
      (roundConstsAddr, roundConstsSize),
      (frameAddr, frameSize)]
    let confinedState := {{ {p}_state with dmem := restrictMemory {p}_state.dmem allowedRegions }}
    (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun finalState ↦
        finalState.pc = retOf confinedState ∧
        finalState.data.regs.X0 = (if _root_.Sphincs.verify ⟨{pk_vec_expr}⟩ ⟨{msg_vec_expr}⟩ ⟨{sig_vec_expr}⟩ then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottom confinedState sphincsStackSize) sphincsStackSize) ∧
        Saved confinedState finalState.data)
      ⟨confinedState, Kraken.label! NativeRustcArm.Sphincs.SphincsVerify.entryLabel⟩ := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := {p}_premises
  exact @SphincsAsm.Arm.theorems_hold.verifyConfined realHost _ _ _ _ _ _ _ _ _
    {ARM_VERIFY_ARGS}
    {pk_vec_expr} {msg_vec_expr} {sig_vec_expr}
    {p}_state h0 h1 h2 h3 h4 h5 h6
"""


ARM_FUNCS = [
    ("memcpy", "Common.Memcpy.code", "memcpy"),
    ("memset", "Common.Memset.code", "memset"),
    ("sphincs_verify", "Sphincs.SphincsVerify.code", "sphincs"),
    ("_RNvCsndc0WgnAaH_9keccak2568keccak_f", "Common.KeccakF.code", "keccakF"),
    ("_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update", "Common.Update.code", "update"),
    ("_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize", "Common.Finalize.code", "finalize"),
    ("_RNvCsndc0WgnAaH_9keccak2564hash", "Common.Hash.code", "hash"),
    ("_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf", "Sphincs.WotsLeaf.code", "wots"),
    ("_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold", "Sphincs.TreeFold.code", "tree"),
]


def emit_arm64_lean(
    elf_path,
    funcs,
    rodata,
    pk_bytes,
    msg_bytes,
    sig_bytes,
    sp_addr=0x70000000,
    pk_addr=0x10000000,
    msg_addr=0x10001000,
    sig_addr=0x10002000,
    edge_layouts=False,
):
    rc_vaddr = rodata["rc"]
    frame_vaddr = rodata["frame"]
    sv_vaddr = funcs["sphincs_verify"][0]
    raw_secs = []
    for sym, lean_code, _ in ARM_FUNCS:
        vaddr, rsize = funcs[sym]
        raw_secs.append((
            vaddr,
            sym,
            f"  {{ vaddr := {vaddr:#x}, prog := {lean_code}, dirSizes := [], byteLen := {rsize} }}",
        ))
    for key, vaddr, label, tbl, n in (
        ("rc", rc_vaddr, "roundConstantsLabel", "roundConstsBytes", linked_layout.RC_LEN),
        ("frame", frame_vaddr, "frameLabel", "frameBytes", linked_layout.FRAME_LEN),
    ):
        raw_secs.append((
            vaddr,
            key,
            f"  {{ vaddr := {vaddr:#x}, prog := [.label {label}, .byteArray ⟨{tbl}.toArray⟩], dirSizes := [], byteLen := {n} }}",
        ))
    raw_secs.sort(key=lambda t: t[0])
    idx_of = {key: i for i, (_, key, _) in enumerate(raw_secs)}
    sec_entries = [entry for _, _, entry in raw_secs]

    byte_defs = (
        format_byte_defs("wPk", pk_bytes, len(pk_bytes))
        + format_byte_defs("wMsg", msg_bytes, len(msg_bytes))
        + format_byte_defs("wSig", sig_bytes, len(sig_bytes))
    )
    placed_thms = "\n".join(
        f"theorem placed_{short} : Placed {code} (flatOffsetOf realSecs {idx_of[sym]}) :=\n"
        f"  placed_real (m := {idx_of[sym]}) (by decide)"
        for sym, code, short in ARM_FUNCS
    )
    addr_thms = "\n\n".join(
        f"""theorem real_{name}Addr : {const} = ({vaddr:#x} : BitVec 64) := by
  have hp := placed_real (m := {idx_of[key]}) (by decide)
  have hlab := hp.label (j := 0) (l := {label}) rfl
  have haddr := flatSecsOk_addrOf realLayout (ConstExpr.int64 0) realSecs rfl realSecs_ok (m := {idx_of[key]}) (by decide)
  change (Kraken.label! {label}).toBitVec = _
  rw [hlab, Nat.add_zero]
  change ((Kraken.Layout.apply (flattenProg (ConstExpr.int64 0) realSecs) (realLayout.toLayout _)).addrOf (flatOffsetOf realSecs {idx_of[key]})).toBitVec = _
  rw [Sizes.toLayout_apply, haddr]
  decide"""
        for name, const, vaddr, key, label in (
            ("rc", "roundConstsAddr", rc_vaddr, "rc", "roundConstantsLabel"),
            ("frame", "frameAddr", frame_vaddr, "frame", "frameLabel"),
        )
    )
    sv = idx_of["sphincs_verify"]

    def case(name, sp, pk, msg, sig, *rest, **kw):
        return emit_arm64_case(name, rc_vaddr, frame_vaddr, sp, pk, msg, sig, *rest, **kw)

    std = ("wPkList", "wMsgList", "wSigList", "wPkList_len", "wMsgList_len", "wSigList_len",
           "wPkVec", "wMsgVec", "wSigVec", "wPkVec_toList", "wMsgVec_toList", "wSigVec_toList")
    primary_case = case("real_elf_primary", sp_addr, pk_addr, msg_addr, sig_addr, *std)

    extra_blocks = []
    extra_axioms = [
        "#print axioms real_elf_primary_correct",
        "#print axioms real_elf_primary_confined",
    ]
    nP, nM, nS = len(pk_bytes), len(msg_bytes), len(sig_bytes)
    if edge_layouts:
        extra_blocks.append(EDGE_LISTS)
        extra_blocks.append(case(
            "real_elf_edge_aliased", 0x70000000, 0x10002000, 0x10002000, 0x10002000,
            "edgeAliasPkList", "edgeAliasPkList", "wSigList",
            "edgeAliasPkList_len", "edgeAliasPkList_len", "wSigList_len",
            "edgeAliasPkVec", "edgeAliasPkVec", "wSigVec",
            "edgeAliasPkVec_toList", "edgeAliasPkVec_toList", "wSigVec_toList",
            aliased_mode=(0, 0),
        ))
        extra_blocks.append(case(
            "real_elf_edge_subslice_alias", 0x70000000, 0x10002010, 0x10002040, 0x10002000,
            "edgeSubPkList", "edgeSubMsgList", "wSigList",
            "edgeSubPkList_len", "edgeSubMsgList_len", "wSigList_len",
            "edgeSubPkVec", "edgeSubMsgVec", "wSigVec",
            "edgeSubPkVec_toList", "edgeSubMsgVec_toList", "wSigVec_toList",
            aliased_mode=(16, 64),
        ))
        high_sp = (1 << 64) - 16
        high_stk_low = high_sp - SIZES['stack']
        extra_blocks.append(case(
            "real_elf_edge_high_stack", high_sp, high_stk_low - nP, high_stk_low - nP - nM,
            high_stk_low - nP - nM - nS, *std,
        ))
        high_sig = (1 << 64) - nS
        high_sp2 = (high_sig // 16) * 16
        extra_blocks.append(case(
            "real_elf_edge_high_sig", high_sp2, high_sp2 - SIZES['stack'] - nP, high_sp2 - SIZES['stack'] - nP - nM,
            high_sig, *std,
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
import Bridge.Elf.ElfWitness

/-!
# Concrete AArch64 Real-ELF Witness (`{safe_elf_path}`)

Auto-generated by `formal/Proofs/lean_sig_asm/run/elf_witness.py`.
-/

namespace RealElfWitnessArm

open NativeRustc NativeRustc.ElfWitness
open NativeRustcArm LeanVM.Protocol.KeccakHash
open SphincsAsm.Statement SphincsAsm.Statement.Arm

private def realSecs : List (FlatSec Instr ConstExpr) := [
{("," + chr(10)).join(sec_entries)}
]

private def realProg : Program := flattenProg (ConstExpr.int64 0) realSecs

@[instance_reducible]
private def realLayout : Sizes :=
  {{ start := flatStartAddr realSecs,
     instrSize := fun _ => 4,
     instrSize_pos := fun _ => by decide,
     alignSize := fun _ => 0 }}

private theorem realSecs_ok : flatSecsOk realLayout realSecs 0 = true := by decide +kernel
private theorem realLabels_nodup : (progLabels realProg).Nodup :=
  nodup_of_labelKeys (allDistinct_sound (by decide +kernel))

instance realHost : NativeRustcArm.Host where
  prog := realProg
  layout := realLayout.toLayout _
  addr_determines_offset := by
    rw [Sizes.toLayout_apply]
    exact flatSecsOk_addr_determines_offset realLayout (ConstExpr.int64 0) realSecs (by decide) rfl realSecs_ok

{PLACED_REAL}

{placed_thms}

-- Unfolding the nine functions' programs to their last directive takes the deeper recursion.
set_option maxRecDepth 100000 in
/-- Each of the nine functions ends in an instruction, so the address after the program's last
directive, the return address of every case below, is outside their placed code. -/
theorem real_codes_end :
    ∀ F ∈ SphincsAsm.Statement.Arm.verifyCodes, ∃ i, F.getLast? = some (.instr i) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨{", ".join(["⟨_, rfl⟩"] * 9)}⟩

{addr_thms}

theorem real_entryAddr :
    (Kraken.label! NativeRustcArm.Sphincs.SphincsVerify.entryLabel).toBitVec = ({sv_vaddr:#x} : BitVec 64) := by
  have hlab := placed_sphincs.label (j := 0) (l := Sphincs.SphincsVerify.entryLabel) Sphincs.SphincsVerify.entry_at
  have haddr := flatSecsOk_addrOf realLayout (ConstExpr.int64 0) realSecs rfl realSecs_ok (m := {sv}) (by decide)
  change (Kraken.label! Sphincs.SphincsVerify.entryLabel).toBitVec = _
  rw [hlab, Nat.add_zero]
  change ((Kraken.Layout.apply (flattenProg (ConstExpr.int64 0) realSecs) (realLayout.toLayout _)).addrOf (flatOffsetOf realSecs {sv})).toBitVec = _
  rw [Sizes.toLayout_apply, haddr]
  decide

{COMMON_STORE_HELPERS}
{byte_defs}
{primary_case}
{"".join(extra_blocks)}
{chr(10).join(extra_axioms)}

end RealElfWitnessArm
"""


EDGE_LISTS = """
private def edgeAliasPkList : List UInt8 := (wSigList.drop 0).take pkSize
private theorem edgeAliasPkList_len : edgeAliasPkList.length = pkSize := by
  simp [edgeAliasPkList, wSigList_len, pkSize]
private def edgeAliasPkVec : Vector UInt8 pkSize :=
  ⟨edgeAliasPkList.toArray, by simpa using edgeAliasPkList_len⟩
private theorem edgeAliasPkVec_toList : edgeAliasPkVec.toList = edgeAliasPkList :=
  List.toList_toArray

private def edgeSubPkList : List UInt8 := (wSigList.drop 16).take pkSize
private theorem edgeSubPkList_len : edgeSubPkList.length = pkSize := by
  simp [edgeSubPkList, wSigList_len, pkSize]
private def edgeSubPkVec : Vector UInt8 pkSize :=
  ⟨edgeSubPkList.toArray, by simpa using edgeSubPkList_len⟩
private theorem edgeSubPkVec_toList : edgeSubPkVec.toList = edgeSubPkList :=
  List.toList_toArray

private def edgeSubMsgList : List UInt8 := (wSigList.drop 64).take msgSize
private theorem edgeSubMsgList_len : edgeSubMsgList.length = msgSize := by
  simp [edgeSubMsgList, wSigList_len, msgSize]
private def edgeSubMsgVec : Vector UInt8 msgSize :=
  ⟨edgeSubMsgList.toArray, by simpa using edgeSubMsgList_len⟩
private theorem edgeSubMsgVec_toList : edgeSubMsgVec.toList = edgeSubMsgList :=
  List.toList_toArray
"""

PLACED_REAL = """private theorem placed_real {m : Nat} (hm : m < realSecs.length) :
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
  | align _ _ => trivial
  | nop _ => trivial
  | nops _ => trivial
"""


X64_VERIFY_ARGS = " ".join("_ placed_" + n for n in
                           ("sphincs", "memcpy", "memset", "keccakF", "update", "finalize", "hash", "wots", "tree"))

X64_GOT1 = '(Int.toBytes 8 (Kraken.label! "memcpy").toBitVec.toInt)'
X64_GOT2 = '(Int.toBytes 8 (Kraken.label! "memset").toBitVec.toInt)'


def emit_x64_case(
    case_name,
    rc_vaddr,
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
    stk_low = rsp_addr - SIZES['stack']
    stack = ("hstackLowB", f"({p}_rsp.toBitVec - BitVec.ofNat 64 sphincsStackSize)", "(List.replicate sphincsStackSize 0)")
    ret = ("hretB", f"{p}_rsp.toBitVec", f"(wordBytes (UInt64.ofBitVec {p}_ret.toBitVec))")
    rc = ("hrcB", f"({rc_vaddr:#x} : BitVec 64)", "roundConstsBytes")
    sig = ("hsigB", f"{p}_sig.toBitVec", sig_expr)
    msg = ("hmsgB", f"{p}_msg.toBitVec", msg_expr)
    pk = ("hpkB", f"{p}_pk.toBitVec", pk_expr)
    got1 = ("hgot1B", f"({got_memcpy:#x} : BitVec 64)", X64_GOT1)
    got2 = ("hgot2B", f"({got_memset:#x} : BitVec 64)", X64_GOT2)
    head = f"""
private def {p}_d0 : DataMem := {{}}
private def {p}_d1 : DataMem := storeZeros {p}_d0 ({p}_rsp.toBitVec - BitVec.ofNat 64 sphincsStackSize) sphincsStackSize
private def {p}_d2 : DataMem := storeBytes {p}_d1 {p}_rsp.toBitVec (wordBytes (UInt64.ofBitVec {p}_ret.toBitVec))
private def {p}_d3 : DataMem := storeBytes {p}_d2 ({rc_vaddr:#x} : BitVec 64) roundConstsBytes
"""
    if aliased_mode is None:
        stores = [stack, ret, rc, pk, msg, sig, got1, got2]
        dmem_defs = head + f"""private def {p}_d4 : DataMem := storeBytes {p}_d3 {p}_pk.toBitVec {pk_expr}
private def {p}_d5 : DataMem := storeBytes {p}_d4 {p}_msg.toBitVec {msg_expr}
private def {p}_d6 : DataMem := storeBytes {p}_d5 {p}_sig.toBitVec {sig_expr}
private def {p}_d7 : DataMem := storeBytes {p}_d6 ({got_memcpy:#x} : BitVec 64) {X64_GOT1}
private def {p}_dmem : DataMem := storeBytes {p}_d7 ({got_memset:#x} : BitVec 64) {X64_GOT2}
"""
        buf_proofs = holds_chain(p, stores)
    else:
        pk_off, msg_off = aliased_mode
        stores = [stack, ret, rc, sig, got1, got2]
        dmem_defs = head + f"""private def {p}_d4 : DataMem := storeBytes {p}_d3 {p}_sig.toBitVec {sig_expr}
private def {p}_d5 : DataMem := storeBytes {p}_d4 ({got_memcpy:#x} : BitVec 64) {X64_GOT1}
private def {p}_dmem : DataMem := storeBytes {p}_d5 ({got_memset:#x} : BitVec 64) {X64_GOT2}
"""
        buf_proofs = holds_chain(p, stores) + f"""
  have hpkB : BytesAt {p}_dmem {p}_pk.toBitVec {pk_expr} := by
    have hs := bytesAt_subslice hsigB (off := {pk_off}) (len := pkSize) (by rw [hsigListLen]; omega)
    have ha : {p}_pk.toBitVec = {p}_sig.toBitVec + BitVec.ofNat 64 {pk_off} := by decide
    rw [ha]; unfold {pk_expr}; exact hs
  have hmsgB : BytesAt {p}_dmem {p}_msg.toBitVec {msg_expr} := by
    have hs := bytesAt_subslice hsigB (off := {msg_off}) (len := msgSize) (by rw [hsigListLen]; omega)
    have ha : {p}_msg.toBitVec = {p}_sig.toBitVec + BitVec.ofNat 64 {msg_off} := by decide
    rw [ha]; unfold {msg_expr}; exact hs"""
    ro = lambda h, name: (
        f"  · refine ⟨by rw [hdmem, {name}]; exact {h}, by rw [{name}]; unfold NoWrap; omega,\n"
        f"      by rw [{name}]; unfold Apart stackBottom; rw [hrsp]; omega⟩")
    inp = lambda reg, vec_eq, h: (
        f"  · refine ⟨by rw [hdmem, {reg}, {vec_eq}]; exact {h}, by rw [{reg}, {vec_eq}]; unfold NoWrap; omega,\n"
        f"      by rw [{reg}, {vec_eq}]; unfold Apart stackBottom; rw [hrsp]; omega⟩")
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
    ReadOnlyBuf {p}_state.dmem (reg {p}_state .rdi) {pk_vec_expr}.toList {p}_state (sphincsStackSize + retAddrSize) ∧
    ReadOnlyBuf {p}_state.dmem (reg {p}_state .rsi) {msg_vec_expr}.toList {p}_state (sphincsStackSize + retAddrSize) ∧
    ReadOnlyBuf {p}_state.dmem (reg {p}_state .rdx) {sig_vec_expr}.toList {p}_state (sphincsStackSize + retAddrSize) ∧
    GotAt {p}_state sphincsStackSize [] ["memcpy", "memset"] := by
  have hrcLen : roundConstsBytes.length = 192 := by decide +kernel
  have hstackLen : (List.replicate sphincsStackSize (0 : UInt8)).length = sphincsStackSize := List.length_replicate
  have hgot1Len : (Int.toBytes 8 (Kraken.label! "memcpy").toBitVec.toInt).length = 8 := Int.toBytes_length _ _
  have hgot2Len : (Int.toBytes 8 (Kraken.label! "memset").toBitVec.toInt).length = 8 := Int.toBytes_length _ _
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
  have hstkSz : sphincsStackSize = {SIZES['stack']} := rfl
  have hstkToNat : ({p}_rsp.toBitVec - BitVec.ofNat 64 sphincsStackSize).toNat = {stk_low:#x} := by
    rw [hstkSz]; decide
  have hrspToNat : {p}_rsp.toBitVec.toNat = {rsp_addr:#x} := rfl
  have hpkToNat : {p}_pk.toBitVec.toNat = {pk_addr:#x} := rfl
  have hmsgToNat : {p}_msg.toBitVec.toNat = {msg_addr:#x} := rfl
  have hsigToNat : {p}_sig.toBitVec.toNat = {sig_addr:#x} := rfl
  have hrcToNat : ({rc_vaddr:#x} : BitVec 64).toNat = {rc_vaddr:#x} := rfl
  have hgot1ToNat : ({got_memcpy:#x} : BitVec 64).toNat = {got_memcpy:#x} := rfl
  have hgot2ToNat : ({got_memset:#x} : BitVec 64).toNat = {got_memset:#x} := rfl
  have hretSz : retAddrSize = 8 := rfl
  have hpkSz : pkSize = {SIZES['pk']} := rfl
  have hmsgSz : msgSize = {SIZES['msg']} := rfl
  have hsigSz : sigSize = {SIZES['sig']} := rfl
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
  refine ⟨hStackOk, by rw [hdmem, hrsp]; exact hretB, ?_, ?_, ?_, ?_, ?_⟩
{ro("hrcB", "real_rcAddr")}
{inp("hrdi", "hpkVecEq", "hpkB")}
{inp("hrsi", "hmsgVecEq", "hmsgB")}
{inp("hrdx", "hsigVecEq", "hsigB")}
  · refine ⟨fun l hl => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact ⟨by rw [hdmem, real_gotMemcpyAddr]; exact hgot1B, by rw [real_gotMemcpyAddr]; unfold NoWrap; omega,
          by rw [real_gotMemcpyAddr, hrsp]; unfold Apart; omega,
          fun _ ha => nomatch ha⟩
      · exact ⟨by rw [hdmem, real_gotMemsetAddr]; exact hgot2B, by rw [real_gotMemsetAddr]; unfold NoWrap; omega,
          by rw [real_gotMemsetAddr, hrsp]; unfold Apart; omega,
          fun _ ha => nomatch ha⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.Pairwise.nil, and_true, forall_eq]
      refine ⟨?_, fun _ h => h.elim⟩
      rw [real_gotMemcpyAddr, real_gotMemsetAddr]
      unfold Apart; omega

theorem {p}_correct :
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = {p}_ret ∧
        rspOf finalState.data = rspOf {p}_state + 8#64 ∧
        reg finalState.data .rax = (if _root_.Sphincs.verify ⟨{pk_vec_expr}⟩ ⟨{msg_vec_expr}⟩ ⟨{sig_vec_expr}⟩ then 1 else 0) ∧
        SameOutside {p}_state.dmem finalState.data.dmem
          (InRange (stackBottom {p}_state sphincsStackSize) sphincsStackSize) ∧
        Saved {p}_state finalState.data ∧
        finalState.data.zmms = {p}_state.zmms ∧
        finalState.data.df = {p}_state.df)
      ⟨{p}_state, Kraken.label! NativeRustcX64.Sphincs.SphincsVerify.entryLabel⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := {p}_premises
  exact @SphincsAsm.X64.theorems_hold.verifyCorrect realHost
    {X64_VERIFY_ARGS}
    {pk_vec_expr} {msg_vec_expr} {sig_vec_expr}
    {p}_state {p}_ret h1 h2 h3 h4 h5 h6 h7

theorem {p}_confined :
    let allowedRegions := [
      (stackBottom {p}_state sphincsStackSize, sphincsStackSize + retAddrSize),
      (reg {p}_state .rdi, pkSize), (reg {p}_state .rsi, msgSize), (reg {p}_state .rdx, sigSize),
      (roundConstsAddr, roundConstsSize),
      (gotAddr "memcpy", gotSlotSize), (gotAddr "memset", gotSlotSize)]
    let confinedState := {{ {p}_state with dmem := restrictMemory {p}_state.dmem allowedRegions }}
    (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = {p}_ret ∧
        rspOf finalState.data = rspOf confinedState + 8#64 ∧
        reg finalState.data .rax = (if _root_.Sphincs.verify ⟨{pk_vec_expr}⟩ ⟨{msg_vec_expr}⟩ ⟨{sig_vec_expr}⟩ then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottom confinedState sphincsStackSize) sphincsStackSize) ∧
        Saved confinedState finalState.data ∧
        finalState.data.zmms = confinedState.zmms ∧
        finalState.data.df = confinedState.df)
      ⟨confinedState, Kraken.label! NativeRustcX64.Sphincs.SphincsVerify.entryLabel⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := {p}_premises
  exact @SphincsAsm.X64.theorems_hold.verifyConfined realHost
    {X64_VERIFY_ARGS}
    {pk_vec_expr} {msg_vec_expr} {sig_vec_expr}
    {p}_state {p}_ret h1 h2 h3 h4 h5 h6 h7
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
    def fmt_list(xs):
        return "[" + ", ".join(str(x) for x in xs) + "]"

    rc_vaddr = rodata["rc"]
    got_memcpy = got_slots["memcpy"]
    got_memset = got_slots["memset"]

    size_defs = []
    raw_secs = []
    for idx, (sym, lean_code, _) in enumerate(ARM_FUNCS):
        vaddr, rsize = funcs[sym]
        sizes = fn_sizes[sym]
        size_defs.append(f"private def instrSizes{idx} : List Nat := {fmt_list(sizes)}")
        size_defs.append(
            f"private theorem instrSizes{idx}_fit : instrSizesFit {lean_code} instrSizes{idx} = true := by decide +kernel")
        raw_secs.append((
            vaddr,
            sym,
            f"  {{ vaddr := {vaddr:#x}, prog := {lean_code}, dirSizes := instrSizeList {lean_code} instrSizes{idx}, byteLen := {rsize} }}",
        ))
    for key, vaddr, label, tbl, n in (
        ("rc", rc_vaddr, "roundConstantsLabel", "roundConstsBytes", linked_layout.RC_LEN),
    ):
        raw_secs.append((
            vaddr,
            key,
            f"  {{ vaddr := {vaddr:#x}, prog := [.label {label}, .byteArray ⟨{tbl}.toArray⟩], dirSizes := [1, 1], byteLen := {n} }}",
        ))
    for sym, vaddr in (("memcpy", got_memcpy), ("memset", got_memset)):
        raw_secs.append((
            vaddr,
            f"got_{sym}",
            f'  {{ vaddr := {vaddr:#x}, prog := [.label (gotLabel "{sym}"), .word 8 (.label "{sym}")], dirSizes := [1, 1], byteLen := 8 }}',
        ))
    raw_secs.sort(key=lambda t: t[0])
    idx_of = {key: i for i, (_, key, _) in enumerate(raw_secs)}
    sec_entries = [entry for _, _, entry in raw_secs]

    byte_defs = (
        format_byte_defs("wPk", pk_bytes, len(pk_bytes))
        + format_byte_defs("wMsg", msg_bytes, len(msg_bytes))
        + format_byte_defs("wSig", sig_bytes, len(sig_bytes))
    )
    placed_thms = "\n".join(
        f"theorem placed_{short} : Placed {code} (flatOffsetOf realSecs {idx_of[sym]}) :=\n"
        f"  placed_real (m := {idx_of[sym]}) (by decide)"
        for sym, code, short in ARM_FUNCS
    )
    addr_thms = "\n\n".join(
        f"""theorem real_{name}Addr : {const} = ({vaddr:#x} : BitVec 64) := by
  have hp := placed_real (m := {idx_of[key]}) (by decide)
  have hlab := hp.label (j := 0) (l := {label}) rfl
  have haddr := flatSecsOk_addrOf realLayout (ConstExpr.int64 0) realSecs rfl realSecs_ok (m := {idx_of[key]}) (by decide)
  change (Kraken.label! {label}).toBitVec = _
  rw [hlab, Nat.add_zero]
  change ((Kraken.Layout.apply (flattenProg (ConstExpr.int64 0) realSecs) (realLayout.toLayout _)).addrOf (flatOffsetOf realSecs {idx_of[key]})).toBitVec = _
  rw [Sizes.toLayout_apply, haddr]
  decide"""
        for name, const, vaddr, key, label in (
            ("rc", "roundConstsAddr", rc_vaddr, "rc", "roundConstantsLabel"),
        )
    )

    def case(name, rsp, ret, pk, msg, sig, *rest, **kw):
        return emit_x64_case(name, rc_vaddr, got_memcpy, got_memset, rsp, ret, pk, msg, sig, *rest, **kw)

    std = ("wPkList", "wMsgList", "wSigList", "wPkList_len", "wMsgList_len", "wSigList_len",
           "wPkVec", "wMsgVec", "wSigVec", "wPkVec_toList", "wMsgVec_toList", "wSigVec_toList")
    primary_case = case("real_elf_primary", rsp_addr, ret_addr, pk_addr, msg_addr, sig_addr, *std)

    extra_blocks = []
    extra_axioms = [
        "#print axioms real_elf_primary_correct",
        "#print axioms real_elf_primary_confined",
    ]
    nP, nM, nS = len(pk_bytes), len(msg_bytes), len(sig_bytes)
    if edge_layouts:
        extra_blocks.append(EDGE_LISTS)
        extra_blocks.append(case(
            "real_elf_edge_aliased", 0x70000000, 0x12345678, 0x10002000, 0x10002000, 0x10002000,
            "edgeAliasPkList", "edgeAliasPkList", "wSigList",
            "edgeAliasPkList_len", "edgeAliasPkList_len", "wSigList_len",
            "edgeAliasPkVec", "edgeAliasPkVec", "wSigVec",
            "edgeAliasPkVec_toList", "edgeAliasPkVec_toList", "wSigVec_toList",
            aliased_mode=(0, 0),
        ))
        extra_blocks.append(case(
            "real_elf_edge_subslice_alias", 0x70000000, 0x12345678, 0x10002010, 0x10002040, 0x10002000,
            "edgeSubPkList", "edgeSubMsgList", "wSigList",
            "edgeSubPkList_len", "edgeSubMsgList_len", "wSigList_len",
            "edgeSubPkVec", "edgeSubMsgVec", "wSigVec",
            "edgeSubPkVec_toList", "edgeSubMsgVec_toList", "wSigVec_toList",
            aliased_mode=(16, 64),
        ))
        high_rsp = (1 << 64) - 8
        high_stk_low = high_rsp - SIZES['stack']
        extra_blocks.append(case(
            "real_elf_edge_high_stack", high_rsp, 0x12345678, high_stk_low - nP, high_stk_low - nP - nM,
            high_stk_low - nP - nM - nS, *std,
        ))
        high_sig = (1 << 64) - nS
        extra_blocks.append(case(
            "real_elf_edge_high_sig", high_sig - 8, 0x12345678, high_sig - 8 - SIZES['stack'] - nP,
            high_sig - 8 - SIZES['stack'] - nP - nM, high_sig, *std,
        ))
        unaligned_rsp = 0x70000001
        extra_blocks.append(case(
            "real_elf_edge_unaligned_stack", unaligned_rsp, 0x12345678, unaligned_rsp - SIZES['stack'] - nP,
            unaligned_rsp + 8, unaligned_rsp + 8 + nM, *std,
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
import Bridge.Elf.ElfWitness

/-!
# Concrete x86-64 Real-ELF Witness (`{safe_elf_path}`)

Auto-generated by `formal/Proofs/lean_sig_asm/run/elf_witness.py`.
-/

namespace RealElfWitnessX64

open NativeRustc NativeRustc.ElfWitness
open NativeRustcX64 LeanVM.Protocol.KeccakHash
open SphincsAsm.Statement SphincsAsm.Statement.X64

{chr(10).join(size_defs)}

private def realSecs : List (FlatSec Instr ConstExpr) := [
{("," + chr(10)).join(sec_entries)}
]

private def realProg : Program := flattenProg (ConstExpr.int64 0) realSecs

@[instance_reducible]
private def realLayout : Sizes :=
  let tree := NatTree.ofList (flattenDirSizes realSecs)
  {{ start := flatStartAddr realSecs,
     instrSize := fun i => max 1 (tree.get i),
     instrSize_pos := fun i => Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left 1 _),
     alignSize := fun i => max 1 (tree.get i) }}

private theorem realSecs_ok : flatSecsOk realLayout realSecs 0 = true := by decide +kernel
private theorem realLabels_nodup : (progLabels realProg).Nodup :=
  nodup_of_labelKeys (allDistinct_sound (by decide +kernel))

instance realHost : Host where
  prog := realProg
  layout := realLayout.toLayout _
  addr_determines_offset := by
    rw [Sizes.toLayout_apply]
    exact flatSecsOk_addr_determines_offset realLayout (ConstExpr.int64 0) realSecs (by decide) rfl realSecs_ok

{PLACED_REAL}

{placed_thms}

{addr_thms}

theorem real_gotMemcpyAddr : gotAddr "memcpy" = ({got_memcpy:#x} : BitVec 64) := by
  have hp := placed_real (m := {idx_of['got_memcpy']}) (by decide)
  have hlab := hp.label (j := 0) (l := gotLabel "memcpy") rfl
  have haddr := flatSecsOk_addrOf realLayout (ConstExpr.int64 0) realSecs rfl realSecs_ok (m := {idx_of['got_memcpy']}) (by decide)
  change (Kraken.label! (gotLabel "memcpy")).toBitVec = _
  rw [hlab, Nat.add_zero]
  change ((Kraken.Layout.apply (flattenProg (ConstExpr.int64 0) realSecs) (realLayout.toLayout _)).addrOf (flatOffsetOf realSecs {idx_of['got_memcpy']})).toBitVec = _
  rw [Sizes.toLayout_apply, haddr]
  decide

theorem real_gotMemsetAddr : gotAddr "memset" = ({got_memset:#x} : BitVec 64) := by
  have hp := placed_real (m := {idx_of['got_memset']}) (by decide)
  have hlab := hp.label (j := 0) (l := gotLabel "memset") rfl
  have haddr := flatSecsOk_addrOf realLayout (ConstExpr.int64 0) realSecs rfl realSecs_ok (m := {idx_of['got_memset']}) (by decide)
  change (Kraken.label! (gotLabel "memset")).toBitVec = _
  rw [hlab, Nat.add_zero]
  change ((Kraken.Layout.apply (flattenProg (ConstExpr.int64 0) realSecs) (realLayout.toLayout _)).addrOf (flatOffsetOf realSecs {idx_of['got_memset']})).toBitVec = _
  rw [Sizes.toLayout_apply, haddr]
  decide

{COMMON_STORE_HELPERS}
{byte_defs}
{primary_case}
{"".join(extra_blocks)}
{chr(10).join(extra_axioms)}

end RealElfWitnessX64
"""


def load_kat_hex(path):
    lines = [l.strip() for l in pathlib.Path(path).read_text().splitlines() if l.strip()]
    if len(lines) < 2:
        raise SystemExit(f"expected at least 2 hex lines in {path}")
    pk = bytes.fromhex(lines[0])
    sig = bytes.fromhex(lines[1])
    msg = bytes((7 * i + 3) % 256 for i in range(40))
    return pk, msg, sig


def main():
    parser = argparse.ArgumentParser(description="Emit a concrete Lean Host witness for a linked ELF binary")
    parser.add_argument("--scheme", default="sphincs", choices=("sphincs", "xmss"), help="Verifier to witness")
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
    parser.add_argument("--emit-layout-json", help="Export the verified layout JSON (nine functions, the rodata tables) for concrete Kraken runners")
    parser.add_argument("--checker-arg", action="append", default=[],
                        help="Option for check-linked-elf-{x64,arm} (repeatable), such as --no-wrappers")
    args = parser.parse_args()

    if not args.out and not args.emit_layout_json:
        raise SystemExit("pass at least one of --out or --emit-layout-json")
    if args.scheme == "xmss":
        import xmss_witness

        xmss_witness.main(args)
        return

    funcs, rodata, got_slots, fn_sizes, _, _ = linked_layout.inspect_elf(
        args.arch, pathlib.Path(args.elf), args.clang, args.objdump, args.checker_arg, args.asm
    )

    load_bias = int(args.load_bias, 0)
    sizes = linked_layout.statement_sizes(args.arch)
    SIZES.update(sizes)
    pk_bytes = b"\x00" * sizes["pk"]
    msg_bytes = b"\x00" * sizes["msg"]
    sig_bytes = b"\x00" * sizes["sig"]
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

    funcs, rodata, got_slots = shift_addresses(funcs, rodata, got_slots, load_bias)

    if args.snapshot and args.arch == "x86_64":
        snap = json.loads(pathlib.Path(args.snapshot).read_text())
        if snap["live_rodata"]["rc"] != rodata["rc"]:
            raise SystemExit("snapshot live_rodata addresses disagree with shifted ELF layout")
        for sym in ("memcpy", "memset"):
            if snap["live_got_addrs"][sym] != got_slots[sym]:
                raise SystemExit(f"snapshot live GOT addr for {sym} disagrees with shifted ELF layout")
            if snap["live_got_vals"][sym] != funcs[sym][0]:
                raise SystemExit(f"snapshot live GOT target for {sym} disagrees with shifted ELF layout")

    if args.emit_layout_json:
        fn_order = list(funcs)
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
                sp_addr=rsp_addr,
                pk_addr=pk_addr, msg_addr=msg_addr, sig_addr=sig_addr,
                edge_layouts=args.edge_layouts,
            )
        out_path = pathlib.Path(args.out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(src)
        print(f"Wrote concrete {args.arch} Host witness to {out_path}")


if __name__ == "__main__":
    main()
