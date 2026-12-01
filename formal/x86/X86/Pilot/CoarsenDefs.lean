module

public import X86.Pilot.PushLoopKit
public import X86.Pilot.RustAllocKit
public import X86.Pilot.CoarsenWalks
public import X86.Cfg.Tac2

/-!
# `gkr::coarsen`: the model, the contract

`coarsen(ones, by)` (`crates/stable_prover/lean_vm_core/src/gkr.rs`): `Vec::with_capacity(ones.len())`, then for each
range `r`, `r.start.div_ceil(by)..r.end / by` pushed when nonempty. `out` in RDI, the slice's pointer and length in RSI
and RDX, `by` in RCX. A range is two words (`elem d p 2 i`); the model `coarsenM` maps each to its coarse range or none
(`crs`). The binary divides without testing `by` once the slice is nonempty and traps (`ud2`) on a zero `by`, as the
Rust panics: a nonzero `by` is the precondition. It allocates `16 n` bytes and traps on a null block; the vector never
grows (one push per range).

The frame is `B m`, 104 bytes up to the return address's end (the call slot, the vector's header at 16, `out` at 40,
the pushes); `RStk 96` the stack below it with `__rust_alloc`'s window from `W m`.
-/

namespace X86.Pilot.Coarsen

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Pilot.PushKit
  X86.Pilot.PushLoopKit

@[expose] public section

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def srcOf (m : MachineData) : BitVec 64 := reg m .rsi
def nOf (m : MachineData) : Nat := (reg m .rdx).toNat
def byOf (m : MachineData) : Nat := (reg m .rcx).toNat

/-- `usize::div_ceil`. -/
def cdiv (s b : Nat) : Nat := s / b + if s % b = 0 then 0 else 1

/-- A range's coarse range, when nonempty. -/
def crs (b : Nat) : List (BitVec 64) → List (List (BitVec 64))
  | [s, e] => if cdiv s.toNat b < e.toNat / b then [[BitVec.ofNat 64 (cdiv s.toNat b), BitVec.ofNat 64 (e.toNat / b)]]
    else []
  | _ => []

/-- **The model**: `coarsen` over the ranges as words. -/
def coarsenM (b : Nat) (xs : List (List (BitVec 64))) : List (List (BitVec 64)) := xs.flatMap (crs b)

/-- The slice's ranges. -/
def ins (m : MachineData) : List (List (BitVec 64)) := elems m.dmem (srcOf m) 2 (nOf m)

/-- The coarse ranges of the first `j` ranges. -/
def pre (m : MachineData) (j : Nat) : List (List (BitVec 64)) :=
  (List.range j).flatMap fun i => crs (byOf m) (elem m.dmem (srcOf m) 2 i)

theorem pre_succ (m : MachineData) (j : Nat) :
    pre m (j + 1) = pre m j ++ crs (byOf m) (elem m.dmem (srcOf m) 2 j) := by
  unfold pre
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem pre_eq (m : MachineData) : pre m (nOf m) = coarsenM (byOf m) (ins m) := by
  unfold pre coarsenM ins elems
  rw [List.flatMap_map]

theorem crs_len (b : Nat) (x : List (BitVec 64)) : (crs b x).length ≤ 1 := by
  unfold crs
  split
  · split <;> simp
  · simp

theorem pre_len (m : MachineData) : ∀ j, (pre m j).length ≤ j
  | 0 => by simp [pre]
  | j + 1 => by
    rw [pre_succ, List.length_append]
    have := pre_len m j
    have := crs_len (byOf m) (elem m.dmem (srcOf m) 2 j)
    omega

section
variable [AllocModel]

/-- The frame: the call slot, the header, `out`, the pushes, the return address. -/
def B (m : MachineData) : BitVec 64 := R 96 m
/-- The vector's header. -/
def hv (m : MachineData) : BitVec 64 := B m + BitVec.ofNat 64 16
def W (m : MachineData) : BitVec 64 := WR 96 m

/-- The caller's words: `out`, the pushes, the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(40, outOf m), (48, reg m .rbx), (56, reg m .r12), (64, reg m .r13), (72, reg m .r14), (80, reg m .r15),
    (88, reg m .rbp), (96, word m.dmem (rspOf m))]

/-- The precondition: the stack below the frame (`RStk 96`); a nonzero `by`; the slice's `16 n` bytes (below
`2 ^ 63`, a slice's) data memory, not wrapping, for a nonempty slice apart from the stack, the registry and `out`;
`out`'s 24 bytes data memory, not wrapping, apart from the stack and the registry. -/
structure Pre (m : MachineData) : Prop where
  stk : RStk 96 m
  b0 : byOf m ≠ 0
  n63 : 16 * nOf m < 2 ^ 63
  sM : Mapped m.dmem (srcOf m) (16 * nOf m)
  sN : NoWrap (srcOf m) (16 * nOf m)
  sW : nOf m ≠ 0 → Apart (srcOf m) (16 * nOf m) (W m) (stack + 136)
  sG : nOf m ≠ 0 → Apart (srcOf m) (16 * nOf m) base size
  sO : nOf m ≠ 0 → Apart (srcOf m) (16 * nOf m) (outOf m) 24
  oM : Mapped m.dmem (outOf m) 24
  oN : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W m) (stack + 136)
  oG : Apart (outOf m) 24 base size

/-- The postcondition: `out` a vector of 16-byte elements of capacity `n` (`VecRel` against the entry, from no block:
its block fresh, the registry otherwise kept), its elements the model's; every byte outside `out`, the block, the
registry and the stack below the return address as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  VecRel m.dmem m'.dmem (outOf m) 16 8 0 ∧ capAt m'.dmem (outOf m) = nOf m ∧
    elems m'.dmem (ptrAt m'.dmem (outOf m)) 2 (lenAt m'.dmem (outOf m)) = coarsenM (byOf m) (ins m) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨
      InRange (ptrAt m'.dmem (outOf m)) (capAt m'.dmem (outOf m) * 16) q ∨ InRange base size q ∨
      InRange (W m) (stack + 128) q) ∧ Saved m m'

section
variable [XHostV]

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

end

/-- **The memory after `j` ranges**: the vector at the frame's header against the entry (`VecRel` from no block) of
capacity `n`, its elements the first `j` ranges' coarse ones, every byte outside the registry, the stack and the block
the entry's. -/
structure CM (m : MachineData) (j : Nat) (d : DataMem) : Prop where
  vr : VecRel m.dmem d (hv m) 16 8 0
  cap : capAt d (hv m) = nOf m
  els : elems d (ptrAt d (hv m)) 2 (lenAt d (hv m)) = pre m j
  fr : SameOutside m.dmem d fun q => InRange base size q ∨ InRange (W m) (stack + 128) q ∨
    InRange (ptrAt d (hv m)) (capAt d (hv m) * 16) q

theorem CM.kept {m : MachineData} {j : Nat} {d : DataMem} (h : CM m j d) : Kept m.dmem d :=
  fun q hq => h.vr.ko q not_in0 hq

theorem CM.len {m : MachineData} {j : Nat} {d : DataMem} (h : CM m j d) : lenAt d (hv m) = (pre m j).length := by
  have := congrArg List.length h.els
  simpa [elems] using this

theorem CM.len_le {m : MachineData} {j : Nat} {d : DataMem} (h : CM m j d) : lenAt d (hv m) ≤ j := by
  rw [h.len]; exact pre_len m j

section
variable [XHostV]

/-- **The loop's head**, `j` ranges read. -/
structure H (k : Nat) (m : MachineData) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 29)
  lt : j < nOf m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  r15 : reg st.data .r15 = srcOf m + BitVec.ofNat 64 (16 * j)
  r12 : reg st.data .r12 = srcOf m + BitVec.ofNat 64 (16 * nOf m)
  r14 : reg st.data .r14 = reg m .rcx
  r13 : reg st.data .r13 = BitVec.ofNat 64 (lenAt st.data.dmem (hv m))
  rcx : reg st.data .rcx = ptrAt st.data.dmem (hv m)
  words : WordsAt st.data.dmem (B m) (ws m)
  df : st.data.df = m.df
  mem : CM m j st.data.dmem

end

/-! ## Geometry -/

theorem geo {m : MachineData} (hpre : Pre m) : (B m).toNat = (rspOf m).toNat - 96 ∧
    (W m).toNat = (rspOf m).toNat - (stack + 128) ∧ stack + 128 ≤ (rspOf m).toNat ∧
    (W m).toNat + (stack + 136) ≤ 2 ^ 64 := by
  have h0 := hpre.stk.sp
  have w0 := hpre.stk.wNw
  unfold NoWrap at w0
  exact ⟨toNat_below (by omega), toNat_below h0, h0, w0⟩

theorem wNw {m : MachineData} (hpre : Pre m) : NoWrap (W m) (stack + 136) := hpre.stk.wNw
theorem wMap {m : MachineData} (hpre : Pre m) : Mapped m.dmem (W m) (stack + 136) := hpre.stk.wMap
theorem wG {m : MachineData} (hpre : Pre m) : Apart (W m) (stack + 136) base size := hpre.stk.wG

/-- The frame: data memory at every point, not wrapping. -/
theorem B_ok {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (B m) 104 ∧ NoWrap (B m) 104 := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  exact part_ok (wMap hpre) (wNw hpre) hk (by omega) (by omega)

/-- The frame inside the stack. -/
theorem B_in {m : MachineData} (hpre : Pre m) {q : BitVec 64} {lo n : Nat} (hn : lo + n ≤ 96)
    (h : InRange (B m + BitVec.ofNat 64 lo) n q) : InRange (W m) (stack + 128) q := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  unfold InRange at h ⊢
  rw [BitVec.toNat_sub] at h ⊢
  rw [toNat_add_ofNat _ _ (by omega_only [hB, h0, hW, w0, hn])] at h
  have := q.isLt
  omega_only [h, hB, hW, h0, w0, this, hn]

/-- A byte of data memory at the entry is not in the current block. -/
theorem cur_not {m : MachineData} {j : Nat} {d : DataMem} (h : CM m j d) {q : BitVec 64}
    (hs : (m.dmem.get? q).isSome) : ¬InRange (ptrAt d (hv m)) (capAt d (hv m) * 16) q := fun hin => by
  obtain ⟨i, hi, rfl⟩ := in_split hin
  rw [h.vr.nb i hi not_in0] at hs
  exact absurd hs (by decide)

/-- A range of data memory at the entry is apart from the current block. -/
theorem cur_apart {m : MachineData} {j : Nat} {d : DataMem} (h : CM m j d)
    (hc : capAt d (hv m) ≠ 0) {a : BitVec 64} {n : Nat} (hn : 0 < n) (hM : Mapped m.dmem a n) :
    Apart (ptrAt d (hv m)) (capAt d (hv m) * 16) a n := by
  obtain ⟨-, -, -, o4, -, -⟩ := h.vr.vec.own hc
  exact apart_of_out o4 (Nat.mul_pos (Nat.pos_of_ne_zero hc) (by decide)) hn fun i hi hin => cur_not h (hM i hi) hin

omit [AllocModel] in
theorem nin' {a b : BitVec 64} {n N k i : Nat} (ha : NoWrap a n) (hb : NoWrap b N) (hA : Apart a n b N)
    (hk : k ≤ N) (hi : i < n) : ¬InRange b k (a + BitVec.ofNat 64 i) :=
  not_inRange_of_apart (hA.mono (Nat.le_refl _) hk) ha (hb.mono hk) hi

/-- The slice's bytes stay the entry's. -/
theorem src_get {m : MachineData} (hpre : Pre m) (hn : nOf m ≠ 0) {j : Nat} {d : DataMem} (h : CM m j d) :
    ∀ i < 16 * nOf m, d.get? (srcOf m + BitVec.ofNat 64 i) = m.dmem.get? (srcOf m + BitVec.ofNat 64 i) :=
  fun i hi => h.fr _ fun hq => by
    rcases hq with hq | hq | hq
    · exact nin' hpre.sN base_nw (hpre.sG hn) (Nat.le_refl _) hi hq
    · exact nin' hpre.sN (wNw hpre) (hpre.sW hn) (by omega) hi hq
    · exact cur_not h (hpre.sM i hi) hq

theorem src_word {m : MachineData} (hpre : Pre m) (hn : nOf m ≠ 0) {j : Nat} {d : DataMem} (h : CM m j d) {o : Nat}
    (ho : o + 8 ≤ 16 * nOf m) : word d (srcOf m + BitVec.ofNat 64 o) = word m.dmem (srcOf m + BitVec.ofNat 64 o) :=
  word_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact src_get hpre hn h (o + i) (by omega)

end

end

end X86.Pilot.Coarsen
