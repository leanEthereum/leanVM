module

public import X86.Pilot.ProverTr
public import X86.Pilot.AddScalarsDefs
public import X86.Code.F.Add_round_poly_7884dce4

/-!
# `ProverState::add_round_poly`: the contract, the loop's head, the kit

`add_round_poly(&mut self, coeffs, eq)` (`crates/fiat_shamir_prover/src/transcript.rs`): `add_scalar(c)` for each
coefficient but the one at `fixed = !eq`, then `grind(grinding_bits(len - 1 + eq))`, which this binary's callers
(constant lengths 3 and 4) let LLVM fold to `grind(0)`, the `len >= 2` assert gone. `self` in RDI, `coeffs` at RSI,
its length in RDX, `eq` in CL.
The block and transcript facts are `AddScalars`'s (`Old`, `LiveKeep` over the same registers); `Tr m d ds`: the state
`observeAll` of the scalars `ds` sent, the stream the entry's with them pushed.
-/

namespace X86.Pilot.RoundPoly

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ProverTr
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

def selfOf (m : MachineData) : BitVec 64 := reg m .rdi
def xsP (m : MachineData) : BitVec 64 := reg m .rsi
def nOf (m : MachineData) : Nat := (reg m .rdx).toNat
/-- The stream's header. -/
def vOf (m : MachineData) : BitVec 64 := selfOf m + BitVec.ofNat 64 232
/-- The scalars, each its two limbs. -/
def xsOf (m : MachineData) : List (List (BitVec 64)) := elems m.dmem (xsP m) 2 (nOf m)
/-- `eq`, the byte in CL. -/
def eqOf (m : MachineData) : Nat := (reg m .rcx).toNat % 256
/-- The coefficient the claim fixes: `!eq`. -/
def fixOf (m : MachineData) : Nat := if eqOf m = 0 then 1 else 0
/-- Coefficient `t`. -/
def elemAt (m : MachineData) (t : Nat) : List (BitVec 64) := elem m.dmem (xsP m) 2 t
/-- The coefficients sent among the first `j`. -/
def doneL (m : MachineData) (j : Nat) : List (List (BitVec 64)) :=
  (List.range j).filterMap fun t => if t = fixOf m then none else some (elemAt m t)

theorem doneL_succ (m : MachineData) (j : Nat) :
    doneL m (j + 1) = doneL m j ++ (if j = fixOf m then [] else [elemAt m j]) := by
  unfold doneL
  rw [List.range_succ, List.filterMap_append]
  congr 1
  simp only [List.filterMap_cons, List.filterMap_nil]
  split <;> simp_all

theorem doneL_len (m : MachineData) (j : Nat) : (doneL m j).length ≤ j := by
  induction j with
  | zero => simp [doneL]
  | succ j ih =>
    rw [doneL_succ, List.length_append]
    split <;> simp <;> omega

/-- The state at the entry. -/
def t0 (m : MachineData) : T := tOf m.dmem (selfOf m)

section
variable [AllocModel] [XHostV]

def lenM (m : MachineData) : Nat := lenAt m.dmem (vOf m)
def capM (m : MachineData) : Nat := capAt m.dmem (vOf m)
def ptrM (m : MachineData) : BitVec 64 := ptrAt m.dmem (vOf m)
def blkM (m : MachineData) : Nat := blkAt m.dmem (vOf m) 16
/-- The stream's elements at the entry. -/
def ysOf (m : MachineData) : List (List (BitVec 64)) := elems m.dmem (ptrM m) 2 (lenM m)

/-- The frame: from the last push. -/
def B (m : MachineData) : BitVec 64 := R 40 m
/-- The pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(0, reg m .rbx), (8, reg m .r12), (16, reg m .r13), (24, reg m .r14), (32, reg m .r15), (40, word m.dmem (rspOf m))]

/-- What the function may change: `self`'s last 232 bytes, the entry's block, the registry, the stack, bytes that were
not data memory. -/
def Fr (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (selfOf m + BitVec.ofNat 64 24) 232 q ∨ InRange (ptrM m) (blkM m) q ∨ InRange base size q ∨
    InRange (W 648 m) (stack + 648) q ∨ m.dmem.get? q = none

/-- The stream's block at `d`: each byte the entry's block's or not data memory at the entry. -/
def Old (m : MachineData) (d : DataMem) : Prop :=
  ∀ i < capAt d (vOf m) * 16, InRange (ptrM m) (blkM m) (ptrAt d (vOf m) + BitVec.ofNat 64 i) ∨
    m.dmem.get? (ptrAt d (vOf m) + BitVec.ofNat 64 i) = none

/-- The entries of data bytes outside the entry's block kept. -/
def LiveKeep (m : MachineData) (d : DataMem) : Prop :=
  ∀ q, (m.dmem.get? q).isSome → ¬InRange (ptrM m) (blkM m) q → live d q = live m.dmem q

/-- The precondition: the stack `add_scalar` and `grind` need (`Stk 648`), aligned as at a call; no challenge held
and at most four scalars pending; `eq` a bool, `coeffs` not empty; `self`'s 256 bytes data memory, not wrapping, apart
from the registry and the stack; the stream a vector of 16-byte elements whose block is apart from the stack and
`self`; the round constants and `coeffs` data memory, apart from `self`, the stack, the registry and the block; the
stream's length stays below `2 ^ 58`. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 648 m
  al : (rspOf m).toNat % 16 = 8
  ground : word m.dmem (selfOf m) = 0
  n4 : (t0 m).n ≤ 4
  sM : Mapped m.dmem (selfOf m) 256
  sN : NoWrap (selfOf m) 256
  sG : Apart (selfOf m) 256 base size
  sW : Apart (selfOf m) 256 (W 648 m) (stack + 656)
  vec : VecAt m.dmem (vOf m) 16
  bW : capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (W 648 m) (stack + 656)
  bS : capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (selfOf m) 256
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rcS : Apart (tbl rcL) 192 (selfOf m) 256
  rcW : Apart (tbl rcL) 192 (W 648 m) (stack + 656)
  rcG : Apart (tbl rcL) 192 base size
  rcB : capM m ≠ 0 → Apart (tbl rcL) 192 (ptrM m) (capM m * 16)
  xM : Mapped m.dmem (xsP m) (16 * nOf m)
  xN : NoWrap (xsP m) (16 * nOf m)
  xS : Apart (xsP m) (16 * nOf m) (selfOf m) 256
  xW : Apart (xsP m) (16 * nOf m) (W 648 m) (stack + 656)
  xG : Apart (xsP m) (16 * nOf m) base size
  xB : capM m ≠ 0 → Apart (xsP m) (16 * nOf m) (ptrM m) (capM m * 16)
  fit : lenM m + nOf m < 2 ^ 58
  eq1 : eqOf m ≤ 1
  n1 : 0 < nOf m

/-- The postcondition: the state `observeAll` of the coefficients but the fixed one (`doneL`); the stream a vector,
the entry's elements then them; its block
`Old`, the other entries kept; every byte outside `Fr` as it was; the callee-saved registers kept, every data byte
outside the entry's block still data memory. -/
def Post (m m' : MachineData) : Prop :=
  TAt m'.dmem (selfOf m) (observeAll (t0 m) (doneL m (nOf m))) ∧ VecAt m'.dmem (vOf m) 16 ∧
    lenAt m'.dmem (vOf m) = lenM m + (doneL m (nOf m)).length ∧
    elems m'.dmem (ptrAt m'.dmem (vOf m)) 2 (lenM m + (doneL m (nOf m)).length) = ysOf m ++ doneL m (nOf m) ∧
    Old m m'.dmem ∧ LiveKeep m m'.dmem ∧ SameOutside m.dmem m'.dmem (Fr m) ∧
    SavedOut m m' (InRange (ptrM m) (blkM m))

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- After the scalars `ds`. -/
structure Tr (m : MachineData) (d : DataMem) (ds : List (List (BitVec 64))) : Prop where
  tr : TAt d (selfOf m) (observeAll (t0 m) ds)
  vec : VecAt d (vOf m) 16
  len : lenAt d (vOf m) = lenM m + ds.length
  el : elems d (ptrAt d (vOf m)) 2 (lenM m + ds.length) = ysOf m ++ ds
  old : Old m d
  live : LiveKeep m d
  fr : SameOutside m.dmem d (Fr m)
  ko : KeptOut m.dmem d (InRange (ptrM m) (blkM m))

/-- The loop's head at coefficient `j`. -/
structure Head (k : Nat) (m : MachineData) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 14)
  lt : j < nOf m
  r13 : reg st.data .r13 = BitVec.ofNat 64 (16 * j)
  r15 : reg st.data .r15 = xsP m
  r14 : reg st.data .r14 = selfOf m
  rbx : reg st.data .rbx = BitVec.ofNat 64 (16 * nOf m)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (16 * fixOf m)
  rbp : reg st.data .rbp = reg m .rbp
  rsp : rspOf st.data = B m
  words : WordsAt st.data.dmem (B m) (ws m)
  df : st.data.df = m.df
  tr : Tr m st.data.dmem (doneL m j)

/-- What the precondition gives as numbers. -/
structure Geo (m : MachineData) : Prop where
  hW : (W 648 m).toNat = (rspOf m).toNat - (stack + 648)
  h0 : stack + 648 ≤ (rspOf m).toNat
  w0 : (W 648 m).toNat + (stack + 656) ≤ 2 ^ 64
  wG : (W 648 m).toNat + (stack + 656) ≤ base.toNat ∨ base.toNat + size ≤ (W 648 m).toNat
  b0 : base.toNat + size ≤ 2 ^ 64
  s0 : (selfOf m).toNat + 256 ≤ 2 ^ 64
  sW : (selfOf m).toNat + 256 ≤ (W 648 m).toNat ∨ (W 648 m).toNat + (stack + 656) ≤ (selfOf m).toNat
  sG : (selfOf m).toNat + 256 ≤ base.toNat ∨ base.toNat + size ≤ (selfOf m).toNat
  x0 : (xsP m).toNat + 16 * nOf m ≤ 2 ^ 64
  xS : (xsP m).toNat + 16 * nOf m ≤ (selfOf m).toNat ∨ (selfOf m).toNat + 256 ≤ (xsP m).toNat
  xW : (xsP m).toNat + 16 * nOf m ≤ (W 648 m).toNat ∨ (W 648 m).toNat + (stack + 656) ≤ (xsP m).toNat
  xG : (xsP m).toNat + 16 * nOf m ≤ base.toNat ∨ base.toNat + size ≤ (xsP m).toNat
  r0 : (tbl rcL).toNat + 192 ≤ 2 ^ 64
  rS : (tbl rcL).toNat + 192 ≤ (selfOf m).toNat ∨ (selfOf m).toNat + 256 ≤ (tbl rcL).toNat
  rW : (tbl rcL).toNat + 192 ≤ (W 648 m).toNat ∨ (W 648 m).toNat + (stack + 656) ≤ (tbl rcL).toNat
  rG : (tbl rcL).toNat + 192 ≤ base.toNat ∨ base.toNat + size ≤ (tbl rcL).toNat
  hv : (vOf m).toNat = (selfOf m).toNat + 232
  hB : (B m).toNat = (rspOf m).toNat - 40

theorem geo {m : MachineData} (hpre : Pre m) : Geo m := by
  obtain ⟨hW, -⟩ := hpre.stk.nat
  have h0 := hpre.stk.sp
  have w0 := hpre.stk.wNw
  have s0 := hpre.sN
  have x0 := hpre.xN
  have r0 := hpre.rcNw
  unfold NoWrap at w0 s0 x0 r0
  refine ⟨hW, h0, w0, hpre.stk.wG, base_nw, s0, hpre.sW, hpre.sG, x0, hpre.xS, hpre.xW, hpre.xG, r0, hpre.rcS,
    hpre.rcW, hpre.rcG, ?_, toNat_below (by omega)⟩
  unfold vOf
  rw [toNat_add_ofNat _ _ (by omega)]

/-! ## The block -/

omit [AllocModel] [XHostV] in
theorem blk_le (d : DataMem) (v : BitVec 64) : blkAt d v 16 ≤ capAt d v * 16 := by
  unfold blkAt
  split <;> omega

omit [AllocModel] [XHostV] in
theorem inRange_eq {p q : BitVec 64} : p + BitVec.ofNat 64 (q - p).toNat = q := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

omit [AllocModel] [XHostV] in
/-- **The current block misses a data byte outside the entry's block.** -/
theorem curOut {m : MachineData} {d : DataMem} (hO : Old m d) {q : BitVec 64} (hq : (m.dmem.get? q).isSome)
    (hp : ¬InRange (ptrM m) (blkM m) q) : ¬InRange (ptrAt d (vOf m)) (capAt d (vOf m) * 16) q := by
  intro h
  unfold InRange at h
  rcases hO _ h with h1 | h1
  · rw [inRange_eq] at h1
    exact hp h1
  · rw [inRange_eq] at h1
    rw [h1] at hq
    cases hq

omit [AllocModel] [XHostV] in
theorem cur16 {m : MachineData} {d : DataMem} (hO : Old m d) {q : BitVec 64} (hq : (m.dmem.get? q).isSome)
    (hp : ¬InRange (ptrM m) (blkM m) q) : ¬InRange (ptrAt d (vOf m)) (blkAt d (vOf m) 16) q := fun h =>
  curOut hO hq hp (by unfold InRange at h ⊢; have := blk_le d (vOf m); omega)

/-- The entry's block misses a range apart from it. -/
theorem p0Out {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hn : NoWrap a n)
    (h : capM m ≠ 0 → Apart (ptrM m) (capM m * 16) a n) :
    ∀ i < n, ¬InRange (ptrM m) (blkM m) (a + BitVec.ofNat 64 i) := by
  intro i hi
  unfold blkM blkAt
  split
  · intro hin
    unfold InRange at hin
    omega
  · next hc =>
    obtain ⟨-, -, -, o4, -, -⟩ := hpre.vec.own hc
    exact not_inRange_of_apart (h hc).symm hn o4 hi

omit [XHostV] in
/-- Bytes of a range of data memory apart from the entry's block, outside `Fr`'s first four parts, keep through `Tr`. -/
theorem keepR {m : MachineData} {d : DataMem} (hfr : SameOutside m.dmem d (Fr m)) {a : BitVec 64} {n : Nat}
    (hM : Mapped m.dmem a n)
    (h : ∀ i < n, ¬InRange (selfOf m + BitVec.ofNat 64 24) 232 (a + BitVec.ofNat 64 i) ∧
      ¬InRange (ptrM m) (blkM m) (a + BitVec.ofNat 64 i) ∧ ¬InRange base size (a + BitVec.ofNat 64 i) ∧
      ¬InRange (W 648 m) (stack + 648) (a + BitVec.ofNat 64 i)) :
    ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = m.dmem.get? (a + BitVec.ofNat 64 i) := by
  intro i hi
  obtain ⟨h1, h2, h3, h4⟩ := h i hi
  refine hfr _ ?_
  rintro (h | h | h | h | h)
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · exact h4 h
  · have := hM i hi
    rw [h] at this
    cases this

end

end

end X86.Pilot.RoundPoly
