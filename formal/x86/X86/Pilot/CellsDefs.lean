module

public import X86.Pilot.PushSiteKit
public import X86.Pilot.VecClone
public import X86.Pilot.CellsWalks
public import X86.Cfg.Tac2

/-!
# `DeferredBytecodeClaim::cells`: the contract and the points between calls

`cells(&self)` (`crates/aggregation/src/deferred.rs`), into `out`: `self.bytecode_point` (its pointer at 8, its
length at 16) cloned into a local vector (the frame's bytes 16 to 40), `self.bytecode_value` (at 24) pushed (the
clone is full, so through `grow_one`), the vector moved to `out`. `out` in RDI, `self` (`src`) in RSI.
-/

namespace X86.Pilot.Cells

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushSiteKit

@[expose] public section

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def srcOf (m : MachineData) : BitVec 64 := reg m .rsi
/-- The source's elements and their count. -/
def eP (m : MachineData) : BitVec 64 := word m.dmem (srcOf m + BitVec.ofNat 64 8)
def nC (m : MachineData) : Nat := (word m.dmem (srcOf m + BitVec.ofNat 64 16)).toNat
/-- The `F128` pushed. -/
def x0 (m : MachineData) : BitVec 64 := word m.dmem (srcOf m + BitVec.ofNat 64 24)
def x1 (m : MachineData) : BitVec 64 := word m.dmem (srcOf m + BitVec.ofNat 64 32)
def xsOf (m : MachineData) : List (List (BitVec 64)) := elems m.dmem (eP m) 2 (nC m)

/-- A block whose bytes were not data memory is apart from a range that was. -/
theorem apart_fresh {d : DataMem} {p a : BitVec 64} {n na : Nat} (hf : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none)
    (hp : NoWrap p n) (hm : Mapped d a na) (hn : 0 < n) (hna : 0 < na) : Apart p n a na :=
  apart_of_out hp hn hna fun i hi h => by
    obtain ⟨j, hj, e⟩ := of_inRange h
    have := hm i hi
    rw [e, hf j hj] at this
    exact absurd this (by decide)

section
variable [AllocModel]

/-- The frame: 80 bytes below the return address, then it; the local vector's header at 16. -/
def B (m : MachineData) : BitVec 64 := R 80 m
def L (m : MachineData) : BitVec 64 := B m + BitVec.ofNat 64 16

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(40, reg m .rbx), (48, reg m .r12), (56, reg m .r13), (64, reg m .r14), (72, reg m .r15),
    (80, word m.dmem (rspOf m))]

/-- The precondition: the stack `clone` and `grow_one` need below the frame (`Stk 296`), aligned as at a call; `src`'s
40 bytes, `out`'s 24 and the source's elements data memory, not wrapping, apart from the registry and the stack; the
clone's size within `isize::MAX` and `grow_one`'s new capacity valid. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 296 m
  al : (rspOf m).toNat % 16 = 8
  sM : Mapped m.dmem (srcOf m) 40
  sN : NoWrap (srcOf m) 40
  sG : Apart (srcOf m) 40 base size
  sW : Apart (srcOf m) 40 (W 296 m) (stack + 304)
  oM : Mapped m.dmem (outOf m) 24
  oN : NoWrap (outOf m) 24
  oG : Apart (outOf m) 24 base size
  oW : Apart (outOf m) 24 (W 296 m) (stack + 304)
  n16 : 16 * nC m ≤ 9223372036854775800
  eM : Mapped m.dmem (eP m) (16 * nC m)
  eN : NoWrap (eP m) (16 * nC m)
  eG : Apart (eP m) (16 * nC m) base size
  eW : Apart (eP m) (16 * nC m) (W 296 m) (stack + 304)
  fit : ncap 16 (nC m) * 16 ≤ 2 ^ 63 - 8

/-- The postcondition: `out` a vector of the source's elements with the `F128` pushed, its block new (not data memory
at the entry) and in the registry, every other entry kept or gone (the clone's block); every byte outside `out`, the
block, the registry and the stack below the return address as it was; the callee-saved registers and data memory
kept. -/
def Post (m m' : MachineData) : Prop :=
  VecAt m'.dmem (outOf m) 16 ∧
    elems m'.dmem (ptrAt m'.dmem (outOf m)) 2 (lenAt m'.dmem (outOf m)) = xsOf m ++ [[x0 m, x1 m]] ∧
    (∀ i < capAt m'.dmem (outOf m) * 16, m.dmem.get? (ptrAt m'.dmem (outOf m) + BitVec.ofNat 64 i) = none) ∧
    (∀ q, q ≠ ptrAt m'.dmem (outOf m) → live m'.dmem q = live m.dmem q ∨ live m'.dmem q = none) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨
      InRange (ptrAt m'.dmem (outOf m)) (capAt m'.dmem (outOf m) * 16) q ∨ InRange base size q ∨
      InRange (W 296 m) (stack + 296) q) ∧ Saved m m'

variable [XHostV]

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- Back from `clone`: the local vector the source's elements, full. -/
structure Hc (m : MachineData) (st : MachineState) : Prop where
  rbx : reg st.data .rbx = outOf m
  r14 : reg st.data .r14 = srcOf m
  r15 : reg st.data .r15 = L m
  rbp : reg st.data .rbp = reg m .rbp
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  cf : CallFrame m (B m) (ws m) st.data
  vec : VecAt st.data.dmem (L m) 16
  cap : capAt st.data.dmem (L m) = nC m
  len : lenAt st.data.dmem (L m) = nC m
  xs : elems st.data.dmem (ptrAt st.data.dmem (L m)) 2 (nC m) = xsOf m
  fresh : ∀ i < capAt st.data.dmem (L m) * 16, m.dmem.get? (ptrAt st.data.dmem (L m) + BitVec.ofNat 64 i) = none
  reg : ∀ q, (nC m ≠ 0 → q ≠ ptrAt st.data.dmem (L m)) → live st.data.dmem q = live m.dmem q
  fr : SameOutside m.dmem st.data.dmem (fun q => InRange (ptrAt st.data.dmem (L m)) (capAt st.data.dmem (L m) * 16) q ∨
    InRange base size q ∨ InRange (W 296 m) (stack + 296) q)

/-- At the store: the local vector grown, its elements the source's. -/
structure St (m : MachineData) (st : MachineState) : Prop where
  rbx : reg st.data .rbx = outOf m
  r12 : reg st.data .r12 = x0 m
  r13 : reg st.data .r13 = x1 m
  r14 : reg st.data .r14 = BitVec.ofNat 64 (nC m)
  rbp : reg st.data .rbp = reg m .rbp
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  words : WordsAt st.data.dmem (B m) (ws m)
  df : st.data.df = m.df
  vec : VecAt st.data.dmem (L m) 16
  len : lenAt st.data.dmem (L m) = nC m
  lt : nC m < capAt st.data.dmem (L m)
  xs : elems st.data.dmem (ptrAt st.data.dmem (L m)) 2 (nC m) = xsOf m
  fresh : ∀ i < capAt st.data.dmem (L m) * 16, m.dmem.get? (ptrAt st.data.dmem (L m) + BitVec.ofNat 64 i) = none
  reg : ∀ q, q ≠ ptrAt st.data.dmem (L m) → live st.data.dmem q = live m.dmem q ∨ live st.data.dmem q = none
  bW : Apart (ptrAt st.data.dmem (L m)) (capAt st.data.dmem (L m) * 16) (W 296 m) (stack + 304)
  bO : Apart (ptrAt st.data.dmem (L m)) (capAt st.data.dmem (L m) * 16) (outOf m) 24
  ko : Kept m.dmem st.data.dmem
  fr : SameOutside m.dmem st.data.dmem (fun q => InRange (ptrAt st.data.dmem (L m)) (capAt st.data.dmem (L m) * 16) q ∨
    InRange base size q ∨ InRange (W 296 m) (stack + 296) q)

/-- What the precondition gives as numbers. -/
structure Geo (m : MachineData) : Prop where
  hB : (B m).toNat = (rspOf m).toNat - 80
  hW : (W 296 m).toNat = (rspOf m).toNat - (stack + 296)
  h0 : stack + 296 ≤ (rspOf m).toNat
  w0 : (W 296 m).toNat + (stack + 304) ≤ 2 ^ 64
  wG : (W 296 m).toNat + (stack + 304) ≤ base.toNat ∨ base.toNat + size ≤ (W 296 m).toNat
  b0 : base.toNat + size ≤ 2 ^ 64
  s0 : (srcOf m).toNat + 40 ≤ 2 ^ 64
  sW : (srcOf m).toNat + 40 ≤ (W 296 m).toNat ∨ (W 296 m).toNat + (stack + 304) ≤ (srcOf m).toNat
  sG : (srcOf m).toNat + 40 ≤ base.toNat ∨ base.toNat + size ≤ (srcOf m).toNat
  o0 : (outOf m).toNat + 24 ≤ 2 ^ 64
  oW : (outOf m).toNat + 24 ≤ (W 296 m).toNat ∨ (W 296 m).toNat + (stack + 304) ≤ (outOf m).toNat
  oG : (outOf m).toNat + 24 ≤ base.toNat ∨ base.toNat + size ≤ (outOf m).toNat
  hL : (L m).toNat = (rspOf m).toNat - 64

omit [XHostV] in
theorem geo {m : MachineData} (hpre : Pre m) : Geo m := by
  obtain ⟨hW, -⟩ := hpre.stk.nat
  have h0 := hpre.stk.sp
  have hB : (B m).toNat = (rspOf m).toNat - 80 := toNat_below (by omega)
  have w0 := hpre.stk.wNw
  have s0 := hpre.sN
  have o0 := hpre.oN
  have sW := hpre.sW
  have oW := hpre.oW
  have wG := hpre.stk.wG
  have sG := hpre.sG
  have oG := hpre.oG
  unfold NoWrap at w0 s0 o0
  unfold Apart at sW wG sG oW oG
  refine ⟨hB, hW, h0, w0, wG, base_nw, s0, sW, sG, o0, oW, oG, ?_⟩
  unfold L
  rw [toNat_add_ofNat _ _ (by omega), hB]
  omega

omit [XHostV] in
theorem frame_ok {m : MachineData} (hpre : Pre m) : Mapped m.dmem (B m) 88 ∧ NoWrap (B m) 88 := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -, -, -, -, -⟩ := geo hpre
  exact part_ok hpre.stk.wMap hpre.stk.wNw (Kept.refl _) (by omega) (by omega)

omit [XHostV] in
/-- The frame's bytes lie in the stack window. -/
theorem B_in {m : MachineData} (hpre : Pre m) {q : BitVec 64} {n : Nat} (hn : n ≤ 80) (h : InRange (B m) n q) :
    InRange (W 296 m) (stack + 296) q := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -, -, -, -, -⟩ := geo hpre
  unfold InRange at *
  rw [BitVec.toNat_sub] at h ⊢
  have := q.isLt
  omega_only [hB, hW, h0, w0, h, this, hn]

end

end

end X86.Pilot.Cells
