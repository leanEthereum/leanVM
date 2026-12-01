module

public import X86.Pilot.DispatchView
public import X86.Pilot.NC38Model

/-!
# `multilinear::eq_table`'s dispatch, through `DispatchSpec`

`eq_table` calls `dispatch(1 << n, New_call_38, &closure)`, the closure `[&high, &low, out]`. Its task family (`fam`):
stack 16, inputs the closure, both headers, both tables and the reduction table, range `s..e`'s outputs its entries,
its result each entry written (`NC38.RowOk`). From what `eq_table` knows at the call (`At`), the task's contract gives
`Tasks fam m` (`tasks`), and the join every entry below `1 << n` (`rows`), over the dispatch entry's values (`RowAt`).
-/

namespace X86.Pilot.EqTabFam

open X86 X86.Sym X86.Pilot.DispatchKit
open X86.Pilot.LayerMulAdd (mulE)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

/-! ## The closure seen from the dispatch entry -/

def cw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (dataOf m + BitVec.ofNat 64 o)
def aH (m : MachineData) : BitVec 64 := cw m 0
def bH (m : MachineData) : BitVec 64 := cw m 8
def outP (m : MachineData) : BitVec 64 := cw m 16
def aP (m : MachineData) : BitVec 64 := word m.dmem (aH m + BitVec.ofNat 64 8)
def aLen (m : MachineData) : Nat := (word m.dmem (aH m + BitVec.ofNat 64 16)).toNat
def bP (m : MachineData) : BitVec 64 := word m.dmem (bH m + BitVec.ofNat 64 8)
def bLen (m : MachineData) : Nat := (word m.dmem (bH m + BitVec.ofNat 64 16)).toNat
def aW (m : MachineData) (j h : Nat) : BitVec 64 := word m.dmem (aP m + BitVec.ofNat 64 (16 * j + 8 * h))
def bW (m : MachineData) (t h : Nat) : BitVec 64 := word m.dmem (bP m + BitVec.ofNat 64 (16 * t + 8 * h))
def prod (m : MachineData) (i h : Nat) : BitVec 64 :=
  mulE (aW m (i / 1024) 0) (aW m (i / 1024) 1) (bW m (i % bLen m) 0) (bW m (i % bLen m) 1) h
def rowA (m : MachineData) (i : Nat) : BitVec 64 := outP m + BitVec.ofNat 64 (16 * i)

/-- Entry `i` written, over the dispatch entry's values. -/
def RowAt (m : MachineData) (d : DataMem) (i : Nat) : Prop :=
  word d (rowA m i) = prod m i 0 ∧ word d (rowA m i + BitVec.ofNat 64 8) = prod m i 1

section
variable [XHostV]

/-- The inputs. -/
def inp (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (dataOf m) 24 p ∨ InRange (aH m) 24 p ∨ InRange (bH m) 24 p ∨ InRange (aP m) (16 * aLen m) p ∨
    InRange (bP m) (16 * bLen m) p ∨ InRange NC38.T 16 p

/-- **The task family.** -/
def fam : Family where
  S := 16
  ro := inp
  out := fun m s e p ↦ InRange (rowA m s) (16 * (e - s)) p
  post := fun _ s e m1 m1' ↦ ∀ i, s ≤ i → i < e → NC38.RowOk m1'.dmem m1 i

/-- **What `eq_table` knows at the call**: the footprint mapped, not wrapping, apart as the borrows are; every index's
row within `high`; `low` not empty. -/
structure At (m : MachineData) : Prop where
  cMap : Mapped m.dmem (dataOf m) 24
  cNw : NoWrap (dataOf m) 24
  tMap : Mapped m.dmem NC38.T 16
  tNw : NoWrap NC38.T 16
  t0 : word m.dmem NC38.T = BitVec.ofNat 64 G0
  t1 : word m.dmem (NC38.T + BitVec.ofNat 64 8) = BitVec.ofNat 64 G1
  tAl : NC38.T.toNat % 16 = 0
  cT : Apart (dataOf m) 24 NC38.T 16
  ahMap : Mapped m.dmem (aH m) 24
  ahNw : NoWrap (aH m) 24
  bhMap : Mapped m.dmem (bH m) 24
  bhNw : NoWrap (bH m) 24
  ab : Apart (aH m) 24 (bH m) 24
  aMap : Mapped m.dmem (aP m) (16 * aLen m)
  aNw : NoWrap (aP m) (16 * aLen m)
  aA : Apart (aP m) (16 * aLen m) (aH m) 24
  aB : Apart (aP m) (16 * aLen m) (bH m) 24
  bMap : Mapped m.dmem (bP m) (16 * bLen m)
  bNw : NoWrap (bP m) (16 * bLen m)
  oMap : Mapped m.dmem (outP m) (16 * nOf m)
  oNw : NoWrap (outP m) (16 * nOf m)
  oC : Apart (outP m) (16 * nOf m) (dataOf m) 24
  oA : Apart (outP m) (16 * nOf m) (aH m) 24
  oB : Apart (outP m) (16 * nOf m) (bH m) 24
  oAd : Apart (outP m) (16 * nOf m) (aP m) (16 * aLen m)
  oBd : Apart (outP m) (16 * nOf m) (bP m) (16 * bLen m)
  oT : Apart (outP m) (16 * nOf m) NC38.T 16
  big : 16 * nOf m + 16 ≤ 2 ^ 64
  aPos : 0 < aLen m
  aIdx : ∀ i, i < nOf m → i / 1024 < aLen m
  bnz : bLen m ≠ 0

end

/-! ## The task's entry -/

theorem rowA_add (m : MachineData) {s i : Nat} (h : s ≤ i) :
    rowA m s + BitVec.ofNat 64 (16 * (i - s)) = rowA m i := by
  unfold rowA
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * s + 16 * (i - s) = 16 * i by omega]

section
variable [XHostV] {m m1 : MachineData} {s e : Nat}

theorem out_part (hA : At m) (hs : s < e) (he : e ≤ nOf m) :
    NoWrap (rowA m s) (16 * (e - s)) ∧ (rowA m s).toNat = (outP m).toNat + 16 * s := by
  have h := hA.oNw
  unfold NoWrap at h ⊢
  have e1 : (rowA m s).toNat = (outP m).toNat + 16 * s := frame_nat h (by omega)
  exact ⟨by rw [e1]; omega, e1⟩

theorem cw_eq (hA : At m) (hi : TaskIn fam m s e m1) {o : Nat} (ho : o + 8 ≤ 24) : NC38.cw m1 o = cw m o := by
  unfold NC38.cw NC38.clo cw
  rw [show m1.regs.get64 .rdi = dataOf m from hi.data]
  exact word_of_agree hA.cNw ho fun p hp ↦ hi.shared p (.inl (.inl hp))

theorem sOf_eq (hA : At m) (hi : TaskIn fam m s e m1) (hs : s < e) (he : e ≤ nOf m) : NC38.sOf m1 = s := by
  have := hA.big
  unfold NC38.sOf
  rw [show m1.regs.get64 .rsi = BitVec.ofNat 64 s from hi.start, BitVec.toNat_ofNat]
  show s % 2 ^ 64 = s
  omega

theorem eOf_eq (hA : At m) (hi : TaskIn fam m s e m1) (he : e ≤ nOf m) : NC38.eOf m1 = e := by
  have := hA.big
  unfold NC38.eOf
  rw [show m1.regs.get64 .rdx = BitVec.ofNat 64 e from hi.stop, BitVec.toNat_ofNat]
  show e % 2 ^ 64 = e
  omega

/-- The values the task reads are the dispatch entry's. -/
structure Same (m m1 : MachineData) : Prop where
  aH : NC38.aH m1 = aH m
  bH : NC38.bH m1 = bH m
  outP : NC38.outP m1 = outP m
  aP : NC38.aP m1 = aP m
  aLen : NC38.aLen m1 = aLen m
  bP : NC38.bP m1 = bP m
  bLen : NC38.bLen m1 = bLen m

theorem same (hA : At m) (hi : TaskIn fam m s e m1) : Same m m1 := by
  have e0 : NC38.aH m1 = aH m := cw_eq hA hi (o := 0) (by omega)
  have e8 : NC38.bH m1 = bH m := cw_eq hA hi (o := 8) (by omega)
  have e16 : NC38.outP m1 = outP m := cw_eq hA hi (o := 16) (by omega)
  have ag : ∀ p, inp m p → m1.dmem.get? p = m.dmem.get? p := fun p hp ↦ hi.shared p (.inl hp)
  have wa : ∀ o, o + 8 ≤ 24 → word m1.dmem (aH m + BitVec.ofNat 64 o) = word m.dmem (aH m + BitVec.ofNat 64 o) :=
    fun o ho ↦ word_of_agree hA.ahNw ho fun p hp ↦ ag p (.inr (.inl hp))
  have wb : ∀ o, o + 8 ≤ 24 → word m1.dmem (bH m + BitVec.ofNat 64 o) = word m.dmem (bH m + BitVec.ofNat 64 o) :=
    fun o ho ↦ word_of_agree hA.bhNw ho fun p hp ↦ ag p (.inr (.inr (.inl hp)))
  refine ⟨e0, e8, e16, ?_, ?_, ?_, ?_⟩
  · unfold NC38.aP aP; rw [e0, wa 8 (by omega)]
  · unfold NC38.aLen aLen; rw [e0, wa 16 (by omega)]
  · unfold NC38.bP bP; rw [e8, wb 8 (by omega)]
  · unfold NC38.bLen bLen; rw [e8, wb 16 (by omega)]

/-- An entry the task wrote, read over the dispatch entry's values. -/
theorem rowAt_of (hA : At m) (hi : TaskIn fam m s e m1) (he : e ≤ nOf m) {d : DataMem} {i : Nat} (h2 : i < e)
    (h : NC38.RowOk d m1 i) : RowAt m d i := by
  have hS := same hA hi
  have ag : ∀ p, inp m p → m1.dmem.get? p = m.dmem.get? p := fun p hp ↦ hi.shared p (.inl hp)
  have hai := hA.aIdx i (by omega)
  have hbl := Nat.mod_lt i (Nat.pos_of_ne_zero hA.bnz)
  have hwA : ∀ hh < 2, NC38.aW m1 (i / 1024) hh = aW m (i / 1024) hh := fun hh hh2 ↦ by
    unfold NC38.aW aW
    rw [hS.aP]
    exact word_of_agree hA.aNw (by omega) fun p hp ↦ ag p (.inr (.inr (.inr (.inl hp))))
  have hwB : ∀ hh < 2, NC38.bW m1 (i % bLen m) hh = bW m (i % bLen m) hh := fun hh hh2 ↦ by
    unfold NC38.bW bW
    rw [hS.bP]
    exact word_of_agree hA.bNw (by omega) fun p hp ↦ ag p (.inr (.inr (.inr (.inr (.inl hp)))))
  have hp : ∀ hh, NC38.prod m1 i hh = prod m i hh := fun hh ↦ by
    unfold NC38.prod prod
    rw [hS.bLen, hwA 0 (by omega), hwA 1 (by omega), hwB 0 (by omega), hwB 1 (by omega)]
  have ha : NC38.rowA m1 i = rowA m i := by unfold NC38.rowA rowA; rw [hS.outP]
  obtain ⟨r1, r2⟩ := h
  rw [ha, hp] at r1 r2
  exact ⟨r1, r2⟩

end

end

end X86.Pilot.EqTabFam
