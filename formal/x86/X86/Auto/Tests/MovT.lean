module

public import X86.Auto.ViewGrpB
public import X86.Auto.ViewGrpCall

/-! # Test: the movement model (`Mov`, `Sep.mov`, `Sep.site`, the bridges, `At2H.inJG`) -/

namespace X86.Auto.Tests.MovT

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V
open X86.Pilot.ADCallees (Strm)

section
variable [AllocModel] {d d1 d2 : DataMem} {C C1 C2 F G : List Rng}

/-- Two moves compose, the written cells widened. -/
example (h1 : Mov d d1 C C1 F) (h2 : Mov d1 d2 C1 C2 G) (hw : ∀ a, InC (F ++ G) a → InC [(0, 8)] a) :
    Mov d d2 C C2 [(0, 8)] :=
  (h1.trans h2).mono hw

/-- A move of one group, another kept; a block joining. -/
example (h : Mov d d1 C C1 F) (E D : List Rng) (hD : ∀ a, InC D a → InC (C ++ E) a ∨ d.get? a = none) :
    Mov d d1 (C ++ E) (C1 ++ E ++ D) F :=
  (h.frame E).join hD

/-- `Eff` is a move of no group. -/
example (he : Eff d d1 F) (hl : ∀ q, live d1 q = live d q) : Eff d d1 F := (Mov.ofEff he hl []).toEff

/-- `malloc`'s block besides writes. -/
example (he : Eff d d1 F) {p : BitVec 64} {n : Nat} (hf : Fresh d d1 p n) (ha : Adds d d1 p n) (hn : 0 < n) :
    Mov d d1 C C F :=
  Mov.fresh he hf ha hn C

/-- The call rule: a callee writing the first owned cell and moving the groups. -/
example {x y : Rng} {ro : List Rng} (hS : Sep d ([x, y] ++ C) ro) (h0 : Mov d2 d C2 C [x])
    (hm : Mov d d1 C C1 [x]) (hC : CellsOk d1 C1) :
    Sep d1 ([x, y] ++ C1) ro ∧ Mov d2 d1 C2 C1 [x] ∧ SameOn d d1 y := by
  obtain ⟨h1, h2, h3, -⟩ := hS.site h0 hm hC (I := [0]) (.cons ⟨_, rfl, wi_refl _⟩ .nil) fun _ h => h
  exact ⟨h1, h2, h3 1 y rfl (by decide)⟩

/-- `HintsMov` and `VecMov` are moves. -/
example {v : BitVec 64} {hs hs' : List Strm} (h : HintsMov d d1 v hs (base, 0) F hs') :
    HintsMov d d1 v hs (base, 0) F hs' :=
  (HintsMov.mov h).hints

example {v : BitVec 64} {e : Nat} (h : VecMov d d1 v e F) : VecMov d d1 v e F := (VecMov.mov h).vec

/-- Two vectors' blocks as one move (`Round`'s `point` and stream). -/
example {v w : BitVec 64} (h : VecMov d d1 v 16 F) (hw : blkCells d1 w 16 = blkCells d w 16) :
    Mov d d1 (blkCells d v 16 ++ blkCells d w 16) (blkCells d1 v 16 ++ blkCells d1 w 16) F := by
  rw [hw]
  exact (VecMov.mov h).frame _

/-- `grow_one`'s effect is a move of the vector's block. -/
example {v : BitVec 64} {m m' : MachineData} (hG : RustStd.Grown 8 16 2 v m m') :
    Mov m.dmem m'.dmem (blkCells m.dmem v 16) (blkCells m'.dmem v 16) [(v, 16), (X86.Pilot.GrowOne.W m, stack + 216)] :=
  Grown.mov hG (by decide)

/-- A store inside the groups after a move. -/
example {d0 : DataMem} {G : List Rng} (h : Mov d0 d C C1 F) (hs : SameOutside d d1 fun a => InC C1 a ∨ InC G a)
    (hk : Kept d d1) (hl : ∀ q, live d1 q = live d q) : Mov d0 d1 C C1 (F ++ G) :=
  h.store hs (fun _ h => h) hk hl

end

section
variable [XHostV] [AllocModel] {k : Nat} {m0 mE : MachineData} {fsz c : Nat} {J : List (BitVec 64 × Nat)}
  {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
  {S : SState} {own ro H C0 C : List Rng}

/-- The groups at a call leaf are outer. -/
example (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hm0 : m0 = eraseM mE (InC (H ++ C0)))
    (hm : Match (A.envAt k g st.data) S st1.data) (hfoot : FootIn A k g st.data m0 fsz c S own)
    (hS : Sep st1.data.dmem (own ++ H ++ C) ro) (hnew : ∀ a, InC C a → InC C0 a ∨ mE.dmem.get? a = none)
    {a : BitVec 64} (ha : InC C a) (hs : (st1.data.dmem.get? a).isSome) : InOuter J a :=
  At2H.inJG hA hm0 hm hfoot hS hnew (inC_append.mpr (.inr ha)) hs

end

end X86.Auto.Tests.MovT
