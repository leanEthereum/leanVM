module

public import X86.Auto.ETabEntry
public import X86.Auto.ViewAt
public import X86.Auto.ETabVDefs

/-!
# `multilinear::eq_table` as views

Read-only contents at a later state: the tables' words (`twAt`), `r`'s (`rAt`); `high` as a vector view from the
recursive call's postcondition (`High.ofPostV`). The contract is `ETabVDefs`'s `PreV`/`PostV`.
-/

namespace X86.Auto.ETab

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Auto.V
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt rP nOf rV lenOf szOf)
open X86.Pilot.EqTab (eqTab Z K Tbl T1 T2 T3)
open X86.Pilot.VecLanes (G0 G1)
open X86.End (numThreadsAddr inTaskAddr)

@[expose] public section

section
variable [XHostV] [AllocModel] {D : Nat}

/-- The tables' words at such a state. -/
theorem twAt {m d : MachineData} (hpre : Pre D m) (hro : ∀ c ∈ roS m, SameOn m.dmem d.dmem c) :
    ∀ t ∈ tbls, TW d.dmem t := fun t ht => by
  have hT : Tbl D m t := by
    simp only [tbls, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hpre.old.t1
    · exact hpre.old.t2
    · exact hpre.old.t3
    · exact hpre.tm
  have h := hro _ (tbl_mem ht m)
  have e := h.word hT.nw (o := 0) (by dsimp only; omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at e
  exact ⟨hT.al, e.trans hT.w0, (h.word hT.nw (o := 8) (by dsimp only; omega)).trans hT.w1⟩

/-- A word of `r` as at the entry. -/
theorem rAt {m d : MachineData} (hpre : Pre D m) (hro : ∀ c ∈ roS m, SameOn m.dmem d.dmem c) {o : Nat}
    (ho : o + 8 ≤ 16 * nOf m) : word d.dmem (rP m + BitVec.ofNat 64 o) = word m.dmem (rP m + BitVec.ofNat 64 o) :=
  (hro (rP m, 16 * nOf m) (by simp [roT])).word hpre.old.rNw ho

/-- **`high` from the recursive call's postcondition**: its header at frame offset 32, `r[10..]` as at the entry. -/
theorem High.ofPostV {m d d' : MachineData} (hpre : Pre D m) (hq : PostV D d d')
    (ho : EqTableSerial.outOf d = Fb m + BitVec.ofNat 64 32) (hn1 : nOf d = nOf m - 10)
    (hr : rP d = rP m + BitVec.ofNat 64 160) (h16 : 15 < nOf m) (hro : ∀ c ∈ roS m, SameOn m.dmem d.dmem c) :
    VecV decPair d'.dmem (Fb m + BitVec.ofNat 64 32) (EqTableSerial.blk d d') (hn m) (hn m)
      (eqTab (rH m) (nOf m - 10)) := by
  have hv := hq.2.2
  rw [ho, show lenOf d = hn m by unfold lenOf hn; rw [hn1], hn1] at hv
  refine ⟨hv.nz, hv.capEq, hv.ptrEq, hv.lenEq, hv.le, fun j hj => (hv.get j hj).trans ?_⟩
  refine EqTab.eqTab_congr (nOf m - 10) (fun i hi => ?_) j
  unfold rH EqTableSerial.rV
  have e : rP d + BitVec.ofNat 64 (16 * i) = rP m + BitVec.ofNat 64 (16 * (i + 10)) := by
    rw [hr, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  rw [e, rAt hpre hro (o := 16 * (i + 10)) (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
    rAt hpre hro (by omega)]

end

end

end X86.Auto.ETab
