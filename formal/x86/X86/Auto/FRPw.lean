module

public import X86.Auto.FRTask5

/-!
# `fold_reduce` for `find_first`: the wrapper's entry predicate and its family's facts

`Pw D m`: `map_collect`'s entry `m` meets `MCPreI` over the family `Q 2928` at `D - 48`, and is reached from an
entry `m0` of `fold_reduce` (`Lk`). Its tasks' contracts (`hT`) and items (`hRd`) are the facts
`MCFindFirst.specP` asks for.
-/

namespace X86.Auto.FR

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.DispatchKit X86.Pilot.FoldReduce

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The wrapper's entry predicate. -/
def Pw (D : Nat) (m : MachineData) : Prop :=
  MCPreI MCFindFirst.W (Q 2928) (D - 48) m ∧ 0 < nIn m ∧ ∃ m0, FoldReduce.Pre D m0 ∧ 192 ≤ D ∧ Lk D m0 m

theorem Pw.hP {D : Nat} {m : MachineData} (h : Pw D m) :
    MCPreI MCFindFirst.W (Q 2928) (D - 48) m ∧ 0 < nIn m := ⟨h.1, h.2.1⟩

theorem Pw.atD {D : Nat} {m d : MachineData} {G : BitVec 64} (h : Pw D m)
    (hS : SD (Q 2928) MCFindFirst.W.fsz (D - 48 + 2928) m d G) : ∃ m0, AtD D m0 m d G := by
  obtain ⟨hp, -, m0, h0, h192, hL⟩ := h
  exact ⟨m0, ⟨h0, h192, hL, hp.toPre.w, hp.toPre.ro, hS⟩⟩

theorem hT {D : Nat} (hG : Spec (Labels.label MCFindFirst.task) GrindTask.Pre GrindTask.Post) {m : MachineData}
    (h : Pw D m) :
    ∀ d G, SD (Q 2928) MCFindFirst.W.fsz (D - 48 + 2928) m d G → Tasks (slotsF 2928 16 32 (roP m) RdP) d :=
  fun d _ hS => by
    obtain ⟨m0, a⟩ := h.atD hS
    have hc : callOf d = Labels.label MCFindFirst.task := by
      unfold callOf
      rw [a.hS.call]
      rfl
    exact tasks2 a (hc ▸ hG)

omit [XHostV] [AllocModel] in
theorem ItP_chain {m0 : MachineData} {dm : DataMem} (hc : Chain m0 dm) {n nbk b : Nat} {dd : DataMem}
    {a : BitVec 64} : ItP dm (pE m0) n nbk b dd a = ItP m0.dmem (pE m0) n nbk b dd a := by
  unfold ItP
  have h2 : predP m0.dmem (pE m0) = predE m0 := rfl
  rw [hc.pred, h2]

theorem hRd {D : Nat} {m : MachineData} (h : Pw D m) :
    ∀ d G, SD (Q 2928) MCFindFirst.W.fsz (D - 48 + 2928) m d G → ∀ i dd a, RdP d i dd a → RP m i dd a := by
  intro d G hS i dd a hr
  obtain ⟨m0, at0⟩ := h.atD hS
  have hV := at0.v
  have hN := nums at0.h
  have hc : Chain m0 d.dmem := chain_of at0.h fun x hx => at0.agE hx
  have hm : Chain m0 m.dmem := chain_of at0.h at0.agM
  have e1 : word d.dmem (word d.dmem (dataOf d + BitVec.ofNat 64 24)) = pE m0 := hV.p1
  have e2 : (word d.dmem (word d.dmem (dataOf d + BitVec.ofNat 64 8))).toNat = nE m0 := by
    show (word d.dmem (nPQ d)).toNat = _
    rw [hV.nP, hV.w16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN.n64]
  have e3 : (word d.dmem (word d.dmem (dataOf d + BitVec.ofNat 64 16))).toNat = nb m0 := by
    show (word d.dmem (bPQ d)).toNat = _
    rw [hV.bP, hV.w32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hN.nb128; omega)]
  have f24 : word m.dmem (rspOf m + BitVec.ofNat 64 24) = pE m0 := by rw [at0.hL.rsp]; exact at0.hL.w24
  have f16 : (word m.dmem (rspOf m + BitVec.ofNat 64 16)).toNat = nE m0 := by
    rw [at0.hL.rsp, at0.hL.w16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN.n64]
  have f32 : (word m.dmem (rspOf m + BitVec.ofNat 64 32)).toNat = nb m0 := by
    rw [at0.hL.rsp, at0.hL.w32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hN.nb128; omega)]
  unfold RdP at hr
  unfold RP
  rw [f24, f16, f32, ItP_chain hm]
  rw [e1, e2, e3, ItP_chain hc] at hr
  exact hr

end

end

end X86.Auto.FR
