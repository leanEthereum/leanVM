module

public import X86.Pilot.ReadOwnD2Defs

/-!
# `Mem::read`, the stronger postcondition: the return when written, the direct edge

`exitAD`: the cell already written, the return; memory as back from `at`. `leafA1D`: `leafA1`'s edge, its facts
for the memory back from `at` and the change from it (the cell's state byte only).
-/

namespace X86.Pilot.ReadOwn

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Code.F.Read_e7b57311

@[expose] public section

variable [AllocModel]

/-- The contract's goal with the stronger postcondition. -/
def QD (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostD m st.data

variable [XHostV] {k : Nat}

/-- **The return when the cell was written**: memory as back from `at`. -/
theorem exitAD {m : MachineData} (hpre : Pre m) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : AtO k (m0' m) 48 (allocO (m0' m) 48 328) cA (FA m) g st)
    (hm : Match (cA.envAt k g st.data) wA.S0 st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (cA.envAt k g st.data)))
    (h2 : (cA.envAt k g st.data).load 2 20 1 = BitVec.ofNat 64 2) : QD m st' := by
  obtain ⟨e1, e2, e3⟩ := exitA hpre hA hm hpc h2
  obtain ⟨-, -, l0, l8, l20⟩ := loadsA hA
  have hdm : st'.data.dmem = st.data.dmem := by
    refine Std.ExtHashMap.ext_getElem? fun a => ?_
    rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    exact (hm.sameOutside_within hA.wf wwA0) a fun ⟨_, h, _⟩ => (by cases h)
  obtain ⟨hw0, hp0, -⟩ := hdr_eq hA.p.hd
  refine ⟨e1, e2, e3, st.data.dmem, hA.p.af, ⟨hA.p.hd, hA.p.el⟩, ?_, ?_, ?_, fun _ => hdm, fun hne => ?_,
    ⟨SameOutside.of_eq hdm _, .inl ⟨by rw [hdm]; exact hp0, by unfold capAt; rw [hdm, hw0]⟩,
      fun q n _ hl _ _ => by rw [hdm]; exact hl⟩⟩
  · show st'.data.regs.get64 .rax = _
    rw [hm.regs .rax _ exA0.1, ← hA.p.cell]
    exact l0
  · show st'.data.regs.get64 .rdx = _
    rw [hm.regs .rdx _ exA0.2, ← hA.p.cell]
    exact l8
  · rw [hdm, ← hA.p.cell, ← l20]
    exact h2
  · rw [← hA.p.cell, ← l20] at hne
    exact absurd h2 hne

/-- **The direct edge**: `leafA1`, its facts for the memory back from `at`, the change from it. -/
theorem leafA1D {m : MachineData} (hpre : Pre m) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : AtO k (m0' m) 48 (allocO (m0' m) 48 328) cA (FA m) g st)
    (hm : Match (cA.envAt k g st.data) wA.S1 st'.data) (hpc : st'.pc = Host.addrOf (k + cG.i))
    (hne : (cA.envAt k g st.data).load 1 120 8 ≠ (cA.envAt k g st.data).load 1 104 8)
    (hst : (cA.envAt k g st.data).load 2 20 1 ≠ BitVec.ofNat 64 2) :
    AtO k (m0' m) 48 (allocO (m0' m) 48 328) cG (FG2 m) (At2.g' [] cA cG wA.S1 (cA.envAt k g st.data)) st' := by
  have hG := leafA1 hpre hA hm hpc hne hst
  obtain ⟨dA', hF'⟩ := hG.p
  have ca := ca_of hA
  obtain ⟨J, -, hA2⟩ := hA.at2
  obtain ⟨hhd, -⟩ := keepRd hpre hA hm wwA.1 fitA.1 (by simp)
  have hinf := infA1
  simp only [infOk, Bool.and_eq_true, beq_iff_eq] at hinf
  obtain ⟨⟨⟨i18, -⟩, i24⟩, i25⟩ := hinf
  obtain ⟨-, -, l0, l8, l20⟩ := loadsA hA
  obtain ⟨hw0', hp0', -⟩ := hdr_eq hhd
  have g18 : At2.g' [] cA cG wA.S1 (cA.envAt k g st.data) 18 = g 18 := by
    show (sv _ 18).eval _ = _
    rw [i18]
    rfl
  refine hG.congrP fun _ => ⟨st.data.dmem, ⟨hA.p.af, by rw [g18]; exact hA.p.cell, ?_, ?_, ?_, hF'.sb, hF'.room⟩,
    ⟨?_, .inl ⟨hp0', by unfold capAt; rw [hw0']⟩, fun q n _ hl _ _ =>
      (live_leaf hA2 (List.mem_append_left _ (reg_memO _ _ _)) hm wwA.1 fitA.1 q).trans hl⟩, ⟨hA.p.hd, hA.p.el⟩⟩
  · rw [g18]
    show (sv _ 24).eval _ = _
    rw [i24]
    exact l0
  · rw [g18]
    show (sv _ 25).eval _ = _
    rw [i25]
    exact l8
  · rw [g18, ← l20]
    exact hst
  · refine (hm.sameOutside_within hA.wf wwA.1).mono fun q ⟨x, hx, b, sz, hb, q1, q2⟩ => ?_
    rw [List.mem_singleton] at hx
    subst hx
    change (cA.regions g)[2]? = some (b, sz) at hb
    rw [ca.regs] at hb
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine .inl ?_
    rw [← hA.p.cell]
    exact inRange_of_lim ca.cN (Nat.le_refl _) rfl q1 q2

end

end X86.Pilot.ReadOwn
