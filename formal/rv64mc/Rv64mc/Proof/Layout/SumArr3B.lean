/-
  Rv64mc.Proof.Layout.SumArr3B

  `<Form>::sum::<[Form; 3]>` (204) never aborts where the heap at entry holds `sum3Budget f0 f1 f2`, the three
  `add`s' budgets at the running sums' values (`asBudget acc fᵢ`): its functional contract (`SumArr3F.SpecF`) with
  no stopping set, under `PreB`, `PreF` and `Fits`. The proof is `SumArr3F.totalS`'s over `add`'s no-abort contract
  with its ghosts chosen by the state (`FormAddGB`), whose postcondition bounds `NEXT` after each `add`; the stores
  between the calls are on the stack (`next_cp`, `next_saved`).

  ## Main definitions

  * `sum3Budget`, `PreB`, `PreBS`, `SpecB`

  ## Main results

  * `next_cp`, `next_saved`, `totalS`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.SumArr3F
import Rv64mc.Proof.Layout.FormAddGB
import Rv64mc.Proof.Layout.AddScaledLowerB

namespace Rv64mc.Proof.Layout.SumArr3B

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FormReprT (FormT FormsT)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.MemoryIfT (APre APost Fresh40)
open Rv64mc.Proof.Layout.SumArr3T (PreT PostT OutT saved cp cp_get cp_self Slots Inv zero_ok k0 pre_at after step fin
  fin_eq fin_ok arr_ok saved_top)
open Rv64mc.Proof.Layout.SumArr3F (ArrV PreF PostF PostFS zero_v ex_at step_v fin_v)
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Layout.AddScaledF (OthV Hide hide_iff)
open Rv64mc.Proof.Layout.AddScaledBudgetB (asBudget)
open Rv64mc.Proof.Layout.FormAddG (Extra)
open Rv64mc.Gen.Verifier.Layout.Form.SumArrFormN3 (Link tmpl)
open LeanVM.Protocol.Verifier (Form)

variable {env : Env}

/-- **The sum's heap**: each `add`'s budget at the running sum's value. -/
def sum3Budget (f0 f1 f2 : Form) : Nat :=
  asBudget {} f0.terms + asBudget (Model.addRust {} f0) f1.terms +
    asBudget (Model.addRust (Model.addRust {} f0) f1) f2.terms

/-- **The precondition with no abort**: `PreF`, and the heap at entry holding `sum3Budget f0 f1 f2`. -/
def PreB (env : Env) (f0 f1 f2 : Form) (lo2 hi2 : Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreF env f0 f1 f2 lo2 hi2 regs m ∧ Fits env (fun _ _ => sum3Budget f0 f1 f2) regs m

@[irreducible] def PreBS (env : Env) (f0 f1 f2 : Form) (lo2 hi2 : Word) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  PreB env f0 f1 f2 lo2 hi2 regs m

/-- **`<Form>::sum::<[Form; 3]>` with no abort**, computing `formSumRust`. -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ f0 f1 f2 lo2 hi2, HoldsT env p i need (PreB env f0 f1 f2 lo2 hi2) (PostF env f0 f1 f2) OutT

/-- The stores before an `add` keep `NEXT`. -/
theorem next_cp {M : MachineState} {top u0 u8 u16 v0 v8 v16 : Word} (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) :
    env.next (cp M top u0 u8 u16 v0 v8 v16) = env.next M :=
  cp_get (by omega) (.inl (by have := env.layout; omega))

/-- The prologue's stores keep `NEXT`. -/
theorem next_saved {m : MachineState} {top ret : Word} {regs : Reg → Word}
    (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) : env.next (saved m top ret regs) = env.next m := by
  have t8 := top_sub (top := top) (c := 18446744073709551608#64) (k := 8) rfl (by omega)
  have t16 := top_sub (top := top) (c := 18446744073709551600#64) (k := 16) rfl (by omega)
  have t24 := top_sub (top := top) (c := 18446744073709551592#64) (k := 24) rfl (by omega)
  unfold saved
  rw [Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega)]

set_option rv_sym.heap true in
/-- The run, its pre- and postcondition sealed. -/
theorem totalS (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA : Nat} (hnA : 96 + needA ≤ need) (hadd : FormAddGB.SpecGB env p L.add.idx needA)
    (f0 f1 f2 : Form) (lo2 hi2 : Word) :
    HoldsT env p i need (PreBS env f0 f1 f2 lo2 hi2) (PostFS env f0 f1 f2) OutT := by
  have hadd' : ∀ lo, HoldsT env p L.add.idx needA
      (fun regs m => APre env regs m ∧
        Hide (∃ f os lo2 hi2, Extra env f os lo lo2 hi2 regs m ∧ Fits env (fun _ _ => asBudget f os) regs m))
      (fun regs m r' m' => APost env regs m r' m' ∧ Hide (∀ f os lo2 hi2, Extra env f os lo lo2 hi2 regs m →
        SelfV env lo (regs .x10) m' (Model.addRust f ⟨os⟩).terms ∧
          (env.next m').toNat ≤ (env.next m).toNat + asBudget f os)) FormAddT.OutT := hadd
  rv_autoT hp with [hL, hnA] using [hadd' (env.next m)]
  all_goals
    have hPB : PreB env f0 f1 f2 lo2 hi2 regs m := by unfold PreBS at hpre_6; exact hpre_6
    have hPF : PreF env f0 f1 f2 lo2 hi2 regs m := hPB.1
    have hfit : (env.next m).toNat + sum3Budget f0 f1 f2 ≤ env.heapEnd.toNat := hPB.2
    have hP : PreT env regs m := hPF.1
    have hA := hPF.2
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
    have htl := hpre_8.top_le
    have hna := hpre_8.nextAddr_ge
    have ha := hP.2.2.1
    have hs := hP.1
    have hsa := hP.2.1
    rw [hpre_2] at ha hs
    unfold StackObj at ha hs
    have hal := (arr_ok hP.2.2.2).1
  all_goals try (rw [inWindow_iff]; omega)
  all_goals try (rw [inWindow_iff]; simp only [toNat_add_ofNat (show (regs .x11).toNat + 8 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x11).toNat + 16 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x11).toNat + 24 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x11).toNat + 32 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x11).toNat + 40 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x11).toNat + 48 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x11).toNat + 56 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x11).toNat + 64 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x10).toNat + 8 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x10).toNat + 16 < 2 ^ 64 by omega)]; omega)
  all_goals try (simp only [toNat_add_ofNat (show (regs .x11).toNat + 8 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x11).toNat + 16 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x11).toNat + 24 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x11).toNat + 32 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x11).toNat + 40 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x11).toNat + 48 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x11).toNat + 56 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x11).toNat + 64 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x10).toNat + 8 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x10).toNat + 16 < 2 ^ 64 by omega)]; omega)
  all_goals try omega
  all_goals
    obtain ⟨-, E0, E1, E2⟩ := arr_ok hP.2.2.2
    obtain ⟨A0, A1, A2, hh, hidx⟩ := hA
    have I0 := zero_ok (m := m) (top := top) (ret := ret) (regs := regs)
      (v0 := (saved m top ret regs).getMem (regs .x11)) (v8 := (saved m top ret regs).getMem (regs .x11 + 8#64))
      (v16 := (saved m top ret regs).getMem (regs .x11 + 16#64)) hpre_8 hpre_7 hlim hpre_5
    obtain ⟨z0, z8, z16⟩ := cp_self (M := saved m top ret regs) (top := top) (u0 := 0#64) (u8 := 8#64)
      (u16 := 0#64) (v0 := (saved m top ret regs).getMem (regs .x11))
      (v8 := (saved m top ret regs).getMem (regs .x11 + 8#64))
      (v16 := (saved m top ret regs).getMem (regs .x11 + 16#64)) (by omega)
    have V0 := zero_v (env := env) (lo := env.next m) z0 z8 z16
  · unfold APre
    refine pre_at (N := saved m top ret regs) hpre_8 hpre_7 hlim I0 (by omega) (by omega) E0
      (saved_top (by omega)) rfl rfl ?_ ?_ ?_ ?_ ?_
    all_goals rfl
  · refine hide_iff.2 ⟨{}, f0.terms, lo2, hi2, ex_at (N := saved m top ret regs) hpre_8 hlim hpre_5 I0 V0
      (by omega) (by omega) A0 hh (hidx f0 (by simp)) (saved_top (by omega)) rfl rfl ?_ ?_ ?_, ?_⟩
    any_goals rfl
    show (env.next (cp (saved m top ret regs) top 0#64 8#64 0#64 _ _ _)).toNat + asBudget {} f0.terms ≤ _
    rw [next_cp hlim, next_saved hlim]
    unfold sum3Budget at hfit; omega
  all_goals
    obtain ⟨F1, S1, G1, B1⟩ := after hpre_8 hlim I0 hret1_14 hret1_16 rfl rfl rfl
    obtain ⟨W1, N1⟩ := (hide_iff.1 hret1_17) _ _ _ _ (ex_at (N := saved m top ret regs) hpre_8 hlim hpre_5 I0 V0
        (by omega) (by omega) A0 hh (hidx f0 (by simp)) (saved_top (by omega)) rfl rfl rfl rfl rfl)
    have I1 := SumArr3T.step (v0 := m1.getMem (regs .x11 + 24#64)) (v8 := m1.getMem (regs .x11 + 32#64))
      (v16 := m1.getMem (regs .x11 + 40#64)) hpre_8 hpre_7 hlim F1 S1 G1 B1
    have V1 := step_v (v0 := m1.getMem (regs .x11 + 24#64)) (v8 := m1.getMem (regs .x11 + 32#64))
      (v16 := m1.getMem (regs .x11 + 40#64)) htl hlim F1.2.1 W1
    have e1 := toNat_add_ofNat (a := regs .x11) (k := 24) (by omega)
  · unfold APre
    refine pre_at (N := m1) (o := regs .x11 + 24#64) hpre_8 hpre_7 hlim I1 (by rw [e1]; omega) (by rw [e1]; omega) E1
      (fun x hx => k0 F1 (by omega) x (.inr hx)) (by rw [BitVec.add_assoc]) (by rw [BitVec.add_assoc])
      ?_ ?_ ?_ ?_ ?_
    all_goals rfl
  · refine hide_iff.2 ⟨_, f1.terms, lo2, hi2, ex_at (N := m1) (o := regs .x11 + 24#64) hpre_8 hlim hpre_5 I1 V1
      (by rw [e1]; omega) (by rw [e1]; omega) A1 hh (hidx f1 (by simp)) (fun x hx => k0 F1 (by omega) x (.inr hx))
      (by rw [BitVec.add_assoc]) (by rw [BitVec.add_assoc]) ?_ ?_ ?_, ?_⟩
    any_goals rfl
    show (env.next (cp m1 top _ _ _ _ _ _)).toNat + asBudget (Model.addRust {} f0) f1.terms ≤ _
    rw [next_cp hlim]
    unfold sum3Budget at hfit; omega
  all_goals
    obtain ⟨F2, S2, G2, B2⟩ := after hpre_8 hlim I1 hret2_14 hret2_16 rfl rfl rfl
    obtain ⟨W2, N2⟩ := (hide_iff.1 hret2_17) _ _ _ _ (ex_at (N := m1) (o := regs .x11 + 24#64) hpre_8 hlim hpre_5 I1 V1
        (by rw [e1]; omega) (by rw [e1]; omega) A1 hh (hidx f1 (by simp)) (fun x hx => k0 F1 (by omega) x (.inr hx))
        (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) rfl rfl rfl)
    have I2 := SumArr3T.step (v0 := m2.getMem (regs .x11 + 48#64)) (v8 := m2.getMem (regs .x11 + 56#64))
      (v16 := m2.getMem (regs .x11 + 64#64)) hpre_8 hpre_7 hlim F2 S2 G2 B2
    have V2 := step_v (v0 := m2.getMem (regs .x11 + 48#64)) (v8 := m2.getMem (regs .x11 + 56#64))
      (v16 := m2.getMem (regs .x11 + 64#64)) htl hlim F2.2.1 W2
    have e2 := toNat_add_ofNat (a := regs .x11) (k := 48) (by omega)
  · unfold APre
    refine pre_at (N := m2) (o := regs .x11 + 48#64) hpre_8 hpre_7 hlim I2 (by rw [e2]; omega) (by rw [e2]; omega) E2
      (fun x hx => k0 F2 (by omega) x (.inr hx)) (by rw [BitVec.add_assoc]) (by rw [BitVec.add_assoc])
      ?_ ?_ ?_ ?_ ?_
    all_goals rfl
  · refine hide_iff.2 ⟨_, f2.terms, lo2, hi2, ex_at (N := m2) (o := regs .x11 + 48#64) hpre_8 hlim hpre_5 I2 V2
      (by rw [e2]; omega) (by rw [e2]; omega) A2 hh (hidx f2 (by simp)) (fun x hx => k0 F2 (by omega) x (.inr hx))
      (by rw [BitVec.add_assoc]) (by rw [BitVec.add_assoc]) ?_ ?_ ?_, ?_⟩
    any_goals rfl
    show (env.next (cp m2 top _ _ _ _ _ _)).toNat + asBudget (Model.addRust (Model.addRust {} f0) f1) f2.terms ≤ _
    rw [next_cp hlim]
    have eu : asBudget (Model.addRust {} ⟨f0.terms⟩) f1.terms = asBudget (Model.addRust {} f0) f1.terms := rfl
    unfold sum3Budget at hfit; omega
  all_goals
    obtain ⟨F3, S3, G3, B3⟩ := after hpre_8 hlim I2 hret3_14 hret3_16 rfl rfl rfl
    have W3 : SelfV env (env.next m) (top + 18446744073709551520#64) m3
        (Model.formSumRust [f0, f1, f2]).terms :=
      ((hide_iff.1 hret3_17) _ _ _ _ (ex_at (N := m2) (o := regs .x11 + 48#64) hpre_8 hlim hpre_5 I2 V2
        (by rw [e2]; omega) (by rw [e2]; omega) A2 hh (hidx f2 (by simp)) (fun x hx => k0 F2 (by omega) x (.inr hx))
        (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) rfl rfl rfl)).1
    obtain ⟨hPost, hSt, F, s8, s16, s24⟩ := fin_ok hpre_8 hlim hP hpre_2 F3 S3 G3 B3 hret3_15
    have V3 := fin_v (a := regs .x10) htl hlim F3.2.1 (by omega) (by omega) W3
  all_goals rw [← fin_eq (m3 := m3) (top := top) (a := regs .x10)]
  · rw [Tactic.rf_get_x1]; exact s8
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, F, hSt, ?_⟩
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]; exact s16
    · rw [Tactic.rf_get_x9]; exact s24
    · rw [Tactic.rf_get_x18]
    · rw [Tactic.rf_get_x19]
    · rw [Tactic.rf_get_x20]
    · rw [Tactic.rf_get_x21]
    · rw [Tactic.rf_get_x22]
    · rw [Tactic.rf_get_x23]
    · rw [Tactic.rf_get_x24]
    · rw [Tactic.rf_get_x25]
    · rw [Tactic.rf_get_x26]
    · rw [Tactic.rf_get_x27]
    · unfold PostFS PostF; exact ⟨hPost _, V3⟩

/-- **`<Form>::sum::<[Form; 3]>` with no abort**, with 96 bytes of stack beyond `add`'s. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA : Nat} (hnA : 96 + needA ≤ need) (hadd : FormAddGB.SpecGB env p L.add.idx needA) :
    SpecB env p i need := fun f0 f1 f2 lo2 hi2 =>
  Isa.TContract.mono (totalS env p i L hp hL hnA hadd f0 f1 f2 lo2 hi2)
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hn, by unfold PreBS; exact hP, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hP⟩, hc⟩ => ⟨⟨ha, hf, hs, by unfold PostFS at hP; exact hP⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-- `PreB` at the heap end `hE = NEXT + sum3Budget`: the result's slot and the array on the stack; the `Form`s'
    values read `NEXT`. -/
theorem preB_lower {f0 f1 f2 : Form} {lo2 hi2 : Word} {need : Nat} {ret top : Word} {regs : Reg → Word}
    {m : MachineState} {hE : Word} (h : HoldsT.pre env need (PreB env f0 f1 f2 lo2 hi2) ret top regs m)
    (hle : (env.next m).toNat + sum3Budget f0 f1 f2 = hE.toNat) :
    PreB (env.lowerHeap hE) f0 f1 f2 lo2 hi2 regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hpre, hrest⟩, hf⟩, -⟩, -⟩ := h
  have hf' : (env.next m).toNat + sum3Budget f0 f1 f2 ≤ env.heapEnd.toNat := hf
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by omega
  refine ⟨⟨?_, hrest⟩, ?_⟩
  · obtain ⟨h1, h2, h3, hF⟩ := hpre
    refine ⟨h1, h2, h3, fun j hj => AddScaledLowerB.formT_lower (hF j hj) (.inr ?_) hn (by omega)⟩
    unfold StackObj at h3
    rw [ht] at h3
    rw [toNat_add_ofNat (by omega)]
    omega
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **The sum's heap use**: `NEXT` at most `sum3Budget f0 f1 f2` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) (f0 f1 f2 : Form) (lo2 hi2 : Word) :
    HoldsT env p i need (PreB env f0 f1 f2 lo2 hi2)
      (fun regs m r' m' => PostF env f0 f1 f2 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + sum3Budget f0 f1 f2) OutT :=
  HoldsT.within (Pre := fun e => PreB e f0 f1 f2 lo2 hi2) (Post' := fun hE => PostF (env.lowerHeap hE) f0 f1 f2)
    (B := fun _ _ => sum3Budget f0 f1 f2) (h f0 f1 f2 lo2 hi2) (fun hE => hl hE f0 f1 f2 lo2 hi2)
    fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Layout.SumArr3B

/-- info: 'Rv64mc.Proof.Layout.SumArr3B.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.SumArr3B.total
