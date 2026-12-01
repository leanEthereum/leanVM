/-
  Rv64mc.Proof.Layout.StateStepB

  `Flushes::state_step` (205) never aborts where the heap at entry holds `ssBudget`: its two `col`s (`62` each) and
  `state_derived`'s `sdBudget`, whose `pairBudget` reads `self`'s capacities, kept since the entry since `self` lies
  above the stack top. Its total contract (`StateStepT.SpecT`) with no stopping set, under `PreB`. The proof is
  `StateStepT.total`'s, `col` through `LayoutLimbB.ColBF` and `state_derived` through `StateDerivedB.SpecB`.

  ## Main definitions

  * `ssBudget`, `PreB`, `SpecB`

  ## Main results

  * `pairBudget_keep`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.StateStepT
import Rv64mc.Proof.Layout.StateDerivedB

namespace Rv64mc.Proof.Layout.StateStepB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.VecHdrT (vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.PairT (FlushesT OutT)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT)
open Rv64mc.Proof.Layout.PairB (pairBudget)
open Rv64mc.Proof.Layout.LayoutLimbB (ColBF)
open Rv64mc.Proof.Layout.StateDerivedT (top_sub get_ne fkeep)
open Rv64mc.Proof.Layout.StateStepT (PreT sd_pre post)
open Rv64mc.Gen.Verifier.Layout.Flushes.StateStep (Link tmpl)

variable {env : Env}

/-- **`state_step`'s heap**: two `col`s and `state_derived`'s at `self`'s capacities at entry. -/
def ssBudget (regs : Reg → Word) (m : MachineState) : Nat := 124 + StateDerivedB.sdBudget regs m

/-- The precondition with no abort: `StateStepT.PreT` and `Fits` of `ssBudget`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env ssBudget regs m

/-- **`Flushes::state_step` with no abort.** -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (StateDerivedT.PostT env) OutT

/-- `pair`'s budget reads only `self`'s header: kept where the memory at `self` is. -/
theorem pairBudget_keep {m M : MachineState} {regs R' : Reg → Word}
    (hk : ∀ k, k ≤ 40 → M.getMem (regs .x10 + BitVec.ofNat 64 k) = m.getMem (regs .x10 + BitVec.ofNat 64 k))
    (r10 : R' .x10 = regs .x10) : pairBudget R' M = pairBudget regs m := by
  have h0 := hk 0 (by omega)
  have h24 := hk 24 (by omega)
  simp only [BitVec.add_zero] at h0 h24
  unfold pairBudget
  rw [r10, h0, h24]

/-- `state_derived`'s no-abort precondition, sealed so that the executor leaves it as one goal. -/
@[irreducible] def SPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := StateDerivedB.PreB env regs m

/-- The precondition with no abort, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def PreBS (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := PreB env regs m

theorem preBS_eq : PreBS env = PreB env := by unfold PreBS; rfl

set_option rv_sym.heap true in
/-- **`Flushes::state_step` with no abort**: `StateStepT.total`'s proof over the callees' no-abort contracts. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needS : Nat} (hnC : 64 + needC ≤ need) (hnS : 64 + needS ≤ need)
    (hcol : ColBF env p L.col.idx needC) (hsd : StateDerivedB.SpecB env p L.stateDerived.idx needS) :
    SpecB env p i need := by
  have hsd' : HoldsT env p L.stateDerived.idx needS (SPreB env) (StateStepT.SPost env) OutT := by
    unfold SPreB StateStepT.SPost; exact hsd
  suffices h : HoldsT env p i need (PreBS env) (StateDerivedT.PostT env) OutT by rwa [preBS_eq] at h
  rv_autoT hp with [hL, hnC, hnS] using [hcol, hsd']
  all_goals
    have hPB : PreB env regs m := by rw [← preBS_eq]; exact hpre_6
    have hP : PreT env regs m := hPB.1
    have hfit : (env.next m).toNat + (124 + (376 + pairBudget regs m)) ≤ env.heapEnd.toNat := hPB.2
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 64 ≤ top.toNat := by omega
    have t8 := top_sub (top := top) (c := 18446744073709551608#64) (k := 8) rfl (by omega)
    have t16 := top_sub (top := top) (c := 18446744073709551600#64) (k := 16) rfl (by omega)
    have t40 := top_sub (top := top) (c := 18446744073709551576#64) (k := 40) rfl (by omega)
    have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
  · -- the first `col`'s heap
    show (env.next m).toNat + 62 ≤ _
    omega
  all_goals
    have n1 : (env.next m1).toNat ≤ (env.next m).toNat + 62 := hret1_21
    have F0 : env.Frame top Tactic.F m ((m.setMem (top + 18446744073709551608#64) ret).setMem
        (top + 18446744073709551600#64) (regs .x8)) :=
      Tactic.frame_store (Tactic.frame_store (Tactic.frame_refl hpre_5) (by omega) (by omega)) (by omega) (by omega)
    have F1 : env.Frame top Tactic.F m m1 := F0.trans hret1_14 (by omega) fun x hx => .inl (by
      unfold Spec.Layout.Term.Out InRange at hx
      simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Form.byteSize] at hx
      omega)
  · -- the second `col`'s heap
    show (env.next m1).toNat + 62 ≤ _
    omega
  all_goals
    have n2 : (env.next m2).toNat ≤ (env.next m1).toNat + 62 := hret2_21
    have F2 : env.Frame top Tactic.F m m2 := F1.trans hret2_14 (by omega) fun x hx => .inl (by
      unfold Spec.Layout.Term.Out InRange at hx
      simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Form.byteSize] at hx
      omega)
  · unfold SPreB
    refine ⟨sd_pre hP hpre_2 hpre_8 hpre_7 hlim F1 hret1_16 ⟨hret1_17, hret1_18⟩ hret2_14 hret2_16
      ⟨hret2_17, hret2_18⟩ rfl rfl rfl rfl rfl, ?_⟩
    obtain ⟨⟨-, -, ⟨ha1, ha2⟩, -⟩, -, -⟩ := hP
    rw [hpre_2] at ha1
    have kM : ∀ x : Word, top.toNat ≤ x.toNat → m2.getMem x = m.getMem x := fun x hx => F2.2.2 x fun hw => by
      have := F2.2.1
      have := F2.1
      rcases hw with hw | hw | hw | hw
      · omega
      · omega
      · rw [hw] at hx; omega
      · exact hw
    show (env.next m2).toNat + (376 + pairBudget regs m2) ≤ _
    rw [pairBudget_keep (StateStepT.self_words ha1 ha2 kM) rfl]
    omega
  all_goals
    obtain ⟨k3, F3, hPost⟩ := post hP hpre_2 hpre_8 hlim F2 hret3_14 hret3_16 rfl
    have o : ∀ (R : Reg → Word) (M : MachineState) (x : Word), Spec.Layout.Term.Out R M x →
        R .x10 = top + 18446744073709551552#64 ∨ R .x10 = top + 18446744073709551576#64 →
        x.toNat < top.toNat - 16 := fun R M x hx hR => by
      unfold Spec.Layout.Term.Out InRange at hx
      simp only [Layouts.Form.byteSize] at hx
      rcases hR with hR | hR <;> rw [hR] at hx <;> omega
    have s : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → 0 < k → k ≤ 16 →
        m3.getMem (top + c) = ((m.setMem (top + 18446744073709551608#64) ret).setMem
          (top + 18446744073709551600#64) (regs .x8)).getMem (top + c) := fun c k hc h0 hk => by
      have := top_sub (top := top) hc (by omega)
      have hna : top + c ≠ env.nextAddr := fun e => by rw [e] at this; omega
      rw [k3 _ (by omega) (by omega), fkeep hret2_14 (by omega) (by have := hret2_14.2.1; omega) hna
        (fun h => by have := o _ _ _ h (.inr rfl); omega),
        fkeep hret1_14 (by omega) (by have := hret1_14.2.1; omega) hna
        (fun h => by have := o _ _ _ h (.inl rfl); omega)]
    have s8 : m3.getMem (top + 18446744073709551608#64) = ret := by
      rw [s _ 8 rfl (by omega) (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
    have s16 : m3.getMem (top + 18446744073709551600#64) = regs .x8 := by
      rw [s _ 16 rfl (by omega) (by omega), MachineState.getMem_setMem_eq]
  · exact s8
  · exact ⟨⟨rfl, s16, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, F3, hret3_15, hPost _⟩

/-- `PreB` at the heap end `hE = NEXT + ssBudget`: `self` on the stack, the buffers and blocks it reaches below
    `NEXT`. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + ssBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨⟨hv1, hv2, hso, hba⟩, hal, hFF⟩, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hso1 := hso.1
  have hso2 := hso.2
  rw [ht] at hso1
  have e24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
  refine ⟨⟨⟨Runtime.WinB.VecT.lower hv1 (.inr (by omega)) hn hge,
    Runtime.WinB.VecT.lower hv2 (.inr (by omega)) hn hge, hso, hba⟩, hal,
    StateDerivedB.flushesFormT_lower hFF (by omega) hso2 hn hge⟩, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`state_step`'s heap use**: `NEXT` at most `ssBudget` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => StateDerivedT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + ssBudget regs m) OutT :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Layout.StateStepB

/-- info: 'Rv64mc.Proof.Layout.StateStepB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.StateStepB.total
