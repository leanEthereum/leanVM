/-
  Rv64mc.Proof.Layout.MemoryCapB

  `Flushes::memory` (197) with no abort and `self`'s capacity steps (`CountedCapB.CapSteps`): its `counted` call's,
  `self`'s header words kept from the entry to the call. The precondition is `MemoryB.PreB`'s. The proof is
  `MemoryB.total`'s run, `counted` by `CountedCapB`'s contract with its heap use (`KPostBC`).

  ## Main definitions

  * `KPostBC`, `PostMC`, `SpecMC`

  ## Main results

  * `memoryC`, `withinMC`
-/

import Rv64mc.Proof.Layout.MemoryB
import Rv64mc.Proof.Layout.CountedCapB

namespace Rv64mc.Proof.Layout.MemoryCapB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Layout.FormReprT (FormT vecT_lt)
open Rv64mc.Proof.Layout.PairT (FlushesT OutT)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.ConcatFormT (SliceFT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.FormInKeep (formIn_move formIn_keep)
open Rv64mc.Proof.Layout.AddScaledVals (formIn_mono)
open Rv64mc.Proof.Layout.ConcatFormF (SliceV formIn_lo)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.StateDerivedF (flushesIn_keep)
open Rv64mc.Proof.Layout.LayoutLimbB (ColBF ConstBF)
open Rv64mc.Proof.Layout.ConcatFormB (ccBudget)
open Rv64mc.Proof.Layout.MemoryT
open Rv64mc.Proof.Layout.MemoryF
open Rv64mc.Gen.Verifier.Layout.Flushes.Memory (Link tmpl)
open LeanVM.Protocol.Verifier (Form Flushes)

open Rv64mc.Proof.Layout.CountedCapB (CapSteps capSteps_keep)
open Rv64mc.Proof.Layout.MemoryB (memBudget PreB PreBS preBS_eq KPreB KPostB kPostB_F kPreB_of mem_fits)

/-- `memory`'s functional postcondition and `self`'s capacity steps. -/
def PostMC (env : Env) (fl : Flushes) (addr : Form) (vals : List Form) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostF env fl addr vals regs m r' m' ∧ CapSteps m m' (regs .x10)

/-- **`Flushes::memory` with no abort and its capacity steps.** -/
def SpecMC (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fl addr c vals, HoldsT env p i need (PreB env fl addr c vals) (PostMC env fl addr vals) OutT

variable {env : Env}

/-- `counted`'s functional postcondition, its capacity steps and its heap use, sealed. -/
@[irreducible] def KPostBC (env : Env) (fl : Flushes) (pre : List Form) (counter : Form) (suffix : List Form)
    (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  CountedCapB.PostC env fl pre counter suffix regs m r' m' ∧
    (env.next m').toNat ≤ (env.next m).toNat + CountedB.cntBudget pre counter suffix regs m

theorem kPostBC_B {fl : Flushes} {pre suffix : List Form} {counter : Form} {regs r' : Reg → Word}
    {m m' : MachineState} (h : KPostBC env fl pre counter suffix regs m r' m') :
    KPostB env fl pre counter suffix regs m r' m' := by
  unfold KPostBC CountedCapB.PostC at h; unfold KPostB; exact ⟨h.1.1, h.2⟩

theorem kPostBC_caps {fl : Flushes} {pre suffix : List Form} {counter : Form} {regs r' : Reg → Word}
    {m m' : MachineState} {a : Word} (h : KPostBC env fl pre counter suffix regs m r' m') (ha : regs .x10 = a) :
    CapSteps m m' a := by
  unfold KPostBC CountedCapB.PostC at h; rw [← ha]; exact h.1.2

set_option rv_sym.heap true in
/-- **`Flushes::memory` with no abort and its capacity steps**: `MemoryB.total`'s run, `counted` by `KPostBC`. -/
theorem memoryC (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needK : Nat} (hnK : 112 + Constant.need ≤ need) (hnC : 112 + needC ≤ need)
    (hnN : 112 + needK ≤ need)
    (hconst : ConstBF env p L.constant.idx) (hcol : ColBF env p L.col.idx needC)
    (hcnt : ∀ fl pre counter suffix, HoldsT env p L.counted.idx needK (CountedB.PreB env fl pre counter suffix)
      (fun regs m r' m' => CountedCapB.PostC env fl pre counter suffix regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + CountedB.cntBudget pre counter suffix regs m) OutT) :
    SpecMC env p i need := by
  intro fl addr c vals
  have hcnt' : HoldsT env p L.counted.idx needK
      (KPreB env fl [Model.constantRust LeanVM.Protocol.Verifier.gen, addr] (Model.colRust c 1) vals)
      (KPostBC env fl [Model.constantRust LeanVM.Protocol.Verifier.gen, addr] (Model.colRust c 1) vals) OutT := by
    unfold KPreB KPostBC; exact hcnt _ _ _ _
  suffices h : HoldsT env p i need (PreBS env fl addr c vals) (PostMC env fl addr vals) OutT by
    rwa [preBS_eq] at h
  rv_autoT hp with [hL, hnK, hnC, hnN] using [hconst (Model.ofLimbsW (2#64, 0#64)), hcol, hcnt']
  all_goals
    have hPB : PreB env fl addr c vals regs m := by rw [← preBS_eq]; exact hpre_6
    have hP0 := hPB.1
    have hP := hP0.1
    have hfit := hPB.2
    have hfit' := hfit
    unfold Fits memBudget at hfit'
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
    have hfw := hP.2.2.2.2.1.1.1
    have hfa := hP.2.2.2.2.1.1.2.1.2.1
    unfold InWin at hfw
    simp only [Layouts.Vec.byteSize] at hfw
    have htl := hpre_8.top_le
    have hE := hpre_8.heapEnd_le
    have hna := hpre_8.nextAddr_ge
    have x8 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := toNat_add_ofNat (by omega)
    have x16 : (regs .x11 + 16#64).toNat = (regs .x11).toNat + 16 := toNat_add_ofNat (by omega)
  all_goals try (rw [inWindow_iff]; omega)
  all_goals try omega
  · simp only [TermB.termBudget]; omega
  · simp only [ColB.colBudget]; omega
  all_goals
    have t8 := top_sub (top := top) (c := 18446744073709551608#64) (k := 8) rfl (by omega)
    have t16 := top_sub (top := top) (c := 18446744073709551600#64) (k := 16) rfl (by omega)
    have t24 := top_sub (top := top) (c := 18446744073709551592#64) (k := 24) rfl (by omega)
    have t32 := top_sub (top := top) (c := 18446744073709551584#64) (k := 32) rfl (by omega)
    have t40 := top_sub (top := top) (c := 18446744073709551576#64) (k := 40) rfl (by omega)
    have t112 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
    have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
    have F0 : env.Frame top Tactic.F m (((((m.setMem (top + 18446744073709551608#64) ret).setMem
        (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem
        (top + 18446744073709551584#64) (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)) :=
      Tactic.frame_store (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store
        (Tactic.frame_refl hpre_5) (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega)) (by omega)
        (by omega)) (by omega) (by omega)
    have F1 : env.Frame top Tactic.F m m1 := F0.trans hret1_14 (by omega) fun x hx => .inl (by
      unfold Spec.Layout.Term.Out InRange at hx
      simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Form.byteSize] at hx
      omega)
    have F2 := frame2 hlim F1 hret2_14 rfl
  · refine kPreB_of ?_ (mem_fits hP hpre_2 hlim F2 hfit (by omega) ?_ ?_)
    rotate_left
    · simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]
    · simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]; exact hP0.2.2.2.1
    unfold KPreF CountedF.PreF
    have h16' : FormIn (env.next m) (env.next m1) m1 (top + 18446744073709551504#64)
        (Model.constantRust LeanVM.Protocol.Verifier.gen) := by rw [← gen_eq]; exact hret1_16
    have h26' : FormIn (env.next m1) (env.next m2) m2 (top + 18446744073709551552#64) (Model.colRust c 1) := by
      rw [← hP0.2.2.2.1]; exact hret2_16
    exact ⟨cnt_pre hP hpre_2 hpre_8 hpre_7 hlim F1 hret1_16 ⟨hret1_17, hret1_18⟩ hret2_14 hret2_16
      ⟨hret2_17, hret2_18⟩ rfl rfl rfl rfl rfl rfl rfl,
      vals_pre hP hP0.2.1 hP0.2.2.1 hP0.2.2.2.2 hpre_2 hpre_8 hlim F1 h16' hret2_14 h26' rfl rfl rfl rfl rfl rfl⟩
  all_goals
    obtain ⟨k3, F3, hPost⟩ := post hP hpre_2 hpre_8 hlim F2 hret3_14 (kPostF_post (kPostB_F (kPostBC_B hret3_16))) rfl
    have o1 : ∀ x : Word, top.toNat - 40 ≤ x.toNat → x.toNat < top.toNat → ¬ Spec.Layout.Term.Out
        (updReg (Tactic.rf (regs .x0) L.s0.hi (top + 18446744073709551504#64) (regs .x3) (regs .x4) (regs .x5)
          (regs .x6) (regs .x7) (regs .x13) (regs .x12) (top + 18446744073709551504#64) 2#64 0#64 (regs .x13)
          (regs .x14) (regs .x15) (regs .x16) (regs .x17) (regs .x11) (regs .x10) (regs .x20) (regs .x21) (regs .x22)
          (regs .x23) (regs .x24) (regs .x25) (regs .x26) (regs .x27) (regs .x28) (regs .x29) (regs .x30) (regs .x31))
          .x1 (L.base + 60#64)) m x := fun x l1 l2 hx => by
      unfold Spec.Layout.Term.Out InRange at hx
      simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Form.byteSize] at hx
      omega
    have s : ∀ x : Word, top.toNat - 40 ≤ x.toNat → x.toNat < top.toNat → m3.getMem x =
        ((((((m.setMem (top + 18446744073709551608#64) ret).setMem
        (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem
        (top + 18446744073709551584#64) (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19))).getMem x :=
      fun x l1 l2 => by
        have hna : x ≠ env.nextAddr := fun e => by rw [e] at l1; omega
        have := hret1_14.2.1
        have := hret2_14.2.1
        rw [k3 x l1 l2, fkeep hret2_14 (by omega) (.inr (by omega)) hna (fun h => by
            unfold Spec.Layout.Term.Out InRange at h
            simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Form.byteSize] at h
            omega)]
        refine (chain_get (M := m1) (top := top) (a := regs .x11) (by omega) (.inr (by omega))).trans ?_
        rw [fkeep hret1_14 (by omega) (.inr (by omega)) hna (o1 x l1 l2)]
    have rd : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → 0 < k → k ≤ 40 → m3.getMem (top + c) =
        ((((((m.setMem (top + 18446744073709551608#64) ret).setMem
        (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem
        (top + 18446744073709551584#64) (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19))).getMem
          (top + c) := fun c k hc h0 hk => by
      have := top_sub (top := top) hc (by omega)
      exact s _ (by omega) (by omega)
    have s8 : m3.getMem (top + 18446744073709551608#64) = ret := by
      rw [rd _ 8 rfl (by omega) (by omega)]
      repeat rw [get_ne (by omega)]
      rw [MachineState.getMem_setMem_eq]
    have s16 : m3.getMem (top + 18446744073709551600#64) = regs .x8 := by
      rw [rd _ 16 rfl (by omega) (by omega)]
      repeat rw [get_ne (by omega)]
      rw [MachineState.getMem_setMem_eq]
    have s24 : m3.getMem (top + 18446744073709551592#64) = regs .x9 := by
      rw [rd _ 24 rfl (by omega) (by omega)]
      repeat rw [get_ne (by omega)]
      rw [MachineState.getMem_setMem_eq]
    have s32 : m3.getMem (top + 18446744073709551584#64) = regs .x18 := by
      rw [rd _ 32 rfl (by omega) (by omega)]
      repeat rw [get_ne (by omega)]
      rw [MachineState.getMem_setMem_eq]
    have s40 : m3.getMem (top + 18446744073709551576#64) = regs .x19 := by
      rw [rd _ 40 rfl (by omega) (by omega), MachineState.getMem_setMem_eq]
  · exact s8
  · refine ⟨⟨rfl, s16, s24, s32, s40, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, F3, hret3_15, ⟨hPost _, ?_⟩,
      capSteps_keep hP.1 hpre_2 (by omega) F2 _ (kPostBC_caps hret3_16 rfl)⟩
    have h := kPostF_flushes (kPostB_F (kPostBC_B hret3_16)) rfl hP0.2.2.2.1
    unfold Model.FlushesRust.memory
    rw [hP0.2.2.2.1]
    exact h

/-- **`memory`'s heap use with its capacity steps**: `NEXT` at most `memBudget` higher (`HoldsT.within`). -/
theorem withinMC {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecMC env p i need)
    (hl : ∀ hE, SpecMC (env.lowerHeap hE) p i need) (fl : Flushes) (addr : Form) (c : Nat) (vals : List Form) :
    HoldsT env p i need (PreB env fl addr c vals)
      (fun regs m r' m' => PostMC env fl addr vals regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + memBudget addr c vals regs m)
      OutT :=
  HoldsT.within (Pre := fun e => PreB e fl addr c vals) (h fl addr c vals) (fun hE => hl hE fl addr c vals)
    fun _ _ _ _ _ h hE => MemoryB.preB_lower h hE

end Rv64mc.Proof.Layout.MemoryCapB

/-- info: 'Rv64mc.Proof.Layout.MemoryCapB.memoryC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.MemoryCapB.memoryC
