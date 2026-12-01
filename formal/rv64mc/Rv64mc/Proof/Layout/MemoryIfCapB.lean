/-
  Rv64mc.Proof.Layout.MemoryIfCapB

  `Flushes::memory_if` (210) with no abort and `self`'s capacity steps (`CountedCapB.CapSteps`): its `counted` call's,
  `self`'s header words kept from the entry to the call. The precondition is `MemoryIfB.PreB`'s. The proof is
  `MemoryIfB.total`'s run, `counted` by `CountedCapB`'s contract with its heap use (`MemoryCapB.KPostBC`).

  ## Main definitions

  * `PostIC`, `SpecIC`

  ## Main results

  * `memoryIfC`, `withinIC`
-/

import Rv64mc.Proof.Layout.MemoryIfB
import Rv64mc.Proof.Layout.MemoryCapB

namespace Rv64mc.Proof.Layout.MemoryIfCapB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Layout.FormReprT (FormT vecT_lt)
open Rv64mc.Proof.Layout.PairT (FlushesT OutT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.ConcatFormF (SliceV formIn_lo)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.MemoryIfT
open Rv64mc.Proof.Layout.MemoryF (KPreF gen_eq)
open Rv64mc.Proof.Layout.MemoryB (KPreB KPostB kPostB_F kPreB_of)
open Rv64mc.Proof.Layout.MemoryIfF (PreF PostF counter ex1 ex2 kc kpre)
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Layout.AddScaledF (Hide hide_iff)
open Rv64mc.Proof.Layout.AddScaledBudgetB (asBudget)
open Rv64mc.Proof.Layout.FormAddG (Extra)
open Rv64mc.Proof.Layout.LayoutLimbB (ColBF ProdSBF ConstBF)
open Rv64mc.Proof.Layout.ConcatFormB (ccBudget)
open Rv64mc.Gen.Verifier.Layout.Flushes.MemoryIf (Link tmpl)
open LeanVM.Protocol.Verifier (Form Flushes)

open Rv64mc.Proof.Layout.CountedCapB (CapSteps capSteps_keep)
open Rv64mc.Proof.Layout.MemoryCapB (KPostBC kPostBC_B kPostBC_caps)
open Rv64mc.Proof.Layout.MemoryIfB (as1 as2 preBudget miBudget mi_fits)

/-- `memory_if`'s functional postcondition and `self`'s capacity steps. -/
def PostIC (env : Env) (fl : Flushes) (addr : Form) (vals : List Form) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostF env fl addr vals regs m r' m' ∧ CapSteps m m' (regs .x10)

/-- **`Flushes::memory_if` with no abort and its capacity steps.** -/
def SpecIC (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fl flag addr c vals, HoldsT env p i need (MemoryIfB.PreB env fl flag addr c vals) (PostIC env fl addr vals) OutT

variable {env : Env}

set_option rv_sym.heap true in
/-- **`Flushes::memory_if` with no abort and its capacity steps**: `MemoryIfB.total`'s run, `counted` by
    `KPostBC`. -/
theorem memoryIfC (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needP needA needK : Nat} (hnK : 144 + Constant.need ≤ need) (hnC : 144 + needC ≤ need)
    (hnP : 144 + needP ≤ need) (hnA : 144 + needA ≤ need) (hnN : 144 + needK ≤ need)
    (hconst : ConstBF env p L.constant.idx) (hcol : ColBF env p L.col.idx needC)
    (hprod : ProdSBF env p L.prod.idx needP) (hadd : FormAddGB.SpecGB env p L.add.idx needA)
    (hcnt : ∀ fl pre counter suffix, HoldsT env p L.counted.idx needK (CountedB.PreB env fl pre counter suffix)
      (fun regs m r' m' => CountedCapB.PostC env fl pre counter suffix regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + CountedB.cntBudget pre counter suffix regs m) OutT) :
    SpecIC env p i need := by
  intro fl flag addr c vals
  have hcnt' : HoldsT env p L.counted.idx needK
      (KPreB env fl [Model.constantRust LeanVM.Protocol.Verifier.gen, addr] (counter flag c) vals)
      (KPostBC env fl [Model.constantRust LeanVM.Protocol.Verifier.gen, addr] (counter flag c) vals) OutT := by
    unfold KPreB KPostBC; exact hcnt _ _ _ _
  have hadd' : ∀ lo, HoldsT env p L.add.idx needA
      (fun regs m => APre env regs m ∧
        Hide (∃ f os lo2 hi2, Extra env f os lo lo2 hi2 regs m ∧ Fits env (fun _ _ => asBudget f os) regs m))
      (fun regs m r' m' => APost env regs m r' m' ∧ Hide (∀ f os lo2 hi2, Extra env f os lo lo2 hi2 regs m →
        SelfV env lo (regs .x10) m' (Model.addRust f ⟨os⟩).terms ∧
          (env.next m').toNat ≤ (env.next m).toNat + asBudget f os)) FormAddT.OutT := hadd
  suffices h : HoldsT env p i need (MemoryIfB.PreBS env fl flag addr c vals) (PostIC env fl addr vals) OutT by
    rwa [MemoryIfB.preBS_eq] at h
  rv_autoT hp with [hL, hnK, hnC, hnP, hnA, hnN]
    using [hconst (Model.ofLimbsW (2#64, 0#64)), hcol, hprod, hadd' (env.next m), hcnt']
  all_goals
    have hPB : MemoryIfB.PreB env fl flag addr c vals regs m := by rw [← MemoryIfB.preBS_eq]; exact hpre_6
    have hP0 := hPB.1
    have hP := hP0.1
    have hfit := hPB.2
    obtain ⟨-, -, hfl, -, hc, -⟩ := hP0
    subst hfl hc
    have hfit' := hfit
    unfold Fits miBudget preBudget at hfit'
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
    have htl := hpre_8.top_le
    have hE := hpre_8.heapEnd_le
    have hna := hpre_8.nextAddr_ge
    have hfw := hP.2.2.2.2.1.1.1
    have hfa : (regs .x12).toNat % 8 = 0 := hP.2.2.2.2.1.1.2.1.2.1
    unfold InWin at hfw
    simp only [Layouts.Vec.byteSize] at hfw
    have x8 : (regs .x12 + 8#64).toNat = (regs .x12).toNat + 8 := toNat_add_ofNat (by omega)
    have x16 : (regs .x12 + 16#64).toNat = (regs .x12).toNat + 16 := toNat_add_ofNat (by omega)
  all_goals try (rw [inWindow_iff]; omega)
  all_goals try omega
  all_goals try (simp only [ColB.colBudget, ProdB.prodBudget, TermB.termBudget]; omega)
  all_goals
    obtain ⟨F2, S2, A1, B2⟩ := at2 hpre_8 hpre_7 hlim (saved_frame (ret := ret) (regs := regs) hpre_5 hlim)
      hret1_14 hret1_16 ⟨hret1_17, hret1_18⟩ rfl hret2_14 hret2_16 ⟨hret2_17, hret2_18⟩ rfl
    have X1 := ex1 hpre_8 hlim (saved_frame (ret := ret) (regs := regs) hpre_5 hlim) hret1_14 rfl
      ⟨hret1_19, hret1_20⟩ hret1_16 hret2_14 rfl hret2_16 ⟨hret2_19, hret2_20⟩
  · unfold APre; exact A1 _ rfl rfl rfl rfl rfl
  · refine hide_iff.2 ⟨_, _, _, _, X1 _ rfl rfl rfl, ?_⟩
    unfold Fits
    show (env.next m2).toNat + as1 (regs .x11).toNat (regs .x13).toNat ≤ env.heapEnd.toNat
    omega
  all_goals
    have W3 := (hide_iff.1 hret3_17) _ _ _ _ (X1 _ rfl rfl rfl)
    have N3 : (env.next m3).toNat ≤ (env.next m2).toNat +
        as1 (regs .x11).toNat (regs .x13).toNat := W3.2
  all_goals try (simp only [ProdB.prodBudget]; omega)
  all_goals
    obtain ⟨F4, S4, A2, B4⟩ := at4 hpre_8 hpre_7 hlim F2 S2 B2 hret3_14 hret3_16 rfl rfl rfl hret4_14 hret4_16
      ⟨hret4_17, hret4_18⟩ rfl
    have X2 := ex2 hpre_8 hlim F2 B2 hret3_14 hret3_16 rfl rfl rfl W3.1 hret4_14 rfl hret4_16 ⟨hret4_19, hret4_20⟩
  · unfold APre; exact A2 _ rfl rfl rfl rfl rfl
  · refine hide_iff.2 ⟨_, _, _, _, X2 _ rfl rfl rfl, ?_⟩
    unfold Fits
    show (env.next m4).toNat + as2 (regs .x11).toNat (regs .x13).toNat ≤ env.heapEnd.toNat
    omega
  all_goals
    have W5 := (hide_iff.1 hret5_17) _ _ _ _ (X2 _ rfl rfl rfl)
    have N5 : (env.next m5).toNat ≤ (env.next m4).toNat +
        as2 (regs .x11).toNat (regs .x13).toNat :=
      W5.2
  all_goals try (simp only [TermB.termBudget]; omega)
  all_goals
    obtain ⟨F6, S6, C6, G6⟩ := at6 hpre_8 hpre_7 hlim F4 S4 B4 hret5_14 hret5_16 rfl rfl rfl hret6_14 hret6_16
      ⟨hret6_17, hret6_18⟩ rfl
  · have K := kc (a := regs .x12) htl hlim W5.1 hret6_14 rfl
    have c6 : FormIn (env.next m5) (env.next m6) m6 (top + 18446744073709551520#64)
        (Model.constantRust LeanVM.Protocol.Verifier.gen) := by rw [← gen_eq]; exact hret6_16
    have nC : env.next (chain m6 top (regs .x12)) = env.next m6 := chain_get (by omega) (.inl (by omega))
    refine kPreB_of ?_ (mi_fits hP hpre_2 hlim (chain_frame F6 hlim) hfit ?_ ?_ ?_)
    rotate_left
    · show (env.next (chain m6 top (regs .x12))).toNat ≤ _
      rw [nC]; unfold preBudget; omega
    · simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]
    · simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]
    obtain ⟨-, hFl, -, hav, -, hvv⟩ := hPB.1
    unfold KPreF CountedF.PreF
    refine ⟨(cnt_pre hP hpre_2 hpre_8 hpre_7 hlim F6 C6 G6 ?_ ?_ ?_ ?_ ?_ ?_).1,
      kpre hP hFl hav hvv hpre_2 hpre_8 hlim F6 c6 K ?_ ?_ ?_ ?_ ?_⟩
    all_goals rfl
  all_goals
    obtain ⟨k7, F7, hPost⟩ := post hP hpre_2 hpre_8 hlim (chain_frame F6 hlim) hret7_14
      (MemoryF.kPostF_post (kPostB_F (kPostBC_B hret7_16))) rfl
    obtain ⟨s8, s16, s24, s32, s40, s48⟩ := saved_read hlim S6 k7
  · exact s8
  · refine ⟨⟨rfl, s16, s24, s32, s40, s48, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, F7, hret7_15, ⟨hPost _, ?_⟩,
      capSteps_keep hP.1 hpre_2 (by omega) (chain_frame F6 hlim) _ (kPostBC_caps hret7_16 rfl)⟩
    have h := MemoryF.kPostF_flushes (kPostB_F (kPostBC_B hret7_16)) rfl rfl
    unfold Model.FlushesRust.memoryIf
    exact h

/-- **`memory_if`'s heap use with its capacity steps**: `NEXT` at most `miBudget` higher (`HoldsT.within`). -/
theorem withinIC {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecIC env p i need)
    (hl : ∀ hE, SpecIC (env.lowerHeap hE) p i need) (fl : Flushes) (flag : Nat) (addr : Form) (c : Nat)
    (vals : List Form) :
    HoldsT env p i need (MemoryIfB.PreB env fl flag addr c vals)
      (fun regs m r' m' => PostIC env fl addr vals regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + miBudget flag addr c vals regs m)
      OutT :=
  HoldsT.within (Pre := fun e => MemoryIfB.PreB e fl flag addr c vals) (h fl flag addr c vals)
    (fun hE => hl hE fl flag addr c vals) fun _ _ _ _ _ h hE => MemoryIfB.preB_lower h hE

end Rv64mc.Proof.Layout.MemoryIfCapB

/-- info: 'Rv64mc.Proof.Layout.MemoryIfCapB.memoryIfC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.MemoryIfCapB.memoryIfC
