/-
  Rv64mc.Proof.Whir.DeriveConfigB

  `verifier::whir::derive_config(log_n, log_inv_rate)` never aborts where the heap at entry holds `dcBudget`
  (`specB`): `DeriveConfigT`'s contract with no stopping set under `PreB`. `whir_queries` answering bounds the
  size (`16 ≤ log_n ≤ 30`, `DeriveConfigW.adm`), so the ladder has at most four passes after the first and each
  vector at most six elements; both blocks of one element take `15` bytes each and every `grow_one` of a full vector of
  length `n` its `24 n + 79` (`DeriveConfigB.Parts`). The allocation's null check (`panic_nounwind_fmt`) is closed by
  `alloc`'s block at or above `NEXT`.

  ## Main definitions

  * `PreB`, `specB`, `SpecBF`

  ## Main results

  * `c_le`, `total`, `preB_lower`, `within`, `combine`, `withinF`

  `SpecBF` adds `Model.deriveConfigRust`'s answer (`DeriveConfigW.PostW`) from the functional total contract at a
  heap end `e₀` at most `HEAP_END` (`HoldsT.of_holds_lower`); its shape (`DeriveConfigW.shape`, `last_fold_le`:
  `2 ≤ mu ≤ 5` at the last level, the last fold `4 ≤ 2 ^ mu`, at most six levels) is a fact of the Model.
-/

import Rv64mc.Proof.Whir.DeriveConfigB.Parts
import Rv64mc.Proof.Whir.DeriveConfigW.Cts
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Runtime.WinB
import Rv64mc.Proof.Runtime.RaiseB
import Rv64mc.Proof.Whir.DeriveConfigW

namespace Rv64mc.Proof.Whir.DeriveConfigB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Whir.DeriveConfigT
open Rv64mc.Gen.Verifier.Whir.DeriveConfig (Link tmpl)

/-- The precondition with no abort: `PreT`, and the heap at entry holding `dcBudget`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env (fun _ _ => dcBudget) regs m

/-- **`derive_config` with no abort.** -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) (SretOut Layouts.ResultWhirConfig.byteSize)

/-- **The passes after the first are at most four**: `whir_queries` answered, so `16 ≤ log_n ≤ 30`. -/
theorem c_le {env : Env} {regs : Reg → Word} {qp ql : Word}
    (hQ : QueriesOk env (regs .x11).toNat (regs .x12).toNat qp ql) :
    ((regs .x11 + 18446744073709551604#64) >>> 2).toNat ≤ 4 := by
  obtain ⟨h1, h2, -⟩ := DeriveConfigW.adm hQ
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

set_option rv_sym.heap true in
/-- **`derive_config` never aborts where the heap holds `dcBudget`**, with 192 bytes of stack beyond its
    callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needQ needA needG needP : Nat} (hnQ : 192 + needQ ≤ need) (hnA : 192 + needA ≤ need)
    (hnG : 192 + needG ≤ need) (hnP : 192 + needP ≤ need)
    (hwq : HoldsT env p L.whirQueries.idx needQ (fun _ _ => True)
      (fun regs m r' m' => WhirQueries.Post env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hac : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hgo : GrowB env p L.growOne.idx needG)
    (hpn : Aborts env p L.panicNounwindFmt.idx needP) : specB env p i need := by
  rv_autoT hp stop [111, 212, 268] with [hL, (by omega : env.stackLimit.toNat + 192 ≤ top.toNat)]
    using [hwq, hac, hpn]
  all_goals
    have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
    have hoS : env.Owned m top (regs .x10) 64 := ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩
    have hwS : InWin env (regs .x10) 64 := hpre_8
    have hRet := ret_ok env p i L hp hk hpre_3 (by omega) hpre_11 hpre_12
    have hfit : (env.next m).toNat + dcBudget ≤ env.heapEnd.toNat := hpre_10
  -- `Err(WhirShape)`
  · have hF1 : env.Frame top Tactic.F m m1 := by rv_closeT
    have hS1 : Saved ret top regs m1 := ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT,
      by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩
    have hRS : RS env ret top regs m m1 m1 := ⟨frame_sret hF1, hret1_15, hS1, rfl⟩
    have hlt := hwS.lt
    refine hRet _ _ (retInv_of ((hRS.sret hlim hpre_5 hwS hoS ⟨Nat.le_refl _, by omega⟩).sret hlim hpre_5 hwS
      hoS ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩) (by rv_closeT)
      (by rv_closeT) (by simp only [MachineState.code_setMem]; rv_closeT) fun _ h => absurd ?_ h)
    rw [MachineState.getMem_setMem_ne (fun he => by
      have := congrArg BitVec.toNat he; rw [toNat_add_ofNat (by omega)] at this; omega),
      MachineState.getMem_setMem_eq]
  -- the two blocks of one element fit
  · unfold allocBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, show (8#64 : Word).toNat = 8 from rfl]
    unfold dcBudget at hfit
    omega
  · unfold allocBudget at hret2_19 ⊢
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, show (8#64 : Word).toNat = 8 from rfl]
      at hret2_19 ⊢
    unfold dcBudget at hfit
    omega
  all_goals
    have hQ := queriesOk_of hret1_16 hc_1
    have hX := fun n => exit env p i L hp hpre_3 (by omega) hpre_5 hpre_11 hpre_12 hwS hpre_9 hoS hRet
      (qp := r1 .x10) (ql := r1 .x11) (n := n)
    have hge := hpre_12.next_ge
    have h2b : (r2 .x10).toNat + 8 ≤ env.heapEnd.toNat := by
      have := hret2_14.2.1; have := hret2_18; simp only [show (8#64 : Word).toNat = 8 from rfl] at this; omega
    have h4b : (r4 .x10).toNat + 8 ≤ env.heapEnd.toNat := by
      have := hret4_14.2.1; have := hret4_18; simp only [show (8#64 : Word).toNat = 8 from rfl] at this; omega
    have n1 : (env.next m).toNat ≤ (env.next m1).toNat := by
      have := hret1_14.1
      simp (disch := (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) only [Env.next_setMem_stack] at this
      exact this
    have n2 := hret2_14.1
    have n4 : (env.next m2).toNat ≤ (env.next m4).toNat := by
      have := hret4_14.1
      simp (disch := (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) only [Env.next_setMem_stack] at this
      rwa [Tactic.next_setMem (fun e => by have := env.layout; rw [e] at h2b; omega)] at this
    have e2 := hret2_18
    have e4 := hret4_18
    simp only [show (8#64 : Word).toNat = 8 from rfl] at e2 e4
    have nc : ∀ v1 v2 v3 v4 : Word, env.next ((((m4.setMem (r4 .x10) v1).setMem (top + 18446744073709551448#64)
        v2).setMem (top + 18446744073709551456#64) v3).setMem (top + 18446744073709551464#64) v4) = env.next m4 :=
      fun v1 v2 v3 v4 => by
        simp (disch := (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) only [Env.next_setMem_stack]
        exact Tactic.next_setMem (fun e => by have := env.layout; rw [e] at h4b; omega)
  -- no ladder: both of length `1`
  · refine hX 1 _ _ ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT,
      ⟨by rv_closeT, by rv_closeT, by rv_closeT, ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT,
        by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT,
        by rv_closeT⟩⟩,
      ⟨hd_of (by rv_closeT) (by rv_closeT) (by rv_closeT) ?_ ?_ ?_ hge,
        hd_of (by rv_closeT) (by rv_closeT) (by rv_closeT) ?_ ?_ ?_ hge⟩, hQ⟩
    all_goals (try rw [nc])
    all_goals omega
  -- the first pass: `log_inv_rates` full, its `grow_one`
  · have hc4 := c_le hQ
    have hLoop := loopB env p i L hp hL hnG hgo hpre_3 hpre_11 hpre_12 hfit hc4 (qp := r1 .x10) (ql := r1 .x11) hX
    have hE3 := e3_okB env p i L hp hpre_3 (by omega) hpre_11 hpre_12 (hX 2) hLoop
    have hE2 := e2_okB env p i L hp hL hnG hgo hpre_3 hpre_11 hpre_12 hfit hE3
    unfold allocBudget at hret2_19 hret4_19
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, show (8#64 : Word).toNat = 8 from rfl]
      at hret2_19 hret4_19
    refine g0_okB env p i L hp hL hnG hgo hpre_3 hpre_11 hpre_12 hfit hE2 _ _
      ⟨⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩, by rv_closeT, by rv_closeT,
        by rv_closeT, by rv_closeT,
      ⟨by rv_closeT, by rv_closeT, by rv_closeT, ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT,
        by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT,
        by rv_closeT⟩⟩,
      ⟨hd_of (by rv_closeT) (by rv_closeT) (by rv_closeT) ?_ ?_ ?_ hge,
        hd_of (by rv_closeT) (by rv_closeT) (by rv_closeT) ?_ ?_ ?_ hge⟩, hQ⟩ (by rv_closeT) ?_
    all_goals (try rw [nc])
    all_goals try omega
    unfold Nx bL; rw [nc]; omega

/-- `PreB` at the heap end `hE = NEXT + dcBudget`: the slot `Owned` (below `NEXT` or above the stack pointer), so
    `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m) (hle : (env.next m).toNat + dcBudget = hE.toNat) :
    PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨ho, hw, ha⟩, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by
    have : (env.next m).toNat + dcBudget ≤ env.heapEnd.toNat := hf
    omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨ho, Runtime.WinB.InWin.lower hw ?_ hn hge, ha⟩, ?_⟩
  · rcases ho.1 with h1 | h1
    · exact .inl h1
    · rw [ht] at h1
      exact .inr (show env.stackLimit.toNat ≤ (regs .x10).toNat by omega)
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **`derive_config`'s heap use**: `NEXT` at most `dcBudget` higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + dcBudget)
      (SretOut Layouts.ResultWhirConfig.byteSize) :=
  HoldsT.within (Pre := PreB) (B := fun _ _ => dcBudget) h hl fun _ _ _ _ _ h hE => preB_lower h hE

/-- **`derive_config` with no abort, writing `Model.deriveConfigRust`'s answer.** -/
def SpecBF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (DeriveConfigW.PostW env) (SretOut Layouts.ResultWhirConfig.byteSize)

/-- **The combination**: the no-abort contract at `e₀.lowerHeap h`, the functional total one at `e₀`. -/
theorem combine {e₀ : Env} {h : Word} {p : Lprog (Op Reg) Reg} {i need : Nat} (hb : specB (e₀.lowerHeap h) p i need)
    (hf : DeriveConfigW.FnT e₀ p i need) (he : e₀.heapEnd.toNat ≤ 0x78000000) :
    SpecBF (e₀.lowerHeap h) p i need :=
  Isa.TContract.mono (hb.of_holds_lower hf.holds_abort fun _ _ ⟨⟨ho, hw, ha⟩, _⟩ hW =>
      ⟨⟨ho, Runtime.MemsetT.InWin.raise hw, ha⟩, hW.raise he⟩)
    (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hq, ⟨_, hp⟩⟩, hc⟩ => ⟨⟨ha, hf, hs, ⟨hq, hp⟩⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-- **Its heap use**: `NEXT` at most `dcBudget` higher. -/
theorem withinF {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecBF env p i need)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => DeriveConfigW.PostW env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + dcBudget)
      (SretOut Layouts.ResultWhirConfig.byteSize) :=
  HoldsT.within (Pre := PreB) (B := fun _ _ => dcBudget) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Whir.DeriveConfigB

/-- info: 'Rv64mc.Proof.Whir.DeriveConfigB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.DeriveConfigB.total

/-- info: 'Rv64mc.Proof.Whir.DeriveConfigB.combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.DeriveConfigB.combine
