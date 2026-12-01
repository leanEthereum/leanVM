/-
  Rv64mc.Proof.Whir.DeriveConfigPE

  `verifier::whir::derive_config` (function 75) against its functional total contract with the error's payload
  (`FnE`): `DeriveConfigW.PostW`, and the slot's `Err` payload (`slot + 8`) not `Result<(), VerifierError>`'s `Ok`
  niche (`ErrPay.NotOk`), so that `verify_whir`, passing it on, returns an `Err`; and so its windowed partial contract
  (`specWE`, by `holds_abort_code`). The `Err(WhirShape)` exit stores the constant `16`; the `Err(QueryCountLadder)`
  exit (`17`) is unreachable (`DeriveConfigW.exitW`); on `Ok` the slot's first word is a capacity, never the niche
  (`notOk_of_some`). The proof is `DeriveConfigW.total`'s, its parts reused, with the epilogue (`ret_okE`) and the
  `WhirShape` exit re-proved.

  ## Main definitions

  * `PostE`, `RetInvE`, `FnE`, `specWE`

  ## Main results

  * `cfg_none`, `notOk_of_some`, `ret_okE`, `totalE`, `ofE`
-/

import Rv64mc.Proof.Whir.DeriveConfigW
import Rv64mc.Spec.Runtime.ErrPay

namespace Rv64mc.Proof.Whir.DeriveConfigPE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.GrowOneT (GrowOneSpecT)
open Rv64mc.Proof.Whir.DeriveConfigT Rv64mc.Proof.Whir.DeriveConfigW
open Rv64mc.Gen.Verifier.Whir.DeriveConfig (Link tmpl)

/-- `DeriveConfigW.PostW`, and the slot's `Err` payload not `Ok`'s niche. -/
def PostE (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostW env regs m r' m' ∧ ErrPay.NotOk m' (regs .x10)

/-- At the epilogue: `RetInvW` and the payload. -/
def RetInvE (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  RetInvW env ret top regs m R M ∧ ErrPay.NotOk M (regs .x10)

/-- **`derive_config`'s functional total contract with the error's payload.** -/
def FnE (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostE env) (SretOut Layouts.ResultWhirConfig.byteSize) (Stop := AbortStop)

/-- **`derive_config`'s windowed partial contract with the error's payload.** -/
def specWE (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsW env p i need (PreT env) (PostE env) (SretOut Layouts.ResultWhirConfig.byteSize)

theorem ofE {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnE env p i need) : specWE env p i need :=
  h.holds_abort_code

/-- An `Ok` configuration's first word is a capacity, never the `Err` niche. -/
theorem cfg_none {env : Env} {M m1 : MachineState} {a : Word} {o : Option Model.WhirConfigRust}
    (hP : DeriveConfig.ConfigResultAt env M m1 a o) (h : m1.getMem a = 18446744073709551615#64) : o = none := by
  rcases o with _ | c
  · rfl
  · obtain ⟨⟨ptr, cap, hV, -⟩, -⟩ := hP
    have hc := hV.cap_eq
    have hl := hV.cap_lt
    simp only [vecCap, Layouts.ResultWhirConfig.Ok.f0, Layouts.WhirConfig.log_inv_rates, Layouts.Vec.cap,
      BitVec.add_zero] at hc
    rw [h] at hc
    have := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_ofNat] at this
    omega

/-- Where `Model.deriveConfigRust` has an answer, `PostW` gives the payload's fact: the slot is no `Err`. -/
theorem notOk_of_some {env : Env} {regs r' : Reg → Word} {m m' : MachineState} {c : Model.WhirConfigRust}
    (hdc : Model.deriveConfigRust (regs .x11).toNat (regs .x12).toNat = some c) (h : PostW env regs m r' m') :
    ErrPay.NotOk m' (regs .x10) := fun ht => by
  have := cfg_none h.2 ht
  rw [hdc] at this
  cases this

set_option rv_sym.heap true in
/-- **The epilogue** with the payload: the saved registers restored, the return. -/
theorem ret_okE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostE env) (SretOut Layouts.ResultWhirConfig.byteSize) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 192 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) :
    ∀ R M, RetInvE env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 268, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  rv_introT hinv
  rv_symT hp with [(by omega : env.stackLimit.toNat + 192 ≤ top.toNat)]
  simp only [Layouts.ResultWhirConfig.tagOffset, Layouts.ResultWhirConfig.Ok.f0, BitVec.add_zero] at hinv_19 ⊢
  exact hinv_19

set_option rv_sym.heap true in
/-- **`derive_config` computes `Model.deriveConfigRust`, with the error's payload**: `DeriveConfigW.total` with
    `ret_okE` at the epilogue. -/
theorem totalE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needQ needA needG needP : Nat} (hnQ : 192 + needQ ≤ need) (hnA : 192 + needA ≤ need)
    (hnG : 192 + needG ≤ need) (hnP : 192 + needP ≤ need)
    (hwq : WhirQueriesT.specT env p L.whirQueries.idx needQ)
    (hac : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hgo : GrowOneSpecT env 8 8 p L.growOne.idx needG)
    (hpn : Aborts env p L.panicNounwindFmt.idx needP) : FnE env p i need := by
  have hac' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hac.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp stop [111, 212, 268] with [hL, (by omega : env.stackLimit.toNat + 192 ≤ top.toNat)]
    using [hwq, hac', hpn]
  all_goals
    have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
    have hoS : env.Owned m top (regs .x10) 64 := ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩
    have hwS : InWin env (regs .x10) 64 := hpre_8
    have hRetE := ret_okE env p i L hp hk hpre_3 (by omega) hpre_10 hpre_11
  -- `Err(WhirShape)`: `whir_queries` has no slice, nor `Model.deriveConfigRust` an answer; the payload `16`
  · have hF1 : env.Frame top Tactic.F m m1 := by rv_closeT
    have hS1 : Saved ret top regs m1 := ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT,
      by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩
    have hRS : RS env ret top regs m m1 m1 := ⟨frame_sret hF1, hret1_15, hS1, rfl⟩
    have hlt := hwS.lt
    have hq := queries_none hret1_16 hc
    have htag : ∀ M : MachineState, ((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64)
        16#64).getMem (regs .x10) = 18446744073709551615#64 := fun M => by
      rw [MachineState.getMem_setMem_ne (fun he => by
        have := congrArg BitVec.toNat he; rw [toNat_add_ofNat (by omega)] at this; omega),
        MachineState.getMem_setMem_eq]
    refine hRetE _ _ ⟨retInv_ofP ((hRS.sret hlim hpre_5 hwS hoS ⟨Nat.le_refl _, by omega⟩).sret hlim hpre_5 hwS
      hoS ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩) (by rv_closeT)
      (by rv_closeT) (by simp only [MachineState.code_setMem]; rv_closeT) fun _ => ⟨fun h => absurd ?_ h, ?_⟩,
      fun _ => ?_⟩
    · exact htag _
    · simp only [DeriveConfig.Post, Model.deriveConfigRust, hq, Option.bind_eq_bind, Option.bind_none,
        DeriveConfig.ConfigResultAt, Layouts.ResultWhirConfig.tagOffset, Layouts.ResultWhirConfig.Err.tag,
        BitVec.add_zero]
      exact htag _
    · rw [MachineState.getMem_setMem_eq]; decide
  all_goals
    have hQ := queriesOk_of hret1_16 hc_1
    have hRet : ∀ R M, RetInvW env ret top regs m R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 268, ret, top⟩ :: rest, R, M⟩ := by
      obtain ⟨qs, hqs, -, -⟩ := hQ
      exact fun R M h => hRetE R M ⟨h, notOk_of_some (of_queries hqs).1 h.2.2.2.2.2.2⟩
    have hadm := adm hQ
    have hX := fun n => exitW env p i L hp hpre_3 (by omega) hpre_5 hpre_10 hpre_11 hwS hpre_9 hoS hRet
      (qp := r1 .x10) (ql := r1 .x11) (n := n)
    have hge := hpre_11.next_ge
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
  -- no ladder: unreachable, the size is admissible
  · have e : (regs .x11 + 18446744073709551604#64).toNat = (regs .x11).toNat - 12 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have := BitVec.lt_def.1 hc
    rw [e] at this
    simp only [BitVec.toNat_ofNat] at this
    omega
  -- the first pass: `log_inv_rates` full, its `grow_one`
  · have hLoop := loopW env p i L hp hL hnG hgo hstop hpre_3 hpre_10 hpre_11 (qp := r1 .x10) (ql := r1 .x11)
      (c := (regs .x11 + 18446744073709551604#64) >>> 2) hX
    have hE3 := e3_okW env p i L hp hpre_3 (by omega) hpre_10 hpre_11 hLoop
    have hE2 := e2_okW env p i L hp hL hnG hgo hstop hpre_3 hpre_10 hpre_11 hE3
    refine g0_okW env p i L hp hL hnG hgo hstop hpre_3 hpre_10 hpre_11 hE2 _ _
      ⟨⟨⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩, by rv_closeT, by rv_closeT,
        by rv_closeT, by rv_closeT,
      ⟨by rv_closeT, by rv_closeT, by rv_closeT, ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT,
        by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩⟩,
      ⟨hd_of (by rv_closeT) (by rv_closeT) (by rv_closeT) ?_ ?_ ?_ hge,
        hd_of (by rv_closeT) (by rv_closeT) (by rv_closeT) ?_ ?_ ?_ hge⟩, hQ⟩, ?_, ?_⟩
    all_goals (try rw [nc])
    all_goals try omega
    · simp only [Tactic.rf]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    · have hap : (r2 .x10).toNat + 8 ≤ (r4 .x10).toNat := by
        have := hret4_16
        omega
      have ef : fv (regs .x11).toNat 1 = [6#64] := by simp [fv, foldsOf]
      have er : rv (regs .x11).toNat (regs .x12).toNat 1 = [regs .x12] := by
        rw [DeriveConfigW.rv, ratesOf,
          show ((regs .x11).toNat - 12) / 4 + 2 = ((regs .x11).toNat - 12) / 4 + 1 + 1 from rfl, List.range_succ_eq_map]
        simp
      rw [ef, er]
      exact Cts.init (fp := r2 .x10) (rp := r4 .x10) (by rv_closeT) (by rv_closeT) (by rv_closeT) (by rv_closeT)
        (by rv_closeT) hap (by omega)

end Rv64mc.Proof.Whir.DeriveConfigPE

/-- info: 'Rv64mc.Proof.Whir.DeriveConfigPE.totalE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.DeriveConfigPE.totalE
