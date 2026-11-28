/-
  Rv64mc.Proof.Whir.DeriveConfigW

  `verifier::whir::derive_config(log_n, log_inv_rate)` computes `Model.deriveConfigRust` (`FnT`): from
  `DeriveConfigT.PreT`, it ends with `DeriveConfigT.PostT` and `DeriveConfig.Post` (the `Ok` with the ladder's rates and
  folds as fresh `Vec<usize>`s and the tabulated counts, or `Err` where `whir_queries` has none), writing at most the
  slot, or the run ends with `a0 = 2`; and so its windowed partial contract (`specW`, by `holds_abort_code`).
  `DeriveConfigT.total` re-run with both vectors' words carried (`DeriveConfigW.Cts`): the entry here (`total`, both
  `alloc`s, `folds = [6]`, `log_inv_rates = [r]`), the first pass (`DeriveConfigW.First`), the loop
  (`DeriveConfigW.Loop`), the count check and the `Ok` (`DeriveConfigW.Exit`).

  ## Main definitions

  * `FnT`, `specW`

  ## Main results

  * `total`, `ofT`
-/

import Rv64mc.Proof.Whir.DeriveConfigW.First
import Rv64mc.Proof.Whir.DeriveConfigW.Exit
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Whir.DeriveConfigW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.GrowOneT (GrowOneSpecT)
open Rv64mc.Proof.Whir.DeriveConfigT
open Rv64mc.Gen.Verifier.Whir.DeriveConfig (Link tmpl)

/-- **`derive_config`'s functional total contract**: `PreT` to `PostT ∧ DeriveConfig.Post`. -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostW env) (SretOut Layouts.ResultWhirConfig.byteSize) (Stop := AbortStop)

/-- **`derive_config`'s windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsW env p i need (PreT env) (PostW env) (SretOut Layouts.ResultWhirConfig.byteSize)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  h.holds_abort_code

/-- `whir_queries` returned no slice: it has none at this size and rate. -/
theorem queries_none {env : Env} {regs r : Reg → Word}
    (h : match Model.whirQueriesRust (regs .x11).toNat (regs .x12).toNat with
      | none => r .x10 = 0#64
      | some qs => WhirQueries.SliceRet env r qs) (h0 : r .x10 = 0#64) :
    Model.whirQueriesRust (regs .x11).toNat (regs .x12).toNat = none := by
  revert h
  cases Model.whirQueriesRust (regs .x11).toNat (regs .x12).toNat with
  | none => exact fun _ => rfl
  | some qs => exact fun h => absurd h0 h.1

/-- `RetInvW` from `RS`, the registers, the code and `PostW`. -/
theorem retInv_ofP {env : Env} {ret top : Word} {regs R : Reg → Word} {m M0 M : MachineState}
    (hR : RS env ret top regs m M0 M) (h2 : R .x2 = top + 18446744073709551424#64) (h27 : R .x27 = regs .x27)
    (hc : M.code = m.code) (hP : RS env ret top regs m M0 M → PostW env regs m R M) : RetInvW env ret top regs m R M :=
  ⟨h2, h27, hR.1, hc, hR.2.1, hR.2.2.1, hP hR⟩

/-- **The entry's contents**: `folds = [6]` at `fp`, `log_inv_rates = [x]` at `rp`, each of capacity `1`, `rp` past
    `fp`'s word. -/
theorem Cts.init {top fp rp x : Word} {M : MachineState} (e1 : M.getMem (top + 18446744073709551424#64) = 1#64)
    (e2 : M.getMem (top + 18446744073709551432#64) = fp)
    (e4 : M.getMem (top + 18446744073709551456#64) = rp) (hf : M.getMem fp = 6#64) (hr : M.getMem rp = x)
    (hap : fp.toNat + 8 ≤ rp.toNat) (hrn : rp.toNat + 8 < 2 ^ 64) : Cts top [6#64] [x] M := by
  have w1 : ∀ (a v : Word), M.getMem a = v → a.toNat + 8 < 2 ^ 64 → WordsAt M a [v] := fun a v h ha =>
    ⟨by simpa using ha, fun k hk => by
      obtain rfl : k = 0 := by simpa using hk
      simpa using h⟩
  refine ⟨by rw [e2]; exact w1 _ _ hf (by omega), by rw [e4]; exact w1 _ _ hr hrn, .inl ?_⟩
  rw [e1, e2, e4]; simpa using hap

set_option rv_sym.heap true in
/-- **`derive_config` computes `Model.deriveConfigRust`**, with 192 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needQ needA needG needP : Nat} (hnQ : 192 + needQ ≤ need) (hnA : 192 + needA ≤ need)
    (hnG : 192 + needG ≤ need) (hnP : 192 + needP ≤ need)
    (hwq : WhirQueriesT.specT env p L.whirQueries.idx needQ)
    (hac : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hgo : GrowOneSpecT env 8 8 p L.growOne.idx needG)
    (hpn : Aborts env p L.panicNounwindFmt.idx needP) : FnT env p i need := by
  have hac' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hac.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp stop [111, 212, 268] with [hL, (by omega : env.stackLimit.toNat + 192 ≤ top.toNat)]
    using [hwq, hac', hpn]
  all_goals
    have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
    have hoS : env.Owned m top (regs .x10) 64 := ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩
    have hwS : InWin env (regs .x10) 64 := hpre_8
    have hRet := ret_okW env p i L hp hk hpre_3 (by omega) hpre_10 hpre_11
  -- `Err(WhirShape)`: `whir_queries` has no slice, nor `Model.deriveConfigRust` an answer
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
    refine hRet _ _ (retInv_ofP ((hRS.sret hlim hpre_5 hwS hoS ⟨Nat.le_refl _, by omega⟩).sret hlim hpre_5 hwS
      hoS ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩) (by rv_closeT)
      (by rv_closeT) (by simp only [MachineState.code_setMem]; rv_closeT) fun _ => ⟨fun h => absurd ?_ h, ?_⟩)
    · exact htag _
    · simp only [DeriveConfig.Post, Model.deriveConfigRust, hq, Option.bind_eq_bind, Option.bind_none,
        DeriveConfig.ConfigResultAt, Layouts.ResultWhirConfig.tagOffset, Layouts.ResultWhirConfig.Err.tag,
        BitVec.add_zero]
      exact htag _
  all_goals
    have hQ := queriesOk_of hret1_16 hc_1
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
        rw [rv, ratesOf, show ((regs .x11).toNat - 12) / 4 + 2 = ((regs .x11).toNat - 12) / 4 + 1 + 1 from rfl,
          List.range_succ_eq_map]
        simp
      rw [ef, er]
      exact Cts.init (fp := r2 .x10) (rp := r4 .x10) (by rv_closeT) (by rv_closeT) (by rv_closeT) (by rv_closeT)
        (by rv_closeT) hap (by omega)

end Rv64mc.Proof.Whir.DeriveConfigW

/-- info: 'Rv64mc.Proof.Whir.DeriveConfigW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.DeriveConfigW.total
