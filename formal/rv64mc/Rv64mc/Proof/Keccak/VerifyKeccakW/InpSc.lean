/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.InpSc

  `verify_keccak`'s inputs' `sumcheck` with values (label 441 to 480), `VerifyKeccakT.i441` re-run:
  `sumcheck(claim.value, 3, &[None; 4])` through `SumcheckW.FnT` (`scK`), its `Err` into the result where the run
  fails (label 470), and the segment count the code computes from the depth into `a6` (labels 456 to 469, 475 to
  479, 592 to 606): the state `J480W` at the inputs' `open`, with the rest `afterSc`.

  ## Main definitions

  * `J480W`

  ## Main results

  * `hT_of`, `sc_len`, `sc_none`, `sc_ok`, `ltw`, `lew`, `eqw`, `new`, `seg_dispatch`, `i441W`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.InpVals

namespace Rv64mc.Proof.Keccak.VerifyKeccakW.Inp

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- **At the inputs' `open`** (label 480): `J480`, the claim at `sp + 0xf0`, the committed outputs, the inputs'
    `low` (`s10`, `s5`), the `sumcheck`'s value in `a7`, `t3`, the segment count in `a6`, `log_steps` and `depth` in
    `s3`, `s4`, and what is left `afterSc`. -/
def J480W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  J480 env ret top regs m R M ∧ ∃ (claim : KeccakClaim) (outputs : Option (List E × E)) (low : List E) (v : E)
    (tk : Model.TState),
    Rest env M regs t inst output (afterSc (shOf regs) claim outputs low v) tk ∧
    ClaimAt env M (top + 18446744073709549312#64) claim ∧ OutsAt env top outputs R M ∧
    SlW env M (R .x26) (R .x21) low ∧ R .x17 = (Model.limbs v).1 ∧ R .x28 = (Model.limbs v).2 ∧
    R .x16 = BitVec.ofNat 64 (shOf regs).segments ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧ low ≠ []

/-- The transcript in a caller's frame. -/
theorem hT_of {env : Env} {top : Word} {regs : Reg → Word} {m : MachineState} {t : Model.TState}
    {inst output : List E} (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2 : regs .x2 = top) :
    top.toNat ≤ (regs .x11).toNat :=
  h2 ▸ hP.2.1.1.1

/-- `sumcheck`'s point over four equalities has four coordinates. -/
theorem sc_len {v : E} {tk t' : Model.TState} {pt : List E} {c : E}
    (hr : (Model.TM.sumcheck v 3 (List.replicate 4 none)).run tk = some ((pt, c), t')) : pt ≠ [] := by
  have := VerifyLayerW.sumcheck_length _ _ _ _ _ _ hr
  simp only [List.length_replicate] at this
  exact List.ne_nil_of_length_pos (by omega)

/-- **The `sumcheck`'s `Err`**: its niche in the slot's first word, the run fails. -/
theorem sc_none {env : Env} {top : Word} {regs : Reg → Word} {M m1 : MachineState} {t tk : Model.TState}
    {inst output : List E} {claim : KeccakClaim} {outs : Option (List E × E)}
    (hval : match (Model.TM.sumcheck claim.value 3 (List.replicate 4 none)).run tk with
      | some ((pt, c), t') => Spec.Multilinear.FreshVecE env M m1 (top + 18446744073709550448#64) pt ∧
          EAt m1 (top + 18446744073709550472#64) (Model.limbs c) ∧ TranscriptAt env m1 (regs .x11) t'
      | none => m1.getMem (top + 18446744073709550448#64) = 18446744073709551615#64)
    (hc : m1.getMem (top + 18446744073709550448#64) = 18446744073709551615#64)
    (hrun : (Model.verifyKeccakRust (shOf regs) inst output).run t = (inputsOf (shOf regs) claim outs).run tk) :
    (Model.verifyKeccakRust (shOf regs) inst output).run t = none := by
  rw [hrun, inputsOf_sc]
  rcases hr : (Model.TM.sumcheck claim.value 3 (List.replicate 4 none)).run tk with _ | ⟨⟨pt, c⟩, t'⟩
  · exact run_bind_none hr
  · rw [hr] at hval
    exact absurd hc (muW_ne (fresh_muW hval.1 (sc_len hr)))

/-- **The `sumcheck`'s `Ok`**: the point a slice from the slot's words, the value at `sp + 0x578`, the rest
    `afterSc`. -/
theorem sc_ok {env : Env} {top : Word} {regs : Reg → Word} {M m1 : MachineState} {t tk : Model.TState}
    {inst output : List E} {claim : KeccakClaim} {outs : Option (List E × E)}
    (hval : match (Model.TM.sumcheck claim.value 3 (List.replicate 4 none)).run tk with
      | some ((pt, c), t') => Spec.Multilinear.FreshVecE env M m1 (top + 18446744073709550448#64) pt ∧
          EAt m1 (top + 18446744073709550472#64) (Model.limbs c) ∧ TranscriptAt env m1 (regs .x11) t'
      | none => m1.getMem (top + 18446744073709550448#64) = 18446744073709551615#64)
    (hc : ¬ m1.getMem (top + 18446744073709550448#64) = 18446744073709551615#64)
    (hrun : (Model.verifyKeccakRust (shOf regs) inst output).run t = (inputsOf (shOf regs) claim outs).run tk) :
    ∃ (low : List E) (v : E) (t1 : Model.TState),
      Rest env m1 regs t inst output (afterSc (shOf regs) claim outs low v) t1 ∧
      SlW env m1 (m1.getMem (top + 18446744073709550456#64)) (m1.getMem (top + 18446744073709550464#64)) low ∧
      m1.getMem (top + 18446744073709550472#64) = (Model.limbs v).1 ∧
      m1.getMem (top + 18446744073709550480#64) = (Model.limbs v).2 ∧ low ≠ [] := by
  rcases hr : (Model.TM.sumcheck claim.value 3 (List.replicate 4 none)).run tk with _ | ⟨⟨pt, c⟩, t'⟩ <;>
    rw [hr] at hval
  · exact absurd hval hc
  · obtain ⟨hf, he, hT1⟩ := hval
    have hs := slW_of_muW (fresh_muW hf (sc_len hr))
    have hw := eAt_words he
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs hw
    refine ⟨pt, c, t', ⟨hrun.trans ?_, hT1⟩, hs, hw.1, hw.2, sc_len hr⟩
    rw [inputsOf_sc]
    exact run_bind_some hr

/-- A comparison with a literal, as numbers. -/
theorem ltw {a : ℕ} {d : Word} (h : BitVec.ofNat 64 a < d) (ha : a < 2 ^ 64) : a < d.toNat := by
  have := BitVec.lt_def.1 h; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at this

theorem lew {a : ℕ} {d : Word} (h : d ≤ BitVec.ofNat 64 a) (ha : a < 2 ^ 64) : d.toNat ≤ a := by
  have := BitVec.le_def.1 h; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at this

theorem eqw {a : ℕ} {d : Word} (h : d = BitVec.ofNat 64 a) (ha : a < 2 ^ 64) : d.toNat = a := by
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

theorem new {a : ℕ} {d : Word} (h : ¬ d = BitVec.ofNat 64 a) (ha : a < 2 ^ 64) : d.toNat ≠ a := fun he =>
  h (BitVec.eq_of_toNat_eq (by rw [he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]))

/-- **The segment count the code puts in `a6`**, for a depth between `lo` and `hi`. -/
theorem seg_dispatch {d : Word} (l : ℕ) (hd : d.toNat ≤ 12) {k : ℕ} (lo hi : ℕ) (h1 : lo ≤ d.toNat)
    (h2 : d.toNat ≤ hi) (htab : ∀ x < 13, lo ≤ x → x ≤ hi → segmentsT.getD x 0 = k) :
    BitVec.ofNat 64 k = BitVec.ofNat 64 (Model.KeccakShape.segments ⟨l, d.toNat⟩) := by
  rw [segments_table l d.toNat (by omega), htab _ (by omega) h1 h2]

set_option rv_sym.heap true in
/-- **The inputs' `sumcheck` with values** (label 441 to 480), or its `Err` where the run fails. -/
theorem i441W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 2544 + needC ≤ need)
    (hsc : Transcript.SumcheckW.FnT env p L.sumcheck.idx needC)
    (hsf : inWindow (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo) (24 * 4) = true ∧
      (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo).toNat % 8 = 0)
    (hzS : InStatic env (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo) (Layouts.OptionE.byteSize * 4) ∧
      ∀ M, env.Static M → Sumcheck.OptionsAt M (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo) (List.replicate 4 none))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2 : regs .x2 = top)
    (hfin : ∀ R M, FInvW env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hk : ∀ R M, J480W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 960, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I441W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 882, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2', h19, h20, h27, h4, hF, hC2, h23, h22, h8, hB⟩, claim, outs, tk, ⟨hrun, hTk⟩, hCA, hOut⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hT := hT_of hP h2
  have hd12 : (regs .x13).toNat ≤ 12 := hP.2.2.2.2.2.2.2
  have hsc' := scK (ret := ret) hsc hC.tO hlim hW.top_le h16 hT hzS tk claim.value
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x27 = regs .x11 ∧ R .x20 = regs .x13 := ⟨h2', h27, h20⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hK : (F2 top regs M ∧ VerifyLayerT.ClaimT env M (top + 18446744073709549312#64) ∧
      R .x23 = M.getMem (top + 18446744073709549320#64) ∧ R .x22 = M.getMem (top + 18446744073709549328#64)) ∧
      (R .x8 = 18446744073709551615#64 ∨
        VecOk env M (R .x8) (M.getMem (top + 18446744073709549408#64)) (M.getMem (top + 18446744073709549416#64))) :=
    ⟨⟨hF, hC2, h23, h22⟩, h8⟩
  have hv0 := eAt_words hCA.2.2.2
  simp only [Layouts.KeccakClaim.value, BitVec.add_assoc, BitVec.reduceAdd] at hv0
  have hX := PLift.up (And.intro hB (And.intro hK (And.intro hsf (And.intro hTk (And.intro hCA (And.intro hOut
    hrun))))))
  clear hB h2' h27 hC2 hF h23 h22 h8 hsf hK hTk hCA hOut hrun
  rv_introT hR
  rv_symT hp stop [960, 130] with [hL, hlim, h16] using [hsc']
  · unfold ScK ScPre
    exact ⟨⟨rfl, rfl, rfl, .inr hX.down.2.2.1, hX.down.1⟩, hX.down.2.2.2.1, hv0.1, hv0.2, rfl, rfl, rfl⟩
  all_goals unfold ScKQ at hret1_16
  all_goals obtain ⟨hpost, hh1, hval⟩ := hret1_16
  all_goals unfold ScPost at hpost
  all_goals obtain ⟨b1, k1, hv⟩ := hpost
  all_goals have hK1 := i441_fk k1 hret1_14.1 hlim (by decide) hX.down.2.1
  all_goals have hA1 : MachineState.getMem m1 (top + 18446744073709549136#64) = regs .x10 := hK1.1.1.1
  iterate 6 (rw [hA1]; first
          | exact (res_dw0 hC hW).1 | exact (res_dw0 hC hW).2
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).1
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).2
          | exact (res_dw hC hW (k := 16) (by decide) (by decide)).1
          | exact (res_dw hC hW (k := 16) (by decide) (by decide)).2)
  · exact hfin _ _ (finErr3 hA1 b1 hC hlim rfl (sc_none hval hc hX.down.2.2.2.2.2.2) _ _)
  all_goals
    obtain ⟨low, v, t1, hR1, hS, hv1, hv2, hne⟩ := sc_ok hval hc_1 hX.down.2.2.2.2.2.2
    have hv' := vecOk_of (hv (by assumption))
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv'
    have hlo := lo_fk k1 hlim (by decide)
    refine hk _ _ ⟨⟨rfl, rfl, hK1, ⟨_, hv'⟩, b1⟩, claim, outs, low, v, t1, hR1,
      claimLo hX.down.2.2.2.2.1 hlim hh1 hlo, outsK hX.down.2.2.2.2.2.1 hlim hh1 hlo rfl rfl, hS, hv1, hv2, ?_,
      h19, rfl, hne⟩
  · exact absurd (ltw hc (by decide)) (by omega)
  · exact seg_dispatch _ hd12 9 12 (ltw hc (by decide)) (lew hc_2 (by decide)) (by decide)
  · exact seg_dispatch _ hd12 7 8 (ltw hc (by decide)) (lew hc_3 (by decide)) (by decide)
  · exact seg_dispatch _ hd12 5 6 (ltw hc (by decide)) (lew hc_4 (by decide)) (by decide)
  · have := lew hc_5 (by decide)
    have := new hc_6 (by decide)
    exact seg_dispatch _ hd12 3 3 (ltw hc (by decide)) (by omega) (by decide)
  · exact seg_dispatch _ hd12 2 2 (by rw [eqw hc (by decide)]) (by rw [eqw hc (by decide)]) (by decide)
  · have := lew hc_7 (by decide)
    have := new hc (by decide)
    exact seg_dispatch _ hd12 0 1 (Nat.zero_le _) (by omega) (by decide)
  · exact seg_dispatch _ hd12 4 4 (by rw [eqw hc (by decide)]) (by rw [eqw hc (by decide)]) (by decide)

end Rv64mc.Proof.Keccak.VerifyKeccakW.Inp

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.hT_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.hT_of

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.sc_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.sc_len

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.sc_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.sc_none

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.sc_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.sc_ok

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.ltw' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.ltw

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.lew' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.lew

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.eqw' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.eqw

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.new' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.new

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.seg_dispatch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.seg_dispatch

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.i441W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.i441W
