/-
  Rv64mc.Proof.WalkC.P66

  `walk`'s combined part `P66C` (template labels 691 to 701): from `I691C`, `verify_stacked_opening` (66) through its
  functional contract with no abort (`VerifyStackedOpeningW.FnB`), then `Ok` to `I702C` or the error stored into the
  result to `X712C`. The skeleton is `WalkB.p66X`; the call goes through `sealed66C`, which discharges `FnB`'s three
  preconditions at the one call:

  * `VerifyStackedOpeningB.PreB` as `WalkB.sealed66B` does, from `I691X` and the heap holding `cP66` (the entry's
    `CtxB.fit` with `wB = k9 + cP66` and `I691X`'s `TB` within `k9`);
  * `StackedOpening.PreAl`: the transcript (`F691C`'s `Rest`), the root and the claims (`F691C`), the frame
    arithmetic, and the leaves aligned (`TranscriptAl`): the entry's `ProofAl` of `pf` kept to the call's memory,
    then moved to the transcript's proof, which is at the same address (`proofAl_of_at`: two proofs at one address
    agree on every opening count and on which leaves are empty);
  * `cs ≠ []`: `stackClaims` is a cons.

  Its postcondition gives the mirror's outcome (`SO66`): `Ok` with the transcript at the mirror's last state, where
  `F702`'s `Rest` of `kFin` follows (`RunEq.bind_some`), or the error tag, where the whole run fails
  (`RunEq.bind_none`, `RetW.of_err` after the stores). The mirror reads `stack_log` from `a2` (the `Layout`'s word,
  which `I691X` states and `FrF`'s `BuiltLayoutAt` fixes to `g.layout.stackLog`) and the rate from `a3`
  (`sp + 0x68`, `FrF`).

  ## Main definitions

  * `CallPre66C`, `SO66`, `CallPost66C`

  ## Main results

  * `vecAt_len`, `proofAl_of_at`, `sealed66C`, `p66C`
-/

import Rv64mc.Proof.WalkC.Defs
import Rv64mc.Proof.Whir.VerifyStackedOpeningW.Defs
import Rv64mc.Spec.Whir.StackedOpeningAl

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Goes Ctx sp tr fw CallPre66 CallPost66 O66 preT_at post_keep QS qs_store x712_of I691
  I702 X712)
open Rv64mc.Proof.WalkW (Gh GhOk FrF Rest RunEq RetW kOpen kFin stackClaims F702)
open Rv64mc.Proof.WalkB (I691X TB LayM cP66 k9 wB cP66_ok)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Spec.Whir.StackedOpening (ClaimsAt)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

/-! ## The proof's leaves -/

/-- Two vectors at one address have one length. -/
theorem vecAt_len {α β : Type} {E1 : MachineState → Word → List α → Prop} {E2 : MachineState → Word → List β → Prop}
    {M : MachineState} {a p1 p2 : Word} {c1 c2 : Nat} {xs : List α} {ys : List β} (h1 : VecAt E1 M a p1 c1 xs)
    (h2 : VecAt E2 M a p2 c2 ys) : xs.length = ys.length := by
  have e := congrArg BitVec.toNat (h1.len_eq.symm.trans h2.len_eq)
  have := h1.len_le
  have := h1.cap_lt
  have := h2.len_le
  have := h2.cap_lt
  simp only [BitVec.toNat_ofNat] at e
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e

/-- **The leaves' alignment moves between two proofs at one address**: they have as many phases and paths, and a
    leaf empty in one is empty in the other. -/
theorem proofAl_of_at {M : MachineState} {q : Word} {pf pf' : Proof} (h : ProofAt env M q pf)
    (h' : ProofAt env M q pf') (ha : ProofAl M q pf) : ProofAl M q pf' := by
  obtain ⟨-, -, ptr, cap, hv, -⟩ := h
  obtain ⟨-, -, ptr', cap', hv', -⟩ := h'
  have hpp : ptr' = ptr := hv'.ptr_eq.symm.trans hv.ptr_eq
  subst hpp
  have hlen := vecAt_len hv' hv
  intro j hj
  have hj0 : j < pf.openings.length := hlen ▸ hj
  obtain ⟨p2, c2, v2, -⟩ := hv.elems j hj0
  obtain ⟨p2', c2', v2', -⟩ := hv'.elems j hj
  have hpp2 : p2' = p2 := v2'.ptr_eq.symm.trans v2.ptr_eq
  subst hpp2
  have hlen2 := vecAt_len v2' v2
  have hA := ha j hj0
  unfold PhaseAl at hA ⊢
  intro k hk
  have hk0 : k < pf.openings[j].length := hlen2 ▸ hk
  have hL := hA k hk0
  rcases hL with h0 | h1
  · left
    obtain ⟨⟨q1, c1, w1, -⟩, -⟩ := v2.elems k hk0
    obtain ⟨⟨q1', c1', w1', -⟩, -⟩ := v2'.elems k hk
    have e := vecAt_len w1' w1
    rw [hv.ptr_eq, v2.ptr_eq] at *
    rw [h0] at e
    exact List.eq_nil_of_length_eq_zero e
  · exact .inr h1

/-! ## The call -/

/-- `verify_stacked_opening`'s arguments at the one call, sealed: `CallPre66`, `a2` and `a3`. -/
@[irreducible] def CallPre66C (top q n s rt : Word) (M1 : MachineState) (r : Reg → Word) (M' : MachineState) :
    Prop :=
  CallPre66 top q n M1 r M' ∧ r .x12 = s ∧ r .x13 = rt

/-- **The mirror's outcome at the return**: `Ok` and the transcript at `tr top` the mirror's last state, or not
    `Ok`. -/
def SO66 (env : Env) (step : Model.TM Unit) (t : Model.TState) (top : Word) (r' : Reg → Word) (M' : MachineState) :
    Prop :=
  match step.run t with
  | some ((), t') => Spec.Whir.StackedOpening.UnitRet r' true ∧ TranscriptAt env M' (tr top) t'
  | none => Spec.Whir.StackedOpening.UnitRet r' false

/-- What `I702C` and `X712C` need of the return: `CallPost66` and the mirror's outcome. -/
@[irreducible] def CallPost66C (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (t : Model.TState) (root : List (BitVec 8)) (cs : List (Model.StackWeightRust × E)) (s rt : Word)
    (r : Reg → Word) (M : MachineState) (r' : Reg → Word) (M' : MachineState) : Prop :=
  CallPost66 env ret top regs m r M r' M' ∧
    SO66 env (Model.verifyStackedOpeningRust root s.toNat rt.toNat cs) t top r' M'

/-- **`verify_stacked_opening`'s functional contract with no abort at the one call**, from `I691X`'s memory `M1`,
    the heap holding `cP66`, the entry's `PreAl`, the transcript `t`, the root and the nonempty claims:
    `CallPre66C` to `CallPost66C`. -/
theorem sealed66C {p : Lprog (Op Reg) Reg} {j need66 : Nat} {ret top : Word} {regs R : Reg → Word}
    {m M1 : MachineState} {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {t : Model.TState}
    {root : List (BitVec 8)} {cs : List (Model.StackWeightRust × E)} {rt : Word}
    (h66 : Whir.VerifyStackedOpeningW.FnB env p j need66)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hC : Ctx env top regs m) (hAl : Spec.Walk.Execution.PreAl env bc pi pf regs m) (hI : I691X env ret top regs m R M1)
    (hfit : (env.next M1).toNat + cP66 ≤ env.heapEnd.toNat) (hT : TranscriptAt env M1 (tr top) t)
    (hD : DigestAt M1 (top + 18446744073709551248#64) root) (hCl : ClaimsAt env M1 (R .x21) cs)
    (hn : (R .x22).toNat = cs.length) (hne : cs ≠ []) :
    HoldsT env p j need66 (CallPre66C top (R .x21) (R .x22) (R .x12) rt M1)
      (CallPost66C env ret top regs m t root cs (R .x12) rt) Whir.VerifyStackedOpeningT.Out := by
  have hlay := env.layout
  have h12 : 1264 ≤ top.toNat := by omega
  have esp : (sp top).toNat = top.toNat - 1264 := fw (by omega) rfl
  have etr : (tr top).toNat = top.toNat - 1112 := fw (by omega) rfl
  have ert : (top + 18446744073709551248#64).toNat = top.toNat - 368 := fw (by omega) rfl
  have hB := hI.1.1.2.2.1
  have h328 : M1.getMem (tr top + 328#64) = regs .x13 := hB.2.2.2
  have hf0 : env.Frame top (WalkT.Out regs m) m M1 := hB.1.1
  have hnm : (env.next m).toNat ≤ env.heapEnd.toNat := by have := hB.1.1.1; have := hB.1.1.2.1; omega
  have hS := hC.hS
  have hpO := hC.pO
  unfold Env.Owned at hpO
  simp only [Layouts.Proof.byteSize] at hpO
  obtain ⟨hPre, hAl0⟩ := hAl
  obtain ⟨-, -, -, -, -, -, -, hPB, -, -, hAp⟩ := hPre
  have hRA : ∀ b, InRange (regs .x13) Layouts.Proof.byteSize b → ¬ WalkT.Out regs m b := fun b h1 h2 => by
    unfold WalkT.Out InRange at h2
    unfold InRange at h1
    unfold Apart at hAp
    simp only [Layouts.Proof.byteSize, Layouts.ResultSummary.byteSize] at h1 h2 hAp
    omega
  have hK : HeapKept env m M1 := HeapKept.of_frame hf0 hnm fun b hb => by
    unfold WalkT.Out InRange at hb
    have := hC.wS.lt
    omega
  have hKq : Keeps m M1 (regs .x13) Layouts.Proof.byteSize := by
    rcases hpO.1 with h | h
    · exact hf0.keeps_live hnm (by unfold Env.Live; simp only [Layouts.Proof.byteSize]; omega) hRA
    · exact hf0.keeps_above (by omega) h hRA
  have hPA : ProofAt env m (regs .x13) pf := ⟨by simp only [Layouts.Proof.byteSize]; omega, hPB.1, hPB.2⟩
  have hPA1 : ProofAt env M1 (regs .x13) pf := hPA.keep hK hKq
  have hAl1 : ProofAl M1 (regs .x13) pf := ProofAl.keep hPA hAl0 hK hKq
  refine Isa.TContract.mono (h66 t root cs) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hp hq => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold CallPre66C CallPre66 at hcp
    obtain ⟨⟨e2, e10, e11, e14, e15, eM⟩, e12, -⟩ := hcp
    subst eM
    obtain ⟨hI0, hTB, l, bc', -, -, -, h22, hsc, hpl, hx12⟩ := hI
    have hq : proofAddr M' (tr top) = regs .x13 := h328
    refine ⟨⟨preT_at hlim htop hal hC hI0 e2 e10 e11 e14 e15, by rw [e10]; exact hTB.2.1, fun _ => ?_, ?_, ?_⟩,
      ⟨⟨⟨by rw [e10]; exact hT, ?_, ?_, by rw [e11]; exact hD, ?_, ?_, by rw [e14]; exact hCl⟩, ?_, ?_⟩, ?_⟩,
      hne⟩
    · rw [e12, e14, e15, hx12]; exact hsc
    · have hb := cP66_ok (regs := r) (m := M') (by rw [e15]; omega)
      unfold Fits
      exact le_trans (Nat.add_le_add_left hb _) hfit
    · rw [e14, e15]; exact hpl
    · rw [e2, e10]; simp only [InFrame, Layouts.Transcript.byteSize]; omega
    · rw [e2, e10]
      unfold ProofSafe
      rw [hq]
      rcases hpO.1 with h | h
      · left; unfold Env.Live; simp only [Layouts.Proof.byteSize]; have := hK.1; omega
      · right; omega
    · rw [e2, e11]; simp only [InFrame, Layouts.Digest.byteSize]; omega
    · rw [e15, ← hn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [e10, e11]; unfold Apart; simp only [Layouts.Digest.byteSize, Layouts.Transcript.byteSize]; omega
    · rw [e10, e11, hq]
      unfold Apart
      simp only [Layouts.Digest.byteSize, Layouts.Proof.byteSize]
      omega
    · rw [e10]
      unfold TranscriptAl
      rw [hq]
      refine proofAl_of_at hPA1 ?_ hAl1
      have hp := hT.proof
      have e328 : tr top + BitVec.ofNat 64 Layouts.Transcript.proof = tr top + 328#64 := rfl
      rw [e328, h328] at hp
      exact hp
  · obtain ⟨⟨⟨-, he2⟩, -, -, -, hcp, -⟩, -⟩ := hp
    unfold CallPre66C CallPre66 at hcp
    obtain ⟨⟨e2, e10, e11, -, -, eM⟩, e12, e13⟩ := hcp
    subst M'
    obtain ⟨⟨hab, hfr, hst, ⟨hT', hO, hP⟩, hpost⟩, hc⟩ := hq
    have et : top' = sp top := he2.symm.trans e2
    subst et
    refine ⟨⟨hab, hfr, hst, ?_⟩, hc⟩
    have hf : env.Frame (sp top) (O66 top) M1 M'' := by
      unfold Whir.VerifyStackedOpeningT.Out at hfr; rw [e10, e11] at hfr; exact hfr
    rw [e10] at hT' hP
    rw [e2, e10] at hO
    obtain ⟨⟨⟨-, -, hB, -⟩, hL, hW, -⟩, -⟩ := hI
    unfold CallPost66C CallPost66
    refine ⟨post_keep hlim hB hL hW hf hc hst hT' hO hP, ?_⟩
    unfold Spec.Whir.StackedOpening.Post Spec.Whir.StackedOpening.StepPost at hpost
    rw [e12, e13, e10] at hpost
    exact hpost

/-! ## The part -/

/-- The result's word at offset `c`. -/
private theorem inR {a : Word} {c : Nat} (hc : c + 8 ≤ 80) (hl : a.toNat + 80 < 2 ^ 64) :
    InRange a Layouts.ResultSummary.byteSize (a + BitVec.ofNat 64 c) := by
  unfold InRange; rw [toNat_add_ofNat (by omega)]; simp only [Layouts.ResultSummary.byteSize]; omega

private theorem inR0 {a : Word} : InRange a Layouts.ResultSummary.byteSize a := by
  unfold InRange; simp only [Layouts.ResultSummary.byteSize]; omega

/-- **`P66C`**: `verify_stacked_opening` functionally and with no abort, then `Ok` to `I702C` (the rest `kFin`) or
    the error stored into the result to `X712C` (the whole run failing). -/
theorem p66C (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need need66 : Nat} (hn : 1264 + need66 ≤ need)
    (h66 : Whir.VerifyStackedOpeningW.FnB env p L.verifyStackedOpening.idx need66) : P66C env p i need := by
  intro bc pi pf Q ret top rest regs m hstk hal hW h2 hC hCB hAl hF houts R M hI
  have g702 : Goes env p i Q ret top rest regs m 1404 (I702C bc pi pf) := houts (1404, I702C) (by simp)
  have g712 : Goes env p i Q ret top rest regs m 1424 (X712C bc pi pf) := houts (1424, X712C) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htop := hW.top_le
  obtain ⟨hIX, g, cs, s, tk, ⟨hRun, hTA⟩, hGh, hFr, ⟨q, rw, rt, cl, hcs⟩, hCl, hlen⟩ := hI
  have hfit : (env.next M).toNat + cP66 ≤ env.heapEnd.toNat := by
    have h1 := hIX.2.1.2.2
    have h2 := hCB.fit
    have ew : wB = k9 + cP66 := rfl
    rw [ew] at h2
    linarith
  have hne : cs ≠ [] := by rw [hcs]; exact List.cons_ne_nil _ _
  have hs := sealed66C (rt := M.getMem (top + 18446744073709550456#64)) h66 hlim htop hal hC hAl hIX hfit hTA
    hFr.2.1 hCl hlen hne
  -- the mirror's `stack_log` and rate are the ghosts'
  have hsl : (R .x12).toNat = g.layout.stackLog := by
    obtain ⟨-, -, l, bc', hBL, hOk, -, -, -, -, hx12⟩ := hIX
    have e1 := hBL.stackLog
    have e2 := hFr.1.stackLog
    rw [e1] at e2
    have := congrArg BitVec.toNat e2
    have hl := hOk.ok.stackLog.2
    have hg := hGh.2.2.1
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    rw [hx12, this]
  have hrt : M.getMem (top + 18446744073709550456#64) = g.rate := hFr.2.2.1
  have hRun' : RunEq bc pi pf (Model.verifyStackedOpeningRust g.root (R .x12).toNat
      (M.getMem (top + 18446744073709550456#64)).toNat cs >>= fun _ => kFin s) tk := by
    rw [hsl, hrt]; exact hRun
  clear hfit hCB hRun hFr hGh hcs hCl hlen hne hTA
  obtain ⟨⟨⟨hR, h8, hB, -⟩, -, -, -, h23⟩, -⟩ := hIX
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  have hRl : (regs .x10).toNat + 80 < 2 ^ 64 := by have := hC.wS.lt; simp at this; omega
  have hw8 : InWin env (R .x8) 80 := h8 ▸ hC.wS
  have ha8 : (R .x8).toNat % 8 = 0 := h8 ▸ hC.aS
  unfold InWin at hw8
  have hC0 := fun (_ : True) => hC
  replace hRun' := fun (_ : True) => hRun'
  clear hR houts hB hC hAl hF
  rv_introT hR'
  rv_symT hp stop [1404, 1424] with [hL, hlim] using [hs]
  · unfold CallPre66C CallPre66; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · unfold CallPost66C CallPost66 at hret1_16
    obtain ⟨⟨hB1, hL1, hW31⟩, hSO⟩ := hret1_16
    unfold SO66 at hSO
    split at hSO
    · rename_i t' hrun
      exact g702 _ _ ⟨⟨rfl, h8, hB1, hL1, hW31, h23⟩, s, t', (hRun' trivial).bind_some hrun, hSO.2⟩
    · exact absurd (hc.trans h23) hSO
  · unfold CallPost66C CallPost66 at hret1_16
    obtain ⟨⟨hB1, ⟨⟨lm, hLay1⟩, -⟩, hW31⟩, hSO⟩ := hret1_16
    have hQ1 : QS env ret top regs m m1 m1 := ⟨hB1.1, fun _ _ => rfl, rfl⟩
    have hS := (hC0 trivial).hS
    have hno : ((WalkW.kAnn bc pi).run (WalkW.t0 bc pi pf)).isSome = false := by
      unfold SO66 at hSO
      split at hSO
      · exact absurd (hSO.1.trans h23.symm) hc
      · rename_i hrun
        exact (hRun' trivial).bind_none hrun
    refine g712 _ _ ⟨x712_of hlim ?_ rfl hLay1 hW31.2.2.2.2 hret1_14.2.1, RetW.of_err hno ?_⟩
    · refine qs_store hlim hS ?_ (by rw [h8]; exact inR0)
      refine qs_store hlim hS ?_ (by rw [h8]; exact inR (by decide) hRl)
      refine qs_store hlim hS ?_ (by rw [h8]; exact inR (by decide) hRl)
      exact hQ1
    · rw [← h8]
      simp only [Layouts.ResultSummary.tagOffset, BitVec.add_zero, MachineState.getMem_setMem_eq]

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.p66C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.p66C
