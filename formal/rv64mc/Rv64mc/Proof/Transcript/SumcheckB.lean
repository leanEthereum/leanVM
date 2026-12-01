/-
  Rv64mc.Proof.Transcript.SumcheckB

  `verifier::transcript::sumcheck(transcript, claim, count, eq_factors)` never aborts when no ground challenge waits,
  the count is at least `2` and the heap at entry holds its budget (`specB`): `SumcheckT`'s total contract with no
  stopping set, under `PreB`, `SumcheckT.PreT`, the ground state `none` (`TranscriptOkB.Ground`), the stream `Placed`,
  `2 ≤ count` (each round's `sumcheck_round_poly` asks it) and `Fits` of `scBudget`, returning `PostB`:
  `SumcheckT.PostT` and, unless `Err`, the ground state `none` (the last round ends on a sample), which a caller that
  absorbs next reads.

  The budget `scBudget = 16 n + 7 + n S` (`n` the rounds, `S = srpS count` one round polynomial's,
  `SumcheckRoundPolyB.srpBudget`): the challenges' block (`alloc(16 n)`), then per round the round polynomial; the
  sample and `poly_eval` keep `NEXT` and the pushes never grow the block. Each round's sample leaves no ground
  challenge waiting (`SampleB`), which the next round's polynomial asks. The parts are in `SumcheckB.Parts`; the
  returns (`err_okB`, `fin_okB`) are `SumcheckT`'s with the ground tag.

  ## Main definitions

  * `PreB`, `PostB`, `specB`, `PostKB`

  ## Main results

  * `tag5`, `err_okB`, `fin_okB`, `loopB`, `kept`, `total`, `preB_lower`
-/

import Rv64mc.Proof.Transcript.SumcheckB.Parts

namespace Rv64mc.Proof.Transcript.SumcheckB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Transcript.SumcheckRoundPolyB (AllocW)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.SumcheckT (PreT PostT PostK Out Ctx FInv BaseM n_small fin_mem apart24 out_miss)
open Rv64mc.Gen.Verifier.Transcript.Sumcheck (Link tmpl)

/-- The precondition with no abort: `SumcheckT.PreT`, no ground challenge waiting, the stream `Placed`, the count
    (`a4`) at least `2`, `Fits` of `scBudget`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Ground m (regs .x11) false ∧ StreamPlaced env m (regs .x11) ∧ 2 ≤ (regs .x14).toNat ∧
    Fits env scBudget regs m

/-- The postcondition with no abort: `SumcheckT.PostT`, and unless the result holds `Err` no ground challenge
    waiting (the last round ends on a sample). -/
def PostB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ (m'.getMem (regs .x10) ≠ 18446744073709551615#64 → Ground m' (regs .x11) false)

/-- **`sumcheck` with no abort**: `PreB` to `PostB`, writing at most the result, the sponge and the stream offset
    besides what it allocates. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostB env) Out

/-- What the run gives: `SumcheckT.PostK`, and unless `Err` the ground tag `None`'s. -/
def PostKB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostK env regs m r' m' ∧ (m'.getMem (regs .x10) ≠ 18446744073709551615#64 → m'.getMem (regs .x11) = 0#64)

/-- The ground tag through the five stores of the result, apart from the transcript. -/
theorem tag5 {env : Env} {M : MachineState} {a T c q l v w : Word} (hw : InWin env a 40)
    (hap : Apart a 40 T Layouts.Transcript.byteSize) (h : M.getMem T = 0#64) :
    (((((M.setMem a c).setMem (a + 8#64) q).setMem (a + 16#64) l).setMem (a + 24#64) v).setMem
      (a + 32#64) w).getMem T = 0#64 := by
  have hlt := hw.lt
  unfold Apart at hap
  simp only [Layouts.Transcript.byteSize] at hap
  have e : ∀ k : Nat, k ≤ 32 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk =>
    toNat_add_ofNat (by omega)
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e 32 (by omega)]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e 24 (by omega)]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e 16 (by omega)]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e 8 (by omega)]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  exact h

set_option rv_sym.heap true in
/-- `Err` of the round polynomial into the result (instruction 92), the return. -/
theorem err_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 160 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) :
    ∀ R M, R .x2 = top + 18446744073709551456#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hM := hB.1
  have hsT := hB.2.1.1
  have h0 := hB.2.2.2.2
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  rv_introT hR
  rv_introT hM
  have hwS := hC.wS
  have haS := hC.aS
  have hoS := hC.oS
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  rv_symT hp with [hlim]
  all_goals
    rw [h0]
    have hlS := hwS.lt
    have hlT := hC.tT.2.1.lt
    have o : ∀ k : Nat, k < 40 → Out regs m (regs .x10 + BitVec.ofNat 64 k) :=
      fun k hk => Or.inl ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
    have n : ∀ k : Nat, k < 40 → regs .x10 + BitVec.ofNat 64 k ≠ env.nextAddr := fun k hk => hwS.ne_next_add hk
    have o0 : Out regs m (regs .x10) := Or.inl ⟨Nat.le_refl _, by omega⟩
    have n0 : regs .x10 ≠ env.nextAddr := hwS.ne_next (Nat.le_refl _) (by omega)
    have hS := NextScalarsT.sret_spongeT (v0 := 18446744073709551615#64) (v1 := R .x22) (v2 := R .x21)
      (hwS.sub (Nat.le_refl _) (by omega)) hsT (apart24 hC.apST) hlT
  · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hM_1 o0 n0) (o 8 (by omega)) (n 8 (by omega)))
      (o 16 (by omega)) (n 16 (by omega))
  · exact hS.2.2.1
  · exact hS.2.2.2
  · exact fun h => absurd MachineState.getMem_setMem_eq h
  · exact fun h => absurd MachineState.getMem_setMem_eq h

set_option rv_sym.heap true in
/-- `Ok((challenges, claim))` into the result (instruction 82), the ground tag kept, the return. -/
theorem fin_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 160 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) :
    ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 164, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, ⟨hb, hcap, hl⟩, hlen⟩, hg⟩
  have hM := hB.1
  have hsT := hB.2.1.1
  have h0 := hB.2.2.2.2
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  rv_introT hR
  rv_introT hM
  have hwS := hC.wS
  have haS := hC.aS
  have hoS := hC.oS
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  rv_symT hp with [hlim]
  all_goals
    rw [h0]
    have hlS := hwS.lt
    have hlT := hC.tT.2.1.lt
    have o : ∀ k : Nat, k < 40 → Out regs m (regs .x10 + BitVec.ofNat 64 k) :=
      fun k hk => Or.inl ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
    have n : ∀ k : Nat, k < 40 → regs .x10 + BitVec.ofNat 64 k ≠ env.nextAddr := fun k hk => hwS.ne_next_add hk
    have o0 : Out regs m (regs .x10) := Or.inl ⟨Nat.le_refl _, by omega⟩
    have n0 : regs .x10 ≠ env.nextAddr := hwS.ne_next (Nat.le_refl _) (by omega)
    have hF := fin_mem (v := R .x22) (w := R .x21) hwS haS hsT hC.apST hlT hb hcap hl
  · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hM_1 o0 n0)
      (o 8 (by omega)) (n 8 (by omega))) (o 16 (by omega)) (n 16 (by omega))) (o 24 (by omega)) (n 24 (by omega)))
      (o 32 (by omega)) (n 32 (by omega))
  · exact hF.1.2.2.1
  · exact hF.1.2.2.2
  · exact fun _ => ⟨hF.2.1, MachineState.getMem_setMem_eq.trans hlen⟩
  · exact fun _ => tag5 hwS hC.apST hg

set_option rv_sym.heap true in
/-- **The loop over the rounds**, `k` left: the round polynomial, the sample, the push, back to the head or to the
    final stores. -/
theorem loopB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR needS needP : Nat} (hnR : 160 + needR ≤ need) (hnS : 160 + needS ≤ need)
    (hnP : 160 + needP ≤ need) (hrp : SrpW env p L.sumcheckRoundPoly.idx needR)
    (hsa : SmpW env p L.sample.idx needS) (hpe : PolyW env p L.polyEval.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hfit : Fits env scBudget regs m) (hc2 : 2 ≤ (regs .x14).toNat)
    (hSP : ∀ M, env.Frame top (Out regs m) m M → StreamPlaced env M (regs .x11))
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 164, ret, top⟩ :: rest, R, M⟩)
    (herr : ∀ R M, R .x2 = top + 18446744073709551456#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, k ≤ (regs .x16).toNat ∧ LInvB env ret top regs m ((regs .x16).toNat - k) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 108, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa)
    (fun k R M => k ≤ (regs .x16).toNat ∧ LInvB env ret top regs m ((regs .x16).toNat - k) R M)
    fun k R M ⟨hk, hI⟩ ih => ?_
  have hj := hI.1.2.2.1
  have hn0 : regs .x16 ≠ 0#64 := fun h => by
    rw [h, show (0#64 : Word).toNat = 0 from rfl] at hj
    omega
  obtain ⟨hns, hw, ha⟩ := n_small hC hn0
  exact rp_okB env p i L hp hL hnR hrp hstk h16 hW hw ha hfit hc2 hSP herr
    (smp_okB env p i L hp hL hnS hsa hstk h16 hW hns
      (push_okB env p i L hp hL hnP hpe hstk h16 hW hC hns hfin fun R' M' h => ih (k - 1) R' M' (by omega)
        ⟨by omega, by rwa [show (regs .x16).toNat - (k - 1) = (regs .x16).toNat - k + 1 by omega]⟩)) R M hI

set_option rv_sym.heap true in
/-- **`sumcheck` returns `PostKB`** with no abort: the prologue, then the parts. -/
theorem kept (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needR needS needP : Nat} (hnA : 160 + needA ≤ need) (hnR : 160 + needR ≤ need)
    (hnS : 160 + needS ≤ need) (hnP : 160 + needP ≤ need) (hal : AllocW env p L.alloc.idx needA)
    (hrp : SrpW env p L.sumcheckRoundPoly.idx needR) (hsa : SmpW env p L.sample.idx needS)
    (hpe : PolyW env p L.polyEval.idx needP) :
    HoldsT env p i need (PreB env) (PostKB env) Out := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 160 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12,
    hpre_13, hpre_14⟩, ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, hpre_19, hpre_20, ⟨hpre_21, hpre_22⟩,
    hpre_23, hpre_24, hpre_25⟩
  have hP : PreT env regs m := ⟨hC.tT, hpre_2 ▸ hC.tO, hC.wS, hC.aS, hpre_2 ▸ hC.oS, hC.apST, hC.apSP, hC.eq⟩
  have hSP : ∀ M, env.Frame top (Out regs m) m M → StreamPlaced env M (regs .x11) := fun _ hf =>
    TranscriptOkB.StreamPlaced.frame hpre_27 hC.tO hf hpre_5 (by omega) (out_miss hP).1 (out_miss hP).2
  clear hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17 hpre_18 hpre_19
    hpre_20 hpre_21 hpre_22 hpre_23 hpre_24 hpre_25 hP
  have hn : 160 ≤ need := by omega
  have hfin := fin_okB env p i L hp hk hpre_3 hn hpre_30 hpre_31 hC
  have herr := err_okB env p i L hp hk hpre_3 hn hpre_30 hpre_31 hC
  have hlp := loopB env p i L hp hL hnR hnS hnP hrp hsa hpe hpre_3 hpre_30 hpre_31 hC hpre_29 hpre_28 hSP hfin herr
  have hent := ent_okB env p i L hp hL hnA hal hpre_3 hpre_30 hpre_31 hC hpre_29 hfin fun R M h =>
    hlp _ R M ⟨Nat.le_refl _, by rwa [Nat.sub_self]⟩
  have hown := TranscriptOkB.owned_lt hC.tO.1 (by decide)
  rv_symT hp stop [34] with [hL, (by omega : env.stackLimit.toNat + 160 ≤ top.toNat)]
  refine hent _ _ ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?tg, ?nx⟩
  case tg =>
    simp (disch := first | decide | assumption | omega) only [TranscriptOkB.getMem_setMem_frame (k := 160)]
    exact hpre_26
  case nx =>
    have hlay := env.layout
    simp (disch := rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) only [Env.next_setMem_stack]
    omega
  iterate 8 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2
  · simp only [MachineState.getMem_setMem_eq]

/-- **`sumcheck` never aborts with no ground challenge waiting, a count of at least `2` and the heap holding its
    budget**, from `kept` and `Out`'s frame (`TranscriptAtT.frameS`). -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needR needS needP : Nat} (hnA : 160 + needA ≤ need) (hnR : 160 + needR ≤ need)
    (hnS : 160 + needS ≤ need) (hnP : 160 + needP ≤ need) (hal : AllocW env p L.alloc.idx needA)
    (hrp : SrpW env p L.sumcheckRoundPoly.idx needR) (hsa : SmpW env p L.sample.idx needS)
    (hpe : PolyW env p L.polyEval.idx needP) : specB env p i need :=
  Isa.TContract.mono (kept env p i L hp hL hnA hnR hnS hnP hal hrp hsa hpe) (fun _ _ _ _ h => h)
    (fun _ top regs m _ _ ⟨⟨he, hs, _, hn, hP, _⟩, _⟩ ⟨⟨ha, hf, hst', ⟨hK, hV⟩, hg⟩, hc⟩ => by
      have hT := hP.1.1.frameS hK (he.2 ▸ hP.1.2.1) hf hn (by omega) (out_miss hP.1).1 (out_miss hP.1).2
      exact ⟨⟨ha, hf, hst', ⟨hT.1, he.2 ▸ hT.2.1, hT.2.2, hV⟩, hg⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

variable {env : Env}

/-- `PreB` at the heap end `hE = NEXT + scBudget`: the transcript and its proof owned, the stream `Placed`, the
    result owned; `inWindow` reads no heap end. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + scBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hT, hO, hw, ha, hos, hA1, hA2, heq⟩, hg, hsp, hc, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  refine ⟨⟨TranscriptOkB.TranscriptAtT.lower hT hO hsp hlim hn hge, hO,
    Runtime.WinB.InWin.lower hw (Multilinear.OwnSliceB.placed_of_owned hos hlim) hn hge, ha, hos, hA1, hA2, heq⟩,
    hg, hsp, hc, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

end Rv64mc.Proof.Transcript.SumcheckB

/-- info: 'Rv64mc.Proof.Transcript.SumcheckB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.SumcheckB.total
