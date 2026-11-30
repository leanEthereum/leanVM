/-
  Rv64mc.Proof.Bus.BusBalW.Mid.Calls

  The transcript calls of `verify_bus_balance`'s (index 48) middle with values: `next_scalar` (`ns_sealedF`, its
  total contract `BusBalT.ns_sealed` and its partial `NextScalar.spec` combined) and `sumcheck` (`scb_sealedF`, from
  its functional total contract `SumcheckW.FnT`), each at a transcript state given as a parameter, pre and post
  sealed, the slot's arguments (`NextScalar.SlotArgs`) derived from the frame slot (`slotArgs_of`); their results
  read back from the slot (`ns_someF`, `ns_noneF`, `sc_someF`, `sc_noneF`).

  ## Main definitions

  * `NsPreF`, `NsPostF`, `ScbPreF`, `ScbPostF`

  ## Main results

  * `slotArgs_of`, `ns_sealedF`, `scb_sealedF`, `ns_someF`, `ns_noneF`, `sc_someF`, `sc_noneF`
-/

import Rv64mc.Proof.Bus.BusBalW.Mid.Keep
import Rv64mc.Proof.Bus.BusBalT.Bs1
import Rv64mc.Proof.Transcript.SumcheckW

namespace Rv64mc.Proof.Bus.BusBalW.Mid

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx BaseM FSlot SlPre SlPost ScbPre ScbPost ns_sealed frs tr_slot_post ns_out')
open Rv64mc.Proof.Transcript.TranscriptReprT (OwnedT)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {a : Arg} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **A transcript call's slot arguments** from a frame slot of `n` bytes: the transcript and the slot in the
    frame, the proof safe, the slot apart from both. -/
theorem slotArgs_of (hA : PreA env a regs m) (hC : Ctx env top regs m) (h2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) {n : Nat} {r : Reg → Word}
    {M' : MachineState} (hB : BaseM env ret top regs m M') (e2 : r .x2 = top + 18446744073709550464#64)
    (hS : FSlot top (r .x10) n) (e11 : r .x11 = regs .x12) :
    NextScalar.SlotArgs env n r M' := by
  obtain ⟨l1, l2, -⟩ := hS
  obtain ⟨-, -, hap1, hap2⟩ := frs hC.tO hB hlim htop (a := r .x10) (n := n) l1 (by omega)
  have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  have hT := hC.hT
  have hl := hC.lts (by omega)
  have hq := hA.1.2.1
  rw [h2] at hq
  have e : M'.getMem (regs .x12 + BitVec.ofNat 64 Layouts.Transcript.proof) = proofAddr m (regs .x12) := hB.2.2.2
  refine ⟨⟨by rw [e2, e11, hsp]; omega, by rw [e11]; simp only [Layouts.Transcript.byteSize]; omega⟩,
    ⟨by rw [e2, hsp]; omega, by omega⟩, ?_, by rw [e11]; exact hap1, ?_⟩
  · unfold ProofSafe proofAddr
    rw [e2, e11, hsp, e]
    unfold ProofSafe at hq
    rcases hq with hq | hq
    · left; unfold Env.Live at hq ⊢; have := hB.1.1.1; omega
    · right; omega
  · unfold proofAddr; rw [e11]; exact hap2

/-- `next_scalar`'s arguments at the transcript state `t`, sealed: `SlPre` and the transcript at `t`. -/
@[irreducible] def NsPreF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  SlPre env ret top regs m r M' ∧ TranscriptAt env M' (regs .x12) t

/-- After `next_scalar` from `t`, sealed: `SlPost` and the spec's `Post`. -/
@[irreducible] def NsPostF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  SlPost env ret top regs m r M' r' m' ∧ NextScalar.Post env t r M' r' m'

/-- **`next_scalar`'s functional contract at its calls**, from `NsPreF` to `NsPostF`. -/
theorem ns_sealedF {p : Lprog (Op Reg) Reg} {j needS : Nat} (hns : Transcript.NextScalarT.specT env p j needS)
    (hnsP : NextScalar.spec env p j needS) (hA : PreA env a regs m) (hC : Ctx env top regs m) (h2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (t : Model.TState) :
    HoldsT env p j needS (NsPreF env ret top regs m t) (NsPostF env ret top regs m t)
      (NextScalar.Out Layouts.ResultE.byteSize) (Stop := AbortStop) := by
  refine Isa.TContract.mono ((ns_sealed (ret := ret) hns hC.tO hlim htop).of_holds (hnsP t))
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' _ ⟨⟨ha, hf, hst, hP⟩, hc⟩ =>
      ⟨⟨ha, hf, hst, by unfold NsPostF; exact hP⟩, hc⟩)
    (fun _ _ _ _ _ _ _ h => h)
  unfold NsPreF at hcp
  obtain ⟨hs, hT⟩ := hcp
  refine ⟨hs, ?_⟩
  have hs1 := hs
  unfold SlPre at hs1
  obtain ⟨e2, hS, e11, hB⟩ := hs1
  exact ⟨by rw [e11]; exact hT, slotArgs_of hA hC h2 hlim htop hB e2 hS e11⟩

/-- `sumcheck`'s arguments at `t`, the claim `cl`, the equalities `eqs`, sealed: `ScbPre`, the transcript at `t`,
    the claim's limbs, the equalities' slice in the heap or the static data. -/
@[irreducible] def ScbPreF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (cl : E) (deg : Nat) (eqs : List (Option E)) (r : Reg → Word) (M' : MachineState) : Prop :=
  ScbPre env ret top regs m r M' ∧ TranscriptAt env M' (regs .x12) t ∧ (r .x14).toNat = deg ∧
    r .x12 = (Model.limbs cl).1 ∧
    r .x13 = (Model.limbs cl).2 ∧ SliceArgs Sumcheck.OptionsAt M' (r .x15) (r .x16) eqs ∧
    (env.Live M' (r .x15) (Layouts.OptionE.byteSize * eqs.length) ∨
      InStatic env (r .x15) (Layouts.OptionE.byteSize * eqs.length))

/-- After `sumcheck`, sealed: `ScbPost`, the spec's `Post`, the degree `deg`. -/
@[irreducible] def ScbPostF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (cl : E) (deg : Nat) (eqs : List (Option E)) (r : Reg → Word) (M' : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  ScbPost env ret top regs m r M' r' m' ∧ Sumcheck.Post env t cl eqs r M' r' m' ∧ (r .x14).toNat = deg

/-- **`sumcheck`'s functional contract at its call**, from `ScbPreF` to `ScbPostF`. -/
theorem scb_sealedF {p : Lprog (Op Reg) Reg} {j needS : Nat} (hsc : Transcript.SumcheckW.FnT env p j needS)
    (hA : PreA env a regs m) (hC : Ctx env top regs m) (h2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (t : Model.TState) (cl : E)
    (deg : Nat) (eqs : List (Option E)) :
    HoldsT env p j needS (ScbPreF env ret top regs m t cl deg eqs) (ScbPostF env ret top regs m t cl deg eqs)
      Transcript.SumcheckT.Out (Stop := AbortStop) := by
  have hO := hC.tO
  refine Isa.TContract.mono (hsc t cl eqs) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold ScbPreF at hcp
    obtain ⟨hcp, hT, -, c1, c2, hsl, hst⟩ := hcp
    have hcp1 := hcp
    unfold ScbPre at hcp1
    obtain ⟨e2, hS, e11, heq, hB⟩ := hcp1
    obtain ⟨l1, l2, al⟩ := hS
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := r .x10) (n := 40) l1 (by omega)
    refine ⟨?_, by rw [e11]; exact hT, ?_, c1, c2, hsl, hst⟩
    · rw [Transcript.SumcheckT.PreT, e2, e11]
      exact ⟨hB.2.1, hB.2.2.1.mono (by tn), hw, al, ho, hap1, hap2, heq⟩
    · exact slotArgs_of hA hC h2 hlim htop hB e2 ⟨l1, by omega, al⟩ e11
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold ScbPreF at hcp
    have hcp0 := hcp.1
    unfold ScbPre at hcp0
    obtain ⟨e2, hS, e11, -, hB⟩ := hcp0
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold ScbPostF ScbPost
    obtain ⟨hPT, hPS⟩ := hP
    rw [Transcript.SumcheckT.PostT, e11] at hPT
    obtain ⟨b, k1, k2⟩ := tr_slot_post hO hB hlim hf hc hst hS hPT.1.1 fun a h => ns_out' e11 h
    exact ⟨⟨b, k1, k2, hPT.2.2.2⟩, hPS, hcp.2.2.1⟩

/-- **`next_scalar` returned `Ok`**: its value's limbs at the slot `S` and the transcript at the next state. -/
theorem ns_someF {t t' : Model.TState} {x : E} {r r' : Reg → Word} {M' m' : MachineState} {S : Word}
    (hQ : NsPostF env ret top regs m t r M' r' m') (e10 : r .x10 = S) (e11 : r .x11 = regs .x12)
    (h : Model.TM.nextScalar.run t = some (x, t')) :
    m'.getMem S = 0#64 ∧ m'.getMem (S + 8#64) = (Model.limbs x).1 ∧ m'.getMem (S + 16#64) = (Model.limbs x).2 ∧
      TranscriptAt env m' (regs .x12) t' := by
  unfold NsPostF at hQ
  have hQ := hQ.2
  unfold NextScalar.Post at hQ
  rw [h] at hQ
  obtain ⟨⟨htag, h0, h1⟩, hT⟩ := hQ
  rw [e10] at htag h0 h1
  rw [e11] at hT
  simp only [Layouts.ResultE.tagOffset, Layouts.ResultE.Ok.tag, Layouts.ResultE.Ok.f0, Layouts.E.c0,
    Layouts.E.c1, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at htag h0 h1
  exact ⟨htag, h0, h1, hT⟩

/-- **`next_scalar` returned `Err`**: the slot's tag `1`. -/
theorem ns_noneF {t : Model.TState} {r r' : Reg → Word} {M' m' : MachineState} {S : Word}
    (hQ : NsPostF env ret top regs m t r M' r' m') (e10 : r .x10 = S) (h : Model.TM.nextScalar.run t = none) :
    m'.getMem S = 1#64 := by
  unfold NsPostF at hQ
  have hQ := hQ.2
  unfold NextScalar.Post at hQ
  rw [h] at hQ
  obtain ⟨htag, -⟩ := hQ
  rw [e10] at htag
  simp only [Layouts.ResultE.tagOffset, Layouts.ResultE.Err.tag, BitVec.add_zero] at htag
  exact htag

/-- **`sumcheck` returned `Ok`**: the point a fresh vector at the slot `S`, the claim's limbs at `S + 24`, the
    transcript at the next state. -/
theorem sc_someF {t t' : Model.TState} {cl c : E} {deg : Nat} {eqs : List (Option E)} {pt : List E}
    {r r' : Reg → Word} {M' m' : MachineState} {S : Word} (hQ : ScbPostF env ret top regs m t cl deg eqs r M' r' m')
    (e10 : r .x10 = S) (e11 : r .x11 = regs .x12)
    (h : (Model.TM.sumcheck cl deg eqs).run t = some ((pt, c), t')) :
    Rv64mc.Spec.Multilinear.FreshVecE env M' m' S pt ∧ m'.getMem (S + 24#64) = (Model.limbs c).1 ∧
      m'.getMem (S + 32#64) = (Model.limbs c).2 ∧ TranscriptAt env m' (regs .x12) t' := by
  unfold ScbPostF at hQ
  obtain ⟨-, hQ, hd⟩ := hQ
  unfold Sumcheck.Post at hQ
  rw [hd, h] at hQ
  obtain ⟨hV, ⟨h0, h1⟩, hT⟩ := hQ
  rw [e10] at hV h0 h1
  rw [e11] at hT
  simp only [Layouts.VecEE.f0, Layouts.VecEE.f1, Layouts.E.c0, Layouts.E.c1, BitVec.add_assoc,
    BitVec.reduceAdd, BitVec.add_zero] at hV h0 h1
  exact ⟨hV, h0, h1, hT⟩

/-- **`sumcheck` returned `Err`**: the slot's first word the niche. -/
theorem sc_noneF {t : Model.TState} {cl : E} {deg : Nat} {eqs : List (Option E)} {r r' : Reg → Word}
    {M' m' : MachineState} {S : Word} (hQ : ScbPostF env ret top regs m t cl deg eqs r M' r' m') (e10 : r .x10 = S)
    (h : (Model.TM.sumcheck cl deg eqs).run t = none) : m'.getMem S = 18446744073709551615#64 := by
  unfold ScbPostF at hQ
  obtain ⟨-, hQ, hd⟩ := hQ
  unfold Sumcheck.Post at hQ
  rw [hd, h] at hQ
  rw [e10] at hQ
  simpa only [Layouts.ResultVecEE.tagOffset, Layouts.ResultVecEE.Err.tag, BitVec.add_zero] using hQ

end Rv64mc.Proof.Bus.BusBalW.Mid
