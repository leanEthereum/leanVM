/-
  Rv64mc.Proof.Transcript.TranscriptFrameW

  A caller's transcript survives a callee's memory frame. `TranscriptAt.frameF` (`Spec/Transcript/Repr.lean`) keeps
  it across a call that names no `out`; the callees of the transcript's users write a result slot (`concat`'s header,
  `alloc`'s nothing, `memcpy`'s block), so this is the same with any `out` apart from the transcript's footprint and
  its proof's, and at or above `NEXT` (a slot in the caller's frame, or a block the call allocates). The transcript is
  the caller's (at or above the callee's stack top), its proof allocated before the call or in a caller's frame, so
  the frame keeps both (`Frame.keeps_above`, `Frame.keeps_live`) and everything the proof points to, below `NEXT`
  (`HeapKept.of_frame`).

  ## Main results

  * `TranscriptAt.frameO`: the transcript kept across a frame with `out` apart from it
  * `TranscriptAt.frameS`: the same from `NextScalar.SlotArgs`' facts at the caller's entry, for a callee from a
    lower stack top
-/

import Rv64mc.Spec.Transcript.NextScalar

namespace Rv64mc.Spec.Transcript

open RiscvZkvm.Rv64

variable {env : Env} {m m' : MachineState}

/-- **A transcript in a caller's frame is kept by a call whose `out` misses it**: `out` apart from the transcript's
    `360` bytes and its proof's `48`, and at or above `NEXT`; the proof allocated before the call or at or above its
    stack top. -/
theorem TranscriptAt.frameO {top a : Word} {out : Word → Prop} {t : Model.TState} (ht : TranscriptAt env m a t)
    (hf : env.Frame top out m m') (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (ha : InFrame top a Layouts.Transcript.byteSize)
    (hq : ProofSafe env m top a)
    (hout : ∀ b, out b → (env.next m).toNat ≤ b.toNat ∧ ¬ InRange a Layouts.Transcript.byteSize b ∧
      ¬ InRange (proofAddr m a) Layouts.Proof.byteSize b) :
    TranscriptAt env m' a t := by
  have hh := HeapKept.of_frame hf hnx fun b h => (hout b h).1
  refine ht.keep ha.2 (Env.Frame.keeps_above hf hlim ha.1 fun b hb h => (hout b h).2.1 hb) ?_ hh
  rcases hq with hq | hq
  · exact hh.keeps hq
  · exact Env.Frame.keeps_above hf hlim hq fun b hb h => (hout b h).2.2 hb

/-- **`TranscriptAt.frameO` at a callee below a caller's entry**: the transcript and its proof as
    `NextScalar.SlotArgs` places them at the caller's entry (`m0`, stack pointer `top`), the proof's address and
    `NEXT` read in `m` no lower, the callee's stack top `top'` at or below `top`. -/
theorem TranscriptAt.frameS {top top' a : Word} {out : Word → Prop} {t : Model.TState} {m0 : MachineState}
    (ht : TranscriptAt env m a t) (hf : env.Frame top' out m m') (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat ≤ top'.toNat) (htop : top'.toNat ≤ top.toNat)
    (ha : InFrame top a Layouts.Transcript.byteSize) (hq : ProofSafe env m0 top a)
    (hpa : proofAddr m a = proofAddr m0 a) (hn0 : (env.next m0).toNat ≤ (env.next m).toNat)
    (hout : ∀ b, out b → (env.next m).toNat ≤ b.toNat ∧ ¬ InRange a Layouts.Transcript.byteSize b ∧
      ¬ InRange (proofAddr m a) Layouts.Proof.byteSize b) :
    TranscriptAt env m' a t := by
  refine ht.frameO hf hnx hlim ⟨by have := ha.1; omega, ha.2⟩ ?_ hout
  unfold ProofSafe at hq ⊢
  rw [hpa]
  rcases hq with hq | hq
  · exact .inl (by unfold Env.Live at hq ⊢; omega)
  · exact .inr (by omega)

end Rv64mc.Spec.Transcript

/-- info: 'Rv64mc.Spec.Transcript.TranscriptAt.frameO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Spec.Transcript.TranscriptAt.frameO

/-- info: 'Rv64mc.Spec.Transcript.TranscriptAt.frameS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Spec.Transcript.TranscriptAt.frameS
