/-
  Rv64mcFaithful.ProofF.Transcript.NextScalar

  **`verifier::transcript::Transcript::next_scalar` keeps its contract** (`NextScalarC`,
  `Shared/Contracts/Transcript.lean`) on any program holding its faithful template (74 instructions at `0x80010670`,
  a frame of 48 bytes), from `Sponge::duplex`'s (`DuplexC`) and `panic_fmt`'s (`AbortsH`): the entry's facts as
  numbers (`Fx`, from `TranscPre` and the slot's), the entry to the cut at label 31 (`entry_ok`, `Entry.lean`), the push
  and the return (`push_ok`, `Push.lean`). `absorb`'s bounds check is never reached: the queue has room at the cut.

  ## Main results

  * `fx_of`, `total`
-/

import Rv64mcFaithful.ProofF.Transcript.NextScalar.Entry
import Rv64mcFaithful.ProofF.Transcript.NextScalar.Push

namespace Rv64mc.ProofF.Transcript.NextScalar

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters
open Rv64mc.ProofF.Shared
open Rv64mc.GenF.Verifier.Transcript.Transcript.NextScalar (Link tmpl)

/-- **The entry's facts as numbers**, from `TranscPre` and the slot's `DstOk`, alignment and apartness. -/
theorem fx_of {env : EnvH} {top : Word} {regs : Reg → Word} {m : MachineState} {t : Model.TState}
    {bs : List Heap.Llff.Hole} (hW : WindowsH env top m) (hroom : env.stackLimit.toNat + 48 ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (h2 : regs .x2 = top) (hP : TranscPre env (regs .x2) (regs .x11) t bs m)
    (hdS : DstOk env (regs .x2) (regs .x10) GenF.Layouts.ResultE.byteSize) (hs8 : (regs .x10).toNat % 8 = 0)
    (hapA : Apart (regs .x10) GenF.Layouts.ResultE.byteSize (regs .x11) GenF.Layouts.Transcript.byteSize)
    (hapQ : Apart (regs .x10) GenF.Layouts.ResultE.byteSize (proofAddr m (regs .x11)) GenF.Layouts.Proof.byteSize)
    (hapB : ∀ b ∈ bs, Apart (BitVec.ofNat 64 b.addr) b.size (regs .x10) GenF.Layouts.ResultE.byteSize) :
    Fx env top regs m t bs := by
  obtain ⟨hT, hdA, hrQ, hbA⟩ := hP
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have ha8 := hT.aligned
  have hq8 := hT.proof.aligned
  have hqn := hT.proof.nowrap
  have hpa := hT.proof_apart
  rw [h2] at hdA hrQ hdS
  unfold DstOk at hdA hdS
  unfold Apart at hapA hapQ
  simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.ResultE.byteSize, GenF.Layouts.Proof.byteSize]
    at hdA hdS hapA hapQ hqn hpa
  rcases hrQ with h0 | ⟨hqw, hqs⟩
  · simp at h0
  rw [inWindow_iff, BitVec.toNat_ofNat] at hqw
  simp only [GenF.Layouts.Proof.byteSize] at hqw hqs
  have hqw' := hqw
  rw [Nat.mod_eq_of_lt (by omega)] at hqw'
  have hbs : ∀ b ∈ bs, b.addr < 2 ^ 64 := fun b hb => by
    have := hT.proof.heap b hb; unfold InHeapB at this; omega
  refine ⟨hT, hW, hroom, hal, ha8, by omega, by omega, hs8, by omega, by omega, by omega, hq8,
    by unfold proofAddr at hqw' hq8; simp only [GenF.Layouts.Transcript.proof] at hqw' hq8; omega,
    by unfold proofAddr at hqs hq8; simp only [GenF.Layouts.Transcript.proof] at hqs hq8; omega,
    by unfold proofAddr at hapQ; exact hapQ.symm, by unfold proofAddr at hpa; exact hpa, fun b hb => ?_⟩
  · have h1 := hbA b hb
    have h3 := hapB b hb
    unfold Apart at h1 h3
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hbs b hb)] at h1 h3
    simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.ResultE.byteSize] at h1 h3
    exact ⟨h1, h3⟩

/-- **`Transcript::next_scalar` keeps its contract**, with `48` bytes of frame above `duplex`'s and `panic_fmt`'s
needs. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needD needA need : Nat} (hdup : DuplexC env p L.duplex.idx needD)
    (habort : AbortsH env p L.panicFmt.idx needA) (hnD : 48 + needD ≤ need) (hnA : 48 + needA ≤ need) :
    NextScalarC env p i need := by
  intro t bs Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨h1, h2⟩, hstk, hst, ⟨hP, hdS, hs8, hapA, hapQ, hapB⟩, hal⟩, hW⟩ := hpre
  have F := fx_of hW (by omega) hal h2 hP hdS hs8 hapA hapQ hapB
  exact entry_ok hp hL hdup habort F (by omega) (by omega) h1 h2 hst hstop hk
    fun _ _ _ hM => push_ok hp F h2 hk hM

end Rv64mc.ProofF.Transcript.NextScalar

/-- info: 'Rv64mc.ProofF.Transcript.NextScalar.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Transcript.NextScalar.total
