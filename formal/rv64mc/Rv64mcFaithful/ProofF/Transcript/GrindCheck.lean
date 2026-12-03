/-
  Rv64mcFaithful.ProofF.Transcript.GrindCheck

  **`verifier::transcript::Transcript::grind_check` keeps its contract** (`GrindCheckC`,
  `Shared/Contracts/Transcript.lean`) on any program holding its faithful template (88 instructions at `0x80010510`,
  a frame of 48 bytes), from `Sponge::duplex`'s (`DuplexC`) and `panic_fmt`'s (`AbortsH`): the entry's facts as
  numbers (`Fx`, from `TranscPre`), the entry to the cut at label 31 (`entry_ok`, `Entry.lean`),
  `absorb_nonce` (`push_ok`, `Push.lean`), the challenge kept and the mask tested (`tail_ok`, `Tail.lean`).
  `absorb`'s bounds check is never reached: the queue has room at the cut.

  ## Main results

  * `fx_of`, `total`
-/

import Rv64mcFaithful.ProofF.Transcript.GrindCheck.Entry
import Rv64mcFaithful.ProofF.Transcript.GrindCheck.Push
import Rv64mcFaithful.ProofF.Transcript.GrindCheck.Tail

namespace Rv64mc.ProofF.Transcript.GrindCheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters
open Rv64mc.ProofF.Shared
open Rv64mc.GenF.Verifier.Transcript.Transcript.GrindCheck (Link tmpl)

/-- **The entry's facts as numbers**, from `TranscPre` and the grind's bound. -/
theorem fx_of {env : EnvH} {top : Word} {regs : Reg → Word} {m : MachineState} {t : Model.TState}
    {bs : List Heap.Llff.Hole} (hW : WindowsH env top m) (hroom : env.stackLimit.toNat + 48 ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (h2 : regs .x2 = top) (hP : TranscPre env (regs .x2) (regs .x10) t bs m)
    (hbits : (regs .x11).toNat < 2 ^ 32) : Fx env top regs m t bs := by
  obtain ⟨hT, hdA, hrQ, hbA⟩ := hP
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have ha8 := hT.aligned
  have hq8 := hT.proof.aligned
  have hqn := hT.proof.nowrap
  have hpa := hT.proof_apart
  rw [h2] at hdA hrQ
  unfold DstOk at hdA
  simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Proof.byteSize] at hdA hqn hpa
  rcases hrQ with h0 | ⟨hqw, hqs⟩
  · simp at h0
  rw [inWindow_iff, BitVec.toNat_ofNat] at hqw
  simp only [GenF.Layouts.Proof.byteSize] at hqw hqs
  have hqw' := hqw
  rw [Nat.mod_eq_of_lt (by omega)] at hqw'
  have hbs : ∀ b ∈ bs, b.addr < 2 ^ 64 := fun b hb => by
    have := hT.proof.heap b hb; unfold InHeapB at this; omega
  refine ⟨hT, hW, hroom, hal, ha8, by omega, by omega, hq8,
    by unfold proofAddr at hqw' hq8; simp only [GenF.Layouts.Transcript.proof] at hqw' hq8; omega,
    by unfold proofAddr at hqs hq8; simp only [GenF.Layouts.Transcript.proof] at hqs hq8; omega,
    by unfold proofAddr at hpa; exact hpa, fun b hb => ?_, hbits⟩
  have h1 := hbA b hb
  unfold Apart at h1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hbs b hb)] at h1
  simpa only [GenF.Layouts.Transcript.byteSize] using h1

/-- **`Transcript::grind_check` keeps its contract**, with `48` bytes of frame above `duplex`'s and `panic_fmt`'s
needs. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needD needA need : Nat} (hdup : DuplexC env p L.duplex.idx needD)
    (habort : AbortsH env p L.panicFmt.idx needA) (hnD : 48 + needD ≤ need) (hnA : 48 + needA ≤ need) :
    GrindCheckC env p i need := by
  intro t bs Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨h1, h2⟩, hstk, hst, ⟨hP, hbits⟩, hal⟩, hW⟩ := hpre
  have F := fx_of hW (by omega) hal h2 hP hbits
  exact entry_ok hp hL hdup habort F (by omega) (by omega) h1 h2 hst hstop hk
    fun _ _ _ hM => push_ok hp hL hdup F h2 (by omega) (fun _ _ hT' => tail_ok hp F h2 hk hT') hM

end Rv64mc.ProofF.Transcript.GrindCheck

/-- info: 'Rv64mc.ProofF.Transcript.GrindCheck.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Transcript.GrindCheck.total
