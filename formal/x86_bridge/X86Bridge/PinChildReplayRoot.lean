module

public import X86Bridge.PinChildReplayRel

/-!
# C3: the root and its out-of-domain sample

After the announced sizes, `verifier::replay` reads the stack's root (`skip_scalars(2)`), grinds before the
out-of-domain point (`grind_check(OOD_GRINDING_BITS)`), samples the point (`skip_samples(stack_log)`) and reads its
value (`next_scalar`). `rootX` is that run in `NewCall0CModel.rpl`, `rootF` in `Replay.replay`; `root_agr`: on
related states with no challenge waiting they agree, and leave none waiting. The grind alone is `gr_agr`
(`PinChildReplayRel`).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.FvEntry.Replay
open X86.Pilot.NewCall0CModel (ns skS gr)

/-- The root and its OOD sample in `NewCall0CModel.rpl`, at `stack_log` `sl`. -/
def rootX (z : X86.Pilot.RVKc.Strm) (sl : Nat) (x : WS) : Option WS :=
  (skS z 2 x).bind fun x => (gr z 15 x).bind fun x => ns z (X86.Model.Sponge.skip sl x.1, x.2)

/-- The root and its OOD sample in `Replay.replay`. -/
def rootF (sl : ℕ) : ReplayM Unit := do
  skipScalars 2
  grindCheck Whir.oodGrindingBits
  skipSamples sl
  let _ ← nextScalar

theorem rootF_run (sl : ℕ) (t : Transcript) : (rootF sl).run t =
    (skipScalars 2).run t >>= fun p => (grindCheck 15).run p.2 >>= fun p => (skipSamples sl).run p.2 >>=
      fun p => nextScalar.run p.2 >>= fun p => pure ((), p.2) := by
  simp only [rootF, StateT.run_bind, StateT.run_pure]
  rfl

/-- **C3: the root and the OOD sample agree**, a sample at least (`stack_log ≥ 16`). -/
theorem root_agr {z : X86.Pilot.RVKc.Strm} {S : List E} {O : List (List Opening)} {x : WS} {t : Transcript}
    (hz : ZRel z S) (h : RRel S O x t) (hg : x.1.ground = none) {sl : Nat} (hsl : 0 < sl) :
    Agr (fun y q => RRel S O y q.2 ∧ y.1.ground = none) (rootX z sl x) ((rootF sl).run t) := by
  rw [rootF_run, rootX]
  refine (skS_agr hz 2 h hg).bind fun y q ⟨hr, hgy, _⟩ => (gr_agr hz hr hgy 15).bind fun w q' ⟨hr', _⟩ => ?_
  show Agr _ ((some (X86.Model.Sponge.skip sl w.1, w.2)).bind (ns z)) _
  refine (skip_agr sl hr').bind fun v q'' ⟨hv, hve⟩ => ?_
  have hgv : v.1.ground = none := by rw [hve]; exact ground_skip _ _ hsl
  exact (ns_agr hz hv hgv).map_right fun a b ⟨_, h1, h2, _⟩ => ⟨h1, h2⟩

end X86Bridge.Pin

end
