/-
  Rv64mc.Proof.Transcript.SampleLemmas

  For `Sponge::sample`'s proof: the ground's tag says whether a challenge waits (`ground_tag`); with one it is
  returned, without one the sponge is permuted and its first two lanes returned (`sample_none`, `sample_some`,
  `with_none`); and the lanes and the challenge at the addresses the code reads them (`lanes01`, `challenge_at`).
-/

import Rv64mc.Proof.Transcript.Common
import Rv64mc.Model.Extra.Transcript
import Rv64mc.Tactic.Sym

namespace Rv64mc.Proof.Transcript.Sample

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript
open Rv64mc.Proof.Transcript

/-- The ground's tag, `0` or `1`, says whether a challenge waits. -/
theorem ground_tag {m : MachineState} {a : Word} {r : Model.SpongeRust} (h : SpongeAt m a r) :
    (m.getMem a &&& 1#64 = 0#64 ∧ r.ground = none) ∨
      ∃ e, m.getMem a &&& 1#64 ≠ 0#64 ∧ r.ground = some e ∧ m.getMem (a + 8#64) = (Model.limbs e).1 ∧
        m.getMem (a + 16#64) = (Model.limbs e).2 := by
  have hg := h.ground
  cases hr : r.ground with
  | none =>
    rw [hr] at hg
    simp only [OptionEAt, Gen.Layouts.Sponge.ground, Gen.Layouts.OptionE.tagOffset, Gen.Layouts.OptionE.None.tag] at hg
    rw [show a + BitVec.ofNat 64 0 + BitVec.ofNat 64 0 = a by simp] at hg
    exact Or.inl ⟨by rw [hg]; rfl, rfl⟩
  | some e =>
    rw [hr] at hg
    simp only [OptionEAt, EAt, Gen.Layouts.Sponge.ground, Gen.Layouts.OptionE.tagOffset, Gen.Layouts.OptionE.Some.tag,
      Gen.Layouts.OptionE.Some.f0, Gen.Layouts.E.c0, Gen.Layouts.E.c1] at hg
    rw [show a + BitVec.ofNat 64 0 + BitVec.ofNat 64 0 = a by simp,
      show a + BitVec.ofNat 64 0 + BitVec.ofNat 64 8 + BitVec.ofNat 64 0 = a + 8#64 by simp,
      show a + BitVec.ofNat 64 0 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = a + 16#64 by
        simp [BitVec.add_assoc]] at hg
    exact Or.inr ⟨e, by rw [hg.1]; decide, rfl, hg.2.1, hg.2.2⟩

theorem sample_none {r : Model.SpongeRust} (hg : r.ground = none) :
    r.sample = (Model.challengeRust r.duplex.state, r.duplex) := by
  simp [Model.SpongeRust.sample, hg]

theorem sample_some {r : Model.SpongeRust} {e : E} (hg : r.ground = some e) :
    r.sample = (e, { r with ground := none }) := by
  simp [Model.SpongeRust.sample, hg]

theorem with_none {r : Model.SpongeRust} (hg : r.ground = none) : { r with ground := none } = r := by
  cases r; simp_all

/-- Lanes `0` and `1` of a sponge's state, at the addresses the code reads them. -/
theorem lanes01 {m : MachineState} {a : Word} {r : Model.SpongeRust} (h : SpongeAt m a r) :
    m.getMem (a + 24#64) = r.state.getD 0 0 ∧ m.getMem (a + 32#64) = r.state.getD 1 0 := by
  have hl := h.inv.1
  have h0 := h.state.2 0 (by omega)
  have h1 := h.state.2 1 (by omega)
  simp only [Gen.Layouts.Sponge.state] at h0 h1
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  exact ⟨by simpa using h0, by rw [← h1, BitVec.add_assoc]; rfl⟩

/-- The challenge a permuted sponge gives, at the addresses the code reads its lanes. -/
theorem challenge_at {m : MachineState} {a : Word} {r : Model.SpongeRust} (h : SpongeAt m a r) :
    m.getMem (a + 24#64) = (Model.limbs (Model.challengeRust r.state)).1 ∧
      m.getMem (a + 32#64) = (Model.limbs (Model.challengeRust r.state)).2 := by
  rw [Model.limbs_challengeRust]; exact lanes01 h

end Rv64mc.Proof.Transcript.Sample
