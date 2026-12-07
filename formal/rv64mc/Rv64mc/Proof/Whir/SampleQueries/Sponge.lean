/-
  Rv64mc.Proof.Whir.SampleQueries.Sponge

  What `sample_queries`' inlined `Sponge::sample` reads and writes of the sponge (`Spec.Transcript.SpongeAt`): the
  ground's tag word and limbs, the state's first two lanes, and the store of `None`'s tag (`ground.take()`).

  ## Main results

  * `tag_some`, `tag_none`, `lanes01`, `ground_none`
-/

import Rv64mc.Proof.Whir.SampleQueries.Defs

namespace Rv64mc.Proof.Whir.SampleQueries

open RiscvZkvm.Rv64 Rv64mc.Spec.Transcript

variable {m : MachineState} {a : Word} {r : Model.SpongeRust}

/-- The ground `Some c`: tag `1`, then `c`'s limbs. -/
theorem tag_some (hS : SpongeAt m a r) {c : LeanVM.Parameters.E} (hg : r.ground = some c) :
    m.getMem a = 1#64 ∧ m.getMem (a + 8#64) = (Model.limbs c).1 ∧ m.getMem (a + 16#64) = (Model.limbs c).2 := by
  have h := hS.ground
  rw [hg] at h
  simp only [OptionEAt, EAt, Gen.Layouts.Sponge.ground, Gen.Layouts.OptionE.tagOffset, Gen.Layouts.OptionE.Some.f0,
    Gen.Layouts.OptionE.Some.tag, Gen.Layouts.E.c0, Gen.Layouts.E.c1, BitVec.add_zero] at h
  refine ⟨h.1, h.2.1, ?_⟩
  rw [← h.2.2, BitVec.add_assoc]; rfl

/-- The ground `None`: tag `0`. -/
theorem tag_none (hS : SpongeAt m a r) (hg : r.ground = none) : m.getMem a = 0#64 := by
  have h := hS.ground
  rw [hg] at h
  simpa [OptionEAt, Gen.Layouts.Sponge.ground, Gen.Layouts.OptionE.tagOffset, Gen.Layouts.OptionE.None.tag] using h

/-- The state's lanes `0` and `1`, at `24` and `32`. -/
theorem lanes01 (hS : SpongeAt m a r) :
    m.getMem (a + 24#64) = r.state.getD 0 0 ∧ m.getMem (a + 32#64) = r.state.getD 1 0 := by
  have h := hS.state
  have hl := hS.inv.1
  simp only [Gen.Layouts.Sponge.state] at h
  obtain ⟨-, hw⟩ := h
  refine ⟨?_, ?_⟩
  · have := hw 0 (by omega)
    simp only [Nat.mul_zero, BitVec.add_zero] at this
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact this
  · have := hw 1 (by omega)
    rw [List.getD_eq_getElem _ _ (by omega), ← this, BitVec.add_assoc]; rfl

/-- **`ground.take()`**: `None`'s tag stored over the ground's tag leaves the sponge with its ground `None`. -/
theorem ground_none (hS : SpongeAt m a r) :
    SpongeAt (m.setMem a 0#64) a { r with ground := none } := by
  have get : ∀ k, 8 ≤ k → k + 8 ≤ 328 →
      (m.setMem a 0#64).getMem (a + BitVec.ofNat 64 k) = m.getMem (a + BitVec.ofNat 64 k) := fun k h1 h2 =>
    MachineState.getMem_setMem_ne fun e => by
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega
  have add : ∀ j k, a + BitVec.ofNat 64 j + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (j + k) := fun j k => by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  obtain ⟨hal, hi, hst, hp, hn, -⟩ := hS
  simp only [PendingAt, EAt, pendingSlot, pendingTag, Gen.Layouts.Sponge.state, Gen.Layouts.Sponge.pending,
    Gen.Layouts.Sponge.n_pending, Gen.Layouts.E.c0, Gen.Layouts.E.c1, Gen.Layouts.E.byteSize] at hst hp hn
  refine ⟨hal, hi, ⟨hst.1, fun k hk' => ?_⟩, fun k hk' => ?_, ?_, ?_⟩
  · have := hi.1; dsimp only at hk' ⊢
    simp only [Gen.Layouts.Sponge.state]; rw [add, get _ (by omega) (by omega), ← add]; exact hst.2 k hk'
  · have hk4 : k < 4 := by have := hi.2.2; simp at hk'; omega
    obtain ⟨⟨h0, h1⟩, h2⟩ := hp k hk'
    simp only [EAt, pendingSlot, pendingTag, Gen.Layouts.Sponge.pending, Gen.Layouts.Sponge.n_pending, Gen.Layouts.E.c0,
      Gen.Layouts.E.c1, Gen.Layouts.E.byteSize]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [add, add, get _ (by omega) (by omega), ← add, ← add]; exact h0
    · rw [add, add, get _ (by omega) (by omega), ← add, ← add]; exact h1
    · rw [add, get _ (by omega) (by omega), ← add]; exact h2
  · simp only [Gen.Layouts.Sponge.n_pending]; rw [get _ (by decide) (by decide)]; exact hn
  · simp only [OptionEAt, Gen.Layouts.Sponge.ground, Gen.Layouts.OptionE.tagOffset, Gen.Layouts.OptionE.None.tag,
      BitVec.add_zero, MachineState.getMem_setMem_eq]

end Rv64mc.Proof.Whir.SampleQueries
