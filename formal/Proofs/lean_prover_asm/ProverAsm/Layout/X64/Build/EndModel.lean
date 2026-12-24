module

public import ProverAsm.Layout.X64.Build.Link4

/-!
# `build`'s witness from S4's model buffers

`build_bufsEnd`: when S4's model buffers are `build`'s up to `place` (`Link4`), `build`'s witness is the buffers after
the tables' fills, the memory image and the bytecode counters (`bufsEnd`), each slot written.
-/

namespace ProverAsm.Layout.X64.Build

open ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Columns (Bufs Win build fillTables fillMemorySmall fillMemoryLarge fillBytecode
  gPowers block StackWitness)

@[expose] public section

/-- `build`'s memory image on the buffers `b`: the small fill below a block of cells, else the large one in chunks
of `chunk`. -/
def memFillB (chunk : Nat) (b : Bufs) (wins : Array Win) (a : BuildArgs) : Bufs :=
  if a.run.mem.len < block then fillMemorySmall b wins (gPowers a.run.span) a.run.mem
  else fillMemoryLarge chunk b wins (gPowers a.run.span) a.run.mem

/-- **The buffers at the build's end**: S4's after the tables' fills, the memory image and the bytecode
counters. -/
def bufsEnd (chunk : Nat) (M : Model4) (a : BuildArgs) : Bufs :=
  fillBytecode (memFillB chunk (fillTables M.b M.wins M.fill) M.wins a) M.wins (gPowers a.run.span)
    a.run.bytecodeCount

/-- **`build`'s witness is `bufsEnd`'s slots**, given S4's model buffers are `build`'s up to `place`. -/
theorem build_bufsEnd {a : BuildArgs} {M : Model4} (hL : Link4 a M) {chunk : Nat} {w : StackWitness}
    (hw : build chunk a.fill a.run a.stackLayout = some w) :
    (bufsEnd chunk M a).q.mapM id = some w.q ∧ (bufsEnd chunk M a).words.mapM (·.mapM id) = some w.words ∧
      (bufsEnd chunk M a).inputs.mapM (·.mapM id) = some w.inputs := by
  obtain ⟨hf, qLen, b, wins, hc, hs, hle, hwins, hp⟩ := hL
  simp only [bufs0, stepsOf] at hs hle hwins hp
  unfold build at hw
  simp only [hc, bind, pure, Option.bind] at hw
  simp only [hs, Nat.not_lt.mpr hle, ↓reduceIte] at hw
  simp only [← hwins, hp, ← hf] at hw
  split at hw
  · simp at hw
  · unfold bufsEnd memFillB
    generalize Array.mapM id (fillBytecode _ _ _ _).q = oq at hw ⊢
    generalize Array.mapM (fun x => Array.mapM id x) (fillBytecode _ _ _ _).words = ow at hw ⊢
    generalize Array.mapM (fun x => Array.mapM id x) (fillBytecode _ _ _ _).inputs = oi at hw ⊢
    rcases oq with _ | q <;> rcases ow with _ | ws <;> rcases oi with _ | is <;> simp at hw
    subst hw
    exact ⟨rfl, rfl, rfl⟩

end

end ProverAsm.Layout.X64.Build
