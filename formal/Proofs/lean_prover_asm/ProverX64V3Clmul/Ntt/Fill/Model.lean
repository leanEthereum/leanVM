module

public import ProverX64V3Clmul.Ntt.Fill.Contract
public import ProverAsm.Model.Ntt.Drivers.Gathered

/-!
# `Stage::fill`'s words are the model's

`fillWord_stageFill`: on a gathered pass `gp`, with the message `msg`'s words in memory as their lanes, the
word the machine writes at `64 i + j` (`fillWord`) is the model's `stageFill gp msg nLanes tb o i j` (lane
`8 o + j % 8` of row `8 tb + j / 8 + i · step`), the stage's `t0 = 8 tb`, `log_step = gp.logStep`,
`msg_rows = gp.B`, `row_words = gp.numNtts`.
-/

namespace ProverX64V3Clmul.Ntt.Fill

open LeanVM.Parameters ProverAsm.Model.Ntt

@[expose] public section

/-- The `Stage` of a gathered pass over the message at `P` of `L` words, `nLanes` lane blocks. -/
def stageOf (gp : Gathered) (P : BitVec 64) (L nLanes : Nat) : Stage :=
  ⟨P, L, nLanes, gp.logStep, gp.B, gp.numNtts⟩

/-- A message's word `w` as the machine reads it: its lane, zero past the end. -/
def msgWord (msg : Array K) (w : Nat) : BitVec 64 := (msg.getD w 0).lane.toBitVec

theorem fillWord_stageFill (gp : Gathered) (msg : Array K) (P : BitVec 64) (L nLanes tb o i : Nat) {j : Nat}
    (hj : j < 64) (h0 : (0 : K).lane = 0) :
    fillWord (stageOf gp P L nLanes) (msgWord msg) (8 * tb) o i j =
      (stageFill gp msg nLanes tb o i j).lane.toBitVec := by
  have h8 : j / 8 % 8 = j / 8 := Nat.mod_eq_of_lt (by omega)
  simp only [fillWord, stageOf, stageFill, laneWord, Gathered.step, msgWord, h8]
  by_cases h : 8 * o + j % 8 < gp.numNtts - nLanes
  · simp only [h, ↓reduceIte, h0]
    rfl
  · simp only [h, ↓reduceIte]

end

end ProverX64V3Clmul.Ntt.Fill
