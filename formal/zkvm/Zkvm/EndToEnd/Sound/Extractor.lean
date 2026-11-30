/-
  Zkvm.EndToEnd.Sound.Extractor

  The halting run of a witness's memory image, for the agreement-set extractor; the extracted
  runs it is proved against are `Snark/Compiler/FiatShamir/Rom/Runs.lean`'s.
-/

module

import Zkvm.EndToEnd.Sound.Theorem
import Zkvm.EndToEnd.Front.LayoutBridgeB
import Zkvm.Piop.LeanIsa.Read
import Zkvm.EndToEnd.Errors
import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import Zkvm.Extraction.Defs
public import Zkvm.FiatShamir.WithHash
import Zkvm.FiatShamir.WithHashBridge
public import Zkvm.EndToEnd.Front.LayoutInstance
public import Snark.FiatShamir.Compile.Rom.History
public import Snark.Compiler.FiatShamir.Rom.Runs
public import ArkLib.Data.CodingTheory.HiddenDerivative.Parameters.Johnson.FiniteBounds
public import ArkLib.Data.CodingTheory.ReedSolomon
public import CompPoly.Univariate.Lagrange
public import Mathlib.Tactic

/-!
# The witness's memory image

* `haltingRun_imageOf`: the specification's memory image is the witness's (`imageOf`).
* `haltingRun_valid`: a witness representing a valid execution has its image's halting run.

The extracted runs of the compiled verifier are `Snark/Compiler/FiatShamir/Rom/Runs.lean`'s.
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/- The enumerations of `Digest256` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

variable {prog : LeanIsaProgram} {input : PublicInput}

/-! ## The memory image -/

/-- Halting runs of equal images are equal. -/
theorem haltingRun_congr {κ κ' : ℕ} (L : MemoryImage κ) (L' : MemoryImage κ') (e : κ = κ')
    (hL : ∀ i : Fin (2 ^ κ), L i = L' (Fin.cast (congrArg (2 ^ ·) e) i)) :
    Extraction.haltingRun prog L = Extraction.haltingRun prog L' := by
  subst e
  have : L = L' := funext hL
  rw [this]

/-- An entry read with a default inside the vector. -/
theorem getD_eq {n : ℕ} (v : Vector K n) {i j : ℕ} (hij : i = j) (h : i < n) :
    v[i] = v.getD j 0 := by
  subst hij
  simp [Vector.getD, h]

/-- A cell of a memory column is the stack's cell at the column's placement. -/
theorem cell_memCol (s : Sizes) (q : Column (leanIsaμ prog s)) (j : Fin 3)
    (x : Fin (2 ^ s.logMem)) :
    cell prog s q (memCol j) x =
      q.values.getD (((verifierLayout prog s).placement j).index + x) 0 := by
  have hp := placement_committed prog s (memCol j) (not_isVirtual_memCol j)
  rw [refCol_memCol] at hp
  rw [hp]
  have h := column_committed prog s q (memCol j) (not_isVirtual_memCol j) x
  exact h.trans (getD_eq _ (Nat.add_comm _ _) _)

/-- **The specification's memory image is the witness's**: their halting runs agree. -/
theorem haltingRun_imageOf (s : Sizes) (hs : s.logMem ≤ maxLogMem)
    (q : Column (leanIsaμ prog s)) :
    Extraction.haltingRun prog (imageOf (witnessOf prog s q).data).2 =
      Extraction.haltingRun prog
        (Extraction.memoryImage (verifierLayout prog s) (q.values : Vector K (2 ^ _))) := by
  have hrows : memRows (witnessOf prog s q).data = LeanIsa.imageRows prog s q :=
    memRows_witnessOf prog s q (lt_of_le_of_lt hs (by decide))
  have hκ : (imageOf (witnessOf prog s q).data).1 = s.logMem := by
    simp only [imageOf, hrows, LeanIsa.imageRows, Array.size_ofFn,
      Nat.log_pow (by norm_num : 1 < 2)]
    exact min_eq_left hs
  refine haltingRun_congr _ _ hκ fun i ↦ ?_
  simp only [imageOf, hrows]
  have hi : (i : ℕ) < (LeanIsa.imageRows prog s q).size := by
    rw [LeanIsa.imageRows, Array.size_ofFn]; exact lt_of_lt_of_eq i.isLt (by rw [hκ])
  rw [Array.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  simp only [LeanIsa.imageRows, Array.getElem_ofFn, Extraction.memoryImage]
  exact congrArg₂ E.ofLimbs (cell_memCol s q 0 _) (cell_memCol s q 1 _)

/-- A witness representing a valid execution within the limits has its image's halting run, valid
and within the limits. -/
theorem haltingRun_valid {κw : ℕ} {w : Air.Flat.EnsembleWitness (leanIsaEnsemble prog κw)}
    {t : Execution prog}
    (hrep : AssignmentRepresents w t) (hv : ValidExecution prog input t) (hl : WithinLimits t) :
    ∃ t', Extraction.haltingRun prog (imageOf w.data).2 = some t' ∧
      ValidExecution prog input t' ∧ WithinLimits t' := by
  obtain ⟨κ, image, steps⟩ := t
  obtain ⟨hκ, himage, -⟩ := hrep
  generalize imageOf w.data = p at hκ himage ⊢
  obtain ⟨κ', image'⟩ := p
  dsimp only at hκ himage ⊢
  subst hκ
  obtain rfl : image' = image := funext fun i ↦ himage i i.isLt
  have h : ∃ n, Semantics.run prog image' n Registers.initial = some (Registers.final prog) :=
    ⟨steps, hv.2⟩
  rcases hh : Extraction.haltingRun prog image' with _ | t'
  · simp [Extraction.haltingRun, h] at hh
  · simp only [Extraction.haltingRun, h, ↓reduceDIte, Option.some.injEq] at hh
    subst hh
    exact ⟨_, rfl, ⟨hv.1, by dsimp only; convert Nat.find_spec h using 3⟩, hl⟩

end
end LeanVM.Protocol.EndToEnd.Sound
