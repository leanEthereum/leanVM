/-
  LeanVM.Guest.B1.Sig.KeyStreamHonest

  A key's rows hold over the hinted stream.
-/

module

public import LeanVM.Guest.B1.Sig.KeyStream
public import LeanVM.Guest.B1.Sig.KeyStreamHint
public import LeanVM.Guest.B1.Sig.ChainRows
import Mathlib.Data.List.GetD

/-!
# A key's rows, honestly

`streamHash_hinted`: when a key's stream is `Prover.keyStream`'s of its values, the words before it
hold its prefix `P ‖ ADRS`, the states between its blocks are those of its input and its output the
word of the input's hash, `stream_hash`'s rows hold. `streamCells_hinted`: value `i`'s words in that
stream, where the hash making it writes them.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Ref LeanVM.Core.Value.Keccak

@[expose] public section

variable {X : Type} {rd : Reader} {ρ : X → E}

/-- **Value `i`'s words in the hinted stream.** -/
theorem streamCells_hinted {st : ℕ → Tm X} {values : List (List UInt8)}
    (hv : ∀ v ∈ values, v.length = 20)
    (hst : ∀ k, (st k).eval ρ = (Prover.keyStream values).getD k 0) {i : ℕ} (hi : i < values.length) :
    (streamCells st i).map (Tm.eval ρ) = cutWords (streamCut i) values[i] := by
  rw [streamCells_map, funext hst]
  exact streamCells_keyStream hv hi

/-- **A key's rows hold over the hinted stream** of its `n` values. -/
theorem streamHash_hinted {c0 t out : Tm X} {st states : ℕ → Tm X} {values : List (List UInt8)} {n : ℕ}
    {pre : List UInt8} (hn : StreamOk n) (hl : values.length = n) (hv : ∀ v ∈ values, v.length = 20)
    (hpre : ThHolds (c0.eval ρ) (t.eval ρ) 0 ∧ thPre (c0.eval ρ) (t.eval ρ) 0 = pre)
    (hst : ∀ k, (st k).eval ρ = (Prover.keyStream values).getD k 0)
    (hs : ∀ j, (states j).eval ρ = streamState (pre ++ values.flatten) (j / 13 + 1) (j % 13))
    (ho : out.eval ρ = valueWord (kHash (pre ++ values.flatten))) :
    Cmd.SatList rd ρ (streamHash c0 t st states out n) := by
  subst hl
  have hcells := fun i (hi : i < values.length) ↦ streamCells_hinted hv hst hi
  have hin : keyInput (c0.eval ρ) (t.eval ρ) (fun k ↦ (st k).eval ρ) values.length = pre ++ values.flatten := by
    rw [keyInput, hpre.2, List.flatMap_def]
    congr 2
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    simp only [List.getElem_map, List.getElem_range]
    rw [streamValue, ← streamCells_map, hcells i h2, cutValue_cutWords (streamCut_le i) (hv _ (List.getElem_mem h2))]
  refine streamHash_complete hn hpre.1.1 hpre.1.2.1 (fun i hi ↦ ⟨_, hv _ (List.getElem_mem hi), hcells i hi⟩)
    (fun j _ ↦ ?_) ?_
  · rw [hin, hs]
  · rw [hin, ho]

end
end LeanVM.Guest.B1.Sig
