/-
  LeanVM.Protocol.EndToEnd.Sound.SkelPairs

  The decoders on events reduced to the values they carry.
-/

module

public import LeanVM.Protocol.EndToEnd.Sound.SkelDecode

/-!
# Decoding on pairs

The decoders read an event only through the scalar a read carries and the challenge a sample
carries (`Ev.readVal`, `Ev.sampleVal`), so they read it as that pair (`Ev.pair`), with no
committed word and no opened row: the decoders on pairs (`decSizesP`, `decBodyP`) are the decoders
on the events (`decSizes_eq`, `decBody_eq`).
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound

@[expose] public section

/-- An event's values: the scalar of a read, the challenge of a sample. -/
abbrev EvP : Type := Option E × Option E

/-- The values an event carries. -/
def Ev.pair (e : Ev) : EvP := (Ev.readVal e, Ev.sampleVal e)

/-! ## The decoders on pairs -/

/-- A level's fold challenges: each round's two reads, then its sample. -/
def decFoldsP : ℕ → List EvP → Option (List E)
  | 0, _ => some []
  | n + 1, h =>
    let h' := h.drop (skRound 3 false).length
    ((h'.take 1).head?.bind (fun p : EvP ↦ p.2)).bind fun alpha ↦
      (decFoldsP n ((h'.drop 1).take (skFolds n).length)).map fun alphas ↦ alpha :: alphas

/-- The cut levels' trace. -/
def decLevelsP (logN : ℕ) : ℕ → ℕ → List Whir.Level → List EvP → Option WhirTrace
  | _, _, [], _ => none
  | _, A, [level], h =>
    (decFoldsP level.fold (h.take (skFolds level.fold).length)).bind fun alphas ↦
      (((h.drop (skFolds level.fold).length).take
        (2 ^ (logN - (A + level.fold)))).mapM (fun p : EvP ↦ p.1)).map (WhirTrace.final alphas)
  | index, A, level :: next :: rest, h =>
    (decFoldsP level.fold (h.take (skFolds level.fold).length)).bind fun alphas ↦
      let h' := h.drop (skFolds level.fold).length
      let Lm := (skMidTail logN index (A + level.fold) level next).length
      (decLevelsP logN (index + 1) (A + level.fold) (next :: rest) ((h'.drop Lm).take
        (skLevels logN (index + 1) (A + level.fold) (next :: rest)).length)).map fun tr ↦
        WhirTrace.mid alphas tr

/-- The cut opening's trace. -/
def decWhirCutP (logN ρ : ℕ) (h : List EvP) : Option WhirTrace :=
  (Whir.ladder logN ρ).bind fun config ↦ decLevelsP logN 0 0 config h

/-- The cut body's trace. -/
def decBodyP (layout : Verifier.Layout) (ρ : ℕ) (h : List EvP) : Option WhirTrace :=
  decWhirCutP layout.stackLog ρ (h.drop (skBodyHead layout ρ).length)

/-- The announced sizes. -/
def decSizesP (bytecode : List K) (h : List EvP) : Option (Verifier.Layout × ℕ) :=
  (h.mapM (fun p : EvP ↦ p.1)).bind (sizesOf bytecode)

theorem mapM_fst_pair (h : List Ev) : (h.map Ev.pair).mapM (fun p : EvP ↦ p.1) = h.mapM Ev.readVal := by
  rw [List.mapM_map]
  rfl

theorem decFolds_eq : ∀ (n : ℕ) (h : List Ev), decFolds n h = decFoldsP n (h.map Ev.pair)
  | 0, _ => rfl
  | n + 1, h => by
    simp only [decFolds, decFoldsP, ← List.map_drop, ← List.map_take, List.head?_map,
      Option.bind_map, decFolds_eq n]
    rfl

theorem decLevels_eq (logN : ℕ) : ∀ (index A : ℕ) (levels : List Whir.Level) (h : List Ev),
    decLevels logN index A levels h = decLevelsP logN index A levels (h.map Ev.pair)
  | _, _, [], _ => rfl
  | _, A, [level], h => by
    simp only [decLevels, decLevelsP, ← List.map_take, decFolds_eq, ← List.map_drop,
      mapM_fst_pair]
  | index, A, level :: next :: rest, h => by
    simp only [decLevels, decLevelsP, ← List.map_take, decFolds_eq, ← List.map_drop,
      decLevels_eq logN (index + 1) (A + level.fold)]

theorem decBody_eq (layout : Verifier.Layout) (ρ : ℕ) (h : List Ev) :
    decBody layout ρ h = decBodyP layout ρ (h.map Ev.pair) := by
  unfold decBody decBodyP decWhirCut decWhirCutP
  simp only [← List.map_drop, decLevels_eq]

theorem decSizes_eq (bytecode : List K) (h : List Ev) :
    decSizes bytecode h = decSizesP bytecode (h.map Ev.pair) := by
  rw [decSizes, decSizesP, mapM_fst_pair]

end
end LeanVM.Protocol.EndToEnd.Sound
