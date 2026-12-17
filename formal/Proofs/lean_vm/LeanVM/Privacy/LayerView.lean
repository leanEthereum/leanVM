module

public import LeanVM.Privacy.Compact
public import LeanVM.Privacy.PositionRoots

/-!
# A compact view for one of the twelve labels

At stack log 30 the wrapper has 18 pack coordinates and one segment coordinate.
The root rule depends only on the label. The input to reconstruction has 47 product
coefficients, 43 or 46 further entries and 200 retained entries in the table.
All conditions on the challenges are public.
-/

@[expose] public section

namespace LeanVM.Privacy.Coordinates

open LeanVM.Parameters LeanVM.Prover LeanVM.Prover.KeccakGkr
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr

noncomputable section

/-- The verifier draws in one layer, with the first three position draws separated. -/
structure Tape where
  /-- The seed passed to `keccakLayerPoint`. -/
  t : E
  /-- The eighteen pack draws followed by the segment draw. -/
  packs : List E
  /-- First position challenge. -/
  x₀ : E
  /-- Second position challenge. -/
  x₁ : E
  /-- Third position challenge. -/
  x₂ : E
  /-- The other eight position challenges. -/
  tail : List E
  /-- The challenge batching the final triple. -/
  beta : E

/-- Only label zero uses the three position roots. -/
def Tape.splits (u : Tape) (d : ℕ) : List (E × Option E) :=
  if d = 0 then firstSplits u.x₀ u.x₁ u.x₂
  else [(u.x₀, none), (u.x₁, none), (u.x₂, none)]

/-- The ordered challenges do not depend on the root rule. -/
def Tape.draws (u : Tape) : List E :=
  u.t :: (u.packs ++ (([u.x₀, u.x₁, u.x₂] ++ u.tail) ++ [u.beta]))

/-- The public conditions of the reconstruction, with the old first coordinate
checked separately at the previous point. -/
def Tape.Good (u : Tape) (d : ℕ) : Prop :=
  u.packs.length = 19 ∧ u.tail.length = 8 ∧
    (∀ x ∈ u.packs, x * (1 + x) ≠ 0) ∧
    (d = 0 → shiftedRoot 0 u.x₀ ≠ 0 ∧ shiftedRoot 1 u.x₁ ≠ 0 ∧ shiftedRoot 2 u.x₂ ≠ 0)

/-- The input point has one coordinate per split. Only the first layer requires
output-word weights. -/
def Ready (c : KeccakClaim) (d : ℕ) : Prop :=
  c.point.length = 19 ∧ c.point.headD 0 ≠ 0 ∧
    (d = 0 → ∃ words, c.weights = keccakOutputWeights words)

/-- The fields of the comparison law. The products are still stored as coefficients. -/
structure LayerView where
  /-- The ordinary product coefficients. -/
  g : List E
  /-- The even endpoint, other endpoint pairs and retained positive powers. -/
  values : List E
  /-- The first table at the cut, without padding. -/
  y : Live

/-- Take the retained values of an honest column. -/
def measure (col : ℕ → K) (d : ℕ) (c : KeccakClaim) (u : Tape) : LayerView :=
  let s := keccakLayerPoint u.t
  let st := initial col 18 d s c.point
  let g := product col 18 d c.point c.weights
  let ds := u.splits d
  ⟨g, compact (packets (kappaAt s) c.weights st (polyEval g s) u.packs ds),
    retained c.weights st u.packs (ds.map Prod.fst)⟩

/-- Reconstruct the exact scalar sequence and next claim. This function has no
column argument and uses only the incoming point and weights of the claim. -/
def read (d : ℕ) (c : KeccakClaim) (u : Tape) (z : LayerView) : List E × KeccakClaim :=
  let s := keccakLayerPoint u.t
  let ds := u.splits d
  let data := unpackFirst (polyEval z.g s) (plan c.point u.packs ds) z.values
  readLayer s u.beta c.weights u.packs (ds.map Prod.fst) u.tail z.g data z.y

/-- Each honest measurement has the advertised public dimensions. -/
theorem measure_length (col : ℕ → K) (d : ℕ) (c : KeccakClaim) (u : Tape)
    (hx : u.packs.length = 19) :
    (measure col d c u).g.length = 47 ∧
      (measure col d c u).values.length = if d = 0 then 43 else 46 := by
  dsimp only [measure]
  constructor
  · simp [product, gCoeffs]
  · rw [compact_count _ _ _ _ _ _ hx, Tape.splits]
    split <;> rfl

/-- The public root rule retains exactly the same three challenges at every label. -/
theorem Tape.first_three (u : Tape) (d : ℕ) :
    (u.splits d).map Prod.fst = [u.x₀, u.x₁, u.x₂] := by
  rw [Tape.splits]
  split <;> rfl

/-- The public tests imply every root required for restoration, for any folded data. -/
theorem Tape.Good.roots {u : Tape} {d : ℕ} (h : u.Good d) {c : KeccakClaim}
    (hc : Ready c d) (κ : E) (st : PackState) :
    Roots κ (boundary c.weights st u.packs) (u.splits d) := by
  rw [Tape.splits]
  split
  · rename_i hd
    obtain ⟨words, hw⟩ := hc.2.2 hd
    obtain ⟨h₀, h₁, h₂⟩ := h.2.2.2 hd
    rw [hw]
    exact first_position_roots _ words κ _ _ _ h₀ h₁ h₂
  · exact roots_none κ _ [u.x₀, u.x₁, u.x₂]

/-- The public reader recovers all messages and the next claim of the ordinary
prover on this tape. All exceptional conditions concern only the public draws. -/
theorem read_emits (col : ℕ → K) {d : ℕ} (hd : d < 12) {c : KeccakClaim} (hc : Ready c d)
    {u : Tape} (hu : u.Good d) :
    let out := read d c u (measure col d c u)
    Emits (layerProve col 18 d c) u.draws out.1 out.2 := by
  have hlen : (u.splits d).length = 3 := by
    rw [← List.length_map (f := Prod.fst), u.first_three]
    rfl
  have he := readLayer_emits col hd c u.t u.beta u.packs (u.splits d) u.tail
    hc.1 hc.2.1 hu.1 hu.2.2.1 hlen hu.2.1 (hu.roots hc _ _)
  have hp := unpack_compact (kappaAt (keccakLayerPoint u.t)) c.weights
    (initial col 18 d (keccakLayerPoint u.t) c.point)
    (polyEval (product col 18 d c.point c.weights) (keccakLayerPoint u.t)) u.packs (u.splits d)
  have hr : (initial col 18 d (keccakLayerPoint u.t) c.point).rest = c.point := rfl
  rw [hr] at hp
  dsimp only [read, measure, Tape.draws]
  rw [hp, ← u.first_three d]
  exact he

end

end LeanVM.Privacy.Coordinates
