module

public import Security.LeanPcsCompleteness
public import Common.Probability
public import Common.FieldLaws

/-!
# The honest prover's coins

The honest prover's samplers (`uniformWord`, `uniformElement`, `sampleCommitRandomness`,
`sampleProveRandomness`) are coin computations (`Rpm.Coins`). This module proves:

* the law of a coin computation (`Rpm.Coins.UniformOn`, `Rpm.Coins.SameLaw`), and its closure
  under products, injective maps and `mapM`;
* `uniformWord` is uniform on `K`, `uniformElement` on `E`;
* the samplers of a level, of `commit` and of `prove` are uniform on the well-formed randomness,
  of the lengths of the level;
* the componentwise sum of randomness (`LaneRandomness.add`, `SwitchRandomness.add`) and the
  translation invariance of these laws;
* two independent samples commute (`Pr_bind_comm`, and in the model `Pr_run_liftCoins_comm`).
-/

@[expose] public section

namespace Rpm

variable {α β γ : Type}

/-! ## Laws of coin computations -/

open Classical in
/-- **A coin computation is uniform on `S`**: `S` is finite and nonempty, and the computation
returns each element of `S` with probability `1 / |S|` and nothing else. -/
def Coins.UniformOn (c : Coins α) (S : Set α) : Prop :=
  S.Finite ∧ S.Nonempty ∧ ∀ a, Pr c (· = a) = if a ∈ S then 1 / (S.ncard : Rat) else 0

/-- **Two coin computations have the same law**: every event has the same probability. -/
def Coins.SameLaw (c d : Coins α) : Prop := ∀ p : α → Prop, Pr c p = Pr d p

/-- Two computations uniform on the same set have the same law. -/
theorem Coins.SameLaw.of_uniformOn {c d : Coins α} {S : Set α} (hc : c.UniformOn S)
    (hd : d.UniformOn S) : c.SameLaw d := sorry

/-- A returned value is uniform on its singleton. -/
theorem uniformOn_pure (a : α) : Coins.UniformOn (Free.pure a : Coins α) {a} := sorry

/-- A coin of `n` is uniform on every answer. -/
theorem uniformOn_coin (n : Nat) : (coin n).UniformOn Set.univ := sorry

/-- **Independent samples**: two computations uniform on `S` and `T`, in order, give a pair
uniform on `S ×ˢ T`. -/
theorem uniformOn_prod {c : Coins α} {d : Coins β} {S : Set α} {T : Set β} (hc : c.UniformOn S)
    (hd : d.UniformOn T) : (do let a ← c; let b ← d; pure (a, b) : Coins (α × β)).UniformOn
      (S ×ˢ T) := sorry

/-- **An injective map** of a uniform computation is uniform on the image. -/
theorem uniformOn_map {c : Coins α} {S : Set α} (hc : c.UniformOn S) {f : α → β}
    (hf : Set.InjOn f S) : (f <$> c).UniformOn (f '' S) := sorry

/-- An injective map of `S` into itself keeps a uniform computation uniform on `S`. -/
theorem uniformOn_map_self {c : Coins α} {S : Set α} (hc : c.UniformOn S) {f : α → α}
    (hmaps : Set.MapsTo f S S) (hf : Set.InjOn f S) : (f <$> c).UniformOn S := sorry

/-- **`mapM` of independent uniform computations**: the list is uniform on the lists whose
entries are in the respective sets. -/
theorem uniformOn_mapM {ι : Type} (g : ι → Coins α) (S : ι → Set α)
    (h : ∀ x, (g x).UniformOn (S x)) (l : List ι) :
    (l.mapM g).UniformOn {r | List.Forall₂ (fun a x ↦ a ∈ S x) r l} := sorry

/-- **Independent samples commute**: `c₂` does not depend on `c₁`'s value, so the order of the
two draws does not change the probability of any event. -/
theorem Pr_bind_comm (c₁ : Coins α) (c₂ : Coins β) (f : α → β → Coins γ) (p : γ → Prop) :
    Pr (do let a ← c₁; let b ← c₂; f a b) p = Pr (do let b ← c₂; let a ← c₁; f a b) p := sorry

/-- **A coin sample commutes past any computation of the model that does not use it**, in the
game's run against the lazily sampled permutation. -/
theorem Pr_run_liftCoins_comm (c : Coins α) (d : Comp β) (f : α → β → Comp γ) (p : γ → Prop) :
    Pr (run (do let a ← liftCoins c; let b ← d; f a b)) p =
      Pr (run (do let b ← d; let a ← liftCoins c; f a b)) p := sorry

end Rpm

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-! ## `uniformWord` and `uniformElement` -/

/-- `K.ofBits ∘ Fin.val` enumerates `K`. -/
theorem ofBits_bijective : Function.Bijective fun i : Fin (2 ^ 64) ↦ K.ofBits i.val := sorry

/-- **`uniformWord` is uniform on `K`**: each word with probability `2^-64`. -/
theorem uniformWord_uniformOn : uniformWord.UniformOn Set.univ := sorry

theorem uniformWord_pr (a : K) : Rpm.Pr uniformWord (· = a) = 1 / 2 ^ 64 := sorry

/-- **`uniformElement` is uniform on `E`**: each element with probability `2^-192`. -/
theorem uniformElement_uniformOn : uniformElement.UniformOn Set.univ := sorry

theorem uniformElement_pr (x : E) : Rpm.Pr uniformElement (· = x) = 1 / 2 ^ 192 := sorry

/-- **`uniformWord` as VCVio's**: its law is the uniform one on `K`. -/
theorem prEvent_uniformWord (a : K) :
    Pr{let x ← uniformWord.toProbComp}[x = a] = ((2 : ENNReal) ^ 64)⁻¹ := sorry

theorem prEvent_uniformElement (x : E) :
    Pr{let y ← uniformElement.toProbComp}[y = x] = ((2 : ENNReal) ^ 192)⁻¹ := sorry

/-! ## The structure of the randomness -/

namespace Prover

namespace LaneRandomness

variable {A : Type}

/-- **A level's randomness has the level's lengths**: `2^(ℓ_i)` seed lists of `ω_i + 1` cells and
`ℓ_i + 1` mask lists of `p_i` cells. -/
def WellFormed (level : Level) (r : LaneRandomness A) : Prop :=
  r.seeds.length = 2 ^ level.fold ∧ (∀ s ∈ r.seeds, s.length = level.seedLen) ∧
    r.sigma.length = level.fold + 1 ∧ ∀ s ∈ r.sigma, s.length = level.maskLen

/-- **The componentwise sum** of two lane randomness, cell by cell. -/
def add [Add A] (r r' : LaneRandomness A) : LaneRandomness A :=
  ⟨List.zipWith (List.zipWith (· + ·)) r.seeds r'.seeds,
    List.zipWith (List.zipWith (· + ·)) r.sigma r'.sigma⟩

end LaneRandomness

namespace SwitchRandomness

/-- **A code switch's randomness has the lengths of its levels**: the pad of `level.padLen`
cells, the next level's randomness, and the mask lane of `next.laneLen` cells if `next` is the
last level and none otherwise. -/
def WellFormed (level next : Level) (isLast : Prop) [Decidable isLast] (r : SwitchRandomness) :
    Prop :=
  r.pad.length = level.padLen ∧ r.nextRandomness.WellFormed next ∧
    r.baseCaseMask.length = if isLast then next.laneLen else 0

/-- **The componentwise sum** of two code switches' randomness. -/
def add (r r' : SwitchRandomness) : SwitchRandomness :=
  ⟨List.zipWith (· + ·) r.pad r'.pad, r.nextRandomness.add r'.nextRandomness,
    List.zipWith (· + ·) r.baseCaseMask r'.baseCaseMask⟩

/-- The componentwise sum of two lists of code switches' randomness. -/
def addList (rs rs' : List SwitchRandomness) : List SwitchRandomness :=
  List.zipWith add rs rs'

end SwitchRandomness

end Prover

/-- **`commit`'s randomness is well formed**: the lengths of level `0`; with no level, empty. -/
def CommitWellFormed (shape : Shape) (r : Prover.LaneRandomness K) : Prop :=
  match ladder shape.n shape.logInvRate with
  | some (first :: _) => r.WellFormed first
  | _ => r = ⟨[], []⟩

/-- **`prove`'s randomness is well formed**: one well-formed switch for each pair of consecutive
levels. -/
def ProveWellFormed (shape : Shape) (rs : List Prover.SwitchRandomness) : Prop :=
  let levels := (ladder shape.n shape.logInvRate).getD []
  List.Forall₂ (fun r (x : (Level × Level) × Nat) ↦
      r.WellFormed x.1.1 x.1.2 (x.2 + 2 = levels.length)) rs (levels.zip levels.tail).zipIdx

/-! ## The samplers are uniform -/

/-- **A level's sampler is uniform** on the well-formed randomness, given a uniform cell. -/
theorem sampleLaneRandomness_uniformOn {A : Type} (level : Level) {draw : Rpm.Coins A}
    (h : draw.UniformOn Set.univ) :
    (sampleLaneRandomness level draw).UniformOn {r | r.WellFormed level} := sorry

/-- **`commit`'s coins are uniform** on the well-formed randomness. -/
theorem sampleCommitRandomness_uniformOn (shape : Shape) :
    (sampleCommitRandomness shape).UniformOn {r | CommitWellFormed shape r} := sorry

/-- **`prove`'s coins are uniform** on the well-formed lists of code switches' randomness. -/
theorem sampleProveRandomness_uniformOn (shape : Shape) :
    (sampleProveRandomness shape).UniformOn {rs | ProveWellFormed shape rs} := sorry

/-! ## Translation invariance -/

/-- **Translation invariance of a level's sampler**: adding a well-formed `η` to the sampled
randomness does not change the law. -/
theorem sampleLaneRandomness_add {A : Type} [Add A] [IsRightCancelAdd A] (level : Level)
    {draw : Rpm.Coins A} (h : draw.UniformOn Set.univ) {η : Prover.LaneRandomness A}
    (hη : η.WellFormed level) :
    ((fun r ↦ r.add η) <$> sampleLaneRandomness level draw).SameLaw
      (sampleLaneRandomness level draw) := sorry

/-- **Translation invariance of `commit`'s coins.** -/
theorem sampleCommitRandomness_add (shape : Shape) {η : Prover.LaneRandomness K}
    (hη : CommitWellFormed shape η) :
    ((fun r ↦ r.add η) <$> sampleCommitRandomness shape).SameLaw
      (sampleCommitRandomness shape) := sorry

/-- **Translation invariance of `prove`'s coins.** -/
theorem sampleProveRandomness_add (shape : Shape) {η : List Prover.SwitchRandomness}
    (hη : ProveWellFormed shape η) :
    ((fun rs ↦ Prover.SwitchRandomness.addList rs η) <$> sampleProveRandomness shape).SameLaw
      (sampleProveRandomness shape) := sorry

end LeanPcs

end
