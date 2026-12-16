module

public import Spec.Schemes.LeanPcsProver
public import Common.FieldLaws
public import Mathlib.Algebra.BigOperators.Intervals
import LeanVM.Prover.Mle
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-!
# The masks absorb the sumcheck rounds

A level of leanPCS (`LeanPcs.Prover.sumcheckRounds`) sends the mask sum `μ̃`, then for each of its
`k = ℓ_i` fold rounds `j` the round polynomial's value at zero `c_(j,0)` and its `X²`
coefficient `c_(j,2)`. Lane `u`'s mask cells are `s_u = Σ_t σ_t Q_t(u)` (`laneMask`), with
`Q_t(u) = 1` if bits `t` to `k - 1` of `u` are all one (`Q_k = 1`), and they weigh `m` and
`m · Σ_l u_l` (`laneMaskWeight`). This module computes the masks' part of the messages and shows
that it takes every value (ZOOK Definition 6.1 and Lemma 6.2).

* **The map `Φ_α`** (`phi`), for `σ_t = (a_t, b_t)` and the challenges `α`, with
  `Γ_(t,j) = Π_(t ≤ l < j) α_l` and `n_j = k - j - 1` (characteristic two):
  * `μ̃ = a_0 + k b_0 + b_1` (`maskSum`, `b_1` only if `k ≥ 1`);
  * `c_(j,0) = a_(j+1) + b_(j+1) (Σ_(l<j) α_l + n_j) + b_(j+2)` (`b_(j+2)` only if `j + 2 ≤ k`);
  * `c_(j,2) = Σ_(t ≤ j) b_t Γ_(t,j)`.
* **The messages** (`sendsWith_sumcheckRounds`): on the lanes of a level with mask coefficients
  `σ`, they are those with `σ = 0` plus `Φ_α` of `σ`, the generators `1, y, y²` weighing the
  cells of `σ_t` (`maskMessages`); the same at level `0` with `σ` in `K`
  (`sendsWith_sumcheckRounds_first`, `maskMessagesK`).
* **Surjectivity** (`phi_surjective`): for every `α`, `Φ_α` is onto `E^(2k+1)`. The system is
  triangular: `c_(j,2)` has pivot `b_j`, `c_(j,0)` pivot `a_(j+1)`, `μ̃` pivot `a_0`, and `b_k`
  is free. At level `0` the `K`-valued `σ` reach every target as the generators make `K^3 ≅ E`
  (`maskMessagesK_surjective`).
* **The shift** (`exists_mask_shift`, `exists_mask_shift_first`): for every target there is a
  `δσ` of the level's field that adds exactly the target to the messages, whatever the message,
  the seeds, `σ`, `ε` and the claim weights.
-/

namespace LeanPcs.Mask

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanPcs.Prover

@[expose] public section

/-! ## A script on fixed challenges -/

/-- **The scalars a script sends** when it receives the challenges `cs` in order. It stops at its
end, when the challenges run out, and at a query. -/
def sendsWith {α : Type} : Script α → List E → List E
  | .ret _, _ => []
  | .send x k, cs => x :: sendsWith k cs
  | .sample k, c :: cs => sendsWith (k c) cs
  | .sample _, [] => []
  | .grind k, cs => sendsWith k cs
  | .commit _ k, cs => sendsWith k cs
  | .query _, _ => []

/-- The result of a script on the challenges `cs` with the challenges left, `none` if it stops
before its end. -/
def resultWith {α : Type} : Script α → List E → Option (α × List E)
  | .ret a, cs => some (a, cs)
  | .send _ k, cs => resultWith k cs
  | .sample k, c :: cs => resultWith (k c) cs
  | .sample _, [] => none
  | .grind k, cs => resultWith k cs
  | .commit _ k, cs => resultWith k cs
  | .query _, _ => none

/-! ## Tables as functions -/

/-- A table folded at `r` on its low coordinate, as `foldPairsA`. -/
def foldF (r : E) (f : ℕ → E) : ℕ → E := fun i ↦ f (2 * i) * (1 + r) + f (2 * i + 1) * r

/-- A table folded at `α 0`, then `α 1`, up to `α (m - 1)`. -/
def foldN (α : ℕ → E) : ℕ → (ℕ → E) → ℕ → E
  | 0, f => f
  | m + 1, f => foldF (α m) (foldN α m f)

/-- The constant coefficient of the round of `Σ w p` over `n` pairs of entries (`prodRound`). -/
def round0 (n : ℕ) (w p : ℕ → E) : E := ∑ i ∈ Finset.range n, w (2 * i) * p (2 * i)

/-- The `X²` coefficient of the round of `Σ w p` over `n` pairs of entries (`prodRound`). -/
def round2 (n : ℕ) (w p : ℕ → E) : E :=
  ∑ i ∈ Finset.range n, (w (2 * i) + w (2 * i + 1)) * (p (2 * i) + p (2 * i + 1))

/-- **Round `m`'s messages** in the sumcheck of `Σ w p` on `L · 2^k` entries, folded at `α`: its
constant coefficient (`false`) and its `X²` coefficient (`true`). -/
def roundValue (L k : ℕ) (α w p : ℕ → E) (m : ℕ) (b : Bool) : E :=
  if b then round2 (L * 2 ^ (k - m - 1)) (foldN α m w) (foldN α m p)
  else round0 (L * 2 ^ (k - m - 1)) (foldN α m w) (foldN α m p)

/-- The `2k` messages `f 0 false, f 0 true, f 1 false, ...` of `k` rounds. -/
def pairs (k : ℕ) (f : ℕ → Bool → E) : List E :=
  (List.range k).flatMap fun m ↦ [f m false, f m true]

/-- A table of `L` cells of `2^k` lanes in the cell-major order of `cellMajor`, from its entry
`W e u` at cell `e` of lane `u`. -/
def flat (k : ℕ) (W : ℕ → ℕ → E) (i : ℕ) : E := W (i / 2 ^ k) (i % 2 ^ k)

/-! ## The masks and their weights -/

/-- `Q_t(u)`: one if bits `t` to `k - 1` of `u` are all one and `u < 2^k`, as `laneMask` reads
them. -/
def maskSelect (k t u : ℕ) : E := if u >>> t = 2 ^ (k - t) - 1 then 1 else 0

/-- The values `Σ_(t ≤ k) a_t Q_t(u)` of a mask cell on the lanes, zero from `2^k` on. -/
def maskTable (k : ℕ) (a : ℕ → E) (u : ℕ) : E :=
  ∑ t ∈ Finset.range (k + 1), a t * maskSelect k t u

/-- `A + Σ_(l < k) u_l` on the lanes `u < 2^k`, zero from `2^k` on: the second mask weight. -/
def parityTable (k : ℕ) (A : E) (u : ℕ) : E :=
  if u < 2 ^ k then A + ∑ l ∈ Finset.range k, ((u / 2 ^ l % 2 : ℕ) : E) else 0

/-- `g` on the lanes `u < 2^k`, zero from `2^k` on: the first mask weight. -/
def constTable (k : ℕ) (g : E) (u : ℕ) : E := if u < 2 ^ k then g else 0

/-! ## The map `Φ_α` -/

/-- `Γ_(t,m) = Π_(t ≤ l < m) α_l`. -/
def gam (α : ℕ → E) (t m : ℕ) : E := ∏ l ∈ Finset.Ico t m, α l

/-- **The mask sum** `μ̃ = a_0 + k b_0 + b_1` of `k` lane bits (`b_1` only if `k ≥ 1`). -/
def maskSum (k : ℕ) (a b : ℕ → E) : E := a 0 + (k : E) * b 0 + if 1 ≤ k then b 1 else 0

/-- **The messages of round `m`**: `c_(m,0) = a_(m+1) + b_(m+1) (Σ_(l<m) α_l + (k - m - 1)) +
b_(m+2)` (`b_(m+2)` only if `m + 2 ≤ k`), and `c_(m,2) = Σ_(t ≤ m) b_t Γ_(t,m)`. -/
def maskRound (k : ℕ) (α a b : ℕ → E) (m : ℕ) : Bool → E
  | false => a (m + 1) + b (m + 1) * (∑ l ∈ Finset.range m, α l + ((k - m - 1 : ℕ) : E)) +
      if m + 2 ≤ k then b (m + 2) else 0
  | true => ∑ t ∈ Finset.range (m + 1), b t * gam α t m

/-- **`Φ_α`**: the masks' part `(μ̃, c_(0,0), c_(0,2), ..., c_(k-1,0), c_(k-1,2))` of a level's
messages with `k` lane bits, the challenges `α` and the mask coefficients `σ_t = (a_t, b_t)`. -/
def phi (k : ℕ) (α a b : ℕ → E) : List E := maskSum k a b :: pairs k (maskRound k α a b)

/-- **`Φ_α` is onto `E^(2k+1)`**, for every `α`. -/
theorem phi_surjective (k : ℕ) (α : ℕ → E) (target : List E) (h : target.length = 2 * k + 1) :
    ∃ a b : ℕ → E, phi k α a b = target := by
  sorry

/-! ## The masks of a level -/

/-- The mask coefficients of a level: `σ_t` for `t ≤ ℓ_i`, each of `p_i` cells. -/
def SigmaShape {A : Type} (level : Level) (sigma : List (List A)) : Prop :=
  sigma.length = level.fold + 1 ∧ ∀ s ∈ sigma, s.length = level.maskLen

/-- The seeds of a level: `ω_i + 1` cells for each lane. -/
def SeedShape {A : Type} (level : Level) (seeds : List (List A)) : Prop :=
  ∀ u < 2 ^ level.fold, (seeds.getD u []).length = level.seedLen

/-- The zero mask coefficients of a level. -/
def zeroSigma {A : Type} [Zero A] (level : Level) : List (List A) :=
  List.replicate (level.fold + 1) (List.replicate level.maskLen 0)

/-- The mask coefficients `σ + τ`, cell by cell. -/
def addSigma {A : Type} [Add A] (sigma tau : List (List A)) : List (List A) :=
  List.zipWith (List.zipWith (· + ·)) sigma tau

/-- `Σ_(c < h) m_c σ_t[off + c]`, with `m = (1, y, y²)` the generators: the combined coefficient of
`h` cells of `σ_t` of equal weight up to the generator. -/
def sigmaCombo (h : ℕ) (sigma : List (List E)) (off t : ℕ) : E :=
  ∑ c ∈ Finset.range h, generators.getD c 0 * (sigma.getD t []).getD (off + c) 0

/-- **The masks' part of a level's messages**, `Φ_α` of the mask coefficients `σ` in `E`, whose
first `p_i / 2` cells weigh `m` and the others `m Σ_l u_l`. -/
def maskMessages (level : Level) (alphas : List E) (sigma : List (List E)) : List E :=
  phi level.fold (alphas.getD · 0) (sigmaCombo (level.maskLen / 2) sigma 0)
    (sigmaCombo (level.maskLen / 2) sigma (level.maskLen / 2))

/-- **The masks' part of level `0`'s messages**, `Φ_α` of the mask coefficients `σ` in `K`, each
triple of cells read as the word of `E` with these limbs. -/
def maskMessagesK (level : Level) (alphas : List E) (sigma : List (List K)) : List E :=
  let cell := fun t c ↦ (sigma.getD t []).getD c 0
  phi level.fold (alphas.getD · 0) (fun t ↦ E.ofLimbs (cell t 0) (cell t 1) (cell t 2))
    (fun t ↦ E.ofLimbs (cell t 3) (cell t 4) (cell t 5))

/-- With two mask cells, the masks' part is `Φ_α` of `σ_t = (a_t, b_t)`. -/
theorem maskMessages_two (level : Level) (h : level.maskLen = 2) (alphas : List E)
    (sigma : List (List E)) :
    maskMessages level alphas sigma = phi level.fold (alphas.getD · 0)
      (fun t ↦ (sigma.getD t []).getD 0 0) (fun t ↦ (sigma.getD t []).getD 1 0) := by
  sorry

/-- **The messages of a level's rounds**: on the lanes with the mask coefficients `σ`, the
messages with `σ = 0`, plus `Φ_α` of `σ` (`maskMessages`), for the claim weights of a level
(`laneWeights`, zero on the mask cells) and `ℓ_i` fold challenges. -/
theorem sendsWith_sumcheckRounds (level : Level) (hmask : level.maskLen = 2 ∨ level.maskLen = 6)
    (message : Array E) (seeds sigma : List (List E)) (hseeds : SeedShape level seeds)
    (hsigma : SigmaShape level sigma) (claimWeight : E → List E) (epsilon : E) (alphas : List E)
    (halphas : alphas.length = level.fold) :
    sendsWith (Prover.sumcheckRounds level (levelLanes level message ⟨seeds, sigma⟩)
        fun e ↦ laneWeights level (claimWeight e)) (epsilon :: alphas) =
      List.zipWith (· + ·)
        (sendsWith (Prover.sumcheckRounds level (levelLanes level message ⟨seeds, zeroSigma level⟩)
          fun e ↦ laneWeights level (claimWeight e)) (epsilon :: alphas))
        (maskMessages level alphas sigma) := by
  sorry

/-- **The messages of level `0`'s rounds**, its lanes in `K`: the messages with `σ = 0`, plus
`Φ_α` of `σ` (`maskMessagesK`). -/
theorem sendsWith_sumcheckRounds_first (level : Level) (hmask : level.maskLen = 6)
    (message : Array K) (seeds sigma : List (List K)) (hseeds : SeedShape level seeds)
    (hsigma : SigmaShape level sigma) (claimWeight : E → List E) (epsilon : E) (alphas : List E)
    (halphas : alphas.length = level.fold) :
    sendsWith (Prover.sumcheckRounds level ((levelLanes level message ⟨seeds, sigma⟩).map (·.map ofK))
        fun e ↦ laneWeights level (claimWeight e)) (epsilon :: alphas) =
      List.zipWith (· + ·)
        (sendsWith (Prover.sumcheckRounds level
          ((levelLanes level message ⟨seeds, zeroSigma level⟩).map (·.map ofK))
          fun e ↦ laneWeights level (claimWeight e)) (epsilon :: alphas))
        (maskMessagesK level alphas sigma) := by
  sorry

/-- **The masks' part takes every value**, for mask coefficients in `E` with two cells. -/
theorem maskMessages_surjective (level : Level) (hmask : level.maskLen = 2) (alphas : List E)
    (target : List E) (htarget : target.length = 2 * level.fold + 1) :
    ∃ sigma : List (List E), SigmaShape level sigma ∧ maskMessages level alphas sigma = target := by
  sorry

/-- **Level `0`'s masks' part takes every value**, for mask coefficients in `K` with six cells. -/
theorem maskMessagesK_surjective (level : Level) (hmask : level.maskLen = 6) (alphas : List E)
    (target : List E) (htarget : target.length = 2 * level.fold + 1) :
    ∃ sigma : List (List K), SigmaShape level sigma ∧ maskMessagesK level alphas sigma = target := by
  sorry

/-- **The shift of a level's masks**: for `ℓ_i` fold challenges and every target of `2ℓ_i + 1`
scalars, there are mask coefficients `δσ` in `E` that add exactly the target to the messages of
the rounds, whatever the message, the seeds, the mask coefficients `σ`, `ε` and the claim
weights. -/
theorem exists_mask_shift (level : Level) (hmask : level.maskLen = 2) (alphas : List E)
    (halphas : alphas.length = level.fold) (target : List E)
    (htarget : target.length = 2 * level.fold + 1) :
    ∃ delta : List (List E), SigmaShape level delta ∧
      ∀ (message : Array E) (seeds sigma : List (List E)), SeedShape level seeds →
        SigmaShape level sigma → ∀ (claimWeight : E → List E) (epsilon : E),
        sendsWith (Prover.sumcheckRounds level (levelLanes level message ⟨seeds, addSigma sigma delta⟩)
            fun e ↦ laneWeights level (claimWeight e)) (epsilon :: alphas) =
          List.zipWith (· + ·)
            (sendsWith (Prover.sumcheckRounds level (levelLanes level message ⟨seeds, sigma⟩)
              fun e ↦ laneWeights level (claimWeight e)) (epsilon :: alphas))
            target := by
  sorry

/-- **The shift of level `0`'s masks**, with `δσ` in `K`: as `exists_mask_shift`, on the lanes of
the words in `K`. -/
theorem exists_mask_shift_first (level : Level) (hmask : level.maskLen = 6) (alphas : List E)
    (halphas : alphas.length = level.fold) (target : List E)
    (htarget : target.length = 2 * level.fold + 1) :
    ∃ delta : List (List K), SigmaShape level delta ∧
      ∀ (message : Array K) (seeds sigma : List (List K)), SeedShape level seeds →
        SigmaShape level sigma → ∀ (claimWeight : E → List E) (epsilon : E),
        sendsWith (Prover.sumcheckRounds level
            ((levelLanes level message ⟨seeds, addSigma sigma delta⟩).map (·.map ofK))
            fun e ↦ laneWeights level (claimWeight e)) (epsilon :: alphas) =
          List.zipWith (· + ·)
            (sendsWith (Prover.sumcheckRounds level
              ((levelLanes level message ⟨seeds, sigma⟩).map (·.map ofK))
              fun e ↦ laneWeights level (claimWeight e)) (epsilon :: alphas))
            target := by
  sorry

end

end LeanPcs.Mask
