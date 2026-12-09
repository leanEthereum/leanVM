module

public import Statement.LeanXmss
import Mathlib.Data.Nat.Basic

/-!
# Permutation calls paid by full-key generation

Every leaf hash and every internal node of the complete tree uses the shared
permutation at least once. This gives a lower bound on any worst-case budget
that charges the specified byte-level key generator.
-/

public section
namespace LeanXmss.KeyGenerationAndSigning

open LeanVM.Semantics LeanVM.Protocol HashSig HashSig.OverPermutation Rpm

private def Pays {α} : Comp α → Nat → Prop
  | .pure _, n => n = 0
  | .query t k, n => ∀ v, Pays (k v) (n - permutationCallCost t)

private theorem pays_zero {α} (x : Comp α) : Pays x 0 := by
  induction x with
  | pure => rfl
  | query t k ih => intro v; simpa only [Nat.zero_sub] using ih v

private theorem pays_mono {α} (x : Comp α) {n m : Nat} (hm : m ≤ n) (h : Pays x n) : Pays x m := by
  induction x generalizing m n with
  | pure => change n = 0 at h; change m = 0; omega
  | query t k ih => exact fun v ↦ ih v (Nat.sub_le_sub_right hm _) (h v)

private theorem pays_bind {α β} (x : Comp α) (f : α → Comp β) (n m : Nat)
    (hn : Pays x n) (hm : ∀ a, Pays (f a) m) : Pays (x >>= f) (n+m) := by
  induction x generalizing n with
  | pure a => change n = 0 at hn; subst n; change Pays (f a) (0+m); simpa using hm a
  | query t k ih =>
    intro v
    exact pays_mono _ (by omega)
      (ih v _ (hn v))

private theorem pays_le_cap {α} (x : Comp α) (n cap : Nat) (h : Pays x n)
    (bounded : x.QueryCostAtMost permutationCallCost cap) : n ≤ cap := by
  induction x generalizing n cap with
  | pure => change n = 0 at h; omega
  | query t k ih =>
    obtain ⟨fee,rest⟩ := bounded
    have val : Query.Answer t := by cases t <;> exact 0
    have next := ih val _ _ (h val) (rest val)
    omega

private theorem pays_hash (bytes : HashInput) : Pays (keccakHash queryPermutation bytes) 1 := by
  have absorb (n : Nat) (s : KeccakState) (bs : List UInt8) : Pays (KeccakHash.absorbWith queryPermutation n s bs) 1 := by
    have first (state : KeccakState) (block : List UInt8) : Pays (KeccakHash.absorbBlockWith queryPermutation state block) 1 :=
      fun _ ↦ rfl
    cases n with
    | zero => exact first _ _
    | succ n =>
      unfold KeccakHash.absorbWith
      exact pays_bind _ _ 1 0 (first _ _) fun _ ↦ pays_zero _
  unfold keccakHash KeccakHash.keccak256With
  apply pays_bind _ _ 1 0
  · exact pays_bind _ _ 1 0 (absorb ..) fun _ ↦ pays_zero _
  · exact fun _ ↦ pays_zero _

private theorem pays_th (p : PublicParameter) (f : TweakFields) (xs : HashInput) :
    Pays (th queryPermutation p f xs) 1 :=
  pays_bind _ _ 1 0 (pays_hash _) fun _ ↦ pays_zero _

private theorem pays_tree (p : PublicParameter) (seed : HashOutput) (n j : Nat) :
    Pays (treeNode queryPermutation p seed n j) (2^(n+1)-1) := by
  induction n generalizing j with
  | zero =>
    unfold treeNode buildTreeWith
    exact pays_bind _ _ 0 1 (pays_zero _) fun _ ↦ pays_th p _ _
  | succ n ih =>
    unfold treeNode at ih ⊢
    rw [buildTreeWith]
    have pos := Nat.two_pow_pos (n+1)
    rw [show 2^(n+1+1)-1 = (2^(n+1)-1) + ((2^(n+1)-1) + 1) by rw [Nat.pow_succ]; omega]
    exact pays_bind _ _ _ _ (ih _) fun _ ↦ pays_bind _ _ _ _ (ih _) fun _ ↦ pays_th p _ _

attribute [local irreducible] treeNode oneTimePublicKey publicParameterOf schemeSeedOf

/-- Any pathwise budget for full byte-key generation includes at least one
permutation call per leaf and per internal node of the height-32 tree. -/
theorem keygen_permutation_budget_ge (sk : SecretKey) (cap : Nat)
    (budget : (keygen queryPermutation sk).QueryCostAtMost permutationCallCost cap) :
    2^33 - 1 ≤ cap := by
  apply pays_le_cap _ _ _ _ budget
  unfold keygen keygenFields
  let n := 2^33 - 1
  apply pays_bind _ _ n 0 _ (fun _ ↦ pays_zero _)
  apply pays_mono _ (Nat.le_of_eq (Nat.zero_add n).symm)
  apply pays_bind _ _ 0 n (pays_zero _)
  intro seed
  apply pays_mono _ (Nat.le_of_eq (Nat.zero_add n).symm)
  apply pays_bind _ _ 0 n (pays_zero _)
  intro parameter
  exact pays_bind _ _ n 0 (pays_tree parameter seed logLifetime 0) fun _ ↦ pays_zero _

end LeanXmss.KeyGenerationAndSigning
end
