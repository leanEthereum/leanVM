module

public import LeanVM.Privacy.Mixed
public import Spec.Verifier.Whir
public import LeanVM.Parameters.Field
public import LeanVM.Protocol.Whir.Sound.Queries
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.ENNReal.BigOperators

/-!
# Exact distribution of the first WHIR queries

At stack log 30 and inverse rate 16, the first WHIR query program reads ten
challenges. The first nine yield six positions each and the last yields three.
An explicit equivalence separates the 57 positions and all the remaining bits.
Thus independent uniform challenges induce `Mixed.positions` even for tests of
the whole ordered list. A continuation may use the original challenges too.
The hypothesis of independent challenges belongs to the independent experiment.
-/

@[expose] public section

namespace LeanVM.Privacy.QueryBits

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.Whir.Sound VerifierProgram
open Mixed (Position Positions)

noncomputable section

/-- The first deployed level has depth 28 and asks for 57 positions. -/
theorem first_level :
    ((Whir.ladder 30 4).bind List.head?).map
      (fun l ↦ (30 - l.fold + l.logInvRate, l.queries)) = some (28, 57) := by
  decide +kernel

/-- Decode low bits first, using a fresh challenge for each six positions. -/
def decode (w : Fin 10 → E) (i : Fin 57) : Position :=
  let j : Fin 10 := ⟨i.val / 6, by omega⟩
  ⟨(eToNat (w j) >>> (i.val % 6 * 28)) % 2 ^ 28, Nat.mod_lt _ (by decide)⟩

/-- Convert finite positions to the list of natural numbers used by the verifier. -/
def raw (xs : Positions) : List ℕ := List.ofFn fun i ↦ (xs i).val

/-- Read a fixed number of challenges and pass all of them to the continuation. -/
def feed {A : Type} : (n : ℕ) → ((Fin n → E) → VerifierProgram A) → VerifierProgram A
  | 0, k => k Fin.elim0
  | n + 1, k => VerifierProgram.sample fun x ↦ feed n (fun w ↦ k (Fin.cons x w))

/-- The ten-sample verifier program reads the vector in index order. -/
theorem challenges_eq : sampleChallenges 10 = feed 10 (fun w ↦ ret (List.ofFn w)) := rfl

/-- The actual query program equals ten consecutive samples followed by decoding. -/
theorem sample_eq : sampleQueries 28 57 = feed 10 (fun w ↦ ret (raw (decode w))) := by rfl

/-- Any continuation after the query program sees the list decoded from those samples. -/
theorem bind_eq {A : Type} (k : List ℕ → VerifierProgram A) :
    (sampleQueries 28 57).bind k = feed 10 (fun w ↦ k (raw (decode w))) := by
  rw [sample_eq]
  rfl

/-- The unused bits consist of the high 24 bits of every challenge and the
three unused 28-bit digits of the tenth challenge. -/
abbrev Extra := (Fin 10 → Fin (2 ^ 24)) × (Fin 3 → Position)

/-- A challenge occupies one 24-bit prefix and six 28-bit digits. -/
def block : E ≃ Fin (2 ^ 24) × (Fin 6 → Position) :=
  eNatEquiv.trans ((finCongr (show (2 ^ 64) ^ 3 = 2 ^ 24 * (2 ^ 28) ^ 6 by decide)).trans
    (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finFunctionFinEquiv.symm)))

/-- Each digit agrees with the corresponding shift and mask in the specification. -/
private theorem block_val (e : E) (i : Fin 6) :
    ((block e).2 i).val = (eToNat e >>> (i.val * 28)) % 2 ^ 28 := by
  let u : Fin (2 ^ 24 * (2 ^ 28) ^ 6) := finCongr (by decide) (eNatEquiv e)
  have hu : u.val = eToNat e := eNatEquiv_val e
  let p := finProdFinEquiv.symm u
  have hp : eToNat e = p.2.val + (2 ^ 28) ^ 6 * p.1.val := by
    rw [← hu, ← finProdFinEquiv_apply_val p, Equiv.apply_symm_apply]
  change (finFunctionFinEquiv.symm p.2 i).val = _
  rw [finFunctionFinEquiv_symm_apply_val, chunk_eq_shiftRight, hp, chunk_add_mul i.isLt,
    chunk_eq_digit]

/-- Flatten ten rows of six digits, then separate the three trailing digits. -/
def rows : (Fin 10 → Fin 6 → Position) ≃ Positions × (Fin 3 → Position) :=
  (Equiv.curry _ _ _).symm.trans ((Equiv.arrowCongr finProdFinEquiv (Equiv.refl _)).trans
    (Fin.appendEquiv 57 3).symm)

/-- Separate the 57 positions and all the unused bits without losing information. -/
def split : (Fin 10 → E) ≃ Positions × Extra :=
  (Equiv.arrowCongr (Equiv.refl _) block).trans <|
    (Equiv.arrowProdEquivProdArrow _ _ _).trans <|
    (Equiv.prodCongr (Equiv.refl _) rows).trans <|
    (Equiv.prodAssoc _ _ _).symm.trans <|
    (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)

/-- The first coordinate gives exactly the positions of the verifier. -/
theorem split_decode (w : Fin 10 → E) : (split w).1 = decode w := by
  funext i
  apply Fin.ext
  exact block_val (w ⟨i.val / 6, by omega⟩) ⟨i.val % 6, Nat.mod_lt _ (by decide)⟩

/-- A uniform choice in a space equivalent to a product can be sampled by
choosing the two coordinates independently. -/
private theorem product_mean {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Nonempty A] [Nonempty B] [Nonempty C] (e : A ≃ B × C) (f : A → ℝ) :
    mean (uniform A) f =
      mean (uniform B) (fun b ↦ mean (uniform C) fun c ↦ f (e.symm (b, c))) := by
  simp only [mean, uniform, ← Finset.mul_sum]
  rw [← e.symm.sum_comp f, Fintype.sum_prod_type, Fintype.card_congr e, Fintype.card_prod,
    Nat.cast_mul, mul_inv, mul_assoc]

/-- Integrate any test of all the challenges, keeping the unused bits independent. -/
theorem disintegrate_mean (f : (Fin 10 → E) → ℝ) :
    mean (iid (uniform E) 10) f = mean Mixed.positions fun xs ↦
      mean (uniform Extra) fun bits ↦ f (split.symm (xs, bits)) := by
  rw [Mixed.positions, iid_uniform, iid_uniform]
  exact product_mean split f

variable {Y : Type*} [Fintype Y]

/-- The mass of a continuation is the average of its conditional masses. -/
private theorem step_mass {X : Type*} [Fintype X] (p : Law X) (k : X → Law Y) (y : Y) :
    (step p k).mass y = mean p (fun x ↦ (k x).mass y) := rfl

/-- Preserve the entire challenge stream for any stochastic continuation,
drawing the positions first and filling the remaining bits independently. -/
theorem disintegrate (complete : (Fin 10 → E) → Law Y) :
    step (iid (uniform E) 10) complete = step Mixed.positions fun xs ↦
      step (uniform Extra) fun bits ↦ complete (split.symm (xs, bits)) := by
  refine Law.ext_mass fun y ↦ ?_
  simp only [step_mass, disintegrate_mean]

/-- The inverse construction gives exactly the specified list. -/
theorem decode_fill (xs : Positions) (bits : Extra) : decode (split.symm (xs, bits)) = xs := by
  rw [← split_decode, Equiv.apply_symm_apply]

/-- A test of the positions alone integrates against the raw product law. -/
theorem decode_mean (f : Positions → ℝ) :
    mean (iid (uniform E) 10) (fun w ↦ f (decode w)) = mean Mixed.positions f := by
  rw [disintegrate_mean]
  simp only [decode_fill, mean_const]

/-- Decoding ten independent uniform challenges gives the exact 57-position law. -/
theorem decode_law :
    step (iid (uniform E) 10) (fun w ↦ fixed (decode w)) = Mixed.positions := by
  refine Law.ext_mass fun xs ↦ ?_
  refine (decode_mean (fun ys ↦ (fixed ys).mass xs)).trans ?_
  simp [mean, fixed]

/-- Any subsequent computation using the actual list sees the same distribution
as the one given the list of 57 independent positions in order. -/
theorem raw_step (k : List ℕ → Law Y) :
    step (iid (uniform E) 10) (fun w ↦ k (raw (decode w))) =
      step Mixed.positions (fun xs ↦ k (raw xs)) := by
  refine Law.ext_mass fun y ↦ ?_
  simp only [step_mass]
  exact decode_mean (fun xs ↦ (k (raw xs)).mass y)

/-- A uniform average of nonnegative real values in the verifier's number system. -/
private theorem uniform_average {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (mean (uniform X) f) =
      (Fintype.card X : ENNReal)⁻¹ * ∑ x, ENNReal.ofReal (f x) := by
  simp only [mean, uniform, ← Finset.mul_sum]
  rw [ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos),
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hf x)]

/-- In the public-coin semantics, a consecutive run of challenges has the
product law. All samples are appended to the history in order. -/
theorem feed_average {A : Type} (n : ℕ) (read : (Fin n → E) → A) (g : A → List Ev → ℝ)
    (hg : ∀ a h, 0 ≤ g a h) (h l : List Ev) :
    retExp (fun a m ↦ ENNReal.ofReal (g a m)) h l (feed n (fun w ↦ ret (read w))) =
      ENNReal.ofReal (mean (iid (uniform E) n) fun w ↦
        g (read w) (h ++ l ++ (List.ofFn w).map Ev.sample)) := by
  induction n generalizing l with
  | zero =>
    have ht := (iid (uniform E) 0).total
    rw [Fintype.sum_unique] at ht
    rw [feed, retExp, mean, Fintype.sum_unique, ht, one_mul, List.ofFn_zero,
      List.map_nil, List.append_nil]
    exact congrArg (fun w ↦ ENNReal.ofReal (g (read w) (h ++ l))) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [feed, retExp, mean_iid_succ, uniform_average]
    · refine congrArg (_ * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
      rw [ih]
      simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.map_cons,
        List.append_assoc, List.cons_append, List.nil_append]
    intro x
    exact Finset.sum_nonneg fun w _ ↦
      mul_nonneg ((iid (uniform E) n).nonneg w) (hg _ _)

/-- The verifier's expectation of any nonnegative statistic of the ordered list
and full history equals the raw position experiment with all unused bits restored. -/
theorem query_average (g : List ℕ → List Ev → ℝ) (hg : ∀ xs h, 0 ≤ g xs h) (h l : List Ev) :
    retExp (fun xs m ↦ ENNReal.ofReal (g xs m)) h l (sampleQueries 28 57) =
      ENNReal.ofReal (mean Mixed.positions fun xs ↦ mean (uniform Extra) fun bits ↦
        g (raw xs) (h ++ l ++ (List.ofFn (split.symm (xs, bits))).map Ev.sample)) := by
  rw [sample_eq, feed_average _ _ _ hg, disintegrate_mean]
  simp only [decode_fill]

/-- If the statistic only reads the list, the unused bits integrate out exactly. -/
theorem positions_average (f : List ℕ → ℝ) (hf : ∀ xs, 0 ≤ f xs) (h l : List Ev) :
    retExp (fun xs _ ↦ ENNReal.ofReal (f xs)) h l (sampleQueries 28 57) =
      ENNReal.ofReal (mean Mixed.positions fun xs ↦ f (raw xs)) := by
  rw [query_average (fun xs _ ↦ f xs) (fun xs _ ↦ hf xs)]
  simp only [mean_const]

end

end LeanVM.Privacy.QueryBits
