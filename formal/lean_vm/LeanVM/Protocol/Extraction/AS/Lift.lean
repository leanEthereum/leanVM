/-
  LeanVM.Protocol.Extraction.AS.Lift

  The descent with lifted rounds over values, over arrays, compiled and fast.
-/

module

public import LeanVM.Protocol.Whir.Sound.Lift
public import LeanVM.Protocol.Whir.Sound.DescentC
public import LeanVM.Protocol.Whir.Fast.Descent
public import LeanVM.Protocol.Whir.Fast.Additive

/-!
# The descent with lifted rounds, over values, arrays and in fast form

`descendTraceL` (`Whir/Sound/Lift.lean`) descends a trace whose first `kn` rounds are known: at
each level the unknown rounds are lifted (`liftsT`), the known ones decoded. Its forms:

* over values (`descendTraceLV`): `u` lifts of a start tuple hold it on the all-ones lane and zero
  elsewhere (`liftsT_apply`), and so do its values (`liftsV`);
* over arrays (`descendTraceLA`): the all-ones lane is the last (`liftsA`), no lift the start;
* compiled (`descendTraceLC`), the shapes as numbers (`lvC`);
* fast (`descTraceFL`), with the fast folds (`foldsRev`) and a decoder (`descRevF`), the known
  rounds `min kn` of the level's.

Each is the one before (`descendTraceLV_eq`, `descendTraceLA_eq`, `descendTraceLC_eq`,
`descTraceFL_eq`).
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters Polynomial LeanVM.Protocol.Verifier
open LeanVM.Protocol.Whir.Params (codesOf)

@[expose] public section

/-! ## Lifts -/

/-- **`u` lifts of a start tuple**: the start on the all-ones lane, zero elsewhere. -/
theorem liftsT_apply : ∀ (u : ℕ) (U : (Fin 0 → Bool) → E[X]) (v : Fin u → Bool),
    liftsT U u v = if ∀ i, v i = true then U Fin.elim0 else 0
  | 0, U, v => by
    simp only [show ∀ i : Fin 0, v i = true from fun i ↦ i.elim0]
    exact congrArg U (funext fun i ↦ i.elim0)
  | u + 1, U, v => by
    rw [liftsT, liftT, joinT]
    simp only [liftsT_apply u, Fin.forall_fin_succ, Fin.tail]
    by_cases h : v 0 <;> simp only [h, ↓reduceIte, true_and, Bool.false_eq_true, false_and,
      Pi.zero_apply]
    exact if_congr Iff.rfl rfl rfl

/-- `u` lifts of a start tuple's values. -/
def liftsV {n : ℕ} (u : ℕ) (V : (Fin 0 → Bool) → Fin n → E) :
    (Fin u → Bool) → Fin n → E :=
  fun v x ↦ if ∀ i, v i = true then V Fin.elim0 x else 0

theorem valsT_liftsT {n : ℕ} (dom : Fin n ↪ E) (u : ℕ) (U : (Fin 0 → Bool) → E[X]) :
    valsT dom (liftsT U u) = liftsV u (valsT dom U) := by
  funext v x
  simp only [valsT, liftsV, liftsT_apply]
  split_ifs <;> simp

/-- `u` lifts of a start tuple's arrays: the last lane the start's, zero elsewhere; none, the
start. -/
def liftsA (n u : ℕ) (VA : AV) : AV :=
  if u = 0 then VA else
    Array.ofFn fun x : Fin n ↦ Array.ofFn fun k : Fin (2 ^ u) ↦
      if k.val + 1 = 2 ^ u then (VA.getD x #[]).getD 0 0 else 0

/-- The index below `2^u` whose bits are all set is the last. -/
theorem forall_testBit_iff {u k : ℕ} (hk : k < 2 ^ u) :
    (∀ i : Fin u, k.testBit i = true) ↔ k + 1 = 2 ^ u := by
  constructor
  · intro h
    have : k = 2 ^ u - 1 := Nat.eq_of_testBit_eq fun i ↦ by
      rw [Nat.testBit_two_pow_sub_one]
      by_cases hi : i < u
      · rw [h ⟨i, hi⟩, decide_eq_true hi]
      · rw [decide_eq_false hi]
        exact Nat.testBit_lt_two_pow
          (lt_of_lt_of_le hk (Nat.pow_le_pow_right (by omega) (by omega)))
    have := Nat.one_le_two_pow (n := u)
    omega
  · intro h i
    rw [show k = 2 ^ u - 1 by omega, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true i.isLt

theorem liftsV_zero {n : ℕ} (V : (Fin 0 → Bool) → Fin n → E) : liftsV 0 V = V := by
  funext v x
  simp only [liftsV, show ∀ i : Fin 0, v i = true from fun i ↦ i.elim0]
  exact congrArg (V · x) (funext fun i ↦ i.elim0)

theorem toAV_liftsV (n u : ℕ) (V : (Fin 0 → Bool) → Fin n → E) :
    toAV n u (liftsV u V) = liftsA n u (toAV n 0 V) := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · rw [liftsV_zero, liftsA, ite_eq_left rfl]
  rw [liftsA, ite_eq_right (show u ≠ 0 by omega), toAV_zero]
  unfold toAV liftsV
  refine congrArg Array.ofFn (funext fun x ↦ congrArg Array.ofFn (funext fun k ↦ ?_))
  simp only [bitsEquiv_symm_apply, forall_testBit_iff k.isLt, Array.getD_eq_getD_getElem?,
    Array.getElem?_ofFn, x.isLt, ↓reduceDIte, Option.getD_some]
  split_ifs <;> rfl

/-! ## Over values -/

variable {D : NearDecoder} (W : ValsDecoder D)

/-- **The descent with the first `kn` rounds known, over values.** -/
def descendTraceLV (codes : ℕ → LevelCode)
    (cs : List (ℕ × ℕ × Compile.Word)) :
    ℕ → WhirTrace → (i : ℕ) → Option (Σ k, (Fin k → Bool) → Fin (codes i).n → E)
  | kn, .final rounds folded, i => descendRoundsV W (codes i).dom (codes i).deg (codes i).thr
      (laneO i cs (codes i).n) (rounds.take kn)
      (rounds.length - kn)
      (liftsV _ fun _ x ↦ polyOfAt folded (K.ofBits x))
  | kn, .mid rounds high rest, i =>
    (descendTraceLV codes cs (kn - rounds.length) rest (i + 1)).bind fun T' ↦
      if h : T'.1 = (codes (i + 1)).ℓ ∧
          (codes i).κ = (codes (i + 1)).ℓ + (codes (i + 1)).κ then
        descendRoundsV W (codes i).dom (codes i).deg (codes i).thr (laneO i cs (codes i).n)
          (rounds.take kn) (rounds.length - kn)
          (liftsV _ fun _ x ↦ upAt (codes (i + 1)).κ (codes (i + 1)).ℓ
            (two_pow_le_n (codes (i + 1))) h.2 (h.1 ▸ T'.2) high (K.ofBits x))
      else none

/-- **The descent over values is the decoder's, evaluated.** -/
theorem descendTraceLV_eq (codes : ℕ → LevelCode) (cs : List (ℕ × ℕ × Compile.Word)) :
    ∀ (kn : ℕ) (tr : WhirTrace) (i : ℕ), descendTraceLV W codes cs kn tr i =
      (descendTraceL D codes cs kn tr i).map (valsS (codes i).dom)
  | kn, .final rounds folded, i => by
    have hU : (fun (_ : Fin 0 → Bool) (x : Fin (codes i).n) ↦ polyOfAt folded (K.ofBits x)) =
        valsT (codes i).dom (fun _ ↦ polyOf folded) := by
      funext _ x
      rw [polyOfAt_eq]
      rfl
    rw [descendTraceLV, descendTraceL, hU, ← valsT_liftsT, descendRoundsV_eq W]
  | kn, .mid rounds high rest, i => by
    rw [descendTraceLV, descendTraceL, descendTraceLV_eq codes cs _ rest (i + 1)]
    rcases descendTraceL D codes cs (kn - rounds.length) rest (i + 1) with _ | ⟨k, T⟩
    · rfl
    · simp only [Option.map_some, Option.bind_some, valsS]
      by_cases h1 : k = (codes (i + 1)).ℓ
      · subst h1
        by_cases h2 : (codes i).κ = (codes (i + 1)).ℓ + (codes (i + 1)).κ
        · rw [dite_eq_left ⟨rfl, h2⟩, dite_eq_left ⟨rfl, h2⟩]
          have hU : (fun (_ : Fin 0 → Bool) (x : Fin (codes i).n) ↦
              upAt (codes (i + 1)).κ (codes (i + 1)).ℓ (two_pow_le_n (codes (i + 1))) h2
                (valsT (codes (i + 1)).dom T) high (K.ofBits x)) =
              valsT (codes i).dom (midStart codes i high ⟨_, T⟩ ⟨rfl, h2⟩) := by
            funext _ x
            exact upAt_eq (codes (i + 1)) _ h2 (by have := (codes i).h64; omega)
              (by have := (codes i).h64; omega) T high (K.ofBits x)
          dsimp only
          rw [hU, ← valsT_liftsT, descendRoundsV_eq W]
        · simp only [h2, and_false, ↓reduceDIte, Option.map_none]
      · have h : ¬ (k = (codes (i + 1)).ℓ ∧
            (codes i).κ = (codes (i + 1)).ℓ + (codes (i + 1)).κ) := fun h ↦ h1 h.1
        simp only [h, ↓reduceDIte, Option.map_none]

/-! ## Over arrays -/

/-- **The descent with the first `kn` rounds known, over arrays.** -/
def descendTraceLA (codes : ℕ → LevelCode) (OAs : List AV) :
    ℕ → WhirTrace → ℕ → Option (ℕ × AV)
  | kn, .final rounds folded, i => descendRoundsA (codes i).dom (codes i).deg (codes i).thr
      (OAs.getD i #[]) (rounds.take kn) (rounds.length - kn)
      (liftsA (codes i).n (rounds.length - kn)
        (Array.ofFn fun x : Fin (codes i).n ↦ #[polyOfAtH folded x]))
  | kn, .mid rounds high rest, i =>
    (descendTraceLA codes OAs (kn - rounds.length) rest (i + 1)).bind fun T' ↦
      if T'.1 = (codes (i + 1)).ℓ ∧ (codes i).κ = (codes (i + 1)).ℓ + (codes (i + 1)).κ then
        descendRoundsA (codes i).dom (codes i).deg (codes i).thr (OAs.getD i #[])
          (rounds.take kn) (rounds.length - kn)
          (liftsA (codes i).n (rounds.length - kn)
            (upAtA (codes i).κ (codes (i + 1)).κ (codes (i + 1)).ℓ (codes i).R T'.2 high))
      else none

/-- **The descent over arrays is the descent over values**, with one-error decoding. -/
theorem descendTraceLA_eq (codes : ℕ → LevelCode) (cs : List (ℕ × ℕ × Compile.Word))
    {OAs : List AV}
    (hO : ∀ i j (v : Fin (codes i).n), laneO i cs (codes i).n j v =
      ((OAs.getD i #[]).getD v #[]).getD j 0) :
    ∀ (kn : ℕ) (tr : WhirTrace) (i : ℕ), descendTraceLA codes OAs kn tr i =
      (descendTraceLV newtonValsDecoder codes cs kn tr i).map toAVS
  | kn, .final rounds folded, i => by
    have hV : (Array.ofFn fun x : Fin (codes i).n ↦ #[polyOfAtH folded x]) =
        toAV (codes i).n 0 fun _ x ↦ polyOfAt folded (K.ofBits x) := by
      rw [toAV_zero]
      simp only [polyOfAtH_eq]
    rw [descendTraceLA, descendTraceLV, hV, ← toAV_liftsV, descendRoundsA_eq _ _ _ (hO i)]
  | kn, .mid rounds high rest, i => by
    rw [descendTraceLA, descendTraceLV, descendTraceLA_eq codes cs hO _ rest (i + 1)]
    rcases descendTraceLV newtonValsDecoder codes cs (kn - rounds.length) rest (i + 1) with
      _ | ⟨k, V'⟩
    · rfl
    · simp only [Option.map_some, Option.bind_some, toAVS]
      by_cases h1 : k = (codes (i + 1)).ℓ
      · subst h1
        by_cases h2 : (codes i).κ = (codes (i + 1)).ℓ + (codes (i + 1)).κ
        · rw [ite_eq_left ⟨rfl, h2⟩, dite_eq_left ⟨rfl, h2⟩,
            upAtA_eq' (two_pow_le_n (codes (i + 1))) h2 (codes i).h64 (codes i).hR V' high,
            ← toAV_liftsV]
          exact descendRoundsA_eq _ _ _ (hO i) _ _ _
        · rw [ite_eq_right fun h ↦ h2 h.2, dite_eq_right fun h ↦ h2 h.2]
          rfl
      · rw [ite_eq_right fun h ↦ h1 h.1, dite_eq_right fun h ↦ h1 h.1]
        rfl

/-! ## Compiled form -/

/-- **The descent with the first `kn` rounds known, compiled form.** -/
def descendTraceLC (μ R : ℕ) (OAs : List AV) : ℕ → WhirTrace → ℕ → Option (ℕ × AV)
  | kn, .final rounds folded, i =>
    let s := lvC μ R i
    descRevC (2 ^ (s.1 + s.2.1)) (2 ^ s.1 - 1 + s.2.2.1) s.2.2.2 s.2.2.1 (OAs.getD i #[])
      (rounds.take kn).reverse (rounds.length - kn)
      (liftsA (2 ^ (s.1 + s.2.1)) (rounds.length - kn)
        (Array.ofFn fun x : Fin (2 ^ (s.1 + s.2.1)) ↦ #[polyOfAtH folded x]))
  | kn, .mid rounds high rest, i =>
    (descendTraceLC μ R OAs (kn - rounds.length) rest (i + 1)).bind fun T' ↦
      let s := lvC μ R i
      let s' := lvC μ R (i + 1)
      if T'.1 = s'.2.2.1 ∧ s.1 = s'.2.2.1 + s'.1 then
        descRevC (2 ^ (s.1 + s.2.1)) (2 ^ s.1 - 1 + s.2.2.1) s.2.2.2 s.2.2.1 (OAs.getD i #[])
          (rounds.take kn).reverse (rounds.length - kn)
          (liftsA (2 ^ (s.1 + s.2.1)) (rounds.length - kn)
            (upAtA s.1 s'.1 s'.2.2.1 s.2.1 T'.2 high))
      else none

theorem descendTraceLC_eq (μ R : ℕ) (OAs : List AV) : ∀ (kn : ℕ) (tr : WhirTrace) (i : ℕ),
    descendTraceLC μ R OAs kn tr i = descendTraceLA (codesOf μ R) OAs kn tr i
  | kn, .final rounds folded, i => by
    rw [descendTraceLC, descendTraceLA, lvC_eq]
    exact descRevC_eq (codesOf μ R i).h64 _ _ _ _ _ _ _
  | kn, .mid rounds high rest, i => by
    rw [descendTraceLC, descendTraceLA, descendTraceLC_eq μ R OAs _ rest (i + 1), lvC_eq, lvC_eq]
    refine congrArg _ (funext fun T' ↦ ?_)
    dsimp only
    split_ifs
    · exact descRevC_eq (codesOf μ R i).h64 _ _ _ _ _ _ _
    · rfl

end

end LeanVM.Protocol.Whir.Sound

namespace LeanVM.Protocol.Whir.Fast

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound

@[expose] public section

/-- **A level's descent with its first `k` rounds known**, fast form: the start lifted past the
unknown rounds, the known ones decoded. -/
def levelLF (dec : Decoder) (n d A ℓ : ℕ) (OA : AV) (rounds : List FoldRound) (k : ℕ)
    (VA : AV) : Option (ℕ × AV) :=
  descRevF dec n d A ℓ (foldsRev n OA (rounds.take k).reverse) (rounds.length - k)
    (liftsA n (rounds.length - k) VA)

/-- **The descent with the first `kn` rounds known, fast form.** -/
def descTraceFL (dec : Decoder) (ht : Array (Array K)) (μ R : ℕ) (OAs : List AV) :
    ℕ → WhirTrace → ℕ → Option (ℕ × AV)
  | kn, .final rounds folded, i =>
    let s := lvC μ R i
    let n := 2 ^ (s.1 + s.2.1)
    let pv := polyDom ht (s.1 + s.2.1) folded
    levelLF dec n (2 ^ s.1 - 1 + s.2.2.1) s.2.2.2 s.2.2.1 (OAs.getD i #[]) rounds
      (min kn rounds.length) (Array.ofFn fun x : Fin n ↦ #[pv.getD x 0])
  | kn, .mid rounds high rest, i =>
    (descTraceFL dec ht μ R OAs (kn - rounds.length) rest (i + 1)).bind fun T' ↦
    let s := lvC μ R i
    let s' := lvC μ R (i + 1)
    let n := 2 ^ (s.1 + s.2.1)
    if T'.1 = s'.2.2.1 ∧ s.1 = s'.2.2.1 + s'.1 then
      levelLF dec n (2 ^ s.1 - 1 + s.2.2.1) s.2.2.2 s.2.2.1 (OAs.getD i #[]) rounds
        (min kn rounds.length) (upAtF ht s.1 s'.1 s'.2.2.1 s.2.1 T'.2 high)
    else none

theorem take_min_length {α : Type} (l : List α) (kn : ℕ) :
    l.take (min kn l.length) = l.take kn := by
  rw [← List.take_take, List.take_length]

theorem sub_min_length (len kn : ℕ) : len - min kn len = len - kn := by omega

theorem descTraceFL_eq {dec : Decoder} (hdec : DecSpec dec) {μ R : ℕ}
    (hlt : ∀ i, (lvC μ R i).1 + (lvC μ R i).2.1 < 64) (OAs : List AV) :
    ∀ (kn : ℕ) (tr : WhirTrace) (i : ℕ),
      descTraceFL dec hatTable μ R OAs kn tr i = descendTraceLC μ R OAs kn tr i
  | kn, .final rounds folded, i => by
    have h := lvC_le μ R i
    rw [descTraceFL, descendTraceLC, levelLF, take_min_length, sub_min_length,
      descRevF_eq hdec (hlt i)]
    refine congrArg _ (congrArg _ (congrArg Array.ofFn (funext fun x ↦ ?_)))
    rw [polyDom_getD h _ x.isLt]
  | kn, .mid rounds high rest, i => by
    have h := lvC_le μ R i
    rw [descTraceFL, descendTraceLC, descTraceFL_eq hdec hlt OAs _ rest (i + 1)]
    refine congrArg _ (funext fun T' ↦ ?_)
    dsimp only
    refine ite_congr rfl (fun _ ↦ ?_) fun _ ↦ rfl
    rw [levelLF, take_min_length, sub_min_length, descRevF_eq hdec (hlt i), upAtF_eq h]

end

end LeanVM.Protocol.Whir.Fast
