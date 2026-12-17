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

* over values (`descendTraceLV`): `u` lifts of a start tuple hold it on every lane
  (`liftsT_apply`), and so do its values (`liftsV`);
* over arrays (`descendTraceLA`): every lane the start's (`liftsA`), no lift the start;
* compiled (`descendTraceLC`), the shapes as numbers (`lvC`);
* fast (`descTraceFL`), with the fast folds (`foldsRev`) and a decoder (`descRevF`), the known
  rounds `min kn` of the level's.

The rounds are decoded exactly, by interpolation on the agreement set (`interpValsDecoder`).

Each is the one before (`descendTraceLV_eq`, `descendTraceLA_eq`, `descendTraceLC_eq`,
`descTraceFL_eq`).
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters Polynomial LeanVM.Protocol.Verifier
open LeanVM.Protocol.Whir.Params (codesOf)

@[expose] public section

/-! ## Lifts -/

/-- **`u` lifts of a start tuple**: the start on every lane. -/
theorem liftsT_apply : ∀ (u : ℕ) (U : (Fin 0 → Bool) → E[X]) (v : Fin u → Bool),
    liftsT U u v = U Fin.elim0
  | 0, U, v => congrArg U (funext fun i ↦ i.elim0)
  | u + 1, U, v => by
    rw [liftsT, liftT, joinT]
    split <;> exact liftsT_apply u U _

/-- `u` lifts of a start tuple's values: the start's on every lane. -/
def liftsV {n : ℕ} (u : ℕ) (V : (Fin 0 → Bool) → Fin n → E) :
    (Fin u → Bool) → Fin n → E :=
  fun _ x ↦ V Fin.elim0 x

theorem valsT_liftsT {n : ℕ} (dom : Fin n ↪ E) (u : ℕ) (U : (Fin 0 → Bool) → E[X]) :
    valsT dom (liftsT U u) = liftsV u (valsT dom U) := by
  funext v x
  simp only [valsT, liftsV, liftsT_apply]

/-- `u` lifts of a start tuple's arrays: every lane the start's; none, the start. -/
def liftsA (n u : ℕ) (VA : AV) : AV :=
  if u = 0 then VA else
    Array.ofFn fun x : Fin n ↦ Array.ofFn fun _ : Fin (2 ^ u) ↦ (VA.getD x #[]).getD 0 0

theorem liftsV_zero {n : ℕ} (V : (Fin 0 → Bool) → Fin n → E) : liftsV 0 V = V := by
  funext v x
  exact congrArg (V · x) (funext fun i ↦ i.elim0)

theorem toAV_liftsV (n u : ℕ) (V : (Fin 0 → Bool) → Fin n → E) :
    toAV n u (liftsV u V) = liftsA n u (toAV n 0 V) := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · rw [liftsV_zero, liftsA, ite_eq_left rfl]
  rw [liftsA, ite_eq_right (show u ≠ 0 by omega), toAV_zero]
  unfold toAV liftsV
  refine congrArg Array.ofFn (funext fun x ↦ congrArg Array.ofFn (funext fun k ↦ ?_))
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, x.isLt, ↓reduceDIte,
    Option.getD_some]
  rfl

/-! ## Over values -/

variable {D : ExactDecoder} (W : ValsDecoder D)

/-- **The descent with the first `kn` rounds known, over values.** -/
def descendTraceLV (codes : ℕ → LevelCode)
    (cs : List (ℕ × ℕ × Compile.Word)) :
    ℕ → WhirTrace → (i : ℕ) → Option (Σ k, (Fin k → Bool) → Fin (codes i).n → E)
  | kn, .final rounds folded, i => descendRoundsV W (codes i).dom (codes i).deg (codes i).A
      (laneO i cs (codes i).n) (rounds.take kn)
      (rounds.length - kn)
      (liftsV _ fun _ x ↦ polyOfAt folded (K.ofBits x))
  | kn, .mid rounds rest, i =>
    (descendTraceLV codes cs (kn - rounds.length) rest (i + 1)).bind fun T' ↦
      if h : T'.1 = (codes (i + 1)).ℓ ∧
          (codes i).κ = (codes (i + 1)).ℓ + (codes (i + 1)).κ then
        descendRoundsV W (codes i).dom (codes i).deg (codes i).A (laneO i cs (codes i).n)
          (rounds.take kn) (rounds.length - kn)
          (liftsV _ fun _ x ↦ upAt (codes (i + 1)).κ (codes (i + 1)).ℓ
            (two_pow_le_n (codes (i + 1))) h.2 (h.1 ▸ T'.2) (K.ofBits x))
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
  | kn, .mid rounds rest, i => by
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
                (valsT (codes (i + 1)).dom T) (K.ofBits x)) =
              valsT (codes i).dom (midStart codes i ⟨_, T⟩ ⟨rfl, h2⟩) := by
            funext _ x
            exact upAt_eq (codes (i + 1)) _ h2 (by have := (codes i).h64; omega)
              (by have := (codes i).h64; omega) T (K.ofBits x)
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
  | kn, .final rounds folded, i => descendRoundsA (codes i).dom (codes i).deg (codes i).A
      (OAs.getD i #[]) (rounds.take kn) (rounds.length - kn)
      (liftsA (codes i).n (rounds.length - kn)
        (Array.ofFn fun x : Fin (codes i).n ↦ #[polyOfAtH folded x]))
  | kn, .mid rounds rest, i =>
    (descendTraceLA codes OAs (kn - rounds.length) rest (i + 1)).bind fun T' ↦
      if T'.1 = (codes (i + 1)).ℓ ∧ (codes i).κ = (codes (i + 1)).ℓ + (codes (i + 1)).κ then
        descendRoundsA (codes i).dom (codes i).deg (codes i).A (OAs.getD i #[])
          (rounds.take kn) (rounds.length - kn)
          (liftsA (codes i).n (rounds.length - kn)
            (upAtA (codes i).κ (codes (i + 1)).κ (codes (i + 1)).ℓ (codes i).R T'.2))
      else none

/-- **The descent over arrays is the descent over values**, decoding by interpolation. -/
theorem descendTraceLA_eq (codes : ℕ → LevelCode) (cs : List (ℕ × ℕ × Compile.Word))
    {OAs : List AV}
    (hO : ∀ i j (v : Fin (codes i).n), laneO i cs (codes i).n j v =
      ((OAs.getD i #[]).getD v #[]).getD j 0) :
    ∀ (kn : ℕ) (tr : WhirTrace) (i : ℕ), descendTraceLA codes OAs kn tr i =
      (descendTraceLV interpValsDecoder codes cs kn tr i).map toAVS
  | kn, .final rounds folded, i => by
    have hV : (Array.ofFn fun x : Fin (codes i).n ↦ #[polyOfAtH folded x]) =
        toAV (codes i).n 0 fun _ x ↦ polyOfAt folded (K.ofBits x) := by
      rw [toAV_zero]
      simp only [polyOfAtH_eq]
    rw [descendTraceLA, descendTraceLV, hV, ← toAV_liftsV, descendRoundsA_eq _ _ _ (hO i)]
  | kn, .mid rounds rest, i => by
    rw [descendTraceLA, descendTraceLV, descendTraceLA_eq codes cs hO _ rest (i + 1)]
    rcases descendTraceLV interpValsDecoder codes cs (kn - rounds.length) rest (i + 1) with
      _ | ⟨k, V'⟩
    · rfl
    · simp only [Option.map_some, Option.bind_some, toAVS]
      by_cases h1 : k = (codes (i + 1)).ℓ
      · subst h1
        by_cases h2 : (codes i).κ = (codes (i + 1)).ℓ + (codes (i + 1)).κ
        · rw [ite_eq_left ⟨rfl, h2⟩, dite_eq_left ⟨rfl, h2⟩,
            upAtA_eq' (two_pow_le_n (codes (i + 1))) h2 (codes i).h64 (codes i).hR V',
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
    descRevC (2 ^ (s.1 + s.2.1)) (2 ^ s.1 - 1) s.2.2.2 (OAs.getD i #[])
      (rounds.take kn).reverse (rounds.length - kn)
      (liftsA (2 ^ (s.1 + s.2.1)) (rounds.length - kn)
        (Array.ofFn fun x : Fin (2 ^ (s.1 + s.2.1)) ↦ #[polyOfAtH folded x]))
  | kn, .mid rounds rest, i =>
    (descendTraceLC μ R OAs (kn - rounds.length) rest (i + 1)).bind fun T' ↦
      let s := lvC μ R i
      let s' := lvC μ R (i + 1)
      if T'.1 = s'.2.2.1 ∧ s.1 = s'.2.2.1 + s'.1 then
        descRevC (2 ^ (s.1 + s.2.1)) (2 ^ s.1 - 1) s.2.2.2 (OAs.getD i #[])
          (rounds.take kn).reverse (rounds.length - kn)
          (liftsA (2 ^ (s.1 + s.2.1)) (rounds.length - kn)
            (upAtA s.1 s'.1 s'.2.2.1 s.2.1 T'.2))
      else none

theorem descendTraceLC_eq (μ R : ℕ) (OAs : List AV) : ∀ (kn : ℕ) (tr : WhirTrace) (i : ℕ),
    descendTraceLC μ R OAs kn tr i = descendTraceLA (codesOf μ R) OAs kn tr i
  | kn, .final rounds folded, i => by
    rw [descendTraceLC, descendTraceLA]
    exact descRevC_eq (codesOf μ R i).h64 _ _ _ _ _ _
  | kn, .mid rounds rest, i => by
    rw [descendTraceLC, descendTraceLA, descendTraceLC_eq μ R OAs _ rest (i + 1)]
    refine congrArg _ (funext fun T' ↦ ?_)
    dsimp only [lvC]
    split_ifs
    · exact descRevC_eq (codesOf μ R i).h64 _ _ _ _ _ _
    · rfl

end

end LeanVM.Protocol.Whir.Sound

namespace LeanVM.Protocol.Whir.Fast

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound

@[expose] public section

/-- **A level's descent with its first `k` rounds known**, fast form: the start lifted past the
unknown rounds, the known ones decoded. -/
def levelLF (dec : Decoder) (n d A : ℕ) (OA : AV) (rounds : List E) (k : ℕ)
    (VA : AV) : Option (ℕ × AV) :=
  descRevF dec n d A (foldsRev n OA (rounds.take k).reverse) (rounds.length - k)
    (liftsA n (rounds.length - k) VA)

/-- **The descent with the first `kn` rounds known, fast form.** -/
def descTraceFL (dec : Decoder) (ht : Array (Array K)) (μ R : ℕ) (OAs : List AV) :
    ℕ → WhirTrace → ℕ → Option (ℕ × AV)
  | kn, .final rounds folded, i =>
    let s := lvC μ R i
    let n := 2 ^ (s.1 + s.2.1)
    let pv := polyDom ht (s.1 + s.2.1) folded
    levelLF dec n (2 ^ s.1 - 1) s.2.2.2 (OAs.getD i #[]) rounds
      (min kn rounds.length) (Array.ofFn fun x : Fin n ↦ #[pv.getD x 0])
  | kn, .mid rounds rest, i =>
    (descTraceFL dec ht μ R OAs (kn - rounds.length) rest (i + 1)).bind fun T' ↦
    let s := lvC μ R i
    let s' := lvC μ R (i + 1)
    let n := 2 ^ (s.1 + s.2.1)
    if T'.1 = s'.2.2.1 ∧ s.1 = s'.2.2.1 + s'.1 then
      levelLF dec n (2 ^ s.1 - 1) s.2.2.2 (OAs.getD i #[]) rounds
        (min kn rounds.length) (upAtF ht s.1 s'.1 s'.2.2.1 s.2.1 T'.2)
    else none

theorem take_min_length {α : Type} (l : List α) (kn : ℕ) :
    l.take (min kn l.length) = l.take kn := by
  rw [← List.take_take, List.take_length]

theorem sub_min_length (len kn : ℕ) : len - min kn len = len - kn := by omega

/-- A level's degree is below its block length: `2^κ − 1 + 1 < 2^(κ+R)`, `R ≥ 1`. -/
theorem lvC_deg_lt (μ R i : ℕ) :
    2 ^ (lvC μ R i).1 - 1 + 1 < 2 ^ ((lvC μ R i).1 + (lvC μ R i).2.1) := by
  have hR := (Whir.Params.codesOf μ R i).hR
  rw [Nat.sub_add_cancel Nat.one_le_two_pow]
  exact Nat.pow_lt_pow_right (by norm_num) (by simp only [lvC]; omega)

theorem descTraceFL_eq {dec : Decoder} (hdec : DecSpec dec) {μ R : ℕ}
    (hlt : ∀ i, (lvC μ R i).1 + (lvC μ R i).2.1 < 64) (OAs : List AV) :
    ∀ (kn : ℕ) (tr : WhirTrace) (i : ℕ),
      descTraceFL dec hatTable μ R OAs kn tr i = descendTraceLC μ R OAs kn tr i
  | kn, .final rounds folded, i => by
    have h := lvC_le μ R i
    rw [descTraceFL, descendTraceLC, levelLF, take_min_length, sub_min_length,
      descRevF_eq hdec (hlt i) _ _ (lvC_deg_lt μ R i)]
    refine congrArg _ (congrArg _ (congrArg Array.ofFn (funext fun x ↦ ?_)))
    rw [polyDom_getD h _ x.isLt]
  | kn, .mid rounds rest, i => by
    have h := lvC_le μ R i
    rw [descTraceFL, descendTraceLC, descTraceFL_eq hdec hlt OAs _ rest (i + 1)]
    refine congrArg _ (funext fun T' ↦ ?_)
    dsimp only
    refine ite_congr rfl (fun _ ↦ ?_) fun _ ↦ rfl
    rw [levelLF, take_min_length, sub_min_length, descRevF_eq hdec (hlt i) _ _ (lvC_deg_lt μ R i),
      upAtF_eq h]

end

end LeanVM.Protocol.Whir.Fast
