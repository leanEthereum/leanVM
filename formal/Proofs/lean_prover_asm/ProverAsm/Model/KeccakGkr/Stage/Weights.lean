module

public import ProverAsm.Model.KeccakGkr.Open.Lemmas
import ProverAsm.Heavy
public meta import Spec.Verifier.Layout

/-!
# The verifier crate's `weights_of` and `input_weights`

`input_weights` (`crates/verifier/src/keccak.rs`) lays the weights of a claim combining the
`KECCAK` table's input words by `rho` over `q_keccak`'s slots and bits, flat, entry `64·slot + z`;
the statement's `inputSlotWeights` is the same table by slot then bit. `inputWeights_getD`: they
agree entry by entry. The model (`weightsOf`, `inputWeights`) is the Rust's
loop; the input words' windows are the statement's `inputWordWindows`, which the Rust's table
`INPUT_WINDOWS` follows, and each window lies in one slot and one word
(`inputWordWindows_bounds`), so the flat index and the shift `1 << (to + z)` do not wrap.
-/

namespace ProverAsm.Model.KeccakGkr.Stage

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverAsm.Model.KeccakGkr

@[expose] public section

/-- **`weights_of`**: for each word `w` of `words`, each of its windows and each bit `z` of the
window, `words[w] · x^(to + z)` added at `64·slot + from + z` of `len` zeros. -/
def weightsOf (windows : Nat → List Window) (words : List E) (len : Nat) : Array E :=
  (List.range words.length).foldl (fun acc w ↦
    (windows w).foldl (fun acc win ↦
      (List.range win.len).foldl (fun acc z ↦
        acc.modify (64 * win.slot + win.fromBit + z)
          (· + words.getD w 0 * ofK (K.ofLane ((1 : UInt64) <<< (win.toBit + z).toUInt64))))
        acc) acc)
    (Array.replicate len 0)

/-- **`input_weights`**: the input words' first `keccakInputWords` weights over `q_keccak`'s
`64` slots. -/
def inputWeights (rho : List E) : Array E :=
  weightsOf inputWordWindows (rho.take keccakInputWords) (64 * (qkeccakSlots + qkeccakSpare))

/-! ## The windows -/

/-- Every input word's window lies in one of `q_keccak`'s `64` slots and within a word. -/
theorem inputWordWindows_bounds :
    (List.range keccakInputWords).all (fun v ↦ (inputWordWindows v).all fun win ↦
      decide (win.slot < 64 ∧ win.fromBit + win.len ≤ 64 ∧ win.toBit + win.len ≤ 64)) = true := by
  heavy_decide

theorem window_bounds {v : Nat} (hv : v < keccakInputWords) {win : Window}
    (hw : win ∈ inputWordWindows v) :
    win.slot < 64 ∧ win.fromBit + win.len ≤ 64 ∧ win.toBit + win.len ≤ 64 := by
  have h := inputWordWindows_bounds
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h v hv win hw

theorem qkeccak_slots : qkeccakSlots + qkeccakSpare = 64 := by heavy_decide

/-- The shift `1 << k` of a lane, below `64`, is `x^k`. -/
theorem shift_eq {k : Nat} (hk : k < 64) :
    ofK (K.ofLane ((1 : UInt64) <<< k.toUInt64)) = eOfNat (2 ^ k) := by
  unfold eOfNat K.ofBits
  congr 2
  have hp : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat]
  have hk' : k.toUInt64.toNat = k := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [hk', Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.one_shiftLeft,
    Nat.mod_eq_of_lt hp, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hp]

/-! ## The flat table -/

/-- What word `w` adds at flat index `X`. -/
def flatTerm (words : List E) (w X : Nat) : E :=
  ((inputWordWindows w).map fun win ↦ ((List.range win.len).map fun z ↦
    if X = 64 * win.slot + win.fromBit + z then
      words.getD w 0 * ofK (K.ofLane ((1 : UInt64) <<< (win.toBit + z).toUInt64))
    else 0).sum).sum

theorem weightsOf_getD (words : List E) {X : Nat} (hX : X < 64 * 64) :
    (weightsOf inputWordWindows words (64 * 64)).getD X 0 =
      ((List.range words.length).map fun w ↦ flatTerm words w X).sum := by
  unfold weightsOf
  rw [adds_foldl_getD (g := fun w X ↦ flatTerm words w X) ?_ (by simpa using hX)]
  · simp [Array.getD_eq_getD_getElem?, show X < 64 * 64 from hX]
  · intro w
    unfold flatTerm
    refine adds_foldl fun win ↦ ?_
    exact adds_foldl fun z ↦ adds_modify _ _

/-! ## The statement's table -/

/-- What word `v` adds at slot `o`, bit `z'`. -/
def slotTerm (rho : List E) (v o z' : Nat) : E :=
  ((inputWordWindows v).map fun win ↦ ((List.range win.len).map fun z ↦
    if o = win.slot ∧ z' = win.fromBit + z then rho.getD v 0 * eOfNat (2 ^ (win.toBit + z))
    else 0).sum).sum

/-- A table of `64` rows of `64`. -/
def Square (A : Array (Array E)) : Prop := A.size = 64 ∧ ∀ o < 64, (A.getD o #[]).size = 64

theorem square_modify {A : Array (Array E)} (hA : Square A) (s j : Nat) (v : E) :
    Square (A.modify s fun row ↦ row.modify j (· + v)) := by
  refine ⟨by rw [Array.size_modify, hA.1], fun o ho ↦ ?_⟩
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  have := hA.2 o ho
  simp only [Array.getD_eq_getD_getElem?] at this
  by_cases h : s = o
  · subst h
    cases hr : A[s]? with
    | none => simp_all
    | some r => simp_all [Array.size_modify]
  · simp [h, this]

theorem getD_modify2 {A : Array (Array E)} (hA : Square A) (s j : Nat) (v : E) {o z : Nat}
    (ho : o < 64) (hz : z < 64) :
    ((A.modify s fun row ↦ row.modify j (· + v)).getD o #[]).getD z 0 =
      (A.getD o #[]).getD z 0 + if o = s ∧ z = j then v else 0 := by
  have hrow := hA.2 o ho
  have hsize : o < A.size := by rw [hA.1]; exact ho
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getElem?_eq_getElem hsize]
    at hrow ⊢
  by_cases h : s = o
  · subst h
    simp only [↓reduceIte, Option.map_some, Option.getD_some]
    have hz' : z < A[s].size := by simpa using (hrow ▸ hz : z < ((some A[s]).getD #[]).size)
    rw [← Array.getD_eq_getD_getElem?, getD_modify_add _ _ _ _ hz',
      Array.getD_eq_getD_getElem?]
    by_cases hj : z = j <;> simp [hj]
  · simp [h, Ne.symm h]

/-- A loop of such modifications keeps the table square and adds at each entry. -/
theorem foldl_square {α : Type} (f : Array (Array E) → α → Array (Array E)) (g : α → Nat → Nat → E)
    (hf : ∀ A a, Square A → Square (f A a) ∧ ∀ o < 64, ∀ z < 64,
      ((f A a).getD o #[]).getD z 0 = (A.getD o #[]).getD z 0 + g a o z) :
    ∀ (l : List α) (A : Array (Array E)), Square A → Square (l.foldl f A) ∧ ∀ o < 64, ∀ z < 64,
      ((l.foldl f A).getD o #[]).getD z 0 = (A.getD o #[]).getD z 0 + (l.map (g · o z)).sum
  | [], A, hA => ⟨hA, fun _ _ _ _ ↦ by simp⟩
  | a :: l, A, hA => by
    obtain ⟨h1, h2⟩ := hf A a hA
    obtain ⟨h3, h4⟩ := foldl_square f g hf l (f A a) h1
    refine ⟨h3, fun o ho z hz ↦ ?_⟩
    rw [List.foldl_cons, h4 o ho z hz, h2 o ho z hz, List.map_cons, List.sum_cons, add_assoc]

theorem square_zero : Square (Array.replicate 64 (Array.replicate 64 (0 : E))) :=
  ⟨by simp, fun o ho ↦ by simp [Array.getD_eq_getD_getElem?, ho]⟩

theorem inputSlotWeights_getD (rho : List E) {o z' : Nat} (ho : o < 64) (hz : z' < 64) :
    ((inputSlotWeights rho).getD o #[]).getD z' 0 =
      ((List.range keccakInputWords).map fun v ↦ slotTerm rho v o z').sum := by
  unfold inputSlotWeights
  have step : ∀ v, ∀ A, Square A → Square ((inputWordWindows v).foldl (fun acc win ↦
      (List.range win.len).foldl (fun acc z ↦ acc.modify win.slot fun row ↦
        row.modify (win.fromBit + z) (· + rho.getD v 0 * eOfNat (2 ^ (win.toBit + z)))) acc) A) ∧
      ∀ o < 64, ∀ z' < 64, (((inputWordWindows v).foldl (fun acc win ↦
        (List.range win.len).foldl (fun acc z ↦ acc.modify win.slot fun row ↦
          row.modify (win.fromBit + z) (· + rho.getD v 0 * eOfNat (2 ^ (win.toBit + z)))) acc)
            A).getD o #[]).getD z' 0 = (A.getD o #[]).getD z' 0 + slotTerm rho v o z' := by
    intro v
    refine foldl_square _ (fun win o z' ↦ ((List.range win.len).map fun z ↦
      if o = win.slot ∧ z' = win.fromBit + z then rho.getD v 0 * eOfNat (2 ^ (win.toBit + z))
      else 0).sum) ?_ (inputWordWindows v)
    intro A win hA
    exact foldl_square _ (fun z o z' ↦ if o = win.slot ∧ z' = win.fromBit + z then
        rho.getD v 0 * eOfNat (2 ^ (win.toBit + z)) else 0)
      (fun A z hA ↦ ⟨square_modify hA _ _ _, fun o ho z' hz ↦ getD_modify2 hA _ _ _ ho hz⟩)
      (List.range win.len) A hA
  rw [(foldl_square _ (fun v o z' ↦ slotTerm rho v o z') (fun A v hA ↦ step v A hA)
    (List.range keccakInputWords) _ square_zero).2 o ho z' hz]
  simp [Array.getD_eq_getD_getElem?, ho, hz]

/-! ## The two agree -/

/-- Word `w`'s terms agree, the windows within a slot and a word. -/
theorem flatTerm_eq (rho : List E) {w : Nat} (hw : w < keccakInputWords) {o z' : Nat}
    (hz : z' < 64) :
    flatTerm (rho.take keccakInputWords) w (64 * o + z') = slotTerm rho w o z' := by
  unfold flatTerm slotTerm
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos' hw, ← List.getD_eq_getElem?_getD]
  refine congrArg List.sum (List.map_congr_left fun win hwin ↦ ?_)
  obtain ⟨hs, hf, ht⟩ := window_bounds hw hwin
  refine congrArg List.sum (List.map_congr_left fun z hz' ↦ ?_)
  rw [List.mem_range] at hz'
  have hiff : 64 * o + z' = 64 * win.slot + win.fromBit + z ↔ o = win.slot ∧ z' = win.fromBit + z := by
    omega
  simp only [hiff, shift_eq (show win.toBit + z < 64 by omega)]

/-- A word past `rho` adds nothing. -/
theorem slotTerm_eq_zero (rho : List E) {v : Nat} (hv : rho.length ≤ v) (o z' : Nat) :
    slotTerm rho v o z' = 0 := by
  unfold slotTerm
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hv, Option.getD_none]
  simp

/-- **`input_weights` is `inputSlotWeights`**, entry `64·o + z` against slot `o`, bit `z`. -/
theorem inputWeights_getD (rho : List E) {o z' : Nat} (ho : o < 64) (hz : z' < 64) :
    (inputWeights rho).getD (64 * o + z') 0 = ((inputSlotWeights rho).getD o #[]).getD z' 0 := by
  have hX : 64 * o + z' < 64 * 64 := by omega
  unfold inputWeights
  rw [qkeccak_slots, weightsOf_getD _ hX, inputSlotWeights_getD rho ho hz, List.length_take]
  have hsum : ∀ n, n ≤ keccakInputWords →
      ((List.range n).map fun w ↦ flatTerm (rho.take keccakInputWords) w (64 * o + z')).sum =
        ((List.range n).map fun v ↦ slotTerm rho v o z').sum := by
    intro n hn
    exact congrArg List.sum (List.map_congr_left fun w hw ↦
      flatTerm_eq rho (by rw [List.mem_range] at hw; omega) hz)
  rw [hsum _ (Nat.min_le_left _ _)]
  -- the words past `rho` add nothing
  rcases Nat.le_total keccakInputWords rho.length with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h]
    conv_rhs => rw [← Nat.add_sub_cancel' h, List.range_add, List.map_append, List.sum_append]
    have hz0 : ((List.map (fun x ↦ rho.length + x) (List.range (keccakInputWords - rho.length))).map
        fun v ↦ slotTerm rho v o z').sum = 0 :=
      sum_map_eq_zero fun v hv ↦ by
        rw [List.mem_map] at hv
        obtain ⟨u, -, rfl⟩ := hv
        exact slotTerm_eq_zero rho (Nat.le_add_right _ _) o z'
    rw [hz0, add_zero]

end

end ProverAsm.Model.KeccakGkr.Stage
