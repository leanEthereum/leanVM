/-
  Aggregation.Guest.Packed.Net

  Networks moving lanes within a column: swaps (a permutation) and selects (each lane some lane),
  steered by control columns a generator gives.
-/

module

public import Aggregation.Guest.Packed.Col

/-!
# Lane networks

A lookup over columns (a gather) or a reordering (a sort) is a network of stages over a column of
`n` lanes of `w` bits, each a few operations on big numbers, steered by a **control** mask `C`
whose lane `i` is all ones or zero (`ctl w n K s`: bit `s` of lane `i` of the control column `K`):

* `swapIn w n d C A` swaps lanes `i` and `i + d` where lane `i` of `C` is set; `swapOk` checks
  that the swaps are disjoint and inside the column. It moves lane `i` to `swapσ cl d i`, an
  involution of `[0, n)`, whatever the control (`swapIn_spec`, `swapσ_invol`).
* `sel w n d C A` gives lane `i` the lane `i - d` where lane `i` of `C` is set; `selOk` checks
  that no lane below `d` is set. Lane `i` is lane `selσ cl d i` of the input (`sel_spec`).

A network (`Net.run`) is a list of stages; `Net.run_spec`: one map `σ` of `[0, n)` into itself,
fixed by the control alone, gives every column's output lane `i` as its input lane `σ i`, and
`σ` is onto `[0, n)` when every stage swaps (`Net.Perm`). So the outputs of one network over
several columns are the same rows, and a check of the output rows reaches every input row: a
generator's control can misroute, never forge or drop a row.
-/

namespace LeanVM.Guest.Packed

@[expose] public section

/-- The control mask of stage bit `s`: lane `i` all ones when bit `s` of lane `i` of `K` is set. -/
def ctl (w n K s : ℕ) : ℕ := Nat.mul (Nat.land (Nat.shiftRight K s) (ones w n)) (Nat.sub (Nat.pow 2 w) 1)

/-- The difference of lane `i` and lane `i + d`, where lane `i` of `C` is set. -/
def swapX (w d C A : ℕ) : ℕ := Nat.land (Nat.xor A (Nat.shiftRight A (Nat.mul w d))) C

/-- Lanes `i` and `i + d` swapped where lane `i` of `C` is set. -/
def swapIn (w n d C A : ℕ) : ℕ :=
  Nat.xor (Nat.xor A (swapX w d C A)) (Nat.land (Nat.shiftLeft (swapX w d C A) (Nat.mul w d)) (Nat.sub (Nat.pow 2 (Nat.mul w n)) 1))

/-- The swaps of `C` at distance `d` are disjoint and inside `n` lanes. -/
def swapOk (w n d C : ℕ) : Bool := Nat.beq (Nat.land C (Nat.shiftLeft C (Nat.mul w d))) 0 && fits w (Nat.sub n d) C

/-- Lane `i` takes lane `i - d` where lane `i` of `C` is set. -/
def sel (w n d C A : ℕ) : ℕ :=
  Nat.lor (Nat.land A (Nat.xor C (Nat.sub (Nat.pow 2 (Nat.mul w n)) 1))) (Nat.land (Nat.shiftLeft A (Nat.mul w d)) C)

/-- No lane below `d` of `C` is set. -/
def selOk (w d C : ℕ) : Bool := Nat.beq (Nat.land C (Nat.sub (Nat.pow 2 (Nat.mul w d)) 1)) 0

/-- Where a swap stage takes lane `i` from. -/
def swapσ (cl : ℕ → Bool) (d i : ℕ) : ℕ := if cl i then i + d else if d ≤ i ∧ cl (i - d) = true then i - d else i

/-- Where a select stage takes lane `i` from. -/
def selσ (cl : ℕ → Bool) (d i : ℕ) : ℕ := if cl i then i - d else i

/-- A stage: a swap (`true`) or a select at distance `d`, with control bit `s` of column `K`. -/
structure Stage where
  swap : Bool
  d : ℕ
  K : ℕ
  s : ℕ

namespace Net

/-- The stages in order. -/
def run (w n : ℕ) (st : List Stage) (A : ℕ) : ℕ :=
  List.foldl (fun A g ↦ bif g.swap then swapIn w n g.d (ctl w n g.K g.s) A else sel w n g.d (ctl w n g.K g.s) A) A st

/-- Every stage's control is valid. -/
def ok (w n : ℕ) (st : List Stage) : Bool :=
  st.all fun g ↦ bif g.swap then swapOk w n g.d (ctl w n g.K g.s) else selOk w g.d (ctl w n g.K g.s)

end Net

/-! ## Lanes -/

variable {w n i s : ℕ}

theorem lane_eq_zero_of_lt {x m : ℕ} (hx : x < 2 ^ (w * m)) (hi : m ≤ i) : lane x w i = 0 := by
  rw [lane_eq, Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left w hi)))]
  rfl

theorem lane_shiftLeft (x d i : ℕ) :
    lane (x <<< (w * d)) w i = if d ≤ i then lane x w (i - d) else 0 := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_lane]
  by_cases hj : j < w
  · simp only [hj, decide_true, Bool.true_and, Nat.testBit_shiftLeft]
    split_ifs with h
    · rw [testBit_lane, decide_eq_true hj, Bool.true_and]
      have : w * d ≤ w * i + j := le_trans (Nat.mul_le_mul_left w h) (Nat.le_add_right _ _)
      have e : w * i + j - w * d = w * (i - d) + j := by rw [Nat.mul_sub]; have := Nat.mul_le_mul_left w h; omega
      simp [this, e]
    · have : ¬ w * i + j ≥ w * d := by rw [ge_iff_le, not_le]; exact (mul_add_lt_mul hj).2 (by omega)
      simp [this]
  · simp only [hj, decide_false, Bool.false_and]
    split_ifs
    · exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (lane_lt x w _) (Nat.pow_le_pow_right two_pos (Nat.le_of_not_lt hj)))).symm
    · simp

theorem lane_shiftRight_mul (x d i : ℕ) : lane (x >>> (w * d)) w i = lane x w (i + d) := by
  rw [lane_eq, lane_eq, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_add, Nat.add_comm (w * d)]

theorem ctl_spec (hw : 0 < w) (hs : s < w) (K : ℕ) :
    ctl w n K s < 2 ^ (w * n) ∧ ∀ i < n, lane (ctl w n K s) w i = if (lane K w i).testBit s then 2 ^ w - 1 else 0 := by
  have h1 : (K >>> s) &&& ones w n < 2 ^ (w * n) := Nat.and_lt_two_pow _ (ones_lt hw)
  have hb : ∀ i < n, lane ((K >>> s) &&& ones w n) w i = if (lane K w i).testBit s then 1 else 0 := fun i hi ↦ by
    rw [lane_bit hw hi, testBit_lane, decide_eq_true hs, Bool.true_and]
  have hm : ctl w n K s = pack (fun i ↦ (if (lane K w i).testBit s then 1 else 0) * (2 ^ w - 1)) w n := by
    show ((K >>> s) &&& ones w n) * (2 ^ w - 1) = _
    rw [eq_pack h1, pack_mul]; exact pack_congr fun i hi ↦ by rw [hb i hi]
  have hl : ∀ i < n, (if (lane K w i).testBit s then 1 else 0) * (2 ^ w - 1) < 2 ^ w := fun i _ ↦ by
    split_ifs <;> simp
  refine ⟨hm ▸ pack_lt hl, fun i hi ↦ ?_⟩
  rw [hm, lane_pack hl, ite_lt hi]; split_ifs <;> simp

/-! ## Stages -/

section Stage

variable {cl : ℕ → Bool} {d C A : ℕ}

/-- `C`'s lanes are the control `cl`. -/
def IsCtl (w n : ℕ) (cl : ℕ → Bool) (C : ℕ) : Prop :=
  C < 2 ^ (w * n) ∧ ∀ i < n, lane C w i = if cl i then 2 ^ w - 1 else 0

theorem isCtl_ctl (hw : 0 < w) (hs : s < w) (K : ℕ) :
    IsCtl w n (fun i ↦ (lane K w i).testBit s) (ctl w n K s) := ctl_spec hw hs K

theorem and_mask {x : ℕ} (hx : x < 2 ^ w) (b : Bool) : x &&& (if b then 2 ^ w - 1 else 0) = if b then x else 0 := by
  cases b <;> simp [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

/-- The swaps are disjoint and inside the column. -/
theorem swapOk_spec (hw : 0 < w) (hC : IsCtl w n cl C) (h : swapOk w n d C = true) :
    (∀ i < n, d ≤ i → ¬ (cl i = true ∧ cl (i - d) = true)) ∧ ∀ i < n, cl i = true → i + d < n := by
  simp only [swapOk, Bool.and_eq_true, fits_iff] at h
  obtain ⟨h1, h2⟩ := h
  have hz : C &&& (C <<< (w * d)) = 0 := Nat.eq_of_beq_eq_true h1
  have hpos : 2 ^ w - 1 ≠ 0 := by have := Nat.one_lt_two_pow hw.ne'; omega
  refine ⟨fun i hi hd ⟨c1, c2⟩ ↦ ?_, fun i hi c ↦ ?_⟩
  · have := congrArg (lane · w i) hz
    simp only [lane_land, lane_shiftLeft, hd, ↓reduceIte, lane_zero_left] at this
    rw [hC.2 i hi, hC.2 (i - d) (by omega), c1, c2] at this
    simp at this; exact hpos this
  · by_contra hn
    have := lane_eq_zero_of_lt (w := w) h2 (show n - d ≤ i by omega)
    rw [hC.2 i hi, c] at this; exact hpos this

theorem swapσ_lt (hw : 0 < w) (hC : IsCtl w n cl C) (h : swapOk w n d C = true) {i : ℕ} (hi : i < n) :
    swapσ cl d i < n := by
  have := (swapOk_spec hw hC h).2 i hi
  unfold swapσ; split_ifs with h1 h2
  · exact this h1
  · omega
  · exact hi

theorem swapσ_invol (hw : 0 < w) (hC : IsCtl w n cl C) (h : swapOk w n d C = true) {i : ℕ} (hi : i < n) :
    swapσ cl d (swapσ cl d i) = i := by
  obtain ⟨hd, hin⟩ := swapOk_spec hw hC h
  by_cases c : cl i = true
  · have h1 := hin i hi c
    have h2 : cl (i + d) = false := by
      have := hd (i + d) h1 (by omega); rw [Nat.add_sub_cancel] at this; simpa [c] using this
    have e1 : swapσ cl d i = i + d := by simp [swapσ, c]
    have e2 : swapσ cl d (i + d) = i := by simp [swapσ, h2, c]
    rw [e1, e2]
  · by_cases c' : d ≤ i ∧ cl (i - d) = true
    · have e1 : swapσ cl d i = i - d := by simp [swapσ, c, c']
      have e2 : swapσ cl d (i - d) = i := by simp [swapσ, c'.2, Nat.sub_add_cancel c'.1]
      rw [e1, e2]
    · have e1 : swapσ cl d i = i := by simp [swapσ, c, c']
      rw [e1, e1]

/-- **A swap stage moves lane `swapσ cl d i` to lane `i`.** -/
theorem swapIn_spec (hw : 0 < w) (hC : IsCtl w n cl C) (h : swapOk w n d C = true) {i : ℕ} (hi : i < n) : lane (swapIn w n d C A) w i = lane A w (swapσ cl d i) := by
  obtain ⟨hd, hin⟩ := swapOk_spec hw hC h
  have hx : ∀ k < n, lane (swapX w d C A) w k = if cl k then lane A w k ^^^ lane A w (k + d) else 0 := fun k hk ↦ by
    show lane ((A ^^^ (A >>> (w * d))) &&& C) w k = _
    rw [lane_land, lane_xor, lane_shiftRight_mul, hC.2 k hk, and_mask (Nat.xor_lt_two_pow (lane_lt _ _ _) (lane_lt _ _ _))]
  show lane ((A ^^^ swapX w d C A) ^^^ ((swapX w d C A <<< (w * d)) &&& (2 ^ (w * n) - 1))) w i = _
  rw [lane_xor, lane_xor, lane_all hi, lane_shiftLeft, hx i hi]
  by_cases c : cl i = true
  · have hσ : swapσ cl d i = i + d := by simp [swapσ, c]
    rw [hσ]
    by_cases hdi : d ≤ i
    · have : cl (i - d) = false := by have := hd i hi hdi; simpa [c] using this
      simp [c, hdi, hx (i - d) (by omega), this, ← Nat.xor_assoc]
    · simp [c, hdi, ← Nat.xor_assoc]
  · by_cases c' : d ≤ i ∧ cl (i - d) = true
    · have hσ : swapσ cl d i = i - d := by simp [swapσ, c, c']
      rw [hσ, hx (i - d) (by omega)]
      simp only [c, c'.1, c'.2, Nat.sub_add_cancel c'.1, ↓reduceIte, Bool.false_eq_true, Nat.xor_zero]
      rw [Nat.xor_comm, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · have hσ : swapσ cl d i = i := by simp [swapσ, c, c']
      rw [hσ]
      by_cases hdi : d ≤ i
      · have : cl (i - d) = false := by simpa [hdi] using c'
        simp [c, hdi, hx (i - d) (by omega), this]
      · simp [c, hdi]

theorem sel_lt' {i : ℕ} (hi : i < n) : selσ cl d i < n := by
  unfold selσ; split_ifs <;> omega

/-- The selects are inside the column. -/
theorem selOk_spec (hw : 0 < w) (hC : IsCtl w n cl C) (h : selOk w d C = true) : ∀ k < n, cl k = true → d ≤ k := by
  intro k hk c
  by_contra hkd
  have hz : C &&& (2 ^ (w * d) - 1) = 0 := Nat.eq_of_beq_eq_true h
  have := congrArg (lane · w k) hz
  simp only [lane_zero_left] at this
  rw [lane_all (by omega : k < d), hC.2 k hk] at this
  simp only [c, ↓reduceIte] at this
  have := Nat.one_lt_two_pow (n := w) hw.ne'; omega

/-- **A select stage gives lane `i` the lane `selσ cl d i`.** -/
theorem sel_spec (hw : 0 < w) (hC : IsCtl w n cl C) (h : selOk w d C = true) {i : ℕ} (hi : i < n) :
    lane (sel w n d C A) w i = lane A w (selσ cl d i) := by
  show lane ((A &&& (C ^^^ (2 ^ (w * n) - 1))) ||| ((A <<< (w * d)) &&& C)) w i = _
  rw [lane_lor, lane_land, lane_land, lane_xor, lane_all_ones hi, lane_shiftLeft, hC.2 i hi]
  unfold selσ
  by_cases c : cl i = true
  · simp [c, selOk_spec hw hC h i hi c, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (lane_lt _ _ _)]
  · simp [c, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (lane_lt _ _ _)]

theorem swapIn_lt (hC : IsCtl w n cl C) (hA : A < 2 ^ (w * n)) : swapIn w n d C A < 2 ^ (w * n) :=
  Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hA (Nat.and_lt_two_pow _ hC.1))
    (Nat.and_lt_two_pow _ (Nat.sub_lt (Nat.two_pow_pos _) one_pos))

theorem sel_lt (hC : IsCtl w n cl C) : sel w n d C A < 2 ^ (w * n) :=
  Nat.or_lt_two_pow (Nat.and_lt_two_pow _ (Nat.xor_lt_two_pow hC.1 (Nat.sub_lt (Nat.two_pow_pos _) one_pos)))
    (Nat.and_lt_two_pow _ hC.1)

end Stage

/-! ## Networks -/

/-- `σ` maps `[0, n)` into itself. -/
def Into (n : ℕ) (σ : ℕ → ℕ) : Prop := ∀ i < n, σ i < n

/-- `σ` maps `[0, n)` onto itself. -/
def Onto (n : ℕ) (σ : ℕ → ℕ) : Prop := ∀ j < n, ∃ i < n, σ i = j

/-- **A network moves lanes by one map, the same for every column**: lane `i` of the output is lane
`σ i` of the input, `σ` into `[0, n)`, and onto when every stage swaps. -/
theorem Net.run_spec (hw : 0 < w) : ∀ (st : List Stage), (∀ g ∈ st, g.s < w) → Net.ok w n st = true →
    ∃ σ : ℕ → ℕ, Into n σ ∧ ((∀ g ∈ st, g.swap = true) → Onto n σ) ∧
      ∀ A < 2 ^ (w * n), Net.run w n st A < 2 ^ (w * n) ∧ ∀ i < n, lane (Net.run w n st A) w i = lane A w (σ i)
  | [], _, _ => ⟨id, fun i hi ↦ hi, fun _ j hj ↦ ⟨j, hj, rfl⟩, fun A hA ↦ ⟨hA, fun _ _ ↦ rfl⟩⟩
  | g :: st, hs, hok => by
    simp only [Net.ok, List.all_cons, Bool.and_eq_true] at hok
    obtain ⟨σ, hin, hon, hrun⟩ := Net.run_spec hw st (fun g' h ↦ hs g' (List.mem_cons_of_mem _ h)) hok.2
    have hC := isCtl_ctl (n := n) hw (hs g List.mem_cons_self) g.K
    set cl := fun i ↦ (lane g.K w i).testBit g.s
    cases hg : g.swap
    · have h1 : selOk w g.d (ctl w n g.K g.s) = true := by simpa [hg] using hok.1
      refine ⟨fun i ↦ selσ cl g.d (σ i), fun i hi ↦ sel_lt' (hin i hi),
        fun h ↦ absurd (h g List.mem_cons_self) (by simp [hg]), fun A hA ↦ ?_⟩
      have e : Net.run w n (g :: st) A = Net.run w n st (sel w n g.d (ctl w n g.K g.s) A) := by
        simp [Net.run, hg]
      obtain ⟨r1, r2⟩ := hrun _ (sel_lt hC)
      exact ⟨e ▸ r1, fun i hi ↦ by rw [e, r2 i hi, sel_spec hw hC h1 (hin i hi)]⟩
    · have h1 : swapOk w n g.d (ctl w n g.K g.s) = true := by simpa [hg] using hok.1
      refine ⟨fun i ↦ swapσ cl g.d (σ i), fun i hi ↦ swapσ_lt hw hC h1 (hin i hi), fun h j hj ↦ ?_, fun A hA ↦ ?_⟩
      · obtain ⟨i, hi, he⟩ := hon (fun g' h' ↦ h g' (List.mem_cons_of_mem _ h')) (swapσ cl g.d j) (swapσ_lt hw hC h1 hj)
        exact ⟨i, hi, by simp only; rw [he, swapσ_invol hw hC h1 hj]⟩
      · have e : Net.run w n (g :: st) A = Net.run w n st (swapIn w n g.d (ctl w n g.K g.s) A) := by
          simp [Net.run, hg]
        obtain ⟨r1, r2⟩ := hrun _ (swapIn_lt hC hA)
        exact ⟨e ▸ r1, fun i hi ↦ by rw [e, r2 i hi, swapIn_spec hw hC h1 (hin i hi)]⟩

end
end LeanVM.Guest.Packed
