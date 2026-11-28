/-
  LeanVM.Guest.Packed.Transpose

  A table of lanes stored row by row, stored column by column in a few operations on whole
  numbers per bit of the lanes' index.
-/

module

public import LeanVM.Guest.Packed.Col
public import LeanVM.Guest.Packed.TreeCol

/-!
# Transposing a table of lanes

A table of `2^a` rows of `2^p` lanes of `w` bits stored row by row (`X`: entry `k` of row `i` is
lane `2^p·i + k`) is stored column by column by `transpose w a p X`: entry `k` of row `i` is lane
`2^a·k + i` (`lane_transpose`). A fold of a range tree builds rows cheaply, one addition per node
whatever a row holds, and `transpose` turns them into the columns a check reads.

`transpose` permutes the lanes by a permutation of the bits of their index, a sequence of **delta
swaps** (`swaps`). `dswap w q u v X`, `u < v < q`, over `2^q` lanes, exchanges lanes `i` and
`i + 2^v - 2^u` for each `i` whose index has bit `u` set and bit `v` clear: lane `i` of the result
is lane `swapIdx u v i` of `X`, `i` with bits `u` and `v` exchanged (`lane_dswap`,
`testBit_swapIdx`). It is a few operations on whole numbers and a mask (`bitMask`, built by
doubling, `repD`), whatever the number of lanes. After the swaps `L`, lane `i` is lane `idxOf L i`,
whose index bit `t` is bit `posOf L t` of `i` (`lane_swaps`, `testBit_idxOf`); `rotSwaps a p`
rotates the `a + p` bits of the index by `a`, which `rotOk` checks bit by bit.
-/

namespace LeanVM.Guest.Packed

@[expose] public section

/-- `c` repeated `2^k` times, a copy every `W` bits: `c` doubled `k` times (`lane_repD`). -/
def repD (W k c : ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ) (fun _ c ↦ c)
    (fun _ ih W c ↦ ih (Nat.mul 2 W) (Nat.add c (Nat.shiftLeft c W))) k W c

/-- The lanes `i < 2^q` of `w` bits whose index has bit `u` set and bit `v` clear all ones, the
others zero (`lane_bitMask`, for `u < v < q`). -/
def bitMask (w q u v : ℕ) : ℕ :=
  repD (Nat.mul w (Nat.pow 2 (Nat.add v 1))) (Nat.sub q (Nat.add v 1))
    (repD (Nat.mul w (Nat.pow 2 (Nat.add u 1))) (Nat.sub v (Nat.add u 1))
      (mask w (Nat.pow 2 u) (Nat.pow 2 (Nat.add u 1))))

/-- The delta swap of bits `u < v` of the index, over `2^q` lanes of `w` bits: lanes `i` and
`i + 2^v - 2^u` exchanged for every `i` with bit `u` set and bit `v` clear (`lane_dswap`). -/
def dswap (w q u v X : ℕ) : ℕ :=
  Nat.land
    (Nat.xor
      (Nat.xor X (Nat.land (Nat.xor (Nat.shiftRight X (Nat.mul w (Nat.sub (Nat.pow 2 v) (Nat.pow 2 u)))) X)
        (bitMask w q u v)))
      (Nat.shiftLeft
        (Nat.land (Nat.xor (Nat.shiftRight X (Nat.mul w (Nat.sub (Nat.pow 2 v) (Nat.pow 2 u)))) X) (bitMask w q u v))
        (Nat.mul w (Nat.sub (Nat.pow 2 v) (Nat.pow 2 u)))))
    (Nat.sub (Nat.pow 2 (Nat.mul w (Nat.pow 2 q))) 1)

/-- The delta swaps `L`, in order. -/
def swaps (w q : ℕ) (L : List (ℕ × ℕ)) (X : ℕ) : ℕ :=
  List.rec (motive := fun _ ↦ ℕ → ℕ) (fun X ↦ X) (fun s _ ih X ↦ ih (dswap w q s.1 s.2 X)) L X

/-- Bit positions `u` and `v` exchanged. -/
def swapPos (u v t : ℕ) : ℕ := if t = u then v else if t = v then u else t

/-- The bit of the index that bit `t` reads after the swaps `L`. -/
def posOf (L : List (ℕ × ℕ)) (t : ℕ) : ℕ := L.foldl (fun t s ↦ swapPos s.1 s.2 t) t

/-- The swaps that rotate the `a + p` bits of the index by `a`, when `a` and `a + p` are coprime:
the cycle `0, a, 2a, …` (mod `a + p`) as swaps of neighbours, from its end. -/
def rotSwaps (a p : ℕ) : List (ℕ × ℕ) :=
  (List.range (a + p - 1)).reverse.map fun i ↦
    (min (i * a % (a + p)) ((i + 1) * a % (a + p)), max (i * a % (a + p)) ((i + 1) * a % (a + p)))

/-- `L` swaps bits below `a + p`, and bit `t` of its result is bit `(t + a) % (a + p)` of the index. -/
def rotOk (a p : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  L.all (fun s ↦ decide (s.1 < s.2) && decide (s.2 < a + p)) &&
    (List.range (a + p)).all fun t ↦ posOf L t == (t + a) % (a + p)

/-- The table `X` of `2^a` rows of `2^p` lanes of `w` bits, column by column (`lane_transpose`). -/
def transpose (w a p X : ℕ) : ℕ := swaps w (a + p) (rotSwaps a p) X

/-- Index `i` with bits `u < v` exchanged. -/
def swapIdx (u v i : ℕ) : ℕ :=
  if i.testBit u = true ∧ i.testBit v = false then i + (2 ^ v - 2 ^ u)
  else if i.testBit u = false ∧ i.testBit v = true then i - (2 ^ v - 2 ^ u) else i

/-- The lane that lane `i` reads after the swaps `L`. -/
def idxOf (L : List (ℕ × ℕ)) (i : ℕ) : ℕ := L.foldr (fun s i ↦ swapIdx s.1 s.2 i) i

variable {w : ℕ}

/-! ## Bits of an index -/

theorem testBit_add_two_pow {x e : ℕ} (h : x.testBit e = false) (t : ℕ) :
    (x + 2 ^ e).testBit t = (x.testBit t ^^ decide (t = e)) := by
  have hr : x % 2 ^ (e + 1) < 2 ^ e := by
    rw [lt_two_pow_iff_testBit (Nat.mod_lt _ (Nat.two_pow_pos _)), Nat.testBit_mod_two_pow]; simp [h]
  generalize hq : x / 2 ^ (e + 1) = q at *
  generalize hr' : x % 2 ^ (e + 1) = r at *
  have hx : x = 2 ^ (e + 1) * q + r := by rw [← hq, ← hr']; exact (Nat.div_add_mod _ _).symm
  have hr2 : r + 2 ^ e < 2 ^ (e + 1) := by rw [Nat.pow_succ]; omega
  subst hx
  rw [Nat.add_assoc, Nat.testBit_two_pow_mul_add _ hr2, Nat.testBit_two_pow_mul_add _ (by rw [Nat.pow_succ]; omega),
    Nat.add_comm r, ← Nat.mul_one (2 ^ e), Nat.testBit_two_pow_mul_add _ hr]
  rcases Nat.lt_trichotomy t e with h1 | rfl | h1
  · simp [h1, Nat.lt_succ_of_lt h1, Nat.ne_of_lt h1]
  · simp [Nat.testBit_lt_two_pow hr]
  · simp [show ¬ t < e + 1 by omega, Nat.ne_of_gt h1]

theorem testBit_sub_two_pow {x e : ℕ} (h : x.testBit e = true) (t : ℕ) :
    (x - 2 ^ e).testBit t = (x.testBit t ^^ decide (t = e)) := by
  have hlt := Nat.mod_lt x (Nat.two_pow_pos (e + 1))
  have hr : 2 ^ e ≤ x % 2 ^ (e + 1) := by
    by_contra hc
    have := (lt_two_pow_iff_testBit hlt).1 (by omega)
    rw [Nat.testBit_mod_two_pow] at this; simp [h] at this
  have hx : x = 2 ^ (e + 1) * (x / 2 ^ (e + 1)) + x % 2 ^ (e + 1) := (Nat.div_add_mod _ _).symm
  have hy : (x - 2 ^ e) % 2 ^ (e + 1) = x % 2 ^ (e + 1) - 2 ^ e := by
    have : x - 2 ^ e = 2 ^ (e + 1) * (x / 2 ^ (e + 1)) + (x % 2 ^ (e + 1) - 2 ^ e) := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have h0 : (x - 2 ^ e).testBit e = false := by
    have h1 := Nat.testBit_mod_two_pow (x - 2 ^ e) (e + 1) e
    rw [hy, Nat.testBit_lt_two_pow (by rw [Nat.pow_succ] at hlt; omega)] at h1
    simpa using h1.symm
  have := testBit_add_two_pow h0 t
  rw [Nat.sub_add_cancel (Nat.ge_two_pow_of_testBit h)] at this
  rw [this]; cases (x - 2 ^ e).testBit t <;> cases decide (t = e) <;> rfl

/-- Bits `t` of `i` with bits `u` and `v` flipped, when they differ: bits `u` and `v` exchanged. -/
theorem flip_swapPos {u v i : ℕ} (huv : u < v) (hne : i.testBit u ≠ i.testBit v) (t : ℕ) :
    (i.testBit t ^^ decide (t = u) ^^ decide (t = v)) = i.testBit (swapPos u v t) := by
  unfold swapPos
  by_cases hu : t = u
  · subst hu
    simp only [decide_true, Nat.ne_of_lt huv, decide_false, Bool.xor_false, ite_true]
    cases h1 : i.testBit t <;> cases h2 : i.testBit v <;> simp_all
  · by_cases hv : t = v
    · subst hv
      simp only [hu, decide_false, Bool.xor_false, decide_true, ite_false, ite_true]
      cases h1 : i.testBit t <;> cases h2 : i.testBit u <;> simp_all
    · simp [hu, hv]

theorem sub_sub_add {i A B : ℕ} (h1 : A ≤ i) (h2 : B ≤ A) : i - (A - B) = i - A + B := by omega

theorem add_sub_add {i A B : ℕ} (h1 : B ≤ i) (h2 : B ≤ A) : i + (A - B) = i - B + A := by omega

/-- Bits of `j + 2^v - 2^u`, `j` with bit `u` set and bit `v` clear: bits `u` and `v` flipped. -/
theorem testBit_add_swap {u v j : ℕ} (huv : u < v) (hj : j.testBit u = true ∧ j.testBit v = false) (t : ℕ) :
    (j + (2 ^ v - 2 ^ u)).testBit t = (j.testBit t ^^ decide (t = u) ^^ decide (t = v)) := by
  have hp : 2 ^ u < 2 ^ v := Nat.pow_lt_pow_right (by omega) huv
  have hv : (j - 2 ^ u).testBit v = false := by rw [testBit_sub_two_pow hj.1]; simp [hj.2, Nat.ne_of_gt huv]
  rw [add_sub_add (Nat.ge_two_pow_of_testBit hj.1) hp.le, testBit_add_two_pow hv, testBit_sub_two_pow hj.1]

/-- Bits of `j - (2^v - 2^u)`, `j` with bit `u` clear and bit `v` set: bits `u` and `v` flipped. -/
theorem testBit_sub_swap {u v j : ℕ} (huv : u < v) (hj : j.testBit u = false ∧ j.testBit v = true) (t : ℕ) :
    (j - (2 ^ v - 2 ^ u)).testBit t = (j.testBit t ^^ decide (t = u) ^^ decide (t = v)) := by
  have hp : 2 ^ u < 2 ^ v := Nat.pow_lt_pow_right (by omega) huv
  have hu : (j - 2 ^ v).testBit u = false := by rw [testBit_sub_two_pow hj.2]; simp [hj.1, Nat.ne_of_lt huv]
  rw [sub_sub_add (Nat.ge_two_pow_of_testBit hj.2) hp.le, testBit_add_two_pow hu, testBit_sub_two_pow hj.2,
    Bool.xor_assoc, Bool.xor_comm (decide (t = v)), ← Bool.xor_assoc]

theorem testBit_swapIdx {u v : ℕ} (huv : u < v) (i t : ℕ) :
    (swapIdx u v i).testBit t = i.testBit (swapPos u v t) := by
  unfold swapIdx
  split_ifs with hA hB
  · rw [testBit_add_swap huv hA]; exact flip_swapPos huv (by rw [hA.1, hA.2]; decide) t
  · rw [testBit_sub_swap huv hB]; exact flip_swapPos huv (by rw [hB.1, hB.2]; decide) t
  · have heq : i.testBit u = i.testBit v := by
      cases h1 : i.testBit u <;> cases h2 : i.testBit v <;> simp_all
    unfold swapPos
    split_ifs with h1 h2
    · rw [h1]; exact heq
    · rw [h2]; exact heq.symm
    · rfl

theorem swapIdx_lt {q u v i : ℕ} (huv : u < v) (hvq : v < q) (hi : i < 2 ^ q) : swapIdx u v i < 2 ^ q :=
  Nat.lt_pow_two_of_testBit _ fun t ht ↦ by
    rw [testBit_swapIdx huv, show swapPos u v t = t by unfold swapPos; split_ifs <;> omega]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) ht))

/-! ## Lanes of shifts -/

theorem lane_shiftLeft_mul (x w d i : ℕ) : lane (x <<< (w * d)) w i = if d ≤ i then lane x w (i - d) else 0 := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_lane]
  split_ifs with h
  · rw [testBit_lane, Nat.testBit_shiftLeft]
    by_cases hj : j < w
    · have h1 := Nat.mul_le_mul_left w h
      have e : w * i + j - w * d = w * (i - d) + j := by rw [Nat.mul_sub]; omega
      simp [hj, e]; omega
    · simp [hj]
  · rw [Nat.zero_testBit, Nat.testBit_shiftLeft]
    by_cases hj : j < w
    · have : w * i + j < w * d := (mul_add_lt_mul hj).2 (by omega)
      simp [hj]; omega
    · simp [hj]

theorem lane_shiftRight_mul (x w d i : ℕ) : lane (x >>> (w * d)) w i = lane x w (i + d) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_lane, testBit_lane, Nat.testBit_shiftRight, show w * d + (w * i + j) = w * (i + d) + j by ring]

/-! ## Masks -/

theorem lane_ge {x n : ℕ} (hx : x < 2 ^ (w * n)) {i : ℕ} (hi : n ≤ i) : lane x w i = 0 := by
  rw [lane_eq, Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left w hi))),
    Nat.zero_mod]

/-- **`c` doubled `k` times**: its copies in order, every `P` lanes. -/
theorem lane_repD : ∀ (k P c : ℕ), c < 2 ^ (w * P) →
    repD (w * P) k c < 2 ^ (w * (P * 2 ^ k)) ∧
      ∀ i, lane (repD (w * P) k c) w i = if i < P * 2 ^ k then lane c w (i % P) else 0
  | 0, P, c, hc => by
    refine ⟨by show c < _; simpa using hc, fun i ↦ ?_⟩
    show lane c w i = _
    rw [pow_zero, Nat.mul_one]
    split_ifs with h
    · rw [Nat.mod_eq_of_lt h]
    · exact lane_ge hc (by omega)
  | k + 1, P, c, hc => by
    have e : repD (w * P) (k + 1) c = repD (w * (2 * P)) k (c + c * 2 ^ (w * P)) := by
      show repD (Nat.mul 2 (w * P)) k (c + c <<< (w * P)) = _
      rw [show Nat.mul 2 (w * P) = w * (2 * P) by show 2 * (w * P) = _; ring, Nat.shiftLeft_eq]
    have hc' : c + c * 2 ^ (w * P) < 2 ^ (w * (2 * P)) := by rw [two_mul]; exact add_mul_lt hc hc
    obtain ⟨h1, h2⟩ := lane_repD k (2 * P) _ hc'
    have hP : 2 * P * 2 ^ k = P * 2 ^ (k + 1) := by ring
    rw [e, ← hP]
    refine ⟨h1, fun i ↦ ?_⟩
    rw [h2, lane_add_mul hc]
    split_ifs with hi hm
    · rcases Nat.eq_zero_or_pos P with rfl | hP0
      · simp at hi
      · have hm2 : i % (2 * P) % P = i % P := Nat.mod_mod_of_dvd i (Dvd.intro_left 2 rfl)
        rw [← hm2, Nat.mod_eq_of_lt hm]
    · rcases Nat.eq_zero_or_pos P with rfl | hP0
      · simp at hi
      · have hlt : i % (2 * P) < 2 * P := Nat.mod_lt _ (by omega)
        have hm2 : i % (2 * P) % P = i % P := Nat.mod_mod_of_dvd i (Dvd.intro_left 2 rfl)
        have : i % P = i % (2 * P) - P := by
          rw [← hm2, Nat.mod_eq_sub_mod (by omega : P ≤ i % (2 * P)), Nat.mod_eq_of_lt (by omega)]
        rw [this]
    · rfl

theorem mask_lt {lo hi : ℕ} (h : lo ≤ hi) : mask w lo hi < 2 ^ (w * hi) := by
  show (2 ^ (w * (hi - lo)) - 1) <<< (w * lo) < _
  rw [Nat.shiftLeft_eq]
  have : 2 ^ (w * hi) = 2 ^ (w * (hi - lo)) * 2 ^ (w * lo) := by rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel h]
  rw [this]
  exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos _) one_pos) (Nat.two_pow_pos _)

/-- `x` below `2^(e+1)` is at least `2^e` exactly when its bit `e` is set. -/
theorem le_iff_testBit {x e : ℕ} (h : x < 2 ^ (e + 1)) : 2 ^ e ≤ x ↔ x.testBit e = true := by
  rw [← Nat.not_lt, lt_two_pow_iff_testBit h]; simp

/-- **The mask of a delta swap.** -/
theorem lane_bitMask {q u v : ℕ} (huv : u < v) (hvq : v < q) :
    bitMask w q u v < 2 ^ (w * 2 ^ q) ∧ ∀ i, lane (bitMask w q u v) w i =
      if i < 2 ^ q ∧ i.testBit u = true ∧ i.testBit v = false then 2 ^ w - 1 else 0 := by
  have hB : mask w (2 ^ u) (2 ^ (u + 1)) < 2 ^ (w * 2 ^ (u + 1)) :=
    mask_lt (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨b1, b2⟩ := lane_repD (w := w) (v - (u + 1)) (2 ^ (u + 1)) _ hB
  have ev : 2 ^ (u + 1) * 2 ^ (v - (u + 1)) = 2 ^ v := by rw [← pow_add]; congr 1; omega
  rw [ev] at b1 b2
  have b1' : repD (w * 2 ^ (u + 1)) (v - (u + 1)) (mask w (2 ^ u) (2 ^ (u + 1))) < 2 ^ (w * 2 ^ (v + 1)) :=
    lt_of_lt_of_le b1 (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left w (Nat.pow_le_pow_right (by omega) (by omega))))
  obtain ⟨c1, c2⟩ := lane_repD (w := w) (q - (v + 1)) (2 ^ (v + 1)) _ b1'
  have eq : 2 ^ (v + 1) * 2 ^ (q - (v + 1)) = 2 ^ q := by rw [← pow_add]; congr 1; omega
  rw [eq] at c1 c2
  refine ⟨c1, fun i ↦ ?_⟩
  show lane (repD (w * 2 ^ (v + 1)) (q - (v + 1)) (repD (w * 2 ^ (u + 1)) (v - (u + 1)) (mask w (2 ^ u) (2 ^ (u + 1))))) w i = _
  rw [c2, b2, lane_mask]
  have hmv := Nat.mod_lt i (Nat.two_pow_pos (v + 1))
  have hmu := Nat.mod_lt i (Nat.two_pow_pos (u + 1))
  have tv : i % 2 ^ (v + 1) < 2 ^ v ↔ i.testBit v = false := by
    rw [lt_two_pow_iff_testBit hmv, Nat.testBit_mod_two_pow]; simp
  have tu : 2 ^ u ≤ i % 2 ^ (u + 1) ↔ i.testBit u = true := by
    rw [le_iff_testBit hmu, Nat.testBit_mod_two_pow]; simp
  have mm : i % 2 ^ (v + 1) % 2 ^ (u + 1) = i % 2 ^ (u + 1) :=
    Nat.mod_mod_of_dvd i (Nat.pow_dvd_pow 2 (by omega))
  rw [mm]
  by_cases hq : i < 2 ^ q
  · by_cases h1 : i.testBit v = false
    · by_cases h2 : i.testBit u = true
      · simp [hq, tv.2 h1, tu.2 h2, h1, h2, hmu]
      · simp [hq, tv.2 h1, h2, mt tu.1 h2]
    · simp [hq, h1, mt tv.1 h1]
  · simp [hq]

/-! ## Index permutations -/

theorem idxOf_lt {q : ℕ} : ∀ (L : List (ℕ × ℕ)), (∀ s ∈ L, s.1 < s.2 ∧ s.2 < q) → ∀ {i}, i < 2 ^ q → idxOf L i < 2 ^ q
  | [], _, _, hi => hi
  | s :: L, hL, i, hi => by
    have hs := hL s List.mem_cons_self
    exact swapIdx_lt hs.1 hs.2 (idxOf_lt L (fun s' hs' ↦ hL s' (List.mem_cons_of_mem _ hs')) hi)

/-- Bit `t` of `idxOf L i` is bit `posOf L t` of `i`. -/
theorem testBit_idxOf : ∀ (L : List (ℕ × ℕ)), (∀ s ∈ L, s.1 < s.2) → ∀ i t, (idxOf L i).testBit t = i.testBit (posOf L t)
  | [], _, _, _ => rfl
  | s :: L, hL, i, t => by
    show (swapIdx s.1 s.2 (idxOf L i)).testBit t = i.testBit (posOf L (swapPos s.1 s.2 t))
    rw [testBit_swapIdx (hL s List.mem_cons_self), testBit_idxOf L (fun s' hs' ↦ hL s' (List.mem_cons_of_mem _ hs'))]

theorem posOf_ge {q : ℕ} : ∀ (L : List (ℕ × ℕ)), (∀ s ∈ L, s.1 < q ∧ s.2 < q) → ∀ t, q ≤ t → posOf L t = t
  | [], _, _, _ => rfl
  | s :: L, hL, t, ht => by
    have hs := hL s List.mem_cons_self
    show posOf L (swapPos s.1 s.2 t) = t
    rw [show swapPos s.1 s.2 t = t by unfold swapPos; split_ifs <;> omega]
    exact posOf_ge L (fun s' hs' ↦ hL s' (List.mem_cons_of_mem _ hs')) t ht

/-! ## Delta swaps -/

theorem and_ones {x : ℕ} (hx : x < 2 ^ w) : x &&& (2 ^ w - 1) = x := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

/-- **A delta swap** reads lane `i` from lane `swapIdx u v i`. -/
theorem lane_dswap {q u v : ℕ} (huv : u < v) (hvq : v < q) (X : ℕ) :
    dswap w q u v X < 2 ^ (w * 2 ^ q) ∧ ∀ i < 2 ^ q, lane (dswap w q u v X) w i = lane X w (swapIdx u v i) := by
  obtain ⟨-, m2⟩ := lane_bitMask (w := w) huv hvq
  have hp : 2 ^ u < 2 ^ v := Nat.pow_lt_pow_right (by omega) huv
  generalize hd : 2 ^ v - 2 ^ u = d
  have e : dswap w q u v X = (X ^^^ (((X >>> (w * d)) ^^^ X) &&& bitMask w q u v) ^^^
      ((((X >>> (w * d)) ^^^ X) &&& bitMask w q u v) <<< (w * d))) &&& (2 ^ (w * 2 ^ q) - 1) := by
    rw [← hd]; rfl
  refine ⟨by rw [e]; exact Nat.and_lt_two_pow _ (Nat.sub_lt (Nat.two_pow_pos _) one_pos), fun i hi ↦ ?_⟩
  generalize ht : ((X >>> (w * d)) ^^^ X) &&& bitMask w q u v = t at e
  have lt : ∀ j, lane t w j =
      if j < 2 ^ q ∧ j.testBit u = true ∧ j.testBit v = false then lane X w (j + d) ^^^ lane X w j else 0 := by
    intro j
    rw [← ht, lane_land, lane_xor, lane_shiftRight_mul, m2]
    split_ifs
    · exact and_ones (Nat.xor_lt_two_pow (lane_lt _ _ _) (lane_lt _ _ _))
    · exact Nat.and_zero _
  rw [e, lane_all hi, lane_xor, lane_xor, lane_shiftLeft_mul, lt, lt]
  -- the lane `i - d` the shift brings has bit `u` set and bit `v` clear only when `i` has them exchanged
  have back : d ≤ i → (i - d).testBit u = true ∧ (i - d).testBit v = false →
      i.testBit u = false ∧ i.testBit v = true := fun h hj ↦ by
    have := testBit_add_swap huv hj
    rw [hd, Nat.sub_add_cancel h] at this
    rw [this u, this v]; simp [hj.1, hj.2, Nat.ne_of_lt huv, Nat.ne_of_gt huv]
  unfold swapIdx
  rw [hd]
  by_cases hA : i.testBit u = true ∧ i.testBit v = false
  · -- `i` takes lane `i + d`; nothing is shifted into it
    have h0 : (if d ≤ i then (if i - d < 2 ^ q ∧ (i - d).testBit u = true ∧ (i - d).testBit v = false then
        lane X w (i - d + d) ^^^ lane X w (i - d) else 0) else 0) = 0 := by
      split_ifs with h1 h2
      · exact absurd (back h1 h2.2).1 (by rw [hA.1]; decide)
      · rfl
      · rfl
    rw [h0, ite_eq_left ⟨hi, hA⟩, ite_eq_left hA, Nat.xor_zero, Nat.xor_comm (lane X w (i + d)), ← Nat.xor_assoc,
      Nat.xor_self, Nat.zero_xor]
  · rw [ite_eq_right (fun h ↦ hA h.2), ite_eq_right hA, Nat.xor_zero]
    by_cases hB : i.testBit u = false ∧ i.testBit v = true
    · -- `i` takes lane `i - d`, whose bits `u` and `v` are `i`'s exchanged
      have hdi : d ≤ i := hd ▸ le_trans (Nat.sub_le _ _) (Nat.ge_two_pow_of_testBit hB.2)
      have hj : (i - d).testBit u = true ∧ (i - d).testBit v = false := by
        rw [← hd, testBit_sub_swap huv hB u, testBit_sub_swap huv hB v]
        simp [hB.1, hB.2, Nat.ne_of_lt huv, Nat.ne_of_gt huv]
      rw [ite_eq_left hdi, ite_eq_left (show i - d < 2 ^ q ∧ _ from ⟨lt_of_le_of_lt (Nat.sub_le i d) hi, hj⟩),
        ite_eq_left hB, Nat.sub_add_cancel hdi, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    · rw [ite_eq_right hB]
      have h0 : (if d ≤ i then (if i - d < 2 ^ q ∧ (i - d).testBit u = true ∧ (i - d).testBit v = false then
          lane X w (i - d + d) ^^^ lane X w (i - d) else 0) else 0) = 0 := by
        split_ifs with h1 h2
        · exact absurd (back h1 h2.2) hB
        · rfl
        · rfl
      rw [h0, Nat.xor_zero]

/-- After the swaps `L`, lane `i` is lane `idxOf L i`. -/
theorem lane_swaps {q : ℕ} : ∀ (L : List (ℕ × ℕ)), (∀ s ∈ L, s.1 < s.2 ∧ s.2 < q) → ∀ X, X < 2 ^ (w * 2 ^ q) →
    swaps w q L X < 2 ^ (w * 2 ^ q) ∧ ∀ i < 2 ^ q, lane (swaps w q L X) w i = lane X w (idxOf L i)
  | [], _, X, hX => ⟨hX, fun _ _ ↦ rfl⟩
  | s :: L, hL, X, _ => by
    have hs := hL s List.mem_cons_self
    obtain ⟨h1, h2⟩ := lane_dswap (w := w) hs.1 hs.2 X
    obtain ⟨h3, h4⟩ := lane_swaps L (fun s' hs' ↦ hL s' (List.mem_cons_of_mem _ hs')) _ h1
    refine ⟨h3, fun i hi ↦ ?_⟩
    show lane (swaps w q L (dswap w q s.1 s.2 X)) w i = lane X w (swapIdx s.1 s.2 (idxOf L i))
    rw [h4 i hi, h2 _ (idxOf_lt L (fun s' hs' ↦ hL s' (List.mem_cons_of_mem _ hs')) hi)]

/-- Lane `j` of lanes of `w·P` bits, as lanes of `w` bits: lanes `P·j` to `P·j + P - 1`. -/
theorem lane_lane (x w P j c : ℕ) (hc : c < P) : lane (lane x (w * P) j) w c = lane x w (P * j + c) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [testBit_lane, testBit_lane, testBit_lane]
  by_cases ht : t < w
  · have : w * c + t < w * P := (mul_add_lt_mul ht).2 hc
    simp [ht, this, show w * P * j + (w * c + t) = w * (P * j + c) + t by ring]
  · simp [ht]

/-! ## Transposition -/

/-- **The transposition**: entry `k` of row `i` moves from lane `2^p·i + k` to lane `2^a·k + i`. -/
theorem lane_transpose {a p X : ℕ} (hok : rotOk a p (rotSwaps a p) = true) (hX : X < 2 ^ (w * 2 ^ (a + p))) :
    transpose w a p X < 2 ^ (w * 2 ^ (a + p)) ∧
      ∀ k < 2 ^ p, ∀ i < 2 ^ a, lane (transpose w a p X) w (2 ^ a * k + i) = lane X w (2 ^ p * i + k) := by
  unfold rotOk at hok
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hok
  have hL : ∀ s ∈ rotSwaps a p, s.1 < s.2 ∧ s.2 < a + p := fun s hs ↦ by
    have := hok.1 s hs; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this
  have hpos : ∀ t < a + p, posOf (rotSwaps a p) t = (t + a) % (a + p) := fun t ht ↦ by
    have := hok.2 t (List.mem_range.2 ht); simpa using this
  obtain ⟨h1, h2⟩ := lane_swaps (w := w) _ hL X hX
  refine ⟨h1, fun k hk i hi ↦ ?_⟩
  have hy : 2 ^ a * k + i < 2 ^ (a + p) := by
    rw [pow_add]; have := Nat.mul_le_mul_left (2 ^ a) (show k + 1 ≤ 2 ^ p by omega); rw [Nat.mul_succ] at this; omega
  have hz : 2 ^ p * i + k < 2 ^ (a + p) := by
    rw [pow_add, Nat.mul_comm (2 ^ a)]; have := Nat.mul_le_mul_left (2 ^ p) (show i + 1 ≤ 2 ^ a by omega)
    rw [Nat.mul_succ] at this; omega
  show lane (swaps w (a + p) (rotSwaps a p) X) w _ = _
  rw [h2 _ hy]
  congr 1
  apply Nat.eq_of_testBit_eq; intro t
  rw [testBit_idxOf _ (fun s hs ↦ (hL s hs).1)]
  by_cases ht : t < a + p
  · rw [hpos t ht, Nat.testBit_two_pow_mul_add _ hi, Nat.testBit_two_pow_mul_add _ hk]
    by_cases htp : t < p
    · rw [Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega), ite_eq_left htp, Nat.add_sub_cancel]
    · have e : (t + a) % (a + p) = t - p := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [e, ite_eq_left (by omega), ite_eq_right htp]
  · rw [posOf_ge _ (fun s hs ↦ ⟨by have := hL s hs; omega, (hL s hs).2⟩) t (by omega),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by omega) (by omega)))]

end
end LeanVM.Guest.Packed
