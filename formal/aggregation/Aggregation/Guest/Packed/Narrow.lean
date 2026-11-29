/-
  Aggregation.Guest.Packed.Narrow

  A vector's lanes cut to fewer bits and packed at the narrower width, by a few whole-vector
  operations per halving of its length; and the lane-wise operations on packed vectors.
-/

module

public import Aggregation.Guest.Packed.Col

/-!
# Narrowing a vector

`narrowCol w w' d X` is the `2^d` lanes of `w` bits of `X`, each cut to its low `w'` bits, packed
at `w'` bits (`narrowCol_eq`): what `ColJoin.mapCol w w' (fun _ y ↦ y) d` computes lane by lane,
in `d` steps of a few operations on the whole vector. Before step `b` the vector is groups of `2^b`
lanes already packed at `w'` bits, a group every `w · 2^b` bits; a step moves every odd group down
next to the even one before it (`narrowStep`): the vector of groups of `2^(b+1)`.

`fldCol w n X o k` is every lane's field `[o, o + k)` (`fldCol_eq`), and sums, products by a
constant, shifts and bitwise operations of `pack`s are `pack`s of the lanes' (`pack_shl`,
`pack_lor`, `pack_land`, `pack_xor`): a function of a record's fields, lane by lane, is a few
operations on the whole vector.
-/

namespace LeanVM.Guest.Packed

@[expose] public section

/-- A step: in each lane of `2W` bits, the `W'` bits at `W` moved down to `W'`, over the low `W'`
bits, in `m` lanes. -/
def narrowStep (W W' m Y : ℕ) : ℕ :=
  Nat.add (Nat.land Y (rep (Nat.mul 2 W) m (Nat.sub (Nat.pow 2 W') 1)))
    (Nat.shiftRight (Nat.land Y (rep (Nat.mul 2 W) m (Nat.mul (Nat.sub (Nat.pow 2 W') 1) (Nat.pow 2 W))))
      (Nat.sub W W'))

/-- **The `2^d` lanes of `w` bits of `X` cut to `w'` bits**, packed at `w'` bits (`narrowCol_eq`). -/
def narrowCol (w w' d X : ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) (Nat.land X (rep w (Nat.pow 2 d) (Nat.sub (Nat.pow 2 w') 1)))
    (fun b Y ↦ Nat.rec (motive := fun _ ↦ ℕ) (narrowStep (Nat.mul w (Nat.pow 2 b)) (Nat.mul w' (Nat.pow 2 b))
        (Nat.pow 2 (Nat.sub (Nat.sub d b) 1)) 0)
      (fun y _ ↦ narrowStep (Nat.mul w (Nat.pow 2 b)) (Nat.mul w' (Nat.pow 2 b))
        (Nat.pow 2 (Nat.sub (Nat.sub d b) 1)) (y + 1)) Y) d

/-- Every lane's field `[o, o + k)`, in `n` lanes of `w` bits. -/
def fldCol (w n X o k : ℕ) : ℕ := Nat.land (Nat.shiftRight X o) (rep w n (Nat.sub (Nat.pow 2 k) 1))

end

/-! ## Its meaning -/

public section

theorem pack_split (w : ℕ) : ∀ (k l : ℕ) (f : ℕ → ℕ),
    pack f w (k + l) = pack f w k + pack (fun j ↦ f (k + j)) w l * 2 ^ (w * k)
  | 0, l, f => by simp
  | k + 1, l, f => by
    rw [show k + 1 + l = (k + l) + 1 by omega, pack_succ, pack_succ, pack_split w k l, Nat.mul_succ, pow_add]
    simp only [show ∀ j, k + j + 1 = k + 1 + j from fun j ↦ by omega]
    ring

theorem pack_pair (W : ℕ) : ∀ (m : ℕ) (g : ℕ → ℕ),
    pack g W (2 * m) = pack (fun q ↦ g (2 * q) + g (2 * q + 1) * 2 ^ W) (2 * W) m
  | 0, g => by simp
  | m + 1, g => by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pack_succ, pack_succ, pack_succ,
      pack_pair W m (fun i ↦ g (i + 1 + 1))]
    simp only [show ∀ q, 2 * q + 1 + 1 = 2 * (q + 1) from fun q ↦ by omega,
      show ∀ q, 2 * (q + 1) + 1 = 2 * q + 1 + 1 + 1 from fun q ↦ by omega, Nat.mul_zero, Nat.zero_add]
    rw [show 2 * W = W + W by omega, pow_add]
    ring

theorem low_of_add {e o W W' : ℕ} (he : e < 2 ^ W') (hW : W' ≤ W) : (e + o * 2 ^ W) % 2 ^ W' = e := by
  rw [show o * 2 ^ W = (o * 2 ^ (W - W')) * 2 ^ W' by
    rw [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hW], Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he]

theorem high_of_add {e o W W' : ℕ} (he : e < 2 ^ W') (ho : o < 2 ^ W') (hW : W' ≤ W) :
    (e + o * 2 ^ W) &&& ((2 ^ W' - 1) * 2 ^ W) = o * 2 ^ W := by
  have he' : e < 2 ^ W := lt_of_lt_of_le he (Nat.pow_le_pow_right (by omega) hW)
  apply Nat.eq_of_testBit_eq; intro j
  rw [show e + o * 2 ^ W = 2 ^ W * o + e by ring, Nat.testBit_land, Nat.testBit_two_pow_mul_add _ he',
    Nat.testBit_mul_two_pow, Nat.mul_comm, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < W
  · simp [hj, Nat.not_le_of_lt hj]
  · simp only [hj, ↓reduceIte, show W ≤ j by omega, decide_true, Bool.true_and]
    by_cases hj' : j - W < W'
    · simp [hj']
    · simp only [hj', decide_false, Bool.and_false]
      symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le ho (Nat.pow_le_pow_right (by omega) (by omega)))

theorem lt_pair {e o W W' : ℕ} (he : e < 2 ^ W') (ho : o < 2 ^ W') (hW : W' ≤ W) :
    e + o * 2 ^ W < 2 ^ (2 * W) := by
  have h1 : 2 ^ W' ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW
  have h2 : (o + 1) * 2 ^ W ≤ 2 ^ W * 2 ^ W := Nat.mul_le_mul_right _ (by omega)
  rw [show 2 * W = W + W by omega, pow_add]
  calc e + o * 2 ^ W < 2 ^ W + o * 2 ^ W := Nat.add_lt_add_right (lt_of_lt_of_le he h1) _
    _ = (o + 1) * 2 ^ W := by ring
    _ ≤ 2 ^ W * 2 ^ W := h2

/-- **A step brings each lane's high part down** next to its low part. -/
theorem narrowStep_pack {W W' m : ℕ} (hW' : 0 < W') (hW : W' ≤ W) {e o : ℕ → ℕ}
    (he : ∀ q < m, e q < 2 ^ W') (ho : ∀ q < m, o q < 2 ^ W') :
    narrowStep W W' m (pack (fun q ↦ e q + o q * 2 ^ W) (2 * W) m) =
      pack (fun q ↦ e q + o q * 2 ^ W') (2 * W) m := by
  have h2W : 0 < 2 * W := by omega
  have hp : pack (fun q ↦ e q + o q * 2 ^ W) (2 * W) m < 2 ^ (2 * W * m) :=
    pack_lt fun q hq ↦ lt_pair (he q hq) (ho q hq) hW
  have hm1 : 2 ^ W' - 1 < 2 ^ (2 * W) :=
    lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) one_pos) (Nat.pow_le_pow_right (by omega) (by omega))
  have hm2 : (2 ^ W' - 1) * 2 ^ W < 2 ^ (2 * W) := by
    rw [show 2 * W = W' + (W - W') + W by omega, pow_add, pow_add]
    exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) one_pos)
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))) (Nat.two_pow_pos _)
  -- the low parts
  have hlo : (pack (fun q ↦ e q + o q * 2 ^ W) (2 * W) m) &&& rep (2 * W) m (2 ^ W' - 1) = pack e (2 * W) m := by
    have hel : ∀ q < m, e q < 2 ^ (2 * W) := fun q hq ↦
      lt_of_lt_of_le (he q hq) (Nat.pow_le_pow_right (by omega) (by omega))
    rw [lane_ext (lt_of_le_of_lt Nat.and_le_left hp) (pack_lt hel)]
    intro i hi
    rw [lane_land, lane_rep h2W hm1, lane_pack (fun q hq ↦ lt_pair (he q hq) (ho q hq) hW), lane_pack hel]
    simp only [hi, ↓reduceIte]
    rw [Nat.and_two_pow_sub_one_eq_mod, low_of_add (he i hi) hW]
  -- the high parts, in place
  have hhi : (pack (fun q ↦ e q + o q * 2 ^ W) (2 * W) m) &&& rep (2 * W) m ((2 ^ W' - 1) * 2 ^ W) =
      pack (fun q ↦ o q * 2 ^ W) (2 * W) m := by
    have hol : ∀ q < m, o q * 2 ^ W < 2 ^ (2 * W) := fun q hq ↦
      lt_of_le_of_lt (Nat.le_add_left _ _) (lt_pair (he q hq) (ho q hq) hW)
    rw [lane_ext (lt_of_le_of_lt Nat.and_le_left hp) (pack_lt hol)]
    intro i hi
    rw [lane_land, lane_rep h2W hm2, lane_pack (fun q hq ↦ lt_pair (he q hq) (ho q hq) hW), lane_pack hol]
    simp only [hi, ↓reduceIte]
    exact high_of_add (he i hi) (ho i hi) hW
  show (pack (fun q ↦ e q + o q * 2 ^ W) (2 * W) m &&& rep (2 * W) m (2 ^ W' - 1)) +
      (pack (fun q ↦ e q + o q * 2 ^ W) (2 * W) m &&& rep (2 * W) m ((2 ^ W' - 1) * 2 ^ W)) >>> (W - W') = _
  rw [hlo, hhi, ← pack_mul, Nat.shiftRight_eq_div_pow,
    show 2 ^ W = 2 ^ W' * 2 ^ (W - W') by rw [← pow_add, Nat.add_sub_cancel' hW], ← Nat.mul_assoc,
    Nat.mul_div_cancel _ (Nat.two_pow_pos _), pack_mul, pack_add]

/-- The groups of `2^b` lanes of `f` from lane `q · 2^b`, packed at `w'` bits. -/
def grp (f : ℕ → ℕ) (w' b q : ℕ) : ℕ := pack (fun j ↦ f (q * 2 ^ b + j)) w' (2 ^ b)

theorem grp_succ (f : ℕ → ℕ) (w' b q : ℕ) :
    grp f w' (b + 1) q = grp f w' b (2 * q) + grp f w' b (2 * q + 1) * 2 ^ (w' * 2 ^ b) := by
  unfold grp
  rw [show 2 ^ (b + 1) = 2 ^ b + 2 ^ b by rw [pow_succ]; ring, pack_split]
  have e1 : ∀ j, q * (2 ^ b + 2 ^ b) + j = 2 * q * 2 ^ b + j := fun j ↦ by ring
  have e2 : ∀ j, 2 * q * 2 ^ b + (2 ^ b + j) = (2 * q + 1) * 2 ^ b + j := fun j ↦ by ring
  simp only [e1, e2]

theorem grp_lt {f : ℕ → ℕ} {w' : ℕ} (hf : ∀ i, f i < 2 ^ w') (b q : ℕ) : grp f w' b q < 2 ^ (w' * 2 ^ b) :=
  pack_lt fun _ _ ↦ hf _

private theorem rec_succ_eq (k : ℕ → ℕ) (Y : ℕ) :
    Nat.rec (motive := fun _ ↦ ℕ) (k 0) (fun y _ ↦ k (y + 1)) Y = k Y := by cases Y <;> rfl

/-- **`narrowCol` is the lanes cut and packed.** -/
theorem narrowCol_eq {w w' : ℕ} (hw' : 0 < w') (hw : w' ≤ w) (d X : ℕ) :
    narrowCol w w' d X = pack (fun i ↦ lane X w i % 2 ^ w') w' (2 ^ d) := by
  set f : ℕ → ℕ := fun i ↦ lane X w i % 2 ^ w' with hfdef
  have hf : ∀ i, f i < 2 ^ w' := fun i ↦ Nat.mod_lt _ (Nat.two_pow_pos _)
  -- after `b` steps: groups of `2^b` lanes
  have key : ∀ b ≤ d, (Nat.rec (motive := fun _ ↦ ℕ) (Nat.land X (rep w (Nat.pow 2 d) (Nat.sub (Nat.pow 2 w') 1)))
      (fun b Y ↦ Nat.rec (motive := fun _ ↦ ℕ) (narrowStep (Nat.mul w (Nat.pow 2 b)) (Nat.mul w' (Nat.pow 2 b))
          (Nat.pow 2 (Nat.sub (Nat.sub d b) 1)) 0)
        (fun y _ ↦ narrowStep (Nat.mul w (Nat.pow 2 b)) (Nat.mul w' (Nat.pow 2 b))
          (Nat.pow 2 (Nat.sub (Nat.sub d b) 1)) (y + 1)) Y) b : ℕ) =
      pack (grp f w' b) (w * 2 ^ b) (2 ^ (d - b)) := by
    intro b
    induction b with
    | zero =>
      intro _
      have hw0 : 0 < w := by omega
      have hm : 2 ^ w' - 1 < 2 ^ w :=
        lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) one_pos) (Nat.pow_le_pow_right (by omega) hw)
      have hg : grp f w' 0 = f := funext fun q ↦ by
        show pack (fun i ↦ f (q * 2 ^ 0 + i)) w' (0 + 1) = f q
        rw [pack_succ]; simp
      show X &&& rep w (2 ^ d) (2 ^ w' - 1) = _
      rw [hg]
      simp only [pow_zero, Nat.mul_one, Nat.sub_zero]
      rw [lane_ext (lt_of_le_of_lt Nat.and_le_right (rep_eq hw0 _ _ ▸ pack_lt fun _ _ ↦ hm))
        (pack_lt fun i _ ↦ lt_of_lt_of_le (hf i) (Nat.pow_le_pow_right (by omega) hw))]
      intro i hi
      rw [lane_land, lane_rep hw0 hm, lane_pack fun i _ ↦ lt_of_lt_of_le (hf i) (Nat.pow_le_pow_right (by omega) hw)]
      simp only [hi, ↓reduceIte, hfdef, Nat.and_two_pow_sub_one_eq_mod]
    | succ b ih =>
      intro hb
      rw [Nat.rec_add_one, ih (by omega), rec_succ_eq]
      have hd : 2 ^ (d - b) = 2 * 2 ^ (d - (b + 1)) := by
        rw [← pow_succ']; congr 1; omega
      rw [hd, pack_pair]
      show narrowStep (w * 2 ^ b) (w' * 2 ^ b) (2 ^ (d - b - 1)) _ = _
      rw [show d - b - 1 = d - (b + 1) by omega,
        narrowStep_pack (Nat.mul_pos hw' (Nat.two_pow_pos _)) (Nat.mul_le_mul_right _ hw)
          (fun q _ ↦ grp_lt hf b _) (fun q _ ↦ grp_lt hf b _)]
      rw [show w * 2 ^ (b + 1) = 2 * (w * 2 ^ b) by rw [pow_succ]; ring]
      exact pack_congr fun q _ ↦ (grp_succ f w' b q).symm
  have h := key d le_rfl
  rw [Nat.sub_self, pow_zero] at h
  show (Nat.rec (motive := fun _ ↦ ℕ) _ _ d : ℕ) = _
  rw [h, show (1 : ℕ) = 0 + 1 from rfl, pack_succ, pack_zero, Nat.mul_zero, Nat.add_zero]
  simp [grp]

/-- **Lane `i` of `narrowCol`** is lane `i` of `X` cut to `w'` bits. -/
theorem narrowCol_lane {w w' : ℕ} (hw' : 0 < w') (hw : w' ≤ w) {d : ℕ} (X : ℕ) {i : ℕ} (hi : i < 2 ^ d) :
    lane (narrowCol w w' d X) w' i = lane X w i % 2 ^ w' := by
  rw [narrowCol_eq hw' hw, lane_pack (fun _ _ ↦ Nat.mod_lt _ (Nat.two_pow_pos _))]
  simp only [hi, ↓reduceIte]

/-! ## Lane-wise operations -/

theorem testBit_fld' (x o k j : ℕ) : (fld x o k).testBit j = (decide (j < k) && x.testBit (o + j)) := by
  rw [show fld x o k = x >>> o % 2 ^ k from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem lane_shr_mod {X w o k : ℕ} (i : ℕ) (h : o + k ≤ w) : lane (X >>> o) w i % 2 ^ k = fld (lane X w i) o k := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_mod_two_pow, testBit_fld', testBit_lane, testBit_lane, Nat.testBit_shiftRight]
  by_cases hj : j < k
  · simp only [hj, decide_true, Bool.true_and, show j < w by omega, show o + j < w by omega]
    congr 1; ring
  · simp [hj]

theorem two_pow_sub_one_lt {k w : ℕ} (h : k ≤ w) : 2 ^ k - 1 < 2 ^ w :=
  lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) one_pos) (Nat.pow_le_pow_right (by omega) h)

/-- **Every lane's field.** -/
theorem fldCol_eq {w n o k : ℕ} (hw : 0 < w) (h : o + k ≤ w) (X : ℕ) :
    fldCol w n X o k = pack (fun i ↦ fld (lane X w i) o k) w n := by
  have hm := two_pow_sub_one_lt (show k ≤ w by omega)
  have hb : ∀ i < n, fld (lane X w i) o k < 2 ^ w := fun i _ ↦
    lt_of_lt_of_le (fld_lt _ _ _) (Nat.pow_le_pow_right (by omega) (by omega))
  show X >>> o &&& rep w n (2 ^ k - 1) = _
  rw [lane_ext (lt_of_le_of_lt Nat.and_le_right (rep_eq hw n _ ▸ pack_lt fun _ _ ↦ hm)) (pack_lt hb)]
  intro i hi
  rw [lane_land, lane_rep hw hm, lane_pack hb]
  simp only [hi, ↓reduceIte, Nat.and_two_pow_sub_one_eq_mod]
  exact lane_shr_mod i h

theorem pack_shl (f : ℕ → ℕ) (w n d : ℕ) : pack f w n <<< d = pack (fun i ↦ f i <<< d) w n := by
  simp only [Nat.shiftLeft_eq, pack_mul]

theorem pack_lor {f g : ℕ → ℕ} {w n : ℕ} (hf : ∀ i < n, f i < 2 ^ w) (hg : ∀ i < n, g i < 2 ^ w) :
    pack f w n ||| pack g w n = pack (fun i ↦ f i ||| g i) w n := by
  have hfg : ∀ i < n, (f i ||| g i) < 2 ^ w := fun i hi ↦ Nat.or_lt_two_pow (hf i hi) (hg i hi)
  rw [lane_ext (Nat.or_lt_two_pow (pack_lt hf) (pack_lt hg)) (pack_lt hfg)]
  intro i hi
  rw [lane_lor, lane_pack hf, lane_pack hg, lane_pack hfg]
  simp [hi]

theorem pack_land {f g : ℕ → ℕ} {w n : ℕ} (hf : ∀ i < n, f i < 2 ^ w) (hg : ∀ i < n, g i < 2 ^ w) :
    pack f w n &&& pack g w n = pack (fun i ↦ f i &&& g i) w n := by
  have hfg : ∀ i < n, (f i &&& g i) < 2 ^ w := fun i hi ↦ lt_of_le_of_lt Nat.and_le_left (hf i hi)
  rw [lane_ext (lt_of_le_of_lt Nat.and_le_left (pack_lt hf)) (pack_lt hfg)]
  intro i hi
  rw [lane_land, lane_pack hf, lane_pack hg, lane_pack hfg]
  simp [hi]

theorem pack_xor {f g : ℕ → ℕ} {w n : ℕ} (hf : ∀ i < n, f i < 2 ^ w) (hg : ∀ i < n, g i < 2 ^ w) :
    pack f w n ^^^ pack g w n = pack (fun i ↦ f i ^^^ g i) w n := by
  have hfg : ∀ i < n, (f i ^^^ g i) < 2 ^ w := fun i hi ↦ Nat.xor_lt_two_pow (hf i hi) (hg i hi)
  rw [lane_ext (Nat.xor_lt_two_pow (pack_lt hf) (pack_lt hg)) (pack_lt hfg)]
  intro i hi
  rw [lane_xor, lane_pack hf, lane_pack hg, lane_pack hfg]
  simp [hi]

/-- A vector whose lanes from `n` on are zero is its first `n` lanes'. -/
theorem pack_zero_tail {f : ℕ → ℕ} {w n m : ℕ} (hnm : n ≤ m) (h : ∀ i, n ≤ i → f i = 0) :
    pack f w m = pack f w n := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [pack_split, pack_congr (n := l) (g := fun _ ↦ 0) (fun i _ ↦ h _ (by omega))]
  have z : ∀ l, pack (fun _ ↦ 0) w l = 0 := fun l ↦ by
    induction l with
    | zero => rfl
    | succ l ih => rw [pack_succ, ih]; simp
  rw [z]; simp

/-- `lane_all` in the kernel's operations. -/
theorem lane_land_mask {w n i : ℕ} (hi : i < n) (x : ℕ) :
    lane (Nat.land x (Nat.sub (Nat.pow 2 (Nat.mul w n)) 1)) w i = lane x w i := lane_all hi x

/-- `lane_shr_lanes` in the kernel's operations. -/
theorem lane_shr_lanes' (v w r i : ℕ) : lane (Nat.shiftRight v (Nat.mul w r)) w i = lane v w (i + r) := by
  rw [lane_eq, lane_eq, show Nat.shiftRight v (Nat.mul w r) = v >>> (w * r) from rfl, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, ← pow_add]
  congr 3; ring

/-- Lane `c` of block `j` of `P` lanes is lane `P · j + c`. -/
theorem lane_of_block (x w P j c : ℕ) (hc : c < P) : lane (lane x (w * P) j) w c = lane x w (P * j + c) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [testBit_lane, testBit_lane, testBit_lane]
  by_cases ht : t < w
  · have : w * c + t < w * P := (mul_add_lt_mul ht).2 hc
    simp [ht, this, show w * P * j + (w * c + t) = w * (P * j + c) + t by ring]
  · simp [ht]

/-- Lane `i` of a vector shifted down by `r` whole lanes is its lane `i + r`. -/
theorem lane_shr_lanes (v w r i : ℕ) : lane (v >>> (w * r)) w i = lane v w (i + r) := by
  rw [lane_eq, lane_eq, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
  congr 3; ring

/-! ## Vectors of bounded lanes

`IsPack w n V f b`: `V` is the `n` lanes `f i` of `w` bits, each below `2^b`. Each operation of a
lane-wise formula keeps it, its bound computed from its operands' (`IsPack.add`, `.mulC`, `.shl`,
`.lor`, `.land`, `.xor`, `.fld`): a whole-vector formula is shown to be its lanes' formula by
following its terms. -/

/-- `V` is the `n` lanes `f i` of `w` bits, each below `2^b`. -/
def IsPack (w n V : ℕ) (f : ℕ → ℕ) (b : ℕ) : Prop := V = pack f w n ∧ ∀ i < n, f i < 2 ^ b

namespace IsPack

variable {w n A B : ℕ} {f g : ℕ → ℕ} {a b : ℕ}

theorem eq (h : IsPack w n A f a) : A = pack f w n := h.1

theorem bound (h : IsPack w n A f a) : ∀ i < n, f i < 2 ^ a := h.2

theorem lt (h : IsPack w n A f a) (hb : a ≤ w) : ∀ i < n, f i < 2 ^ w :=
  fun i hi ↦ lt_of_lt_of_le (h.2 i hi) (Nat.pow_le_pow_right (by omega) hb)

theorem mono (h : IsPack w n A f a) (hb : a ≤ b) : IsPack w n A f b :=
  ⟨h.1, fun i hi ↦ lt_of_lt_of_le (h.2 i hi) (Nat.pow_le_pow_right (by omega) hb)⟩

theorem rep (hw : 0 < w) {c : ℕ} (hc : c < 2 ^ b) : IsPack w n (Packed.rep w n c) (fun _ ↦ c) b :=
  ⟨rep_eq hw n c, fun _ _ ↦ hc⟩

theorem fldOf (hw : 0 < w) {o k : ℕ} (h : o + k ≤ w) (X : ℕ) :
    IsPack w n (fldCol w n X o k) (fun i ↦ fld (lane X w i) o k) k :=
  ⟨fldCol_eq hw h X, fun _ _ ↦ fld_lt _ _ _⟩

theorem fld (hw : 0 < w) (hA : IsPack w n A f a) (ha : a ≤ w) {o k : ℕ} (h : o + k ≤ w) :
    IsPack w n (fldCol w n A o k) (fun i ↦ Packed.fld (f i) o k) k := by
  refine ⟨?_, fun _ _ ↦ fld_lt _ _ _⟩
  rw [fldCol_eq hw h A]
  refine pack_congr fun i hi ↦ ?_
  rw [hA.1, lane_pack (hA.lt ha), ite_eq_left hi]

theorem add (hA : IsPack w n A f a) (hB : IsPack w n B g b) :
    IsPack w n (Nat.add A B) (fun i ↦ f i + g i) (max a b + 1) := by
  refine ⟨by rw [hA.1, hB.1]; exact pack_add _ _ _ _, fun i hi ↦ ?_⟩
  have h1 := lt_of_lt_of_le (hA.2 i hi) (Nat.pow_le_pow_right (by omega) (le_max_left a b))
  have h2 := lt_of_lt_of_le (hB.2 i hi) (Nat.pow_le_pow_right (by omega) (le_max_right a b))
  show f i + g i < 2 ^ (max a b + 1)
  rw [pow_succ]; omega

theorem mulC (hA : IsPack w n A f a) {c : ℕ} (hc : c < 2 ^ b) :
    IsPack w n (Nat.mul A c) (fun i ↦ f i * c) (a + b) := by
  refine ⟨by rw [hA.1]; exact pack_mul _ _ _ _, fun i hi ↦ ?_⟩
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (hA.2 i hi) hc

theorem shl (hA : IsPack w n A f a) (d : ℕ) :
    IsPack w n (Nat.shiftLeft A d) (fun i ↦ f i <<< d) (a + d) := by
  refine ⟨by rw [hA.1]; exact pack_shl _ _ _ _, fun i hi ↦ ?_⟩
  show f i <<< d < 2 ^ (a + d)
  rw [Nat.shiftLeft_eq, pow_add]
  exact Nat.mul_lt_mul_of_pos_right (hA.2 i hi) (Nat.two_pow_pos _)

theorem lor (hA : IsPack w n A f a) (hB : IsPack w n B g b) (h : max a b ≤ w) :
    IsPack w n (Nat.lor A B) (fun i ↦ f i ||| g i) (max a b) := by
  have ha := hA.mono (le_max_left a b)
  have hb := hB.mono (le_max_right a b)
  refine ⟨by rw [hA.1, hB.1]; exact pack_lor (ha.lt h) (hb.lt h), fun i hi ↦ Nat.or_lt_two_pow (ha.2 i hi) (hb.2 i hi)⟩

theorem land (hA : IsPack w n A f a) (hB : IsPack w n B g b) (h : max a b ≤ w) :
    IsPack w n (Nat.land A B) (fun i ↦ f i &&& g i) a := by
  have ha := hA.mono (le_max_left a b)
  have hb := hB.mono (le_max_right a b)
  refine ⟨by rw [hA.1, hB.1]; exact pack_land (ha.lt h) (hb.lt h), fun i hi ↦ lt_of_le_of_lt Nat.and_le_left (hA.2 i hi)⟩

theorem landR (hA : IsPack w n A f a) (hB : IsPack w n B g b) (h : max a b ≤ w) :
    IsPack w n (Nat.land A B) (fun i ↦ f i &&& g i) b := by
  refine ⟨(hA.land hB h).1, fun i hi ↦ lt_of_le_of_lt Nat.and_le_right (hB.2 i hi)⟩

theorem congr (hA : IsPack w n A f a) (h : ∀ i < n, f i = g i) : IsPack w n A g a :=
  ⟨hA.1.trans (pack_congr h), fun i hi ↦ h i hi ▸ hA.2 i hi⟩

theorem xor (hA : IsPack w n A f a) (hB : IsPack w n B g b) (h : max a b ≤ w) :
    IsPack w n (Nat.xor A B) (fun i ↦ f i ^^^ g i) (max a b) := by
  have ha := hA.mono (le_max_left a b)
  have hb := hB.mono (le_max_right a b)
  refine ⟨by rw [hA.1, hB.1]; exact pack_xor (ha.lt h) (hb.lt h), fun i hi ↦ Nat.xor_lt_two_pow (ha.2 i hi) (hb.2 i hi)⟩

/-- A vector of bounded lanes narrowed to `w'` bits, its `n ≤ 2^d` lanes below `2^w'`. -/
theorem narrow {w' d : ℕ} (hA : IsPack w n A f a) (ha : a ≤ w') (hw' : 0 < w') (hw : w' ≤ w)
    (hn : n ≤ 2 ^ d) : IsPack w' n (narrowCol w w' d A) f a := by
  refine ⟨?_, hA.2⟩
  have hf : ∀ i < n, f i < 2 ^ w := hA.lt (le_trans ha hw)
  rw [narrowCol_eq hw' hw, hA.1]
  rw [pack_zero_tail hn (fun i hi ↦ by rw [lane_pack hf, ite_eq_right (by omega)]; simp)]
  refine pack_congr fun i hi ↦ ?_
  rw [lane_pack hf, ite_eq_left hi, Nat.mod_eq_of_lt (lt_of_lt_of_le (hA.2 i hi) (Nat.pow_le_pow_right (by omega) ha))]

end IsPack

end

end LeanVM.Guest.Packed
