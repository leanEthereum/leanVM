module

public import X86.Auto.ViewInv

/-!
# Slices of fixed-size records

`lst f n`: the list `f 0, …, f (n - 1)` (a vector's items, a kept prefix), its steps once (`lst_succ`, `lst_drop`,
`lst_getD`, `lst_congr`). `recs x e i c`: records `i … i + c - 1` of the `e`-byte records at `x`, as a cell. Inside
the slice (`recs_wi`), apart when their index ranges are (`recs_ap`, `recs_apart`), the executor's address form
`x + y * e` as record `y` (`rec_addr`): a function's per-record address arithmetic, once.
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg

@[expose] public section

/-- The list `f 0, …, f (n - 1)`: a vector's items as the model reads them. -/
def lst {α : Type} (f : Nat → α) (n : Nat) : List α := (List.range n).map f

section
variable {α : Type} {f f' : Nat → α} {n : Nat}

@[simp] theorem lst_length : (lst f n).length = n := by simp [lst]

theorem lst_succ (f : Nat → α) (n : Nat) : lst f (n + 1) = lst f n ++ [f n] := by simp [lst, List.range_succ]

theorem lst_drop {i : Nat} (h : i < n) : (lst f n).drop i = f i :: (lst f n).drop (i + 1) := by
  unfold lst
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  simp

theorem lst_drop_self : (lst f n).drop n = [] := List.drop_eq_nil_of_le (by simp)

theorem lst_getD {i : Nat} (h : i < n) (d : α) : (lst f n).getD i d = f i := by
  simp [lst, List.getD_eq_getElem?_getD, h]

theorem lst_getElem {i : Nat} (h : i < (lst f n).length) : (lst f n)[i] = f i := by simp [lst]

theorem lst_congr (h : ∀ j < n, f j = f' j) : lst f n = lst f' n :=
  List.map_congr_left fun j hj => h j (List.mem_range.mp hj)

end

/-- Records `i … i + c - 1` of the `e`-byte records at `x`. -/
def recs (x : BitVec 64) (e i c : Nat) : Rng := (x + BitVec.ofNat 64 (e * i), e * c)

/-- A cell's prefix. -/
theorem wi_pfx {x : BitVec 64} {l n : Nat} (h : l ≤ n) : Wi (x, l) (x, n) := ⟨Nat.le_refl _, by dsimp only; omega⟩

section
variable {x : BitVec 64} {e n : Nat}

theorem recs_toNat (hnw : NoWrap x (e * n)) {i : Nat} (hi : i < n) (he : 0 < e) :
    (x + BitVec.ofNat 64 (e * i)).toNat = x.toNat + e * i := by
  have : e * i < e * n := Nat.mul_lt_mul_of_pos_left hi he
  unfold NoWrap at hnw
  exact toNat_add_ofNat _ _ (by omega)

/-- **Records inside the slice.** -/
theorem recs_wi (hnw : NoWrap x (e * n)) {i c : Nat} (h : i + c ≤ n) (hc : 0 < c) (he : 0 < e) :
    Wi (recs x e i c) (x, e * n) := by
  have h1 := recs_toNat hnw (i := i) (by omega) he
  have h2 : e * i + e * c ≤ e * n := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left e h
  unfold recs Wi Within
  dsimp only
  omega

/-- **Records apart** when their index ranges are. -/
theorem recs_ap (hnw : NoWrap x (e * n)) {i j a b : Nat} (hi : i + a ≤ n) (hj : j + b ≤ n)
    (h : i + a ≤ j ∨ j + b ≤ i) : Ap (recs x e i a) (recs x e j b) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact .inl (Nat.mul_zero e)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · exact .inr (.inl (Nat.mul_zero e))
  rcases Nat.eq_zero_or_pos e with rfl | he
  · exact .inl (Nat.zero_mul a)
  have h1 := recs_toNat hnw (i := i) (by omega) he
  have h2 := recs_toNat hnw (i := j) (by omega) he
  refine .inr (.inr ?_)
  unfold recs Apart
  dsimp only
  rw [h1, h2]
  rcases h with h | h
  · have := Nat.mul_le_mul_left e h
    rw [Nat.mul_add] at this
    omega
  · have := Nat.mul_le_mul_left e h
    rw [Nat.mul_add] at this
    omega

theorem recs_apart (hnw : NoWrap x (e * n)) {i j a b : Nat} (hi : i + a ≤ n) (hj : j + b ≤ n)
    (h : i + a ≤ j ∨ j + b ≤ i) (he : 0 < e) (ha : 0 < a) (hb : 0 < b) :
    Apart (recs x e i a).1 (recs x e i a).2 (recs x e j b).1 (recs x e j b).2 :=
  (recs_ap hnw hi hj h).apart (Nat.mul_pos he ha) (Nat.mul_pos he hb)

end

/-- The executor's address of record `y`. -/
theorem rec_addr (x y : BitVec 64) (e : Nat) : x + y * BitVec.ofNat 64 e = x + BitVec.ofNat 64 (e * y.toNat) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_mod_mod, Nat.mul_comm]

end

end X86.Auto.V
