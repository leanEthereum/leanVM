module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Model
public import Elf.X64.Sym.Lemmas

/-!
# `Form::add_scaled`: the key scan is `monoCmp`

The search compares the entry's key `m` with a node's keys in order (`.LFormAddScaled_36`): word by
word while they agree (`.LFormAddScaled_39`), then by length; the result, `setb`/`sbbb $0`, is the
byte `1` above, `0` equal, `255` below (`ordSel`). This module is that loop's meaning:

- `ordSel_eq`, `ordSel_gt`: the walk's two tests of the byte, `x = y` and `x ≤ y`.
- `monoCmp_drop`, `monoCmp_word`, `monoCmp_len`: with the first `j` words equal, `monoCmp` is the
  next words' order, or, past the shorter key, the lengths'.
- `findKey_of_scan`: the scan's result is `findKey`'s.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.Layout.Verifier

@[expose] public section

/-! ## The comparison's byte -/

/-- `seta` of `x` against `y`: `1` above, else `0`. -/
def gtBit (x y : Sym) : Sym :=
  .ite (.and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x y))) (.lit 1) (.lit 0)

/-- **The comparison's byte** over the low byte of `w`: `seta` then `sbbb $0` after `cmpq y, x`. -/
def ordSel (w x y : Sym) : Sym :=
  .bin .merge .W8 (.bin .merge .W8 w (gtBit x y))
    (.bin .sub .W8 (.bin .sub .W8 (.bin .merge .W8 w (gtBit x y)) (.lit 0))
      (.ite (.cmp .ult .W64 x y) (.lit 1) (.lit 0)))

/-- `movzbl %sil, %ecx; testl %ecx, %ecx; je`: the byte is zero. -/
def selEq (w x y : Sym) : SBool :=
  .cmp .eq .W32 (.bin .and .W32 (.un (.zext .W8) .W32 (ordSel w x y)) (.un (.zext .W8) .W32 (ordSel w x y)))
    (.lit 0)

/-- `cmpb $1, %sil; jne`: the byte is not `1`. -/
def selLe (w x y : Sym) : SBool := .not (.cmp .eq .W8 (ordSel w x y) (.lit 1))

theorem low_replaceLow (w : Width) (v : BitVec 64) (y : w.type) : low w (v.replaceLow y) = y :=
  setWidth_replaceLow (bits_le w) v y

/-- Two words are below, equal or above. -/
theorem ord3 (a b : BitVec 64) : (a.ult b = true ∧ a ≠ b) ∨ (a = b ∧ a.ult b = false) ∨
    (a.ult b = false ∧ a ≠ b ∧ b.ult a = true) := by
  have hne : a.toNat ≠ b.toNat → a ≠ b := fun h e => h (congrArg BitVec.toNat e)
  simp only [BitVec.ult, decide_eq_true_eq, decide_eq_false_iff_not]
  rcases Nat.lt_trichotomy a.toNat b.toNat with h | h | h
  · exact .inl ⟨h, hne (by omega)⟩
  · exact .inr (.inl ⟨BitVec.eq_of_toNat_eq h, by omega⟩)
  · exact .inr (.inr ⟨by omega, hne (by omega), h⟩)

section
variable [Kraken.Labels] {env : Env} {w x y : Sym}

/-- The byte's low eight bits: `1` above, `0` equal, `255` below. -/
theorem ordSel_low :
    low .W8 ((ordSel w x y).eval env) =
      if (x.eval env).ult (y.eval env) then 255#8 else if x.eval env = y.eval env then 0#8 else 1#8 := by
  simp only [ordSel, gtBit, Sym.eval, SBool.eval, BinOp.apply, CmpOp.apply, low_W64, low_replaceLow, low_ext]
  rcases ord3 (x.eval env) (y.eval env) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, -⟩
  · simp [h1]
  · rw [h1] at h2 ⊢; simp [h2]
  · simp [h1, h2]

/-- **The byte is zero** exactly when `x = y`. -/
theorem selEq_eval : (selEq w x y).eval env = decide (x.eval env = y.eval env) := by
  simp only [selEq, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, UnOp.apply, low_ext, ordSel_low]
  rcases ord3 (x.eval env) (y.eval env) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, -⟩
  · simp [h1, h2]
  · rw [h1] at h2 ⊢; simp [h2]
  · simp [h1, h2]

/-- **The byte is not `1`** exactly when `x ≤ y`. -/
theorem selLe_eval : (selLe w x y).eval env = !((y.eval env).ult (x.eval env)) := by
  simp only [selLe, SBool.eval, Sym.eval, CmpOp.apply, low_one, ordSel_low]
  rcases ord3 (x.eval env) (y.eval env) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · have h3 : (y.eval env).ult (x.eval env) = false := by
      simp only [BitVec.ult, decide_eq_true_eq, decide_eq_false_iff_not] at h1 ⊢; omega
    simp [h1, h3]
  · rw [h1] at h2 ⊢; simp [h2]
  · simp [h1, h2, h3]

end

/-! ## `monoCmp` word by word -/

theorem monoCmp_cons_eq (a : Nat) (as bs : List Nat) : monoCmp (a :: as) (a :: bs) = monoCmp as bs := by
  simp [monoCmp]

/-- With the first `j` words equal, `monoCmp` is the rest's. -/
theorem monoCmp_drop : ∀ (j : Nat) (m k : List Nat), m.take j = k.take j →
    monoCmp m k = monoCmp (m.drop j) (k.drop j)
  | 0, _, _, _ => rfl
  | _ + 1, [], [], _ => rfl
  | _ + 1, [], _ :: _, h => by simp at h
  | _ + 1, _ :: _, [], h => by simp at h
  | j + 1, a :: m, b :: k, h => by
    simp only [List.take_succ_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [monoCmp_cons_eq, monoCmp_drop j m k h]
    rfl

/-- **At a word that differs**, below both lengths: its order. -/
theorem monoCmp_word {m k : List Nat} {j : Nat} (h : m.take j = k.take j) (hm : j < m.length)
    (hk : j < k.length) (hne : m[j] ≠ k[j]) : monoCmp m k = compare m[j] k[j] := by
  rw [monoCmp_drop j m k h, List.drop_eq_getElem_cons hm, List.drop_eq_getElem_cons hk]
  simp only [monoCmp]
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · rw [Nat.compare_eq_lt.mpr hlt]
  · rw [Nat.compare_eq_gt.mpr hlt]

/-- A word that agrees extends the equal prefix. -/
theorem take_succ_of_eq {m k : List Nat} {j : Nat} (h : m.take j = k.take j) (hm : j < m.length)
    (hk : j < k.length) (he : m[j] = k[j]) : m.take (j + 1) = k.take (j + 1) := by
  rw [List.take_add_one, List.take_add_one, h, List.getElem?_eq_getElem hm, List.getElem?_eq_getElem hk, he]

/-- **Equal up to the shorter length**: the lengths' order. -/
theorem monoCmp_len {m k : List Nat} (h : m.take (min m.length k.length) = k.take (min m.length k.length)) :
    monoCmp m k = compare m.length k.length := by
  rw [monoCmp_drop _ m k h]
  rcases Nat.lt_trichotomy m.length k.length with hlt | heq | hlt
  · rw [Nat.min_eq_left hlt.le, List.drop_length,
      List.drop_eq_getElem_cons (by omega : m.length < k.length), Nat.compare_eq_lt.mpr hlt]
    rfl
  · rw [heq, Nat.min_self, ← heq, List.drop_length, show k.drop m.length = [] by simp [heq],
      Nat.compare_eq_eq.mpr rfl]
    rfl
  · rw [Nat.min_eq_right hlt.le, List.drop_length,
      List.drop_eq_getElem_cons (by omega : k.length < m.length), Nat.compare_eq_gt.mpr hlt]
    rfl

/-! ## The scan is `findKey` -/

/-- **The scan's result**: past keys all below `m`, at key `i` the order `o`, not `.gt`, or at the
end: `findKey`'s index `i`, found exactly on `.eq`. -/
theorem findKey_of_scan (m : List Nat) : ∀ (ks : List KV) (i : Nat),
    (∀ j (hj : j < ks.length), j < i → monoCmp m ks[j].2.1 = .gt) → i ≤ ks.length →
    (∀ hi : i < ks.length, monoCmp m ks[i].2.1 ≠ .gt) →
    findKey m ks = (i, decide (∃ hi : i < ks.length, monoCmp m ks[i].2.1 = .eq))
  | [], i, _, hi, _ => by
    obtain rfl : i = 0 := by simpa using hi
    simp [findKey]
  | k :: ks, 0, _, _, h0 => by
    have h : monoCmp m k.2.1 ≠ .gt := h0 (by simp)
    simp only [findKey, List.getElem_cons_zero]
    rcases hk : monoCmp m k.2.1 <;> simp_all
  | k :: ks, i + 1, hlt, hi, hat => by
    have h0 : monoCmp m k.2.1 = .gt := hlt 0 (by simp) (by omega)
    have ih := findKey_of_scan m ks i (fun j hj hji => hlt (j + 1) (by simpa using hj) (by omega))
      (by simpa using hi) (fun h => hat (by simpa using h))
    simp only [findKey, h0, ih, List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ]

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
