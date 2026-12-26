module

public import ProverAsm.Runtime.OpenCheck

/-!
# The check's values

What the values of `OpenCheck` mean in an environment: the affine normal form (`form_eval`), a value with only some of the variables (`pureS_eval`, `sub4_eval`), and the
comparisons that the window makes (`decEq_ok`).
-/

namespace ProverAsm.Runtime.Open

open NativeRustcX64 NativeRustcX64.Sym

/-! ## Values -/

public section
variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem add_apply (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp only [BinOp.apply, ext_W64, low_W64]

omit [Kraken.Labels] in
theorem sub_apply (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by
  simp only [BinOp.apply, ext_W64, low_W64]

omit [Kraken.Labels] in
theorem mul_apply (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by
  simp only [BinOp.apply, ext_W64, low_W64]

omit [Kraken.Labels] in
theorem shl_apply (x : BitVec 64) {k : Nat} (hk : k < 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 k) = x * BitVec.ofNat 64 (2 ^ k) := by
  have hc : shiftCount .W64 (BitVec.ofNat 64 k) = k := by
    unfold shiftCount shiftMask
    have h1 : (low .W8 (BitVec.ofNat 64 k)).toNat = k := by
      rw [toNat_low, BitVec.toNat_ofNat]
      show k % 2 ^ 64 % 2 ^ 8 = k
      omega
    rw [h1, show (0x3f : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt hk
  simp only [BinOp.apply, ext_W64, low_W64, hc]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_mod_mod]

theorem norm_eval (E : Env) : ∀ s : Sym, (norm s).eval E = s.eval E := by
  intro s
  induction s using norm.induct with
  | case1 a b ha hb => simp only [norm, Sym.eval, ha, hb]
  | case2 a b ha hb => simp only [norm, Sym.eval, ha, hb]
  | case3 a b ha hb => simp only [norm, Sym.eval, ha, hb]
  | case4 a k hk ha => simp only [norm, hk, ite_true, Sym.eval, ha, mul_apply, shl_apply _ hk]
  | case5 a k hk => simp only [norm, hk, ite_false]
  | case6 s h1 h2 h3 h4 => rw [norm] <;> assumption

theorem form_eval (E : Env) (s : Sym) : den E (form s) = s.eval E := by
  show BitVec.ofNat 64 ((aff (norm s)).1 % M64) + evalTerms E (cleanTerms (aff (norm s)).2) = _
  rw [ofNat_mod64, evalTerms_clean, aff_eval, norm_eval]

theorem eval_of_form {E : Env} {s s' : Sym} (h : form s = form s') : s.eval E = s'.eval E := by
  rw [← form_eval, h, form_eval]

theorem ofForm_eval (E : Env) (x : Nat × Terms) : (ofForm x).eval E = den E x := by
  have hf : ∀ (k : Nat) (l : Terms), (l.foldr (fun x acc ↦ Sym.bin .add .W64 (if x.2 = 1 then x.1 else .bin .mul .W64 x.1 (.lit x.2)) acc) (.lit k)).eval E =
      BitVec.ofNat 64 k + evalTerms E l := by
    intro k l
    induction l with
    | nil => simp only [List.foldr_nil, Sym.eval, evalTerms, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
    | cons y l ih =>
      have hy : (if y.2 = 1 then y.1 else Sym.bin .mul .W64 y.1 (.lit y.2)).eval E = BitVec.ofNat 64 y.2 * y.1.eval E := by
        split
        · rename_i h
          rw [h, show BitVec.ofNat 64 1 = 1#64 from rfl, BitVec.one_mul]
        · simp only [Sym.eval, mul_apply]
          rw [BitVec.mul_comm]
      simp only [List.foldr_cons, Sym.eval, add_apply, evalTerms, ih, hy]
      ac_rfl
  unfold ofForm
  split
  · simp [den, evalTerms]
  · exact hf _ _

/-- A value with only variables, none of `vs`, depends on the other variables only. -/
theorem pureS_eval {vs : List Nat} {E E' : Env} (hv : ∀ i, vs.contains i = false → E.vars i = E'.vars i) :
    ∀ s : Sym, pureS vs s = true → s.eval E = s.eval E'
  | .var i, h => hv i (by simpa [pureS] using h)
  | .lit _, _ => by simp only [Sym.eval]
  | .label _, _ => by simp only [Sym.eval]
  | .bin _ _ a b, h => by
    have h := Bool.and_eq_true_iff.mp (show (pureS vs a && pureS vs b) = true from h)
    simp only [Sym.eval, pureS_eval hv a h.1, pureS_eval hv b h.2]
  | .un _ _ a, h => by simp only [Sym.eval, pureS_eval hv a h]
  | .reg _, h | .ptr _ _, h | .load _ _ _, h | .loadx _ _ _ _, h | .retAddr, h | .vreg _ _, h | .tern _ _ _ _ _, h | .ite _ _ _, h => by cases h

theorem pureB_eval {vs : List Nat} {E E' : Env} (hv : ∀ i, vs.contains i = false → E.vars i = E'.vars i) :
    ∀ c : SBool, pureB vs c = true → c.eval E = c.eval E'
  | .lit _, _ => by simp only [SBool.eval]
  | .not c, h => by simp only [SBool.eval, pureB_eval hv c h]
  | .cmp _ _ a b, h => by
    have h := Bool.and_eq_true_iff.mp (show (pureS vs a && pureS vs b) = true from h)
    simp only [SBool.eval, pureS_eval hv a h.1, pureS_eval hv b h.2]
  | .and _ _, h | .or _ _, h | .beq _ _, h | .ite _ _ _, h | .msb _ _, h | .flagCF, h | .flagZF, h | .flagSF, h | .flagOF, h => by cases h

/-- The value of `e` for the index. -/
theorem sub4_eval {vs : List Nat} {e : Sym} {E E' : Env} (h4 : vs.contains 4 = false → e.eval E = E'.vars 4)
    (hv : ∀ i, vs.contains i = false → i ≠ 4 → E.vars i = E'.vars i) : ∀ s : Sym, pureS vs s = true → (sub4 e s).eval E = s.eval E'
  | .var i, h => by
    have h : vs.contains i = false := by simpa [pureS] using h
    unfold sub4
    split
    · rename_i hi
      subst hi
      exact h4 h
    · rename_i hi
      exact hv i h hi
  | .lit _, _ => by simp only [sub4, Sym.eval]
  | .label _, _ => by simp only [sub4, Sym.eval]
  | .bin _ _ a b, h => by
    have h := Bool.and_eq_true_iff.mp (show (pureS vs a && pureS vs b) = true from h)
    simp only [sub4, Sym.eval, sub4_eval h4 hv a h.1, sub4_eval h4 hv b h.2]
  | .un _ _ a, h => by simp only [sub4, Sym.eval, sub4_eval h4 hv a h]
  | .reg _, h | .ptr _ _, h | .load _ _ _, h | .loadx _ _ _ _, h | .retAddr, h | .vreg _ _, h | .tern _ _ _ _ _, h | .ite _ _ _, h => by cases h

omit [Kraken.Labels] in
theorem pureS_mono {vs ws : List Nat} (hs : ∀ i, ws.contains i = true → vs.contains i = true) :
    ∀ s : Sym, pureS vs s = true → pureS ws s = true
  | .var i, h => by
    have h : vs.contains i = false := by simpa [pureS] using h
    have : ws.contains i = false := Bool.eq_false_iff.mpr fun h' ↦ by rw [hs i h'] at h; cases h
    simp only [pureS, this, Bool.not_false]
  | .lit _, _ => rfl
  | .label _, _ => rfl
  | .bin _ _ a b, h => by
    have h := Bool.and_eq_true_iff.mp (show (pureS vs a && pureS vs b) = true from h)
    exact Bool.and_eq_true_iff.mpr ⟨pureS_mono hs a h.1, pureS_mono hs b h.2⟩
  | .un _ _ a, h => pureS_mono hs a h
  | .reg _, h | .ptr _ _, h | .load _ _ _, h | .loadx _ _ _ _, h | .retAddr, h | .vreg _ _, h | .tern _ _ _ _ _, h | .ite _ _ _, h => by cases h

theorem cn_ok {vs : List Nat} {s v : Sym} (h : cn vs s = some v) : pureS vs v = true ∧ ∀ E : Env, v.eval E = s.eval E := by
  unfold cn at h
  split at h
  · rename_i hp
    cases h
    exact ⟨hp, fun E ↦ by rw [ofForm_eval, form_eval]⟩
  · cases h

/-! ## Comparisons -/

omit [Kraken.Labels] in
theorem neg_ofNat {c : Nat} (hc : c ≤ M64) : BitVec.ofNat 64 (neg c) = -BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  unfold neg M64 at *
  simp only [BitVec.toNat_neg, BitVec.toNat_ofNat]
  omega

omit [Kraken.Labels] in
theorem neg_eq {c d : Nat} (hd : d ≤ M64) (h : neg c = d) (hc : 0 < d) : c = neg d := by
  unfold neg at *
  omega

omit [Kraken.Labels] in
/-- `c (T - k)`, `k` 0 or 1, is not 0. The proof keeps the coefficients small: with ones near `2 ^ 64` the arithmetic does not end. -/
theorem prod_ne {c T k : Nat} (hc : c = 1 ∨ c = 8 ∨ c = 24) (hT : 2 ≤ T) (h24 : 24 * T < 2 ^ 64) (hk : k = 0 ∨ k = neg c) :
    BitVec.ofNat 64 k + BitVec.ofNat 64 c * BitVec.ofNat 64 T ≠ 0#64 := by
  have key : ∀ n, 0 < n → n < 2 ^ 64 → BitVec.ofNat 64 n ≠ 0#64 := fun n h1 h2 h ↦ by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2] at this
    have h0 : (0#64).toNat = 0 := rfl
    omega
  rcases hk with rfl | rfl
  · rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.zero_add]
    exact key _ (by rcases hc with rfl | rfl | rfl <;> omega) (by rcases hc with rfl | rfl | rfl <;> omega)
  · have e : c * T = c * (T - 1) + c := by rcases hc with rfl | rfl | rfl <;> omega
    have e' : BitVec.ofNat 64 (neg c) + BitVec.ofNat 64 c * BitVec.ofNat 64 T = BitVec.ofNat 64 (c * (T - 1)) := by
      rw [neg_ofNat (by rcases hc with rfl | rfl | rfl <;> decide), ← BitVec.ofNat_mul, e, BitVec.ofNat_add, BitVec.add_comm, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]
    rw [e']
    exact key _ (by rcases hc with rfl | rfl | rfl <;> omega) (by rcases hc with rfl | rfl | rfl <;> omega)

omit [Kraken.Labels] in
/-- Its negative is not 0 either. -/
theorem prod_ne' {c T k : Nat} (hc : neg c = 1 ∨ neg c = 8 ∨ neg c = 24) (hT : 2 ≤ T) (h24 : 24 * T < 2 ^ 64) (hk : k = 0 ∨ k = neg c) :
    BitVec.ofNat 64 k + BitVec.ofNat 64 c * BitVec.ofNat 64 T ≠ 0#64 := by
  have hle : neg c ≤ M64 := Nat.sub_le _ _
  have ec : c = neg (neg c) := neg_eq hle rfl (by rcases hc with h | h | h <;> rw [h] <;> decide)
  have ev : BitVec.ofNat 64 c = -BitVec.ofNat 64 (neg c) := by
    rw [← neg_ofNat hle, ← ec]
  rw [ev, BitVec.neg_mul, ← BitVec.sub_eq_add_neg]
  intro h
  have h := (bv_sub_eq_zero _ _).1 h
  rcases hk with rfl | rfl
  · exact prod_ne hc hT h24 (.inl rfl) (by rw [← h]; rfl)
  · exact prod_ne hc hT h24 (.inr rfl) (by rw [← h, neg_ofNat hle, BitVec.add_left_neg])

omit [Kraken.Labels] in
/-- `24 (T - t - 2)`, or its negative, as a difference. The two numbers are compared by a rewrite: a check by unfolding, at the modulus `2 ^ 64`, does not end. -/
theorem last_iff {T t : Nat} (ht : t + 1 < T) (h24 : 24 * T < 2 ^ 64) :
    BitVec.ofNat 64 (24 * T) = BitVec.ofNat 64 (24 * t) + BitVec.ofNat 64 48 ↔ t + 2 = T := by
  rw [← BitVec.ofNat_add]
  have hlt : 24 * t + 48 < 2 ^ 64 := by omega
  constructor
  · intro h
    have h := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h24, Nat.mod_eq_of_lt hlt] at h
    omega
  · intro h
    have e : 24 * T = 24 * t + 48 := by omega
    rw [e]

omit [Kraken.Labels] in
theorem diff_zero (x y z : BitVec 64) : -z + (x + -y) = 0#64 ↔ x = y + z := by
  have e : -z + (x + -y) = x - (y + z) := by
    have h := BitVec.add_sub_cancel (-z + (x + -y)) (y + z)
    rw [show -z + (x + -y) + (y + z) = x + ((y + -y) + (z + -z)) by ac_rfl, BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero, BitVec.add_zero] at h
    exact h.symm
  rw [e, bv_sub_eq_zero]

omit [Kraken.Labels] in
theorem diff_zero' (x y z : BitVec 64) : z + (-x + y) = 0#64 ↔ x = y + z := by
  rw [show z + (-x + y) = (y + z) + -x by ac_rfl, ← BitVec.sub_eq_add_neg, bv_sub_eq_zero]
  exact eq_comm

/-- `c (T - k)`, `k` 0 or 1, is not 0 for `2 ≤ T` where `24 T` is a word. -/
theorem nonzero_ok {E : Env} {T : Nat} (hT : 2 ≤ T) (h24 : 24 * T < 2 ^ 64) (h2 : E.vars 2 = BitVec.ofNat 64 T) {x : Nat × Terms} {b : Bool}
    (hk : x.1 < 2 ^ 64) (h : nonzero x = some b) : (den E x = 0#64) ↔ b = false := by
  unfold nonzero at h
  split at h
  · cases h
    simp [den, evalTerms]
  · rename_i k _
    cases h
    have hk : k < 2 ^ 64 := hk
    simp only [den, evalTerms, BitVec.ofNat_eq_ofNat, BitVec.add_zero, decide_eq_false_iff_not, Classical.not_not]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      omega
    · rintro rfl
      rfl
  · rename_i k c
    have hv : den E (k, [(.var 2, c)]) = BitVec.ofNat 64 k + BitVec.ofNat 64 c * BitVec.ofNat 64 T := by
      simp only [den, evalTerms, Sym.eval, h2, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
    rw [hv]
    split at h
    · rename_i hc
      cases h
      simp only [Bool.true_eq_false, iff_false]
      exact prod_ne hc.1 hT h24 hc.2
    · split at h
      · rename_i hc
        cases h
        simp only [Bool.true_eq_false, iff_false]
        exact prod_ne' hc.1 hT h24 hc.2
      · cases h
  · cases h

/-- The test of the index: 0 exactly at the last worker. -/
theorem isLast_ok {E : Env} {T t : Nat} (ht : t + 1 < T) (h24 : 24 * T < 2 ^ 64) (h2 : E.vars 2 = BitVec.ofNat 64 T)
    (h4 : E.vars 4 = BitVec.ofNat 64 t) {x : Nat × Terms} (h : isLast x = true) : den E x = 0#64 ↔ t + 2 = T := by
  unfold isLast at h
  split at h
  · rename_i k c e
    have hv : den E (k, [(.var 2, c), (.var 4, e)]) = BitVec.ofNat 64 k + (BitVec.ofNat 64 c * BitVec.ofNat 64 T + BitVec.ofNat 64 e * BitVec.ofNat 64 t) := by
      simp only [den, evalTerms, Sym.eval, h2, h4, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
    rw [hv, ← last_iff ht h24]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    have n1 : BitVec.ofNat 64 (neg 24) = -BitVec.ofNat 64 24 := neg_ofNat (by decide)
    have n2 : BitVec.ofNat 64 (neg 48) = -BitVec.ofNat 64 48 := neg_ofNat (by decide)
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
    · rw [n1, n2, BitVec.neg_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul]
      exact diff_zero _ _ _
    · rw [n1, BitVec.neg_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul]
      exact diff_zero' _ _ _
  · cases h

/-- The word through moves of 32 bits. -/
theorem isOnce_ok {E : Env} : ∀ s : Sym, isOnce s = true → low .W32 (s.eval E) = low .W32 (E.vars 7)
  | .var 7, _ => rfl
  | .un (.bytes 0 4) w a, h => by
    have ih := isOnce_ok (E := E) a h
    rw [← ih]
    apply BitVec.eq_of_toNat_eq
    simp only [Sym.eval, UnOp.apply, toNat_low, Sym.bytesOf, BitVec.toNat_ofNat]
    show (a.eval E).toNat / 2 ^ (8 * 0) % 2 ^ (8 * 4) % 2 ^ 64 % 2 ^ 32 = (a.eval E).toNat % 2 ^ 32
    omega
  | .un .trunc .W32 a, h => by
    have ih := isOnce_ok (E := E) a h
    rw [← ih]
    apply BitVec.eq_of_toNat_eq
    simp only [Sym.eval, UnOp.apply, toNat_low, toNat_ext]
    exact Nat.mod_mod _ _
  | .bin .and .W32 a b, h => by
    have h := Bool.and_eq_true_iff.mp (show (isOnce a && isOnce b) = true from h)
    have h1 := isOnce_ok (E := E) a h.1
    have h2 := isOnce_ok (E := E) b h.2
    have h3 : low .W32 ((Sym.bin .and .W32 a b).eval E) = low .W32 (a.eval E) &&& low .W32 (b.eval E) := by
      apply BitVec.eq_of_toNat_eq
      simp only [Sym.eval, BinOp.apply, toNat_low, toNat_ext]
      exact Nat.mod_eq_of_lt (BitVec.isLt _)
    rw [h3, h1, h2, BitVec.and_self]

/-- `decEq`'s left side: a register tested against itself is the register. -/
private def clean (a b : Sym) : Sym :=
  match a, b with
  | .bin .and .W64 x y, .lit 0 => if form x = form y then x else a
  | _, _ => a

private theorem clean_eval (E : Env) (a b : Sym) : (clean a b).eval E = a.eval E := by
  unfold clean
  split
  · split
    · rename_i hf
      simp only [Sym.eval, BinOp.apply, ext_W64, low_W64, ← eval_of_form (E := E) hf, BitVec.and_self]
    · rfl
  · rfl

omit [Kraken.Labels] in
private theorem decEq_w64 (a b : Sym) : decEq (.cmp .eq .W64 a b) = if isLast (form (.bin .sub .W64 (clean a b) b)) then .last else
    match nonzero (form (.bin .sub .W64 (clean a b) b)) with
    | some true => .no
    | some false => .yes
    | none => .any := by
  rfl

/-- **What an equality says.** -/
theorem decEq_ok {E : Env} {T : Nat} (hT : 2 ≤ T) (h24 : 24 * T < 2 ^ 64) (h2 : E.vars 2 = BitVec.ofNat 64 T) (c : SBool) :
    match decEq c with
    | .yes => c.eval E = true
    | .no => c.eval E = false
    | .last => ∀ t, t + 1 < T → E.vars 4 = BitVec.ofNat 64 t → (c.eval E = true ↔ t + 2 = T)
    | .once0 => c.eval E = true → low .W32 (E.vars 7) = 0
    | .any => True := by
  have key : ∀ a b a' : Sym, a'.eval E = a.eval E → ((SBool.cmp .eq .W64 a b).eval E = true ↔ den E (form (.bin .sub .W64 a' b)) = 0#64) := by
    intro a b a' ha
    rw [form_eval]
    simp only [SBool.eval, CmpOp.apply, low_W64, beq_iff_eq, Sym.eval, sub_apply, ha, bv_sub_eq_zero]
  have hlt : ∀ s : Sym, (form s).1 < 2 ^ 64 := fun s ↦ Nat.mod_lt _ (by decide)
  have main : ∀ a b a' : Sym, a'.eval E = a.eval E →
      match (if isLast (form (.bin .sub .W64 a' b)) then Dec.last else match nonzero (form (.bin .sub .W64 a' b)) with
        | some true => Dec.no
        | some false => Dec.yes
        | none => Dec.any) with
      | .yes => (SBool.cmp .eq .W64 a b).eval E = true
      | .no => (SBool.cmp .eq .W64 a b).eval E = false
      | .last => ∀ t, t + 1 < T → E.vars 4 = BitVec.ofNat 64 t → ((SBool.cmp .eq .W64 a b).eval E = true ↔ t + 2 = T)
      | .once0 => (SBool.cmp .eq .W64 a b).eval E = true → low .W32 (E.vars 7) = 0
      | .any => True := by
    intro a b a' ha
    have hk := key a b a' ha
    by_cases hl : isLast (form (.bin .sub .W64 a' b)) = true
    · simp only [hl, ite_true]
      exact fun t ht h4 ↦ hk.trans (isLast_ok ht h24 h2 h4 hl)
    · simp only [hl, Bool.false_eq_true, ite_false]
      cases hn : nonzero (form (.bin .sub .W64 a' b)) with
      | none => trivial
      | some v =>
        have hz := nonzero_ok hT h24 h2 (hlt _) hn
        cases v with
        | true => exact Bool.eq_false_iff.mpr fun h ↦ by have := hz.mp (hk.mp h); cases this
        | false => exact hk.mpr (hz.mpr rfl)
  generalize hd : decEq c = d
  unfold decEq at hd
  split at hd
  · subst hd
    simp only [SBool.eval]
  · subst hd
    simp only [SBool.eval]
  · rename_i a b
    have hd : decEq (.cmp .eq .W64 a b) = d := hd
    rw [decEq_w64] at hd
    subst hd
    exact main a b _ (clean_eval E a b)
  · rename_i a
    subst hd
    by_cases h : isOnce a = true
    · simp only [h, ite_true]
      intro hc
      have hc : low .W32 (a.eval E) = low .W32 (BitVec.ofNat 64 0) := by simpa only [SBool.eval, CmpOp.apply, beq_iff_eq, Sym.eval] using hc
      rw [← isOnce_ok a h, hc]
      rfl
    · simp only [h, Bool.false_eq_true, ite_false]
  · subst hd
    trivial

end

end ProverAsm.Runtime.Open
