module

public import LeanCircuitFormal.Compile.Bits

/-!
# The generator's polynomials and structure columns evaluate as they name

`Ir.Expr`'s constructors evaluate (`exprEval`) to the sum, scalar multiple and product they
name, and `Ir.Structure`'s combinators (`structureEval`) to the functions of the row index they
name: constants, sums, products, powers of `g` affine in the row index's bits, indicators of
bit patterns, of bits, of `z < n`, and lookups by the row index's low bits.
-/

@[expose] public section

namespace LeanCircuitFormal

open LeanCircuit LeanCircuit.Ir


/-- `2^log2Ceil n` is the smallest power of two at least `n`. -/
theorem log2Ceil_le_iff {n : UInt64} {k : Nat} : log2Ceil n ≤ k ↔ n.toNat ≤ 2 ^ k := by
  unfold log2Ceil
  split
  · rename_i h
    have : n.toNat ≤ 1 := by simpa [UInt64.le_iff_toNat_le] using h
    simp only [Nat.zero_le, true_iff]
    exact le_trans this (Nat.one_le_two_pow)
  · rename_i h
    have : 1 < n.toNat := by simpa [UInt64.le_iff_toNat_le] using h
    rw [Nat.add_one_le_iff, Nat.log2_lt (by omega)]
    omega

theorem le_two_pow_log2Ceil (n : UInt64) : n.toNat ≤ 2 ^ log2Ceil n :=
  log2Ceil_le_iff.mp le_rfl

theorem log2Ceil_le_64 (n : UInt64) : log2Ceil n ≤ 64 :=
  log2Ceil_le_iff.mpr (Nat.le_of_lt n.toNat_lt)

theorem log2Ceil_eq_of_toNat {n : UInt64} {b : Nat} (h : n.toNat = 2 ^ b) : log2Ceil n = b := by
  apply Nat.le_antisymm
  · exact log2Ceil_le_iff.mpr (by rw [h])
  · have := log2Ceil_le_iff.mp (le_refl (log2Ceil n))
    rw [h] at this
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this

/-! ## Polynomials -/

/-- A term's value on a row. -/
def termEval (row : Row) (t : Monomial × UInt64) : K := word t.2 * monomialEval row t.1

theorem exprEval_eq (e : Expr) (row : Row) : exprEval e row = (e.terms.toList.map (termEval row)).sum := rfl

theorem sum_mergeTerm (row : Row) (acc : Array (Monomial × UInt64)) (t : Monomial × UInt64) :
    ((Expr.mergeTerm acc t).toList.map (termEval row)).sum =
      (acc.toList.map (termEval row)).sum + termEval row t := by
  unfold Expr.mergeTerm
  split
  · rename_i h
    simp only [beq_iff_eq] at h
    simp [termEval, h, word_zero]
  split
  · rename_i hs
    obtain ⟨L, x, hL⟩ : ∃ L x, acc.toList = L ++ [x] := by
      rcases List.eq_nil_or_concat acc.toList with h | ⟨L, x, h⟩
      · simp [Array.size, h] at hs
      · exact ⟨L, x, by simpa using h⟩
    have hsz : acc.size = L.length + 1 := by simp [← Array.length_toList, hL]
    have hlast : acc[acc.size - 1]! = x := by
      rw [getElem!_pos acc (acc.size - 1) (by omega), ← Array.getElem_toList]
      simp [hL, hsz]
    simp only [hlast]
    split
    · rename_i hm
      simp only [beq_iff_eq] at hm
      split
      · rename_i hz
        simp only [beq_iff_eq] at hz
        have : termEval row x + termEval row t = 0 := by
          simp only [termEval, hm, ← add_mul, ← word_xor, hz, word_zero, zero_mul]
        simp [Array.toList_pop, hL, List.sum_append, add_assoc, this]
      · simp [hL, hsz, List.sum_append, termEval, word_xor, hm, add_mul, add_assoc]
    · simp [hL, List.sum_append, add_assoc]
  · simp [List.sum_append]

theorem sum_foldl_mergeTerm (row : Row) (l : List (Monomial × UInt64)) :
    ∀ acc : Array (Monomial × UInt64), ((l.foldl Expr.mergeTerm acc).toList.map (termEval row)).sum =
      (acc.toList.map (termEval row)).sum + (l.map (termEval row)).sum := by
  induction l with
  | nil => simp
  | cons t l ih => intro acc; simp [ih, sum_mergeTerm, add_assoc]

theorem exprEval_canonicalize (raw : Array (Monomial × UInt64)) (row : Row) :
    exprEval (Expr.canonicalize raw) row = (raw.toList.map (termEval row)).sum := by
  rw [exprEval_eq]
  simp only [Expr.canonicalize, sum_foldl_mergeTerm, List.map_nil, List.sum_nil, zero_add]
  exact ((List.mergeSort_perm _ _).map _).sum_eq

@[simp] theorem exprEval_zero (row : Row) : exprEval Expr.zero row = 0 := rfl

@[simp] theorem exprEval_const (c : UInt64) (row : Row) : exprEval (Expr.const c) row = word c := by
  unfold Expr.const
  split
  · rename_i h; simp only [beq_iff_eq] at h; rw [h, word_zero]; rfl
  · simp [exprEval, monomialEval]

@[simp] theorem exprEval_col (i : Nat) (row : Row) : exprEval (Expr.col i) row = row i := by
  simp [exprEval, Expr.col, monomialEval, word_one]

@[simp] theorem exprEval_add (a b : Expr) (row : Row) :
    exprEval (a.add b) row = exprEval a row + exprEval b row := by
  rw [Expr.add, exprEval_canonicalize, exprEval_eq, exprEval_eq, Array.toList_append, List.map_append,
    List.sum_append]

@[simp] theorem exprEval_scale (e : Expr) (k : UInt64) (row : Row) :
    exprEval (e.scale k) row = exprEval e row * word k := by
  unfold Expr.scale
  split
  · rename_i h; simp only [beq_iff_eq] at h; simp [h, word_zero, exprEval_zero]
  · rw [exprEval_canonicalize, exprEval_eq, ← List.sum_map_mul_right, Array.toList_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t _ ↦ ?_)
    simp only [Function.comp_apply, termEval, word_mulKWord]
    ring

theorem monomialEval_times {m1 m2 m : Monomial} (h : Monomial.times m1 m2 = some m) (row : Row) :
    monomialEval row m = monomialEval row m1 * monomialEval row m2 := by
  cases m1 <;> cases m2 <;> simp [Monomial.times] at h <;> subst h <;> simp [monomialEval]
  rename_i a b
  rcases Nat.le_total a b with hab | hab
  · simp [Nat.min_eq_left hab, Nat.max_eq_right hab]
  · simp [Nat.min_eq_right hab, Nat.max_eq_left hab, mul_comm]

theorem sum_filterMap_terms (row : Row) (l : List (Option Monomial × UInt64)) :
    ((l.filterMap fun p => p.1.map (·, p.2)).map (termEval row)).sum =
      (l.map fun p => word p.2 * p.1.elim 0 (monomialEval row)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨o, c⟩ := p
    cases o <;> simp [ih, termEval]

theorem sum_products (row : Row) (lb : List (Monomial × UInt64)) :
    ∀ la : List (Monomial × UInt64), (∀ t1 ∈ la, ∀ t2 ∈ lb, (t1.1.times t2.1).isSome) →
      ((la.flatMap fun t1 => lb.map fun t2 => (t1.1.times t2.1, mulKWord t1.2 t2.2)).map
          fun p => word p.2 * p.1.elim 0 (monomialEval row)).sum =
        (la.map (termEval row)).sum * (lb.map (termEval row)).sum := by
  intro la
  induction la with
  | nil => simp
  | cons t1 la ih =>
    intro hall
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih fun t h ↦ hall t (by simp [h]),
      List.map_cons, List.sum_cons, add_mul, List.map_map]
    congr 1
    rw [← List.sum_map_mul_left, List.map_congr_left (g := fun t2 ↦ termEval row t1 * termEval row t2)]
    intro t2 h2
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (hall t1 (by simp) t2 h2)
    simp only [Function.comp_apply, hm, Option.elim_some, monomialEval_times hm, termEval,
      word_mulKWord]
    ring

theorem exprEval_mul {a b c : Expr} (h : a.mul b = .ok c) (row : Row) :
    exprEval c row = exprEval a row * exprEval b row := by
  unfold Expr.mul at h
  dsimp only at h
  split at h
  · rename_i hall
    cases h
    rw [exprEval_canonicalize, List.toList_toArray, sum_filterMap_terms, exprEval_eq, exprEval_eq]
    refine sum_products row _ _ fun t1 h1 t2 h2 ↦ ?_
    simp only [List.all_eq_true] at hall
    exact hall _ (List.mem_flatMap.mpr ⟨t1, h1, List.mem_map.mpr ⟨t2, h2, rfl⟩⟩)
  · cases h

theorem exprEval_of_terms_isEmpty {e : Expr} (h : e.terms.isEmpty) (row : Row) :
    exprEval e row = 0 := by
  rw [exprEval_eq, Array.isEmpty_iff.mp h]; rfl

/-! ## Structure columns -/

/-- A structure column of separable terms, as every combinator but `registered` builds. -/
def IsSeparableStructure : Ir.Structure → Prop
  | .separable _ => True
  | .registered _ => False

/-- A factor's value at bit `k` of the row index `z`. -/
def factorEval (z k : Nat) (f : UInt64 × UInt64) : K := if z.testBit k then word f.2 else word f.1

/-- The product of a separable term's factors at row `z`. -/
def factorsEval (fs : Array (UInt64 × UInt64)) (z : Nat) : K :=
  (fs.toList.zipIdx.map fun f ↦ if z.testBit f.2 then word f.1.2 else word f.1.1).prod

theorem separableEval_eq (s : Separable) (z : Nat) :
    separableEval s z = word s.coeff * factorsEval s.factors z := rfl

theorem structureEval_separable (ts : Array Separable) (z : Nat) :
    structureEval (.separable ts) z = (ts.toList.map fun t ↦ separableEval t z).sum := rfl

theorem structureEval_single (t : Separable) (z : Nat) :
    structureEval (.separable #[t]) z = separableEval t z := by
  simp [structureEval_separable]

theorem factorsEval_eq (fs : Array (UInt64 × UInt64)) (z : Nat) :
    factorsEval fs z = ((List.range fs.size).map fun k ↦ factorEval z k (fs.getD k (1, 1))).prod := by
  unfold factorsEval
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < fs.size := by simpa using h2
  simp [List.getElem_zipIdx, factorEval, hi]

theorem factorsEval_range_map (g : Nat → UInt64 × UInt64) (n z : Nat) :
    factorsEval ((Array.range n).map g) z = ((List.range n).map fun k ↦ factorEval z k (g k)).prod := by
  rw [factorsEval_eq, Array.size_map, Array.size_range]
  rw [List.map_congr_left (g := fun k ↦ factorEval z k (g k))]
  intro k hk
  simp [List.mem_range.mp hk]

theorem factorsEval_one_padded (fs : Array (UInt64 × UInt64)) {n : Nat} (hn : fs.size ≤ n) (z : Nat) :
    ((List.range n).map fun k ↦ factorEval z k (fs.getD k (1, 1))).prod = factorsEval fs z := by
  rw [factorsEval_eq, prod_range_of_ge _ hn]
  intro k hk
  simp [factorEval, Array.getD, Nat.not_lt.mpr hk, word_one]

theorem separableEval_times (x y : Separable) (z : Nat) :
    separableEval (Separable.times x y) z = separableEval x z * separableEval y z := by
  simp only [separableEval_eq, Separable.times, word_mulKWord, factorsEval_range_map]
  rw [← factorsEval_one_padded x.factors (le_max_left _ _),
    ← factorsEval_one_padded y.factors (le_max_right _ _),
    List.map_congr_left (g := fun k ↦ factorEval z k (x.factors.getD k (1, 1)) *
      factorEval z k (y.factors.getD k (1, 1))), List.prod_map_mul]
  · ring
  intro k _
  simp only [factorEval]
  split <;> simp only [word_mulKWord]

@[simp] theorem isSeparable_constant (c : UInt64) : IsSeparableStructure (Structure.constant c) := by
  unfold Structure.constant; split <;> trivial

@[simp] theorem isSeparable_add (a b : Ir.Structure) : IsSeparableStructure (a.add b) := by
  cases a <;> cases b <;> trivial

@[simp] theorem isSeparable_scaled (s : Ir.Structure) (c : UInt64) :
    IsSeparableStructure (s.scaled c) := by
  cases s <;> simp only [Structure.scaled] <;> (try split) <;> trivial

@[simp] theorem isSeparable_times (a b : Ir.Structure) : IsSeparableStructure (a.times b) := by
  cases a <;> cases b <;> trivial

@[simp] theorem isSeparable_pattern (pat : UInt64) (bits : Nat) :
    IsSeparableStructure (Structure.pattern pat bits) := trivial

@[simp] theorem isSeparable_byLowBits (values : Array UInt64) :
    IsSeparableStructure (Structure.byLowBits values) := by
  unfold Structure.byLowBits
  suffices ∀ (l : List Nat) (out : Ir.Structure), IsSeparableStructure out →
      IsSeparableStructure (l.foldl (fun out v ↦
        let val := values[v]!
        if val != 0 then out.add ((Structure.pattern v.toUInt64 (log2Ceil values.size.toUInt64)).scaled val)
        else out) out) from this _ _ trivial
  intro l
  induction l with
  | nil => exact fun _ h ↦ h
  | cons v l ih =>
    intro out hout
    apply ih
    dsimp only
    split
    · exact isSeparable_add _ _
    · exact hout

@[simp] theorem isSeparable_lessThan (n : UInt64) (bits : Nat) :
    IsSeparableStructure (Structure.lessThan n bits) := by
  unfold Structure.lessThan; split
  · exact isSeparable_constant 1
  · trivial

@[simp] theorem isSeparable_gpowAffine (base : UInt64) (steps : Array UInt64) :
    IsSeparableStructure (Structure.gpowAffine base steps) := trivial

@[simp] theorem isSeparable_gpowIndex (base stride : UInt64) (bits : Nat) :
    IsSeparableStructure (Structure.gpowIndex base stride bits) := trivial

@[simp] theorem isSeparable_bitIndicator (bit : Nat) :
    IsSeparableStructure (Structure.bitIndicator bit) := trivial

@[simp] theorem isSeparable_notFirst (bits : Nat) :
    IsSeparableStructure (Structure.notFirst bits) := isSeparable_add _ _

@[simp] theorem isSeparable_paddingIndicator (rows : UInt64) (bits : Nat) :
    IsSeparableStructure (Structure.paddingIndicator rows bits) := isSeparable_add _ _

theorem structureEval_constant (c : UInt64) (z : Nat) :
    structureEval (Structure.constant c) z = word c := by
  unfold Structure.constant
  split
  · rename_i h; simp only [beq_iff_eq] at h; simp [h, structureEval_separable, word_zero]
  · simp [structureEval_separable, separableEval_eq, factorsEval]

theorem structureEval_add {a b : Ir.Structure} (ha : IsSeparableStructure a) (hb : IsSeparableStructure b)
    (z : Nat) : structureEval (a.add b) z = structureEval a z + structureEval b z := by
  cases a with
  | registered => exact (ha : False).elim
  | separable ta =>
    cases b with
    | registered => exact (hb : False).elim
    | separable tb => simp [Structure.add, structureEval_separable, List.sum_append]

theorem structureEval_scaled {s : Ir.Structure} (hs : IsSeparableStructure s) (c : UInt64) (z : Nat) :
    structureEval (s.scaled c) z = word c * structureEval s z := by
  cases s with
  | registered => exact (hs : False).elim
  | separable ts =>
    simp only [Structure.scaled]
    split
    · rename_i h; simp only [beq_iff_eq] at h; simp [h, word_zero, structureEval_separable]
    · simp only [structureEval_separable, Array.toList_filterMap, ← List.sum_map_mul_left,
        beq_iff_eq]
      induction ts.toList with
      | nil => simp
      | cons t l ih =>
        by_cases h0 : mulKWord t.coeff c = 0
        · have : word c * separableEval t z = 0 := by
            rw [separableEval_eq, ← mul_assoc, mul_comm (word c), ← word_mulKWord, h0, word_zero,
              zero_mul]
          simp only [List.filterMap_cons, h0, ite_true, List.map_cons, List.sum_cons, this,
            zero_add]
          exact ih
        · simp only [List.filterMap_cons, h0, ite_false, List.map_cons, List.sum_cons]
          rw [ih, separableEval_eq, separableEval_eq, word_mulKWord]
          ring

theorem structureEval_times {a b : Ir.Structure} (ha : IsSeparableStructure a) (hb : IsSeparableStructure b)
    (z : Nat) : structureEval (a.times b) z = structureEval a z * structureEval b z := by
  cases a with
  | registered => exact (ha : False).elim
  | separable ta =>
    cases b with
    | registered => exact (hb : False).elim
    | separable tb =>
      simp only [Structure.times, structureEval_separable]
      induction ta.toList with
      | nil => simp
      | cons x l ih =>
        have hf : ((((tb.toList.map (Separable.times x)).filter (·.coeff != 0))).map
            fun t ↦ separableEval t z).sum = separableEval x z * (tb.toList.map fun t ↦ separableEval t z).sum := by
          rw [sum_filter_of_zero, List.map_map, ← List.sum_map_mul_left,
            List.map_congr_left (g := fun y ↦ separableEval x z * separableEval y z)]
          · intro y _
            simp [separableEval_times]
          · intro t ht
            simp only [bne_eq_false_iff_eq] at ht
            simp [separableEval_eq, ht, word_zero]
        rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons,
          add_mul, hf]

/-- `g^(base + Σ_k z_k steps[k])`. -/
theorem structureEval_gpowAffine (base : UInt64) (steps : Array UInt64) (z : Nat) :
    structureEval (Structure.gpowAffine base steps) z =
      word 2 ^ ((base.toNat + ((List.range steps.size).map fun k ↦
        if z.testBit k then steps[k]!.toNat else 0).sum) % (2 ^ 64 - 1)) := by
  rw [Structure.gpowAffine, structureEval_single, separableEval_eq, factorsEval_eq, Array.size_map,
    List.map_congr_left (g := fun k ↦ word 2 ^ (if z.testBit k then steps[k]!.toNat % (2 ^ 64 - 1)
      else 0)), prod_pow_sum, word_gpowWord, ← pow_add, ← word_two_pow_mod (_ + _)]
  · congr 1
    have hs : ((List.range steps.size).map fun k ↦
        if z.testBit k then steps[k]!.toNat % (2 ^ 64 - 1) else 0).sum % (2 ^ 64 - 1) =
        ((List.range steps.size).map fun k ↦
          if z.testBit k then steps[k]!.toNat else 0).sum % (2 ^ 64 - 1) := by
      rw [← sum_mod_map _ (fun k ↦ if z.testBit k then steps[k]!.toNat else 0)]
      congr 2
      refine List.map_congr_left fun k _ ↦ ?_
      split <;> simp
    rw [Nat.add_mod, Nat.mod_mod, hs, ← Nat.add_mod]
  · intro k hk
    have hk : k < steps.size := List.mem_range.mp hk
    simp only [factorEval, Array.getD, Array.size_map, hk, dite_true,
      getElem!_pos steps k hk]
    split <;> simp [word_one, word_gpowWord]

/-- `g^(base + stride * z)` on the rows `z < 2^bits`, when `stride * 2^k` does not overflow. -/
theorem structureEval_gpowIndex {base stride : UInt64} {bits z : Nat}
    (hs : stride.toNat * 2 ^ bits ≤ 2 ^ 64) (hz : z < 2 ^ bits) :
    structureEval (Structure.gpowIndex base stride bits) z =
      word 2 ^ ((base.toNat + stride.toNat * z) % (2 ^ 64 - 1)) := by
  rw [Structure.gpowIndex, structureEval_gpowAffine, Array.size_map, Array.size_range,
    List.map_congr_left (g := fun k ↦ stride.toNat * if z.testBit k then 2 ^ k else 0),
    List.sum_map_mul_left, sum_testBit, Nat.mod_eq_of_lt hz]
  intro k hk
  have hk := List.mem_range.mp hk
  rw [getElem!_pos _ k (by simpa using hk), Array.getElem_map, Array.getElem_range]
  split
  · exact toNat_stride_mul hs hk
  · simp

/-- The indicator of the rows whose low `bits` bits are `pat`'s. -/
theorem structureEval_pattern {pat : UInt64} {bits : Nat} (hb : bits ≤ 64) (z : Nat) :
    structureEval (Structure.pattern pat bits) z =
      if z % 2 ^ bits = pat.toNat % 2 ^ bits then 1 else 0 := by
  rw [Structure.pattern, structureEval_single, separableEval_eq, factorsEval_range_map, word_one,
    one_mul, List.map_congr_left (g := fun k ↦ if z.testBit k = pat.toNat.testBit k then 1 else 0),
    prod_map_ite_one]
  · congr 1
    apply propext
    constructor
    · intro h
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases hi : i < bits
      · simp [hi, h i (List.mem_range.mpr hi)]
      · simp [hi]
    · intro h k hk
      have := congrArg (Nat.testBit · k) h
      simpa [Nat.testBit_mod_two_pow, List.mem_range.mp hk] using this
  · intro k hk
    have hk := List.mem_range.mp hk
    rw [shiftRight_and_one (by omega)]
    simp only [factorEval]
    cases h1 : z.testBit k <;> cases h2 : pat.toNat.testBit k <;> simp [word_zero, word_one]

/-- The indicator of bit `bit` of the row index. -/
theorem structureEval_bitIndicator (bit z : Nat) :
    structureEval (Structure.bitIndicator bit) z = if z.testBit bit then 1 else 0 := by
  rw [Structure.bitIndicator, structureEval_single, separableEval_eq, factorsEval_eq, word_one,
    one_mul, List.map_congr_left (g := fun k ↦ if (k = bit → z.testBit k) then 1 else 0),
    prod_map_ite_one]
  · congr 1
    apply propext
    constructor
    · intro h; exact h bit (by simp) rfl
    · intro h k _ hk; exact hk ▸ h
  · intro k hk
    simp only [Array.set!, Array.size_setIfInBounds, Array.size_replicate, List.mem_range] at hk
    have hk' : k ≤ bit := by omega
    by_cases h : k = bit
    · subst h; cases h' : z.testBit k <;> simp [factorEval, Array.getD, h', word_zero, word_one]
    · simp [factorEval, Array.getD, hk', Ne.symm h, h, word_one]

/-- `values[z mod 2^bits]`, `0` past `values`, for `bits = log2Ceil values.size`. -/
theorem structureEval_byLowBits {values : Array UInt64} (hv : values.size < 2 ^ 64) (z : Nat) :
    structureEval (Structure.byLowBits values) z =
      word (values.getD (z % 2 ^ log2Ceil values.size.toUInt64) 0) := by
  have hb : log2Ceil values.size.toUInt64 ≤ 64 := log2Ceil_le_64 _
  have hsz : values.size ≤ 2 ^ log2Ceil values.size.toUInt64 := by
    have := le_two_pow_log2Ceil values.size.toUInt64
    rwa [toNat_toUInt64 hv] at this
  generalize hbits : log2Ceil values.size.toUInt64 = bits at hb hsz
  unfold Structure.byLowBits
  rw [hbits]
  suffices h : ∀ v, IsSeparableStructure ((List.range v).foldl (fun out v ↦
        let val := values[v]!
        if val != 0 then out.add ((Structure.pattern v.toUInt64 bits).scaled val) else out)
        Structure.empty) ∧
      structureEval ((List.range v).foldl (fun out v ↦
        let val := values[v]!
        if val != 0 then out.add ((Structure.pattern v.toUInt64 bits).scaled val) else out)
        Structure.empty) z =
      ((List.range v).map fun u ↦ word values[u]! *
        if z % 2 ^ bits = u.toUInt64.toNat % 2 ^ bits then 1 else 0).sum by
    rw [(h values.size).2, List.map_congr_left (g := fun u ↦ word values[u]! *
      if z % 2 ^ bits = u then 1 else 0), sum_range_mul_ite]
    · unfold Array.getD
      split
      · rename_i h; rw [getElem!_pos values _ h]; rfl
      · exact word_zero.symm
    · intro u hu
      have hu := List.mem_range.mp hu
      rw [toNat_toUInt64 (by omega), Nat.mod_eq_of_lt (show u < 2 ^ bits by omega)]
  intro v
  induction v with
  | zero => exact ⟨trivial, rfl⟩
  | succ v ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append,
      List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    dsimp only
    split
    · rename_i hval
      refine ⟨isSeparable_add _ _, ?_⟩
      rw [structureEval_add ih.1 (isSeparable_scaled _ _), ih.2,
        structureEval_scaled (by trivial), structureEval_pattern hb]
    · rename_i hval
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hval
      refine ⟨ih.1, ?_⟩
      rw [ih.2, hval, word_zero, zero_mul, add_zero]

/-- `values[z mod values.size]` when `values.size` is a power of two. -/
theorem structureEval_byLowBits_of_size {values : Array UInt64} {bits : Nat} (hb : bits < 64)
    (hv : values.size = 2 ^ bits) (z : Nat) :
    structureEval (Structure.byLowBits values) z = word (values.getD (z % values.size) 0) := by
  have hlt : values.size < 2 ^ 64 := hv ▸ Nat.pow_lt_pow_right (by norm_num) hb
  rw [structureEval_byLowBits hlt, log2Ceil_eq_of_toNat (by rw [toNat_toUInt64 hlt, hv]), hv]

/-- The indicator of `z < n` on the rows `z < 2^bits`. -/
theorem structureEval_lessThan {n : UInt64} {bits z : Nat} (hb : bits < 64)
    (hn : n.toNat ≤ 2 ^ bits) (hz : z < 2 ^ bits) :
    structureEval (Structure.lessThan n bits) z = if z < n.toNat then 1 else 0 := by
  have h1 : ((1 : UInt64) <<< bits.toUInt64).toNat = 2 ^ bits := by
    rw [UInt64.toNat_shiftLeft, toNat_toUInt64 (by omega), Nat.mod_eq_of_lt hb, UInt64.toNat_one,
      Nat.one_shiftLeft, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hb)]
  unfold Structure.lessThan
  split
  · rename_i h
    simp only [beq_iff_eq] at h
    have : n.toNat = 2 ^ bits := by rw [h, h1]
    rw [structureEval_constant, word_one, this]
    simp [hz]
  · rename_i h
    have hlt : n.toNat < 2 ^ bits := by
      refine lt_of_le_of_ne hn fun e ↦ h ?_
      simp only [beq_iff_eq]
      exact UInt64.toNat_inj.mp (e.trans h1.symm)
    rw [structureEval_separable, List.toList_toArray, sum_filterMap_ite,
      List.map_congr_left (g := fun k ↦ if (n.toNat.testBit k = true ∧ ∀ j ∈ List.range bits,
        (j = k → z.testBit j = false) ∧ (k < j → z.testBit j = n.toNat.testBit j)) then 1 else 0),
      sum_map_ite_one_unique _ _ List.nodup_range]
    · exact if_congr (lt_iff_exists_bit hz hlt).symm rfl rfl
    · rintro a ha b hb ⟨hna, hPa⟩ ⟨hnb, hPb⟩
      by_contra hab
      rcases Nat.lt_or_gt_of_ne hab with h | h
      · have := (hPa b hb).2 h
        rw [(hPb b hb).1 rfl, hnb] at this
        exact Bool.false_ne_true this
      · have := (hPb a ha).2 h
        rw [(hPa a ha).1 rfl, hna] at this
        exact Bool.false_ne_true this
    · intro k hk
      have hk := List.mem_range.mp hk
      rw [shiftRight_and_one (by omega)]
      rw [separableEval_eq, word_one, one_mul, factorsEval_range_map,
        List.map_congr_left (g := fun j ↦ if ((j = k → z.testBit j = false) ∧
          (k < j → z.testBit j = n.toNat.testBit j)) then 1 else 0), prod_map_ite_one]
      · cases n.toNat.testBit k <;> simp
      · intro j hj
        have hj := List.mem_range.mp hj
        simp only [factorEval]
        rcases Nat.lt_trichotomy j k with hjk | hjk | hjk
        · simp [hjk, Nat.ne_of_lt hjk, Nat.not_lt.mpr hjk.le, word_one]
        · subst hjk; cases z.testBit j <;> simp [word_zero, word_one]
        · rw [shiftRight_and_one (by omega)]
          cases h1 : z.testBit j <;> cases h2 : n.toNat.testBit j <;>
            simp [hjk, Nat.ne_of_gt hjk, Nat.not_lt.mpr hjk.le, word_zero, word_one]

/-- The indicator of the rows other than row `0`, on the rows `z < 2^bits`. -/
theorem structureEval_notFirst {bits z : Nat} (hb : bits ≤ 64) (hz : z < 2 ^ bits) :
    structureEval (Structure.notFirst bits) z = if z = 0 then 0 else 1 := by
  rw [Structure.notFirst, structureEval_add (isSeparable_constant _) (isSeparable_pattern _ _), structureEval_constant,
    structureEval_pattern hb, word_one, Nat.mod_eq_of_lt hz]
  by_cases h : z = 0
  · simp [h, CharTwo.add_self_eq_zero]
  · simp [h]

/-- The indicator of the padding rows `rows ≤ z < 2^bits`. -/
theorem structureEval_paddingIndicator {rows : UInt64} {bits z : Nat} (hb : bits < 64)
    (hn : rows.toNat ≤ 2 ^ bits) (hz : z < 2 ^ bits) :
    structureEval (Structure.paddingIndicator rows bits) z = if z < rows.toNat then 0 else 1 := by
  rw [Structure.paddingIndicator, structureEval_add (isSeparable_constant _) (isSeparable_lessThan _ _),
    structureEval_constant, structureEval_lessThan hb hn hz, word_one]
  by_cases h : z < rows.toNat
  · simp [h, CharTwo.add_self_eq_zero]
  · simp [h]

end LeanCircuitFormal

end
