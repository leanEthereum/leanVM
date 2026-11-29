module

public import LeanVM.Ram.SimPrim.Basic

/-!
# A primitive's own code: numbers, comparisons, an array's size and entry

The operations on numbers are one RAM operation (`body_bin`), three for `or` and `%`, a comparison
then the tag record's address for `=` and `<`; `arraySize` reads the record's first cell,
`arrayGet` the entry after a bounds check, else the default.
-/

namespace LeanVM.Ram

open LeanVM.Cost (MachineValue MachineProgram Term PrimitiveOperation limbs_mono one_le_limbs)
open LeanVM.Machine (Instruction Program State Op limbs)

@[expose] public section

/-! ## Bits -/

theorem limbs_xor_le (x y : ℕ) : limbs (x ^^^ y) ≤ max (limbs x) (limbs y) := by
  have hL : 1 ≤ max (limbs x) (limbs y) := Nat.le_trans (one_le_limbs x) (Nat.le_max_left _ _)
  refine (LeanVM.Cost.limbs_le_iff hL).2 (Nat.xor_lt_two_pow ?_ ?_)
  · exact Nat.lt_of_lt_of_le (LeanVM.Cost.lt_two_pow_limbs x)
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.le_max_left _ _)))
  · exact Nat.lt_of_lt_of_le (LeanVM.Cost.lt_two_pow_limbs y)
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.le_max_right _ _)))

theorem xor_eq_zero_iff {x y : ℕ} : x ^^^ y = 0 ↔ x = y := by
  refine ⟨fun h ↦ Nat.eq_of_testBit_eq fun i ↦ ?_, fun h ↦ h ▸ Nat.xor_self x⟩
  have := congrArg (Nat.testBit · i) h
  simp only [Nat.testBit_xor, Nat.zero_testBit] at this
  revert this; cases x.testBit i <;> cases y.testBit i <;> simp

theorem or_eq_xor_xor_and (x y : ℕ) : x ||| y = (x ^^^ y) ^^^ (x &&& y) :=
  Nat.eq_of_testBit_eq fun i ↦ by
    simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
    cases x.testBit i <;> cases y.testBit i <;> rfl

/-- The record of a constructor without fields. -/
theorem valRep_tag {L : Layout} {D : ℕ → Prop} {m : ℕ → ℕ} {k w : ℕ} (hs : StaticOK L D m)
    (hk : k < L.tagCount) (hw : w = L.tagBase + k) : ValRep L D m w (.constructor k []) := by
  subst hw; exact .ctor (hs.2.1 k hk).1 (hs.2.1 k hk).2 (.nil _)

section Scalar

variable {Q : Program} {L : Layout} {Hmax a : ℕ} {D : ℕ → Prop} {s : State} {dest : Dest}

/-- One operation on the operands' numbers. -/
theorem body_bin {o : Op} {x y d : ℕ} (pre : BodyPre L Hmax a D s dest)
    (hc : CodeAt Q s.pc (binI L o dest)) (hA : s.m rA = x) (hB : s.m rB = y)
    (hd : o.price x y ≤ d) (hd1 : 1 ≤ d) :
    BodyPost Q L Hmax a D s dest (.nat (o.eval x y)) d (s.pc + 3) := by
  have ha1 := pre.one_le_a
  refine finish_regs (c := d) pre (by decide) ?_ hc.right
    (le_priceFactor hd1 (by unfold reserve; omega))
  rstep hc 0 d [hA, hB]
  refine RunsTo.stop ⟨by simp, fun x hx ↦ by step_simp [], ?_⟩
  step_simp [hA, hB]
  exact .nat _

/-- An array's entry, or the default out of bounds. -/
theorem body_get {xs : Array MachineValue} {i : ℕ} {dv : MachineValue}
    (pre : BodyPre L Hmax a D s dest) (hc : CodeAt Q s.pc (primBodyI L .arrayGet s.pc dest))
    (hA : ValRep L D s.m (s.m rA) (.array xs)) (hB : s.m rB = i)
    (hG : ValRep L D s.m (s.m rG) dv) :
    BodyPost Q L Hmax a D s dest (xs.getD i dv) 1 (s.pc + 13) := by
  have ha1 := pre.one_le_a
  have hH := pre.hp_le
  have ha := pre.ha
  have hheap := pre.heap_le
  have hrh := pre.regHeap
  obtain ⟨p, hp⟩ : ∃ p, s.m rA = p := ⟨_, rfl⟩
  rw [hp] at hA
  have hlt := hA.array_lt fun x hx ↦ Nat.lt_of_not_le fun h ↦ pre.inv.fresh x h hx
  obtain ⟨hDp, hsz, hf⟩ := hA.array_inv
  have hp16 := pre.inv.noReg p hDp
  have h1 := pre.inv.one
  refine finish_regs (c := 5 * a + 6) (R := rV) pre (by decide) ?_ (hc.drop 11)
    (le_priceFactor (Nat.le_refl _) (by unfold reserve; omega))
  rstep hc 0 a [hp, hsz]
  rstep hc 1 a [hp, hsz, hB]
  rstep hc 2 1 []
  by_cases hi : i < xs.size
  · rstep hc 3 1 [hp, hsz, hB, hi]
    rstep hc 8 a [hp, hsz, hB, hi]
    rstep hc 9 a [hp, hsz, hB, hi, h1]
    rstep hc 10 a [hp, hsz, hB, hi, h1]
    refine RunsTo.stop ⟨by simp, fun x hx ↦ by step_simp [], ?_⟩
    step_simp [hp, hB, h1]
    have := (hf.get (i := i) (v := xs[i]) (by simp [hi])).2
    rw [show p + i + 1 = p + 1 + i by omega]
    simpa [Array.getD, hi] using this
  · rstep hc 3 1 [hp, hsz, hB, hi]
    rstep hc 4 1 []
    rstep hc 5 a []
    rstep hc 6 1 []
    rstep hc 7 1 [h1]
    refine RunsTo.stop ⟨by simp, fun x hx ↦ by step_simp [], ?_⟩
    step_simp []
    simpa [Array.getD, hi] using hG

/-- `or`: `(x xor y) xor (x and y)`. -/
theorem body_or {x y : ℕ} (pre : BodyPre L Hmax a D s dest)
    (hc : CodeAt Q s.pc (primBodyI L .bitwiseOr s.pc dest)) (hA : s.m rA = x) (hB : s.m rB = y) :
    BodyPost Q L Hmax a D s dest (.nat (x ||| y)) (max (limbs (x ||| y)) (max (limbs x) (limbs y)))
      (s.pc + 5) := by
  have ha1 := pre.one_le_a
  set d := max (limbs (x ||| y)) (max (limbs x) (limbs y))
  have hd1 : 1 ≤ d := (one_le_limbs _).trans (Nat.le_max_left _ _)
  have hx := limbs_xor_le x y
  have hn : limbs (x &&& y) ≤ limbs x := limbs_mono Nat.and_le_left
  have p1 : Op.price .xor x y ≤ d := by simp only [Op.price, Op.eval]; omega
  have p2 : Op.price .and x y ≤ d := by simp only [Op.price, Op.eval]; omega
  have p3 : Op.price .xor (x ^^^ y) (x &&& y) ≤ d := by
    have := limbs_xor_le (x ^^^ y) (x &&& y)
    simp only [Op.price, Op.eval]; omega
  refine finish_regs (c := 3 * d) (R := rV) pre (by decide) ?_ (hc.drop 3)
    (le_priceFactor hd1 (by unfold reserve; omega))
  rstep hc 0 d [hA, hB]
  rstep hc 1 d [hA, hB]
  rstep hc 2 d [hA, hB]
  refine RunsTo.stop ⟨by simp, fun x hx ↦ by step_simp [], ?_⟩
  step_simp [hA, hB]
  rw [or_eq_xor_xor_and]; exact .nat _

/-- `%`: `x - y·(x / y)`. -/
theorem body_mod {x y : ℕ} (pre : BodyPre L Hmax a D s dest)
    (hc : CodeAt Q s.pc (primBodyI L .modulo s.pc dest)) (hA : s.m rA = x) (hB : s.m rB = y) :
    BodyPost Q L Hmax a D s dest (.nat (x % y)) (max (limbs (x % y)) (limbs x * limbs y))
      (s.pc + 5) := by
  have ha1 := pre.one_le_a
  set d := max (limbs (x % y)) (limbs x * limbs y)
  have hxy : limbs x ≤ limbs x * limbs y := Nat.le_mul_of_pos_right _ (one_le_limbs y)
  have hd1 : 1 ≤ d := (one_le_limbs _).trans (Nat.le_max_left _ _)
  have hdiv : limbs (x / y) ≤ limbs x := limbs_mono (Nat.div_le_self x y)
  have hmul : limbs (y * (x / y)) ≤ limbs x := limbs_mono (Nat.mul_div_le x y)
  have hsub : limbs (x - y * (x / y)) ≤ limbs x := limbs_mono (Nat.sub_le _ _)
  have hyx : limbs y * limbs (x / y) ≤ limbs x * limbs y := by
    rw [Nat.mul_comm (limbs x)]; exact Nat.mul_le_mul_left _ hdiv
  have p1 : Op.price .div x y ≤ d := by simp only [Op.price, Op.eval]; omega
  have p2 : Op.price .mul y (x / y) ≤ d := by simp only [Op.price, Op.eval]; omega
  have p3 : Op.price .sub x (y * (x / y)) ≤ d := by simp only [Op.price, Op.eval]; omega
  refine finish_regs (c := 3 * d) (R := rV) pre (by decide) ?_ (hc.drop 3)
    (le_priceFactor hd1 (by unfold reserve; omega))
  rstep hc 0 d [hA, hB]
  rstep hc 1 d [hA, hB]
  rstep hc 2 d [hA, hB]
  refine RunsTo.stop ⟨by simp, fun x hx ↦ by step_simp [], ?_⟩
  step_simp [hA, hB]
  rw [← Nat.mod_eq_sub_mul_div]; exact .nat _

/-- `=`: `x xor y < 1`, then the tag record's address. -/
theorem body_equal {x y : ℕ} (pre : BodyPre L Hmax a D s dest)
    (hc : CodeAt Q s.pc (primBodyI L .equal s.pc dest)) (hA : s.m rA = x) (hB : s.m rB = y) :
    BodyPost Q L Hmax a D s dest (.ofBool (decide (x = y))) (max (limbs x) (limbs y))
      (s.pc + 6) := by
  have ha1 := pre.one_le_a
  have ha := pre.ha
  have hH := pre.hp_le
  have hheap := pre.heap_le
  have htag := pre.tagEnd
  have htags := pre.tags
  set d := max (limbs x) (limbs y)
  have hd1 : 1 ≤ d := (one_le_limbs _).trans (Nat.le_max_left _ _)
  have hx := limbs_xor_le x y
  have p1 : Op.price .xor x y ≤ d := by simp only [Op.price, Op.eval]; omega
  have p2 : Op.price .lessThan (x ^^^ y) 1 ≤ d := by
    simp only [Op.price]; have := Nat.min_le_left (limbs (x ^^^ y)) (limbs 1); omega
  have h1 := pre.inv.one
  refine finish_regs (c := 2 * d + a + 1) (R := rV) pre (by decide) ?_ (hc.drop 4)
    (le_priceFactor hd1 (by unfold reserve; omega))
  rstep hc 0 d [hA, hB]
  rstep hc 1 d [hA, hB, h1]
  rstep hc 2 1 []
  by_cases hxy : x = y
  · have h0 : x ^^^ y < 1 := by rw [xor_eq_zero_iff.2 hxy]; exact Nat.one_pos
    rstep hc 3 a [hA, hB, h1, h0]
    refine RunsTo.stop ⟨by simp, fun x hx ↦ by step_simp [], ?_⟩
    step_simp [hA, hB, h1, h0]
    rw [show MachineValue.ofBool (decide (x = y)) = .constructor 1 [] by
      simp [MachineValue.ofBool, hxy]]
    exact valRep_tag pre.inv.static (by omega) (by omega)
  · have h0 : ¬ x ^^^ y < 1 := fun h ↦ hxy (xor_eq_zero_iff.1 (by omega))
    rstep hc 3 a [hA, hB, h1, h0]
    refine RunsTo.stop ⟨by simp, fun x hx ↦ by step_simp [], ?_⟩
    step_simp [hA, hB, h1, h0]
    rw [show MachineValue.ofBool (decide (x = y)) = .constructor 0 [] by
      simp [MachineValue.ofBool, hxy]]
    exact valRep_tag pre.inv.static (by omega) (by omega)

/-- `<`: the comparison, then the tag record's address. -/
theorem body_lt {x y : ℕ} (pre : BodyPre L Hmax a D s dest)
    (hc : CodeAt Q s.pc (primBodyI L .lessThan s.pc dest)) (hA : s.m rA = x) (hB : s.m rB = y) :
    BodyPost Q L Hmax a D s dest (.ofBool (decide (x < y))) (max (limbs x) (limbs y))
      (s.pc + 5) := by
  have ha1 := pre.one_le_a
  have ha := pre.ha
  have hH := pre.hp_le
  have hheap := pre.heap_le
  have htag := pre.tagEnd
  have htags := pre.tags
  set d := max (limbs x) (limbs y)
  have hd1 : 1 ≤ d := (one_le_limbs _).trans (Nat.le_max_left _ _)
  have p1 : Op.price .lessThan x y ≤ d := by
    simp only [Op.price]; have := Nat.min_le_left (limbs x) (limbs y); omega
  refine finish_regs (c := d + a + 1) (R := rV) pre (by decide) ?_ (hc.drop 3)
    (le_priceFactor hd1 (by unfold reserve; omega))
  rstep hc 0 d [hA, hB]
  rstep hc 1 1 []
  by_cases hxy : x < y
  · rstep hc 2 a [hA, hB, hxy]
    refine RunsTo.stop ⟨by simp, fun x hx ↦ by step_simp [], ?_⟩
    step_simp [hA, hB, hxy]
    rw [show MachineValue.ofBool (decide True) = .constructor 1 [] from rfl]
    exact valRep_tag pre.inv.static (by omega) (by omega)
  · rstep hc 2 a [hA, hB, hxy]
    refine RunsTo.stop ⟨by simp, fun x hx ↦ by step_simp [], ?_⟩
    step_simp [hA, hB, hxy]
    rw [show MachineValue.ofBool (decide False) = .constructor 0 [] from rfl]
    exact valRep_tag pre.inv.static (by omega) (by omega)

/-- An array's size: its record's first cell. -/
theorem body_size {xs : Array MachineValue} (pre : BodyPre L Hmax a D s dest)
    (hc : CodeAt Q s.pc (primBodyI L .arraySize s.pc dest))
    (hA : ValRep L D s.m (s.m rA) (.array xs)) :
    BodyPost Q L Hmax a D s dest (.nat xs.size) 1 (s.pc + 3) := by
  have ha1 := pre.one_le_a
  have ha := pre.ha
  have hH := pre.hp_le
  obtain ⟨p, hp⟩ : ∃ p, s.m rA = p := ⟨_, rfl⟩
  rw [hp] at hA
  have hlt := hA.array_lt fun x hx ↦ Nat.lt_of_not_le fun h ↦ pre.inv.fresh x h hx
  obtain ⟨-, hsz, -⟩ := hA.array_inv
  refine finish_regs (c := a) (R := rV) pre (by decide) ?_ (hc.drop 1)
    (le_priceFactor (Nat.le_refl _) (by unfold reserve; omega))
  rstep hc 0 a [hp, hsz]
  refine RunsTo.stop ⟨by simp, fun x hx ↦ by step_simp [], ?_⟩
  step_simp [hp, hsz]
  exact .nat _

end Scalar

end

end LeanVM.Ram
