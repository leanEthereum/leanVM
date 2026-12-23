module

public import LeanVM.Ram.Rules.Prim
import LeanVM.Ram.Code.Data

/-!
# Core rules: the scalar primitives

`RunsS.op`: both operands fetched, the operation's code (`primBodyI`), the result put, at
`Price.op o a b`. One RAM operation for `and`, `xor`, the shifts, `+`, `−`, `·`, `/` and the
carry-less product, three for `or` and `%`; a comparison then the tag record's address for `=`
and `<`, at one limb each since the tag records are below `2^64` (`tagBase_lt`).
-/

namespace LeanVM.Ram

open LeanVM.Ram.Lang (MachineValue MachineProgram Term PrimitiveOperation)
open LeanVM.CostMachine (Instruction Program State Op limbs)

@[expose] public section

/-- The tag records are below `2^64`, as all static data. -/
theorem tagBase_lt {P : MachineProgram} (hP : RamSupported P = true) :
    (layoutOf P).tagBase + 1 < 2 ^ 64 := by
  have h₁ := heapBase_lt_compileLength P
  have h₂ := compileLength_lt hP
  have h₃ := two_le_tagCount (P := P)
  rw [layoutOf_heapBase, layoutOf_jtBase] at h₁
  omega

section Body

variable {Q : Program} {L : Layout} {Hmax a : ℕ} {D : ℕ → Prop} {s : State} {dest : Dest}

/-- One operation on the operands' numbers. -/
theorem BodyRuns.bin {o : Op} {x y : ℕ} (pre : BodyPre L Hmax a D s dest)
    (hc : CodeAt Q s.pc (binI L o dest)) (hA : s.m rA = x) (hB : s.m rB = y) :
    BodyRuns Q L Hmax D s dest (.nat (o.eval x y)) 0 (o.price x y + 2 * a) (s.pc + 3) := by
  refine BodyRuns.regs pre (by native_decide) ?_ hc.right
  code_norm hc
  rstep hc 0 (o.price x y) [hA, hB]
  refine RunsTo.stop ⟨by simp, fun x hx ↦ by step_simp [], ?_⟩
  step_simp [hA, hB]
  exact .nat _

/-- `or`: `(x xor y) xor (x and y)`. -/
theorem BodyRuns.or {x y : ℕ} (pre : BodyPre L Hmax a D s dest)
    (hc : CodeAt Q s.pc (primBodyI L .bitwiseOr s.pc dest)) (hA : s.m rA = x) (hB : s.m rB = y) :
    BodyRuns Q L Hmax D s dest (.nat (x ||| y)) 0
      (Op.price .xor x y + Op.price .and x y + Op.price .xor (x ^^^ y) (x &&& y) + 2 * a)
      (s.pc + 5) := by
  refine BodyRuns.regs pre (by native_decide) ?_ (hc.drop 3)
  code_norm hc
  rstep hc 0 (Op.price .xor x y) [hA, hB]
  rstep hc 1 (Op.price .and x y) [hA, hB]
  rstep hc 2 (Op.price .xor (x ^^^ y) (x &&& y)) [hA, hB]
  refine RunsTo.stop ⟨by simp, fun x hx ↦ by step_simp [], ?_⟩
  step_simp [hA, hB]
  rw [or_eq_xor_xor_and]; exact .nat _

/-- `%`: `x - y·(x / y)`. -/
theorem BodyRuns.mod {x y : ℕ} (pre : BodyPre L Hmax a D s dest)
    (hc : CodeAt Q s.pc (primBodyI L .modulo s.pc dest)) (hA : s.m rA = x) (hB : s.m rB = y) :
    BodyRuns Q L Hmax D s dest (.nat (x % y)) 0
      (Op.price .div x y + Op.price .mul y (x / y) + Op.price .sub x (y * (x / y)) + 2 * a)
      (s.pc + 5) := by
  refine BodyRuns.regs pre (by native_decide) ?_ (hc.drop 3)
  code_norm hc
  rstep hc 0 (Op.price .div x y) [hA, hB]
  rstep hc 1 (Op.price .mul y (x / y)) [hA, hB]
  rstep hc 2 (Op.price .sub x (y * (x / y))) [hA, hB]
  refine RunsTo.stop ⟨by simp, fun x hx ↦ by step_simp [], ?_⟩
  step_simp [hA, hB]
  rw [← Nat.mod_eq_sub_mul_div]; exact .nat _

/-- `=`: `x xor y < 1`, then the tag record's address. -/
theorem BodyRuns.equal {x y : ℕ} (pre : BodyPre L Hmax a D s dest)
    (hc : CodeAt Q s.pc (primBodyI L .equal s.pc dest)) (hT : L.tagBase + 1 < 2 ^ 64)
    (hA : s.m rA = x) (hB : s.m rB = y) :
    BodyRuns Q L Hmax D s dest (.ofBool (decide (x = y))) 0 (Op.price .xor x y + 3 + 2 * a)
      (s.pc + 6) := by
  have htag := pre.tagEnd
  have htags := pre.tags
  have h1 := pre.inv.one
  have p1 : Op.price .lessThan (x ^^^ y) 1 ≤ 1 := by
    simp only [Op.price]
    rw [show limbs 1 = 1 from limbs_eq_one (by native_decide)]
    exact Nat.min_le_right _ _
  have p0 := price_add_one (x := 0) (y := L.tagBase) (by omega)
  have p1' := price_add_one (x := 1) (y := L.tagBase) (by omega)
  refine BodyRuns.regs pre (by native_decide) ?_ (hc.drop 4)
  code_norm hc
  rstep hc 0 (Op.price .xor x y) [hA, hB]
  rstep hc 1 1 [hA, hB, h1]
  rstep hc 2 1 []
  by_cases hxy : x = y
  · have h0 : x ^^^ y < 1 := by rw [xor_eq_zero_iff.2 hxy]; exact Nat.one_pos
    rstep hc 3 1 [hA, hB, h1, h0]
    refine RunsTo.stop ⟨by simp, fun x hx ↦ by step_simp [], ?_⟩
    step_simp [hA, hB, h1, h0]
    rw [show MachineValue.ofBool (decide (x = y)) = .constructor 1 [] by
      simp [MachineValue.ofBool, hxy]]
    exact valRep_tag pre.inv.static (by omega) (by omega)
  · have h0 : ¬ x ^^^ y < 1 := fun h ↦ hxy (xor_eq_zero_iff.1 (by omega))
    rstep hc 3 1 [hA, hB, h1, h0]
    refine RunsTo.stop ⟨by simp, fun x hx ↦ by step_simp [], ?_⟩
    step_simp [hA, hB, h1, h0]
    rw [show MachineValue.ofBool (decide (x = y)) = .constructor 0 [] by
      simp [MachineValue.ofBool, hxy]]
    exact valRep_tag pre.inv.static (by omega) (by omega)

/-- `<`: the comparison, then the tag record's address. -/
theorem BodyRuns.lt {x y : ℕ} (pre : BodyPre L Hmax a D s dest)
    (hc : CodeAt Q s.pc (primBodyI L .lessThan s.pc dest)) (hT : L.tagBase + 1 < 2 ^ 64)
    (hA : s.m rA = x) (hB : s.m rB = y) :
    BodyRuns Q L Hmax D s dest (.ofBool (decide (x < y))) 0 (Op.price .lessThan x y + 2 + 2 * a)
      (s.pc + 5) := by
  have htag := pre.tagEnd
  have htags := pre.tags
  have p0 := price_add_one (x := 0) (y := L.tagBase) (by omega)
  have p1 := price_add_one (x := 1) (y := L.tagBase) (by omega)
  refine BodyRuns.regs pre (by native_decide) ?_ (hc.drop 3)
  code_norm hc
  rstep hc 0 (Op.price .lessThan x y) [hA, hB]
  rstep hc 1 1 []
  by_cases hxy : x < y
  · rstep hc 2 1 [hA, hB, hxy]
    refine RunsTo.stop ⟨by simp, fun x hx ↦ by step_simp [], ?_⟩
    step_simp [hA, hB, hxy]
    rw [show MachineValue.ofBool (decide True) = .constructor 1 [] from rfl]
    exact valRep_tag pre.inv.static (by omega) (by omega)
  · rstep hc 2 1 [hA, hB, hxy]
    refine RunsTo.stop ⟨by simp, fun x hx ↦ by step_simp [], ?_⟩
    step_simp [hA, hB, hxy]
    rw [show MachineValue.ofBool (decide False) = .constructor 0 [] from rfl]
    exact valRep_tag pre.inv.static (by omega) (by omega)

/-- A scalar primitive's own code, at `Price.opBody` and the put. -/
theorem BodyRuns.scalar {o : PrimitiveOperation} {x y : ℕ} {v : MachineValue}
    (pre : BodyPre L Hmax a D s dest) (hc : CodeAt Q s.pc (primBodyI L o s.pc dest))
    (hT : L.tagBase + 1 < 2 ^ 64) (hA : s.m rA = x) (hB : s.m rB = y)
    (ho : scalarResult o x y = some v) :
    BodyRuns Q L Hmax D s dest v 0 (Price.opBody o x y + 2 * a) (s.pc + primBodyLen o) := by
  cases o <;> simp only [scalarResult, Option.some.injEq, reduceCtorEq] at ho <;> subst ho
  all_goals first
    | exact BodyRuns.bin pre hc hA hB
    | exact BodyRuns.or pre hc hA hB
    | exact BodyRuns.mod pre hc hA hB
    | exact BodyRuns.equal pre hc hT hA hB
    | exact BodyRuns.lt pre hc hT hA hB

end Body

variable {P : MachineProgram} {env : List MachineValue}

/-- A scalar primitive on the values of its two arguments. -/
theorem RunsS.op {d d' : Dict} {o : PrimitiveOperation} {ts : List Term} {a b : ℕ}
    {v : MachineValue} {c : ℕ} (hl : RunsListS P env d ts [.nat a, .nat b] d' c)
    (ho : scalarResult o a b = some v) :
    RunsS P env d (.primitive o ts) v d' (c + Price.op o a b) :=
  RunsS.prim hl (fun hP _ _ _ pre hc hargs _ ↦ BodyRuns.scalar pre hc (tagBase_lt hP)
    (hargs.nat (j := 0) (by native_decide) rfl) (hargs.nat (j := 1) (by native_decide) rfl) ho)
    (by simp only [Price.op, Price.fetch, Price.put, List.length_cons, List.length_nil]; omega)
    (by simp only [Price.op, Price.fetch, Price.put, A]; omega)

theorem Runs.op {o : PrimitiveOperation} {ts : List Term} {a b : ℕ} {v : MachineValue} {c : ℕ}
    (hl : RunsList P env ts [.nat a, .nat b] c) (ho : scalarResult o a b = some v) :
    Runs P env (.primitive o ts) v (c + Price.op o a b) := fun d ↦ RunsS.op (hl d) ho

end

end LeanVM.Ram
