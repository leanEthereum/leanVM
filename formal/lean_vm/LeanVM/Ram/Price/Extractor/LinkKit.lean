module

public import LeanVM.Ram.Price.Extractor.AsmKit
public import LeanVM.Ram.Extractor.CompiledDescent

/-!
# Compiled prices within the models: the kit

The links `f.price args ≤ fooM shape` (`Price/Extractor/Link*.lean`) bound a compiled function's
price (`ram_compile`'s `f.price`, by its recurrence `f.price_eq`) by its model
(`Price/Extractor/*.lean`), following the code. What they share:

* **numbers by their limbs**: a primitive on numbers below `2^64` costs at most `word`
  (`op_le_word`, a shift by its result: `op_shl_le_word`), below `2^128` at most `num`
  (`op_le_num`), on numbers of `k` limbs a few limb operations (`op_le_lin`, `op_eq_le`,
  `op_lt_le`, `op_mul_le`, `op_mul_le_limbs`);
* **the library's loops**, compiled once (`List.map`, `foldl`, `Array.ofFn`'s `ofFnFrom`, …): a
  loop of `n` rounds whose element costs at most `c` beyond its closure's captured values costs
  at most `loop n c` (`map_le`, `foldl_le`, …). The transforms' models read the sharper forms
  `Sharp.*`: an element within `c + room`, the loop's end `last` or `case + body`, not `stop`;
* **bits and powers**: `Nat.testBit` on words (`testBit_le`), `a ^ n` by squaring (`powSq_le`);
* **the tactics**: `bound_ops` bounds every primitive of the goal; `bound_by [l, …]` instantiates
  bounds at every call site; `kit_omega [h, …]` is `omega` with the constructs' values at
  `A = 3` (`kit_atoms`, and a file's own `h`); `price_omega` unfolds them to numerals first;
  `link_norm` also unfolds the models' loops, and `link_omega` generalizes the closed terms
  `omega` would evaluate.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price LeanVM.Ram.Auto
open LeanVM.Ram.Lang (PrimitiveOperation)
open LeanVM.CostMachine (Op limbs)

@[expose] public section

/-! ## Numbers by their limbs -/

theorem one_le_limbs (x : ℕ) : 1 ≤ limbs x := Nat.le_add_left _ _

theorem lt_limbs (x : ℕ) : x < 2 ^ (64 * limbs x) :=
  (LeanVM.Ram.Lang.limbs_le_iff (one_le_limbs x)).1 le_rfl

theorem limbs_le_succ (x : ℕ) : limbs x ≤ x + 1 :=
  limbs_le (by omega) (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega)
    (by omega)))

theorem lt_pow {x a b : ℕ} (h : x < 2 ^ a) (hab : a ≤ b) : x < 2 ^ b :=
  lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) hab)

theorem lt_pow_of_le {x a b : ℕ} (h : x ≤ 2 ^ a) (hab : a < b) : x < 2 ^ b :=
  lt_of_le_of_lt h (Nat.pow_lt_pow_right (by omega) hab)

theorem le_shiftLeft (a b : ℕ) : a ≤ a <<< b := by
  rw [Nat.shiftLeft_eq]
  exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos b)

theorem shl_lt {k a s b : ℕ} (hk : k < 2 ^ a) (h : a + s ≤ b) : k <<< s < 2 ^ b := by
  rw [Nat.shiftLeft_eq]
  calc k * 2 ^ s < 2 ^ a * 2 ^ s := Nat.mul_lt_mul_of_pos_right hk (Nat.two_pow_pos s)
    _ = 2 ^ (a + s) := (pow_add _ _ _).symm
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) h

theorem shr_lt {x a s : ℕ} (h : x < 2 ^ (a + s)) : x >>> s < 2 ^ a := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_of_lt_mul (by rwa [← Nat.pow_add, Nat.add_comm])

theorem xor_lt_pow {x y n : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n) : x ^^^ y < 2 ^ n :=
  Nat.xor_lt_two_pow hx hy

/-! ## Primitives -/

theorem op_le_word {o : PrimitiveOperation} {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (ho : o ≠ .shiftLeft := by decide) : op o a b ≤ word :=
  Price.op_le_word (opBody_le_word ha hb ho)

/-- A shift whose operands and result fit a word. -/
theorem op_shl_le_word {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hr : a <<< b < 2 ^ 64) :
    op .shiftLeft a b ≤ word := by
  simp only [op, opBody, Op.price, Op.eval, limbs_eq_one ha, limbs_eq_one hb, limbs_eq_one hr,
    word]
  omega

/-- A shift whose result fits a word. -/
theorem op_shiftLeft_le_word {a b : ℕ} (h : a <<< b < 2 ^ 64) (hb : b < 2 ^ 64) :
    op .shiftLeft a b ≤ word :=
  op_shl_le_word (lt_of_le_of_lt (le_shiftLeft a b) h) hb h

/-- `2 ^ k` as a shift, `k < 64`. -/
theorem op_shl_one_le_word {k : ℕ} (hk : k < 64) : op .shiftLeft 1 k ≤ word :=
  op_shl_le_word (by omega) (by omega)
    (by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by omega) hk)

/-- A comparison with a number below `2^64`. -/
theorem op_lt_le_word {a b : ℕ} (hb : b < 2 ^ 64) : op .lessThan a b ≤ word := by
  have : limbs b = 1 := limbs_eq_one hb
  simp only [op, opBody, Op.price, word]
  omega

/-- A comparison of a number below `2^64`. -/
theorem op_lt_le_word_left {a b : ℕ} (ha : a < 2 ^ 64) : op .lessThan a b ≤ word := by
  have : limbs a = 1 := limbs_eq_one ha
  simp only [op, opBody, Op.price, word]
  omega

/-- `x = 0`: one limb compared. -/
theorem op_eq0_le_word {a : ℕ} (ha : a < 2 ^ 64) : op .equal a 0 ≤ word :=
  op_le_word ha (by decide)

/-- A primitive on numbers below `2^128` with such results, but `%`: at most six limb
operations. -/
theorem op_le_num {o : PrimitiveOperation} {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128)
    (hr : ∀ p : Op, p.eval a b < 2 ^ 128) (hor : (a ^^^ b) ^^^ (a &&& b) < 2 ^ 128)
    (ho : o ≠ .modulo := by decide) : op o a b ≤ num := by
  have h2 {x y : ℕ} (hx : x < 2 ^ 128) (hy : y < 2 ^ 128) (p : Op) (hp : p.eval x y < 2 ^ 128) :
      p.price x y ≤ 4 ∧ (p ≠ .mul → p ≠ .div → p ≠ .carrylessMultiply → p.price x y ≤ 2) := by
    have := limbs_le_two hx
    have := limbs_le_two hy
    have := limbs_le_two hp
    refine ⟨opPrice_le_four hx hy hp, fun h1 h2 h3 ↦ ?_⟩
    cases p <;> simp only [Op.price] at * <;> first | omega | exact absurd rfl ‹_›
  have hx : a ^^^ b < 2 ^ 128 := hr .xor
  have hn : a &&& b < 2 ^ 128 := hr .and
  unfold op num
  cases o <;> simp only [opBody]
  all_goals first
    | omega
    | exact absurd rfl ho
    | (have := (h2 ha hb .add (hr _)).2 nofun nofun nofun; omega)
    | (have := (h2 ha hb .sub (hr _)).2 nofun nofun nofun; omega)
    | (have := (h2 ha hb .and (hr _)).2 nofun nofun nofun; omega)
    | (have := (h2 ha hb .xor (hr _)).2 nofun nofun nofun; omega)
    | (have := (h2 ha hb .shiftLeft (hr _)).2 nofun nofun nofun; omega)
    | (have := (h2 ha hb .shiftRight (hr _)).2 nofun nofun nofun; omega)
    | (have := (h2 ha hb .lessThan (hr _)).2 nofun nofun nofun; omega)
    | (have := (h2 ha hb .mul (hr _)).1; omega)
    | (have := (h2 ha hb .div (hr _)).1; omega)
    | (have := (h2 ha hb .carrylessMultiply (hr _)).1; omega)
    | (have := (h2 ha hb .xor (hr _)).2 nofun nofun nofun
       have := (h2 ha hb .and (hr _)).2 nofun nofun nofun
       have := (h2 hx hn .xor hor).2 nofun nofun nofun
       omega)

/-- `+`, `-`, `&&&`, `^^^` and the shifts on numbers below `2^(64·k)`, with such a result: at
most `k` limb operations. -/
theorem op_le_lin {o : PrimitiveOperation} {a b k : ℕ} (hk : 1 ≤ k) (ha : a < 2 ^ (64 * k))
    (hb : b < 2 ^ (64 * k))
    (ho : o = .add ∧ a + b < 2 ^ (64 * k) ∨ o = .shiftLeft ∧ a <<< b < 2 ^ (64 * k) ∨
      o = .truncatedSubtract ∨ o = .bitwiseAnd ∨ o = .bitwiseXor ∨ o = .shiftRight) :
    op o a b ≤ 2 * fetch + k + put := by
  have := limbs_le hk ha
  have := limbs_le hk hb
  rcases ho with ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl | rfl | rfl | rfl
  · have := limbs_le hk h
    simp only [op, opBody, Op.price, Op.eval]; omega
  · have := limbs_le hk h
    simp only [op, opBody, Op.price, Op.eval]; omega
  · have := limbs_le hk (lt_of_le_of_lt (Nat.sub_le a b) ha)
    simp only [op, opBody, Op.price, Op.eval]; omega
  · have := limbs_le hk (lt_of_le_of_lt (Nat.and_le_left (m := b)) ha)
    simp only [op, opBody, Op.price, Op.eval]; omega
  · have := limbs_le hk (Nat.xor_lt_two_pow ha hb)
    simp only [op, opBody, Op.price, Op.eval]; omega
  · have := limbs_le hk (lt_of_le_of_lt (Nat.shiftRight_le a b) ha)
    simp only [op, opBody, Op.price, Op.eval]; omega

/-- `a = b` on numbers below `2^(64·k)`: their `xor`, three more. -/
theorem op_eq_le {a b k : ℕ} (hk : 1 ≤ k) (ha : a < 2 ^ (64 * k)) (hb : b < 2 ^ (64 * k)) :
    op .equal a b ≤ 2 * fetch + (k + 3) + put := by
  have := limbs_le hk ha
  have := limbs_le hk hb
  have := limbs_le hk (Nat.xor_lt_two_pow ha hb)
  simp only [op, opBody, Op.price, Op.eval]; omega

/-- `a < b`, one of them below `2^(64·k)`. -/
theorem op_lt_le {a b k : ℕ} (hk : 1 ≤ k) (h : a < 2 ^ (64 * k) ∨ b < 2 ^ (64 * k)) :
    op .lessThan a b ≤ 2 * fetch + (k + 2) + put := by
  rcases h with h | h <;> have := limbs_le hk h <;> simp only [op, opBody, Op.price] <;> omega

/-- A product by a word, below `2^(64·k)`. -/
theorem op_mul_le {a b k : ℕ} (hk : 1 ≤ k) (ha : a < 2 ^ 64) (hb : b < 2 ^ (64 * k))
    (hr : a * b < 2 ^ (64 * k)) : op .multiply a b ≤ 2 * fetch + k + put := by
  have h1 : limbs a ≤ 1 := limbs_le le_rfl ha
  have h2 := limbs_le hk hb
  have := limbs_le hk hr
  have : limbs a * limbs b ≤ 1 * k := Nat.mul_le_mul h1 h2
  simp only [op, opBody, Op.price, Op.eval]; omega

/-- A product: its operands' limbs' product or its result's. -/
theorem op_mul_le_limbs {a b ka kb kr : ℕ} (ha : limbs a ≤ ka) (hb : limbs b ≤ kb)
    (hr : limbs (a * b) ≤ kr) : op .multiply a b ≤ 2 * fetch + max kr (ka * kb) + put := by
  have := Nat.mul_le_mul ha hb
  simp only [op, opBody, Op.price, Op.eval]; omega

/-! ## The constructs' values -/

/-- An element's slack in the sharp loops (`Sharp.*`): the closure's captured values, a cell's
fields, two more arguments. -/
def room : ℕ := capture cap + fields 2 + 8 * A

/-- The last round of a sharp loop: the test, the dispatch, the body. -/
def last : ℕ := word + case + body

/-- The constructs' values at `A = 3` a loop's round reads, as `omega` reads them (`kit_omega`);
a file adds its own (`kit_omega [h]`). -/
theorem kit_atoms : apply 1 = 63 ∧ apply 2 = 75 ∧ call 1 = 33 ∧ call 2 = 45 ∧ call 3 = 57 ∧
    ctor 1 = 25 ∧ ctor 2 = 37 ∧ fields 1 = 12 ∧ fields 2 = 24 ∧ case = 29 ∧ body = 25 ∧
    letIn = 12 ∧ word = 22 ∧ capture cap = 136 ∧ step = 439 ∧ stop = 249 ∧ room = 184 := by
  and_intros <;> rfl

theorem loop_succ (n c : ℕ) : loop (n + 1) c = loop n c + (c + step) := by
  unfold loop; rw [Nat.succ_mul]; omega

end

end LeanVM.Ram.Price.Ext

/-! ## Tactics -/

/-- `kit_omega [h, …]`: `omega` with the constructs' values at `A = 3` (`kit_atoms`) and the
equations `h, …` (conjunctions), each equation only where the goal or a hypothesis reads its left
side. -/
syntax "kit_omega" (" [" term,* "]")? : tactic

open Lean Meta in
/-- The conjuncts of `p : t`, with their statements. -/
meta partial def LeanVM.Ram.Price.Ext.conjuncts (p t : Expr) (acc : Array (Expr × Expr)) :
    MetaM (Array (Expr × Expr)) := do
  if t.isAppOfArity ``And 2 then
    conjuncts (← mkAppM ``And.right #[p]) (t.getArg! 1)
      (← conjuncts (← mkAppM ``And.left #[p]) (t.getArg! 0) acc)
  else return acc.push (p, t)

open Lean Meta Elab Tactic in
/-- `kit_omega`'s run on the facts `hs`. -/
meta def LeanVM.Ram.Price.Ext.kitOmega (hs : Array Term) : TacticM Unit := withMainContext do
  let mut facts := #[]
  for h in #[← `(LeanVM.Ram.Price.Ext.kit_atoms)] ++ hs do
    let e ← instantiateMVars (← Term.elabTerm h none)
    facts ← conjuncts e (← instantiateMVars (← inferType e)) facts
  let heads := facts.filterMap fun (_, t) ↦ t.eq?.bind fun (_, lhs, _) ↦ lhs.getAppFn.constName?
  -- the terms an equation may name: `ring_nf` may have rewritten their numerals' instances
  let terms ← IO.mkRef (#[] : Array Expr)
  let mut read := #[← getMainTarget]
  for d in ← getLCtx do
    unless d.isImplementationDetail do read := read.push d.type
  for r in read do
    (← instantiateMVars r).forEach fun e ↦ do
      if let some c := e.getAppFn.constName? then
        if heads.contains c && !e.hasLooseBVars then terms.modify (·.push e)
  let terms ← terms.get
  let mut g ← getMainGoal
  for (p, t) in facts do
    let mut used := true
    if let some (_, lhs, _) := t.eq? then
      used := terms.contains lhs
      unless used do
        used ← terms.anyM fun e ↦ do
          if e.getAppFn == lhs.getAppFn && e.getAppNumArgs == lhs.getAppNumArgs then
            withTransparency .instances (isDefEq e lhs)
          else pure false
    if used then g := (← (← g.assert `h t p).intro1P).2
  replaceMainGoal [g]
  evalTactic (← `(tactic| omega))

elab_rules : tactic
  | `(tactic| kit_omega) => LeanVM.Ram.Price.Ext.kitOmega #[]
  | `(tactic| kit_omega [$hs,*]) => LeanVM.Ram.Price.Ext.kitOmega hs.getElems

public section

open Lean Meta Simp in
/-- `a * k` as `k * a` for a numeral `k` and `a` not one: `omega` reads a numeral factor in
time linear in it on the right only. -/
simproc LeanVM.Ram.Price.Ext.mulNumeralLeft ((_ : ℕ) * (_ : ℕ)) := fun e ↦ do
  let_expr HMul.hMul _ _ _ _ a b := e | return .continue
  unless b.nat?.isSome && a.nat?.isNone do return .continue
  let e' ← mkAppM ``HMul.hMul #[b, a]
  let pf ← mkAppM ``Nat.mul_comm #[a, b]
  return .done { expr := e', proof? := some pf }

end

open Lean Meta Elab Tactic in
/-- The scalar primitives `op o a b` of `e` with no bound variable. -/
meta partial def LeanVM.Ram.Price.Ext.opsOf (e : Expr) (acc : Array Expr) : Array Expr :=
  let acc := if e.isAppOfArity ``LeanVM.Ram.Price.op 3 && !e.hasLooseBVars && !acc.contains e
    then acc.push e else acc
  match e with
  | .app f a => opsOf a (opsOf f acc)
  | .lam _ t b _ | .forallE _ t b _ => opsOf b (opsOf t acc)
  | .letE _ t v b _ => opsOf b (opsOf v (opsOf t acc))
  | .mdata _ b | .proj _ _ b => opsOf b acc
  | _ => acc

open Lean Meta Elab Tactic in
/-- `bound_ops`: for every scalar primitive `op o a b` of the goal whose operands (a shift: its
result) `omega` bounds below `2^64` from the context, the hypothesis `op o a b ≤ word`, then
`op o a b` generalized (`omega` would evaluate a closed one). -/
elab "bound_ops" : tactic => withMainContext do
  let ops := LeanVM.Ram.Price.Ext.opsOf (← instantiateMVars (← getMainTarget)) #[]
  for e in ops do
    let ty ← mkAppM ``LE.le #[e, mkConst ``LeanVM.Ram.Price.word]
    let stx ← Term.exprToSyntax ty
    let found ← try
        Term.withoutErrToSorry <| evalTactic (← `(tactic| have : $stx := by
          first
          | (apply LeanVM.Ram.Price.Ext.op_le_word <;> first | omega | decide)
          | (apply LeanVM.Ram.Price.Ext.op_shl_one_le_word; omega)
          | (apply LeanVM.Ram.Price.Ext.op_shl_le_word <;> omega)
          | (apply LeanVM.Ram.Price.Ext.op_shiftLeft_le_word <;> omega)
          | (apply LeanVM.Ram.Price.Ext.op_lt_le_word; omega)
          | (apply LeanVM.Ram.Price.Ext.op_lt_le_word_left; omega)))
        pure true
      catch _ => pure false
    if found then
      let ex ← Term.exprToSyntax e
      evalTactic (← `(tactic| generalize $ex = _x at *))

open Lean Meta Elab Tactic in
/-- The subterms of `e` with no bound variable whose head is the constant `c`. -/
meta partial def LeanVM.Ram.Price.Ext.appsOf (c : Name) (e : Expr) (acc : Array Expr) :
    Array Expr :=
  let acc := if e.getAppFn.isConstOf c && !e.hasLooseBVars && !acc.contains e
    then acc.push e else acc
  match e with
  | .app f a => appsOf c a (appsOf c f acc)
  | .lam _ t b _ | .forallE _ t b _ => appsOf c b (appsOf c t acc)
  | .letE _ t v b _ => appsOf c b (appsOf c v (appsOf c t acc))
  | .mdata _ b | .proj _ _ b => appsOf c b acc
  | _ => acc

open Lean Meta Elab Tactic in
/-- `bound_by [l, …]`: for every bound `l : ∀ xs, hyps → f xs ≤ r xs` and every subterm `f as`
of the goal, the hypothesis `f as ≤ r as`, `l`'s hypotheses by `omega` (or `assumption`). -/
elab "bound_by " "[" ls:term,* "]" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  for l in ls.getElems do
    let lty ← inferType (← elabTerm l none)
    let head ← forallTelescopeReducing lty fun _ concl ↦ do
      let some (_, lhs, _) := concl.le? | throwError "bound_by: {l} is not a bound"
      pure lhs.getAppFn.constName!
    for e in LeanVM.Ram.Price.Ext.appsOf head tgt #[] do
      let rhs? ← withoutModifyingState do
        let (_, _, concl) ← forallMetaTelescopeReducing lty
        let some (_, lhs, rhs) := concl.le? | return none
        if ← isDefEq lhs e then
          let rhs ← instantiateMVars rhs
          return if rhs.hasExprMVar then none else some rhs
        return none
      let some rhs := rhs? | continue
      let ty ← Term.exprToSyntax (← mkAppM ``LE.le #[e, rhs])
      try
        Term.withoutErrToSorry <| evalTactic (← `(tactic| have : $ty := by
          apply $l <;> first | omega | assumption | decide))
      catch _ => throwError "bound_by: {l} does not bound{indentExpr e}"

open Lean Meta Elab Tactic in
/-- The subterms of `e` headed by a constant other than arithmetic's, closed or a compiled
price. -/
meta partial def LeanVM.Ram.Price.Ext.closedAtoms (e : Expr) (acc : Array Expr) : Array Expr :=
  let arith := [``HAdd.hAdd, ``HMul.hMul, ``HSub.hSub, ``HDiv.hDiv, ``HMod.hMod, ``HPow.hPow,
    ``OfNat.ofNat, ``LE.le, ``LT.lt, ``Eq, ``Not, ``And, ``Or]
  match e.getAppFn with
  | .const c _ =>
    if !arith.contains c && !e.hasLooseBVars && !e.hasMVar &&
        (!e.hasFVar || c.getString! == "price") then
      if acc.contains e then acc else acc.push e
    else e.getAppArgs.foldl (fun acc a ↦ closedAtoms a acc) acc
  | _ => match e with
    | .app f a => closedAtoms a (closedAtoms f acc)
    | .mdata _ b => closedAtoms b acc
    | _ => acc

open Lean Meta Elab Tactic in
/-- `gen_closed`: every closed number of the goal and the hypotheses headed by a definition, and
every compiled price, generalized, so that `omega` does not evaluate it. -/
elab "gen_closed" : tactic => withMainContext do
  let mut atoms : Array Expr := #[]
  atoms := LeanVM.Ram.Price.Ext.closedAtoms (← instantiateMVars (← getMainTarget)) atoms
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      atoms := LeanVM.Ram.Price.Ext.closedAtoms (← instantiateMVars d.type) atoms
  for e in atoms do
    if ← isDefEq (← inferType e) (mkConst ``Nat) then
      let ex ← Term.exprToSyntax e
      try evalTactic (← `(tactic| generalize $ex = _y at *)) catch _ => pure ()

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price

/-- The constructs' prices as numerals (`A = 3`), the models' loops in closed form, at every
hypothesis and the goal. -/
macro "link_norm" : tactic => `(tactic| simp only [Price.word, Price.fetch, Price.put,
  Price.leaf, Price.ctor, Price.closure, Price.field, Price.letIn, Price.fields, Price.case,
  Price.call, Price.body, Price.capture, Price.apply, Price.arrSize, Price.arrGet,
  Price.arrOfList, Price.arrToList, Price.arrReplicate, Price.kMul, A, cap, lam, natCase, step,
  stop, kmul, kInv, testBit, get, eAdd, eMul, eEq, ofFn, loop, range, mapArr, room, last,
  Nat.reduceMul, Nat.reduceAdd, mulNumeralLeft] at *)

/-- `omega` after `gen_closed`. -/
macro "link_omega" : tactic => `(tactic| (gen_closed; omega))

/-- `omega` after unfolding the constructs' prices to numerals (`A = 3`), the loops kept. -/
macro "price_omega" : tactic => `(tactic| (simp only [Price.call, Price.field, Price.ctor,
  Price.closure, Price.case, Price.body, Price.letIn, Price.leaf, Price.fetch, Price.put,
  Price.fields, Price.capture, Price.apply, Price.arrGet, Price.arrSize, Price.arrOfList,
  Price.arrToList, Price.arrReplicate, Price.word, num, step, stop, lam, cap, A] at *; omega))

end LeanVM.Ram.Price.Ext

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price LeanVM.Ram.Auto
open LeanVM.Ram.Lang (PrimitiveOperation)
open LeanVM.CostMachine (Op limbs)

@[expose] public section

/-! ## Lists in closed form

The library's list walks, each within its exact or closed bound; the sharp and the loop forms below
follow. -/

namespace Closed

/-- `l[i]?`: `208` an index passed. -/
theorem getInternal_le {α : Type} : ∀ (l : List α) (i : ℕ), i < 2 ^ 64 →
    List.get?Internal.c0.price l i ≤ 208 * i + 154
  | [], i, _ => by rw [List.get?Internal.c0.price_eq]; link_norm; omega
  | a :: l, 0, _ => by
    rw [List.get?Internal.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | a :: l, i + 1, hi => by
    have ih := getInternal_le l i (by omega)
    rw [List.get?Internal.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    omega

/-- `l.getD i x`: `l[i]?`, the default. -/
theorem getD_le {α : Type} (l : List α) {i : ℕ} (hi : i < 2 ^ 64) (x : α) :
    List.getD.c0.price l i x ≤ 208 * i + 265 := by
  have := getInternal_le l i hi
  rw [List.getD.c0.price_eq]
  cases l[i]? <;> (dsimp only; link_norm; omega)

/-- `xs ++ ys`: `160` a cell of `xs`. -/
theorem append_eq {α : Type} (ys : List α) : ∀ xs : List α,
    List.append.c0.price xs ys = 160 * xs.length + 54
  | [] => by rw [List.append.c0.price_eq]; simp only [List.length_nil]; link_norm
  | x :: xs => by
    have := append_eq ys xs
    rw [List.append.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    link_norm
    omega

theorem append_le {α : Type} (xs ys : List α) :
    List.append.c0.price xs ys ≤ 160 * xs.length + 54 :=
  (append_eq ys xs).le

/-- `l.take n`: `245` a cell taken. -/
theorem take_le {α : Type} : ∀ (n : ℕ) (l : List α), n < 2 ^ 64 →
    List.take.c0.price n l ≤ 245 * n + 139
  | 0, l, _ => by
    rw [List.take.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, [], _ => by
    rw [List.take.c0.price_eq]
    dsimp only
    bound_ops
    link_norm
    omega
  | n + 1, x :: l, hn => by
    have ih := take_le n l (by omega)
    rw [List.take.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    omega

end Closed

/-! ## Sharp loops

An element within `c + room` (its closure, a cell's fields, two arguments), the loop's end `last`
or `case + body`: what the transforms' models read. The loops of `loop n c` below follow. -/

theorem length_ofFnFrom {α : Type} {n : ℕ} (f : Fin n → α) :
    (LeanVM.Ram.Lang.Rewrite.ofFnFrom f 0).length = n := by
  rw [LeanVM.Ram.Lang.Rewrite.ofFnFrom_eq f n 0 (by omega)]
  simp

theorem sum_map_range (g : ℕ → ℕ) : ∀ n, ((List.range n).map g).sum = sumTo g n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_map_range g n]
    simp [sumTo]

namespace Sharp

/-- `Rewrite.ofFnFrom f 0` (`Array.ofFn`'s list), entry `i` costing at most `g i` and the
closure's captured values. -/
theorem ofFnFrom_le {α : Type} {n : ℕ} (hn : n < 2 ^ 64) (f : Fin n → α) (pf : Fin n → ℕ)
    (g : ℕ → ℕ) (h : ∀ i : Fin n, pf i ≤ g i + room) :
    LeanVM.Ram.Lang.Rewrite.ofFnFrom.c0.price f pf 0 ≤ sumTo (fun i ↦ g i + step) n + last := by
  suffices ∀ k i, n - i = k → i ≤ n →
      LeanVM.Ram.Lang.Rewrite.ofFnFrom.c0.price f pf i + sumTo (fun i ↦ g i + step) i ≤
        sumTo (fun i ↦ g i + step) n + last from by
    have := this n 0 (by omega) (by omega)
    simp only [sumTo] at this
    omega
  intro k
  induction k with
  | zero =>
    intro i hi hin
    obtain rfl : i = n := by omega
    rw [LeanVM.Ram.Lang.Rewrite.ofFnFrom.c0.price_eq]
    simp only [lt_irrefl, ↓reduceDIte]
    bound_ops
    unfold last
    omega
  | succ k ih =>
    intro i hi hin
    have := ih (i + 1) (by omega) (by omega)
    have hp := h ⟨i, by omega⟩
    rw [LeanVM.Ram.Lang.Rewrite.ofFnFrom.c0.price_eq]
    simp only [show i < n by omega, show n - (i + 1) < n - i by omega, ↓reduceDIte, ↓reduceIte]
    bound_ops
    simp only [sumTo] at this
    unfold step lam last room at *
    simp only [Price.apply, Price.capture, Price.fields] at *
    omega

/-- `Rewrite.ofFnFrom f 0`, every entry costing at most `c`. -/
theorem ofFnFrom_le_const {α : Type} {n : ℕ} (hn : n < 2 ^ 64) (f : Fin n → α) (pf : Fin n → ℕ)
    {c : ℕ} (h : ∀ i : Fin n, pf i ≤ c + room) :
    LeanVM.Ram.Lang.Rewrite.ofFnFrom.c0.price f pf 0 ≤ n * (c + step) + last := by
  have := ofFnFrom_le hn f pf (fun _ ↦ c) h
  rwa [sumTo_const] at this

/-- `List.foldl`, the element `x` costing at most `g x` and the closure's captured values. -/
theorem foldl_le {α β : Type} (f : α → β → α) (pf : α → β → ℕ) (g : β → ℕ) :
    ∀ (l : List β) (init : α), (∀ acc x, x ∈ l → pf acc x ≤ g x + room) →
      LeanVM.Ram.Library.listFoldl.price f pf init l
          ≤ (l.map fun x ↦ g x + step).sum + (case + body)
  | [], _, _ => by rw [LeanVM.Ram.Library.listFoldl.price_nil]; simp
  | x :: l, init, h => by
    have := foldl_le f pf g l (f init x) fun acc y hy ↦ h acc y (List.mem_cons_of_mem _ hy)
    have hx := h init x List.mem_cons_self
    rw [LeanVM.Ram.Library.listFoldl.price_cons, List.map_cons, List.sum_cons]
    unfold step lam room at *
    simp only [Price.apply, Price.capture, Price.fields, Price.call, Price.ctor, A] at *
    omega

/-- `List.foldl` under an invariant `P` on the rounds done and the accumulator, each round within
`c` and the closure's captured values. -/
theorem foldl_le_inv {α β : Type} (f : α → β → α) (pf : α → β → ℕ) {c : ℕ} (P : ℕ → α → Prop) :
    ∀ (l : List β) (init : α) (k : ℕ), P k init →
      (∀ j a x, j < k + l.length → x ∈ l → P j a → P (j + 1) (f a x) ∧ pf a x ≤ c + room) →
      LeanVM.Ram.Library.listFoldl.price f pf init l ≤ l.length * (c + step) + (case + body)
  | [], _, _, _, _ => by rw [LeanVM.Ram.Library.listFoldl.price_nil]; simp
  | x :: l, a, k, hP, h => by
    obtain ⟨hP', hx⟩ := h k a x (by simp) List.mem_cons_self hP
    have := foldl_le_inv f pf P l (f a x) (k + 1) hP' fun j b y hj hy hb ↦
      h j b y (by simp at hj ⊢; omega) (List.mem_cons_of_mem _ hy) hb
    rw [LeanVM.Ram.Library.listFoldl.price_cons, List.length_cons, Nat.succ_mul]
    unfold step lam room at *
    simp only [Price.apply, Price.capture, Price.fields, Price.call, Price.ctor, A] at *
    omega

/-- `List.map`, the element `x` of the list costing at most `c`. -/
theorem map_le {α β : Type} (f : α → β) (pf : α → ℕ) {c : ℕ} :
    ∀ l : List α, (∀ x ∈ l, pf x ≤ c + room) →
      List.map.c0.price f pf l ≤ l.length * (c + step) + (case + body)
  | [], _ => by rw [List.map.c0.price_nil]; simp
  | x :: l, h => by
    have := map_le f pf l fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    have e : pf x + apply 1 + call 2 + ctor 2 + fields 2 + case + body ≤ c + step := by
      link_norm
      link_omega
    rw [List.map.c0.price_cons, List.length_cons, Nat.succ_mul]
    link_omega

/-- `List.range n`'s loop. -/
theorem rangeLoop_le {n : ℕ} (hn : n < 2 ^ 64) (acc : List ℕ) :
    List.range.loop.c0.price n acc ≤ n * step + last := by
  induction n generalizing acc with
  | zero => rw [List.range.loop.c0.price_zero]; bound_ops; unfold last; omega
  | succ n ih =>
    have := ih (by omega) (n :: acc)
    rw [List.range.loop.c0.price_succ, Nat.succ_mul]
    bound_ops
    unfold step lam last at *
    simp only [Price.apply, Price.capture, Price.fields, Price.call, Price.letIn, Price.leaf,
      Price.fetch, Price.put] at *
    omega

/-- `List.get?Internal l i`: a walk of at most `i + 1` cells. -/
theorem getInternal_le {α : Type} (l : List α) (i : ℕ) (hi : i < 2 ^ 64) :
    List.get?Internal.c0.price l i ≤ 300 * i + 300 :=
  (Closed.getInternal_le l i hi).trans (by omega)

/-- `l.getD i d`: a walk of at most `i + 1` cells. -/
theorem getD_le {α : Type} (l : List α) {i : ℕ} (hi : i < 2 ^ 64) (d : α) :
    List.getD.c0.price l i d ≤ 300 * i + 420 :=
  (Closed.getD_le l hi d).trans (by omega)

end Sharp

/-! ## Loops -/

/-- `List.map f l`, each element within `c` and a closure. -/
theorem map_le {α β : Type} (f : α → β) (pf : α → ℕ) {c : ℕ} (l : List α)
    (h : ∀ x ∈ l, pf x ≤ c + capture cap) : List.map.c0.price f pf l ≤ loop l.length c :=
  (Sharp.map_le (c := c) f pf l fun x hx ↦ (h x hx).trans (by unfold room; omega)).trans
    (by unfold loop stop; omega)

/-- `List.foldl f init l`, each round within `c` and a closure. -/
theorem foldl_le {α β : Type} (f : α → β → α) (pf : α → β → ℕ) {c : ℕ} (init : α) (l : List β)
    (h : ∀ a, ∀ x ∈ l, pf a x ≤ c + capture cap) :
    LeanVM.Ram.Library.listFoldl.price f pf init l ≤ loop l.length c := by
  have := Sharp.foldl_le f pf (fun _ ↦ c) l init fun a x hx ↦ (h a x hx).trans
    (by unfold room; omega)
  simp only [List.map_const', List.sum_replicate, smul_eq_mul] at this
  unfold loop stop
  omega

/-- `List.foldl` under an invariant `P` on the rounds done and the accumulator, each round within
`c` and a closure. -/
theorem foldl_le_inv {α β : Type} (f : α → β → α) (pf : α → β → ℕ) {c : ℕ} (P : ℕ → α → Prop)
    (l : List β) (init : α) (k : ℕ) (hP : P k init)
    (h : ∀ j a x, j < k + l.length → x ∈ l → P j a → P (j + 1) (f a x) ∧ pf a x ≤ c + capture cap) :
    LeanVM.Ram.Library.listFoldl.price f pf init l ≤ loop l.length c :=
  (Sharp.foldl_le_inv (c := c) f pf P l init k hP fun j a x hj hx ha ↦
    (h j a x hj hx ha).imp_right fun h' ↦ h'.trans (by unfold room; omega)).trans
    (by unfold loop stop; omega)

/-- `Array.ofFn f`'s loop, `n` entries. -/
theorem ofFnFrom_zero_le {α : Type} {n : ℕ} (f : Fin n → α) (pf : Fin n → ℕ) {c : ℕ}
    (hn : n < 2 ^ 64) (h : ∀ j, pf j ≤ c + capture cap) :
    LeanVM.Ram.Lang.Rewrite.ofFnFrom.c0.price f pf 0 ≤ loop n c :=
  (Sharp.ofFnFrom_le_const (c := c) hn f pf fun j ↦ (h j).trans (by unfold room; omega)).trans
    (by unfold loop last stop; omega)

/-- `List.range`'s loop, `n` rounds. -/
theorem rangeLoop_le (n : ℕ) (acc : List ℕ) (hn : n < 2 ^ 64) :
    List.range.loop.c0.price n acc ≤ loop n 0 :=
  (Sharp.rangeLoop_le hn acc).trans (by unfold loop last stop; rw [Nat.zero_add]; omega)

/-- `List.foldr f init l`, each round within `c` and a closure, its cell and arguments. -/
theorem foldr_le {α β : Type} (f : α → β → β) (pf : α → β → ℕ) {c : ℕ} (init : β) :
    ∀ (l : List α), (∀ x ∈ l, ∀ b, pf x b ≤ c + room) →
      List.foldr.c0.price f pf init l ≤ loop l.length c
  | [], _ => by rw [List.foldr.c0.price_nil]; link_norm; link_omega
  | x :: l, h => by
    have := foldr_le f pf init l fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self (List.foldr f init l)
    rw [List.foldr.c0.price_cons, List.length_cons]
    simp only [loop, Nat.succ_mul] at this ⊢
    link_norm
    link_omega

/-- `List.finRange`'s loop from `i`. -/
theorem finRangeFrom_le {n : ℕ} (hn : n < 2 ^ 64) :
    ∀ k i, n - i = k → LeanVM.Ram.Lang.Rewrite.finRangeFrom.c0.price n i ≤ loop k 0
  | 0, i, hk => by
    have := op_lt_le_word (a := i) hn
    rw [LeanVM.Ram.Lang.Rewrite.finRangeFrom.c0.price_eq,
      dite_eq_right_of_eq_false (by simp; omega)]
    simp only [loop]
    kit_omega
  | k + 1, i, hk => by
    have ih := finRangeFrom_le hn k (i + 1) (by omega)
    have := op_lt_le_word (a := i) hn
    have := op_le_word (o := .add) (a := i) (b := 1) (by omega) (by decide)
    rw [LeanVM.Ram.Lang.Rewrite.finRangeFrom.c0.price_eq,
      dite_eq_left_of_eq_true (by simp; omega), loop_succ]
    simp only [show n - (i + 1) < n - i by omega, ↓reduceIte]
    kit_omega

/-- `List.replicate n a`. -/
theorem replicate_le {α : Type} (a : α) : ∀ n : ℕ, n < 2 ^ 64 →
    List.replicate.c0.price n a ≤ loop n 0
  | 0, _ => by
    rw [List.replicate.c0.price_eq]
    have := op_eq0_le_word (a := 0) (by decide)
    simp only [Nat.rec_zero, loop]
    kit_omega
  | n + 1, hn => by
    have ih := replicate_le a n (by omega)
    have := op_eq0_le_word hn
    have := op_le_word (o := .truncatedSubtract) hn (b := 1) (by decide)
    rw [List.replicate.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte, loop_succ]
    kit_omega

/-- `List.replicate n a`, in closed form. -/
theorem replicate_le_closed {α : Type} (a : α) {n : ℕ} (hn : n < 2 ^ 64) :
    List.replicate.c0.price n a ≤ 439 * n + 249 := by
  have := replicate_le a n hn
  rw [loop_eq] at this
  omega

/-- `l.length`. -/
theorem length_le {α : Type} : ∀ l : List α, l.length < 2 ^ 64 →
    List.length.c0.price l ≤ loop l.length 0
  | [], _ => by rw [List.length.c0.price_eq]; simp only [loop]; kit_omega
  | x :: l, hl => by
    have ih := length_le l (by simp at hl; omega)
    have := op_le_word (o := .add) (a := l.length) (b := 1) (by simp at hl; omega) (by decide)
    rw [List.length.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop_succ]
    kit_omega

/-- `l.take n`. -/
theorem take_le {α : Type} (n : ℕ) (l : List α) (hn : n < 2 ^ 64) :
    List.take.c0.price n l ≤ loop n 0 :=
  (Closed.take_le n l hn).trans (by rw [loop_eq]; omega)

/-- `l.drop n`. -/
theorem drop_le {α : Type} : ∀ (n : ℕ) (l : List α), n < 2 ^ 64 →
    List.drop.c0.price n l ≤ loop n 0
  | 0, l, _ => by
    rw [List.drop.c0.price_eq]
    have := op_eq0_le_word (a := 0) (by decide)
    simp only [Nat.rec_zero, loop]
    kit_omega
  | n + 1, l, hn => by
    have := op_eq0_le_word hn
    have := op_le_word (o := .truncatedSubtract) hn (b := 1) (by decide)
    rw [List.drop.c0.price_eq]
    cases l with
    | nil => simp only [loop_succ]; kit_omega
    | cons x l =>
      have ih := drop_le n l (by omega)
      simp only [Nat.lt_add_one, ↓reduceIte, loop_succ]
      kit_omega

/-- `xs ++ ys`. -/
theorem append_le {α : Type} (ys : List α) (xs : List α) :
    List.append.c0.price xs ys ≤ loop xs.length 0 :=
  (Closed.append_le xs ys).trans (by rw [loop_eq]; omega)

/-- `l.reverseAux acc`. -/
theorem reverseAux_le {α : Type} : ∀ (l acc : List α),
    List.reverseAux.c0.price l acc ≤ loop l.length 0
  | [], _ => by rw [List.reverseAux.c0.price_eq]; simp only [loop]; kit_omega
  | x :: l, acc => by
    have ih := reverseAux_le l (x :: acc)
    rw [List.reverseAux.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop_succ]
    kit_omega

/-- `l.flatten`: a round per list and per element. -/
theorem flatten_le {α : Type} : ∀ l : List (List α),
    List.flatten.c0.price l ≤ loop l.flatten.length 0 + loop l.length stop
  | [] => by rw [List.flatten.c0.price_eq]; simp only [loop]; kit_omega
  | x :: l => by
    have ih := flatten_le l
    have := append_le l.flatten x
    rw [List.flatten.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, List.flatten_cons,
      List.length_append, loop] at ih this ⊢
    rw [Nat.add_mul, Nat.succ_mul]
    kit_omega

/-- `List.get?Internal l i`: a walk of at most `i + 1` cells. -/
theorem getInternal_le {α : Type} (l : List α) (i : ℕ) (hi : i < 2 ^ 64) :
    List.get?Internal.c0.price l i ≤ loop i 0 + 2 * word :=
  (Closed.getInternal_le l i hi).trans (by rw [loop_eq, show word = 22 from rfl]; omega)

/-- `l.getD i x`: a walk of at most `i + 1` cells (`nth`). -/
theorem getD_le {α : Type} (l : List α) {i : ℕ} (hi : i < 2 ^ 64) (x : α) :
    List.getD.c0.price l i x ≤ nth i :=
  (Closed.getD_le l hi x).trans (by rw [nth, loop_eq]; omega)

/-- `Option.map f a`. -/
theorem optionMap_le {α β : Type} (f : α → β) (pf : α → ℕ) {c : ℕ} (a : Option α)
    (h : ∀ x, pf x ≤ c) : Option.map.c0.price f pf a ≤ c + 2 * step := by
  rw [Option.map.c0.price_eq]
  cases a with
  | none => simp only []; kit_omega
  | some x => have := h x; simp only []; kit_omega

/-- `Option.bind a f`. -/
theorem optionBind_le {α β : Type} (a : Option α) (f : α → Option β) (pf : α → ℕ) {c : ℕ}
    (h : ∀ x, pf x ≤ c) : Option.bind.c0.price a f pf ≤ c + 2 * step := by
  rw [Option.bind.c0.price_eq]
  cases a with
  | none => simp only []; kit_omega
  | some x => have := h x; simp only []; kit_omega

/-- `l.all p`, each test within `c`, its closure, cell and arguments. -/
theorem all_le {α : Type} (p : α → Bool) (pp : α → ℕ) {c : ℕ} :
    ∀ l : List α, (∀ x ∈ l, pp x ≤ c + room) → List.all.c0.price l p pp ≤ loop l.length c
  | [], _ => by rw [List.all.c0.price_nil]; link_norm; link_omega
  | x :: l, h => by
    have := all_le p pp l fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    rw [List.all.c0.price_cons, List.length_cons]
    simp only [loop, Nat.succ_mul] at this ⊢
    split <;> link_norm <;> link_omega

/-- `l.any p`, each test within `c`, its closure, cell and arguments. -/
theorem any_le {α : Type} (p : α → Bool) (pp : α → ℕ) {c : ℕ} :
    ∀ l : List α, (∀ x ∈ l, pp x ≤ c + room) → List.any.c0.price l p pp ≤ loop l.length c
  | [], _ => by rw [List.any.c0.price_nil]; link_norm; link_omega
  | x :: l, h => by
    have := any_le p pp l fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    rw [List.any.c0.price_cons, List.length_cons]
    simp only [loop, Nat.succ_mul] at this ⊢
    split <;> link_norm <;> link_omega

/-- `l.filter p`, each test within `c`, its closure, cell and arguments. -/
theorem filter_le {α : Type} (p : α → Bool) (pp : α → ℕ) {c : ℕ} :
    ∀ l : List α, (∀ x ∈ l, pp x ≤ c + room) → List.filter.c0.price p pp l ≤ loop l.length c
  | [], _ => by rw [List.filter.c0.price_nil]; link_norm; link_omega
  | x :: l, h => by
    have := filter_le p pp l fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    rw [List.filter.c0.price_cons, List.length_cons]
    simp only [loop, Nat.succ_mul] at this ⊢
    cases p x <;> (dsimp only; link_norm; link_omega)

/-- `l.elem a`, on numbers below `2^64`. -/
theorem elem_le {a : ℕ} (ha : a < 2 ^ 64) :
    ∀ l : List ℕ, (∀ x ∈ l, x < 2 ^ 64) → List.elem.c0.price a l ≤ loop l.length 0
  | [], _ => by rw [List.elem.c0.price_eq]; simp only [loop]; kit_omega
  | x :: l, h => by
    have ih := elem_le ha l fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have := op_le_word (o := .equal) ha (h x List.mem_cons_self)
    rw [List.elem.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop_succ]
    cases a == x <;> simp only [] <;> kit_omega

/-- `List.findIdx`'s loop from index `i`, each test within `c` and a closure. -/
theorem findIdxGo_le {α : Type} (p : α → Bool) (pp : α → ℕ) {c : ℕ} :
    ∀ (l : List α) (i : ℕ), i + l.length < 2 ^ 64 → (∀ x ∈ l, pp x ≤ c + capture cap) →
      List.findIdx.go.c0.price p pp l i ≤ loop l.length c
  | [], _, _, _ => by rw [List.findIdx.go.c0.price_eq]; simp only [loop]; kit_omega
  | x :: l, i, hi, h => by
    simp only [List.length_cons] at hi
    have ih := findIdxGo_le p pp l (i + 1) (by omega) fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    have := op_le_word (o := .add) (a := i) (b := 1) (by omega) (by decide)
    rw [List.findIdx.go.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop_succ]
    split <;> kit_omega

/-- `List.findIdx?`'s loop from index `i`, each test within `c` and a closure. -/
theorem findIdxOptGo_le {α : Type} (p : α → Bool) (pp : α → ℕ) {c : ℕ} :
    ∀ (l : List α) (i : ℕ), i + l.length < 2 ^ 64 → (∀ x ∈ l, pp x ≤ c + capture cap) →
      List.findIdx?.go.c0.price p pp l i ≤ loop l.length c
  | [], _, _, _ => by rw [List.findIdx?.go.c0.price_eq]; simp only [loop]; kit_omega
  | x :: l, i, hi, h => by
    simp only [List.length_cons] at hi
    have ih := findIdxOptGo_le p pp l (i + 1) (by omega)
      fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    have := op_le_word (o := .add) (a := i) (b := 1) (by omega) (by decide)
    rw [List.findIdx?.go.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop_succ]
    split <;> kit_omega

/-- `List.zipWith f xs ys`, each element within `c` and a closure. -/
theorem zipWith_le {α β γ : Type} (f : α → β → γ) (pf : α → β → ℕ) {c : ℕ} :
    ∀ (xs : List α) (ys : List β), (∀ x y, pf x y ≤ c + capture cap) →
      LeanVM.Ram.Library.listZipWith.price f pf xs ys ≤ loop xs.length c
  | [], _, _ => by rw [LeanVM.Ram.Library.listZipWith.price_eq]; simp only [loop]; kit_omega
  | x :: xs, [], _ => by
    rw [LeanVM.Ram.Library.listZipWith.price_eq]; simp only [List.length_cons, loop]; kit_omega
  | x :: xs, y :: ys, h => by
    have ih := zipWith_le f pf xs ys h
    have hx := h x y
    rw [LeanVM.Ram.Library.listZipWith.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop_succ]
    kit_omega

/-- `l.zipIdx n`. -/
theorem zipIdx_le {α : Type} : ∀ (l : List α) (n : ℕ), n + l.length < 2 ^ 64 →
    List.zipIdx.c0.price l n ≤ loop l.length 0
  | [], n, _ => by rw [List.zipIdx.c0.price_eq [] n]; simp only [loop]; kit_omega
  | x :: l, n, hn => by
    simp only [List.length_cons] at hn
    have ih := zipIdx_le l (n + 1) (by omega)
    have := op_le_word (o := .add) (a := n) (b := 1) (by omega) (by decide)
    rw [List.zipIdx.c0.price_eq (x :: l) n]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop_succ]
    kit_omega

/-- `l.set n a`. -/
theorem set_le {α : Type} (a : α) : ∀ (l : List α) (n : ℕ), n < 2 ^ 64 →
    List.set.c0.price l n a ≤ loop l.length 0
  | [], _, _ => by rw [List.set.c0.price_eq]; simp only [loop]; kit_omega
  | x :: l, 0, _ => by
    have := op_eq0_le_word (a := 0) (by decide)
    rw [List.set.c0.price_eq]
    simp only [Nat.rec_zero, List.length_cons, loop]
    kit_omega
  | x :: l, n + 1, hn => by
    have ih := set_le a l n (by omega)
    have := op_eq0_le_word hn
    have := op_le_word (o := .truncatedSubtract) hn (b := 1) (by decide)
    rw [List.set.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop_succ]
    kit_omega

/-- `List.mapM`'s loop in `Option`, each element within `c` and a closure, then the reversal. -/
theorem mapMLoop_le {α β : Type} (f : α → Option β) (pf : α → ℕ) {c : ℕ} :
    ∀ (l : List α) (acc : List β), (∀ x ∈ l, pf x ≤ c + capture cap) →
      List.mapM.loop.c0.price f pf l acc ≤ loop l.length c + loop (l.length + acc.length) 0
  | [], acc, _ => by
    have := reverseAux_le acc []
    rw [List.mapM.loop.c0.price_eq]
    simp only [List.length_nil, Nat.zero_add, loop] at this ⊢
    kit_omega
  | x :: l, acc, h => by
    have hx := h x List.mem_cons_self
    rw [List.mapM.loop.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop_succ]
    cases f x with
    | none => simp only []; simp only [loop]; kit_omega
    | some v =>
      have ih := mapMLoop_le f pf l (v :: acc) fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
      simp only [List.length_cons, show l.length + (acc.length + 1) = l.length + 1 + acc.length
        by omega] at ih ⊢
      kit_omega

/-- `List.modifyHead f l`. -/
theorem modifyHead_le {α : Type} (f : α → α) (pf : α → ℕ) {c : ℕ} (l : List α)
    (h : ∀ x, pf x ≤ c) : List.modifyHead.c0.price f pf l ≤ c + 2 * step := by
  rw [List.modifyHead.c0.price_eq]
  cases l with
  | nil => simp only []; kit_omega
  | cons x l => have := h x; simp only []; kit_omega

/-- `List.modifyTailIdx`'s walk to index `n`, then `f` on the tail. -/
theorem modifyTailIdxGo_le {α : Type} (f : List α → List α) (pf : List α → ℕ) {c : ℕ}
    (h : ∀ x, pf x ≤ c) : ∀ (n : ℕ) (l : List α), n < 2 ^ 64 →
      List.modifyTailIdx.go.c0.price f pf n l ≤ loop n 0 + c + step
  | 0, l, _ => by
    have := op_eq0_le_word (a := 0) (by decide)
    have := h l
    rw [List.modifyTailIdx.go.c0.price_eq]
    simp only [Nat.rec_zero, loop]
    kit_omega
  | n + 1, l, hn => by
    have := op_eq0_le_word hn
    have := op_le_word (o := .truncatedSubtract) hn (b := 1) (by decide)
    rw [List.modifyTailIdx.go.c0.price_eq]
    cases l with
    | nil => simp only [loop_succ]; simp only [loop]; kit_omega
    | cons x l =>
      have ih := modifyTailIdxGo_le f pf h n l (by omega)
      simp only [Nat.lt_add_one, ↓reduceIte, loop_succ]
      kit_omega

/-- `Nat.log2`'s recursion on numbers below `2^k`, `k ≤ 64`. -/
theorem log2Rec_le : ∀ (k m : ℕ), k ≤ 64 → m < 2 ^ k →
    LeanVM.Ram.Lang.Rewrite.log2Rec.c0.price m ≤ 182 * k + 105
  | 0, m, _, hm => by
    have := op_lt_le_word (a := m) (b := 2) (by decide)
    rw [LeanVM.Ram.Lang.Rewrite.log2Rec.c0.price_eq]
    simp only [show ¬ 2 ≤ m by simp at hm; omega, ↓reduceIte]
    kit_omega
  | k + 1, m, hk, hm => by
    have := op_lt_le_word (a := m) (b := 2) (by decide)
    rw [LeanVM.Ram.Lang.Rewrite.log2Rec.c0.price_eq]
    by_cases h2 : 2 ≤ m
    · have h64 : m < 2 ^ 64 := hm.trans_le (Nat.pow_le_pow_right (by decide) hk)
      have ih := log2Rec_le k (m / 2) (by omega) (by rw [pow_succ] at hm; omega)
      have := op_le_word (o := .divide) h64 (b := 2) (by decide)
      have hl : LeanVM.Ram.Lang.Rewrite.log2Rec (m / 2) < 2 ^ 64 := by
        rw [← LeanVM.Ram.Lang.Rewrite.natLog2]; exact (Nat.log2_le_self _).trans_lt (by omega)
      have := op_le_word (o := .add) hl (b := 1) (by decide)
      simp only [h2, show m / 2 < m by omega, ↓reduceIte]
      kit_omega
    · simp only [h2, ↓reduceIte]
      kit_omega

/-! ## Bits and powers -/

/-- `Nat.testBit` on words. -/
theorem testBit_le {t k : ℕ} (ht : t < 2 ^ 64) (hk : k < 2 ^ 64) :
    Nat.testBit.c0.price t k ≤ testBit := by
  rw [Nat.testBit.c0.price_eq]
  have := Nat.shiftRight_le t k
  have : 1 &&& t >>> k ≤ 1 := Nat.and_le_left
  bound_ops
  link_norm
  link_omega

/-- **`a ^ n` by squaring, `n < 2^k`**: at most `k` rounds of `656`. -/
theorem powSq_le (a : LeanVM.Parameters.K) {n k : ℕ} (hn : n < 2 ^ k) (hk : k ≤ 64) :
    LeanVM.Ram.Lang.Rewrite.powSq.c0.price a n ≤ 656 * k + 76 := by
  induction k generalizing a n with
  | zero =>
    obtain rfl : n = 0 := by omega
    rw [LeanVM.Ram.Lang.Rewrite.powSq.c0.price_eq]
    simp only [↓reduceIte]
    bound_ops
    link_norm
    omega
  | succ k ih =>
    have hn64 : n < 2 ^ 64 := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hk)
    rw [LeanVM.Ram.Lang.Rewrite.powSq.c0.price_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp only [↓reduceIte]
      bound_ops
      link_norm
      omega
    · have := ih (a * a) (n := n / 2) (by rw [pow_succ] at hn; omega) (by omega)
      simp only [show n ≠ 0 by omega, ↓reduceIte, show n / 2 < n by omega]
      have : n % 2 < 2 := Nat.mod_lt _ (by omega)
      bound_ops
      link_norm
      split <;> omega

/-! ## Sums -/

private theorem sum_atoms : closure 0 = 20 ∧ capture 0 = 0 := ⟨rfl, rfl⟩

private theorem foldr_add_eq (l : List ℕ) : List.foldr (fun x1 x2 ↦ x1 + x2) 0 l = l.sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.foldr_cons, ih, List.sum_cons]

/-- A sum of numbers whose total is below `2^64`. -/
theorem sumNat_price_le : ∀ l : List ℕ, l.sum < 2 ^ 64 →
    List.sum.c0.price l ≤ loop l.length 47 + 102
  | [], _ => by
    rw [List.sum.c0.price_eq, List.foldr.c0.price_eq]
    simp only [List.length_nil, loop]
    kit_omega [sum_atoms]
  | x :: l, h => by
    have ih := sumNat_price_le l (by simp at h; omega)
    have := op_le_word (o := .add) (a := x) (b := l.sum) (by simp at h; omega)
      (by simp at h; omega)
    rw [List.sum.c0.price_eq] at ih ⊢
    rw [List.foldr.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop_succ, foldr_add_eq]
    rw [List.sum.c0.lam0.price_eq]
    kit_omega [sum_atoms]

/-! ## Skeletons -/

/-- The shapes `(height, width)` of a skeleton's commitments, in order: the roots its replay
appends, without their rows (`skelShapes`). -/
def commitShapes : List LeanVM.Protocol.EndToEnd.Sound.Op → List (ℕ × ℕ)
  | [] => []
  | .commit h w _ :: sk => (h, w) :: commitShapes sk
  | _ :: sk => commitShapes sk

/-- A skeleton's openings `(root, depth, count)`, in order. -/
def queryShapes : List LeanVM.Protocol.EndToEnd.Sound.Op → List (ℕ × ℕ × ℕ)
  | [] => []
  | .query i d c :: sk => (i, d, c) :: queryShapes sk
  | _ :: sk => queryShapes sk

@[simp] theorem queryShapes_nil : queryShapes [] = [] := rfl
@[simp] theorem queryShapes_read (sk : List LeanVM.Protocol.EndToEnd.Sound.Op) :
    queryShapes (.read :: sk) = queryShapes sk := rfl
@[simp] theorem queryShapes_sample (sk : List LeanVM.Protocol.EndToEnd.Sound.Op) :
    queryShapes (.sample :: sk) = queryShapes sk := rfl
@[simp] theorem queryShapes_grind (b : ℕ) (sk : List LeanVM.Protocol.EndToEnd.Sound.Op) :
    queryShapes (.grind b :: sk) = queryShapes sk := rfl
@[simp] theorem queryShapes_commit (h w r : ℕ) (sk : List LeanVM.Protocol.EndToEnd.Sound.Op) :
    queryShapes (.commit h w r :: sk) = queryShapes sk := rfl
@[simp] theorem queryShapes_query (i d c : ℕ) (sk : List LeanVM.Protocol.EndToEnd.Sound.Op) :
    queryShapes (.query i d c :: sk) = (i, d, c) :: queryShapes sk := rfl

/-- A skeleton's commitment is among its shapes. -/
theorem mem_commitShapes_of_mem {h w r : ℕ} : ∀ {sk : List LeanVM.Protocol.EndToEnd.Sound.Op},
    .commit h w r ∈ sk → (h, w) ∈ commitShapes sk
  | op :: sk, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact List.mem_cons_self
    · have := mem_commitShapes_of_mem hm
      cases op <;> simp [commitShapes, this]

/-- A skeleton's opening is among its shapes. -/
theorem mem_queryShapes_of_mem {i d c : ℕ} : ∀ {sk : List LeanVM.Protocol.EndToEnd.Sound.Op},
    .query i d c ∈ sk → (i, d, c) ∈ queryShapes sk
  | op :: sk, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact List.mem_cons_self
    · have := mem_queryShapes_of_mem hm
      cases op <;> simp [this]

/-- **An operation a replay's price reads**: a commitment at most `64` high with rows of at most
`64` words, an opening of one of the first `64` roots at at most `256` positions of at most `64`
bits. -/
def OpSmall : LeanVM.Protocol.EndToEnd.Sound.Op → Prop
  | .commit h _ r => h ≤ 64 ∧ r ≤ 64
  | .query i d c => i ≤ 64 ∧ d ≤ 64 ∧ c ≤ 256
  | _ => True

/-- A root's height and width. -/
def rootShape (x : LeanVM.Protocol.Digest256 × ℕ × ℕ × ℕ) : ℕ × ℕ := (x.2.1, x.2.2.1)

theorem commitShapes_eq_skelShapes : ∀ sk : List LeanVM.Protocol.EndToEnd.Sound.Op,
    commitShapes sk = (LeanVM.Extraction.AS.Direct.skelShapes sk).map fun s ↦ (s.1, s.2.1)
  | [] => rfl
  | op :: sk => by
    cases op <;>
      simp [commitShapes, LeanVM.Extraction.AS.Direct.skelShapes, commitShapes_eq_skelShapes sk]

end

end LeanVM.Ram.Price.Ext
