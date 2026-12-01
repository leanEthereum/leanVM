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

/-- The store's tags (`Ram/Tables/Keys.lean`) as their numerals everywhere, for `omega`. -/
macro "tag_unfold" : tactic => `(tactic| try simp only [LeanVM.Ram.tagInput,
  LeanVM.Ram.tagOutput, LeanVM.Ram.tagNewest, LeanVM.Ram.tagNodeState, LeanVM.Ram.tagNodeDepth,
  LeanVM.Ram.tagNodeParent, LeanVM.Ram.tagNodeBlock, LeanVM.Ram.tagSize, LeanVM.Ram.tagForward,
  LeanVM.Ram.tagIndex] at *)

/-- `kit_omega [h, …]`: `omega` with the constructs' values at `A = 3` (`kit_atoms`) and the
facts `h, …`. -/
syntax "kit_omega" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| kit_omega) => `(tactic| (have := LeanVM.Ram.Price.Ext.kit_atoms; omega))
  | `(tactic| kit_omega [$hs,*]) => do
    let mut t ← `(tactic| omega)
    for h in hs.getElems.reverse do
      t ← `(tactic| (have := $h; $t))
    `(tactic| (have := LeanVM.Ram.Price.Ext.kit_atoms; $t))

/-- `tag_omega [h, …]`: `kit_omega [h, …]` with the store's tags as numerals (`tag_unfold`). -/
syntax "tag_omega" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| tag_omega) => `(tactic| (tag_unfold; kit_omega))
  | `(tactic| tag_omega [$hs,*]) => `(tactic| (tag_unfold; kit_omega [$hs,*]))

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

/-- `log2Below k n` is below `2 ^ k`. -/
theorem log2Below_lt : ∀ k n, LeanVM.Ram.Lang.Rewrite.log2Below k n < 2 ^ k
  | 0, n => by simp [LeanVM.Ram.Lang.Rewrite.log2Below]
  | k + 1, n => by
    have h1 := log2Below_lt k n
    have h2 := log2Below_lt k (n >>> 2 ^ k)
    rw [LeanVM.Ram.Lang.Rewrite.log2Below, pow_succ]
    split <;> omega

/-- The halvings of `log2Below` on a number below `2^64`, from width `2 ^ k`, `k ≤ 6`. -/
theorem log2Below_price_le {n : ℕ} (hn : n < 2 ^ 64) : ∀ k, k ≤ 6 →
    LeanVM.Ram.Lang.Rewrite.log2Below.c0.price k n ≤ 400 * k + 120
  | 0, _ => by
    have := op_eq0_le_word (a := 0) (by decide)
    rw [LeanVM.Ram.Lang.Rewrite.log2Below.c0.price_eq]
    simp only [Nat.rec_zero]
    kit_omega
  | k + 1, hk => by
    have hpk : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    have hs : n >>> 2 ^ k < 2 ^ 64 := (Nat.shiftRight_le n _).trans_lt hn
    have := op_eq0_le_word (a := k + 1) (by omega)
    have := op_le_word (o := .truncatedSubtract) (a := k + 1) (b := 1) (by omega) (by decide)
    have := op_shl_one_le_word (k := k) (by omega)
    have := op_le_word (o := .shiftRight) hn hpk
    have := op_eq0_le_word hs
    have := op_le_word (o := .add) hpk
      ((log2Below_lt k (n >>> 2 ^ k)).trans hpk)
    have ih₁ := log2Below_price_le hn k (by omega)
    have ih₂ := log2Below_price_le hs k (by omega)
    rw [LeanVM.Ram.Lang.Rewrite.log2Below.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    split <;> kit_omega

/-- The width search of `log2Width` on a number below `2 ^ 2 ^ t` stops by `t`. -/
theorem log2Width_le {t m : ℕ} (hm : m < 2 ^ 2 ^ t) : ∀ fuel k, k ≤ t →
    LeanVM.Ram.Lang.Rewrite.log2Width m k fuel ≤ t
  | 0, k, hk => by simpa [LeanVM.Ram.Lang.Rewrite.log2Width] using hk
  | fuel + 1, k, hk => by
    rw [LeanVM.Ram.Lang.Rewrite.log2Width]
    split
    · exact hk
    · rename_i h
      have : k < t := by
        by_contra hkt
        have ht : k = t := by omega
        subst ht
        exact h (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hm)
      exact log2Width_le hm fuel (k + 1) (by omega)

/-- The width search of `log2Width` on a number below `2 ^ 2 ^ t`, `t ≤ 6`, from `k ≤ t`. -/
theorem log2Width_price_le {t m : ℕ} (ht : t ≤ 6) (hm : m < 2 ^ 2 ^ t) :
    ∀ fuel k, k ≤ t → fuel < 2 ^ 64 →
      LeanVM.Ram.Lang.Rewrite.log2Width.c0.price m k fuel ≤ 320 * (t + 1 - k) + 120
  | 0, k, hk, _ => by
    have := op_eq0_le_word (a := 0) (by decide)
    rw [LeanVM.Ram.Lang.Rewrite.log2Width.c0.price_eq]
    simp only [Nat.rec_zero]
    kit_omega
  | fuel + 1, k, hk, hf => by
    have hm64 : m < 2 ^ 64 :=
      hm.trans_le (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) ht))
    have hpk : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    have := op_eq0_le_word hf
    have := op_le_word (o := .truncatedSubtract) hf (b := 1) (by decide)
    have := op_shl_one_le_word (k := k) (by omega)
    have := op_le_word (o := .shiftRight) hm64 hpk
    have := op_eq0_le_word ((Nat.shiftRight_le m (2 ^ k)).trans_lt hm64)
    have := op_le_word (o := .add) (a := k) (b := 1) (by omega) (by decide)
    rw [LeanVM.Ram.Lang.Rewrite.log2Width.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    split
    · kit_omega
    · rename_i h
      have : k < t := by
        by_contra hkt
        have ht : k = t := by omega
        subst ht
        exact h (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hm)
      have ih := log2Width_price_le ht hm fuel (k + 1) (by omega) (by omega)
      kit_omega

/-- **`Nat.log2` of a number below `2 ^ 2 ^ t`, `t ≤ 6`**, as the compiler runs it
(`log2Fast`): the width search, then the halvings. -/
theorem log2Fast_price_le_of {t m : ℕ} (ht : t ≤ 6) (hm : m < 2 ^ 2 ^ t) :
    LeanVM.Ram.Lang.Rewrite.log2Width.c0.price m 0 m + call 3 +
      LeanVM.Ram.Lang.Rewrite.log2Below.c0.price (LeanVM.Ram.Lang.Rewrite.log2Width m 0 m) m +
      call 2 ≤ 720 * t + 680 := by
  have hm64 : m < 2 ^ 64 :=
    hm.trans_le (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) ht))
  have h1 := log2Width_price_le ht hm m 0 (by omega) hm64
  have h3 := log2Width_le hm m 0 (by omega)
  have h2 := log2Below_price_le hm64 _ (h3.trans ht)
  kit_omega

/-- The width search of `Nat.log2` on a number below `2^64`, as the compiler runs it. -/
theorem log2Width_price_le0 {m : ℕ} (hm : m < 2 ^ 64) :
    LeanVM.Ram.Lang.Rewrite.log2Width.c0.price m 0 m ≤ 2360 :=
  log2Width_price_le (t := 6) le_rfl hm m 0 (by omega) hm

/-- The halvings of `Nat.log2` on a number below `2^64`, as the compiler runs it. -/
theorem log2Below_price_le0 {m : ℕ} (hm : m < 2 ^ 64) :
    LeanVM.Ram.Lang.Rewrite.log2Below.c0.price (LeanVM.Ram.Lang.Rewrite.log2Width m 0 m) m ≤
      2520 := by
  have := log2Width_le (t := 6) hm m 0 (by omega)
  have := log2Below_price_le hm _ this
  omega

/-- **`Nat.log2` of a number below `2^64`**, as the compiler runs it. -/
theorem log2Fast_price_le {m : ℕ} (hm : m < 2 ^ 64) :
    LeanVM.Ram.Lang.Rewrite.log2Width.c0.price m 0 m + call 3 +
      LeanVM.Ram.Lang.Rewrite.log2Below.c0.price (LeanVM.Ram.Lang.Rewrite.log2Width m 0 m) m +
      call 2 ≤ 5000 :=
  (log2Fast_price_le_of (t := 6) le_rfl hm).trans (by omega)

/-- An element's price with its closure's `k ≤ cap` captured values. -/
theorem add_capture_le {x c k : ℕ} (h : x ≤ c) (hk : k ≤ cap := by decide) :
    x + capture k ≤ c + capture cap := by
  unfold capture
  have := Nat.mul_le_mul_left (5 * A + 2) hk
  omega

/-! ## Skeletons -/

/-- The shapes `(height, width)` of a skeleton's commitments, in order: the roots its replay
appends. -/
def commitShapes : List LeanVM.Protocol.EndToEnd.Sound.Op → List (ℕ × ℕ)
  | [] => []
  | .commit h w :: sk => (h, w) :: commitShapes sk
  | _ :: sk => commitShapes sk

end

end LeanVM.Ram.Price.Ext
