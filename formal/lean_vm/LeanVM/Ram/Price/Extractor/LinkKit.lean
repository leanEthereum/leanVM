module

public import LeanVM.Ram.Extractor.CompiledSponge
public import LeanVM.Ram.Price.Extractor.Kit

/-!
# Compiled prices within the models: the kit

The links `f.price args ≤ fooM shape` (`Price/Extractor/Link*.lean`) bound a compiled function's
price (`ram_compile`'s `f.price`, by its recurrence `f.price_eq`) by its model
(`Price/Extractor/*.lean`), following the code:

* a scalar primitive on numbers below `2^64` costs at most `word` (`op_le_word'`, `<<<` with a
  result below `2^64`: `op_shl_le_word'`); `bound_ops` adds that bound for every primitive of the
  goal, its operands' bounds by `omega` from the context;
* a library loop compiled once (`Rewrite.ofFnFrom`, `List.foldl`, `List.map`, `List.range`) costs
  at most its rounds' elements and the model's `step` each, and its last round
  (`ofFnFrom_le'`, `foldl_le'`, `map_le'`, `rangeLoop_le'`): with the call and the closure at its call
  site, the model's `loop`.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price LeanVM.Ram.Auto
open LeanVM.Cost (PrimitiveOperation)
open LeanVM.Machine (Op limbs)

public section

/-! ## Primitives -/

theorem op_le_word' {o : PrimitiveOperation} {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (ho : o ≠ .shiftLeft) : op o a b ≤ word :=
  Price.op_le_word (Price.opBody_le_word ha hb ho)

theorem op_shl_le_word' {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hr : a <<< b < 2 ^ 64) :
    op .shiftLeft a b ≤ word :=
  Price.op_le_word (Price.opPrice_le_four (o := .shiftLeft) (by omega) (by omega)
    (by simp only [Op.eval]; omega))

theorem op_shl_one_le_word {k : ℕ} (hk : k < 64) : op .shiftLeft 1 k ≤ word :=
  op_shl_le_word' (by omega) (by omega)
    (by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by omega) hk)

end

end LeanVM.Ram.Price.Ext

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
/-- `bound_ops`: for every scalar primitive `op o a b` of the goal, the hypothesis
`op o a b ≤ word`, its operands below `2^64` by `omega` from the context (a shift's result too);
then `op o a b` generalized (`omega` would evaluate a closed one). -/
elab "bound_ops" : tactic => withMainContext do
  let ops := LeanVM.Ram.Price.Ext.opsOf (← instantiateMVars (← getMainTarget)) #[]
  for e in ops do
    let ty ← mkAppM ``LE.le #[e, mkConst ``LeanVM.Ram.Price.word]
    let stx ← Term.exprToSyntax ty
    try
      Term.withoutErrToSorry <| evalTactic (← `(tactic| have : $stx := by
        first
        | (apply LeanVM.Ram.Price.Ext.op_le_word' <;> first | omega | decide)
        | (apply LeanVM.Ram.Price.Ext.op_shl_one_le_word; omega)
        | (apply LeanVM.Ram.Price.Ext.op_shl_le_word' <;> omega)))
    catch _ => throwError "bound_ops: no bound for{indentExpr e}"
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

open LeanVM.Ram.Price LeanVM.Ram.Auto
open LeanVM.Cost (PrimitiveOperation)

@[expose] public section

/-! ## `Array.ofFn` -/

/-- A loop's round, beyond its element's price and the model's `step`: the closure's captured
values, a cell's fields, two more arguments. -/
def room : ℕ := capture cap + fields 2 + 8 * A

/-- The last round of a loop: the test, the dispatch, the body. -/
def last : ℕ := word + case + body

theorem length_ofFnFrom' {α : Type} {n : ℕ} (f : Fin n → α) :
    (LeanVM.Cost.Rewrite.ofFnFrom f 0).length = n := by
  rw [LeanVM.Cost.Rewrite.ofFnFrom_eq f n 0 (by omega)]
  simp

/-- `Rewrite.ofFnFrom f 0` (`Array.ofFn`'s list), entry `i` costing at most `g i` and the
closure's captured values. -/
theorem ofFnFrom_le' {α : Type} {n : ℕ} (hn : n < 2 ^ 64) (f : Fin n → α) (pf : Fin n → ℕ)
    (g : ℕ → ℕ) (h : ∀ i : Fin n, pf i ≤ g i + room) :
    LeanVM.Cost.Rewrite.ofFnFrom.c0.price f pf 0 ≤ sumTo (fun i ↦ g i + step) n + last := by
  suffices ∀ k i, n - i = k → i ≤ n →
      LeanVM.Cost.Rewrite.ofFnFrom.c0.price f pf i + sumTo (fun i ↦ g i + step) i ≤
        sumTo (fun i ↦ g i + step) n + last from by
    have := this n 0 (by omega) (by omega)
    simp only [sumTo] at this
    omega
  intro k
  induction k with
  | zero =>
    intro i hi hin
    obtain rfl : i = n := by omega
    rw [LeanVM.Cost.Rewrite.ofFnFrom.c0.price_eq]
    simp only [lt_irrefl, ↓reduceDIte]
    bound_ops
    unfold last
    omega
  | succ k ih =>
    intro i hi hin
    have := ih (i + 1) (by omega) (by omega)
    have hp := h ⟨i, by omega⟩
    rw [LeanVM.Cost.Rewrite.ofFnFrom.c0.price_eq]
    simp only [show i < n by omega, show n - (i + 1) < n - i by omega, ↓reduceDIte, ↓reduceIte]
    bound_ops
    simp only [sumTo] at this
    unfold step lam last room at *
    simp only [Price.apply, Price.capture, Price.fields] at *
    omega

/-- `Rewrite.ofFnFrom f 0`, every entry costing at most `c`. -/
theorem ofFnFrom_le_const {α : Type} {n : ℕ} (hn : n < 2 ^ 64) (f : Fin n → α) (pf : Fin n → ℕ)
    {c : ℕ} (h : ∀ i : Fin n, pf i ≤ c + room) :
    LeanVM.Cost.Rewrite.ofFnFrom.c0.price f pf 0 ≤ n * (c + step) + last := by
  have := ofFnFrom_le' hn f pf (fun _ ↦ c) h
  rwa [sumTo_const] at this

/-! ## Lists -/

theorem sum_map_range (g : ℕ → ℕ) : ∀ n, ((List.range n).map g).sum = sumTo g n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_map_range g n]
    simp [sumTo]

/-- `List.foldl`, the element `x` costing at most `g x` and the closure's captured values. -/
theorem foldl_le' {α β : Type} (f : α → β → α) (pf : α → β → ℕ) (g : β → ℕ) :
    ∀ (l : List β) (init : α), (∀ acc x, x ∈ l → pf acc x ≤ g x + room) →
      LeanVM.Ram.Library.listFoldl.price f pf init l ≤ (l.map fun x ↦ g x + step).sum + (case + body)
  | [], _, _ => by rw [LeanVM.Ram.Library.listFoldl.price_nil]; simp
  | x :: l, init, h => by
    have := foldl_le' f pf g l (f init x) fun acc y hy ↦ h acc y (List.mem_cons_of_mem _ hy)
    have hx := h init x List.mem_cons_self
    rw [LeanVM.Ram.Library.listFoldl.price_cons, List.map_cons, List.sum_cons]
    unfold step lam room at *
    simp only [Price.apply, Price.capture, Price.fields, Price.call, Price.ctor, A] at *
    omega

/-- `List.foldl`, every element costing at most `c`. -/
theorem foldl_le_const {α β : Type} (f : α → β → α) (pf : α → β → ℕ) {c : ℕ} (l : List β)
    (init : α) (h : ∀ acc x, pf acc x ≤ c + room) :
    LeanVM.Ram.Library.listFoldl.price f pf init l ≤ l.length * (c + step) + (case + body) := by
  have := foldl_le' f pf (fun _ ↦ c) l init fun acc x _ ↦ h acc x
  simpa using this

/-- `List.map`, every element costing at most `c`. -/
theorem map_le' {α β : Type} (f : α → β) (pf : α → ℕ) {c : ℕ} (h : ∀ x, pf x ≤ c + room) :
    ∀ l : List α, List.map.c0.price f pf l ≤ l.length * (c + step) + (case + body)
  | [] => by rw [List.map.c0.price_nil]; simp
  | x :: l => by
    have := map_le' f pf h l
    have hx := h x
    have e : pf x + apply 1 + call 2 + ctor 2 + fields 2 + case + body ≤ c + step := by
      simp only [step, lam, room, cap, Price.word, Price.fetch, Price.put, Price.leaf,
        Price.case, Price.body, Price.apply, Price.capture, Price.fields, Price.call, Price.ctor,
        A] at hx ⊢
      omega
    rw [List.map.c0.price_cons, List.length_cons, Nat.succ_mul]
    omega

/-- `List.range n`'s loop. -/
theorem rangeLoop_le' {n : ℕ} (hn : n < 2 ^ 64) (acc : List ℕ) :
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

end

/-- The constructs' prices and the kit's as numerals (`A = 3`), the loops in closed form, at every
hypothesis and the goal. -/
macro "link_norm" : tactic => `(tactic| simp only [Price.word, Price.fetch, Price.put,
  Price.leaf, Price.ctor, Price.closure, Price.field, Price.letIn, Price.fields, Price.case,
  Price.call, Price.body, Price.capture, Price.apply, Price.arrSize, Price.arrGet,
  Price.arrOfList, Price.arrToList, Price.arrReplicate, Price.kMul, A, cap, lam, natCase, step,
  stop, kmul, kInv, testBit, get, eAdd, eMul, eEq, ofFn, loop, range, mapArr, room, last,
  Nat.reduceMul, Nat.reduceAdd, mulNumeralLeft] at *)

/-- `omega` after `gen_closed`. -/
macro "link_omega" : tactic => `(tactic| (gen_closed; omega))

end LeanVM.Ram.Price.Ext
