/-
  LeanVM.Frontend.Lower.Eval

  Compile-time evaluation: what an expression is worth before anything runs
  (`crates/zkdsl_compiler/src/lower/eval.rs` at leanVM `bf12670566`). Queries emit nothing and
  change no state.
-/

module

public import LeanVM.Frontend.Lower.Base

/-!
# Compile-time evaluation

`eval` computes every reading an expression has, from one walk: its integer (a size, an index, a
bound, an exponent), its field element (a value, where `+` is `XOR`), and the address `base·g^exp`
the compiler tracks. The position of a use picks the reading.
-/

namespace LeanVM.Frontend.Lower

open LeanVM.Frontend.Source

@[expose] public section

/-- `n` is a power of two. -/
def isPow2 (n : Nat) : Bool := n != 0 && n &&& (n - 1) == 0

/-- `a·b` in the `GAddr` representation: exponents add, at most one factor based (`gmul`). -/
def gmul (a b : GAddr) : Option GAddr := do
  let base ← match a.base, b.base with
    | none, x => some x
    | x, none => some x
    | some _, some _ => none
  let exp := a.exp + b.exp
  if exp ≥ u128Bound then none
  some { base, exp, run := a.run.orElse fun _ => b.run }

/-- The integer reading `n`: also the field element its bits spell. -/
def Known.ofInt (n : Nat) : Known := { int := some n, field := some (W.ofNat n) }

/-- The constant `g^exp`: its field element and its address. -/
def Known.ofGpow (exp : Nat) : Known := { field := some (gPow exp), addr := some { base := none, exp } }

/-- `checked_pow` in `u128`. -/
def checkedPowU128 (b e : Nat) : Option Nat := checkedPow128 b e

/-- The `k ≤ FOLD_MAX` with `g^k = c`, by its low limb, built once. -/
def smallGpowTable : Std.HashMap UInt64 Nat := Id.run do
  let mut m : Std.HashMap UInt64 Nat := {}
  let mut p : LeanVM.Parameters.K := 1
  for k in [0:foldMax + 1] do
    let c := (W.ofK p).c0
    if !m.contains c then m := m.insert c k
    p := p * LeanVM.Parameters.g
  return m

/-- The `k ≤ FOLD_MAX` with `g^k = c`, if there is one (`small_gpow`). -/
def smallGpow (c : W) : Option Nat := do
  let c0 ← c.asBase
  smallGpowTable[c0]?

/-- If `e` is `NAME[i]` for a constant array `NAME`, its element (`const_array_elem`). The index's
reading comes from `eval`, passed in. -/
def constArrayElem (tryIndex : Expr → M (Option Nat)) (e : Expr) : M (Option W) := do
  match e with
  | .index (.var v) idx =>
      match (← read).constArrays[v]? with
      | some a =>
          let some i ← tryIndex idx | return none
          match a[i]? with
          | some x => return some x
          | none => fail s!"const array `{v}` index {i} out of bounds (len {a.size})"
      | none => return none
  | _ => return none

/-- If `e` is `len(NAME)` for a constant array `NAME`, its length (`const_len`). -/
def constLen (e : Expr) : M (Option Nat) := do
  match e with
  | .call "len" [.var v] => return ((← read).constArrays[v]?).map (·.size)
  | _ => return none

mutual
/-- Every reading of `e` (`eval`). -/
partial def eval (e : Expr) : M Known := do
  match e with
  | .lit n =>
      let k := Known.ofInt n
      return { k with addr := if isPow2 n && n < 2 ^ 64 then some { base := none, exp := Nat.log2 n } else none }
  | .gen => return Known.ofGpow 1
  | .gpow k => return Known.ofGpow k
  | .genPow x =>
      match (← eval x).int with
      | some k => return if k < u32Bound then Known.ofGpow k else {}
      | none => return {}
  | .var v =>
      let some b := (← get).scope.names[v]? | return {}
      let int := b.int
      match b.val with
      | .fconst c => return { int, field := some c }
      | .gaddr ga => return { int, field := if ga.base.isNone then some (gPow ga.exp) else none, addr := some ga }
      | .scalar c => return { int, addr := some { base := some c, exp := 0 } }
      | .stack .. => return { int }
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b =>
      let x ← eval a
      let y ← eval b
      match e with
      | .div .. => if y.int == some 0 then fail "compile-time division by zero"
      | .mod .. => if y.int == some 0 then fail "compile-time modulo by zero"
      | _ => pure ()
      let int : Option Nat := do
        let n ← x.int
        let m ← y.int
        match e with
        | .add .. => if n + m < u128Bound then some (n + m) else none
        | .sub .. => if m ≤ n then some (n - m) else none
        | .mul .. => if n * m < u128Bound then some (n * m) else none
        | .div .. => some (n / m)
        | _ => some (n % m)
      let field : Option W := match e with
        | .add .. => do let f ← x.field; let g ← y.field; some (f + g)
        | .mul .. => do let f ← x.field; let g ← y.field; some (f * g)
        | _ => none
      let addr : Option GAddr := match e with
        | .mul .. => do let p ← x.addr; let q ← y.addr; gmul p q
        | _ => none
      return { int, field, addr }
  | .pow b x =>
      let base ← eval b
      let exp := (← eval x).int.bind fun n => if n < u32Bound then some n else none
      return {
        int := do let n ← base.int; let k ← exp; checkedPowU128 n k
        field := do let f ← base.field; let k ← exp; some (fieldPow f k) }
  | .index .. =>
      match ← constArrayElem tryConstIndex e with
      | some v => return { int := some v.toNat, field := some v }
      | none => return {}
  | .call "const" [a] =>
      checkConstLeaves a
      match (← eval a).int with
      | some n => return Known.ofInt n
      | none => return {}
  | .call .. =>
      match ← constLen e with
      | some n => return Known.ofInt n
      | none => return {}
  | _ => return {}

/-- A compile-time integer index, below `2^32` (`try_const_index`). -/
partial def tryConstIndex (idx : Expr) : M (Option Nat) := do
  match (← eval idx).int with
  | some k => return if k < u32Bound then some k else none
  | none => return none

/-- The leaves of a `const(...)` mean one number each (`check_const_leaves`). -/
partial def checkConstLeaves (e : Expr) : M Unit := do
  match e with
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .pow a b =>
      checkConstLeaves a
      checkConstLeaves b
  | .call "const" [a] => checkConstLeaves a
  | leaf =>
      if let some (n, f) := (← eval leaf).diverging then
        fail s!"const(...) reads its operators as integer arithmetic, but it cannot reinterpret \
`{leaf.debug}`, which is the integer {n} and the value {hexAlt f.c1.toNat}:{hexAlt f.c0.toNat}: two different \
numbers. Bind it in one regime and name that one"
end

/-- A compile-time integer (`try_const_int`). -/
def tryConstInt (e : Expr) : M (Option Nat) := return (← eval e).int

/-- The address the compiler tracks (`gaddr_of`). -/
def gaddrOf (e : Expr) : M (Option GAddr) := return (← eval e).addr

/-- A compile-time field constant (`try_field_const`). -/
def tryFieldConst (e : Expr) : M (Option W) := return (← eval e).field

/-- A stack index or compile-time slice bound, required (`const_index`). -/
def constIndex (idx : Expr) : M Nat := do
  let some k ← tryConstInt idx | fail s!"a StackBuf index must be a compile-time integer, got `{idx.debug}`"
  if k ≥ u32Bound then fail s!"stack index {k} does not fit in u32"
  return k

/-- The exponent of `GEN ** e`, required (`gpow_exp`). -/
def gpowExp (e : Expr) : M Nat := do
  let some k ← tryConstIndex e | fail s!"`GEN ** e` needs a compile-time integer exponent, got `{e.debug}`"
  return k

/-- The surviving operand of `a + b` when the other is a compile-time zero (`add_identity`). -/
def addIdentity (a b : Expr) : M (Option Expr) := do
  if (← tryFieldConst a) == some W.zero then return some b
  return if (← tryFieldConst b) == some W.zero then some a else none

/-- The surviving operand of `a * b` when the other is a compile-time one (`mul_identity`). -/
def mulIdentity (a b : Expr) : M (Option Expr) := do
  if (← tryFieldConst a) == some W.one then return some b
  return if (← tryFieldConst b) == some W.one then some a else none

/-- A trivial compile-time constant (`try_lit`). -/
def tryLit (e : Expr) : M (Option Nat) := do
  match e with
  | .lit n => return if n < 2 ^ 64 then some n else none
  | .var v =>
      match ((← get).scope.names[v]?).bind (·.int) with
      | some n => return if n < 2 ^ 64 then some n else none
      | none => return none
  | .gpow 0 => return some 1
  | _ => return none

/-- The exponent of a constant g-power small enough for a `β` immediate (`const_gpow`). -/
def constGpow (e : Expr) : M (Option Nat) := do
  let k ← eval e
  if let some { base := none, exp, .. } := k.addr then
    if exp ≤ foldMax then return some exp
  let some n := k.int | return none
  if !isPow2 n || n ≥ 2 ^ 64 then return none
  let j := Nat.log2 n
  let some f := k.field | return none
  return if j ≤ foldMax && f == gPow j then some j else none

end
end LeanVM.Frontend.Lower
