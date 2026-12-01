/-
  LeanVM.Frontend.Lower.Ast

  What the back end reads of the source AST beyond `Frontend.Source` and the parser's `Debug`
  text of an expression (`Source.Expr.debug`): the few syntactic questions `lower.rs` asks of a
  body (`crates/zkdsl_compiler/src/{ast,lower}.rs` at leanVM `bf12670566`).
-/

module

public import LeanVM.Frontend.ParseExpr

namespace LeanVM.Frontend.Source

@[expose] public section

/-- A string as Rust's `Debug` writes it (`Str.debug`, the parser's). -/
def debugStr (s : String) : String := LeanVM.Frontend.Str.debug s

/-- The physical shapes of a function's parameters (`Func::param_shapes`). -/
def Func.paramShapes (f : Func) : List Shape := f.params.map (·.shape)

mutual
/-- `has_return`: a `return` of this function in the block, `if` and `unroll` bodies included and
a `mul_range` body not. -/
def Stmt.hasReturn : Stmt → Bool
  | .mk _ (.ret _) => true
  | .mk _ (.ite _ _ _ thn els _) => Stmt.hasReturnList thn || Stmt.hasReturnList els
  | .mk _ (.unroll _ _ _ body) => Stmt.hasReturnList body
  | _ => false

/-- `has_return` over a block. -/
def Stmt.hasReturnList : List Stmt → Bool
  | [] => false
  | s :: ss => Stmt.hasReturn s || Stmt.hasReturnList ss
end

end
end LeanVM.Frontend.Source

namespace LeanVM.Frontend.Lower

open LeanVM.Frontend.Source

@[expose] public section

/-- Rust's `{:#x}` of a 64-bit word. -/
def hexAlt (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- `calls_or_allocates`: evaluating `e` calls a function or allocates. -/
def callsOrAllocates : Expr → Bool
  | .call .. | .heapBuf _ | .heapBufDyn _ | .stackBuf _ | .list _ | .listComp .. => true
  | .add a b | .mul a b | .sub a b | .div a b | .fdiv a b | .mod a b | .index a b | .pow a b =>
      callsOrAllocates a || callsOrAllocates b
  | .slice a lo hi => callsOrAllocates a || callsOrAllocates lo || callsOrAllocates hi
  | .genPow x => callsOrAllocates x
  | .lit _ | .gen | .gpow _ | .var _ => false

/-- `plus_k`: the literal `k` when `hi` is syntactically `lo + k`, either operand order. -/
def plusK (lo hi : Expr) : Option Nat :=
  match hi with
  | .add (.lit k) other => if other == lo then some k else
      match other with
      | .lit k' => if Expr.lit k == lo then some k' else none
      | _ => none
  | .add other (.lit k) => if other == lo then some k else none
  | _ => none

/-- `split_tail_return`: an inlinable body split at its single tail return, the statements before
it each inline-safe, the return's line and values. -/
def splitTailReturnLine (body : List Stmt) : Option (List Stmt × Nat × List Expr) :=
  match body.getLast? with
  | some (.mk l (.ret es)) =>
      if Stmt.inlineSafeList body.dropLast then some (body.dropLast, l, es) else none
  | _ => none

end
end LeanVM.Frontend.Lower
