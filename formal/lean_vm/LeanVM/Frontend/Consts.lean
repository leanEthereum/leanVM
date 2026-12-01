/-
  LeanVM.Frontend.Consts

  The zkDSL parser's parse-time constants: integer and field constant evaluation, range bounds,
  and the textual substitution of placeholders and scalar global constants.
-/

module

public import Std.Data.HashMap
public import LeanVM.Guest.Word
public import LeanVM.Frontend.ParseExpr

/-!
# Parse-time constants

Five syntactic positions demand a literal before lowering runs: a buffer size, a `StackBuf`
parameter size, a `mul_range` bound, a range-check bound and a `match` range. That is why a host's
placeholder and a scalar global constant are substituted into the text (`applyReplacements`) rather
than bound.

A global constant is read as an integer first (`evalConstInt`, by `Expr.constInt`), which makes a
derived size right; one that is no integer expression is read in the field (`parseConst`: literals,
`GEN`, `GEN ** k`, `+` and `*`) and substituted as the decimal its limbs spell (`f128Value`).
-/

namespace LeanVM.Frontend

open LeanVM.Guest LeanVM.Guest.Source Str LeanVM.Parameters

public section

/-- A compile-time integer constant expression's value (`eval_const_int`). -/
def evalConstInt (s : String) : Except String Nat :=
  match (parseExpr s).toOption.bind Expr.constInt with
  | some n => pure n
  | none => throw s!"not a compile-time integer constant expression: `{trim s}`"

/-- Whether `e` is literals under integer operators only, so that failing to fold it is an
overflow, a negative intermediate or a division by zero (`is_int_arith`). -/
def _root_.LeanVM.Guest.Source.Expr.isIntArith : Expr → Bool
  | .lit _ => true
  | .add a b | .sub a b | .mul a b | .div a b | .fdiv a b | .mod a b | .pow a b =>
      a.isIntArith && b.isIntArith
  | .call "const" [a] => a.isIntArith
  | _ => false

/-- The field element of a constant expression: literals, `GEN`, `GEN ** k`, `+` and `*`. -/
def _root_.LeanVM.Guest.Source.Expr.evalField : Expr → Except String E
  | .lit n => pure (litField n)
  | .gen => pure (gpowE 1)
  | .gpow k => pure (gpowE k)
  | .add a b => return (← a.evalField) + (← b.evalField)
  | .mul a b => return (← a.evalField) * (← b.evalField)
  | other => throw s!"not a constant expression: `{other.debug}`"

/-- A compile-time field constant (`parse_const`). -/
def parseConst (s : String) : Except String E := do
  (← parseExpr s).evalField

/-- The integer whose bits spell a word's limbs, substituted as its decimal literal (`f128_literal`). -/
def f128Value (v : E) : Nat :=
  let (c0, c1) := limbsOf v
  c0 + 2 ^ 64 * c1

/-- A range bound's exponent: a compile-time power of `GEN`, `1`, a literal `2^k` (`g` is `x`),
`GEN` or `GEN ** k` (`gpow_bound`). -/
def gpowBound : Expr → Except String Nat
  | .lit n => if n != 0 && n &&& (n - 1) == 0 && n < 2 ^ 64 then pure n.log2
      else throw s!"a range bound must be a power of GEN (`1`, `GEN`, or `GEN ** k`), got \
          `{(Expr.lit n).debug}`"
  | .gen => pure 1
  | .gpow k => if k < 2 ^ 64 then pure k else throw s!"bound exponent {k} does not fit in u64"
  | other => throw s!"a range bound must be a power of GEN (`1`, `GEN`, or `GEN ** k`), got \
      `{other.debug}`"

/-- `gpowBound` of a parsed expression (`parse_gpow_bound`). -/
def parseGpowBound (s : String) : Except String Nat := do
  gpowBound (← parseExpr s)

/-- Substitute identifier-level replacements into source text (`apply_replacements`): each maximal
run of name characters outside a string literal that is a key becomes its value. A string literal
ends with its line. -/
def applyReplacements (src : String) (reps : Std.HashMap String String) : String := Id.run do
  if reps.isEmpty then return src
  -- `src` up to `copied` is in `out`; the current run of name characters starts at `word`.
  let mut out := ""
  let mut copied := 0
  let mut word := 0
  let mut inStr := false
  for i in [0:src.utf8ByteSize + 1] do
    let c := byteAt src i
    if i < src.utf8ByteSize && isWordByte c then continue
    if word < i && !inStr then
      if let some v := reps.get? (sub src word i) then
        out := out ++ sub src copied word ++ v
        copied := i
    word := i + 1
    if c == '"'.toUInt8 then inStr := !inStr
    else if c == '\n'.toUInt8 then inStr := false
  return out ++ drop src copied

end
end LeanVM.Frontend
