import LeanVM.Frontend.Parse

/-!
# The zkDSL parser

`LeanVM.Frontend.parse` on small programs, each the file `t.py` with its text from line 2. Each
rejection raises one of the parser's diagnostics, as `file:line: message`, and together they raise
every one but `match needs arguments`, which no input reaches. Each accepted program prints its
AST: its constant arrays, then each function and its statements, one per line, in the form
`Source.Expr.debug` prints an expression.
-/

open LeanVM.Frontend LeanVM.Frontend.Source

namespace LeanVMTests.Frontend.Parse

/-- `xs` bracketed, each printed by `f`. -/
def dlist {α} (f : α → String) : List α → String
  | [] => "[]"
  | x :: xs => "[" ++ xs.foldl (fun acc y => acc ++ ", " ++ f y) (f x) ++ "]"

/-- A shape. -/
def dshape : Shape → String
  | .scalar => "Scalar"
  | .stackBuf n => s!"StackBuf({n})"

mutual
/-- A statement. -/
partial def dstmt : Stmt → String
  | .mk l k => s!"Stmt \{ line: {l}, kind: {dkind k} }"

/-- A statement's kind. -/
partial def dkind : StmtKind → String
  | .let_ x e => s!"Let({Str.debug x}, {e.debug})"
  | .letTuple xs f args => s!"LetTuple({dlist Str.debug xs}, {Str.debug f}, {dlist Expr.debug args})"
  | .assertEq a b => s!"AssertEq({a.debug}, {b.debug})"
  | .assertNe a b => s!"AssertNe({a.debug}, {b.debug})"
  | .assertLt e (.const k) => s!"AssertLt({e.debug}, Const({k}))"
  | .assertLt e (.runtime b) => s!"AssertLt({e.debug}, Runtime({b.debug}))"
  | .call f args => s!"Call({Str.debug f}, {dlist Expr.debug args})"
  | .hintWitness d n => s!"HintWitness \{ dest: {d.debug}, name: {Str.debug n} }"
  | .letHintWitness n s => s!"LetHintWitness \{ name: {Str.debug n}, stream: {Str.debug s} }"
  | .print l v => s!"Print \{ label: {Str.debug l}, value: {v.debug} }"
  | .ite eq l r t e fc =>
    s!"If \{ eq: {eq}, lhs: {l.debug}, rhs: {r.debug}, then: {dlist dstmt t}, els: {dlist dstmt e}, force_const: {fc} }"
  | .match_ ts x arms => s!"Match \{ targets: {dlist Expr.debug ts}, x: {x.debug}, arms: {dlist Expr.debug arms} }"
  | .store a i v => s!"Store({a.debug}, {i.debug}, {v.debug})"
  | .for_ v lo (.const k) body => s!"For \{ var: {Str.debug v}, lo: {lo}, hi: Const({k}), body: {dlist dstmt body} }"
  | .for_ v lo (.runtime e) body =>
    s!"For \{ var: {Str.debug v}, lo: {lo}, hi: Runtime({e.debug}), body: {dlist dstmt body} }"
  | .unroll v lo hi body => s!"Unroll \{ var: {Str.debug v}, lo: {lo.debug}, hi: {hi.debug}, body: {dlist dstmt body} }"
  | .ret es => s!"Return({dlist Expr.debug es})"
  | .callIfNe a b f args => s!"CallIfNe({a.debug}, {b.debug}, {Str.debug f}, {dlist Expr.debug args})"
end

/-- A parameter. -/
def dparam (p : Param) : String :=
  let k := match p.kind with
    | .const => "Const"
    | .runtime s => s!"Runtime({dshape s})"
  s!"Param \{ name: {Str.debug p.name}, kind: {k} }"

/-- The parser's verdict on `src`, the file `t.py`, with the placeholders `reps`: its error, or
its AST. -/
def check (src : String) (reps : List (String × String) := []) : IO Unit :=
  match parse "t.py" src reps with
  | .error e => IO.println e
  | .ok p => do
    for (n, es) in p.constArrays do
      IO.println s!"{n} = {dlist (fun (a, b) => s!"E \{ c0: {a}, c1: {b} }") es}"
    for f in p.funcs do
      IO.println s!"Func \{ name: {Str.debug f.name}, params: {dlist dparam f.params}, return_shapes: {dlist dshape f.returnShapes}, inline: {f.inline} }"
      for s in f.body do
        IO.println s!"  {dstmt s}"

/-! ## Lines -/

/-- info: t.py: placeholder `N` contains a newline, `#` or `"`, which would reshape the line -/
#guard_msgs in
#eval check (reps := [("N", "1 # 2")]) "
def main():
    return N
"

/-- info: t.py:3: control character '\u{c}', which Python reads otherwise: a lone carriage return ends a line, a form feed restarts the indentation -/
#guard_msgs in
#eval check "
def main():
    x = 1\x0c
"

/-- info: t.py:3: a backslash, which Python reads as an escape: write a string literal as `"…"`, with no backslash, quote or prefix -/
#guard_msgs in
#eval check "
def main():
    print(\"a\\b\", 1)
"

/-- info: t.py:3: a `'`, which opens a string in Python: write a string literal as `"…"`, with no backslash, quote or prefix -/
#guard_msgs in
#eval check "
def main():
    print('a', 1)
"

/-- info: t.py:3: two string literals in a row, which Python reads as one (`"""` opens a triple-quoted one): write a string literal as `"…"`, with no backslash, quote or prefix -/
#guard_msgs in
#eval check "
def main():
    print(\"a\" \"b\", 1)
"

/-- info: t.py:3: a string prefix, which changes how Python reads the string (`f"{e}"` evaluates `e`): write a string literal as `"…"`, with no backslash, quote or prefix -/
#guard_msgs in
#eval check "
def main():
    print(f\"a\", 1)
"

/-- info: t.py:3: non-ASCII `é` outside a comment or string literal: Python reads a name NFKC-normalized -/
#guard_msgs in
#eval check "
def main():
    xé = 1
"

/-- info: t.py:3: a tab in the indentation: indent with spaces -/
#guard_msgs in
#eval check "
def main():
\t    return
"

/-- info: t.py:2: file imports are not supported (only the `snark_lib` stub): `import os` -/
#guard_msgs in
#eval check "
import os
"

/-- info: t.py:2: the `snark_lib` import must be `import snark_lib` or `from snark_lib import *`, unindented and alone on its line: `from snark_lib import f` -/
#guard_msgs in
#eval check "
from snark_lib import f
"

/-! ## Global constants -/

/-- info: t.py:2: unexpected indentation at top level: `N = 1` -/
#guard_msgs in
#eval check "
  N = 1
"

/-- info: t.py:2: top level: expected `def`, a global constant `NAME = value`, or the `snark_lib` import, got `N + 1` -/
#guard_msgs in
#eval check "
N + 1
"

/-- info: t.py:2: global constant name must be a plain identifier: `N[0]` -/
#guard_msgs in
#eval check "
N[0] = 1
"

/-- info: t.py:2: `__N`: a name may not begin with `__`, which is reserved for the names the compiler generates -/
#guard_msgs in
#eval check "
__N = 1
"

/-- info: t.py:3: global constant `N` is declared twice -/
#guard_msgs in
#eval check "
N = 1
N = 2
"

/-- info: t.py:2: `len` is a builtin, so a global constant of that name would be substituted into its own call sites. Rename it -/
#guard_msgs in
#eval check "
len = 3
"

/-- info: t.py:2: global constant `N`: `1 - 2` overflows a u128, goes negative or divides by zero -/
#guard_msgs in
#eval check "
N = 1 - 2
"

/-- info: t.py:2: global constant `N`: not a constant expression: `Var("x")` -/
#guard_msgs in
#eval check "
N = x
"

/-- info: t.py:2: global constant array `A`: `2 ** 200` overflows a u128, goes negative or divides by zero -/
#guard_msgs in
#eval check "
A = [1, 2 ** 200]
"

/-- info: t.py:2: global constant array `A`: not a constant expression: `Var("x")` -/
#guard_msgs in
#eval check "
A = [1, x]
"

/-! ## Functions -/

/-- info: t.py:2: unknown decorator `@noinline` (only `@inline`) -/
#guard_msgs in
#eval check "
@noinline
def f():
    return
"

/-- info: t.py:4: `@inline` must precede a `def` -/
#guard_msgs in
#eval check "
def main():
    return
@inline
"

/-- info: t.py:4: expected `def`, got `N = 1` -/
#guard_msgs in
#eval check "
def main():
    return
N = 1
"

/-- info: t.py:2: function header needs `:` -/
#guard_msgs in
#eval check "
def main()
    return
"

/-- info: t.py:2: function header needs `(` -/
#guard_msgs in
#eval check "
def main:
    return
"

/-- info: t.py:2: function header needs `)` after `(` -/
#guard_msgs in
#eval check "
def main(:
    return
"

/-- info: t.py:2: function name `f-g` is not a plain identifier. A top-level constant's name is reserved, and is substituted before parsing, so a function may not reuse one -/
#guard_msgs in
#eval check "
def f-g():
    return
"

/-- info: t.py:2: `def f`: empty parameter (a trailing comma?) -/
#guard_msgs in
#eval check "
def f(a,):
    return
"

/-- info: t.py:2: unsupported parameter annotation `int` (`Const`, or `StackBuf(n)` to pass a run of cells) -/
#guard_msgs in
#eval check "
def f(a: int):
    return
"

/-- info: t.py:2: `def f`: StackBuf parameter size: not a compile-time integer constant expression: `n` -/
#guard_msgs in
#eval check "
def f(a: StackBuf(n)):
    return
"

/-- info: t.py:2: `def f`: StackBuf(4294967296) is too large -/
#guard_msgs in
#eval check "
def f(a: StackBuf(4294967296)):
    return
"

/-- info: t.py:2: `def f`: a StackBuf parameter needs at least one cell -/
#guard_msgs in
#eval check "
def f(a: StackBuf(0)):
    return
"

/-- info: t.py:2: `1` is not a valid parameter name: a name must be a plain identifier. A top-level constant's name is reserved, and is substituted before parsing, so a parameter or local may not reuse one. -/
#guard_msgs in
#eval check "
def f(1):
    return
"

/-- info: t.py:2: `GEN` is the generator wherever it stands, so a parameter name called `GEN` would never be read, where Python reads it from then on. Rename it -/
#guard_msgs in
#eval check "
def f(GEN):
    return
"

/-- info: t.py:2: parameter `a` is declared twice -/
#guard_msgs in
#eval check "
def f(a, a):
    return
"

/-- info: t.py:2: `def f`: `k` is a Const parameter, substituted as a literal into the body, so it cannot be rebound inside an `if` or an `unroll`; bind a new name -/
#guard_msgs in
#eval check "
def f(k: Const):
    if k == 1:
        k = 2
    return k
"

/-- info: t.py:4: function `f` is defined twice -/
#guard_msgs in
#eval check "
def f():
    return
def f():
    return
"

/-- info: t.py:2: function name `f__g` may not contain `__`, which is reserved for the names the compiler generates (a loop helper, a `Const` specialization) -/
#guard_msgs in
#eval check "
def f__g():
    return
"

/-- info: t.py:2: `len` is a builtin, so a function of that name could never be called: the builtin takes every call site. Rename it -/
#guard_msgs in
#eval check "
def len():
    return
"

/-- info: t.py:3: `A` is a top-level constant array, so the name is reserved: rename the function -/
#guard_msgs in
#eval check "
A = [1]
def A():
    return
"

/-! ## Blocks -/

/-- info: t.py:3: expected an indented block -/
#guard_msgs in
#eval check "
def main():
return
"

/-- info: t.py:4: inconsistent indentation -/
#guard_msgs in
#eval check "
def main():
    x = 1
        return
"

/-! ## Loops -/

/-- info: t.py:3: `for` needs `:` -/
#guard_msgs in
#eval check "
def main():
    for i in unroll(0, 2)
        print(i)
"

/-- info: t.py:3: `for` needs `in` -/
#guard_msgs in
#eval check "
def main():
    for i unroll(0, 2):
        print(i)
"

/-- info: t.py:3: unroll needs `a, b` (compile-time integers) -/
#guard_msgs in
#eval check "
def main():
    for i in unroll(2):
        print(i)
"

/-- info: t.py:3: the `unroll` counter `i` is substituted as a literal into each copy of the body, so it cannot be rebound inside an `if` or an `unroll`; bind a new name -/
#guard_msgs in
#eval check "
def main():
    for i in unroll(0, 2):
        if i == 0:
            i = 1
"

/-- info: t.py:3: `for` needs `mul_range(start, stop)` or `unroll(a, b)` -/
#guard_msgs in
#eval check "
def main():
    for i in range(0, 2):
        print(i)
"

/-- info: t.py:3: mul_range needs `start, stop` -/
#guard_msgs in
#eval check "
def main():
    for i in mul_range(1):
        print(i)
"

/-- info: t.py:3: mul_range: start GEN**3 must not exceed stop GEN**1 -/
#guard_msgs in
#eval check "
def main():
    for i in mul_range(GEN ** 3, GEN):
        print(i)
"

/-- info: t.py:3: mul_range stop bound `10` is not a power of GEN, so the multiplicative walk never reaches it: write `GEN ** k` -/
#guard_msgs in
#eval check "
def main():
    for i in mul_range(1, 10):
        print(i)
"

/-- info: t.py:3: a range bound must be a power of GEN (`1`, `GEN`, or `GEN ** k`), got `Lit(3)` -/
#guard_msgs in
#eval check "
def main():
    for i in mul_range(3, GEN):
        print(i)
"

/-- info: t.py:3: bound exponent 18446744073709551616 does not fit in u64 -/
#guard_msgs in
#eval check "
def main():
    for i in mul_range(GEN ** 18446744073709551616, GEN):
        print(i)
"

/-- info: t.py:3: `GEN` is the generator wherever it stands, so a loop counter called `GEN` would never be read, where Python reads it from then on. Rename it -/
#guard_msgs in
#eval check "
def main():
    for GEN in mul_range(1, GEN):
        print(GEN)
"

/-! ## Statements -/

/-- info: t.py:3: print's label is a string literal: print("label", expr) -/
#guard_msgs in
#eval check "
def main():
    print(\"a\" + 1, 2)
"

/-- info: t.py:3: print takes `print(expr)` or `print("label", expr)` -/
#guard_msgs in
#eval check "
def main():
    print(1, 2)
"

/-- info: t.py:3: hint_witness(dest, "name") takes two arguments -/
#guard_msgs in
#eval check "
def main():
    hint_witness(b, \"s\", 1)
"

/-- info: t.py:3: hint_witness's stream name is a string literal: "name" -/
#guard_msgs in
#eval check "
def main():
    hint_witness(b, s)
"

/-- info: t.py:3: hint_witness's stream name  "a b" must be non-empty, with no whitespace -/
#guard_msgs in
#eval check "
def main():
    hint_witness(b, \"a b\")
"

/-- info: t.py:3: `x = hint_witness("stream")` takes one argument; to fill a run, write `hint_witness(dest, "stream")` as a statement -/
#guard_msgs in
#eval check "
def main():
    x = hint_witness(\"a\", \"b\")
"

/-- info: t.py:3: a `<` assert compares logs: `assert log X < log Y` or `assert log X < k` -/
#guard_msgs in
#eval check "
def main():
    assert x < 3
"

/-- info: t.py:3: `log(x) * 2`: put the whole operand inside `log(…)` -/
#guard_msgs in
#eval check "
def main():
    assert log(x) * 2 < 3
"

/-- info: t.py:3: a range bound must be a power of GEN (`1`, `GEN`, or `GEN ** k`), got `Lit(6)` -/
#guard_msgs in
#eval check "
def main():
    assert log x < log 6
"

/-- info: t.py:3: log bound 18446744073709551616 does not fit in u64 -/
#guard_msgs in
#eval check "
def main():
    assert log x < 18446744073709551616
"

/-- info: t.py:3: a log bound must be `log _` or a parse-time integer, got ` y` -/
#guard_msgs in
#eval check "
def main():
    assert log x < y
"

/-- info: t.py:3: `assert` needs `==`, `!=`, or `log _ < _` -/
#guard_msgs in
#eval check "
def main():
    assert x
"

/-- info: t.py:3: `**=` is not supported; write `x = x ** k` -/
#guard_msgs in
#eval check "
def main():
    x **= 2
"

/-- info: t.py:3: `/=` is not supported; `/` is runtime field division, so write `x = x / y` (or `//=` for the compile-time floor division) -/
#guard_msgs in
#eval check "
def main():
    x /= 2
"

/-- info: t.py:3: malformed store target -/
#guard_msgs in
#eval check "
def main():
    (x] = 1
"

/-- info: t.py:3: tuple assignment requires a call on the right -/
#guard_msgs in
#eval check "
def main():
    a, b = 1
"

/-- info: t.py:3: `1x` is not a valid binding name: a name must be a plain identifier. A top-level constant's name is reserved, and is substituted before parsing, so a parameter or local may not reuse one. -/
#guard_msgs in
#eval check "
def main():
    1x = 1
"

/-- info: t.py:3: `GEN` is the generator wherever it stands, so a binding name called `GEN` would never be read, where Python reads it from then on. Rename it -/
#guard_msgs in
#eval check "
def main():
    GEN = 1
"

/-- info: t.py:3: `x == 1` is a comparison, not a statement: write `assert x == 1` -/
#guard_msgs in
#eval check "
def main():
    x == 1
"

/-- info: t.py:3: `x < 1` is a comparison, not a statement: `<` is not a predicate: order facts come from `assert log x < k` -/
#guard_msgs in
#eval check "
def main():
    x < 1
"

/-- info: t.py:3: statement has no effect: `x` -/
#guard_msgs in
#eval check "
def main():
    x
"

/-- info: t.py:3: `if` needs `:` -/
#guard_msgs in
#eval check "
def main():
    if x == 1
        return
"

/-- info: t.py:3: `const(...)` must wrap the WHOLE condition and balance its brackets: `if const(a == b):` -/
#guard_msgs in
#eval check "
def main():
    if const (x == 1):
        return
"

/-- info: t.py:3: an `if` condition must be `a == b` or `a != b` -/
#guard_msgs in
#eval check "
def main():
    if x < 1:
        return
"

/-- info: t.py:5: an `if` condition must be `a == b` or `a != b` -/
#guard_msgs in
#eval check "
def main():
    if x == 1:
        return
    elif x:
        return
"

/-! ## Match -/

/-- info: t.py:3: a `match` target must be a name or a StackBuf element, got `Add(Var("a"), Var("b"))` -/
#guard_msgs in
#eval check "
def main():
    a + b = match(log(x), range(0, 1), lambda i: i)
"

/-- info: t.py:3: malformed `match(…)` -/
#guard_msgs in
#eval check "
def main():
    y = match(log(x), range(0, 1), lambda i: i) + 1
"

/-- info: t.py:3: `match` matches logs: `match(log(x), …)` -/
#guard_msgs in
#eval check "
def main():
    y = match(x, range(0, 1), lambda i: i)
"

/-- info: t.py:3: match needs `range(a, b), lambda i: …` pairs after the scrutinee -/
#guard_msgs in
#eval check "
def main():
    y = match(log(x), range(0, 1))
"

/-- info: t.py:3: match needs `range(a, b)` with integer literals, a < b -/
#guard_msgs in
#eval check "
def main():
    y = match(log(x), range(1, 1), lambda i: i)
"

/-- info: t.py:3: expected `range(a, b)`, got `Call("f", [Lit(0), Lit(1)])` -/
#guard_msgs in
#eval check "
def main():
    y = match(log(x), f(0, 1), lambda i: i)
"

/-- info: t.py:3: match ranges must be contiguous from 0: expected a range starting at 0, got 1 -/
#guard_msgs in
#eval check "
def main():
    y = match(log(x), range(1, 2), lambda i: i)
"

/-- info: t.py:3: expected `lambda i: …` after each range -/
#guard_msgs in
#eval check "
def main():
    y = match(log(x), range(0, 1), i)
"

/-- info: t.py:3: `lambda` needs `:` -/
#guard_msgs in
#eval check "
def main():
    y = match(log(x), range(0, 1), lambda i i)
"

/-- info: t.py:3: `GEN` is the generator wherever it stands, so a lambda parameter called `GEN` would never be read, where Python reads it from then on. Rename it -/
#guard_msgs in
#eval check "
def main():
    y = match(log(x), range(0, 1), lambda GEN: 1)
"

/-! ## Expressions -/

/-- info: t.py:3: `-` has no left operand: there is no unary minus, and field subtraction is `+` -/
#guard_msgs in
#eval check "
def main():
    x = -1
"

/-- info: t.py:3: `//` has no right operand -/
#guard_msgs in
#eval check "
def main():
    x = 1 // 
"

/-- info: t.py:3: a list literal needs at least one element -/
#guard_msgs in
#eval check "
def main():
    x = []
"

/-- info: t.py:3: a list comprehension is `[body for var in unroll(lo, hi)]`, got `[i for i in range(0, 2)]` -/
#guard_msgs in
#eval check "
def main():
    x = [i for i in range(0, 2)]
"

/-- info: t.py:3: unbalanced `]` in `a]` -/
#guard_msgs in
#eval check "
def main():
    x = a]
"

/-- info: t.py:3: `f__g`: a function's name may not contain `__`, which is reserved for the names the compiler generates -/
#guard_msgs in
#eval check "
def main():
    x = f__g(1)
"

/-- info: t.py:3: `match(...)` is only the whole right-hand side of an assignment, `r = match(...)`: bind its results, then return or store them -/
#guard_msgs in
#eval check "
def main():
    return match(log(x), range(0, 1), lambda i: i)
"

/-- info: t.py:3: invalid keyword argument `a b` -/
#guard_msgs in
#eval check "
def main():
    f(a b=1)
"

/-- info: t.py:3: HeapBuf size 4294967296 does not fit in u32 -/
#guard_msgs in
#eval check "
def main():
    x = HeapBuf(4294967296)
"

/-- info: t.py:3: HeapBuf(size) takes one argument -/
#guard_msgs in
#eval check "
def main():
    x = HeapBuf(1, 2)
"

/-- info: t.py:3: StackBuf(n) needs a parse-time integer size -/
#guard_msgs in
#eval check "
def main():
    x = StackBuf(n)
"

/-- info: t.py:3: expected an expression -/
#guard_msgs in
#eval check "
def main():
    x = 
"

/-- info: t.py:3: cannot parse expression `a b` -/
#guard_msgs in
#eval check "
def main():
    x = a b
"

/-- info: t.py:3: `__y`: a name may not begin with `__`, which is reserved for the names the compiler generates -/
#guard_msgs in
#eval check "
def main():
    x = __y
"

/-! ## Accepted programs -/

/--
info: TABLE = [E { c0: 1, c1: 0 }, E { c0: 8, c1: 0 }, E { c0: 0, c1: 1 }]
Func { name: "pair", params: [Param { name: "a", kind: Runtime(Scalar) }, Param { name: "b", kind: Runtime(Scalar) }], return_shapes: [Scalar, Scalar], inline: true }
  Stmt { line: 10, kind: Return([Add(Var("a"), Var("b")), Mul(Var("a"), Var("b"))]) }
Func { name: "fill", params: [Param { name: "s", kind: Runtime(StackBuf(3)) }, Param { name: "k", kind: Const }], return_shapes: [StackBuf(3)], inline: false }
  Stmt { line: 13, kind: HintWitness { dest: Slice(Var("s"), Lit(0), Lit(2)), name: "cells" } }
  Stmt { line: 14, kind: Unroll { var: "i", lo: Lit(0), hi: Var("k"), body: [Stmt { line: 15, kind: Store(Var("s"), Var("i"), Call("pair", [Var("i"), Lit(4)])) }] } }
  Stmt { line: 16, kind: Return([Var("s")]) }
Func { name: "wrap", params: [Param { name: "s", kind: Runtime(StackBuf(3)) }], return_shapes: [StackBuf(3)], inline: false }
  Stmt { line: 19, kind: Let("t", Call("fill", [Var("s"), Lit(2)])) }
  Stmt { line: 20, kind: Return([Var("t")]) }
-/
#guard_msgs in
#eval check (reps := [("W", "2")]) "
from snark_lib import *

N = W + 1  # a placeholder in a constant
G2 = GEN * GEN
TABLE = [1, GEN ** 3, 2 ** 64,]

@inline
def pair(a, b):
    return a + b, a * b

def fill(s: StackBuf(N), k: Const):
    hint_witness(s[0:2], \"cells\")
    for i in unroll(0, k):
        s[i] = pair(i, G2)
    return s

def wrap(s: StackBuf(N)):
    t = fill(s, 2)
    return t
"

/--
info: Func { name: "main", params: [Param { name: "x", kind: Runtime(Scalar) }, Param { name: "n", kind: Runtime(Scalar) }], return_shapes: [], inline: false }
  Stmt { line: 3, kind: Let("x", Add(Var("x"), Lit(1))) }
  Stmt { line: 4, kind: LetHintWitness { name: "y", stream: "y" } }
  Stmt { line: 5, kind: Print { label: "y", value: Var("y") } }
  Stmt { line: 6, kind: Print { label: "x is", value: Var("x") } }
  Stmt { line: 7, kind: AssertNe(Var("x"), Var("y")) }
  Stmt { line: 8, kind: AssertLt(Var("x"), Runtime(Var("n"))) }
  Stmt { line: 9, kind: AssertLt(Var("y"), Const(16)) }
  Stmt { line: 10, kind: For { var: "i", lo: 0, hi: Runtime(Var("n")), body: [Stmt { line: 11, kind: Let("z", HeapBufDyn(Mul(Var("n"), Gen))) }, Stmt { line: 12, kind: Store(Var("z"), Var("i"), FieldDiv(Var("i"), Var("x"))) }] } }
  Stmt { line: 13, kind: If { eq: true, lhs: Var("x"), rhs: Lit(1), then: [Stmt { line: 14, kind: Return([]) }], els: [Stmt { line: 15, kind: If { eq: false, lhs: Var("x"), rhs: GPow(2), then: [Stmt { line: 16, kind: Call("keccak_cells", [ListComp(Var("x"), "j", Lit(0), Lit(2)), Call("__kw_cap", [Lit(3)])]) }], els: [Stmt { line: 18, kind: LetTuple(["a", "b"], "f", [Var("x"), Mod(Div(Var("y"), Lit(2)), Lit(3))]) }], force_const: false } }], force_const: true } }
  Stmt { line: 19, kind: Match { targets: [Var("c"), Var("d")], x: Var("x"), arms: [Call("g", [Sub(Lit(0), Lit(1)), Add(Lit(0), Var("y"))]), Call("g", [Sub(Lit(1), Lit(1)), Add(Lit(1), Var("y"))]), Call("g", [Lit(2), Lit(0)])] } }
  Stmt { line: 20, kind: Return([]) }
-/
#guard_msgs in
#eval check "
def main(x, n):
    x += 1
    y = hint_witness(\"y\")
    print(y)
    print(\"x is\", x)
    assert x != y
    assert log x < log n
    assert log y < 2 ** 4
    for i in mul_range(1, n):
        z = HeapBuf(n * GEN)
        z[i] = i / x
    if const(x == 1):
        return
    elif x != GEN ** 2:
        keccak_cells([x for j in unroll(0, 2)], cap=3)
    else:
        a, b = f(x, y // 2 % 3)
    c, d = match(log(x), range(0, 2), lambda i: g(i - 1, i + y), range(2, 3), lambda i: g(i, 0))
    return
"

end LeanVMTests.Frontend.Parse
