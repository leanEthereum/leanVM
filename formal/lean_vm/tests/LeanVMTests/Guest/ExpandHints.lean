import LeanVM.Guest.Expand

/-!
# Tests: the hints' arguments the compiler refuses

The front end refuses what `lower_builtin` and `hint_log2_ceil` (`lower/builtins.rs`, `lower.rs`)
refuse, at each limit: an exponent hint past `MAX_EXPONENT_BITS = 40` bits, `hint_log2_ceil` or
`hint_decompose_bits` past a word's `128`, and `hint_decompose_bits` with a fourth argument. Each
limit is accepted.
-/

namespace LeanVMTests.Guest.ExpandHints

open LeanVM.Guest LeanVM.Guest.Source

/-- `main` running `body`. -/
def mainOf (body : List StmtKind) : Program :=
  ⟨[{ name := "main", params := [], returnShapes := [], inline := false,
      body := (body.zipIdx.map fun (k, i) => Stmt.mk (i + 1) k) ++ [.mk 99 (.ret [])] }], []⟩

/-- Whether the front end accepts `main` running `body`. -/
def accepts (body : List StmtKind) : Bool :=
  match Expand.expandProgram (mainOf body) with
  | .ok _ => true
  | .error _ => false

/-- `f(d, GEN ** 5, args...)` into a fresh `StackBuf(130)` `d`. -/
def hint (f : String) (args : List Expr) : List StmtKind :=
  [.let_ "d" (.stackBuf 130), .let_ "v" (.gpow 5), .call f ([.var "d", .var "v"] ++ args)]

/-- `g = hint_log2_ceil(b, nbits, 0)` on a fresh `StackBuf(130)` `b`. -/
def log2Ceil (nbits : Nat) : List StmtKind :=
  [.let_ "b" (.stackBuf 130), .let_ "g" (.call "hint_log2_ceil" [.var "b", .lit nbits, .lit 0])]

#guard accepts (hint "hint_decompose_bits_exponent" [.lit 40])
#guard !accepts (hint "hint_decompose_bits_exponent" [.lit 41])
#guard accepts (hint "hint_decompose_digits_exponent" [.lit 40, .lit 1, .lit 4, .lit 0])
#guard !accepts (hint "hint_decompose_digits_exponent" [.lit 41, .lit 1, .lit 4, .lit 0])
#guard !accepts (hint "hint_decompose_digits_exponent" [.lit 64, .lit 1, .lit 4, .lit 0])
#guard accepts (log2Ceil 128)
#guard !accepts (log2Ceil 129)
#guard accepts (hint "hint_decompose_bits" [.lit 128])
#guard !accepts (hint "hint_decompose_bits" [.lit 129])
#guard !accepts (hint "hint_decompose_bits" [.lit 8, .lit 0])

end LeanVMTests.Guest.ExpandHints
