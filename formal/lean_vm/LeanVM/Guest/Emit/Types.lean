/-
  LeanVM.Guest.Emit.Types

  The verified emitter's data: the symbolic instructions it emits, the allocation choices a
  generator gives it per function, the function's context that resolves symbolic immediates, and
  the emitter's state.
-/

module

public import LeanVM.Guest.Check

/-!
# The emitter's data

The emitter (`Emit/Emit.lean`) is a total function `emit : Ctx → Core.Fn → Choices → List EInstr`
that lowers a core IR function to bytecode the way the Rust compiler does
(`crates/zkdsl_compiler/src/lower.rs`, `lower/call.rs`, `opt.rs`). Everything the compiler decides
that the core IR does not fix is an **allocation choice** (`Choices`), given by an untrusted
generator: the frame cell of each core value (the certificate's `locs`), and per statement a
`Site`: the plumbing it materializes first (`Plumb`: a pooled constant, the cell holding `1`, the
self frame pointer), its own plumbing cells (jump targets, callee frame pointer, entry cell), the
offsets its jumps claim (checked by the emitter), a variant of its lowering (`form`) and its jump
table's first slot.

The emitter names code pointers symbolically (`Imm`), relative to the function (`Imm.pc`) or by
callee name (`Imm.entry`), so its output is position independent; `Ctx` resolves them when the
code is compared (`Emit/Check.lean`).

Soundness reads none of the choices' validity: memory is write-once, so any choice either gives
code whose run satisfies the core relation or code that does not match. Completeness and sharing
read the freshness the emitter's state tracks alongside (`St.may`, `St.must`, `St.bad`).
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec

@[expose] public section

/-- A `SET` immediate, symbolic where the compiler's is (`KVal`). -/
inductive Imm where
  /-- A constant's limbs (`KVal::Const`). -/
  | lit (k0 k1 : ℕ)
  /-- `g^e` (a frame stride `KVal::FrameSize`, an `addr()` offset, a range check's bound). -/
  | gp (e : ℕ)
  /-- `g^(entry + t)`: offset `t` of this function (`KVal::Local`, `KVal::At`). -/
  | pc (t : ℕ)
  /-- `g^(entry of f)` (`KVal::Entry`). -/
  | entry (f : FnId)
  /-- The halting pc `g^(B-1)` (`KVal::EndSentinel`). -/
  | halt

/-- An emitted instruction: an `OffsetInstruction` with symbolic immediates, a jump-table read
whose base is the program's, or a failure the emitter records (its argument says which test). -/
inductive EInstr where
  | xor (a b c : ℕ)
  | mul (a b c : ℕ)
  | set (o : ℕ) (k : Imm)
  | deref (o1 o2 o3 : ℕ) (mode : DerefMode)
  /-- `DEREF x (base + first) dst .cell`: slot `log fp[x]` of the jump table at `first`
  (`LOp::Slot`). -/
  | slot (x first dst : ℕ)
  | jump (oc od of : ℕ)
  | keccak (m0 m1 m2 m3 m4 m5 run b8 cap out imm : ℕ) (flags : LeanVM.Semantics.KeccakFlags)
  /-- Matches no instruction: an inconsistent choice, the test numbered `why` (`Emit.lean`). -/
  | fail (why : ℕ)

/-- Equality of `KECCAK` flags. -/
def flagsEq (f g : LeanVM.Semantics.KeccakFlags) : Bool := f == g

/-- Plumbing a statement materializes before its own instructions, each dominating the rest of
its scope (`Scope`; the compiler's lazily set cells, `FnLower::const_cell`, `self_fp`). -/
inductive Plumb where
  /-- `SET c (k0, k1)`, a pooled constant; `1` and `0` become the scope's `one` and `zero`. -/
  | const (c k0 k1 : ℕ)
  /-- `SET c g^e`. -/
  | gp (c e : ℕ)
  /-- The self frame pointer: `q` hinted the address of `o` (`CellAddress`), `DEREF q 0 0 .fp`,
  `DEREF q 0 o .cell`; the scope's `fp` becomes `o` (`FnLower::self_fp`). -/
  | selfFp (q o : ℕ)
  /-- A frame address materialized where it is first read as a value (`FnLower::materialize`):
  `MUL src k p`, `p` an `addr()` value `base·g^e` (`Scope.fa`), `src` its base or an address
  `base·g^e'` already written, `k` holding `g^(e - e')`. -/
  | fa (src k p : ℕ)

/-- The allocation choices of one statement, consumed in pre-order (`St.sites`). Fields a
statement's lowering does not read are left at their defaults. -/
structure Site where
  pre : List Plumb := []
  /-- Plumbing materialized inside the statement's sequence, where the compiler resolves it
  (a loop tail's `one` after its next frame pointer, a return's after its copies). -/
  mid : List Plumb := []
  /-- The statement's own plumbing cells, in the order its lowering names them (`Emit.lean`). -/
  cells : List ℕ := []
  /-- The function offsets its jumps claim (`ite`: the nonzero block, the join; `match`,
  `dispatch`: the join), checked when the emitter reaches them. -/
  tgts : List ℕ := []
  /-- The variant of its lowering (`Emit.lean`, per statement kind). -/
  form : ℕ := 0
  /-- Its jump table's first slot (`match`, `dispatch`). -/
  tbl : ℕ := 0
  /-- A `match` chained into the next one (`form` bit `1`): the entry cell its arms' table jumps
  read, the next `match`'s selector cell and table's first slot (`ChainNext`). -/
  chain : List ℕ := []
  /-- The witness cells of its selector's bound (`match`, `dispatch`): `[t1, y, t2, k, e]`, a
  dominating range check (`selRange`); `[]` for a bound of the precondition. -/
  sel : List ℕ := []

/-- **The allocation choices of one function.** -/
structure Choices where
  /-- The frame cell of value number `i` (`V.idx`): the certificate's `Cert.locs`. -/
  locs : List ℕ
  /-- One site per statement, in pre-order. -/
  sites : List Site
  /-- The frame size (`fsN`), the stride of a loop helper's frames. -/
  fs : ℕ
  /-- A loop helper's own frame pointer cell, `2 + n` past its `n` argument cells, which its
  caller writes (`lower_func`'s `loop_frame`); `0` for any other function. -/
  fp0 : ℕ := 0

/-- **What resolves a function's symbolic immediates**: its entry pc, whether it is `main` (its
frame pointer is the cell holding `1`), the powers of `g` the constants name (`Exec.PowTree`,
checked once, `Checked.powTree_ok`), its callees' entries by index, the halting pc and the jump
tables' base, the function's precondition bounds, which the selector-bound test reads
(`selOk`), and its loop callees, whose calls store their own pointer (`loopOk`); the certificate's
tagged tuples, memory bounds and cuts, which the selector and call tests read past each cut's offset
(`memsAt`, `semsAt`), its callees' tagged tuples by index (`semOf`), and its bounds after, on its
return cells (`postOk`), and its callees' bounds before and after and on memory before (`preOf`, `postOf`,
`memOf`). The glue checks it against the program (`Emit/Spec.lean`, `CtxOf`, `calleesOk`). -/
structure Ctx where
  entry : ℕ
  main : Bool
  pows : PowTree
  entries : List (FnId × ℕ)
  halt : ℕ
  tblBase : ℕ
  pre : List (ℕ × ℕ) := []
  loops : List FnId := []
  sem : List (ℕ × List ℕ) := []
  mem : List (ℕ × ℕ × ℕ) := []
  cuts : List Check.Cut := []
  csem : List (FnId × List (ℕ × List ℕ)) := []
  /-- The function's bounds after (`Cert.post`), on its return cells, which each `ret` tests
  (`postOk`). -/
  post : List (ℕ × ℕ) := []
  /-- Its callees' bounds before (`Sig.pre`) by index, which each call tests on its arguments
  (`preCallOk`). -/
  cpre : List (FnId × List (ℕ × ℕ)) := []
  /-- Its callees' bounds after (`Sig.post`) by index, which each call files on its returned cells
  (`filePost`). -/
  cpost : List (FnId × List (ℕ × ℕ)) := []
  /-- Its callees' bounds on memory before (`Sig.mem`) by index, which each call tests against the
  bounds on memory known (`memCallOk`). -/
  cmem : List (FnId × List (ℕ × ℕ × ℕ)) := []

/-- What dominates the current position: the self frame pointer cell (`0` if none: cell `0` is
the return pc, never plumbing); the instructions every path here ran, by the cell they wrote
(pooled constants, interned products, `FnLower::pure`); the `DEREF`s of mode `cell`, by their
frame cell, as `(pointer cell, offset)` (`Scope::load_cells`); the frame addresses, by cell,
as `(base, e, written)`: the value `base·g^e` of an `addr()` (`Binding::Gaddr`), and whether its
product is written (`Scope::mat_cells`); the bounds known on cells (`bnd`). Reverts at a join (`FnLower::scoped`).
A cell holding `1` or `0` is named where it is used and checked against `avail`. -/
structure Scope where
  fp : ℕ := 0
  avail : Trie EInstr := .nil
  loads : Trie (List (ℕ × ℕ)) := .nil
  fa : Trie (ℕ × ℕ × Bool) := .nil
  /-- Bounds on cells, by cell: `fp[c] = g^e` with `e` below the bound, filed by a dominating range
  check (`assert log(x) < N`) or a copy of a cell filed (`bndOk`). -/
  bnd : Trie ℕ := .nil

/-- **The emitter's state**: the next offset, the instructions emitted (last first), the sites
not yet consumed, the scope, the jump-table obligations `(slot, target)`, and, for completeness
only, the frame cells some path to here wrote (`may`), those every path wrote (`must`), both
bitsets, and the number of freshness violations met (`bad`); and the chain a `match` leaves the
next one. -/
structure St where
  pc : ℕ
  out : List EInstr
  sites : List Site
  sc : Scope
  tbl : List (ℕ × Imm)
  may : ℕ
  must : ℕ
  bad : ℕ
  /-- What a `match` chained into the next one leaves it (`ChainIn`): `[join, fp, one, tJ, x, first]`,
  the chain's join cell, frame pointer and `1` cells, its join offset, the next selector cell and
  table; `[]` otherwise. -/
  chain : List ℕ := []
  /-- A tail call was emitted (`callIf`, its callee returning to this function's caller): the
  next statement must be `ret []`. -/
  tail : Bool := false
  /-- The frame addresses the current block's own `frameAddr`s filed unwritten: each is written
  (materialized by `Plumb.fa`) before the block ends and before a `ret`. -/
  fas : List ℕ := []
  /-- The enclosing blocks' pending frame addresses (`fas` stacked by `open1`), which a `ret` also
  needs written. -/
  fasOut : List ℕ := []

end
end LeanVM.Guest.Emit
