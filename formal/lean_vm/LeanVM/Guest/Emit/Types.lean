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
  | entry (f : String)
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
  | keccak (m0 m1 m2 m3 tail b8 cap out : ℕ) (inOdd outOdd : Bool) (outCells : KeccakOutputCells)
  /-- Matches no instruction: an inconsistent choice, the test numbered `why` (`Emit.lean`). -/
  | fail (why : ℕ)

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

/-- **The allocation choices of one function.** -/
structure Choices where
  /-- The frame cell of value number `i` (`V.idx`): the certificate's `Cert.locs`. -/
  locs : List ℕ
  /-- One site per statement, in pre-order. -/
  sites : List Site
  /-- The frame size (`fsN`), the stride of a loop helper's frames. -/
  fs : ℕ

/-- **What resolves a function's symbolic immediates**: its entry pc, whether it is `main` (its
frame pointer is the cell holding `1`), the powers of `g` the constants name (`Exec.PowTree`,
checked once, `Checked.powTree_ok`), its callees' entries by name, the halting pc and the jump
tables' base. The glue checks it against the program (`Emit/Spec.lean`, `CtxOf`). -/
structure Ctx where
  entry : ℕ
  main : Bool
  pows : PowTree
  entries : List (String × ℕ)
  halt : ℕ
  tblBase : ℕ

/-- What dominates the current position: the cells holding `1` and `0` and the self frame
pointer (`0` if none: cell `0` is the return pc, never plumbing), and the instructions every path
here ran, by the cell they wrote (pooled constants, interned products, `FnLower::pure`). Reverts
at a join (`FnLower::scoped`). -/
structure Scope where
  one : ℕ := 0
  zero : ℕ := 0
  fp : ℕ := 0
  avail : Trie EInstr := .nil

/-- **The emitter's state**: the next offset, the instructions emitted (last first), the sites
not yet consumed, the scope, the jump-table obligations `(slot, target)`, and, for completeness
only, the frame cells some path to here wrote (`may`), those every path wrote (`must`), both
bitsets, and the number of freshness violations met (`bad`). -/
structure St where
  pc : ℕ
  out : List EInstr
  sites : List Site
  sc : Scope
  tbl : List (ℕ × Imm)
  may : ℕ
  must : ℕ
  bad : ℕ

end
end LeanVM.Guest.Emit
