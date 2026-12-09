/-
  LeanVM.Guest.Core

  The core IR of the aggregation guest: straight-line statements over named field values, forward
  branches, `match`, calls and loop functions, as the zkDSL compiler emits them per compiled
  function; and its relational semantics.
-/

module

public import Statement.LeanIsa
public import LeanVM.Guest.Offset
public import Mathlib.Data.Nat.Notation

/-!
# The core IR

One core function (`Fn`) per function the compiler lowers: an original function, a `Const`
specialization (`f__L3_L5`) or a `mul_range` helper (`__loopN_f`), numbered as the compiled functions
(`FnId`, `Fn.id`): a call names its callee by that index, never by the compiler's name, which only the front end
(`Expand`) and the generated data's comments keep. Its values (`V`) are named by their position in the expansion (`Seg`), never by a
frame offset: a certificate from the compiler maps each to the frame cell holding it, several
names possibly to one cell (the compiler shares pure results, pooled constants and repeated
loads, which changes no relation).

**Statements.** An `Atom` is one or a few instructions on values: constants (`SET`), `+`
(`XOR`), `*` (`MUL`), copies (`MUL` by the frame's one cell), memory words through a pointer
(`DEREF`, a heap read and a heap store being the same relation), the three assertions,
`assert_in_k` (an untaken `JUMP`), `KECCAK` (one atom per instruction, its nine message cells,
its token cell and its three output cells as values), the address of a frame run (`addr`) and hints. A
`Stmt` adds the control flow: a forward branch on a `K` word, a `match` whose arms run inline in
the frame, a call, the conditional call that ends a loop helper, and a fused `match` of calls.

**Semantics** (`Fn.Sem`, `Program.Rel`). A function relates the reader `rd` (the memory and the
`KECCAK` table: its row count and each row's output, `Reader`), its argument words and its return
words: some valuation `σ` of all its values satisfies every atom
on the path the branches take. Every atom's relation is the conjunction of its instructions'
relations (`LeanVM.Semantics.executeWith`; a `KECCAK`'s, its row's, `keccakRow?`, at some position
of the table with some hinted value, unless the reader is free: then none), so nothing is assumed of the
allocator: a hint, a
`HeapBuf` pointer and a fresh frame cell are unconstrained values, and distinct names may hold
the same word. Frame plumbing (frame pointers, return addresses, jump targets) is not in the IR.
Calls are interpreted by a relation `C`; `Program.relN P rd n` is the call relation of depth `n`
and `Program.Rel` its union, the least fixed point.

Two meanings are the compiler's and not an instruction's. A `match` (and a fused `dispatch`)
holds of one arm `j < arms.length` at `x = g^j`: the selector being in range is a conjunct of its
semantics (`Stmt.holdsArms_iff`), which the bytecode's table jump gives only once the selector is
known to be in range, and which the surrounding proof discharges however it knows it, from a
range check in the function, a precondition of the function or a postcondition of a callee.
And `frameAddr p run` says that `p` is in `K` and that every readable word at `p·g^k`,
`k < run.length`, is the run's cell `k`, which is what the frame being memory gives.
-/

namespace LeanVM.Guest

@[expose] public section

/-- A function, by its index among the compiled functions (`1` the first core function, `main`; `0` the jump
tables'): the program's `id`s (`Fn.id`), never its name, which the kernel would compare byte by byte. A notation, not a
definition, so that every fact about one is a fact about a `Nat` (`omega`, `simp`'s arithmetic). -/
notation "FnId" => Nat

end

end LeanVM.Guest

namespace LeanVM.Guest.Core

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-! ## Names -/

/-- One step of a value's position in the expansion of its function. -/
inductive Seg where
  /-- Statement `i` of a block. -/
  | s (i : Nat)
  /-- The `unroll` iteration whose counter is `j`. -/
  | u (j : Nat)
  /-- The `then` block of an `if`, folded or not. -/
  | t
  /-- The `else` block of an `if`, folded or not. -/
  | e
  /-- Arm `j` of a `match`. -/
  | a (j : Nat)
  /-- The body of an `@inline` call to `f`, the `site`-th value position of its caller. -/
  | i (f : String) (site : Nat)
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- A value: its position (innermost step first), the order in which its statement made it,
and its index in a run of consecutive cells (`StackBuf`, the targets of a `match`, a
function's parameters), zero for a single value. -/
structure V where
  path : List Seg
  tag : Nat
  idx : Nat
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- Parameter cell `k` of a function: its arguments, flattened. -/
def V.param (k : Nat) : V := ⟨[], 0, k⟩

/-- Two values the compiler certainly places in consecutive frame cells. -/
def V.adjacent (a b : V) : Bool := a.path == b.path && a.tag == b.tag && b.idx == a.idx + 1

/-! ## Statements -/

/-- Where a hint writes: frame cells, or `len` memory words from `ptr·g^off`. -/
inductive Dest where
  | stack (cells : List V)
  | heap (ptr : V) (off len : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A hint: values the prover writes, constrained by nothing here (`RHint`). -/
inductive Hint where
  /-- The next entry of a witness stream. -/
  | witness (stream : String) (dest : Dest)
  /-- Bits `start ..< start + nbits` of a word, as `0`/`1` words. -/
  | bits (value : V) (start nbits : Nat) (dest : Dest)
  /-- The `nbits` low bits of `n`, where `value = g^n`. -/
  | bitsExp (value : V) (nbits : Nat) (dest : Dest)
  /-- `g^d` for each of the `ndigits` base-`2^digitBits` digits `d` of `n >> s`, low first,
  where `value = g^n` with `n < 2^nbits` and `s` is `start` or, given `startCell = g^s`, its
  exponent (`DigitDecomposeExp`). -/
  | digitsExp (value : V) (nbits ndigits digitBits start : Nat) (startCell : Option V)
      (dest : Dest)
  /-- `g^w` for each of `count` windows `w` of `width` bits of a word, from bit `start` on
  (`WindowsExp`; its `at` is folded into `dest`). -/
  | windowsExp (value : V) (start width count : Nat) (dest : Dest)
  /-- The first limbs of a word. -/
  | limbs (value : V) (dest : List V)
  /-- `g^max(⌈log₂ v⌉, floor)` for the value `v` of `nbits` bits. -/
  | log2Ceil (bits : Dest) (nbits floor : Nat) (dst : V)
  /-- `x⁻¹`, or `0`. -/
  | inverse (x dst : V)
  /-- A fresh `HeapBuf(size)` pointer. -/
  | alloc (dst : V) (size : Nat)
  /-- A fresh `HeapBuf` pointer, the size in the exponent of `size`. -/
  | allocDyn (dst size : V)
  /-- The next entry of a witness stream as the next `KECCAK`'s hinted value, written to no cell
  (`free=`, `free_skip`). -/
  | keccakFree (stream : String)
  deriving DecidableEq, Repr, Inhabited

/-- An atom: one or a few instructions of the compiled function, on values. -/
inductive Atom where
  /-- `SET`: `d = c`. -/
  | const (d : V) (c : E)
  /-- `XOR`: `d = a + b`. -/
  | add (d a b : V)
  /-- `MUL`: `d = a · b`; a division `q = a / b` is `mul a q b`. -/
  | mul (d a b : V)
  /-- A copy, `MUL` by the frame's one cell: `d = s`. -/
  | copy (d s : V)
  /-- `DEREF`: `p` is in `K` and the word at `p·g^off` is `d`. -/
  | load (d p : V) (off : Nat)
  /-- `assert a == b`: `XOR` into the frame's zero cell. -/
  | assertEq (a b : V)
  /-- `assert a != b` on `x = a + b`: `p = x · inv` (`MUL`) and `p = 1` (`SET`). -/
  | assertNe (x inv p : V)
  /-- `assert log x < log (g·k)`: `DEREF` through `x` into `t1`, `k = x · y` (`MUL`), `DEREF`
  through `y` into `t2`. -/
  | rangeCheck (x y t1 t2 k : V)
  /-- `assert_in_k(a, b)`: a `JUMP` on the zero cell, to `a`, with frame `b`. -/
  | assertInK (a b : V)
  /-- `KECCAK`, one instruction: the nine message values `msgs` (cells `m0, …, m5`, the run's
  two, `b8`, in the instruction's order, `LeanVM.Guest.keccakMsgs`; a cell the flags skip is not
  read), the token value `tok`, the three output values `outs` (cells `out`, `out + 1`, `out + 2`),
  the immediate `imm` and the flags (`Atom.Holds`: its row's relation at some position of the
  table). An atom with `msgs` not nine long or `outs` longer than three holds of no valuation. -/
  | keccak (msgs : List V) (tok : V) (outs : List V) (imm : Nat) (flags : KeccakFlags)
  /-- `addr(run)`: `p` is the address of the frame run. -/
  | frameAddr (p : V) (run : List V)
  /-- A hint. -/
  | hint (h : Hint)
  /-- `assert_gpow(p)`: a `DEREF` through `p` into the touch cell `t`, which nothing reads: `p` is
  in `K` and the word at `p` is `t`. -/
  | touch (t p : V)
  deriving DecidableEq, Inhabited

/-- A statement. -/
inductive Stmt where
  | atom (a : Atom)
  /-- A forward branch on `c`, which must be in `K`: `zero` runs at `c = 0`. -/
  | ite (c : V) (zero nonzero : List Stmt)
  /-- `match`: arm `j` runs, inline, at `x = g^j`; the semantics requires `j < arms.length`. -/
  | match_ (x : V) (arms : List (List Stmt))
  /-- A call: the callee's relation on the argument and return words. -/
  | call (f : FnId) (args rets : List V)
  /-- The conditional call ending a loop helper (`CallIfNe`): `f` runs at `c ≠ 0`. -/
  | callIf (c : V) (f : FnId) (args : List V)
  /-- A fused `match` of calls: `fs[j]` runs at `x = g^j`, `j < fs.length`, on one shared
  frame. -/
  | dispatch (x : V) (fs : List FnId) (args rets : List V)
  /-- Return these words. -/
  | ret (vs : List V)
  deriving Inhabited, BEq

/-- A core function. -/
structure Fn where
  /-- Its index (`FnId`). -/
  id : FnId
  /-- The argument cells, flattened (`V.param k`). -/
  params : List V
  body : List Stmt
  deriving Inhabited, BEq

/-- A core program: its functions, `main` first. -/
abbrev Program := List Fn

/-- The function of an index. -/
def Program.find? (P : Program) (f : FnId) : Option Fn := List.find? (fun g => g.id == f) P

/-! ## Chunked lists

A long generated body (`lake exe guest-core`) is its chunks joined by `flatR`: the kernel walks it at one recursor step
per element, where `c₀ ++ c₁ ++ …`, nested to the left, costs a step of `List.append`'s `brecOn` per element and per
chunk after it. -/

universe u

/-- `a ++ b` by the recursor. -/
noncomputable def appR {α : Type u} (a b : List α) : List α := List.rec (motive := fun _ => List α) b (fun x _ r => x :: r) a

theorem appR_eq {α : Type u} (a b : List α) : appR a b = a ++ b := by
  induction a with
  | nil => rfl
  | cons x a ih => exact congrArg (x :: ·) ih

/-- Compiled code joins by `List.append`. -/
@[csimp] theorem appR_eq_append : @appR.{u} = @List.append.{u} := by
  funext α a b; exact appR_eq a b

/-- The chunks `cs` joined, by the recursor. -/
noncomputable def flatR {α : Type u} (cs : List (List α)) : List α :=
  List.rec (motive := fun _ => List α) [] (fun c _ r => appR c r) cs

theorem flatR_eq {α : Type u} (cs : List (List α)) : flatR cs = cs.flatten := by
  induction cs with
  | nil => rfl
  | cons c cs ih => show appR c (flatR cs) = _; rw [appR_eq, ih, List.flatten_cons]

/-- Compiled code joins by `List.flatten`. -/
@[csimp] theorem flatR_eq_flatten : @flatR.{u} = @List.flatten.{u} := by
  funext α cs; exact flatR_eq cs

/-- The step of `dropR` at the list `x :: xs`, `r` the drop of `xs`: the list at `0`, else `r` at the count less one.
The count is cased by `Nat.rec`, which hands the successor case the literal below it, so it stays a literal (a
chain of `Nat.sub` would be evaluated again at each step, quadratic in the count); a definition, so the kernel
unfolds it in its loop rather than by a nested call. -/
noncomputable def dropStep {α : Type} (x : α) (xs : List α) (r : ℕ → List α) (n : ℕ) : List α :=
  Nat.rec (motive := fun _ => List α) (x :: xs) (fun m _ => r m) n

/-- `l.drop n` by the recursor. -/
noncomputable def dropR {α : Type} (l : List α) (n : ℕ) : List α :=
  List.rec (motive := fun _ => ℕ → List α) (fun _ => []) (fun x xs r n => dropStep x xs r n) l n

theorem dropR_eq {α : Type} (l : List α) (n : ℕ) : dropR l n = l.drop n := by
  induction l generalizing n with
  | nil => cases n <;> rfl
  | cons x l ih => cases n with
    | zero => rfl
    | succ n => show dropR l n = _; rw [ih]; rfl

/-! A list's last two elements (`last2`) and the list without them (`dropLast2`), each in one pass of the recursor:
a loop helper's tail and body. -/

/-- A step of `last2`, `x` read after `b`: a definition, which the kernel unfolds in its loop rather than by a
nested call, so a long list does not exhaust its stack. -/
def last2Step {α : Type} (r : Option α → Option α → Option (α × α)) (b : Option α) (x : α) : Option (α × α) :=
  r b (some x)

/-- The last two elements of a list, by the recursor in one pass. -/
noncomputable def last2 {α : Type} (l : List α) : Option (α × α) :=
  List.rec (motive := fun _ => Option α → Option α → Option (α × α))
    (fun a b => match a, b with
      | some a, some b => some (a, b)
      | _, _ => none)
    (fun x _ r _ b => last2Step r b x) l none none

/-- The last two elements of a list, from its reverse. -/
def last2S {α : Type} (l : List α) : Option (α × α) :=
  match l.reverse with
  | b :: a :: _ => some (a, b)
  | _ => none

theorem last2S_cons {α : Type} (x : α) (l : List α) (h : 2 ≤ l.length) : last2S (x :: l) = last2S l := by
  unfold last2S
  rw [List.reverse_cons]
  match hr : l.reverse with
  | [] => rw [← List.length_reverse, hr] at h; simp at h
  | [_] => rw [← List.length_reverse, hr] at h; simp at h
  | b :: a :: r => rfl

theorem last2_eq {α : Type} (l : List α) : last2 l = last2S l := by
  have h : ∀ (l : List α) (a b : Option α), (a.isSome → b.isSome) →
      (List.rec (motive := fun _ => Option α → Option α → Option (α × α))
        (fun a b => match a, b with
          | some a, some b => some (a, b)
          | _, _ => none)
        (fun x _ r _ b => last2Step r b x) l a b : Option (α × α)) = last2S (a.toList ++ b.toList ++ l) := by
    intro l
    induction l with
    | nil =>
      intro a b hab
      rcases a with _ | x <;> rcases b with _ | y
      · rfl
      · rfl
      · simp at hab
      · rfl
    | cons z l ih =>
      intro a b hab
      refine (ih b (some z) (fun _ ↦ rfl)).trans ?_
      rcases a with _ | x
      · simp
      · rcases b with _ | y
        · simp at hab
        · simp only [Option.toList_some, List.cons_append, List.nil_append]
          exact (last2S_cons x (y :: z :: l) (by simp)).symm
  exact (h l none none (fun h ↦ h)).trans (by simp)

/-- A list without its last two elements, by the recursor in one pass, each element as it is read. -/
noncomputable def dropLast2 {α : Type} (l : List α) : List α :=
  List.rec (motive := fun _ => Option α → Option α → List α) (fun _ _ => [])
    (fun x _ r a b => match a with
      | some a => a :: r b (some x)
      | none => r b (some x)) l none none

theorem dropLast2_eq {α : Type} (l : List α) : dropLast2 l = l.take (l.length - 2) := by
  have h : ∀ (l : List α) (a b : Option α), (a.isSome → b.isSome) →
      (List.rec (motive := fun _ => Option α → Option α → List α) (fun _ _ => [])
        (fun x _ r a b => match a with
          | some a => a :: r b (some x)
          | none => r b (some x)) l a b : List α) =
        (a.toList ++ b.toList ++ l).take ((a.toList ++ b.toList ++ l).length - 2) := by
    intro l
    induction l with
    | nil =>
      intro a b hab
      rcases a with _ | x <;> rcases b with _ | y
      · rfl
      · rfl
      · simp at hab
      · rfl
    | cons z l ih =>
      intro a b hab
      rcases a with _ | x
      · refine (ih b (some z) (fun _ ↦ rfl)).trans ?_
        simp
      · rcases b with _ | y
        · simp at hab
        · refine congrArg (x :: ·) ((ih (some y) (some z) (fun _ ↦ rfl)).trans ?_)
          simp
  exact (h l none none (fun h ↦ h)).trans (by simp)

/-! ## Semantics -/

/-- A valuation of every value. -/
abbrev Val := V → E

/-- What the semantics reads: the memory, as the ISA reads it (the word at an address, if any,
`MemoryImage.read`), and the `KECCAK` table, its row count and each row's output
(`LeanVM.Guest.KeccakTable`). Applied to an address, a reader reads the memory. A free reader
checks no `KECCAK` against a table: completeness proves the relations on one, as a `KECCAK`'s
position in the table depends on the whole run. -/
structure Reader where
  /-- The memory. -/
  read : K → Option E
  /-- The `KECCAK` table's rows. -/
  rows : Nat
  /-- Row `p`'s output. -/
  out : Nat → KeccakState
  /-- Whether `KECCAK` atoms hold of any words (`Atom.Holds`). -/
  free : Bool := false

instance : CoeFun Reader (fun _ ↦ K → Option E) := ⟨Reader.read⟩

/-- The free reader of the memory `read`: no table. -/
def Reader.freeOf (read : K → Option E) : Reader := ⟨read, 0, fun _ ↦ zeroState, true⟩

/-- The state row `p` continues: zero at `0`, else row `p - 1`'s output. -/
def Reader.prev (rd : Reader) (p : Nat) : KeccakState := if p = 0 then zeroState else rd.out (p - 1)

/-- The word `w` is a token naming `S`: `g^(q + 1)` for a row `q` whose output is `S`. -/
def Reader.TokenOf (rd : Reader) (w : E) (S : KeccakState) : Prop :=
  ∃ q, q < rd.rows ∧ w = ofK (addressOfIndex (q + 1)) ∧ rd.out q = S

/-- A call relation: callee, argument words, return words. -/
abbrev CallRel := FnId → List E → List E → Prop

/-- A `DEREF` through the pointer word `p`: `p` is in `K` and the word at `p·g^off` is `d`. -/
def LoadHolds (rd : K → Option E) (p : E) (off : Nat) (d : E) : Prop :=
  IsInK p ∧ rd (p.limb 0 * addressOfIndex off) = some d

/-- The nine message words of a `KECCAK`, from the list of their values' words (`0` past its end,
which `Atom.keccak`'s semantics excludes). -/
def cells9 (ws : List E) (c : Fin 9) : E := ws.getD c.val 0

/-- The message cells a `KECCAK` reads from the words `ws`: `0` where the flags skip the cell. -/
def cellsOf (f : KeccakFlags) (ws : List E) (c : Fin 9) : E := if f.skips c then 0 else cells9 ws c

/-- **A `KECCAK` at position `p`** on the words of its values (`keccakRow?`): its output is
Keccak-f[1600] of its input, formed from its message cells (`imm` added), the state `rd.prev p`
and some hinted value (`keccakInput`); a linked one's token is `g^p`; under a stream write cell
`0`'s low limb is zero and the two output words hold the output's value at their byte `2c`, else
its first output word is the first output cell under `w0` and its second the second under `w1`;
its token `g^(p + 1)` under `more`. -/
def KeccakAt (rd : Reader) (p : Nat) (msgs : List E) (tok : E) (outs : List E) (imm : Nat)
    (flags : KeccakFlags) : Prop :=
  (∃ (v : Vector UInt8 18) (input : KeccakState), keccakInput flags (cellsOf flags msgs) (K.ofBits imm) (rd.prev p)
      v.toList = some input ∧ rd.out p = keccakF1600 input) ∧
    (flags.linked = true → tok = ofK (addressOfIndex p)) ∧
    (match flags.sw with
      | some c => (cellsOf flags msgs 0).limb 0 = 0 ∧
          streamWindow c (outs.getD 0 0) (outs.getD 1 0) = outputValue (rd.out p)
      | none => (flags.w0 = true → outs.getD 0 0 = firstOutputCell (rd.out p)) ∧
          (flags.w1 = true → outs.getD 1 0 = secondOutputCell flags.trunc (rd.out p))) ∧
    (flags.more = true → outs.getD 2 0 = ofK (addressOfIndex (p + 1)))

/-- The relation of an atom. -/
def Atom.Holds (rd : Reader) (σ : Val) : Atom → Prop
  | .const d c => σ d = c
  | .add d a b => σ d = σ a + σ b
  | .mul d a b => σ d = σ a * σ b
  | .copy d s => σ d = σ s
  | .load d p off => LoadHolds rd (σ p) off (σ d)
  | .assertEq a b => σ a + σ b = 0
  | .assertNe x inv p => σ p = σ x * σ inv ∧ σ p = 1
  | .rangeCheck x y t1 t2 k =>
      LoadHolds rd (σ x) 0 (σ t1) ∧ σ k = σ x * σ y ∧ LoadHolds rd (σ y) 0 (σ t2)
  | .assertInK a b => IsInK (σ a) ∧ IsInK (σ b)
  | .keccak msgs tok outs imm flags =>
      msgs.length = 9 ∧ outs.length ≤ 3 ∧
        (rd.free = true ∨
          ∃ p, p < rd.rows ∧ KeccakAt rd p (msgs.map σ) (σ tok) (outs.map σ) imm flags)
  | .frameAddr p run =>
      IsInK (σ p) ∧ ∀ (k : Nat) (hk : k < run.length) (w : E),
        rd ((σ p).limb 0 * addressOfIndex k) = some w → w = σ run[k]
  | .hint _ => True
  | .touch t p => LoadHolds rd (σ p) 0 (σ t)

mutual
/-- A statement holds, then `next` (the rest of its block) holds; a `ret` hands its words to
`kret` instead. -/
def Stmt.Holds (C : CallRel) (rd : Reader) (σ : Val) :
    Stmt → Prop → (List E → Prop) → Prop
  | .atom a, next, _ => a.Holds rd σ ∧ next
  | .ite c z n, next, kret =>
      IsInK (σ c) ∧ (σ c = 0 → Stmt.HoldsList C rd σ z next kret) ∧
        (σ c ≠ 0 → Stmt.HoldsList C rd σ n next kret)
  | .match_ x arms, next, kret => Stmt.HoldsArms C rd σ x 0 arms next kret
  | .call f args rets, next, _ => C f (args.map σ) (rets.map σ) ∧ next
  | .callIf c f args, next, _ => IsInK (σ c) ∧ (σ c ≠ 0 → C f (args.map σ) []) ∧ next
  | .dispatch x fs args rets, next, _ =>
      (∃ (j : Nat) (h : j < fs.length), σ x = ofK (addressOfIndex j) ∧ C fs[j] (args.map σ)
          (rets.map σ)) ∧
        next
  | .ret vs, _, kret => kret (vs.map σ)

/-- A block holds, then `next`. -/
def Stmt.HoldsList (C : CallRel) (rd : Reader) (σ : Val) :
    List Stmt → Prop → (List E → Prop) → Prop
  | [], next, _ => next
  | s :: ss, next, kret => Stmt.Holds C rd σ s (Stmt.HoldsList C rd σ ss next kret) kret

/-- Arm `j + i` holds at `x = g^(j + i)`, for some arm `i` of the list. -/
def Stmt.HoldsArms (C : CallRel) (rd : Reader) (σ : Val) (x : V) :
    Nat → List (List Stmt) → Prop → (List E → Prop) → Prop
  | _, [], _, _ => False
  | j, a :: as, next, kret =>
      (σ x = ofK (addressOfIndex j) ∧ Stmt.HoldsList C rd σ a next kret) ∨
        Stmt.HoldsArms C rd σ x (j + 1) as next kret
end

/-- A function's relation: some valuation takes the parameters to the arguments and its body to
a `ret` of the return words. -/
def Fn.Sem (C : CallRel) (rd : Reader) (f : Fn) (args rets : List E) : Prop :=
  ∃ σ : Val, f.params.map σ = args ∧ Stmt.HoldsList C rd σ f.body False (fun rs => rs = rets)

/-- The call relation of depth `n`: calls nested at most `n` deep. -/
def Program.relN (P : Program) (rd : Reader) : Nat → CallRel
  | 0 => fun _ _ _ => False
  | n + 1 => fun f args rets => ∃ fn, P.find? f = some fn ∧ fn.Sem (P.relN rd n) rd args rets

/-- A program's call relation: every finite depth. -/
def Program.Rel (P : Program) (rd : Reader) : CallRel :=
  fun f args rets => ∃ n, P.relN rd n f args rets

end
end LeanVM.Guest.Core
