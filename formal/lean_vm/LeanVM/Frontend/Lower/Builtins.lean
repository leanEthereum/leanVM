/-
  LeanVM.Frontend.Lower.Builtins

  The precompile and the hints: the two places a value arrives without an instruction computing
  it (`crates/zkdsl_compiler/src/lower/builtins.rs` at leanVM `bf12670566`).
-/

module

public import LeanVM.Frontend.Lower.Call

/-!
# Builtins

`keccak` and `keccak_cells` are statements: they write the sponge state into a run the caller
names, so a pre-written destination checks the digest instead of computing it. A hint writes values
the prover chose, and names its destination's physical cells; the program must constrain them.
-/

namespace LeanVM.Frontend.Lower

open LeanVM.Frontend.Source

@[expose] public section

/-- Cells a sponge state occupies (`STATE_CELLS`). -/
def stateCells : Nat := 13

/-- The rate cells a block covers (`BLOCK_CELLS`). -/
def blockCells : Nat := 9

/-- Bytes a block absorbs (`RATE`). -/
def rate : Nat := 136

/-- The padding's first and last bytes (`keccak256::PAD_FIRST`, `PAD_LAST`). -/
def padFirst : Nat := 0x01
def padLast : Nat := 0x80

/-- The permutations a message of `len` bytes takes (`keccak256::permutations`). -/
def permutations (len : Nat) : Nat := len / rate + 1

/-- The largest `nbits` a `hint_decompose_*_exponent` accepts (`MAX_EXPONENT_BITS`). -/
def maxExponentBits : Nat := 40

/-- The last rate lane of a 64-byte message's one block (`two_to_one_close`). -/
def twoToOneClose : W := ⟨(0x80 : UInt64) <<< 56, 0⟩

/-- A cell holding the padding's first byte at its start (`keccak_pad_value`). -/
def keccakPadValue : W := ⟨padFirst.toUInt64, 0⟩

/-- Where a `keccak` writes (`KeccakOut`): the stack run its instruction targets, the output cells,
and a heap run `(ptr, lo)` to copy them to. -/
structure KeccakOut where
  state : Off
  cells : OutCells
  heap : Option (Off × Nat)

/-- One message cell of a `keccak` block (`SpongeCell`). -/
inductive SpongeCell where
  | zero
  | const (v : W)
  | cell (o : Off)
  deriving Inhabited, BEq

/-- The five cells `[pad, 0, 0, 0, 0]` every `keccak` in this scope shares (`keccak_pad_run`). -/
def keccakPadRun : M Off := do
  if let some o := (← get).scope.keccakPad then return o
  let o ← allocStack 5
  for k in [0:5] do
    let value := if k == 0 then keccakPadValue else W.zero
    setConst (o + k) value
    modify fun s => { s with scope.constCells :=
      if s.scope.constCells.contains value then s.scope.constCells else s.scope.constCells.insert value (o + k) }
  modify fun s => { s with scope.keccakPad := some o }
  return o

/-- A frame cell holding `c` (`sponge_cell`). -/
def spongeCell (c : SpongeCell) : M Off := do
  match c with
  | .zero => return (← keccakPadRun) + 1
  | .const v => if v == keccakPadValue then keccakPadRun else constCell v
  | .cell o => return o

/-- `state ⊕ c`, into `dst` if given (`sponge_xor`). -/
def spongeXor (state : Off) (c : SpongeCell) (dst : Option Off) : M Off := do
  if c == .zero then
    match dst with
    | some d => copy state d; return d
    | none => return state
  let other ← spongeCell c
  let d ← match dst with
    | some d => pure d
    | none => fresh
  emit (.xor state other d)
  return d

/-- Four consecutive frame cells holding `cells` (`sponge_run`). -/
def spongeRun (cells : Array SpongeCell) : M Off := do
  let at_ (k : Nat) : Option Off := match cells[k]! with
    | .cell o => if o ≥ k then some (o - k) else none
    | _ => none
  if let some base := at_ 0 then
    if (List.range cells.size).drop 1 |>.all fun k => at_ k == some base then return base
  let isZero (c : SpongeCell) := c == .zero
  if cells.all isZero then return (← keccakPadRun) + 1
  if cells[0]! == .const keccakPadValue && (cells.extract 1 cells.size).all isZero then return ← keccakPadRun
  let t ← allocStack cells.size
  for (c, j) in cells.toList.zipIdx do
    let dst := t + j
    match c with
    | .zero => setConst dst W.zero
    | .const v => setConst dst v
    | .cell o => copy o dst
  return t

/-- The `m` and `tail` cells of a `KECCAK` reading the block's first eight cells (`keccak_rate`). -/
def keccakRate (block : Array SpongeCell) (st : Option Off) : M (Array Off × Off) := do
  let some st := st | do
    let m ← #[0, 1, 2, 3].mapM fun i => spongeCell block[i]!
    return (m, ← spongeRun (block.extract 4 8))
  let m ← #[0, 1, 2, 3].mapM fun i => spongeXor (st + i) block[i]! none
  if (block.extract 4 8).all (· == .zero) then return (m, st + 4)
  let tail ← allocStack 4
  for j in [0:4] do
    let _ ← spongeXor (st + 4 + j) block[4 + j]! (some (tail + j))
  return (m, tail)

/-- XOR the byte `v` into byte `at` of the message cells (`xor_byte`). -/
def xorByte (cells : Array SpongeCell) (at_ v : Nat) : M (Array SpongeCell) := do
  let (cell, byte) := (at_ / 16, at_ % 16)
  let w : UInt64 := (v * 2 ^ (8 * (byte % 8))).toUInt64
  let v : W := if byte < 8 then ⟨w, 0⟩ else ⟨0, w⟩
  let new ← match cells[cell]! with
    | .zero => pure (SpongeCell.const v)
    | .const c => pure (SpongeCell.const (c + v))
    | .cell o => do
        let k ← constCell v
        let dst ← fresh
        emit (.xor o k dst)
        pure (SpongeCell.cell dst)
  return cells.set! cell new

/-- The `KECCAK` blocks absorbing `cells` into `state` (`emit_keccak_message`). -/
def emitKeccakMessage (cells : Array SpongeCell) (finalLen : Option Nat) (state : Option Off)
    (out : KeccakOut) (padded : Bool) : M Unit := do
  let blocks := match finalLen with
    | some len => permutations len
    | none => (16 * cells.size + rate - 1) / rate
  let read := 17 * (blocks - 1) / 2 + blockCells
  let mut cells := cells
  if cells.size < read then cells := cells ++ Array.replicate (read - cells.size) SpongeCell.zero
  if let some len := finalLen then
    if !padded then
      let past := (len + 15) / 16
      if let some k := (List.range cells.size).drop past |>.find? fun k => cells[k]! != .zero then
        fail s!"keccak len= {len} ends before message cell {k}, which is not a literal 0"
      cells ← xorByte cells len padFirst
    cells ← xorByte cells (blocks * rate - 1) padLast
  let mut state := state
  for k in [0:blocks] do
    let last := k + 1 == blocks
    let (c, outCells) ← if last then pure (out.state, out.cells) else do pure (← allocStack stateCells, OutCells.all)
    let block := cells.extract (17 * k / 2) (17 * k / 2 + blockCells)
    let (m, tail) ← keccakRate block state
    let b8 ← match state with
      | none => spongeCell block[8]!
      | some st => spongeXor (st + 8) block[8]! none
    let cap ← match state with
      | some st => pure (st + 9)
      | none => do pure ((← keccakPadRun) + 1)
    emit (.keccak m tail b8 cap c (k % 2 == 1) (!last && k % 2 == 0) outCells)
    state := some c

/-- Where a `keccak` writes (`keccak_out`). -/
def keccakOut (R : Rec) (e : Expr) : M KeccakOut := do
  let cellsOf (len : Nat) : OutCells := match len with
    | 1 => .one
    | 2 => .two
    | _ => .all
  match ← cellRun R e with
  | .stack base len =>
      if len == 1 || len == 2 || len ≥ stateCells then return { state := base, cells := cellsOf len, heap := none }
  | .heap ptr lo len =>
      if len == 1 || len == 2 || len == stateCells then
        return { state := ← allocStack len, cells := cellsOf len, heap := some (ptr, lo) }
  fail s!"a keccak destination is a {stateCells}-cell run (the state), a 2-cell run (the digest) or a 1-cell \
run (its first cell)"

/-- Copy what `keccak_out` promised out of the state written (`keccak_finish`). -/
def keccakFinish (out : KeccakOut) : M Unit := do
  if let some (ptr, lo) := out.heap then derefRun ptr lo out.cells.cells out.state

/-- The message length `len=` names (`keccak_len`). -/
def keccakLen (kwargs : List (String × Expr)) (n : Nat) : M Nat := do
  let some e := kwargs.lookup "len" | return 16 * n
  let some len ← tryConstInt e | fail s!"keccak `len` must be a compile-time integer, got `{e.debug}`"
  if len > 16 * n then fail s!"keccak len= {len} is past the {16 * n} bytes of its {n} cells"
  return len

/-- Rust's `{:?}` of a list of strings. -/
def debugStrs (xs : List String) : String := "[" ++ ", ".intercalate (xs.map Str.debug) ++ "]"

/-- The keywords after the positional arguments, checked against `allowed` (`keccak_kwargs`). -/
def keccakKwargs (args : List Expr) (f : String) (positional allowed : List String) :
    M (List (String × Expr)) := do
  let isKw : Expr → Bool := fun
    | .call name _ => name.startsWith "__kw_"
    | _ => false
  let firstKw := (args.findIdx? isKw).getD args.length
  if firstKw != positional.length then
    fail s!"{f} takes {positional.length} positional arguments: ({", ".intercalate positional})"
  let kws := args.drop firstKw
  if !kws.all (fun | .call name [_] => name.startsWith "__kw_" | _ => false) then
    fail "keyword arguments must follow the positional keccak arguments"
  let mut kwargs : List (String × Expr) := []
  for kw in kws do
    let .call name [value] := kw | throw "unreachable"
    let key := String.ofList (name.toList.drop 5)
    if (kwargs.lookup key).isSome then fail s!"duplicate keccak keyword `{key}`"
    kwargs := kwargs ++ [(key, value)]
  if !kwargs.all fun (k, _) => allowed.contains k then
    let bad := ((kwargs.map (·.1)).filter (!allowed.contains ·)).toArray.qsort (· < ·)
    fail s!"unknown keccak keyword {debugStrs bad.toList}; the keywords are {debugStrs allowed}"
  return kwargs

/-- The message cells `e` names (`sponge_cells`). -/
def spongeCells (R : Rec) (e : Expr) : M (Array SpongeCell) := do
  if let .list words := e then
    return ← words.toArray.mapM fun w => do
      match ← tryConstInt w with
      | some 0 => pure SpongeCell.zero
      | _ => pure (SpongeCell.cell (← R.expr w))
  let (base, len) ← match ← cellRun R e with
    | .stack base len => pure (base, len)
    | .heap ptr lo len => do pure (← heapToStack ptr lo len, len)
  return (List.range len).toArray.map fun k => .cell (base + k)

/-- A `keccak` operand of exactly `n` cells (`keccak_operand`). -/
def keccakOperand (R : Rec) (e : Expr) (n : Nat) : M (Array SpongeCell) := do
  let cells ← spongeCells R e
  if cells.size != n then
    match e with
    | .list _ => fail s!"a keccak operand written as a list needs exactly {n} words, got {cells.size}"
    | _ => fail s!"this keccak operand spans exactly {n} cells; slice a larger buffer: `buf[lo:lo + {n}]`"
  return cells

/-- `cell_run`, or nothing when `e` is no run (`try_cell_run`). -/
def tryCellRun (R : Rec) (e : Expr) : M (Option CellRun) := do
  match e with
  | .var _ | .slice .. => return some (← cellRun R e)
  | _ => return none

/-- The cells holding the last `n` cells of a previous 13-cell output (`prev_state`). -/
def prevState (R : Rec) (e : Expr) (n : Nat) : M (Option Off) := do
  let some run ← tryCellRun R e | return none
  match run with
  | .stack base len =>
      if len ≥ stateCells then return some (base + stateCells - n)
      if len == n then return some base
      return none
  | .heap ptr lo len =>
      if len == stateCells || len == n then return some (← heapToStack ptr (lo + len - n) n)
      return none

/-- `pad_tail=1`: the `tail` slice's cells from `len` on set to the padding
(`pad_tail_in_place`). -/
def padTailInPlace (R : Rec) (kwargs : List (String × Expr)) (cells : Array SpongeCell) (len : Nat) :
    M Unit := do
  let tailN := 4
  let padTail ← match kwargs.lookup "pad_tail" with
    | some e => tryConstInt e
    | none => pure none
  if padTail != some 1 then fail "keccak pad_tail= takes 1"
  let base ← match kwargs.lookup "tail" with
    | some tail => do
        match ← tryCellRun R tail with
        | some (.stack base _) => pure base
        | _ => fail "keccak pad_tail=1 needs tail= a StackBuf slice"
    | none => fail "keccak pad_tail=1 needs tail= a StackBuf slice"
  let past := len / 16
  if len % 16 != 0 || !(tailN ≤ past && past < cells.size) then
    fail s!"keccak pad_tail=1 needs len= ending a tail cell (64, 80, 96 or 112), got {len}"
  let lo := base + (past - tailN)
  let hi := base + (cells.size - tailN)
  if (cells.extract 0 tailN).any fun | .cell o => lo ≤ o && o < hi | _ => false then
    fail "keccak pad_tail=1: a or b reads a cell past len, which the padding sets"
  for o in [lo:hi] do
    setConst o (if o == lo then keccakPadValue else W.zero)

/-- `keccak(a, b, out, tail=, len=, cap=, pad_tail=)` (`lower_keccak`). -/
def lowerKeccak (R : Rec) (args : List Expr) : M Unit := do
  let kwargs ← keccakKwargs args "keccak" ["a", "b", "out"] ["tail", "len", "cap", "pad_tail"]
  let mut cells ← keccakOperand R args[0]! 2
  cells := cells ++ (← keccakOperand R args[1]! 2)
  if let some tail := kwargs.lookup "tail" then
    cells := cells ++ (← keccakOperand R tail 4)
  if let some capE := kwargs.lookup "cap" then
    if (kwargs.lookup "len").isSome || (kwargs.lookup "pad_tail").isSome then
      fail "keccak cap= is an overwrite duplex step: it takes no len= or pad_tail="
    let some cap ← prevState R capE 5
      | fail s!"keccak cap= must be a previous {stateCells}-cell output or its last five cells"
    cells := (cells ++ Array.replicate 8 SpongeCell.zero).extract 0 8
    let out ← keccakOut R args[2]!
    let (m, tail) ← keccakRate cells none
    emit (.keccak m tail cap (cap + 1) out.state false false out.cells)
    keccakFinish out
    return
  let len ← keccakLen kwargs cells.size
  let padded := (kwargs.lookup "pad_tail").isSome
  if padded then padTailInPlace R kwargs cells len
  let out ← keccakOut R args[2]!
  emitKeccakMessage cells (some len) none out padded
  keccakFinish out

/-- `keccak_cells(cells, out, state=, len=, final=)` (`lower_keccak_cells`). -/
def lowerKeccakCells (R : Rec) (args : List Expr) : M Unit := do
  let kwargs ← keccakKwargs args "keccak_cells" ["cells", "out"] ["state", "len", "final"]
  let list ← match args[0]! with
    | .listComp body var lo hi => do
        let bound (e : Expr) : M Nat := do
          let some n ← tryConstInt e
            | fail s!"a list comprehension's bounds must be compile-time integers, got `{e.debug}`"
          pure n
        let lo ← bound lo
        let hi ← bound hi
        pure (Expr.list ((List.range (hi - lo)).map fun i => body.subst var (.lit (lo + i))))
    | e => pure e
  let cells ← spongeCells R list
  if cells.isEmpty then fail "keccak_cells hashes at least one cell"
  let isFinal ← match kwargs.lookup "final" with
    | some e => do
        let some n ← tryConstInt e | fail s!"keccak `final` must be a compile-time integer, got `{e.debug}`"
        pure (n != 0)
    | none => pure true
  let finalLen ← if isFinal then pure (some (← keccakLen kwargs cells.size)) else do
    if (kwargs.lookup "len").isSome then fail "keccak_cells final=0 absorbs whole cells: it takes no len="
    pure none
  let state ← match kwargs.lookup "state" with
    | some st => do
        let some s ← prevState R st stateCells
          | fail s!"keccak_cells state= must be the {stateCells}-cell run a previous keccak wrote"
        pure (some s)
    | none => pure none
  let out ← keccakOut R args[1]!
  emitKeccakMessage cells finalLen state out false
  keccakFinish out

/-- A computed-advice bit buffer's destination (`bits_dest`). -/
def bitsDest (R : Rec) (e : Expr) (nbits : Nat) (what : String) : M BitsDest := do
  match ← stackOf e with
  | some (base, len) =>
      if len < nbits then fail s!"{what} needs {nbits} cells, its StackBuf destination has {len}"
      return .stack base
  | none =>
      checkHeapBound e 0 nbits
      return .heap (← R.expr e)

/-- `hint_witness(dest, "name")` (`lower_hint_witness`). -/
def lowerHintWitness (R : Rec) (dest : Expr) (name : String) : M Unit := do
  let hint ← match ← cellRun R dest with
    | .stack base len => pure (RHint.witnessStack name base len)
    | .heap ptr lo len => pure (RHint.witnessHeap name ptr lo len)
  pushHint (.resolved hint)

/-- The statement-position builtins; `true` if `f` was one (`lower_builtin`). -/
def lowerBuiltin (R : Rec) (f : String) (args : List Expr) : M Bool := do
  match f with
  | "hint_decompose_bits" | "hint_decompose_bits_exponent" =>
      let plain := f == "hint_decompose_bits"
      if args.length != 3 then fail s!"{f} takes `(bits, value, nbits)`, got {args.length} arguments"
      let nbits ← constIndex args[2]!
      if !plain && nbits > maxExponentBits then fail s!"{f} writes at most {maxExponentBits} bits, got {nbits}"
      let bits ← bitsDest R args[0]! nbits f
      let value ← R.expr args[1]!
      if plain then
        if nbits > 128 then fail s!"{f} reads {nbits} bits of a 128-bit word"
        pushHint (.resolved (.bitDecompose value bits nbits))
      else pushHint (.resolved (.bitDecomposeExp value bits nbits))
  | "hint_windows_exponent" =>
      if !(5 ≤ args.length && args.length ≤ 6) then
        fail s!"{f} takes `(dest, value, start, width, count[, at])`, got {args.length} arguments"
      let start ← constIndex args[2]!
      let width ← constIndex args[3]!
      let count ← constIndex args[4]!
      if !(1 ≤ width && width ≤ 16) || start + width * count > 128 then
        fail s!"{f}: windows of 1..=16 bits inside a 128-bit word"
      let at_ ← match args[5]? with
        | some a => constIndex a
        | none => pure 0
      let dest ← bitsDest R args[0]! (min (at_ + count) (u32Bound - 1)) f
      let value ← R.expr args[1]!
      pushHint (.resolved (.windowsExp value dest at_ start width count))
  | "hint_decompose_digits_exponent" =>
      if args.length != 6 then
        fail s!"{f} takes `(dest, value, nbits, ndigits, digit_bits, start)`, got {args.length} arguments"
      let nbits ← constIndex args[2]!
      let ndigits ← constIndex args[3]!
      let digitBits ← constIndex args[4]!
      if nbits > maxExponentBits || !(1 ≤ digitBits && digitBits ≤ 16) then
        fail s!"{f}: nbits <= {maxExponentBits} and 1 <= digit_bits <= 16"
      let dst ← bitsDest R args[0]! ndigits f
      let value ← R.expr args[1]!
      let (start, startCell) ← match ← tryConstInt args[5]! with
        | some _ => do pure (← constIndex args[5]!, none)
        | none => do pure (0, some (← R.expr args[5]!))
      pushHint (.resolved (.digitDecomposeExp value dst nbits ndigits digitBits start startCell))
  | "keccak" => lowerKeccak R args
  | "keccak_cells" => lowerKeccakCells R args
  | "assert_in_k" =>
      if args.length != 2 then fail "assert_in_k(a, b) takes two scalar cells"
      let a ← R.expr args[0]!
      let b ← R.expr args[1]!
      let z ← zero
      emit (.jump z a b)
  | "assert_gpow" =>
      if args.length != 1 then fail "assert_gpow(x) takes one scalar cell"
      let x ← R.expr args[0]!
      let t ← fresh
      deref x 0 t .cell
  | "hint_f128_limbs" =>
      if args.length != 2 then
        fail s!"hint_f128_limbs takes two arguments, `(dest, value)`, got {args.length}"
      checkBound args[0]!
      let some (base, len) ← stackOf args[0]!
        | fail s!"hint_f128_limbs writes 1..=2 frame cells, so its destination must be a \
StackBuf, got `{args[0]!.debug}`"
      if !(1 ≤ len && len ≤ 2) then fail "hint_f128_limbs destination must have 1..=2 cells"
      let value ← R.expr args[1]!
      pushHint (.resolved (.fieldLimbs value base len))
  | _ => return false
  return true

end
end LeanVM.Frontend.Lower
