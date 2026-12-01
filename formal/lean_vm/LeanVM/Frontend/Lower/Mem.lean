/-
  LeanVM.Frontend.Lower.Mem

  Addressing, and the store path: which cell a name means, and what a write to it costs
  (`crates/zkdsl_compiler/src/lower/mem.rs` at leanVM `bf12670566`).
-/

module

public import LeanVM.Frontend.Lower.Hoist

/-!
# Addressing

Every index is bounds-checked, in every position; a store always emits, and the machine's
write-once memory decides whether it defines the cell or asserts it. The methods that lower an
expression call the walk back through `R : Rec`.
-/

namespace LeanVM.Frontend.Lower

open LeanVM.Frontend.Source

@[expose] public section

/-- If `e` names a `StackBuf` variable, its `(base, size)` (`stack_of`). -/
def stackOf (e : Expr) : M (Option (Off × Nat)) := do
  match e with
  | .var v =>
      match (← boundVal v) with
      | some (.stack base size) => return some (base, size)
      | _ => return none
  | _ => return none

/-- A read of a name nothing binds is reported as that (`check_bound`). -/
def checkBound (e : Expr) : M Unit := do
  if let .var v := e then
    if !(← get).scope.names.contains v && !(← read).constArrays.contains v then unbound v

/-- Compile-time bounds check of a heap or `addr` access (`check_heap_bound`). -/
def checkHeapBound (arr : Expr) (extra span : Nat) : M Unit := do
  let some ga ← gaddrOf arr | return
  let some base := ga.base | return
  let sat (n : Nat) : Nat := min n (u128Bound - 1)
  let exp := sat (ga.exp + extra)
  let end_ := sat (exp + span)
  if let some (start, len) := ga.run then
    if exp < start || end_ > start + len then
      let off := exp - start
      let what := if span == 1 then s!"index {off}" else s!"slice {off}:{sat (off + span)}"
      fail s!"frame {what} out of bounds for the StackBuf({len}) named by `addr`"
    return
  let some size := (← get).heapSizes[base]? | return
  if end_ > size then
    let names := (← get).scope.names.toList.filterMap fun (n, b) => match b.val with
      | .scalar c => if c == base then some n else none
      | _ => none
    let name := (names.foldl (fun m n => match m with
      | some x => some (if decide (n < x) then n else x)
      | none => some n) none).getD "?"
    if span == 1 then fail s!"heap index {exp} out of bounds for `{name}` (HeapBuf size {size})"
    fail s!"heap slice {exp}:{end_} out of bounds for `{name}` (HeapBuf size {size})"

/-- `addr(sb)`: the address of a `StackBuf`'s first cell (`stack_addr`). -/
def stackAddr (args : List Expr) : M GAddr := do
  let [a] := args | fail "addr(buf) takes one StackBuf"
  checkBound a
  let some (base, len) ← stackOf a
    | fail s!"addr() names a frame run, so it takes a StackBuf, got `{a.debug}`"
  modify fun s => { s with addrTaken := true }
  return { base := some (← selfFp), exp := base, run := some (base, len) }

/-- Realize a `GAddr` into a cell holding its value (`materialize`). -/
def materialize (ga : GAddr) : M Off := do
  match ga with
  | { base := some c, exp := 0, .. } => return c
  | { base := none, exp, .. } => constCell (gPow exp)
  | { base := some c, exp, .. } =>
      let mats := ((← get).scope.matCells[c]?).getD #[]
      if let some (_, o) := mats.find? (·.1 == exp) then return o
      let has (e : Nat) : M Bool := return (← get).scope.constCells.contains (gPow e)
      let from_ ← if ← has exp then pure none else do
        let mut best : Option (Nat × Off) := none
        for (e, src) in #[(0, c)] ++ mats do
          if e < exp && (← has (exp - e)) then
            -- `max_by_key` keeps the last of equal keys.
            if best.all fun b => b.1 ≤ e then best := some (e, src)
        pure best
      let (src, k) ← match from_ with
        | some (e, src) => do pure (src, ← constCell (gPow (exp - e)))
        | none => do pure (c, ← constCell (gPow exp))
      let o ← pure_ .mul src k
      modify fun s => { s with scope.matCells :=
        s.scope.matCells.insert c ((((s.scope.matCells[c]?).getD #[])).push (exp, o)) }
      return o

/-- Address `arr·g^extra` as `(base_cell, β)`, its `span` cells bounds-checked (`heap_base`). -/
def heapBase (R : Rec) (arr : Expr) (extra span : Nat) : M (Off × Nat) := do
  checkHeapBound arr extra span
  if let some ga ← gaddrOf arr then
    if let some base := ga.base then
      let exp := ga.exp + extra
      if exp < u128Bound && exp ≤ foldMax then return (base, exp)
  let a ← R.expr arr
  if extra == 0 then return (a, 0)
  let k ← constCell (gPow extra)
  return (← pure_ .mul a k, 0)

/-- A heap access with a runtime index: a constant g-power factor goes into `β` (`array_ptr`). -/
def arrayPtr (R : Rec) (arr idx : Expr) : M (Off × Nat) := do
  if let .mul a b := idx then
    for (c, r) in [(a, b), (b, a)] do
      if let some k ← constGpow c then
        let la ← R.expr arr
        let lr ← R.expr r
        return (← pure_ .mul la lr, k)
  let la ← R.expr arr
  let li ← R.expr idx
  return (← pure_ .mul la li, 0)

/-- `heap_addr` of the first of `span` consecutive cells (`heap_addr_span`). -/
def heapAddrSpan (R : Rec) (arr idx : Expr) (span : Nat) : M (Off × Nat) := do
  checkBound arr
  let known ← eval idx
  let arrays := (← read).constArrays
  let element := match idx with
    | .index (.var v) _ => arrays.contains v
    | _ => false
  let plainInt := known.int.any (· != 1) && !element
  if plainInt || known.addr.isNone then
    if let some c := known.field then
      match known.diverging, smallGpow c with
      | some (n, _), _ =>
          fail s!"heap index reads as the integer {n} but as the field constant {hexAlt c.c1.toNat}:\
{hexAlt c.c0.toNat}, so it would name two different cells. Write `buf[GEN ** k]` for cell k"
      | none, some k =>
          if plainInt then
            fail s!"heap index is a plain integer naming cell {k}, while the slice `buf[n:n + 1]` reads the \
same number as cell n. Write `buf[GEN ** {k}]` and say which you mean"
          return ← heapBase R arr k span
      | none, none =>
          fail s!"heap index folds to the field constant {hexAlt c.c1.toNat}:{hexAlt c.c0.toNat}, which is not a \
g-power up to g^{foldMax}, so it names no heap cell (did an integer index leak in from a StackBuf conversion?)"
  match known.addr with
  | some { base := none, exp, .. } => return ← heapBase R arr exp span
  | some { base := some ib, exp, .. } =>
      if let some ga ← gaddrOf arr then
        if let some ab := ga.base then
          let total := ga.exp + exp
          if total < u128Bound && total ≤ foldMax then
            return (← pure_ .mul ab ib, total)
  | none => pure ()
  arrayPtr R arr idx

/-- Address `arr[idx]` as `(base_cell, β)` (`heap_addr`). -/
def heapAddr (R : Rec) (arr idx : Expr) : M (Off × Nat) := heapAddrSpan R arr idx 1

/-- Resolve an expression naming a run of consecutive cells (`cell_run`). -/
def cellRun (R : Rec) (e : Expr) : M CellRun := do
  match e with
  | .var _ =>
      checkBound e
      let some (base, len) ← stackOf e
        | fail s!"only a StackBuf names a run of cells unsliced, got `{e.debug}`; slice a \
HeapBuf instead: `buf[lo:lo + k]`"
      return .stack base len
  | .slice arr lo hi =>
      match ← tryConstIndex lo, ← tryConstIndex hi with
      | some lo, some hi =>
          if lo ≥ hi then fail s!"empty slice {lo}:{hi}"
          let len := hi - lo
          if let some (base, size) ← stackOf arr then
            if hi > size then fail s!"slice {lo}:{hi} out of bounds (StackBuf size {size})"
            return .stack (base + lo) len
          let (ptr, lo) ← heapBase R arr lo len
          return .heap ptr lo len
      | _, _ =>
          if (← stackOf arr).isSome then
            fail "a StackBuf slice needs compile-time bounds (frame offsets are baked into the bytecode)"
          let some k := plusK lo hi
            | fail s!"a runtime slice must be `buf[i:i + k]`, got `{lo.debug}:{hi.debug}`"
          if k ≥ u32Bound then fail s!"slice length {k} does not fit in u32"
          if k == 0 then fail s!"a runtime slice `{lo.debug}:{hi.debug}` has length 0, so it names no cell"
          let (ptr, lo') ← heapAddrSpan R arr lo k
          return .heap ptr lo' k
  | other => fail s!"expected a StackBuf, a StackBuf slice, or a HeapBuf slice, got `{other.debug}`"

/-- One `DEREF` per cell between a heap run and a stack run (`deref_run`). -/
def derefRun (ptr lo len run : Nat) : M Unit :=
  (List.range len).forM fun k => deref ptr (lo + k) (run + k) .cell

/-- A fresh stack run holding the heap run of `len` cells (`heap_to_stack`). -/
def heapToStack (ptr lo len : Nat) : M Off := do
  let run ← allocStack len
  derefRun ptr lo len run
  return run

end
end LeanVM.Frontend.Lower
