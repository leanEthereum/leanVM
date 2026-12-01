/-
  LeanVM.Frontend.Lower.Hoist

  A run's reservations in the order of the proof's memory model
  (`crates/zkdsl_compiler/src/lower/hoist.rs` at leanVM `bf12670566`): each call instance's frame,
  then its `HeapBuf`s in the order it allocates them, then its callees' subtrees.
-/

module

public import LeanVM.Frontend.Lower.Eval

/-!
# Hoisting `HeapBuf` reservations

The interpreter reserves in execution order, so a `HeapBuf` some run allocates after a call would
land past that callee's subtree. Its hint moves to just before the function's first call, which
changes no instruction. A buffer whose size is not known there, that not every run reaches, or that
would pass one some run allocates before it, is a compile error. Control flow inside a function only
runs forward, so code order is execution order.
-/

namespace LeanVM.Frontend.Lower

@[expose] public section

/-- A reservation's pointer cell, and whether it is a callee's frame (`reservation`). -/
def reservation : Hint → Option (Off × Bool)
  | .allocFrame ptr _ | .allocLoopFrames ptr _ _ _ | .allocArm ptr _ _ => some (ptr, true)
  | .allocBuffer ptr _ | .allocBufferDyn ptr _ => some (ptr, false)
  | _ => none

/-- The cells `[base, base + len)`. -/
def cellRange (base len : Nat) : List Off := (List.range len).map (base + ·)

/-- The frame cells a hint writes, of those a `HeapBuf` size may be (`hint_writes`). -/
def hintWrites : Hint → List Off
  | .resolved (.witnessStack _ base len) | .resolved (.fieldLimbs _ base len) => cellRange base len
  | .resolved (.log2Ceil _ dst _ _) | .resolved (.inverse _ dst) => [dst]
  | .resolved (.bitDecompose _ (.stack base) n) | .resolved (.bitDecomposeExp _ (.stack base) n) =>
      cellRange base n
  | .resolved (.digitDecomposeExp _ (.stack base) _ nd _ _ _) => cellRange base nd
  | .resolved (.windowsExp _ (.stack base) at_ _ _ count) => cellRange (base + at_) count
  | _ => []

/-- The frame cells written once an instruction has run (`touched`). -/
def touched : LOp → List Off
  | .set o _ => [o]
  | .xor a b c | .mul a b c | .solve a b c | .copy a b c => [a, b, c]
  | .deref o1 .. => [o1]
  | .jump .. => []
  | .slot x .. => [x]
  | .keccak .. => []

/-- Queue a reservation (`reserve`). -/
def reserve (hint : Hint) : M Unit := do
  let st ← get
  let site : Site := { stmtStart := st.stmtStart, line := st.curLine, name := st.letName }
  let some (ptr, _) := reservation hint | throw "a frame or `HeapBuf` reservation"
  modify fun s => { s with reservations := s.reservations.insert ptr site, pending := s.pending.push hint }

/-- Every reservation in code order: its instruction, its place among the hints, its pointer cell,
whether a callee's frame (`reservation_hints`). -/
def reservationHints (st : St) : Array (Nat × Nat × Off × Bool) := Id.run do
  let mut out := #[]
  for i in [0:st.code.size] do
    let hs := st.code[i]!.hints
    for j in [0:hs.size] do
      if let some (ptr, frame) := reservation hs[j]! then out := out.push (i, j, ptr, frame)
  return out

/-- Whether `p` starts with `q`. -/
def startsWith (p q : Array (Nat × Nat)) : Bool :=
  q.size ≤ p.size && (List.range q.size).all fun k => p[k]! == q[k]!

/-- Whether some run executes instruction `a`, then goes on to `b` (`runs_on_to`). -/
def runsOnTo (st : St) (a b : Nat) : Bool :=
  let pa := st.codePath[a]!
  let pb := st.codePath[b]!
  let apart := match (pa.toList.zip pb.toList).find? fun (x, y) => x != y with
    | some (x, y) => x.1 == y.1
    | none => false
  !apart && !st.returns.any fun r => a ≤ r && r < b && startsWith pa st.codePath[r]!

/-- The cells written on every run through `code[lo, hi)`, at path depth `level` (`written_in`). -/
partial def writtenIn (st : St) (lo hi level : Nat) : Std.HashSet Off := Id.run do
  let mut written : Std.HashSet Off := {}
  -- Each branch at this level, what each of its arms writes, in the order the branches are met.
  let mut arms : Array (Nat × Array (Option (Std.HashSet Off))) := #[]
  let mut k := lo
  while k < hi do
    match (st.codePath[k]!)[level]? with
    | none =>
        let ins := st.code[k]!
        for h in ins.hints do
          for c in hintWrites h do written := written.insert c
        for c in touched ins.op do written := written.insert c
        k := k + 1
    | some (branch, arm) =>
        let mut e := k
        while e < hi && (st.codePath[e]!)[level]? == some (branch, arm) do e := e + 1
        let n := st.branches[branch]!
        let w := writtenIn st k e (level + 1)
        match arms.findIdx? (·.1 == branch) with
        | some idx => arms := arms.modify idx fun (b, v) => (b, v.set! arm (some w))
        | none => arms := arms.push (branch, (Array.replicate n none).set! arm (some w))
        k := e
  for (_, each) in arms do
    if each.all (·.isSome) then
      match each.toList with
      | some first :: rest =>
          for o in first do
            if rest.all fun w => (w.getD {}).contains o then written := written.insert o
      | _ => pure ()
  return written

/-- The `k` with `g^k` in `cell` by a `SET` at depth `0` before instruction `before`
(`constant_exponent`). -/
def constantExponent (st : St) (cell : Off) (before : Nat) : Option Nat := do
  let v ← (List.range before).findSome? fun i =>
    match st.code[i]!.op with
    | .set o (.const v) => if o == cell && st.codePath[i]!.isEmpty then some v else none
    | _ => none
  let k ← smallGpow v
  if k < u32Bound then some k else none

/-- Hint `j` of instruction `i`, sized where the cells `written` are (`sized_by`). -/
def sizedBy (st : St) (i j : Nat) (written : Std.HashSet Off) : Option Hint :=
  match st.code[i]!.hints[j]! with
  | .allocBufferDyn ptr size =>
      if written.contains size then some (.allocBufferDyn ptr size)
      else (constantExponent st size i).map fun k => .allocBuffer ptr k
  | h => some h

/-- Each moved hint, removed from its place, inserted at `at_` in order (`move_hints`). -/
def moveHints (moved : Array (Nat × Nat × Hint)) (at_ : Nat × Nat) : M Unit := do
  modify fun s => Id.run do
    let mut code := s.code
    for (i, j, _) in moved.reverse do
      code := code.modify i fun ins => { ins with hints := ins.hints.eraseIdx! j }
    let hs := moved.map (·.2.2)
    code := code.modify at_.1 fun ins =>
      { ins with hints := ins.hints.extract 0 at_.2 ++ hs ++ ins.hints.extract at_.2 ins.hints.size }
    return { s with code }

/-- Move the `HeapBuf` reservations some run reaches after a call to just before the function's
first call (`hoist_heap_bufs`); `some` an error when one cannot move. -/
def hoistHeapBufs : M (Option String) := do
  let st ← get
  let fnName := (← read).fnName
  let argCells := (← read).argCells
  let sites := (reservationHints st).map fun (i, j, ptr, frame) => (i, j, frame, st.reservations[ptr]!)
  let frames := (sites.filter (·.2.2.1)).map fun s => (s.1, s.2.1)
  let lt (a b : Nat × Nat) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
  let late := sites.filter fun (i, j, frame, _) =>
    !frame && frames.any fun f => lt f (i, j) && runsOnTo st f.1 i
  if late.isEmpty then return none
  let some (fi, fj, _, first) := sites.find? (·.2.2.1) | throw "a call precedes a late `HeapBuf`"
  let at_ := if st.codePath[fi]!.isEmpty then (fi, fj) else first.stmtStart
  if !st.codePath[at_.1]!.isEmpty then throw "a statement at depth 0 starts at depth 0"
  let le (a b : Nat × Nat) : Bool := !lt b a
  for (i, j, _, site) in late do
    let stays := sites.filter fun (k, l, frame, _) =>
      !frame && le at_ (k, l) && lt (k, l) (i, j) && !late.any fun m => m.1 == k && m.2.1 == l
    if let some (_, _, _, stay) := stays.find? fun s => runsOnTo st s.1 i then
      return some s!"line {site.line}: `HeapBuf` `{site.name.getD "?"}` in `{fnName}` follows the function's first \
call (line {first.line}), so it is allocated before the statement holding that call, which would put it ahead of \
`HeapBuf` `{stay.name.getD "?"}` (line {stay.line}): allocate `{stay.name.getD "?"}` before that statement, or move \
the code from it on into a function of its own"
  let mut written := writtenIn st 0 at_.1 0
  for c in [2:2 + argCells] do written := written.insert c
  for h in st.code[at_.1]!.hints.extract 0 at_.2 do
    for c in hintWrites h do written := written.insert c
  let mut moved := #[]
  for (i, j, _, site) in late do
    let reached := st.codePath[i]!.isEmpty && !st.returns.any fun r => at_.1 ≤ r && r < i
    match (if reached then sizedBy st i j written else none) with
    | some sized => moved := moved.push (i, j, sized)
    | none =>
        return some s!"line {site.line}: `HeapBuf` `{site.name.getD "?"}` in `{fnName}` follows the function's first \
call (line {first.line}): it must be allocated on every path, its size computed before that call"
  moveHints moved at_
  return none

/-- Move the `HeapBuf` reservations at depth `0` past the function's first branch to just before
its jump, where possible (`hoist_past_first_branch`). -/
def hoistPastFirstBranch : M Unit := do
  let st ← get
  let argCells := (← read).argCells
  let some k := st.codePath.findIdx? (!·.isEmpty) | return
  let isJump (op : LOp) : Bool := match op with
    | .jump .. => true
    | _ => false
  let some b := (List.range k).reverse.find? fun x => isJump st.code[x]!.op | return
  let mut written := writtenIn st 0 b 0
  for c in [2:2 + argCells] do written := written.insert c
  let mut moved := #[]
  for (i, j, _, frame) in reservationHints st do
    if !(i > b && !frame) then continue
    if !st.codePath[i]!.isEmpty || st.returns.any (fun r => b ≤ r && r < i) then break
    let some sized := sizedBy st i j written | break
    moved := moved.push (i, j, sized)
  moveHints moved (b, 0)

end
end LeanVM.Frontend.Lower
