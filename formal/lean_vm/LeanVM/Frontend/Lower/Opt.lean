/-
  LeanVM.Frontend.Lower.Opt

  Copies out of the lowered code, then each frame compacted to the cells still in use
  (`crates/zkdsl_compiler/src/opt.rs` at leanVM `bf12670566`).
-/

module

public import LeanVM.Frontend.Lower.Ir

/-!
# Copies out

The lowering copies a value into a fresh cell (`LOp.copy`) wherever it has to be at a place. Two
rewrites remove such a copy:

- **Propagate**: `d` is a temporary the copy alone writes, read only after it in the same block. Its
  readers read `s` instead.
- **Retarget**: `d` is written by the copy alone and named nowhere else in this frame but by the runs
  that read it, and `s` is a temporary of this frame, out of every run and hint. Renaming `s` to `d`
  throughout writes `d` where `s` was written.

A copy still left into the next loop frame becomes a `DEREF` store through that frame's pointer. A
frame is then renumbered past its kept cells to the cells still referenced, in order.
-/

namespace LeanVM.Frontend.Lower

@[expose] public section

/-- How an instruction names a cell (`Role`). -/
inductive Role where
  | dest
  | use
  | derefVal
  | run (n : Nat)
  | outRun (n : Nat)
  deriving BEq, Inhabited

/-- Every frame cell an instruction names, with its role (`visit`). -/
def opCellsRoles : LOp → List (Off × Role)
  | .set o _ => [(o, .dest)]
  | .xor a b c | .mul a b c | .copy a b c => [(a, .use), (b, .use), (c, .dest)]
  | .solve x b c => [(x, .dest), (b, .use), (c, .use)]
  | .deref o1 _ o3 mode => if mode == .cell then [(o1, .use), (o3, .derefVal)] else [(o1, .use)]
  | .jump oc od of => [(oc, .use), (od, .use), (of, .use)]
  | .slot x _ dst => [(x, .use), (dst, .dest)]
  | .keccak m tail b8 cap c _ _ oc =>
      (m.toList.map (·, .use)) ++ [(tail, .run 4), (b8, .use), (cap, .run 4), (c, .outRun oc.cells)]

/-- An instruction with every cell renamed by `f` (`visit`). -/
def mapOpCells (f : Off → Off) : LOp → LOp
  | .set o k => .set (f o) k
  | .xor a b c => .xor (f a) (f b) (f c)
  | .mul a b c => .mul (f a) (f b) (f c)
  | .copy a b c => .copy (f a) (f b) (f c)
  | .solve x b c => .solve (f x) (f b) (f c)
  | .deref o1 o2 o3 mode => if mode == .cell then .deref (f o1) o2 (f o3) mode else .deref (f o1) o2 o3 mode
  | .jump oc od of => .jump (f oc) (f od) (f of)
  | .slot x first dst => .slot (f x) first (f dst)
  | .keccak m tail b8 cap c i o oc => .keccak (m.map f) (f tail) (f b8) (f cap) (f c) i o oc

/-- Every frame cell a hint names, with the length of the run it starts (`visit_hint`). -/
def hintCellsLens : Hint → List (Off × Nat)
  | .nextFrameAddress => []
  | .allocLoopFrames ptr _ count _ => (ptr, 1) :: (match count with | .bound c _ => [(c, 1)] | _ => [])
  | .allocFrame ptr _ | .allocBuffer ptr _ => [(ptr, 1)]
  | .allocArm ptr x _ => [(ptr, 1), (x, 1)]
  | .allocBufferDyn ptr size => [(ptr, 1), (size, 1)]
  | .resolved r =>
      let bits (b : BitsDest) (n : Nat) : List (Off × Nat) := match b with
        | .stack base => [(base, n)]
        | .heap ptr => [(ptr, 1)]
      match r with
      | .frameAddress _ => []
      | .allocFrames ptr _ e _ _ => [(ptr, 1), (e, 1)]
      | .alloc ptr _ => [(ptr, 1)]
      | .cellAddress ptr cell => [(ptr, 1), (cell, 1)]
      | .allocDyn ptr size => [(ptr, 1), (size, 1)]
      | .allocArm ptr x _ => [(ptr, 1), (x, 1)]
      | .witnessStack _ base len => [(base, len)]
      | .witnessHeap _ ptr _ _ => [(ptr, 1)]
      | .log2Ceil b dst nbits _ => bits b nbits ++ [(dst, 1)]
      | .bitDecompose v b n | .bitDecomposeExp v b n => (v, 1) :: bits b n
      | .digitDecomposeExp v d _ nd _ _ sc => (v, 1) :: bits d nd ++ (sc.toList.map (·, 1))
      | .windowsExp v d at_ _ _ count => (v, 1) :: bits d (at_ + count)
      | .fieldLimbs v base len => [(v, 1), (base, len)]
      | .inverse v d => [(v, 1), (d, 1)]
      | .print _ cell => [(cell, 1)]

/-- A hint with every cell it names renamed by `f` (`visit_hint`). -/
def mapHintCells (f : Off → Off) : Hint → Hint
  | .nextFrameAddress => .nextFrameAddress
  | .allocLoopFrames ptr c count tail =>
      .allocLoopFrames (f ptr) c (match count with | .bound x s => .bound (f x) s | k => k) tail
  | .allocFrame ptr c => .allocFrame (f ptr) c
  | .allocBuffer ptr n => .allocBuffer (f ptr) n
  | .allocArm ptr x cs => .allocArm (f ptr) (f x) cs
  | .allocBufferDyn ptr size => .allocBufferDyn (f ptr) (f size)
  | .resolved r =>
      let bits : BitsDest → BitsDest := fun
        | .stack base => .stack (f base)
        | .heap ptr => .heap (f ptr)
      .resolved <| match r with
      | .frameAddress n => .frameAddress n
      | .allocFrames ptr s e i t => .allocFrames (f ptr) s (f e) i t
      | .alloc ptr s => .alloc (f ptr) s
      | .cellAddress ptr cell => .cellAddress (f ptr) (f cell)
      | .allocDyn ptr size => .allocDyn (f ptr) (f size)
      | .allocArm ptr x s => .allocArm (f ptr) (f x) s
      | .witnessStack n base len => .witnessStack n (f base) len
      | .witnessHeap n ptr lo len => .witnessHeap n (f ptr) lo len
      | .log2Ceil b dst nb fl => .log2Ceil (bits b) (f dst) nb fl
      | .bitDecompose v b n => .bitDecompose (f v) (bits b) n
      | .bitDecomposeExp v b n => .bitDecomposeExp (f v) (bits b) n
      | .digitDecomposeExp v d nb nd db st sc => .digitDecomposeExp (f v) (bits d) nb nd db st (sc.map f)
      | .windowsExp v d at_ st w c => .windowsExp (f v) (bits d) at_ st w c
      | .fieldLimbs v base len => .fieldLimbs (f v) (f base) len
      | .inverse v d => .inverse (f v) (f d)
      | .print l cell => .print l (f cell)

/-- What the live instructions name (`Refs`): per cell, every `(instruction, role)` naming it, a run
at each of its cells; and the cells a hint names. -/
structure Refs where
  at_ : Array (Array (Nat × Role))
  hinted : Array Bool

/-- The references of the live instructions (`Refs::new`). -/
def Refs.new (code : Array LInstr) (dead : Array Bool) : Refs := Id.run do
  let mut at_ : Array (Array (Nat × Role)) := #[]
  let mut hinted : Array Bool := #[]
  for i in [0:code.size] do
    if dead[i]! then continue
    let ins := code[i]!
    for h in ins.hints do
      for (x, len) in hintCellsLens h do
        let e := x + max len 1
        if hinted.size < e then hinted := hinted ++ Array.replicate (e - hinted.size) false
        for c in [x:e] do hinted := hinted.set! c true
    for (x, role) in opCellsRoles ins.op do
      let cells := match role with
        | .run n | .outRun n => (List.range n).map (x + ·)
        | _ => [x]
      for c in cells do
        if at_.size ≤ c then at_ := at_ ++ Array.replicate (c + 1 - at_.size) #[]
        at_ := at_.modify c (·.push (i, role))
  return { at_, hinted }

/-- `(instruction, role)`s naming `x` (`Refs::of`). -/
def Refs.of (r : Refs) (x : Off) : Array (Nat × Role) := r.at_.getD x #[]

/-- A hint names `x` (`Refs::hinted`). -/
def Refs.isHinted (r : Refs) (x : Off) : Bool := r.hinted.getD x false

/-- `x` is in a run (`Refs::in_run`). -/
def Refs.inRun (r : Refs) (x : Off) : Bool :=
  (r.of x).any fun (_, role) => match role with | .run _ | .outRun _ => true | _ => false

/-- How many instructions write `x`, a `DEREF`'s frame side counted when `deref` (`Refs::writers`). -/
def Refs.writers (r : Refs) (x : Off) (deref : Bool) : Nat :=
  ((r.of x).filter fun (_, role) => match role with
    | .dest | .outRun _ => true
    | .derefVal => deref
    | _ => false).size

/-- The instruction indices that start a block (`block_starts`). -/
def blockStarts (code : Array LInstr) (atTargets : Array Nat) : Array Nat := Id.run do
  let mut starts := #[0] ++ atTargets
  for i in [0:code.size] do
    match code[i]!.op with
    | .set _ (.local_ t) => starts := starts.push t
    | .jump .. => starts := starts.push (i + 1)
    | _ => pure ()
  let sorted := starts.qsort (· < ·)
  return sorted.foldl (fun acc s => if acc.back? == some s then acc else acc.push s) #[]

/-- The end of the block holding instruction `i` (`block_end`). -/
def blockEnd (starts : Array Nat) (i n : Nat) : Nat :=
  (starts.find? (· > i)).getD n

/-- Instruction `i`'s source and target if it is a live copy, with no hint, of one cell to another
(`copy_of`). -/
def copyOf (code : Array LInstr) (dead : Array Bool) (i : Nat) : Option (Off × Off) :=
  match code[i]! with
  | { op := .copy src _ dst, hints, .. } => if !dead[i]! && hints.isEmpty && src != dst then some (src, dst) else none
  | _ => none

/-- One sweep of Propagate and Retarget over the frame; whether a copy went (`remove_copies`). -/
def removeCopies (l : Lowered) (dead : Array Bool) (blocks : Array Nat) : Lowered × Array Bool × Bool := Id.run do
  let (fs, n) := (l.frameSize, l.code.size)
  let refs := Refs.new l.code dead
  let isPinned (x : Off) : Bool := x < l.keep || refs.isHinted x || refs.inRun x
  let mut touched : Std.HashSet Off := {}
  let mut code := l.code
  let mut dead := dead
  for i in [0:n] do
    let some (s, d) := copyOf code dead i | continue
    if touched.contains s || touched.contains d || refs.writers d false != 1 then continue
    let dRefs := refs.of d
    let end_ := blockEnd blocks i n
    let propagate := !isPinned d && d < fs &&
      dRefs.all fun (j, role) => j == i || (j > i && j < end_ && (role == .use || role == .derefVal))
    let retarget := (dRefs.all fun (j, role) => j == i || (match role with | .run _ => true | _ => false))
      && !refs.isHinted d && !l.callerWrites d && refs.writers s true == 1 && !isPinned s && s < fs
    if !propagate && !retarget then continue
    let (from_, to_) := if propagate then (d, s) else (s, d)
    for (j, _) in refs.of from_ do
      code := code.modify j fun ins => { ins with op := mapOpCells (fun x => if x == from_ then to_ else x) ins.op }
    dead := dead.set! i true
    touched := (touched.insert s).insert d
  return ({ l with code }, dead, !touched.isEmpty)

/-- A copy left into the next loop frame stores through the next frame's pointer
(`store_next_frame_copies`). -/
def storeNextFrameCopies (l : Lowered) (dead : Array Bool) : Lowered := Id.run do
  let (fs, n) := (l.frameSize, l.code.size)
  let mut code := l.code
  for i in [0:n] do
    let .copy src _ dst := code[i]!.op | continue
    if dead[i]! || dst < fs then continue
    let jump := (List.range n).drop (i + 1) |>.find? fun j =>
      !dead[j]! && !(match code[j]!.op with | .copy _ _ d => d ≥ fs | _ => false)
    if let some j := jump then
      if let .jump _ _ of := code[j]!.op then
        code := code.modify i fun ins => { ins with op := .deref of (dst - fs) src .cell }
  return { l with code }

/-- The dead instructions dropped; the old-to-new index when any went (`drop_dead`). -/
def dropDead (l : Lowered) (dead : Array Bool) : Lowered × Option (Array Nat) := Id.run do
  if !dead.contains true then return (l, none)
  let mut remap : Array Nat := #[]
  let mut k := 0
  for d in dead do
    remap := remap.push k
    if !d then k := k + 1
  remap := remap.push k
  let mut code := #[]
  for i in [0:l.code.size] do
    if dead[i]! then continue
    let ins := l.code[i]!
    let op := match ins.op with
      | .set o (.local_ t) => .set o (.local_ remap[t]!)
      | op => op
    code := code.push { ins with op }
  return ({ l with code }, some remap)

/-- The frame renumbered past `keep` to the cells still referenced, in order (`compact`). -/
def compact (l : Lowered) : Lowered := Id.run do
  let fs := l.frameSize
  let refs := Refs.new l.code (Array.replicate l.code.size false)
  let mut map : Array Nat := Array.replicate fs 0
  let mut next := 0
  for c in [0:fs] do
    if c < l.keep || !(refs.of c).isEmpty || refs.isHinted c then
      map := map.set! c next
      next := next + 1
  let rename (x : Off) : Off := if x < fs then map[x]! else next + (x - fs)
  let code := l.code.map fun ins =>
    { ins with hints := ins.hints.map (mapHintCells rename), op := mapOpCells rename ins.op }
  return { l with code, frameSize := next }

/-- Copies out, then the frame compacted; the old-to-new instruction index when instructions went
(`optimize_fn`). -/
def optimizeFn (l : Lowered) (atTargets : Array Nat) : Lowered × Option (Array Nat) := Id.run do
  let blocks := blockStarts l.code atTargets
  let mut (l, dead, go) := (l, Array.replicate l.code.size false, true)
  while go do
    (l, dead, go) := removeCopies l dead blocks
  let (l', remap) := dropDead (storeNextFrameCopies l dead) dead
  return (compact l', remap)

/-- Every function but those whose layout an `addr()` fixes, then the jump tables' `KVal.at_`
targets moved with the instructions dropped (`optimize`). -/
def optimize (lowered : Array Lowered) (tables : JumpTables) : Array Lowered × JumpTables := Id.run do
  let mut atTargets : Std.HashMap String (Array Nat) := {}
  for k in tables.slots do
    if let .at_ n i := k then atTargets := atTargets.insert n (((atTargets[n]?).getD #[]).push i)
  let mut remaps : Std.HashMap String (Array Nat) := {}
  let mut out := #[]
  for l in lowered do
    if l.fixed then
      out := out.push l
      continue
    let (l', remap) := optimizeFn l ((atTargets[l.name]?).getD #[])
    if let some r := remap then remaps := remaps.insert l.name r
    out := out.push l'
  let slots := tables.slots.map fun
    | .at_ n i => match remaps[n]? with
      | some r => .at_ n r[i]!
      | none => .at_ n i
    | k => k
  return (out, { tables with slots })

end
end LeanVM.Frontend.Lower
