import Guest.Data.Source
import Isa.Generated
import Guest.Data.Functions
import Guest.Code
import Guest.Expand
import Guest.Renumber
import Guest.Check
import Guest.Memory.Fresh
import Guest.Interp
import Guest.WalkTags
import Guest.PackHash
import Guest.Local.Tables
import Guest.BytecodeLevel.ShareL
import Guest.Local.Check

/-!
# `guest-cert`: the certificates of the guest's compiled functions

`lake exe guest-cert` writes, for each compiled function, named by its stable name (`Data.Names`)
in namespace `Fn.«name»`: its certificate, the executor's facts and the frame cell of each core
value (`cert`, `Check.Cert`), a copy of its code (`code`) and what a caller knows of it (`sig`). They
go into packs by a hash of the stable name (`packOf`, `packCount` of them): `Pack/P{k}/Bundle.lean`
(code and certificates) and `Sig.lean` (signatures, which callers import); a function whose windows
pass one module's budget (`largeOf`) has a bundle of its own, `Pack/<name>/`, its signature in its
hash's pack.
`Data/Cert.lean` lists the certificates, `Data/Pows` the jump table and the powers of `g` the guest
names; the completeness data (`Data/Plumb`, `CplArms`), lists of references to the packs' (each
function's `plumb`, `fs` in its `Bundle.lean`), the frame sizes; each function's sharing certificate
(`ShareX`, in its pack's `Shared*`); and the modules the kernel decides the checks in (the packs'
`Shared*` over each function's data (`SharePack`), and `Checked/`, `BytecodeLevel/Shared/`, which link them or
check what is not in the packs); each function's layout along its core blocks (`Local.Layout`)
and the kernel's check of it in its hash pack's `Layout.lean`; its completeness
certificate (`BytecodeLevel.CompletenessCerts.CD`: its shared tables
`Local.Tables`, each offset's justification by a static fact of its block's scope, `CompletenessCertsGen`) in
`Cplc.lean`, and the kernel's check of it in `CplcOk.lean`; its local soundness certificate
(`Local.LCert`) in `Local.lean`, the kernel's checks of it by columns in `Pack/Cols/`, and what they
give in `Checked/LocalPass*`, for the functions the verified emitter does not cover: a second set
of files, which `lake exe guest-cert` writes from the same certificates once it has run
`scripts/emit/packs.py` on the first, which lists the others (`Emit/All.lean`'s `onEmitter`).
`--check` writes nothing and fails when the files differ. Run it from `guest`.

Nothing here is trusted: the checker (`Check.chkL`) validates every certificate, so a wrong
cell here makes a check fail, never a false theorem. The cells are inferred by walking the core
function along a mirror of `Exec.exec` (same segments, items and exits, computed with hash maps),
matching each core atom with the first instruction that fits the cells known so far, as the
compiler emits them in order; a constant takes the cell of the instruction that uses it, and a
frame run (`addr`) its consecutive cells.

Each function's windows (the certificate's cuts) pass their static checks (`Check.StaticOk`,
`Checked/Static*`), what the proofs read off them besides the local soundness checks. The kernel's
time on one declaration grows faster than its work, so many small checks beat one large one. A
certificate too large for one module has its cells in modules of their own
(`Pack/<name>/Cells{k}`). An edit of a function that keeps its length rebuilds its pack, the links
(`Checked/Link*`, `Checked/Fn*`, `Check.Link`), and the packs of the callers whose signatures it
changes.
-/

open LeanVM.Parameters LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check

namespace GuestCert

instance : Inhabited OffsetInstruction := ⟨.padding⟩
instance : Inhabited Exec.Atom := ⟨.nz 0⟩
instance : Inhabited CompiledFunction := ⟨⟨"", 0, 0, []⟩⟩

def dataDir : System.FilePath := "Guest/Data"

/-- The compiled functions' names, by index (`FnId`): for messages, documentation and the name patterns of
the generator's choices; the core IR names its callees by index. -/
def fnNames : Array String := Data.functions.toArray.map (·.name)

/-- The name of function `f`. -/
def fnName (f : FnId) : String := fnNames.getD f s!"#{f}"

/-! ## Powers of `g` -/

/-- The bits of `g^e` for `e < 2^20` (`Pow.gpowW`'s range), by exponent. -/
def logTable : Std.HashMap ℕ ℕ := Id.run do
  let mut m : Std.HashMap ℕ ℕ := {}
  let mut x : K := 1
  for e in List.range (2 ^ 20) do
    let k := x.toBitVec.toNat
    unless m.contains k do m := m.insert k e
    x := x * g
  return m

/-! ## The executor, with hash maps -/

abbrev Env := Std.HashMap ℕ Sym

structure GExit where
  kind : Kind
  env : Env
  succ : List ℕ

inductive GItem where
  | ins (a : Exec.Atom)
  | fact (a : Exec.Atom)
  | branch (oc od of : ℕ) (x : GExit)

structure GSeg where
  start : ℕ
  env : Env
  items : Array GItem
  exit : GExit

structure GFacts where
  pows : Std.HashMap ℕ ℕ
  env : List (ℕ × Sym)
  fpOne : Bool
  arms : Std.HashMap ℕ (List ℕ)

def envGet (e : Env) (o : ℕ) : Option Sym := e.get? o

def inter (a b : Env) : Env := a.fold (fun m k v => if b.get? k == some v then m.insert k v else m) {}

def symOf (F : GFacts) (k0 k1 : ℕ) : Option Sym :=
  if k1 == 0 then
    if k0 == 0 then some .zero else if k0 == 1 then some (.gp 0) else (F.pows.get? k0).map .gp
  else none

def tgtOf (s : Option Sym) (o : ℕ) : Tgt :=
  match s with
  | some (.fpg e) => .fpg e
  | some (.gp e) => .gp e
  | _ => .cell o

def expo : Option Sym → Option ℕ
  | some (.gp e) => some e
  | _ => none

def memFind : List (ℕ × ℕ × Sym) → ℕ → ℕ → Option Sym
  | [], _, _ => none
  | (q, off, v) :: m, q', off' => if q == q' && off == off' then some v else memFind m q' off'

def learn (e : Env) (o : ℕ) (v : Sym) : Env := if e.contains o then e else e.insert o v

structure GSt where
  env : Env
  mem : List (ℕ × ℕ × Sym)
  prev : List (ℕ × OffsetInstruction)

structure GCur where
  start : ℕ
  env : Env
  acc : Array GItem
  st : GSt

/-- `Exec.exec` with hash maps, over offsets `a` to `b`, starting with `env0`. -/
def execG (F : GFacts) (f : CompiledFunction) (a b : ℕ) (env0 : Env) : Array GSeg := Id.run do
  let code := f.code.toArray
  let E := f.entryPc
  let n := code.size
  let selff : Tgt → Bool := fun t => t == .fpg 0 || (t == .gp 0 && F.fpOne)
  let mut cur : Option GCur := some ⟨a, env0, #[], ⟨env0, [], []⟩⟩
  let mut pend : Std.HashMap ℕ Env := {}
  let mut out : Array GSeg := #[]
  for i in [a:b] do
    let ins := code[i]!
    if let some ea := pend.get? i then
      pend := pend.erase i
      match cur with
      | some c =>
        let e := inter ea c.st.env
        if c.start < i then
          out := out.push ⟨c.start, c.env, c.acc, ⟨.next i, c.st.env, [i]⟩⟩
        cur := some ⟨i, e, #[], ⟨e, [], []⟩⟩
      | none => cur := some ⟨i, ea, #[], ⟨ea, [], []⟩⟩
    let some c := cur | continue
    let env := c.st.env
    let mem := c.st.mem
    let prev := c.st.prev
    let pc := E + i
    match ins with
    | .jump oc od of =>
      let cv := envGet env oc
      let kindSucc : Kind × List ℕ :=
        if od == 0 && of == 1 then (.ret, [])
        else
          let pt := tgtOf (envGet env od) od
          let ft := tgtOf (envGet env of) of
          if selff ft then
            match pt with
            | .gp e => if E + i < e && e < E + n then (.next (e - E), [e - E]) else (.jump pt ft, [])
            | .cell _ => (.jump pt ft, (F.arms.get? i).getD [])
            | .fpg _ => (.jump pt ft, [])
          else
            match ft with
            | .cell q =>
              match expo (memFind mem q 0), memFind mem q 1 with
              | some r, some (.fpg 0) => (.call pt q r, if E + i < r && r < E + n then [r - E] else [])
              | _, _ => (.jump pt ft, [])
            | _ => (.jump pt ft, [])
      let x : GExit := ⟨kindSucc.1, env, kindSucc.2⟩
      match cv with
      | some .zero => cur := some { c with acc := c.acc.push (.ins (.jump oc od of)) }
      | some (.gp _) =>
        out := out.push ⟨c.start, c.env, c.acc.push (.ins (.jump oc od of)), x⟩
        for t in x.succ do
          pend := pend.insert t (match pend.get? t with | some e' => inter e' env | none => env)
        cur := none
      | _ =>
        for t in x.succ do
          pend := pend.insert t (match pend.get? t with | some e' => inter e' env | none => env)
        cur := some { c with acc := c.acc.push (.branch oc od of x) }
    | _ =>
      let mut fs : Array Exec.Atom := #[]
      let mut env2 := env
      let mut mem2 := mem
      match ins with
      | .xor a' b' c' => if envGet env c' == some .zero then fs := fs.push (.eq a' b')
      | .mul a' b' c' =>
        let va := envGet env a'
        let vb := envGet env b'
        if a' == b' && b' == c' then fs := fs.push (.bool c')
        if vb == some (.gp 0) then fs := fs.push (.copy c' a')
        else if va == some (.gp 0) then fs := fs.push (.copy c' b')
        if F.env.any (·.1 == a') then
          match va with
          | some (.fpg e) => match expo vb with
            | some e' => env2 := learn env c' (.fpg (e + e'))
            | none => pure ()
          | _ => pure ()
      | .set o k0 k1 =>
        if k0 == 1 && k1 == 0 then
          match prev with
          | (_, .mul x _ p') :: rest =>
            if p' == o then
              fs := fs.push (.nz x)
              match rest with
              | [(_, .xor a' b' x')] => if x' == x then fs := fs.push (.ne a' b')
              | _ => pure ()
          | _ => pure ()
        if let some v := symOf F k0 k1 then env2 := env.insert o v
      | .deref o1 o2 o3 mode =>
        if o2 == 0 && mode == .cell then
          match prev with
          | [(_, .mul x y' z), (_, .deref x' 0 _ .cell)] =>
            if y' == o1 && x' == x then
              match expo (envGet env z) with
              | some k => fs := fs.push (if k < 2 ^ 63 then .range x o1 (k + 1) else .powPair x o1 z)
              | none => fs := fs.push (.powPair x o1 z)
          | _ => pure ()
        match mode with
        | .fp => mem2 := ((o1, o2, .fpg 0) :: mem).take 4
        | .pc => mem2 := ((o1, o2, .gp (pc + 2)) :: mem).take 4
        | .cell =>
          match memFind mem o1 o2 with
          | some v => env2 := learn env o3 v
          | none =>
            if o2 == 0 then
              match envGet env o3 with
              | some v => mem2 := ((o1, o2, v) :: mem).take 4
              | none => pure ()
      | _ => pure ()
      let acc := (fs.map GItem.fact).foldl (·.push ·) (c.acc.push (.ins (.instr pc ins)))
      cur := some { c with acc := acc, st := ⟨env2, mem2, (pc, ins) :: prev.take 1⟩ }
  if let some c := cur then
    if c.start < b then
      out := out.push ⟨c.start, c.env, c.acc, ⟨.next b, c.st.env, if b < n then [b] else []⟩⟩
  return out

/-! ## The program's tables -/

/-- Immediate bits of `SET`s that are powers of `g`, each function's. -/
def setPows (f : CompiledFunction) : List (ℕ × ℕ) :=
  f.code.filterMap fun
    | .set _ k0 0 => if k0 == 0 || k0 == 1 then none else (logTable.get? k0).map (k0, ·)
    | _ => none

/-- The jump table: slot to target pc, from `__jump_tables`. -/
def jumpTable (f0 : CompiledFunction) : Std.HashMap ℕ ℕ :=
  f0.code.foldl (fun m ins => match ins with
    | .set s k0 0 => match logTable.get? k0 with
      | some e => m.insert s e
      | none => m
    | _ => m) {}

/-- The table bases of every table jump `DEREF *(fp[x]·g^t) = fp[c]; JUMP .., fp[c], ..`, and the
size of each table region, up to the next base. -/
def tableRegions (fns : List CompiledFunction) (jtEnd : ℕ) : Std.HashMap ℕ ℕ := Id.run do
  let mut bases : Array ℕ := #[]
  for f in fns do
    let c := f.code.toArray
    for i in [1:c.size] do
      match c[i - 1]!, c[i]! with
      | .deref _ t o3 .cell, .jump _ od _ => if o3 == od then bases := bases.push t
      | _, _ => pure ()
  let bs := (bases.toList.eraseDups.mergeSort)
  let mut m : Std.HashMap ℕ ℕ := {}
  for (t, k) in bs.zipIdx do
    m := m.insert t ((bs[k + 1]?.getD jtEnd) - t)
  return m

/-- The self frame pointer cell of each loop, by entry pc: a callee frame `fp[q]` storing itself
at `fp[q]·g^o` before the jump into it. -/
def selfCells (fns : List CompiledFunction) : Std.HashMap ℕ ℕ := Id.run do
  let mut m : Std.HashMap ℕ ℕ := {}
  for f in fns do
    let c := f.code.toArray
    for i in [0:c.size] do
      match c[i]! with
      | .deref q o q' .cell =>
        if q == q' then
          let js := (List.range 4).filterMap fun d =>
            if i + 1 + d < c.size then (match c[i + 1 + d]! with
              | .jump _ od _ => some od
              | _ => none) else none
          if let some od := js.head? then
            let lo := if i ≥ 200 then i - 200 else 0
            let sets := ((List.range (i - lo)).map (i - 1 - ·)).filterMap fun k =>
              match c[k]! with
              | .set o k0 0 => if o == od then logTable.get? k0 else none
              | _ => none
            if let some e := sets.head? then m := m.insert e o
      | _ => pure ()
  return m

/-! ## Inferring the cells -/

abbrev Loc := Std.HashMap ℕ ℕ

/-- A position: a segment's start and an item index. -/
abbrev Pos := ℕ × ℕ

structure WSt where
  loc : Loc := {}
  pend : Std.HashMap ℕ (ℕ × ℕ) := {}
  /-- A copy's destination not yet placed, by its source: it takes its source's cell (the compiler having removed
  the copy) unless an atom places it at a copy fact's out of that cell (`allowed`). -/
  copyOf : Std.HashMap ℕ ℕ := {}
  /-- A constant's cell if no instruction places it: a `SET` of it on its path. -/
  pref : Std.HashMap ℕ ℕ := {}
  used : Std.HashSet String := {}
  fa : Array (ℕ × List ℕ) := #[]
  nr : ℕ := 0
  /-- Before each top-level statement: its index, the position, the number of facts passed (a
  prefix of `spine`), and the returned words of a call before it still to read back
  `(q, o, n)`. -/
  marks : Array (ℕ × Pos × ℕ × Option (ℕ × ℕ × ℕ)) := #[]
  /-- The facts passed at the top level, by the end. -/
  spine : Array Exec.Atom := #[]
  /-- The top-level statement being walked. -/
  curTop : ℕ := 0
  /-- A passed fact found for an atom: the top-level statement and the fact's index on the
  path (on the spine below the facts passed at the branch it is on). -/
  uses : Array (ℕ × ℕ) := #[]
  /-- The top-level chained `match`es, entered from the previous one's arms: the statement and
  the arms' offsets. -/
  entered : Array (ℕ × List ℕ) := #[]

structure WCtx where
  segs : Std.HashMap ℕ GSeg
  setCells : Std.HashMap (ℕ × ℕ) (List ℕ)
  entry : ℕ
  na : ℕ
  main : Bool
  /-- The cells the frame pointer is bounced through (`DEREF *(fp[h]) = fp`, `self_fp`): a
  core load never reads through one. -/
  bounces : Std.HashSet ℕ := {}
  /-- The copy facts' destinations out of each cell, over the function. -/
  outs : Std.HashMap ℕ (List ℕ) := {}

abbrev WM := ReaderT WCtx (StateT WSt (Except String))

def atomKey (a : Exec.Atom) : String := reprStr a

def getSeg (g : ℕ) : WM GSeg := do
  match (← read).segs.get? g with
  | some s => return s
  | none => throw s!"no segment {g}"

/-- Pass the next item, if no branch. -/
def consume (p : Pos) (facts : Array Exec.Atom) : WM (Option (Pos × Array Exec.Atom)) := do
  let s ← getSeg p.1
  match s.items[p.2]? with
  | some (.ins a) => return some ((p.1, p.2 + 1), facts.push a)
  | some (.fact a) => return some ((p.1, p.2 + 1), facts.push a)
  | _ => return none

/-- The cells an open copy destination may take: its source's (or those its source may take), and the copy
facts' out of them. `none` when `v` is placed or no copy's destination. -/
def allowedIn (st : WSt) (outs : Std.HashMap ℕ (List ℕ)) : ℕ → ℕ → Option (List ℕ)
  | 0, _ => none
  | fuel + 1, v =>
    if st.loc.contains v then none else
    match st.copyOf.get? v with
    | none => none
    | some x =>
      let base := match st.loc.get? x with
        | some c => [c]
        | none => (allowedIn st outs fuel x).getD []
      some (base ++ base.flatMap fun c => outs.getD c [])

/-- An open copy destination's default cell: its source's, or its source's default. -/
def defaultIn (st : WSt) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | fuel + 1, v =>
    match st.loc.get? v with
    | some c => some c
    | none => match st.copyOf.get? v with
      | some x => defaultIn st fuel x
      | none => none

/-- The open copy destinations placed at their default cells (`defaultIn`), in order. -/
def settleCopies (st : WSt) (loc0 : Loc) : Loc := Id.run do
  let mut loc := loc0
  for v in (st.copyOf.toList.map (·.1)).mergeSort do
    unless loc.contains v do
      if let some c := defaultIn { st with loc := loc } 64 v then loc := loc.insert v c
  return loc

/-- Bindings of values (by number) to cells, if consistent with what is known. -/
def unify (pairs : List (ℕ × ℕ)) : WM (Option (List (ℕ × ℕ))) := do
  let st ← get
  let ctx ← read
  let mut b : Std.HashMap ℕ ℕ := {}
  for (v, c) in pairs do
    let have_ := (st.loc.get? v).orElse fun _ => b.get? v
    match have_ with
    | some c' => if c' != c then return none
    | none =>
      if let some lim := st.pend.get? v then
        unless ((ctx.setCells.get? lim).getD []).contains c do return none
      if let some cs := allowedIn st ctx.outs 64 v then
        unless cs.contains c do return none
    b := b.insert v c
  return some (pairs.filterMap fun (v, _) => (b.get? v).map (v, ·)).eraseDups

def bind (bs : List (ℕ × ℕ)) : WM Bool := do
  let st ← get
  for (v, c) in bs do
    if let some c' := st.loc.get? v then
      if c' != c then return false
  modify fun st => { st with loc := bs.foldl (fun m (v, c) => m.insert v c) st.loc }
  return true

/-- How far forward a fact is looked for when a passed one already fits but for its one written
value: the compiler shares pure results and repeated loads (`pure`, `load_cells`), so such a
fact is the shared one unless the instruction follows at once (a write into a given cell). -/
def nearWindow : ℕ := 24

/-- The fact `pred` matches, among those passed (one fully known first), else forward (only
`nearWindow` items when a passed one fits but for one value, which is then taken), else any
unused, else any. -/
def find (p : Pos) (facts : Array Exec.Atom)
    (pred : Exec.Atom → WM (Option (List (ℕ × ℕ)))) :
    WM (Pos × Array Exec.Atom × Exec.Atom × List (ℕ × ℕ)) := do
  let mut cons : Array (Exec.Atom × List (ℕ × ℕ) × ℕ) := #[]
  for h : k in [0:facts.size] do
    let ft := facts[k]
    if let some r ← pred ft then cons := cons.push (ft, r, k)
  let st ← get
  let use (k : ℕ) : WM Unit := modify fun st => { st with uses := st.uses.push (st.curTop, k) }
  for (ft, r, k) in cons do
    if r.all fun (v, c) => st.loc.get? v == some c then
      use k
      return (p, facts, ft, r)
  let shared := cons.toList.reverse.find? fun (_, r, _) =>
    (r.filter fun (v, c) => st.loc.get? v != some c && !st.pend.contains v).length ≤ 1
  let mut q := p
  let mut fs := facts
  let mut n := 0
  repeat
    if shared.isSome && nearWindow ≤ n then break
    match ← consume q fs with
    | none => break
    | some (q', fs') =>
      q := q'
      fs := fs'
      n := n + 1
      if let some r ← pred fs.back! then return (q, fs, fs.back!, r)
  if let some (ft, r, k) := shared then
    use k
    return (p, facts, ft, r)
  for (ft, r, k) in cons do
    if !st.used.contains (atomKey ft) then use k; return (p, facts, ft, r)
  match cons[0]? with
  | some (ft, r, k) => use k; return (p, facts, ft, r)
  | none =>
    let near := (facts.toList.drop (facts.size - 12)).map reprStr
    let s ← getSeg p.1
    let tests ← (s.items.toList.drop p.2 |>.take 6).mapM fun
      | .ins a | .fact a => do return reprStr (← pred a)
      | _ => return "-"
    let ahead := (s.items.toList.drop p.2 |>.take 6).map fun
      | .ins a | .fact a => reprStr a
      | .branch oc od of _ => s!"branch {oc} {od} {of}"
    throw s!"not found at {p} ({cons.size} passed fit, {n} items looked at forward, fits {tests} {st.loc.toList.take 20}; of {s.items.size} items, then {ahead}); the facts before: {near}"

def go (p : Pos) (facts : Array Exec.Atom) (pred : Exec.Atom → WM (Option (List (ℕ × ℕ)))) :
    WM (Pos × Array Exec.Atom) := do
  let (p, facts, ft, r) ← find p facts pred
  modify fun st => { st with used := st.used.insert (atomKey ft) }
  let _ ← bind r
  return (p, facts)

def vi (v : Core.V) : ℕ := v.idx

def limbsOfE (x : E) : ℕ × ℕ := limbsOf x

def xorPred (d a b : ℕ) (ft : Exec.Atom) : WM (Option (List (ℕ × ℕ))) := do
  match ft with
  | .instr _ (.xor x y z) =>
    for (p, q, r) in [(x, y, z), (y, x, z), (z, y, x), (y, z, x), (x, z, y), (z, x, y)] do
      if let some bs ← unify [(a, p), (b, q), (d, r)] then return some bs
    return none
  | _ => return none

def mulPred (d a b : ℕ) (ft : Exec.Atom) : WM (Option (List (ℕ × ℕ))) := do
  match ft with
  | .instr _ (.mul x y z) =>
    if let some bs ← unify [(a, x), (b, y), (d, z)] then return some bs
    unify [(a, y), (b, x), (d, z)]
  | _ => return none

def setPred (c : ℕ) (l : ℕ × ℕ) (ft : Exec.Atom) : WM (Option (List (ℕ × ℕ))) := do
  match ft with
  | .instr _ (.set o k0 k1) => return if o == c && (k0, k1) == l then some [] else none
  | _ => return none

def derefPred (off : ℕ) (p d : ℕ) (ft : Exec.Atom) : WM (Option (List (ℕ × ℕ))) := do
  match ft with
  | .instr _ (.deref o1 o2 o3 .cell) =>
    if o2 == off && !(← read).bounces.contains o1 then unify [(p, o1), (d, o3)] else return none
  | _ => return none

def copyPred (d x : ℕ) (ft : Exec.Atom) : WM (Option (List (ℕ × ℕ))) := do
  match ft with
  | .copy a b | .eq a b =>
    if let some bs ← unify [(d, a), (x, b)] then return some bs
    unify [(d, b), (x, a)]
  | _ => return none

/-- Place an open copy destination at its default cell. -/
def settle (v : ℕ) : WM Unit :=
  modify fun st => if st.loc.contains v then st else match defaultIn st 64 v with
    | some c => { st with loc := st.loc.insert v c }
    | none => st

/-- Infer the cells of one atom's values. -/
def atom (a : Core.Atom) (p : Pos) (facts : Array Exec.Atom) : WM (Pos × Array Exec.Atom) := do
  match a with
  | .copy d x =>
    -- the destination left open, placed by its source unless an atom places it
    let st ← get
    if !st.loc.contains (vi d) && (st.loc.contains (vi x) || st.copyOf.contains (vi x)) then
      modify fun st => { st with copyOf := st.copyOf.insert (vi d) (vi x) }
      return (p, facts)
  | .assertEq x y => do settle (vi x); settle (vi y)
  | _ => pure ()
  let loc := (← get).loc
  match a with
  | .hint _ => return (p, facts)
  | .const d x =>
    match loc.get? (vi d) with
    | some c => go p facts (setPred c (limbsOfE x))
    | none =>
      -- if no instruction places it, the `SET` of this constant last passed on the path, else the next one in
      -- the segment: a cell the compiler set elsewhere (another arm's) need not be written here
      let l := limbsOfE x
      let isSet : Exec.Atom → Option ℕ := fun
        | .instr _ (.set o k0 k1) => if (k0, k1) == l then some o else none
        | _ => none
      let passed := facts.toList.reverse.findSome? isSet
      let s ← getSeg p.1
      let ahead := (s.items.toList.drop p.2).takeWhile (fun | .branch .. => false | _ => true) |>.findSome? fun
        | .ins a => isSet a
        | _ => none
      modify fun st => { st with pend := st.pend.insert (vi d) l, pref := match passed.orElse fun _ => ahead with
        | some o => st.pref.insert (vi d) o
        | none => st.pref }
      return (p, facts)
  | .add d a b => go p facts (xorPred (vi d) (vi a) (vi b))
  | .mul d a b => go p facts (mulPred (vi d) (vi a) (vi b))
  | .copy d x =>
    match loc.get? (vi d), loc.get? (vi x) with
    | some c, some c' => if c == c' then return (p, facts) else go p facts (copyPred (vi d) (vi x))
    | none, some cx =>
      modify fun st => { st with loc := st.loc.insert (vi d) cx }
      return (p, facts)
    | _, _ => go p facts (copyPred (vi d) (vi x))
  | .load d q off => go p facts (derefPred off (vi q) (vi d))
  | .touch t q => go p facts (derefPred 0 (vi q) (vi t))
  | .assertEq x y =>
    match loc.get? (vi x), loc.get? (vi y) with
    | some c, some c' => if c == c' then return (p, facts) else go p facts (copyPred (vi x) (vi y))
    | cx, cy =>
      try go p facts (copyPred (vi x) (vi y))
      catch e =>
        match cx, cy with
        | some c, none => modify fun st => { st with loc := st.loc.insert (vi y) c }; return (p, facts)
        | none, some c => modify fun st => { st with loc := st.loc.insert (vi x) c }; return (p, facts)
        | _, _ => throw e
  | .assertNe x i q =>
    let (p, facts) ← go p facts (mulPred (vi q) (vi x) (vi i))
    let c := ((← get).loc.get? (vi q)).getD 0
    go p facts (setPred c (1, 0))
  | .rangeCheck x y t1 t2 k =>
    let (p, facts) ← go p facts (derefPred 0 (vi x) (vi t1))

    let (p, facts) ← go p facts (mulPred (vi k) (vi x) (vi y))
    go p facts (derefPred 0 (vi y) (vi t2))
  | .assertInK x y =>
    go p facts fun ft => match ft with
      | .jump _ od of => unify [(vi x, od), (vi y, of)]
      | _ => return none
  | .keccak ins outs inOdd outOdd =>
    go p facts fun ft => match ft with
      | .instr _ (.keccak m0 m1 m2 m3 tail b8 cap out iO oO oC) =>
        if iO == inOdd && oO == outOdd && ins.length == 13 && outs.length == oC.cellCount then
          unify ((ins.map vi).zip (keccakIns m0 m1 m2 m3 tail b8 cap) ++
            (outs.map vi).zip (keccakOuts out oC.cellCount))
        else return none
      | _ => return none
  | .frameAddr q run =>
    modify fun st => { st with fa := st.fa.push (vi q, run.map vi) }
    return (p, facts)

/-- Pass every item before the next branch or the end; the position and the segment's exit
there, if at its end. -/
def toEnd (p : Pos) (facts : Array Exec.Atom) : WM (Pos × Array Exec.Atom × Option GExit) := do
  let mut q := p
  let mut fs := facts
  repeat
    match ← consume q fs with
    | none => break
    | some (q', fs') => q := q'; fs := fs'
  let s ← getSeg q.1
  return (q, fs, if q.2 ≥ s.items.size then some s.exit else none)

def toBranch (p : Pos) (facts : Array Exec.Atom) :
    WM (Pos × Array Exec.Atom × ℕ × GExit) := do
  let (q, fs, _) ← toEnd p facts
  let s ← getSeg q.1
  match s.items[q.2]? with
  | some (.branch oc _ _ x) => return (q, fs, oc, x)
  | _ => throw s!"no branch at {q}"

/-- The offsets a block's end leads to by local jumps: its own segment when fresh. -/
partial def chain (p : Pos) (n : ℕ := 6) : WM (List ℕ) := do
  if n == 0 then return []
  let s ← getSeg p.1
  let here := if p.2 == 0 then [p.1] else []
  if s.items.toList.drop p.2 |>.any (fun | .branch .. => true | _ => false) then return here
  match s.exit.kind with
  | .next t => if (← read).segs.contains t then return here ++ (← chain (t, 0) (n - 1)) else return here
  | _ => return here

def meet (ends : List Pos) : WM (Option ℕ) := do
  let cs ← ends.mapM (chain ·)
  match cs with
  | [] => return none
  | c :: rest =>
    match c.find? fun J => rest.all (·.contains J) with
    | some J => return some J
    | none => throw s!"no join for {ends}"

/-- Bind the cells stored into `fp[q]` from offset `o`. -/
def bindStores (facts : Array Exec.Atom) (q o : ℕ) (args : List Core.V) : WM Unit := do
  for (a, i) in args.zipIdx do
    for ft in facts do
      match ft with
      | .instr _ (.deref q' o' o3 .cell) =>
        if q' == q && o' == o + i then
          if ← bind [(vi a, o3)] then break
      | _ => pure ()

/-- `x`, its error mapped by `f`. Unlike `try … catch`, which keeps the state for its handler, this passes the state
on, so that `x` updates it in place rather than a copy. -/
def mapErr {α : Type} (x : WM α) (f : String → String) : WM α := fun ctx st => (x ctx st).mapError f

mutual
/-- Walk a block; where it ends (`none` after a return). -/
partial def block (ss : List Core.Stmt) (p : Pos) (facts : Array Exec.Atom) (top : Bool := false) :
    WM (Option Pos) := do
  let mut p := p
  let mut facts := facts
  let mut loads : Option (ℕ × ℕ × ℕ) := none
  -- the arms of the chained `match` the previous one's arms jump into, with the facts passed
  -- at the chain's first dispatch (`Check.chainL` walks every arm of a chain from its book)
  let mut chainIn : Option (List ℕ × Array Exec.Atom) := none
  for (s, idx) in ss.zipIdx do
    if let some (succ, _) := chainIn then
      match s with
      | .match_ .. => pure ()
      | _ => throw s!"statement {idx} after a chained match's table jump is no match"
      if top then modify fun st => { st with entered := st.entered.push (idx, succ) }
    if top then modify fun st => { st with marks := st.marks.push (idx, p, facts.size, loads), curTop := idx }
    -- an atom that passes no item (a hint, a shared constant or result) runs no code: the
    -- statement after it still starts after the returned words' loads
    match s with
    | .atom _ => pure ()
    | _ => loads := none
    match s with
    | .atom a =>
      let st ← get
      let known := (Core.Atom.vals a).map fun v => (v.idx, st.loc.get? v.idx, st.pend.get? v.idx)
      let (p', f') ← mapErr (atom a p facts) fun e =>
        s!"{e}, the atom `{Interp.showAtom a}` (statement {idx}; cells {known})"
      if p' != p then loads := none
      p := p'
      facts := f'
    | .ite c z n =>
      let (q, fs, oc, x) ← toBranch p facts
      let _ ← bind [(vi c, oc)]
      let .next t := x.kind | throw "ite kind"
      let rz ← block z (q.1, q.2 + 1) fs
      let rn ← block n (t, 0) fs
      match ← meet ([rz, rn].filterMap id) with
      | some J => p := (J, 0); facts := fs
      | none => return none
    | .match_ _ arms =>
      let (fs, succ) ← match chainIn with
        | some (succ, fs) => pure (fs, succ)
        | none => do
          let (_, fs, x?) ← toEnd p facts
          let some x := x? | throw "match end"
          pure (fs, x.succ)
      chainIn := none
      unless succ.length == arms.length do
        throw s!"match at statement {idx}: {arms.length} arms, {succ.length} table targets"
      let rs ← (arms.zip succ).mapM fun (a, t) => block a (t, 0) fs
      -- arms each ending in a table jump into one list of arms: the next `match` is chained
      let chained ← rs.mapM fun
        | some q => do
          let (_, _, x?) ← toEnd q fs
          match x? with
          | some ⟨.jump (.cell _) _, _, t0 :: ts⟩ => pure (some (t0 :: ts))
          | _ => pure none
        | none => pure none
      match chained with
      | some n :: rest =>
        if rest.all (· == some n) then
          chainIn := some (n, fs)
          p := (n.headD 0, 0)
          facts := fs
          continue
      | _ => pure ()
      match ← meet (rs.filterMap id) with
      | some J => p := (J, 0); facts := fs
      | none => return none
    | .call _ args rets | .dispatch _ _ args rets =>
      let (_, fs, x?) ← toEnd p facts
      let some x := x? | throw "call end"
      let .call _ q r := x.kind | throw "call kind"
      bindStores fs q 2 args
      let e := (← read).entry
      let p' : Pos := (r - e, 0)
      let (_, fs', _) ← toEnd p' fs
      bindStores (fs'.extract fs.size fs'.size) q (2 + args.length) rets
      p := p'
      facts := fs
      unless rets.isEmpty do loads := some (q, 2 + args.length, rets.length)
    | .callIf c _ args =>
      let (q, fs, oc, x) ← toBranch p facts
      let _ ← bind [(vi c, oc)]
      match x.kind with
      | .call _ fq r =>
        bindStores fs fq 2 args
        p := (r - (← read).entry, 0)
        facts := fs
      | .jump _ (.fpg S) =>
        for (a, i) in args.zipIdx do
          for ft in fs do
            match ft with
            | .copy d src => if d == S + 2 + i then if ← bind [(vi a, src)] then break
            | _ => pure ()
        p := (q.1, q.2 + 1)
        facts := fs
      | _ => throw "callIf kind"
    | .ret vs =>
      if top then modify fun st => { st with spine := facts }
      let _ ← toEnd p facts
      let na := (← read).na
      for (v, i) in vs.zipIdx do
        let _ ← bind [(vi v, 2 + na + i)]
      modify fun st => { st with nr := vs.length }
      let _ := idx
      return none
  if chainIn.isSome then throw "a block ends in a chained match's table jump"
  return some p
end

/-- The cells of a function's values, by number, `0` for a value on no path. -/
def inferLocs (segs : Array GSeg) (f : CompiledFunction) (cf : Core.Fn) (main : Bool) :
    Except String (List ℕ × ℕ × Array (ℕ × Pos × ℕ × Option (ℕ × ℕ × ℕ)) × Array Exec.Atom ×
      Array (ℕ × ℕ) × Array (ℕ × List ℕ)) := do
  let segMap := segs.foldl (fun m s => m.insert s.start s) ({} : Std.HashMap ℕ GSeg)
  let setCells := f.code.foldl (fun m ins => match ins with
    | .set o k0 k1 => m.insert (k0, k1) (o :: (m.get? (k0, k1)).getD [])
    | _ => m) ({} : Std.HashMap (ℕ × ℕ) (List ℕ))
  let bounces := f.code.foldl (fun m ins => match ins with
    | .deref o1 _ _ .fp => m.insert o1
    | _ => m) ({} : Std.HashSet ℕ)
  let outs := segs.foldl (fun m s => s.items.foldl (fun m it => match it with
    | .fact (.copy a b) => m.insert b ((m.getD b []) ++ [a])
    | _ => m) m) ({} : Std.HashMap ℕ (List ℕ))
  let ctx : WCtx := ⟨segMap, setCells, f.entryPc, cf.params.length, main, bounces, outs⟩
  let loc0 : Loc := (cf.params.zipIdx.map fun (v, i) => (vi v, 2 + i)).foldl
    (fun m (v, c) => m.insert v c) {}
  let init : WSt := { loc := loc0 }
  let (_, st) ← ((block cf.body (0, 0) #[] true).run ctx).run init
  let mut loc := settleCopies st st.loc
  for (q, run) in st.fa do
    let _ := q
    match (run.zipIdx.find? fun (v, _) => loc.contains v) with
    | some (v, j) =>
      let base := loc.get! v - j
      for (v', j') in run.zipIdx do
        unless loc.contains v' do loc := loc.insert v' (base + j')
    | none => pure ()
  for (v, l) in st.pend.toList do
    unless loc.contains v do
      let cs := (setCells.get? l).getD []
      loc := loc.insert v ((st.pref.get? v).getD (cs.foldl min (cs.headD 0)))
  -- open copies of values placed only now
  loc := settleCopies st loc
  let m := loc.fold (fun m v _ => max m (v + 1)) 0
  return ((List.range m).map fun v => loc.getD v 0, st.nr, st.marks, st.spine, st.uses, st.entered)

end GuestCert

/-! ## The layout (`Local/Layout.lean`)

The core body's blocks laid out on the code: the walk below follows the executor's segments as
`Check.chkL` does (branches, table jumps, calls, returns, the joins `meet` finds), numbering the
blocks in pre-order with their positions (`Local.Pos`), and gives each offset it passes to the
block walking it. A block's code range spans its own offsets and its sub-blocks' (an empty arm's is
empty, where it starts); the offsets in order make the runs. `okC` is `Local.Layout.ok` on the
arrays: a layout it rejects fails here, before the kernel. -/

namespace GuestCert.LayoutGen

open LeanVM.Parameters LeanVM.Guest LeanVM.Guest.Exec

structure Blk where
  par : ℕ
  kind : ℕ
  start : ℕ
  sa : ℕ
  se : ℕ
  br : ℕ
  arm : ℕ
  hi : ℕ := 0
  deriving Inhabited

/-- A control statement (`Local.CtlRec`): its position, block, kind (`CompletenessCerts.ctlIte`, …), the offset
of the jump implementing it, and what its exit says. -/
structure CtlG where
  pos : ℕ
  blk : ℕ
  kind : ℕ
  anchor : ℕ := 0
  q : ℕ := 0
  /-- The return offset, relative to the entry. -/
  r : ℕ := 0
  pt : Tgt := .gp 0
  sel : Option Core.V := none
  /-- A table read's target cell. -/
  tcell : ℕ := 0
  arm0 : ℕ := 0
  args : List Core.V := []
  rets : List Core.V := []
  /-- An `ite`'s zero arm ends in a `ret`. -/
  zret : Bool := false
  /-- A `match`'s resume offset: its arms' join, or the first table jump of the chain its arms
  end in. -/
  jn : ℕ := 0
  /-- A call's callee, a dispatch's callees. -/
  fn : FnId := 0
  fs : List FnId := []

instance : Inhabited CtlG := ⟨{ pos := 0, blk := 0, kind := 0 }⟩

structure WS where
  blocks : Array Blk := #[]
  owner : Std.HashMap ℕ ℕ := {}
  /-- The atoms in pre-order: position, block, atom. -/
  atoms : Array (ℕ × ℕ × Core.Atom) := #[]
  /-- The control statements in pre-order. -/
  ctls : Array CtlG := #[]
  /-- The arms of the chained `match`es, each ending in the next one's table jump. -/
  chainArms : Std.HashSet ℕ := {}

structure WC where
  segs : Std.HashMap ℕ GSeg
  entry : ℕ

abbrev LM := ReaderT WC (StateT WS (Except String))

instance : Inhabited GItem := ⟨.fact (.nz 0)⟩

def isFact : GItem → Bool
  | .fact _ => true
  | _ => false

def isBranch : GItem → Bool
  | .branch .. => true
  | _ => false

/-- The offsets of a segment's items (a fact at its instruction's), and the offset past them. -/
def offs (s : GSeg) : Array ℕ × ℕ := Id.run do
  let mut o := s.start
  let mut r : Array ℕ := #[]
  for it in s.items do
    if isFact it then r := r.push (o - 1) else r := r.push o; o := o + 1
  return (r, o)

def seg (t : ℕ) : LM GSeg := do
  match (← read).segs.get? t with
  | some s => return s
  | none => throw s!"no segment at {t}"

def posOff (p : Pos) : LM ℕ := do
  let (r, e) := offs (← seg p.1)
  return r[p.2]?.getD e

def own (b : ℕ) (s : GSeg) (i j : ℕ) : LM Unit := do
  let (r, _) := offs s
  for k in [i:j] do
    if let some it := s.items[k]? then
      unless isFact it do
        let o := r[k]!
        let st ← get
        match st.owner.get? o with
        | none => set { st with owner := st.owner.insert o b }
        | some b' => if b' != b then throw s!"offset {o} in blocks {b'} and {b}"

def newBlk (par kind : ℕ) (p : Pos) (sa se br arm : ℕ) : LM ℕ := do
  let o ← posOff p
  let st ← get
  set { st with blocks := st.blocks.push { par, kind, start := o, sa, se, br, arm } }
  return st.blocks.size

def finish (b : ℕ) : LM Unit :=
  modify fun st => { st with blocks := st.blocks.modify b fun x => { x with hi := st.blocks.size } }

/-- Own up to the segment's end (no branch on the way): its exit and the offset of its last item. -/
def toEndOwn (b : ℕ) (p : Pos) : LM (GExit × ℕ) := do
  let s ← seg p.1
  if (s.items.toList.drop p.2).any isBranch then throw s!"a branch before the end of segment {p.1}"
  own b s p.2 s.items.size
  let (r, e) := offs s
  return (s.exit, r.back?.getD (e - 1))

/-- Own up to the next branch (included): its position, its exit, its offset. -/
def branchOwn (b : ℕ) (p : Pos) : LM (Pos × GExit × ℕ) := do
  let s ← seg p.1
  let mut q := p.2
  while q < s.items.size && !isBranch s.items[q]! do q := q + 1
  match s.items[q]? with
  | some (.branch _ _ _ x) => own b s p.2 (q + 1); return ((p.1, q), x, (offs s).1[q]!)
  | _ => throw s!"no branch in segment {p.1} from {p.2}"

/-- The joins a block's end may lead to (`GuestCert.chain`). -/
partial def cands (p : Pos) (n : ℕ := 6) : LM (List ℕ) := do
  if n == 0 then return []
  let s ← seg p.1
  let here := if p.2 == 0 then [p.1] else []
  if (s.items.toList.drop p.2).any isBranch then return here
  match s.exit.kind with
  | .next t => if (← read).segs.contains t then return here ++ (← cands (t, 0) (n - 1)) else return here
  | _ => return here

partial def ownTo (b : ℕ) (p : Pos) (J : ℕ) (n : ℕ := 8) : LM Unit := do
  if p.1 == J && p.2 == 0 then return
  if n == 0 then throw s!"no way to the join {J}"
  let s ← seg p.1
  own b s p.2 s.items.size
  match s.exit.kind with
  | .next t => ownTo b (t, 0) J (n - 1)
  | _ => throw s!"an arm leaves by a non-local exit before the join {J}"

def meetOwn (rs : List (ℕ × Option Pos)) : LM ℕ := do
  let mut cs : List (ℕ × Pos × List ℕ) := []
  for (b, r) in rs do
    match r with
    | some p => cs := cs ++ [(b, p, ← cands p)]
    | none => throw "an arm returns"
  match cs with
  | [] => throw "no arms"
  | (_, _, c) :: rest =>
    match c.find? fun J => rest.all (·.2.2.contains J) with
    | some J =>
      for (b, p, _) in cs do ownTo b p J
      return J
    | none => throw s!"no join for {cs.map (·.2.2)}"

/-- Walk block `b`, its statements `ss` from position `q0`, from `p0`; where it ends (`none`
after a return). -/
def isRetLast (z : List Core.Stmt) : Bool :=
  match z.getLast? with
  | some (.ret _) => true
  | _ => false

partial def walk (b : ℕ) (ss : List Core.Stmt) (p0 : Pos) (q0 : ℕ) : LM (Option Pos) := do
  let mut p := p0
  let mut q := q0
  let mut chainIn : Option (List ℕ) := none
  let mut chainA : ℕ := 0
  for s in ss do
    if chainIn.isSome then
      match s with
      | .match_ .. => pure ()
      | _ => throw "a statement after a chained match's table jump is no match"
    match s with
    | .atom a => modify fun st => { st with atoms := st.atoms.push (q, b, a) }
    | .ite c z n =>
      let (r, x, anchor) ← branchOwn b p
      let .next t := x.kind | throw "ite: the branch is not local"
      let za := q + 1
      let na := za + Local.sizeL z
      let bz ← newBlk b Local.kindZero (r.1, r.2 + 1) za na q 0
      modify fun st => { st with ctls := st.ctls.push { pos := q, blk := b, kind := 1, anchor, sel := some c, arm0 := bz, zret := isRetLast z } }
      let rz ← walk bz z (r.1, r.2 + 1) za
      finish bz
      let bn ← newBlk b Local.kindNonzero (t, 0) na (na + Local.sizeL n) q 1
      let rn ← walk bn n (t, 0) na
      finish bn
      p := (← meetOwn [(bz, rz), (bn, rn)], 0)
    | .match_ v arms =>
      let arm0 := (← get).blocks.size
      let ci := (← get).ctls.size
      let succ ← match chainIn with
        | some succ => do
          modify fun st => { st with ctls := st.ctls.push { pos := q, blk := b, kind := 7, sel := some v, arm0 } }
          pure succ
        | none => do
          let (x, anchor) ← toEndOwn b p
          let g : CtlG := match x.kind with
            | .jump (.cell t) _ => { pos := q, blk := b, kind := 2, anchor, sel := some v, tcell := t, arm0 }
            | _ => { pos := q, blk := b, kind := 9, anchor, sel := some v, arm0 }
          modify fun st => { st with ctls := st.ctls.push g }
          pure x.succ
      chainIn := none
      unless succ.length == arms.length do throw s!"match: {arms.length} arms, {succ.length} targets"
      let mut rs : List (ℕ × Option Pos) := []
      let mut a := q + 1
      for ((arm, t), k) in (arms.zip succ).zipIdx do
        let bk ← newBlk b Local.kindArm (t, 0) a (a + Local.sizeL arm) q k
        let r ← walk bk arm (t, 0) a
        finish bk
        rs := rs ++ [(bk, r)]
        a := a + Local.sizeL arm
      -- arms each ending in one table jump: the next match is chained
      let mut nexts : List (Option (List ℕ)) := []
      for (_, r) in rs do
        match r with
        | some e =>
          let s ← seg e.1
          if (s.items.toList.drop e.2).any isBranch then nexts := nexts ++ [none] else
          match s.exit with
          | ⟨.jump (.cell _) _, _, t0 :: ts⟩ => nexts := nexts ++ [some (t0 :: ts)]
          | _ => nexts := nexts ++ [none]
        | none => nexts := nexts ++ [none]
      let mut chained := false
      match nexts with
      | some nx :: rest =>
        if rest.all (· == some nx) then
          for (bk, r) in rs do
            if let some e := r then let _ ← toEndOwn bk e
            modify fun st => { st with chainArms := st.chainArms.insert bk }
          chainIn := some nx
          p := (nx.headD 0, 0)
          chained := true
          -- the chain's first table jump, its arms' resume offset
          let g := (← get).ctls[ci]!
          let ca := if g.kind == 7 then chainA else g.anchor
          chainA := ca
          modify fun st => { st with ctls := st.ctls.modify ci fun g => { g with jn := ca } }
      | _ => pure ()
      unless chained do
        let J ← meetOwn rs
        modify fun st => { st with ctls := st.ctls.modify ci fun g => { g with jn := J } }
        p := (J, 0)
    | .call _ args rets | .dispatch _ _ args rets =>
      let (fn, fs) := match s with
        | .call f .. => (f, [])
        | .dispatch _ fs .. => (0, fs)
        | _ => (0, [])
      let (x, anchor) ← toEndOwn b p
      let .call pt cq r := x.kind | throw "call: no call exit"
      let E := (← read).entry
      let g : CtlG := match s, pt with
        | .dispatch v .., .cell t =>
          { pos := q, blk := b, kind := 4, anchor, q := cq, r := r - E, pt, sel := some v, tcell := t, args, rets, fs }
        | _, _ => { pos := q, blk := b, kind := 3, anchor, q := cq, r := r - E, pt, args, rets, fn }
      modify fun st => { st with ctls := st.ctls.push g }
      p := (r - E, 0)
    | .callIf c fn args =>
      let (r, x, anchor) ← branchOwn b p
      let s ← seg r.1
      own b s (r.2 + 1) s.items.size
      match x.kind with
      | .call pt cq rp =>
        let E := (← read).entry
        let g : CtlG := { pos := q, blk := b, kind := 5, anchor, q := cq, r := rp - E, pt, sel := some c, args, fn }
        modify fun st => { st with ctls := st.ctls.push g }
        p := (rp - E, 0)
      | .jump pt (.fpg _) =>
        modify fun st => { st with ctls := st.ctls.push { pos := q, blk := b, kind := 6, anchor, pt, sel := some c, args, fn } }
        p := (r.1, s.items.size)
      | _ => throw "callIf kind"
    | .ret _ =>
      let (_, anchor) ← toEndOwn b p
      modify fun st => { st with ctls := st.ctls.push { pos := q, blk := b, kind := 8, anchor } }
      return none
    q := q + Local.size s
  if chainIn.isSome then throw "a block ends in a chained match's table jump"
  return some p

/-- A layout's records: the blocks `(par, hi, cs, ce, sa, se, br, kind, arm)`, the runs
`(x, b, pv)`. -/
structure Lay where
  n : ℕ
  blocks : Array (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
  runs : Array (ℕ × ℕ × ℕ)

/-- `Local.Layout.ok` on the records. -/
def okC (L : Lay) : Bool := Id.run do
  let nb := L.blocks.size
  let nr := L.runs.size
  if nb == 0 || nr == 0 then return false
  let B (b : ℕ) := L.blocks.getD b (0, 0, 0, 0, 0, 0, 0, 0, 0)
  let par (b : ℕ) := (B b).1
  let hi (b : ℕ) := (B b).2.1
  let cs (b : ℕ) := (B b).2.2.1
  let ce (b : ℕ) := (B b).2.2.2.1
  for c in [0:nb] do
    if c == 0 then
      unless par 0 == 0 && hi 0 == nb && cs 0 == 0 && ce 0 == L.n do return false
    else
      let p := par c
      unless p < c && c < hi c && hi c ≤ hi p && cs p ≤ cs c && cs c ≤ ce c && ce c ≤ ce p do return false
      if hi c < hi p then unless par (hi c) == p && ce c ≤ cs (hi c) do return false
    if c + 1 < hi c then unless par (c + 1) == c do return false
  for r in [0:nr] do
    let (x, b, pv) := L.runs[r]!
    let e := if r + 1 < nr then L.runs[r + 1]!.1 else L.n
    if r == 0 && x != 0 then return false
    unless x < e && b < nb && cs b ≤ x && e ≤ ce b do return false
    if pv == b then
      if b + 1 < hi b then unless e ≤ cs (b + 1) do return false
    else
      unless pv < nb && par pv == b && ce pv ≤ x do return false
      if hi pv < hi b then unless e ≤ cs (hi pv) do return false
  return true

/-- The layout of function `f`, of core function `cf`, over the executor's segments `segs`, with
the walk's records. -/
def layoutWith (f : CompiledFunction) (cf : Core.Fn) (segs : Array GSeg) : Except String (Lay × WS) := do
  let segMap := segs.foldl (fun m s => m.insert s.start s) ({} : Std.HashMap ℕ GSeg)
  let n := f.instructionCount
  let b0 : Blk := { par := 0, kind := Local.kindBody, start := 0, sa := 0, se := Local.sizeL cf.body, br := 0, arm := 0 }
  let st0 : WS := { blocks := #[b0] }
  let (_, st) ← ((walk 0 cf.body (0, 0) 0).run ⟨segMap, f.entryPc⟩).run st0
  let blocks := st.blocks.modify 0 fun b => { b with hi := st.blocks.size }
  let nb := blocks.size
  for o in [0:n] do
    unless st.owner.contains o do throw s!"offset {o} on no block's path"
  -- the ranges: each block's own offsets and its sub-blocks', or empty where it starts
  let mut lo : Array ℕ := blocks.map (·.start)
  let mut hi : Array ℕ := blocks.map (·.start)
  let mut has : Array Bool := Array.replicate nb false
  for (o, b) in st.owner.toList do
    let mut c := b
    let mut fuel := nb
    repeat
      if has[c]! then
        lo := lo.set! c (min lo[c]! o)
        hi := hi.set! c (max hi[c]! (o + 1))
      else
        lo := lo.set! c o
        hi := hi.set! c (o + 1)
        has := has.set! c true
      if c == 0 || fuel == 0 then break
      c := blocks[c]!.par
      fuel := fuel - 1
  lo := lo.set! 0 0
  hi := hi.set! 0 n
  let recs := (List.range nb).toArray.map fun b =>
    let x := blocks[b]!
    (x.par, x.hi, lo[b]!, hi[b]!, x.sa, x.se, x.br, x.kind, x.arm)
  -- each block's children in order
  let mut kids : Array (Array ℕ) := Array.replicate nb #[]
  for b in [1:nb] do kids := kids.modify blocks[b]!.par (·.push b)
  -- the runs
  let mut runs : Array (ℕ × ℕ × ℕ) := #[]
  for o in [0:n] do
    let b := st.owner.getD o 0
    if o == 0 || st.owner.getD (o - 1) 0 != b then
      let pv := (kids[b]!.toList.filter fun d => hi[d]! ≤ o && has[d]!).getLast?.getD
        ((kids[b]!.toList.filter fun d => hi[d]! ≤ o).getLast?.getD b)
      runs := runs.push (o, b, pv)
  let L : Lay := ⟨n, recs, runs⟩
  unless okC L do throw s!"{f.name}: its layout fails `Layout.ok`"
  return (L, { st with blocks })

/-- The layout of function `f`, of core function `cf`, over the executor's segments `segs`. -/
def layoutOf (f : CompiledFunction) (cf : Core.Fn) (segs : Array GSeg) : Except String Lay :=
  (·.1) <$> layoutWith f cf segs

/-! ### As Lean text -/

/-- `n` in hexadecimal, as `Nat.toDigits 16` writes it, by halves: `toDigits` divides the whole number once
per digit, quadratic in its length. -/
partial def hexOf (n : ℕ) : String :=
  if n < 2 ^ 256 then String.ofList (Nat.toDigits 16 n) else
  -- the low half's bits, a multiple of 4: the high half is nonzero
  let h := (n.log2 + 1) / 8 * 4
  let lo := hexOf (n &&& (2 ^ h - 1))
  hexOf (n >>> h) ++ "".pushn '0' (h / 4 - lo.length) ++ lo

/-- The vector of lanes `vs` of `w` bits (`Packed.pack`). -/
def packV (vs : List ℕ) (w : ℕ) : ℕ := vs.foldr (fun v acc => v + (acc <<< w)) 0

/-- A 64-bit hash of `x`'s words, a packed map's salt (`scripts/packed.py`'s `salt`). -/
def saltOf (x : ℕ) : ℕ := Id.run do
  let mut h : UInt64 := 0xcbf29ce484222325
  let mut x := x
  while x != 0 do
    h := (h ^^^ (x % 2 ^ 64).toUInt64) * 0x100000001b3
    x := x >>> 64
  h := (h ^^^ (h >>> 33)) * 0xff51afd7ed558ccd
  return (h ^^^ (h >>> 33)).toNat

/-- The packed map of `es` (`Packed.PMap`), salted by a hash of its slots: the kernel hashes a
literal by its low 64 bits, so leaves of one salt collide in its caches. -/
def pmapV (es : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
  let m : Std.HashMap ℕ ℕ := es.foldl (fun m (k, v) => m.insert k v) {}
  let n := es.foldl (fun a (k, _) => max a (k + 1)) 0
  let s := packV ((List.range n).map fun k => match m.get? k with | some v => v + 1 | none => 0) w
  if s == 0 then 0 else s <<< 64 ||| saltOf s

/-- The `PTree` of depth `d` of `es`, as a term (`scripts/packed.py`'s `ptree`), a node per line, each child
indented under its node: Lean's `.ilean` output finds a reference's position by walking its line from the
start, so a tree on one line costs time quadratic in its length. -/
partial def ptreeText (es : List (ℕ × ℕ)) (w d : ℕ) : String :=
  let rec go (r level : ℕ) (ind : String) : String :=
    if level == d then
      let m := pmapV ((es.filter fun (k, _) => k % 2 ^ d == r).map fun (k, v) => (k >>> d, v)) w
      if m == 0 then "(.leaf 0)" else s!"(.leaf nat_hex% \"{hexOf m}\")"
    else
      let sub := ind ++ "  "
      s!"(.node\n{sub}{go r (level + 1) sub}\n{sub}{go (r ||| (1 <<< level)) (level + 1) sub})"
  go 0 0 "  "

/-- The depth giving leaves of about `per` entries. -/
def depthFor (count per : ℕ) : ℕ := Id.run do
  let mut d := 0
  while count > per * 2 ^ d do d := d + 1
  return d

def blockNat (r : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  let (par, hi, cs, ce, sa, se, br, kind, arm) := r
  par ||| hi <<< 16 ||| cs <<< 32 ||| ce <<< 52 ||| sa <<< 72 ||| se <<< 92 ||| br <<< 112 |||
    kind <<< 132 ||| arm <<< 136

def runNat (r : ℕ × ℕ × ℕ) : ℕ := r.1 ||| r.2.1 <<< 20 ||| r.2.2 <<< 36

/-- `Local.Layout` literal of `L`. -/
def layoutText (L : Lay) : String :=
  let bs := L.blocks.toList.zipIdx.map fun (r, b) => (b, blockNat r)
  let rs := L.runs.toList.zipIdx.map fun (r, k) => (k, runNat r)
  s!"⟨{L.n}, {L.blocks.size}, {L.runs.size},\n  {ptreeText bs Local.blockW (depthFor bs.length 16)},\n  " ++
    s!"{ptreeText rs Local.runW (depthFor rs.length 48)}⟩"

/-! ### The shared tables (`Local/Tables.lean`) -/

/-- The cells an instruction writes. -/
def writes : OffsetInstruction → List ℕ
  | .xor _ _ c | .mul _ _ c => [c]
  | .set o _ _ => [o]
  | .deref _ _ o3 .cell => [o3]
  | .keccak _ _ _ _ _ _ _ out _ _ oC => keccakOuts out oC.cellCount
  | _ => []

def tgtExp : Tgt → ℕ
  | .gp e => e
  | _ => 0

/-- The opcode index (`Opcode`'s constructor order: xor, mul, set, deref, jump, keccak). -/
def opIdx : OffsetInstruction → ℕ
  | .xor .. => 0
  | .mul .. => 1
  | .set .. => 2
  | .deref .. => 3
  | .jump .. => 4
  | .keccak .. => 5

/-- The atoms the columns test (`Local.ColAtom.colKind`). -/
def colKindG : Core.Atom → Bool
  | .keccak .. | .frameAddr .. | .hint _ => false
  | _ => true

/-- A core atom's kind: its constructor's index. -/
def atomKind : Core.Atom → ℕ
  | .const .. => 0
  | .add .. => 1
  | .mul .. => 2
  | .copy .. => 3
  | .load .. => 4
  | .assertEq .. => 5
  | .assertNe .. => 6
  | .rangeCheck .. => 7
  | .assertInK .. => 8
  | .keccak .. => 9
  | .frameAddr .. => 10
  | .hint .. => 11
  | .touch .. => 12

def perm3 (x y z p q r : ℕ) : Bool :=
  (x == p && y == q && z == r) || (x == q && y == p && z == r) || (x == p && y == r && z == q) ||
  (x == r && y == p && z == q) || (x == q && y == r && z == p) || (x == r && y == q && z == p)

def fits (x k : ℕ) (what : String) : Except String Unit :=
  unless x < 2 ^ k do throw s!"{what} = {x} does not fit {k} bits"

/-- A justification node (`Local.NodeRec`): tag, cell, value's tag and exponent, point, three
witness offsets, two children. -/
abbrev NodeG := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- What the node search reads: the code, each offset's block range, the writers of each cell, the
`DEREF *(fp[h]) ← fp`s by `h`, the facts. -/
structure NCtx where
  code : Array OffsetInstruction
  rcs : ℕ → ℕ
  rce : ℕ → ℕ
  byW : Std.HashMap ℕ (Array ℕ)
  byFp : Std.HashMap ℕ (Array ℕ)
  F : GFacts

/-- The nodes so far, deduplicated. -/
structure NSt where
  nodes : Array NodeG := #[]
  ix : Std.HashMap NodeG ℕ := {}

abbrev NM := ReaderT NCtx (StateM NSt)

def NCtx.n (C : NCtx) : ℕ := C.code.size

/-- `Local.LCert.domBy`: offset `w` ran by the time the run reaches `p`. -/
def NCtx.domBy (C : NCtx) (w p : ℕ) : Bool := w < C.n && w ≤ p && p < C.rce w

def addNode (r : NodeG) : NM ℕ := do
  let s ← get
  match s.ix.get? r with
  | some k => pure k
  | none =>
    set { s with nodes := s.nodes.push r, ix := s.ix.insert r s.nodes.size }
    pure s.nodes.size

/-- A node `fp[y] = g^e` by a `SET` whose point `ok` accepts: its index and `e`. -/
def gpNode (y : ℕ) (ok : ℕ → Bool) (want : ℕ → Bool := fun _ => true) : NM (Option (ℕ × ℕ)) := do
  let C ← read
  let ss := (C.byW.getD y #[]).toList.reverse.filter fun s => ok s && C.domBy s s
  for w in ss do
    if let .set o k0 k1 := C.code[w]! then
      if o == y then
        if let some (.gp e) := symOf C.F k0 k1 then
          unless want e do continue
          return some (← addNode (Local.tagSet, y, 1, e, w, w, 0, 0, 0, 0), e)
  return none

/-- A node `fp[x] = fp·g^e` whose point `ok` accepts (an entry fact always): the entry
environment, a bounce, a product of such a node by a `SET` power of `g` (at most `fuel` deep), or
`main`'s power of `g`; its index and `e`. -/
partial def fpgNode (x : ℕ) (ok : ℕ → Bool) (fuel : ℕ) : NM (Option (ℕ × ℕ)) := do
  let C ← read
  if let some (_, .fpg e) := C.F.env.reverse.find? (·.1 == x) then
    return some (← addNode (Local.tagEntry, x, 2, e, 0, 0, 0, 0, 0, 0), e)
  -- a bounce: `DEREF *(fp[h]) = fp[x]`, `DEREF *(fp[h]) ← fp`
  for d in (C.byW.getD x #[]).toList.reverse do
    if let .deref h 0 x' .cell := C.code[d]! then
      if x' == x then
        for f in (C.byFp.getD h #[]).toList.reverse do
          let pt := max d f
          if ok pt && C.domBy d pt && C.domBy f pt then
            return some (← addNode (Local.tagBounce, x, 2, 0, pt, d, f, 0, 0, 0), 0)
  -- a product `MUL fp[x] = fp[a]·fp[b]`, `fp[a] = fp·g^e₁` and `fp[b] = g^e₂` known by then
  if fuel > 0 then
    for m in (C.byW.getD x #[]).toList.reverse do
      if let .mul a b z := C.code[m]! then
        if z == x && ok m && C.domBy m m then
          if let some (nb, e2) ← gpNode b (C.domBy · m) then
            if let some (na, e1) ← fpgNode a (C.domBy · m) (fuel - 1) then
              return some (← addNode (Local.tagMulFpg, x, 2, e1 + e2, m, m, 0, 0, na, nb), e1 + e2)
  if C.F.fpOne then
    if let some (na, e) ← gpNode x ok then
      let pt := (← get).nodes[na]!.2.2.2.2.1
      return some (← addNode (Local.tagMain, x, 2, e, pt, 0, 0, 0, na, 0), e)
  return none

/-- A node `fp[y] = 0` by a `SET` whose point `ok` accepts: its index. -/
def zeroNode (y : ℕ) (ok : ℕ → Bool) : NM (Option ℕ) := do
  let C ← read
  for w in (C.byW.getD y #[]).toList.reverse do
    if ok w && C.domBy w w then
      if let .set o 0 0 := C.code[w]! then
        if o == y then return some (← addNode (Local.tagSet, y, 0, 0, w, w, 0, 0, 0, 0))
  return none

/-! ### The facts a control statement's tests rest on (`Local.LCert.factsAt`)

At a control statement the local check runs the window checker's tests (`Check.callOk`,
`Check.boundOk`, …) on the book and environment of the nodes its side list names. The generator runs
a copy of each test (`Tests`) over every fact holding when the run reaches the anchor
(`Src.atAnchor`), keeping the facts each successful search rests on, then again over the book and
environment of those facts' nodes alone (`Src.ofNodes`), as the kernel will. -/

/-- A fact a test may find: an atom with the action adding its node, or a cell's value with its
node's. -/
inductive Fact where
  | atom (a : Exec.Atom) (mk : NM ℕ)
  | cell (o : ℕ) (s : Sym) (mk : NM ℕ)

/-- Where a test's searches look: the atoms under a cell (`Check.look`), a cell's known value, the
stores through a cell (`Check.bookAny`'s), the powers of `g`. -/
structure Src where
  look : ℕ → List (Exec.Atom × NM ℕ)
  env : ℕ → Option (Sym × NM ℕ)
  stores : ℕ → List (Exec.Atom × NM ℕ)
  pow : ℕ → Option ℕ

/-- A test's searches, keeping the facts a success rests on (undone when a search fails). -/
abbrev TM := ReaderT Src (StateM (Array (NM ℕ)))

namespace Tests

def look (c : ℕ) : TM (List (Exec.Atom × NM ℕ)) := return (← read).look c

def orT (a b : TM Bool) : TM Bool := do if ← a then pure true else b

def andT (a b : TM Bool) : TM Bool := do if ← a then b else pure false

/-- `Check.look`'s `any`: the first atom `p` accepts, its node kept. -/
def anyA (l : List (Exec.Atom × NM ℕ)) (p : Exec.Atom → TM Bool) : TM Bool := do
  for (a, mk) in l do
    let s ← get
    if ← p a then modify (·.push mk); return true
    set s
  return false

/-- `findSome?` over atoms. -/
def findA {α : Type} (l : List (Exec.Atom × NM ℕ)) (p : Exec.Atom → TM (Option α)) : TM (Option α) := do
  for (a, mk) in l do
    let s ← get
    if let some r ← p a then modify (·.push mk); return some r
    set s
  return none

def anyL {α : Type} (l : List α) (p : α → TM Bool) : TM Bool := do
  for x in l do
    let s ← get
    if ← p x then return true
    set s
  return false

def allL {α : Type} (l : List α) (p : α → TM Bool) : TM Bool := do
  for x in l do
    unless ← p x do return false
  return true

def orOpt {α : Type} (a : TM (Option α)) (b : TM (Option α)) : TM (Option α) := do
  match ← a with
  | some r => pure (some r)
  | none => b

/-- A cell's known value, its node kept. -/
def env (o : ℕ) : TM (Option Sym) := do
  match (← read).env o with
  | some (s, mk) => modify (·.push mk); pure (some s)
  | none => pure none

def setImm (c l0 l1 : ℕ) : TM Bool := do
  anyA (← look c) fun a => pure <| match a with
    | .instr _ (.set o k0 k1) => o == c && l0 == k0 && l1 == k1
    | _ => false

def mulOk (d a b : ℕ) : TM Bool := do
  anyA (← look d) fun x => pure <| match x with
    | .instr _ (.mul x y z) => z == d && ((x == a && y == b) || (x == b && y == a))
    | _ => false

def sameOk (a b : ℕ) : TM Bool := do
  if a == b then return true
  anyA (← look a) fun x => pure <| match x with
    | .copy d s => (d == a && s == b) || (d == b && s == a)
    | .eq d s => (d == a && s == b) || (d == b && s == a)
    | _ => false

def loadOk (d p off : ℕ) : TM Bool := do
  anyA (← look d) fun x => pure <| match x with
    | .instr _ (.deref o1 o2 o3 .cell) => o1 == p && o2 == off && o3 == d
    | _ => false

def setSame (p q : ℕ) : TM Bool := do
  if p == q then return true
  anyA (← look p) fun a => match a with
    | .instr _ (.set o k0 k1) => if o == p then setImm q k0 k1 else pure false
    | _ => pure false

def eqCell (a b : ℕ) : TM Bool :=
  orT (sameOk a b) <| orT (setSame a b) do
    anyA (← look a) fun u => match u with
      | .instr _ (.mul x y z) => if z != a then pure false else do
        anyA (← look b) fun w => match w with
          | .instr _ (.mul x' y' z') => if z' != b then pure false else
            orT (andT (pure (x == x')) (setSame y y')) <| orT (andT (pure (y == y')) (setSame x x')) <|
              orT (andT (pure (x == y')) (setSame y x')) (andT (pure (y == x')) (setSame x y'))
          | _ => pure false
      | _ => pure false

def neAt (c a b : ℕ) : TM Bool := do
  anyA (← look c) fun u => match u with
    | .instr _ (.xor x y z) => if z != c then pure false else
      orT (andT (eqCell x a) (eqCell y b)) (andT (eqCell x b) (eqCell y a))
    | _ => pure false

def gpAt (y : ℕ) : TM (Option ℕ) := do
  let pow := (← read).pow
  match ← env y with
  | some (.gp e) => pure (some e)
  | _ => findA (← look y) fun a => pure <| match a with
    | .instr _ (.set o k0 0) => if o == y then pow k0 else none
    | _ => none

def selConst (q : ℕ) : TM (Option ℕ) := do
  findA (← look q) fun a => pure <| match a with
    | .instr _ (.set o k0 k1) => if o == q && k1 == 0 then Check.onePlusPow k0 else none
    | _ => none

def boolScaled (u : ℕ) : TM (Option ℕ) := do
  findA (← look u) fun a => match a with
    | .instr _ (.mul x y z) => if z != u then pure none else
      orOpt (do if ← mulOk x x x then selConst y else pure none) (do if ← mulOk y y y then selConst x else pure none)
    | _ => pure none

def boolSel (c : ℕ) : TM (Option ℕ) := do
  findA (← look c) fun a => match a with
    | .instr _ (.xor x y z) => if z != c then pure none else
      (·.map (· + 1)) <$> orOpt (do if ← setImm x 1 0 then boolScaled y else pure none)
        (do if ← setImm y 1 0 then boolScaled x else pure none)
    | _ => pure none

def selBound : ℕ → ℕ → TM (Option ℕ)
  | 0, c => boolSel c
  | fuel + 1, c => orOpt (boolSel c) do
    findA (← look c) fun a => match a with
      | .instr _ (.mul x y z) => if z != c then pure none else do
        match ← selBound fuel x with
        | none => pure none
        | some n₁ => match ← selBound fuel y with
          | some n₂ => pure (some (n₁ + n₂ - 1))
          | none => pure none
      | _ => pure none

def boundBase (mem : List (ℕ × ℕ × ℕ)) (bnd : List (ℕ × ℕ)) (c n : ℕ) : TM Bool :=
  orT (do anyA (← look c) fun a => match a with
      | .range x _ k => pure (x == c && k ≤ n)
      | .instr _ (.deref o1 o2 o3 .cell) => if o3 != c then pure false else
        orT (pure (mem.any fun m => m.1 == o1 && m.2.1 == o2 && o2 < 2 ^ 32 && m.2.2 ≤ n)) do
          anyA (← look o1) fun b => pure <| match b with
            | .instr _ (.deref p0 c1 o1' .cell) => o1' == o1 && c1 < 2 ^ 32 &&
                mem.any fun m => m.1 == p0 && m.2.1 == Check.memTwice c1 o2 && m.2.2 ≤ n
            | _ => false
      | _ => pure false) <|
    orT (pure (bnd.any fun p => p.1 == c && p.2 ≤ n)) do
      match ← selBound Check.selFuel c with
      | some m => pure (m ≤ n)
      | none => pure false

def boundScaled (mem : List (ℕ × ℕ × ℕ)) (bnd : List (ℕ × ℕ)) (x y n : ℕ) : TM Bool := do
  match ← gpAt y with
  | some k => andT (pure (k ≤ n)) (boundBase mem bnd x (n - k))
  | none => pure false

def slotOk (w n i : ℕ) : TM Bool := do
  anyA ((← read).stores w) fun a => match a with
    | .instr _ (.deref o1 o2 o3 .cell) => if o1 == w && o2 == i then do
        match ← gpAt o3 with
        | some e => pure (e < n)
        | none => pure false
      else pure false
    | _ => pure false

def tabAt (w x o n : ℕ) : TM Bool := do
  anyA (← look x) fun a => match a with
    | .range x' _ k => if x' == x then allL (List.range k) fun d => slotOk w n (d + o) else pure false
    | _ => pure false

def tabRead (c n : ℕ) : TM Bool := do
  anyA (← look c) fun a => match a with
    | .instr _ (.deref p o c' .cell) => if c' != c then pure false else do
      anyA (← look p) fun b => match b with
        | .instr _ (.mul w x p') => if p' == p then orT (tabAt w x o n) (tabAt x w o n) else pure false
        | _ => pure false
    | _ => pure false

def boundOk0 (mem : List (ℕ × ℕ × ℕ)) (bnd : List (ℕ × ℕ)) (c n : ℕ) : TM Bool :=
  orT (boundBase mem bnd c n) <|
  orT (do match ← gpAt c with
    | some k => pure (k < n)
    | none => pure false) <|
  orT (do anyA (← look c) fun a => match a with
    | .instr _ (.mul x y z) => if z != c then pure false else
      orT (boundScaled mem bnd x y n) (boundScaled mem bnd y x n)
    | _ => pure false) <|
  tabRead c n

def boundOk (mem : List (ℕ × ℕ × ℕ)) (bnd : List (ℕ × ℕ)) (c n : ℕ) : TM Bool :=
  orT (boundOk0 mem bnd c n) do
    anyA (← look c) fun a => match a with
      | .copy d s => orT (andT (pure (d == c)) (boundOk0 mem bnd s n)) (andT (pure (s == c)) (boundOk0 mem bnd d n))
      | _ => pure false

def storesOk (q : ℕ) : ℕ → List ℕ → TM Bool
  | _, [] => pure true
  | o, c :: cs => andT (loadOk c q o) (storesOk q (o + 1) cs)

def envStoresOk (q : ℕ) (env : List (ℕ × Sym)) : TM Bool :=
  allL env fun p => andT (pure (Sym.beq p.2 (.fpg 0))) (loadOk q q p.1)

def preOk (mem : List (ℕ × ℕ × ℕ)) (bnd : List (ℕ × ℕ)) (args : List ℕ) (pre : List (ℕ × ℕ)) : TM Bool :=
  allL pre fun p => andT (pure (2 ≤ p.1 && p.1 - 2 < args.length))
    (boundOk mem bnd (listElementOrDefault args (p.1 - 2) 0) p.2)

def semOk (ne : ℕ → ℕ → TM Bool) (sel : Option (ℕ × ℕ)) (sems : List (ℕ × List ℕ)) (args : List ℕ)
    (sem : List (ℕ × List ℕ)) : TM Bool :=
  allL sem fun s => andT (pure (s.2.all fun o => 2 ≤ o && o - 2 < args.length)) <|
    orT (anyL sems fun q => andT (pure (q.2 == s.2.map (Check.frameCell args))) <|
        orT (pure (q.1 == s.1)) <|
          andT (pure (2 ^ 32 ≤ q.1 && Check.impBase q.1 == s.1 && s.1 < 2 ^ 31 && Check.impPos q.1 < s.2.length))
            (setImm (listElementOrDefault q.2 (Check.impPos q.1) 0) (Check.impImm q.1) 0)) <|
      orT (match s.1 == Check.tagNe, s.2 with
        | true, [a, b] => ne (Check.frameCell args a) (Check.frameCell args b)
        | _, _ => pure false) <|
      pure (Check.selOk sel sems args s)

def storedNext (S o c : ℕ) : TM Bool := do
  anyA (← look c) fun a => match a with
    | .instr _ (.deref q o' c' .cell) => if o' == o && c' == c then do
        match ← env q with
        | some (.fpg e) => pure (e == S)
        | _ => pure false
      else pure false
    | _ => pure false

def nextHolds (S o c : ℕ) : TM Bool := orT (sameOk (S + o) c) (storedNext S o c)

def tailArgsOk (S : ℕ) : ℕ → List ℕ → TM Bool
  | _, [] => pure true
  | o, c :: cs => andT (nextHolds S o c) (tailArgsOk S (o + 1) cs)

def tailEnvOk (S o : ℕ) : TM Bool :=
  orT (do match ← env (S + o) with
    | some (.fpg e) => pure (e == S)
    | _ => pure false) do
    anyA (← look (S + o)) fun a => match a with
      | .copy d w => if d == S + o then do
          match ← env w with
          | some (.fpg e) => pure (e == S)
          | _ => pure false
        else pure false
      | _ => pure false

def tableBase (t x : ℕ) : TM (Option ℕ) := do
  findA (← look t) fun a => pure <| match a with
    | .instr _ (.deref o1 o2 o3 .cell) => if o1 == x && o3 == t then some o2 else none
    | _ => none

end Tests

/-- `m`'s result on the nodes so far, nothing added. -/
def dry {α : Type} (C : NCtx) (s : NSt) (m : NM α) : α := ((m.run C).run s).1

/-- The facts holding when the run reaches offset `x` (`Local.LCert.nodeBy`): the instructions that
ran by then (`ranBy`), the copies, equalities and range checks they make with known cells, and the
cells' known values (an entry fact, a `SET`, a frame address), over the code's indices `byK` (each
cell's instructions filed under it, `Check.keys`), `byU` (the `MUL`s and `XOR`s naming it) and
`byQ` (the `DEREF`s through it). -/
def Src.atAnchor (C : NCtx) (s : NSt) (entry x : ℕ) (byK byU byQ : Std.HashMap ℕ (Array ℕ)) : Src :=
  let ran (w : ℕ) : Bool := w < x && x < C.rce w
  let ins (w : ℕ) : Exec.Atom × NM ℕ :=
    (Local.witAtom (entry + w) C.code[w]!, addNode (Local.tagIns, 0, 0, 0, w, w, 0, 0, 0, 0))
  let one (y w : ℕ) : Option (NM ℕ) :=
    let m := (·.map (·.1)) <$> gpNode y (C.domBy · w) (· == 0)
    (dry C s m).map fun _ => do pure (← m).get!
  let zero (y w : ℕ) : Option (NM ℕ) :=
    let m := zeroNode y (C.domBy · w)
    (dry C s m).map fun _ => do pure (← m).get!
  let look (c : ℕ) : List (Exec.Atom × NM ℕ) := Id.run do
    let mut r : Array (Exec.Atom × NM ℕ) := ((byK.getD c #[]).filter ran).map ins
    for w in (byU.getD c #[]).filter ran do
      match C.code[w]! with
      | .mul a b z =>
        -- a copy `fp[z] = fp[a]` by a cell known `1`
        for (u, v) in [(a, b), (b, a)] do
          if z == c || u == c then
            if let some n := one v w then
              r := r.push (.copy z u, do addNode (Local.tagCopy, z, 0, u, w, w, 0, 0, ← n, 0))
        -- a range check of `fp[a]`: `DEREF *(fp[a])`, `MUL fp[z] = fp[a]·fp[b]`, `DEREF *(fp[b])`, `fp[z] = g^(k-1)`
        if a == c then
          let d1 := ((byQ.getD a #[]).filter ran).toList.find? fun d => match C.code[d]! with
            | .deref _ 0 _ .cell => true
            | _ => false
          let d3 := ((byQ.getD b #[]).filter ran).toList.find? fun d => match C.code[d]! with
            | .deref _ 0 _ .cell => true
            | _ => false
          let g := gpNode z ran
          match d1, d3, dry C s g with
          | some w1, some w3, some (_, e) =>
            if e < 2 ^ 63 then
              r := r.push (.range a b (e + 1), do
                let (k, _) := (← g).get!
                let pt := max (max w1 w) (max w3 ((← get).nodes[k]!.2.2.2.2.1))
                addNode (Local.tagRange, a, 0, e + 1, pt, w1, w, w3, k, 0))
          | _, _, _ => pure ()
      | .xor a b z =>
        -- an equality `fp[a] = fp[b]` by `fp[z] = 0`
        if a == c || b == c then
          if let some n := zero z w then
            r := r.push (.eq a b, do addNode (Local.tagEq, a, 0, b, w, w, 0, 0, ← n, 0))
      | _ => pure ()
    return r.toList
  let env (o : ℕ) : Option (Sym × NM ℕ) :=
    let gp := gpNode o ran
    let z := zeroNode o ran
    let fpg := fpgNode o ran 16
    match dry C s gp with
    | some (_, e) => some (.gp e, do pure (← gp).get!.1)
    | none => match dry C s z with
      | some _ => some (.zero, do pure (← z).get!)
      | none => match dry C s fpg with
        | some (_, e) => some (.fpg e, do pure (← fpg).get!.1)
        | none => none
  let stores (w : ℕ) : List (Exec.Atom × NM ℕ) :=
    (((byQ.getD w #[]).filter fun d => ran d && match C.code[d]! with
      | .deref _ _ _ .cell => true
      | _ => false).map ins).toList
  ⟨look, env, stores, C.F.pows.get?⟩

/-- The book and environment of nodes `ns` (`Local.LCert.factsFrom`), as the kernel builds them. -/
def Src.ofNodes (C : NCtx) (s : NSt) (entry : ℕ) (ns : List ℕ) : Src := Id.run do
  let mut bk : Std.HashMap ℕ (List (Exec.Atom × NM ℕ)) := {}
  let mut ev : Std.HashMap ℕ (Sym × NM ℕ) := {}
  let mut all : Array (Exec.Atom × NM ℕ) := #[]
  for k in ns do
    let (t, o, st, e, _, w1, w2, _, _, _) := s.nodes.getD k default
    let own : NM ℕ := pure k
    if t < Local.tagIns then
      ev := ev.insert o (if st == 0 then .zero else if st == 1 then .gp e else .fpg e, own)
    else
      let a : Option Exec.Atom :=
        if t == Local.tagIns then some (Local.witAtom (entry + w1) C.code[w1]!)
        else if t == Local.tagCopy then some (.copy o e)
        else if t == Local.tagEq then some (.eq o e)
        else match C.code[w2]? with
          | some (.mul _ y _) => some (.range o y e)
          | _ => none
      if let some a := a then
        all := all.push (a, own)
        for key in Check.keys a do bk := bk.insert key ((a, own) :: bk.getD key [])
  let atoms := all.toList
  return ⟨(bk.getD · []), ev.get?, fun w => atoms.filter fun (a, _) => match a with
    | .instr _ (.deref o1 _ _ .cell) => o1 == w
    | _ => false, C.F.pows.get?⟩

/-- **The facts test `t` rests on at anchor `x`**: its result and nodes (added), if it gives one over
the facts holding there and the same over those nodes' book and environment alone. -/
def factsForO {α : Type} [BEq α] (C : NCtx) (s : NSt) (entry x : ℕ) (byK byU byQ : Std.HashMap ℕ (Array ℕ))
    (t : TM (Option α)) : Option (α × List ℕ) × NSt :=
  match (t.run (Src.atAnchor C s entry x byK byU byQ)).run #[] with
  | (none, _) => (none, s)
  | (some a, mks) =>
    let (ns, s') := ((mks.toList.mapM id).run C).run s
    let ns := ns.eraseDups
    if ((t.run (Src.ofNodes C s' entry ns)).run #[]).1 == some a then (some (a, ns), s') else (none, s)

/-- `factsForO` of a test that passes or fails. -/
def factsFor (C : NCtx) (s : NSt) (entry x : ℕ) (byK byU byQ : Std.HashMap ℕ (Array ℕ)) (t : TM Bool) :
    Option (List ℕ) × NSt :=
  let (r, s') := factsForO C s entry x byK byU byQ (do pure (if ← t then some () else none))
  (r.map (·.2), s')

/-- What a call's tests read of a callee (`Check.Sig`), and its index. -/
structure GSig where
  j : ℕ
  nargs : ℕ
  nret : ℕ
  env : List (ℕ × Sym)
  pre : List (ℕ × ℕ)
  post : List (ℕ × ℕ)
  mem : List (ℕ × ℕ × ℕ)
  sem : List (ℕ × List ℕ)

/-- What a function's tests read of its certificate: its bounds and semantic tuples, each cut's
memory bounds and tuples (`known`, `knownIf`, `sems`). -/
structure GOb where
  pre : List (ℕ × ℕ) := []
  post : List (ℕ × ℕ) := []
  mem : List (ℕ × ℕ × ℕ) := []
  sem : List (ℕ × List ℕ) := []
  cuts : Array (List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (ℕ × List ℕ)) := #[]

/-- What a call needs of callee `g` into the frame `fp[q]` (`Check.callOk`). -/
def callTest (g : GSig) (f : FnId) (q : ℕ) (args : List ℕ) (nrets : ℕ) (ne : ℕ → ℕ → TM Bool)
    (sel : Option (ℕ × ℕ)) (mem : List (ℕ × ℕ × ℕ)) (bnd : List (ℕ × ℕ)) (known : List (ℕ × ℕ × ℕ))
    (sems : List (ℕ × List ℕ)) : TM Bool :=
  Tests.andT (pure (f == g.j && args.length == g.nargs && nrets == g.nret)) <| Tests.andT (Tests.storesOk q 2 args) <|
    Tests.andT (Tests.envStoresOk q g.env) <| Tests.andT (Tests.preOk mem bnd args g.pre) <|
    Tests.andT (pure (Check.memOk known args g.mem)) <|
    Tests.andT (Tests.semOk ne sel sems args g.sem) (pure (g.post.all fun p => 2 ≤ p.1 && p.1 < 2 + g.nargs + g.nret))

/-- A node's slot bits (`Local.NodeRec.ofNat`). -/
def nodeNat (r : NodeG) : Except String ℕ := do
  let (t, o, st, e, pt, w1, w2, w3, n1, n2) := r
  fits t 5 "a node's tag"; fits o 16 "a node's cell"; fits e 64 "a node's exponent"; fits pt 20 "a node's point"
  fits w1 20 "a node's witness"; fits w2 20 "a node's witness"; fits w3 20 "a node's witness"
  fits n1 16 "a node's child"; fits n2 16 "a node's child"
  pure (pt ||| w1 <<< 20 ||| t <<< 40 ||| o <<< 45 ||| st <<< 61 ||| e <<< 63 ||| w2 <<< 127 ||| w3 <<< 147 |||
    n1 <<< 167 ||| n2 <<< 183)

/-- A function's segments, its atoms' and control statements' soundness records by position, and
what found no witness. -/
structure Tab where
  atoms : Array (ℕ × ℕ)
  ctls : Array (ℕ × ℕ)
  misses : Array String
  /-- The justification nodes, children first. -/
  nodes : Array NodeG := #[]
  /-- The control statements' side lists (`Local.LCert.side`). -/
  side : Array ℕ := #[]
  /-- Each offset's lane bits past its block's range: whether it acts, a `JUMP`'s zero node
  (`Local.laneAct`, `Local.laneZn`). -/
  acts : Array ℕ := #[]
  /-- Each block's deadline, exit and join (`Local.xDl`, `Local.xXt`, `Local.xJn`). -/
  ext : Array ℕ := #[]
  /-- Each cut's position and offset (`Local.LCert.cuts`). -/
  cuts : List (ℕ × ℕ) := []
  /-- The entry, the numbers of parameters and returns, `main` (`Local.LCert`'s header). -/
  entry : ℕ := 0
  nargs : ℕ := 0
  nret : ℕ := 0
  main : Bool := false

/-- The number of words a body returns: its first `ret`'s. -/
partial def retLen : List Core.Stmt → Option ℕ
  | [] => none
  | .ret vs :: _ => some vs.length
  | .ite _ z n :: ss => (retLen z).orElse fun _ => (retLen n).orElse fun _ => retLen ss
  | .match_ _ arms :: ss => (arms.findSome? retLen).orElse fun _ => retLen ss
  | _ :: ss => retLen ss

/-- The soundness check's records of the statements of function `f` (`Local.LCert.stmtS`), from its
layout `L`, the layout walk's state `st` and its frame cells `locs`, and its justification nodes. A
witness of an atom is an instruction whose run's block's range holds the atom's block's start and that
lies before the block's end; a control statement names the nodes of the cells its jumps read. -/
def soundOf (F : GFacts) (f : CompiledFunction) (locs : List ℕ) (L : Lay) (st : WS) (cf : Core.Fn)
    (starts : List ℕ) (sigAt : ℕ → Option GSig) (ob : GOb) (jt : ℕ → Option ℕ) : Except String Tab := do
  let code := f.code.toArray
  let n := code.size
  let locA := locs.toArray
  let cell (v : Core.V) : ℕ := locA.getD v.idx 0
  let owner (o : ℕ) : ℕ := st.owner.getD o 0
  let cs (b : ℕ) : ℕ := (L.blocks.getD b default).2.2.1
  let ce (b : ℕ) : ℕ := (L.blocks.getD b default).2.2.2.1
  -- writers by cell, jumps by `od`, in code order
  let mut byW : Std.HashMap ℕ (Array ℕ) := {}
  let mut byOd : Std.HashMap ℕ (Array ℕ) := {}
  let mut byX : Std.HashMap (ℕ × ℕ) (Array ℕ) := {}
  let mut byFp : Std.HashMap ℕ (Array ℕ) := {}
  let mut byQ : Std.HashMap ℕ (Array ℕ) := {}
  for o in [0:n] do
    for c in writes code[o]! do byW := byW.insert c ((byW.getD c #[]).push o)
    if let .jump _ od _ := code[o]! then byOd := byOd.insert od ((byOd.getD od #[]).push o)
    if let .deref h 0 _ .fp := code[o]! then byFp := byFp.insert h ((byFp.getD h #[]).push o)
    if let .deref q _ _ _ := code[o]! then byQ := byQ.insert q ((byQ.getD q #[]).push o)
    if let .xor x y _ := code[o]! then
      byX := byX.insert (min x y, max x y) ((byX.getD (min x y, max x y) #[]).push o)
  let isSet (w k0 k1 : ℕ) : Bool := match code[w]? with
    | some (.set _ a b) => a == k0 && b == k1
    | _ => false
  -- a `SET fp[c] = k0 + k1·y` before `x` whose run's block's range holds `x`
  let setBefore (c x k0 k1 : ℕ) : Option ℕ :=
    (byW.getD c #[]).find? fun w => w < x && cs (owner w) ≤ x && x < ce (owner w) && isSet w k0 k1
  let mut misses : Array String := #[]
  let nctx : NCtx := ⟨code, fun w => cs (owner w), fun w => ce (owner w), byW, byFp, F⟩
  -- each cell's instructions filed under it, and the `MUL`s and `XOR`s naming it (`Src.atAnchor`)
  let mut byK : Std.HashMap ℕ (Array ℕ) := {}
  let mut byU : Std.HashMap ℕ (Array ℕ) := {}
  for o in [0:n] do
    for k in Check.keys (Local.witAtom 0 code[o]!) do byK := byK.insert k ((byK.getD k #[]).push o)
    match code[o]! with
    | .mul a b z | .xor a b z => for c in [a, b, z].eraseDups do byU := byU.insert c ((byU.getD c #[]).push o)
    | _ => pure ()
  -- the cuts passed at a position, their obligations (`Check.Cert.cutAt`), the memory bounds the tests read
  let cutPs : List ℕ := starts.map fun sk => Local.sizeL (cf.body.take sk)
  let cutIdx (q : ℕ) : ℕ := cutPs.countP (· ≤ q)
  let cutOb (i : ℕ) : List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (ℕ × List ℕ) :=
    if i == 0 then ([], [], ob.sem) else ob.cuts.getD (i - 1) ([], [], [])
  let memAt (i : ℕ) : List (ℕ × ℕ × ℕ) :=
    let (kn, kif, _) := cutOb i
    ob.mem.filter Check.memSmall ++ (kn.filter Check.memSmall ++ kif)
  let nretSelf := (retLen cf.body).getD 0
  let mut nst : NSt := {}
  -- the atoms
  let mut atoms : Array (ℕ × ℕ) := #[]
  for (q, b, a) in st.atoms do
    let csb := cs b
    -- the atoms' deadline: a chained arm's table jump runs only once the arm has landed
    let ceb := if st.chainArms.contains b then ce b - 1 else ce b
    let dom (w : ℕ) : Bool := cs (owner w) ≤ csb && csb < ce (owner w) && w < ceb
    -- the dominating candidate among `ws` that `p` accepts, preferring one of the block's own
    let pick (ws : Array ℕ) (p : ℕ → Bool) : Option ℕ :=
      let ok := ws.filter fun w => p w && dom w
      match ok.toList.find? (owner · == b) with
      | some w => some w
      | none => ok.back?
    let wc (c : ℕ) := byW.getD c #[]
    let wits : Option (List ℕ) := match a with
      | .const d x =>
        let (k0, k1) := limbsOf x
        (pick (wc (cell d)) fun w => isSet w k0 k1).map ([·])
      | .add d a b =>
        let (cd, ca, cb) := (cell d, cell a, cell b)
        (pick (wc cd ++ wc ca ++ wc cb) fun w => match code[w]! with
          | .xor x y z => perm3 x y z ca cb cd
          | _ => false).map ([·])
      | .mul d a b =>
        let (cd, ca, cb) := (cell d, cell a, cell b)
        (pick (wc cd) fun w => match code[w]! with
          | .mul x y z => z == cd && ((x == ca && y == cb) || (x == cb && y == ca))
          | _ => false).map ([·])
      | .copy d s | .assertEq d s =>
        let (c1, c2) := (cell d, cell s)
        if c1 == c2 then some [] else
        -- `MUL z = x·one` (a copy) or `XOR z = x + y` with `fp[z] = 0` (an equality)
        let constOf (w : ℕ) : Option ℕ := match code[w]! with
          | .mul x y z =>
            if (z == c1 && x == c2) || (z == c2 && x == c1) then setBefore y w 1 0
            else if (z == c1 && y == c2) || (z == c2 && y == c1) then setBefore x w 1 0
            else none
          | .xor x y z =>
            if (x == c1 && y == c2) || (x == c2 && y == c1) then setBefore z w 0 0 else none
          | _ => none
        (pick (wc c1 ++ wc c2 ++ byX.getD (min c1 c2, max c1 c2) #[]) fun w => (constOf w).isSome).bind
          fun w => (constOf w).map fun s => [w, s]
      | .load d p off =>
        let (cd, cp) := (cell d, cell p)
        (pick (wc cd) fun w => match code[w]! with
          | .deref o1 o2 o3 .cell => o1 == cp && o2 == off && o3 == cd
          | _ => false).map ([·])
      | .touch d p =>
        let (cd, cp) := (cell d, cell p)
        (pick (wc cd) fun w => match code[w]! with
          | .deref o1 o2 o3 .cell => o1 == cp && o2 == 0 && o3 == cd
          | _ => false).map ([·])
      | .assertNe x i p =>
        let (cx, ci, cp) := (cell x, cell i, cell p)
        match pick (wc cp) (fun w => match code[w]! with
            | .mul a b z => z == cp && ((a == cx && b == ci) || (a == ci && b == cx))
            | _ => false), pick (wc cp) (fun w => isSet w 1 0) with
        | some w1, some w2 => some [w1, w2]
        | _, _ => none
      | .rangeCheck x y t1 t2 k =>
        let (cx, cy, c1, c2, ck) := (cell x, cell y, cell t1, cell t2, cell k)
        match pick (wc c1) (fun w => match code[w]! with
            | .deref o1 0 o3 .cell => o1 == cx && o3 == c1
            | _ => false),
          pick (wc ck) (fun w => match code[w]! with
            | .mul a b z => z == ck && ((a == cx && b == cy) || (a == cy && b == cx))
            | _ => false),
          pick (wc c2) (fun w => match code[w]! with
            | .deref o1 0 o3 .cell => o1 == cy && o3 == c2
            | _ => false) with
        | some w1, some w2, some w3 => some [w1, w2, w3]
        | _, _, _ => none
      | .assertInK a b =>
        let (ca, cb) := (cell a, cell b)
        (pick (byOd.getD ca #[]) fun w => match code[w]! with
          | .jump _ od of => od == ca && of == cb
          | _ => false).map ([·])
      | .keccak ins outs inOdd outOdd =>
        match outs with
        | [] => none
        | o :: _ =>
          let co := cell o
          (pick (wc co) fun w => match code[w]! with
            | .keccak m0 m1 m2 m3 tail b8 cap out iO oO oC =>
              out == co && iO == inOdd && oO == outOdd && ins.map cell == keccakIns m0 m1 m2 m3 tail b8 cap &&
                outs.map cell == keccakOuts out oC.cellCount
            | _ => false).map ([·])
      | .frameAddr _ _ => none
      | .hint _ => some []
    -- a frame address: `MUL fp[p] = fp[x]·fp[y]`, `fp[y]` a `SET` power of `g`, `fp[x]`'s node
    let mut wits := wits
    let mut aux := match a with
      | .load _ _ off => off
      | _ => 0
    if let .frameAddr p _ := a then
      let cp := cell p
      let ok (pt : ℕ) : Bool := pt < n && cs (owner pt) ≤ csb && csb < ce (owner pt) && pt < ceb
      let cands := (wc cp).toList.filter fun w => dom w && (match code[w]! with
        | .mul _ _ z => z == cp
        | _ => false)
      let cands := cands.filter (owner · == b) ++ (cands.filter (owner · != b)).reverse
      for w in cands do
        if let .mul x y _ := code[w]! then
          let ys := (wc y).toList.filter fun s => dom s && (match code[s]! with
            | .set _ _ 0 => true
            | _ => false)
          if let some s := ys.head? then
            let (r, nst') := ((fpgNode x ok 16).run nctx).run nst
            nst := nst'
            if let some (k, _) := r then
              wits := some [w, s]
              aux := k + 1
              break
    let ws ← match wits with
      | some ws => pure ws
      | none =>
        misses := misses.push s!"atom {atomKind a} at {q} (block {b}, [{csb}, {ceb}))"
        pure []
    let vs := (Check.atomVals a).take 5
    for v in vs do fits (cell v) 16 "a cell"
    fits aux 20 "an atom's aux"
    fits b 16 "a block"
    let mut r := atomKind a ||| (aux <<< 84) ||| (b <<< 104)
    for (v, k) in vs.zipIdx do r := r ||| (cell v <<< (4 + 16 * k))
    for (w, k) in ws.zipIdx do
      fits (w + 1) 20 "a witness"
      r := r ||| ((w + 1) <<< (120 + 20 * k))
    -- an atom the columns test names its values' keys and its immediates (`Local.AtomNames`)
    if colKindG a then
      for (v, k) in vs.zipIdx do
        fits (v.idx + 1) 20 "a value's key"
        r := r ||| ((v.idx + 1) <<< (265 + 20 * k))
      match a with
      | .const _ x => r := r ||| (Check.limbNat x 0 <<< 365) ||| (Check.limbNat x 1 <<< 429)
      | .load _ _ off =>
        fits off 64 "a load's offset"
        r := r ||| (off <<< 365)
      | _ => pure ()
    atoms := atoms.push (q, r)
  -- the control statements
  let mut ctls : Array (ℕ × ℕ) := #[]
  let mut side : Array ℕ := #[]
  let entry := f.entryPc
  let hiOf (b : ℕ) : ℕ := (L.blocks.getD b default).2.1
  -- each block's exit `xt` (its exit `JUMP`, its `ce` falling through to the join, `done` when it
  -- returns) and join `jn`, from the branch statements naming its arms
  let nb := L.blocks.size
  let done := Local.done
  let par (b : ℕ) : ℕ := (L.blocks.getD b default).1
  let br (b : ℕ) : ℕ := (L.blocks.getD b default).2.2.2.2.2.2.1
  let retBlk : Std.HashSet ℕ := st.ctls.foldl (fun m c => if c.kind == 8 then m.insert c.blk else m) {}
  let mut xt : Array ℕ := Array.replicate nb done
  let mut jn : Array ℕ := Array.replicate nb 0
  for c in st.ctls do
    if c.kind == 1 then
      let bz := c.arm0
      let bn := hiOf bz
      jn := (jn.set! bz (ce bn)).set! bn (ce bn)
      xt := (xt.set! bz (if c.zret then done else ce bz - 1)).set! bn (ce bn)
    else if c.kind == 2 || c.kind == 7 || c.kind == 9 then
      let mut a := c.arm0
      while a < nb && par a == c.blk && br a == c.pos do
        let x := if retBlk.contains a then done
          else if st.chainArms.contains a || ce a != c.jn then ce a - 1 else ce a
        xt := xt.set! a x
        -- a chained arm lands at its own exit, the next `match`'s table jump
        jn := jn.set! a (if st.chainArms.contains a then x else c.jn)
        a := hiOf a
  let ctlByPos : Std.HashMap ℕ CtlG := st.ctls.foldl (fun m c => m.insert c.pos c) {}
  let se (b : ℕ) : ℕ := (L.blocks.getD b default).2.2.2.2.2.1
  -- the arms of the `match` `c`, in order
  let armsOf (c : CtlG) : List ℕ := Id.run do
    let mut a := c.arm0
    let mut r : Array ℕ := #[]
    while a < nb && par a == c.blk && br a == c.pos do
      r := r.push a
      a := hiOf a
    return r.toList
  -- a chained `match`'s predecessor and table base, by its position
  let mut chainPrev : Std.HashMap ℕ ℕ := {}
  let mut chainBase : Std.HashMap ℕ ℕ := {}
  -- the bounds after the calls so far, `(position, context end, cell, n)` (`Local.LCert.St.pb`)
  let mut pbs : Array (ℕ × ℕ × ℕ × ℕ) := #[]
  -- where a call resumes: past its anchor and the loads of its returned words
  let mut resume : Std.HashMap ℕ ℕ := {}
  for c in st.ctls do
    let x := c.anchor
    let ranBy (w y : ℕ) : Bool := w < y && y < ce (owner w)
    let mut ns : Array ℕ := #[0, 0, 0, 0, 0, 0]
    let mut a := 0
    let mut bb := 0
    let mut cc := 0
    let mut dd := 0
    let ci := cutIdx c.pos
    let (known, _, sems) := cutOb ci
    let mem := memAt ci
    let bnd := ob.pre ++ ((pbs.filter fun (q', e', _, _) => q' < c.pos && c.pos < e').map
      fun (_, _, cl, k) => (cl, k)).toList.reverse
    -- the facts test `t` rests on at the anchor, as the side list `[k, nodes…]`
    let facts (t : TM Bool) (nst : NSt) : Option (List ℕ) × NSt := factsFor nctx nst entry x byK byU byQ t
    let arms := armsOf c
    let chained := st.chainArms.contains c.arm0
    -- a `match`'s end, and the record fields a chained one keeps (`Local.sPrev`, `sBase`, `sCount`)
    let qe := match arms.getLast? with
      | some b => se b
      | none => c.pos + 1
    let mut pre7 := 0
    let mut bad : Array String := #[]
    -- node `k`: a power of `g` at `o` (`want` its exponent), or a frame address `fp·g^e`, by the time
    -- the run reaches `y`
    let gpAt (o y : ℕ) (want : ℕ → Bool) (nst : NSt) : Option (ℕ × ℕ) × NSt :=
      ((gpNode o (ranBy · y) want).run nctx).run nst
    let fpgAt (o y : ℕ) (nst : NSt) : Option (ℕ × ℕ) × NSt :=
      ((fpgNode o (ranBy · y) 16).run nctx).run nst
    -- the frame of a call at `x` through `fp[q]`: the `DEREF fp[q]·g^0 ← pc` just before, the
    -- `DEREF fp[q]·g^1 ← fp`
    let frame (q : ℕ) : Option ℕ :=
      let pcOk := 0 < x && (match code[x - 1]! with
        | .deref q' 0 _ .pc => q' == q
        | _ => false)
      if !pcOk then none else
      (byQ.getD q #[]).toList.reverse.find? fun w => ranBy w x && match code[w]! with
        | .deref _ 1 _ .fp => true
        | _ => false
    -- the returned words' loads from the frame `fp[q]` after the anchor, and the offset past them
    let loads (q : ℕ) (nargs : ℕ) (rets : List Core.V) : Option (List ℕ × ℕ) :=
      rets.zipIdx.foldlM (init := ([], x + 1)) fun (ws, lo) (v, k) =>
        ((byQ.getD q #[]).toList.find? fun w => x < w && match code[w]! with
          | .deref _ o c' .cell => o == 2 + nargs + k && c' == cell v
          | _ => false).map fun w => (ws ++ [w], max lo (w + 1))
    match c.kind, code[x]? with
    | 1, some (.jump _ od of) =>
      let bz := c.arm0
      let bn := hiOf bz
      let (r0, s1) := gpAt od x (· == entry + cs bn) nst
      let (r1, s2) := fpgAt of x s1
      nst := s2
      match r0, r1 with
      | some (k0, _), some (k1, 0) => ns := (ns.set! 0 k0).set! 1 k1
      | _, _ => bad := bad.push "the branch's target"
      let w := ce bz - 1
      if ce bz > cs bz && owner w == bz then
        if let .jump oc' od' of' := code[w]! then
          let (r2, s1) := gpAt oc' w (fun _ => true) nst
          let (r3, s2) := gpAt od' w (· == entry + ce bn) s1
          let (r4, s3) := fpgAt of' w s2
          nst := s3
          match r2, r3, r4 with
          | some (k2, _), some (k3, _), some (k4, 0) => ns := ((ns.set! 2 k2).set! 3 k3).set! 4 k4; a := ce bz
          | _, _, _ => bad := bad.push "the zero arm's exit"
      if a == 0 && !c.zret then
        bad := bad.push s!"no exit from the zero arm [{cs bz}, {ce bz}) (last offset's block {owner w}, {(code[w]?).map LayoutGen.opIdx})"
    | 8, some (.jump oc od of) =>
      let (r2, s1) := gpAt oc x (fun _ => true) nst
      nst := s1
      match r2 with
      | some (k2, _) => ns := ns.set! 2 k2
      | none => bad := bad.push "the return's condition"
      unless ob.post.isEmpty do
        cc := side.size
        let (r, s1) := facts (Tests.allL ob.post fun p => Tests.boundOk mem bnd p.1 p.2) nst
        nst := s1
        match r with
        | some l => side := (side.push l.length) ++ l.toArray
        | none => bad := bad.push "the return's bounds"
      if F.fpOne then
        let (r0, s1) := gpAt od x (· == 2 ^ 19 - 1) nst
        let (r1, s2) := fpgAt of x s1
        nst := s2
        match r0, r1 with
        | some (k0, _), some (k1, 0) => ns := (ns.set! 0 k0).set! 1 k1
        | _, _ => bad := bad.push "the halting jump"
    | 3, some (.jump oc od of) | 5, some (.jump oc od of) =>
      if c.kind == 3 then
        let (r2, s1) := gpAt oc x (fun _ => true) nst
        nst := s1
        match r2 with
        | some (k2, _) => ns := ns.set! 2 k2
        | none => bad := bad.push "the call's condition"
      let (r0, s1) := gpAt od x (fun _ => true) nst
      nst := s1
      match r0 with
      | some (k0, e) => ns := ns.set! 0 k0; bb := e
      | none => bad := bad.push "the callee's entry"
      match frame of with
      | some w => a := w + 1
      | none => bad := bad.push "the frame's stores"
      cc := side.size
      match loads of c.args.length (if c.kind == 3 then c.rets else []) with
      | some (ws, lo) => side := side ++ ws.toArray; resume := resume.insert c.pos lo
      | none => bad := bad.push "a return load"
      match sigAt bb with
      | none => bad := bad.push "the callee"
      | some g =>
        dd := g.j
        let ne : ℕ → ℕ → TM Bool := if c.kind == 5 then Tests.neAt oc else fun _ _ => pure false
        let nr := if c.kind == 3 then c.rets.length else 0
        let (r, s1) := facts (Tests.andT (callTest g c.fn of (c.args.map cell) nr ne none mem bnd known sems)
          (pure (c.kind == 3 || g.post.isEmpty))) nst
        nst := s1
        match r with
        | some l => side := (side.push l.length) ++ l.toArray
        | none => bad := bad.push s!"the callee's contract ({fnName g.j})"
        if c.kind == 3 then
          for (cl, k) in Check.postBnd ((c.args ++ c.rets).map cell) g.post do pbs := pbs.push (c.pos, se c.blk, cl, k)
    | 6, some (.jump oc od of) =>
      let (r0, s1) := gpAt od x (fun _ => true) nst
      let (r1, s2) := fpgAt of x s1
      nst := s2
      match r0, r1 with
      | some (k0, e), some (k1, e') => ns := (ns.set! 0 k0).set! 1 k1; bb := e; a := e'
      | _, _ => bad := bad.push "the tail call's target"
      match sigAt bb with
      | none => bad := bad.push "the callee"
      | some g =>
        dd := g.j
        let S := a
        let args := c.args.map cell
        let t : TM Bool := Tests.andT (pure (c.fn == g.j && args.length == g.nargs && g.nret == 0 &&
            nretSelf == 0 && g.mem.isEmpty && ob.post.isEmpty && !F.fpOne)) <|
          Tests.andT (Tests.preOk mem bnd args g.pre) <| Tests.andT (Tests.semOk (Tests.neAt oc) none sems args g.sem) <|
          Tests.andT (Tests.tailArgsOk S 2 args) <|
          Tests.andT (Tests.allL g.env fun p => Tests.andT (pure (Sym.beq p.2 (.fpg 0))) (Tests.tailEnvOk S p.1)) <|
          Tests.andT (Tests.nextHolds S 0 0) (Tests.nextHolds S 1 1)
        cc := side.size
        let (r, s1) := facts t nst
        nst := s1
        match r with
        | some l => side := (side.push l.length) ++ l.toArray
        | none => bad := bad.push s!"the tail call's contract ({fnName g.j})"
    | 2, some (.jump oc t of) =>
      bb := if chained then done else c.jn
      let (r2, s1) := gpAt oc x (fun _ => true) nst
      let (r1, s2) := fpgAt of x s1
      nst := s2
      match r2, r1 with
      | some (k2, _), some (k1, 0) => ns := (ns.set! 2 k2).set! 1 k1
      | _, _ => bad := bad.push "the table jump's condition or frame"
      let sel := cell c.sel.get!
      cc := side.size
      let (r, s1) := facts (do match ← Tests.tableBase t sel with
        | some _ => Tests.boundOk mem bnd sel arms.length
        | none => pure false) nst
      nst := s1
      match r with
      | some l => side := (side.push l.length) ++ l.toArray
      | none => bad := bad.push "the table or the selector's bound"
      a := qe
      -- each arm's exit: a `JUMP` to the join (its condition, target and frame nodes); chained, the
      -- next `match`'s table jump (its condition and frame nodes, then its facts: the table, the bound)
      let nx := ctlByPos.get? qe
      for b in arms do
        let w := xt[b]!
        if chained then
          match code[w]?, nx with
          | some (.jump oc' t' of'), some n =>
            let (r2, s1) := gpAt oc' w (fun _ => true) nst
            let (r1, s2) := fpgAt of' w s1
            nst := s2
            let sel' := cell n.sel.get!
            let n' := (armsOf n).length
            let (r, s3) := factsForO nctx nst entry w byK byU byQ (do
              match ← Tests.tableBase t' sel' with
              | some b => if ← Tests.boundOk mem bnd sel' n' then pure (some b) else pure none
              | none => pure none)
            nst := s3
            match r2, r1, r with
            | some (k2, _), some (k1, 0), some (b', l) =>
              side := (side ++ #[k2, k1, l.length]) ++ l.toArray
              match chainBase.get? qe with
              | some b0 => if b0 != b' then bad := bad.push s!"arm {b}: another table"
              | none => chainBase := chainBase.insert qe b'
            | _, _, _ => bad := bad.push s!"arm {b}'s table jump"
          | _, _ => bad := bad.push s!"arm {b}: no table jump into a chained match"
        else
          let mut es : Array ℕ := #[0, 0, 0]
          if w != done && w + 1 == ce b then
            if let .jump oc' od' of' := code[w]! then
              let (r2, s1) := gpAt oc' w (fun _ => true) nst
              let (r3, s2) := gpAt od' w (· == entry + c.jn) s1
              let (r4, s3) := fpgAt of' w s2
              nst := s3
              match r2, r3, r4 with
              | some (k2, _), some (k3, _), some (k4, 0) => es := #[k2, k3, k4]
              | _, _, _ => bad := bad.push s!"arm {b}'s exit"
          side := side ++ es
      if chained then chainPrev := chainPrev.insert qe c.pos
    | 4, some (.jump oc t of) =>
      let (r2, s1) := gpAt oc x (fun _ => true) nst
      nst := s1
      match r2 with
      | some (k2, _) => ns := ns.set! 2 k2
      | none => bad := bad.push "the dispatch's condition"
      -- its frame: `DEREF fp[q]·g^0 ← fp[c]`, `fp[c] = g^(entry + x + 1)`, and `DEREF fp[q]·g^1 ← fp`
      match (byQ.getD of #[]).toList.reverse.find? fun w => ranBy w x && match code[w]! with
          | .deref _ 1 _ .fp => true
          | _ => false with
      | some w => a := w + 1
      | none => bad := bad.push "the frame's fp store"
      let pcs := (byQ.getD of #[]).toList.reverse.filterMap fun w =>
        if ranBy w x then match code[w]! with
          | .deref _ 0 c' .cell => some (w, c')
          | _ => none
        else none
      let mut pcOk := false
      for (w, c') in pcs do
        unless pcOk do
          let (r0, s1) := gpAt c' x (· == entry + x + 1) nst
          if let some (k0, _) := r0 then
            nst := s1
            ns := ns.set! 0 k0
            bb := w + 1
            pcOk := true
      unless pcOk do bad := bad.push "the frame's return pc"
      cc := side.size
      match loads of c.args.length c.rets with
      | some (ws, lo) => side := side ++ ws.toArray; resume := resume.insert c.pos lo
      | none => bad := bad.push "a return load"
      let sel := cell c.sel.get!
      let args := c.args.map cell
      -- the table's slots' callees, each meeting its contract at its arm
      let test : TM (Option (List ℕ)) := do
        match ← Tests.tableBase t sel with
        | none => pure none
        | some base =>
          unless ← Tests.boundOk mem bnd sel c.fs.length do return none
          let mut js : Array ℕ := #[]
          for (fn, e) in c.fs.zipIdx do
            match (jt (base + e)).bind sigAt with
            | none => return none
            | some g =>
              unless ← Tests.andT (callTest g fn of args c.rets.length (fun _ _ => pure false) (some (sel, e)) mem bnd
                  known sems) (pure g.post.isEmpty) do return none
              js := js.push g.j
          return some js.toList
      let (r, s1) := factsForO nctx nst entry x byK byU byQ test
      nst := s1
      match r with
      | some (js, l) => side := (side ++ js.toArray).push l.length ++ l.toArray
      | none => bad := bad.push "the dispatch's callees"
    | 7, _ =>
      bb := if chained then done else c.jn
      a := qe
      dd := cell c.sel.get!
      match chainPrev.get? c.pos, chainBase.get? c.pos with
      | some p, some b => pre7 := p ||| b <<< 48 ||| arms.length <<< 80
      | _, _ => bad := bad.push "the match it chains from"
      cc := side.size
      -- each arm's exit: a `JUMP` to the join (its condition, target and frame nodes); chained, the
      -- next `match`'s table jump (its condition and frame nodes, then its facts: the table, the bound)
      let nx := ctlByPos.get? qe
      for b in arms do
        let w := xt[b]!
        if chained then
          match code[w]?, nx with
          | some (.jump oc' t' of'), some n =>
            let (r2, s1) := gpAt oc' w (fun _ => true) nst
            let (r1, s2) := fpgAt of' w s1
            nst := s2
            let sel' := cell n.sel.get!
            let n' := (armsOf n).length
            let (r, s3) := factsForO nctx nst entry w byK byU byQ (do
              match ← Tests.tableBase t' sel' with
              | some b => if ← Tests.boundOk mem bnd sel' n' then pure (some b) else pure none
              | none => pure none)
            nst := s3
            match r2, r1, r with
            | some (k2, _), some (k1, 0), some (b', l) =>
              side := (side ++ #[k2, k1, l.length]) ++ l.toArray
              match chainBase.get? qe with
              | some b0 => if b0 != b' then bad := bad.push s!"arm {b}: another table"
              | none => chainBase := chainBase.insert qe b'
            | _, _, _ => bad := bad.push s!"arm {b}'s table jump"
          | _, _ => bad := bad.push s!"arm {b}: no table jump into a chained match"
        else
          let mut es : Array ℕ := #[0, 0, 0]
          if w != done && w + 1 == ce b then
            if let .jump oc' od' of' := code[w]! then
              let (r2, s1) := gpAt oc' w (fun _ => true) nst
              let (r3, s2) := gpAt od' w (· == entry + c.jn) s1
              let (r4, s3) := fpgAt of' w s2
              nst := s3
              match r2, r3, r4 with
              | some (k2, _), some (k3, _), some (k4, 0) => es := #[k2, k3, k4]
              | _, _, _ => bad := bad.push s!"arm {b}'s exit"
          side := side ++ es
      if chained then chainPrev := chainPrev.insert qe c.pos
    | _, _ => pure ()
    for m in bad do misses := misses.push s!"ctl {c.kind} at {x} (block {c.blk}): {m}"
    fits c.blk 16 "a block"; fits x 20 "an anchor"; fits c.arm0 16 "an arm"; fits a 20 "a record's a"
    fits bb 20 "a record's b"; fits cc 20 "a record's c"; fits dd 16 "a record's d"
    let mut r := c.kind ||| (c.blk <<< 4) ||| (x <<< 20) ||| (c.arm0 <<< 40) ||| (a <<< 152) ||| (bb <<< 172) |||
      (cc <<< 192) ||| (dd <<< 212) ||| (1 <<< 228)
    for (k, i) in ns.toList.zipIdx do
      fits k 16 "a node index"
      r := r ||| (k <<< (56 + 16 * i))
    r := r ||| (pre7 <<< 56)
    ctls := ctls.push (c.pos, r)
  -- the offsets that act: anchors and exit `JUMP`s; each offset's next one that acts
  let mut act : Array Bool := Array.replicate n false
  for c in st.ctls do
    if c.kind != 7 then act := act.set! c.anchor true
  for b in [1:nb] do
    if xt[b]! + 1 == ce b then act := act.set! xt[b]! true
  let mut na : Array ℕ := Array.replicate (n + 1) n
  for k in [0:n] do
    let o := n - 1 - k
    na := na.set! o (if act[o]! then o else na[o + 1]!)
  -- an offset that does not act: straight, a `JUMP` among them of a condition known zero
  let mut acts : Array ℕ := #[]
  for o in [0:n] do
    let lane := na[o]! <<< 17
    if act[o]! then
      acts := acts.push (1 ||| lane)
    else
      unless o + 1 < n && (owner (o + 1) == owner o || o + 1 == ce (owner o)) do
        misses := misses.push s!"offset {o}: not straight"
      match code[o]! with
      | .jump oc _ _ =>
        let (r, s1) := ((zeroNode oc (fun w => w < o && o < ce (owner w))).run nctx).run nst
        nst := s1
        match r with
        | some k =>
          fits k 16 "a zero node"
          acts := acts.push (k <<< 1 ||| lane)
        | none =>
          misses := misses.push s!"offset {o}: a jump of a condition not known zero"
          acts := acts.push lane
      | _ => acts := acts.push lane
  -- the walk: the offset the run is at at each position (`Local.rFr`), the arm a return to a block
  -- names (`Local.rArm`), each block's exit from where its run ends
  let straight (o t : ℕ) : Bool := o == t || (o < t && t ≤ na[o]!)
  let exitAt (x lo : ℕ) : Bool := lo == done || straight lo x
  let sa (b : ℕ) : ℕ := (L.blocks.getD b default).2.2.2.2.1
  let total := Local.sizeL cf.body
  let blkOfRec : Std.HashMap ℕ ℕ := (st.atoms.foldl (fun m (q, b, _) => m.insert q b) {}) |>
    fun m => st.ctls.foldl (fun m c => m.insert c.pos c.blk) m
  let ctlAt : Std.HashMap ℕ CtlG := st.ctls.foldl (fun m c => m.insert c.pos c) {}
  let mut lo : Array ℕ := Array.replicate nb 0
  let mut lastArm : Array ℕ := Array.replicate nb 0
  let mut fr : Array ℕ := Array.replicate total 0
  let mut arm : Array ℕ := Array.replicate total 0
  -- a cut's offset: where the run is, or on straight past the witnesses of the body's atoms before it
  let recOf : Std.HashMap ℕ ℕ := atoms.foldl (fun m (q, r) => m.insert q r) {}
  let ptOf (k : ℕ) : ℕ := (nst.nodes.getD k default).2.2.2.2.1
  let witMax : Std.HashMap ℕ ℕ := st.atoms.foldl (fun m (q, b, a) =>
    if b != 0 then m else
    let r := recOf.getD q 0
    let aux := (r >>> 84) % 2 ^ 20
    let base := match a with
      | .frameAddr .. => if aux > 0 then ptOf (aux - 1) + 1 else 0
      | _ => 0
    m.insert q ((List.range 3).foldl (fun a k => max a ((r >>> (120 + 20 * k)) % 2 ^ 20)) base)) {}
  let mut segMax := 0
  let mut cutL : Array (ℕ × ℕ) := #[]
  let mut prev := 0
  for q in [0:total] do
    let b := blkOfRec.getD q 0
    if b != prev then
      if q == sa b then lo := lo.set! b (cs b)
      else arm := arm.set! q lastArm[b]!
    let l := lo[b]!
    fr := fr.set! q l
    let l ← if cutPs.contains q then do
        let o := max l segMax
        unless straight l o do misses := misses.push s!"cut at {q}: atoms' witnesses up to {o} past {l}"
        -- at a chained `match` the atoms before rest before the first arm of the `match` it chains from
        if l == done then
          let a := ((chainPrev.get? q).bind ctlAt.get?).map (cs ·.arm0) |>.getD 0
          unless segMax ≤ a do misses := misses.push s!"cut at {q}: atoms' witnesses past the chain's arms"
        cutL := cutL.push (q, o)
        segMax := 0
        lo := lo.set! 0 o
        pure o
      else pure l
    if b == 0 then segMax := max segMax (witMax.getD q 0)
    let mut r := l
    if let some c := ctlAt.get? q then
      unless c.kind == 7 || straight l c.anchor do
        misses := misses.push s!"ctl {c.kind} at {c.anchor} (block {b}): not straight from {l}"
      if c.kind == 1 then
        let bz := c.arm0
        let bn := hiOf bz
        lastArm := lastArm.set! b bn
        for a in [bz, bn] do
          if sa a == se a && !exitAt xt[a]! (cs a) then misses := misses.push s!"empty arm {a}: no exit"
        r := ce bn
      else if c.kind == 2 || c.kind == 7 || c.kind == 9 then
        let mut a := c.arm0
        let mut last := a
        while a < nb && par a == c.blk && br a == c.pos do
          if sa a == se a && !exitAt xt[a]! (cs a) then misses := misses.push s!"empty arm {a}: no exit"
          last := a
          a := hiOf a
        lastArm := lastArm.set! b last
        r := if st.chainArms.contains c.arm0 then done else c.jn
      else if c.kind == 8 then r := done
      else
        r := resume.getD c.pos (c.anchor + 1)
        unless straight (c.anchor + 1) r do misses := misses.push s!"ctl {c.kind} at {c.anchor}: its loads not straight to {r}"
        if c.kind == 6 then
          unless q + 2 == se b && ((ctlAt.get? (q + 1)).map (·.kind)) == some 8 && !cutPs.contains (q + 1) do
            misses := misses.push s!"tail call at {q}: no return next, or a cut there"
    lo := lo.set! b r
    prev := b
    -- the block's last position: its exit
    let lastHere := match ctlAt.get? q with
      | some c => if c.kind == 1 then se (hiOf c.arm0) == se b
          else if c.kind == 2 || c.kind == 7 || c.kind == 9 then false
          else q + 1 == se b
      | none => q + 1 == se b
    if lastHere && !exitAt xt[b]! r then misses := misses.push s!"block {b}: no exit from {r} to {xt[b]!}"
  unless cutL.size == starts.length do misses := misses.push "a cut at the body's end"
  let tagged (l : Array (ℕ × ℕ)) : Except String (Array (ℕ × ℕ)) := l.mapM fun (q, r) => do
    fits fr[q]! 20 "an offset"; fits arm[q]! 16 "an arm"
    pure (q, r ||| fr[q]! <<< 229 ||| arm[q]! <<< 249)
  let atomsT ← tagged atoms
  let ctlsT ← tagged ctls
  -- a block's deadline: its end, a tail call's anchor plus one, a chained arm's table jump
  let dl : Std.HashMap ℕ ℕ := st.ctls.foldl (fun m c => if c.kind == 6 then m.insert c.blk (c.anchor + 1) else m) {}
  let dl := st.chainArms.fold (fun m b => m.insert b xt[b]!) dl
  -- whether a block's run may return: a `ret` or a tail call in it or a block below it
  let mut mr : Array Bool := Array.replicate nb false
  for c in st.ctls do
    if c.kind == 8 || c.kind == 6 then mr := mr.set! c.blk true
  for k in [0:nb] do
    let b := nb - 1 - k
    if mr[b]! && b > 0 then mr := mr.set! (par b) true
  let ext ← (List.range nb).toArray.mapM fun b => do
    fits xt[b]! 20 "an exit"; fits jn[b]! 20 "a join"
    pure (dl.getD b (ce b) ||| xt[b]! <<< 20 ||| jn[b]! <<< 40 ||| mr[b]!.toNat <<< 60)
  return ⟨atomsT, ctlsT, misses, nst.nodes, side, acts, ext, cutL.toList, entry, cf.params.length, (retLen cf.body).getD 0,
    F.fpOne⟩

/-! ### The local soundness certificate (`Local/Check.lean`) -/

/-- An instruction's lane bits (`Local.insOf`). -/
def insEnc : OffsetInstruction → Except String ℕ
  | .xor a b c => do fits a 20 "an operand"; fits b 20 "an operand"; fits c 20 "an operand"
                     pure (0 ||| a <<< 3 ||| b <<< 23 ||| c <<< 43)
  | .mul a b c => do fits a 20 "an operand"; fits b 20 "an operand"; fits c 20 "an operand"
                     pure (1 ||| a <<< 3 ||| b <<< 23 ||| c <<< 43)
  | .set o k0 k1 => do fits o 20 "an operand"; fits k0 64 "a limb"; fits k1 64 "a limb"
                       pure (2 ||| o <<< 3 ||| k0 <<< 23 ||| k1 <<< 87)
  | .deref a b c m => do
    fits a 20 "an operand"; fits b 40 "a deref offset"; fits c 20 "an operand"
    let mv := match m with
      | .cell => 0
      | .pc => 1
      | .fp => 2
    pure (3 ||| a <<< 3 ||| b <<< 23 ||| c <<< 63 ||| mv <<< 83)
  | .jump a b c => do fits a 20 "an operand"; fits b 20 "an operand"; fits c 20 "an operand"
                      pure (4 ||| a <<< 3 ||| b <<< 23 ||| c <<< 43)
  | .keccak m0 m1 m2 m3 tail b8 cap out iO oO oC => do
    let fs := [m0, m1, m2, m3, tail, b8, cap, out]
    for x in fs do fits x 20 "a keccak operand"
    let ov := match oC with
      | .one => 0
      | .two => 1
      | .all => 2
    pure ((fs.zipIdx.foldl (fun acc (x, k) => acc ||| x <<< (3 + 20 * k)) 5) ||| iO.toNat <<< 163 |||
      oO.toNat <<< 164 ||| ov <<< 165)

/-- A complete `RTree` of chunks of `c` lanes of `w` bits over `lanes`, as a term, and the leaves of
its root's left subtree. -/
def rtreeText (lanes : List ℕ) (w c : ℕ) : String × ℕ := Id.run do
  let arr := lanes.toArray
  let nch := max 1 ((arr.size + c - 1) / c)
  let mut d := 0
  while 2 ^ d < nch do d := d + 1
  let chunk (i : ℕ) : String :=
    let x := packV ((arr.extract (c * i) (c * i + c)).toList) w
    if x == 0 then "(.leaf 0)" else s!"(.leaf nat_hex% \"{hexOf x}\")"
  let rec go (lo : ℕ) : ℕ → String
    | 0 => chunk lo
    | k + 1 => s!"(.node {go lo k}\n {go (lo + 2 ^ k) k})"
  return (go 0 d, 2 ^ d / 2)

/-- The atom records of `T` with their blocks' code range starts and their limits (`Local.LCert.lim`:
block `0`'s next cut's offset, past a chained `match`'s cut the start of the first arm of the `match`
it chains from, else the block's deadline) in the bits `Local.rCs` and `Local.rLim` read. -/
def atomsLim (L : Lay) (T : Tab) : Except String (Array (ℕ × ℕ)) := do
  let done := 2 ^ 20 - 1
  let fld (x o w : ℕ) : ℕ := (x >>> o) % 2 ^ w
  let dl (b : ℕ) : ℕ := fld (T.ext.getD b 0) 0 20
  let csOf (b : ℕ) : ℕ := let (_, _, cs, _, _) := L.blocks.getD b default; cs
  let ctl : Std.HashMap ℕ ℕ := T.ctls.foldl (fun m (q, r) => m.insert q r) {}
  T.atoms.mapM fun (q, r) => do
    let b := fld r 104 16
    let lim := if b != 0 then dl b else match T.cuts.find? (q < ·.1) with
      | some (p, o) => if o == done then csOf (fld (ctl.getD (fld (ctl.getD p 0) 56 20) 0) 40 16) else o
      | none => dl 0
    fits (csOf b) 20 "an atom's code range start"
    fits lim 20 "an atom's limit"
    return (q, r ||| csOf b <<< 181 ||| lim <<< 201)

/-- The `Local.LCert` literal of function `f` with layout `L` and walk state `st`, its tables
`tabText` and frame cells `locs`. -/
def lcertText (f : CompiledFunction) (locs : List ℕ) (L : Lay) (st : WS) (T : Tab) (layText : String) :
    Except String String := do
  let code := f.code.toArray
  let mut lanes : Array ℕ := #[]
  for o in [0:code.size] do
    let b := st.owner.getD o 0
    let (_, _, cs, ce, _) := L.blocks.getD b default
    -- the offset as a salt (`Local.codeP`), then the instruction and the run's block and range
    lanes := lanes.push (o ||| (← insEnc code[o]!) <<< 20 ||| b <<< 188 ||| cs <<< 204 ||| ce <<< 224 ||| T.acts[o]! <<< 244)
  let (xtT, he) := rtreeText T.ext.toList Local.extW Local.extC
  for c in locs do fits c 16 "a cell"
  let (ct, hc) := rtreeText lanes.toList Local.codeW Local.codeC
  -- a zero leaf after the cells (`LCert.cellsOk`)
  let (vt, hv) := rtreeText (locs ++ List.replicate (Local.cellC + 1) 0) Local.cellW Local.cellC
  let (nt, hn) := rtreeText (← T.nodes.toList.mapM nodeNat) Local.nodeW Local.nodeC
  for w in T.side do fits w 20 "a side list's offset"
  let (st', hs) := rtreeText T.side.toList Local.sideW Local.sideC
  let ends := (L.blocks.toList.drop 1).map fun (_, _, _, _, _, se, _) => se
  -- each slot its position, then its record (`Local.slotRec`)
  let recs ← (((← atomsLim L T) ++ T.ctls).qsort (·.1 < ·.1)).mapM fun (q, r) => do
    fits q Local.stmtP "a position"; fits r (Local.stmtW - Local.stmtP) "a statement record"
    pure (q ||| r <<< Local.stmtP)
  let chunks := (List.range ((recs.size + Local.stmtC - 1) / Local.stmtC)).map fun k =>
    packV (recs.extract (Local.stmtC * k) (Local.stmtC * k + Local.stmtC)).toList Local.stmtW
  let chunkT (x : ℕ) : String := if x == 0 then "0" else s!"nat_hex% \"{hexOf x}\""
  let cutsT := "[" ++ ", ".intercalate (T.cuts.map fun (p, o) => s!"({p}, {o})") ++ "]"
  return s!"⟨{layText},\n  {ct},\n  {hc},\n  {vt},\n  {hv},\n  data% {ends},\n  {nt},\n  {hn},\n  {T.nodes.size},\n  {st'},\n  {hs},\n  {xtT},\n  {he},\n  {cutsT},\n  {T.entry},\n  {T.nargs},\n  {T.nret},\n  {T.main},\n  " ++
    s!"[{",\n  ".intercalate (chunks.map chunkT)}]⟩"

/-- Bits `[o, o + w)` of `x`. -/
def fldG (x o w : ℕ) : ℕ := (x >>> o) % 2 ^ w

/-- A lane's mark (`Local.ColHold.mark`). -/
def markG (x : ℕ) : ℕ := x % 2 ^ 255 ||| 2 ^ 255

/-- The atom lane of record `r` (`Local.ColHold.fAtom`). -/
def fAtomG (r : ℕ) : ℕ :=
  markG (((fldG r 0 4 + 1) * (1 - fldG r 228 1)) ||| fldG r 4 80 <<< 5 ||| fldG r 365 64 <<< 85 ||| fldG r 429 64 <<< 149)

/-- The pointer lane of record `r` of a function of `n` offsets and index `t` (`Local.ColHold.fPtr`). -/
def fPtrG (n t r : ℕ) : ℕ :=
  markG ((fldG r 120 60 * (1 - fldG r 228 1)) ||| fldG r 181 20 <<< 60 ||| fldG r 201 20 <<< 80 |||
    (n % 2 ^ 20) <<< 100 ||| (t % 2 ^ 10) <<< 120)

/-- A VCELL block (`Local.ColHold.vblk`). -/
def vblkG (t u : ℕ) : ℕ :=
  let g := 1 - (1 - u)
  (g <<< 16) ||| ((u % 2 ^ 20) <<< 17) ||| ((t % 2 ^ 10 * g) <<< 37)

/-- The VCELL blocks of record `r` of function `t` (`Local.ColHold.fVcs`). -/
def fVcsG (t r : ℕ) : ℕ :=
  markG ((List.range 5).foldl (fun acc m => acc ||| vblkG t (fldG r (265 + 20 * m) 20) <<< (47 * m)) 0)

/-- A position's lane of the columns (`Local.ColHold`): its record, its witnesses' code words (each
witness's code lane past its salt, `0` without one) and its witnesses (`o + 1`, or `0`). -/
structure DLane where
  rcd : ℕ
  words : Array ℕ
  wits : Array ℕ
  deriving Inhabited

/-- Function `f`'s lanes of the columns, one per body position, and its code words (each offset's
code lane past its salt, what the CODE join reads). -/
def colLanes (f : CompiledFunction) (L : Lay) (st : WS) (T : Tab) : Except String (Array DLane × Array ℕ) := do
  let code := f.code.toArray
  let mut words : Array ℕ := #[]
  for o in [0:code.size] do
    let b := st.owner.getD o 0
    let (_, _, cs, ce, _) := L.blocks.getD b default
    words := words.push ((← insEnc code[o]!) <<< 20 ||| b <<< 188 ||| cs <<< 204 ||| ce <<< 224)
  let recs := ((← atomsLim L T) ++ T.ctls).qsort (·.1 < ·.1)
  let mut out : Array DLane := #[]
  for ((q, r), i) in recs.zipIdx do
    unless q == i do throw s!"the statement records skip position {i}"
    let ctl := (r >>> 228) % 2
    let wit (k : ℕ) : ℕ := if ctl == 1 then 0 else (r >>> (120 + 20 * k)) % 2 ^ 20
    let word (k : ℕ) : ℕ := if wit k == 0 then 0 else words.getD (wit k - 1) 0
    out := out.push ⟨r, #[word 0, word 1, word 2], #[wit 0, wit 1, wit 2]⟩
  return (out, words)

/-- A lane's columns, its function of `n` offsets and index `t`: the atom lane, the witness words
(readers of the CODE join: the witness, the word, the tag at `244`, `t` at `245`), the pointer lane,
the VCELL blocks. -/
def DLane.cols (l : DLane) (n t : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let w (k : ℕ) : ℕ := if l.wits[k]! == 0 then 0 else
    l.words[k]! ||| l.wits[k]! ||| 1 <<< 244 ||| (t % 2 ^ 10) <<< 245
  (fAtomG l.rcd, w 0, w 1, w 2, fPtrG n t l.rcd, fVcsG t l.rcd)

/-- The hexadecimal digits of the lanes `vs` packed in lanes of `d` digits, the first the lowest: each
lane printed apart, so the cost is linear in the lanes, not quadratic in the number. -/
def lanesHex (vs : List ℕ) (d : ℕ) : String :=
  let lane (v : ℕ) : String := let h := hexOf v; String.ofList (List.replicate (d - h.length) '0') ++ h
  let s := String.join (vs.reverse.map lane)
  let t := s.dropWhile (· == '0')
  if t.isEmpty then "0" else t.toString

/-- The lanes of a chunk of the columnar atom check (`Pack/Cols/K*`), a power of two (its joins'
networks): its module stays below 4 GB. -/
def colAtomChunk : ℕ := 8192

/-- The cost of a batch of small functions' local checks (`Pack/Cols/W*`), by `colCostOf`. -/
def colCost : ℕ := 200000

/-- A small function's local checks' cost, from its positions and code offsets: the walk's per
position, the code's per offset, the whole-vector checks' per function, as measured. -/
def colCostOf (positions offsets : ℕ) : ℕ := 8 * positions + 3 * offsets + 450

/-- The body parts of a large function's local check a module holds (`Pack/Cols/GP*`). -/
def partGroup : ℕ := 4

/-! ### The joins of the atom lanes (`Local.ColJoin`) -/

/-- The swaps of a Beneš network routing lane `src[j]` to lane `j` (`src` a permutation of a power of
two lanes), stage by stage: the lower lanes of the pairs that swap. Stage `s` pairs lanes at
distance `n >>> (s + 1)`, then, past the middle, `1 <<< (s - log n + 1)`. -/
partial def benes (src : Array ℕ) : Array (Array ℕ) := Id.run do
  let n := src.size
  if n < 2 then return #[]
  if n == 2 then return #[if src[0]! == 1 then #[0] else #[]]
  let h := n / 2
  let mut dst := Array.replicate n 0
  for j in [0:n] do dst := dst.set! src[j]! j
  -- the side (0 top, 1 bottom) of each input: partners on opposite sides, each output pair fed from both
  let mut side := Array.replicate n 2
  for start in [0:h] do
    if side[start]! != 2 then continue
    let mut i := start
    while side[i]! == 2 do
      side := side.set! i 0
      let p := if i < h then i + h else i - h
      side := side.set! p 1
      let j := dst[p]!
      i := src[if j < h then j + h else j - h]!
  let first := (Array.range h).filter (side[·]! == 1)
  let mut top := Array.replicate h 0
  let mut bot := Array.replicate h 0
  let mut last : Array ℕ := #[]
  for j in [0:h] do
    let a := src[j]!
    let b := src[j + h]!
    if side[a]! == 0 then
      top := top.set! j (a % h); bot := bot.set! j (b % h)
    else
      top := top.set! j (b % h); bot := bot.set! j (a % h); last := last.push j
  let t := benes top
  let b := benes bot
  let mid := (t.zip b).map fun (x, y) => x ++ y.map (· + h)
  return #[first] ++ mid ++ #[last]

/-- A membership join's network (`ColJoin.memberOkM`) over `m` chunks of `2^d` lanes holding the
lanes `V`: it orders them by their value without the tag (bit `tb`), the tag clear
first, so that each reader follows its row. The control chunks (bit `s` of a lane for stage `s`)
and each stage's `(inter, d)`. -/
def memberNet (d m tb : ℕ) (V : Array ℕ) : Array ℕ × Array (Bool × ℕ) := Id.run do
  let n := 2 ^ d
  let M := m * n
  let key (x : ℕ) : ℕ := (x ^^^ (x &&& 1 <<< tb)) * 2 + (x >>> tb) % 2
  -- a merge sort: the padding's many equal keys would make a quicksort quadratic
  let src := ((List.range M).map fun i => (key (V.getD i 0), i)).mergeSort (fun a b => a.1 ≤ b.1) |>.map (·.2) |>.toArray
  let st := benes src
  let lg := Nat.log2 M
  let mut bits := Array.replicate M 0
  let mut stages : Array (Bool × ℕ) := #[]
  for (sw, s) in st.zipIdx do
    let D := if s < lg then M >>> (s + 1) else 1 <<< (s - lg + 1)
    stages := stages.push (if D < n then (false, D) else (true, D / n))
    for i in sw do bits := bits.set! i (bits[i]! ||| 1 <<< s)
  return (bits, stages)

/-- The chunks of `2^d` lanes of the lanes `V`. -/
def chunksOf (d : ℕ) (V : Array ℕ) : List (List ℕ) :=
  (List.range ((V.size + 2 ^ d - 1) / 2 ^ d)).map fun c => (V.extract (c * 2 ^ d) ((c + 1) * 2 ^ d)).toList

/-- The largest segment of a join's table (`ColJoin.codeSeg`, `ColJoin.cellSeg`), in leaves: `2^4`
leaves of `16` offsets, `2^0` of `256` values. -/
def codeSegK : ℕ := 4
def cellSegK : ℕ := 0

/-- CODE's row of offset `o` of function `t`, its code word `y` (`ColJoin.codeRow`). -/
def codeRow (t o y : ℕ) : ℕ := y ||| (o + 1) % 2 ^ 20 ||| (t % 2 ^ 10) <<< 245

/-- VCELL's row of value `v` of function `t`, its cell `c` (`ColJoin.cellRow`). -/
def cellRow (t v c : ℕ) : ℕ := c % 2 ^ 16 ||| ((v + 1) % 2 ^ 20) <<< 17 ||| (t % 2 ^ 10) <<< 37

/-- **A chunk's joins** (`ColJoin{c}`), its lanes `cols` and the pack's functions' code words and
cells `fns` (by `t`): the VCELL blocks, the chunks' depth `d`, and for CODE and VCELL the
reader columns listed, the table chunks' segments, the number of chunks, the controls and the stages. -/
structure JoinData where
  vcs : List ℕ
  d : ℕ
  S : List ℕ
  codeSegs : List (List (ℕ × ℕ × ℕ))
  mc : ℕ
  codeCtl : List (List ℕ)
  codeSt : Array (Bool × ℕ)
  SV : List ℕ
  cellSegs : List (List (ℕ × ℕ × ℕ))
  mv : ℕ
  cellCtl : List (List ℕ)
  cellSt : Array (Bool × ℕ)

/-- The joins of a chunk of `N` lanes `cols`, lane `i` of function `ts[i]`: chunks of `2^d ≥ N` lanes,
the readers of the witness columns and operands some lane uses, the segments of the tables holding
the leaves they read, and the networks ordering them. -/
def joinData (cols : Array (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (ts : Array ℕ) (fns : Array (Array ℕ × Array ℕ)) :
    JoinData := Id.run do
  let N := cols.size
  -- at least `2^9` lanes, so that a chunk holds a table segment (`codeSegK`, `cellSegK`)
  let d := max 9 (Nat.log2 (2 * N - 1))
  let n := 2 ^ d
  let pad (xs : Array ℕ) : Array ℕ := xs ++ Array.replicate (n - xs.size) 0
  let pow2 (k : ℕ) : ℕ := 2 ^ Nat.log2 (2 * k - 1)
  -- the segments `(t, k, i)` holding the read leaves, `c = 2^e` lanes a leaf, of trees of `size t` lanes
  let segsOf (reads : Array (ℕ × ℕ)) (e kmax : ℕ) (size : ℕ → ℕ) : List (ℕ × ℕ × ℕ) := Id.run do
    let mut seen : Std.HashSet (ℕ × ℕ) := {}
    let mut out : Array (ℕ × ℕ × ℕ) := #[]
    for (t, x) in reads do
      let leaves := (size t + 2 ^ e - 1) / 2 ^ e
      let k := min kmax (Nat.log2 (2 * max 1 leaves - 1))
      let i := x / 2 ^ e / 2 ^ k * 2 ^ k
      if !seen.contains (t, i) then seen := seen.insert (t, i); out := out.push (t, k, i)
    return (out.toList.mergeSort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.2 ≤ b.2.2))
  -- the segments packed into chunks of `n` lanes
  let pack (segs : List (ℕ × ℕ × ℕ)) (e : ℕ) : List (List (ℕ × ℕ × ℕ)) := Id.run do
    let mut out : Array (List (ℕ × ℕ × ℕ)) := #[]
    let mut cur : Array (ℕ × ℕ × ℕ) := #[]
    let mut used := 0
    for s in segs do
      let L := 2 ^ e * 2 ^ s.2.1
      if used + L > n then out := out.push cur.toList; cur := #[]; used := 0
      cur := cur.push s; used := used + L
    unless cur.isEmpty do out := out.push cur.toList
    return out.toList
  -- a table chunk's lanes
  let lanesOf (segs : List (ℕ × ℕ × ℕ)) (e : ℕ) (row : ℕ → ℕ → ℕ) : Array ℕ :=
    pad (segs.foldl (fun acc (t, k, i) => acc ++ (Array.range (2 ^ e * 2 ^ k)).map fun j => row t (2 ^ e * i + j)) #[])
  -- CODE
  let W : Array (Array ℕ) := #[cols.map (·.2.1), cols.map (·.2.2.1), cols.map (·.2.2.2.1)]
  let S := (List.range 3).filter fun k => W[k]!.any (· != 0)
  let mut cr : Array (ℕ × ℕ) := #[]
  for (c, i) in cols.zipIdx do
    for k in [0:3] do
      let w := (c.2.2.2.2.1 >>> (20 * k)) % 2 ^ 20
      if w != 0 then cr := cr.push (ts[i]!, w - 1)
  let cT := pack (segsOf cr 4 codeSegK fun t => (fns.getD t default).1.size) 4
  let codeAt (t o : ℕ) : ℕ := codeRow t o ((fns.getD t default).1.getD o 0)
  let mc := pow2 (S.length + cT.length)
  let cv := (S.foldl (fun acc k => acc ++ pad W[k]!) #[]) ++ cT.foldl (fun acc segs => acc ++ lanesOf segs 4 codeAt) #[]
  let (cbits, cst) := memberNet d mc 244 (cv ++ Array.replicate (mc * n - cv.size) 0)
  -- VCELL
  let vcs := cols.map (·.2.2.2.2.2)
  let SV := (List.range 5).filter fun m => cols.any fun c => (c.2.2.2.2.2 >>> (47 * m + 17)) % 2 ^ 20 != 0
  let R := SV.map fun m => pad (cols.map fun c => (c.1 >>> (5 + 16 * m)) % 2 ^ 16 ||| (c.2.2.2.2.2 >>> (47 * m)) % 2 ^ 47)
  let mut vr : Array (ℕ × ℕ) := #[]
  for (c, i) in cols.zipIdx do
    for m in [0:5] do
      let u := (c.2.2.2.2.2 >>> (47 * m + 17)) % 2 ^ 20
      if u != 0 then vr := vr.push (ts[i]!, u - 1)
  let vT := pack (segsOf vr 8 cellSegK fun t => (fns.getD t default).2.size) 8
  let cellAt (t v : ℕ) : ℕ := cellRow t v ((fns.getD t default).2.getD v 0)
  let mv := pow2 (SV.length + vT.length)
  let vv := (R.foldl (· ++ ·) #[]) ++ vT.foldl (fun acc segs => acc ++ lanesOf segs 8 cellAt) #[]
  let (vbits, vst) := memberNet d mv 16 (vv ++ Array.replicate (mv * n - vv.size) 0)
  return ⟨vcs.toList, d, S, cT, mc, chunksOf d cbits, cst, SV, vT, mv, chunksOf d vbits, vst⟩

/-- The largest code range of a function's local check, a multiple of `Local.codeC`. -/
def localCode : ℕ := 16384

/-- The positions a body range of a function's local check aims at (a top-level statement is not cut). -/
def localBody : ℕ := 8000

/-- A large function's ranges: the code's (`Local.LCert.codeRange`: start, count, run) and the body's
top-level statements' (`Local.LCert.partOk`: first, count, position, end position, arms before), each
at most `codeMax` offsets or about `bodyMax` positions, and its body's positions; none for a small
function. -/
def localParts (cf : Core.Fn) (st : WS) (L : Lay) (codeMax bodyMax : ℕ) :
    Option (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ × ℕ)) := Id.run do
  let n := L.n
  let sizes := cf.body.map Local.size
  let total := sizes.foldl (· + ·) 0
  if n ≤ codeMax && total ≤ bodyMax then return none
  let arms (p : ℕ) : ℕ := (st.blocks.toList.drop 1).countP (·.sa < p)
  let runAt (a : ℕ) : ℕ := ((L.runs.toList.zipIdx.filter fun (r, _) => r.1 ≤ a).getLast?.map (·.2)).getD 0
  let codes := (List.range ((n + codeMax - 1) / codeMax)).map fun k =>
    (k * codeMax, min codeMax (n - k * codeMax), runAt (k * codeMax))
  let mut parts : Array (ℕ × ℕ × ℕ × ℕ × ℕ) := #[]
  let mut a := 0
  let mut p := 0
  let mut k := 0
  let mut q := 0
  for sz in sizes do
    if k > 0 && q + sz > bodyMax && 4 * q ≥ bodyMax then
      parts := parts.push (a, k, p, p + q, arms p)
      a := a + k
      p := p + q
      k := 0
      q := 0
    k := k + 1
    q := q + sz
  parts := parts.push (a, k, p, p + q, arms p)
  return some (total, codes, parts.toList)

end GuestCert.LayoutGen

namespace GuestCert

/-! ## The facts and the certificates -/

/-- A trie literal: key `0` at the root, `2m+1` at key `m` of the left child, `2m+2` of the
right one. -/
inductive T where
  | nil
  | node (v : Option String) (l r : T)

def T.ins : T → ℕ → String → T
  | .nil, 0, v => .node (some v) .nil .nil
  | .node _ l r, 0, v => .node (some v) l r
  | t, n + 1, v =>
    let (o, l, r) := match t with
      | .nil => (none, T.nil, T.nil)
      | .node o l r => (o, l, r)
    if n % 2 == 0 then .node o (l.ins (n / 2) v) r else .node o l (r.ins (n / 2) v)

def T.text : T → String
  | .nil => ".nil"
  | .node v l r =>
    let v := match v with
      | some s => s!"(some {s})"
      | none => "none"
    s!"(.node {v} {l.text} {r.text})"

/-- A tree literal one node a line: Lean's `.ilean` positions cost the length of their line, so a
literal on one long line builds slowly. -/
def nodeLines (s : String) : String := s.replace " (.node" "\n  (.node"

def trieLit (kvs : List (ℕ × String)) : String :=
  nodeLines (kvs.foldl (fun t (k, v) => t.ins k v) T.nil).text

def symText : Sym → String
  | .zero => ".zero"
  | .gp e => s!"(.gp {e})"
  | .fpg e => s!"(.fpg {e})"

/-- A balanced search tree of the pairs, as a `PowTree` literal. -/
partial def powTreeText (ps : Array (ℕ × ℕ)) : String :=
  if ps.isEmpty then ".leaf"
  else
    let m := ps.size / 2
    let (k, e) := ps[m]!
    s!"(.node {k} {e} {powTreeText (ps.extract 0 m)} {powTreeText (ps.extract (m + 1) ps.size)})"

/-- What the program's tables give the generator. -/
structure Tables where
  pows : Std.HashMap ℕ ℕ
  jt : Std.HashMap ℕ ℕ
  regions : Std.HashMap ℕ ℕ
  self : Std.HashMap ℕ ℕ

def tables (fns : List CompiledFunction) : Tables :=
  let f0 := fns.head!
  let jt := jumpTable f0
  let jtEnd := (jt.fold (fun m s _ => max m s) 0) + 1
  let pows := (fns.flatMap setPows).foldl (fun m (k, e) => m.insert k e) {}
  ⟨pows, jt, tableRegions fns jtEnd, selfCells fns⟩

/-- The executor's facts of a function. -/
def factsOf (T : Tables) (f : CompiledFunction) (main : Bool) : GFacts := Id.run do
  let c := f.code.toArray
  let n := c.size
  let env := match T.self.get? f.entryPc with
    | some o => [(o, Sym.fpg 0)]
    | none => []
  let mut arms : Std.HashMap ℕ (List ℕ) := {}
  for i in [1:n] do
    match c[i - 1]!, c[i]! with
    | .deref _ t o3 .cell, .jump _ od _ =>
      if o3 == od then
        let size := (T.regions.get? t).getD 0
        let tg := (List.range size).map fun s => (T.jt.get? (t + s)).getD 0
        if tg.all fun x => f.entryPc < x && x < f.entryPc + n then
          arms := arms.insert i (tg.map (· - f.entryPc))

    | _, _ => pure ()
  return ⟨T.pows, env, main, arms⟩

/-- The callees of a core function, by index. -/
partial def calleesOf : List Core.Stmt → List FnId
  | [] => []
  | s :: ss => (match s with
    | .call f _ _ => [f]
    | .callIf _ f _ => [f]
    | .dispatch _ fs _ _ => fs
    | .ite _ z n => calleesOf z ++ calleesOf n
    | .match_ _ arms => arms.flatMap calleesOf
    | _ => []) ++ calleesOf ss

/-- The memory bounds a function's top-level calls need of their arguments, `(statement, value,
offset, n)`: obligations its proof takes from the statements before the call. -/
def knownOf (body : List Core.Stmt) (memOf : FnId → List (ℕ × ℕ × ℕ)) :
    List (ℕ × ℕ × ℕ × ℕ) :=
  body.zipIdx.flatMap fun
    | (.call g args _, i) => (memOf g).filterMap fun (o, c, n) =>
        (args[o - 2]?).map fun v => (i, v.idx, c, n)
    | _ => []

/-- The function whose windows take a memory bound from an obligation (`Sound`'s, by name), as
`main` does: both are cut in the coarse windows. -/
def vsName : String := "verify_sub"

/-- `opening_queries__L{base}_L{folds}_L{leaf_cells}_L{path_depth}_L{mu}_L{vanish}_L{n_hs}_L{hs_bits}_L{final}`'s
`(base, path_depth)` (`opening_queries`, `guests/lean_ethereum.py`). -/
def oqParams (name : String) : Option (ℕ × ℕ) :=
  if name.startsWith "opening_queries__L" then
    match (((name.drop 18).toString).splitOn "_L").map String.toNat? with
    | [some base, some _, some _, some pd, some _, some _, some _, some _, some _] => some (base, pd)
    | _ => none
  else none

/-- `level_queries__L{n_queries}_L{base}_L{folds}_L{leaf_cells}_L{depth}_L{cap_depth}_L{mu}_L{n_hs}_L{hs_bits}_L{final}`'s
`(n_queries, base, depth, cap_depth)`. -/
def lqParams (name : String) : Option (ℕ × ℕ × ℕ × ℕ) :=
  if name.startsWith "level_queries__L" then
    match (((name.drop 16).toString).splitOn "_L").map String.toNat? with
    | [some q, some base, some _, some _, some d, some cd, some _, some _, some _, some _] => some (q, base, d, cd)
    | _ => none
  else none

/-- The loops a function's body calls at its top level (`callIf`). -/
def loopsOf (body : List Core.Stmt) : List String :=
  body.filterMap fun
    | .callIf _ g _ => if (fnName g).startsWith "__loop" then some (fnName g) else none
    | _ => none

/-- The tagged tuples of frame cells each function assumes in the semantic relations
(`Glob.sem`, `WalkTags.lean`): the exponent table (tag `0`) at `verify_sub`'s argument 4 and at
`__loop4_main`'s argument 14, which passes it on; the windows of `opening_queries`' inline walk,
keyed by its path depth `pd` (`oqTag`): deeper, on its window pointers and iteration count
(arguments 6 and 7, `WinWalkP` from `1`), at level 0 on those and `odd_g` (argument 8,
`OqStartP` for both `odd`'s, and `tagOdd` on `odd_g`), and at its loop's `[t, x, N]` (arguments 3,
0, 1: `WinWalkP`, `WinWalk2P` at level 0), with `x ≠ N` (`Check.tagNe`); `level_queries`' window
pointers (argument 5, `lqTag`), which it hands `opening_queries` with its iteration count and
`odd_g`; the window table `tabs` of `open_stacked` (argument 10, `tagTabs`) and of
`level_positions` (argument 8), whose decodes and grinds read it. -/
def semTab (P : List Core.Fn) : Std.HashMap String (List (ℕ × List ℕ)) := Id.run do
  let mut m : Std.HashMap String (List (ℕ × List ℕ)) := {}
  m := m.insert "verify_sub" [(0, [6])]
  m := m.insert "__loop4_main" [(0, [16])]
  for cf in P do
    let name := fnName cf.id
    if let some (base, pd) := oqParams name then
      m := m.insert name (if base == 1 then
          [(oqTag 3 0 pd, [8, 9, 10]), (oqTag 3 1 pd, [8, 9, 10]), (tagOdd, [10])]
        else [(oqTag 2 0 pd, [8, 9])])
      for g in loopsOf cf.body do
        m := m.insert g [(oqTag (if base == 1 then 1 else 0) 0 pd, [5, 2, 3]), (Check.tagNe, [2, 3])]
    -- `open_stacked`'s window table `tabs` (argument 10, cell 12), which its grinds read and its
    -- rate dispatch hands `level_positions` (argument 8, cell 10, its decodes'): `verify_sub` hands
    -- it on at its dispatch
    if name.startsWith "open_stacked__L" then
      m := m.insert name [(tagTabs, [12])]
    if name.startsWith "level_positions__L" then
      m := m.insert name [(tagTabs, [10])]
    if let some (q, base, d, cd) := lqParams name then
      let (n, odd) := if base == 1 then (q / 2, q % 2) else (q, 0)
      m := m.insert name [(lqTag n odd base d cd, [7])]
  return m

/-- The semantic tuples a function learns from a top-level call, `(statement after it, value)`:
the table `exponent_tables` returns. -/
def semsOf (body : List Core.Stmt) : List (ℕ × ℕ) :=
  body.zipIdx.filterMap fun
    | (.call g [] [q], i) => if fnName g == "exponent_tables" then some (i + 1, q.idx) else none
    | _ => none

/-- The statement after the first top-level atom naming value `v` first, its definition (`0` for a
parameter). -/
def defAfter (body : List Core.Stmt) (v : ℕ) : ℕ :=
  (body.findIdx? fun
    | .atom a => (Check.atomVals a).head? == some (Core.V.n v)
    | _ => false).map (· + 1) |>.getD 0

/-- The obligations a function's top-level calls and dispatches carry: the callee's walk tuples
(tags `≥ 2`) on the arguments' values, `(statement of the call, statement after its arguments'
definitions, the tagged tuples of values)`; a cut before the call takes them from the statements
before it. A dispatch whose targets share their tuples carries them as a call does; at any other
dispatch, arm `e`'s tuples on the arguments' values and the selector's, conditional on that arm
(`Check.selTag`), after the previous dispatch (whose arm on the same rate wrote what they say) and
after the earliest definition of a value in each argument's cell (`cell`, write-once), the cut no
later than just after the last call before the dispatch (so the window before ends at that call's
return, which the completeness walk joins). -/
def callObligations (semMap : Std.HashMap String (List (ℕ × List ℕ))) (body : List Core.Stmt)
    (cell : ℕ → ℕ := id) : Except String (List (ℕ × ℕ × List (ℕ × List ℕ))) := do
  -- the top-level constants of one limb: an argument that is one takes a conditional tag
  -- (`Check.impTag`), since the compiler sets it in the call's own setup
  let consts : Std.HashMap ℕ ℕ := body.foldl (fun m s => match s with
    | .atom (.const d x) => match limbsOfE x with
      | (k0, 0) => m.insert d.idx k0
      | _ => m
    | _ => m) {}
  -- the statement after the earliest definition of a value in each cell
  let cellDef : Std.HashMap ℕ ℕ := body.zipIdx.foldl (fun m (s, i) => match s with
    | .atom a => match (Check.atomVals a).head? with
      | some v => if m.contains (cell v.idx) then m else m.insert (cell v.idx) (i + 1)
      | none => m
    | _ => m) {}
  let mut out : Array (ℕ × ℕ × List (ℕ × List ℕ)) := #[]
  let mut prevDispatch := 0
  let mut lastCall := 0
  for (s, i) in body.zipIdx do
    let shared := match s with
      | .dispatch _ (g :: fs) _ _ => fs.all fun f => semMap.getD (fnName f) [] == semMap.getD (fnName g) []
      | _ => false
    if shared then
      prevDispatch := i + 1
      lastCall := i + 1
    if let .dispatch x fs args _ := s then
      if !shared then
        let mut tu : List (ℕ × List ℕ) := []
        let mut lo := prevDispatch
        for (g, e) in fs.zipIdx do
          for (t, os) in (semMap.getD (fnName g) []).filter (·.1 ≥ 2) do
            let vs := os.map fun o => (args.getD (o - 2) (.n 0)).idx
            if vs.any consts.contains then throw s!"statement {i}: a dispatch's tuple with a constant"
            tu := tu ++ [(Check.selTag t e, vs ++ [x.idx])]
            lo := vs.foldl (fun acc v => max acc ((cellDef.get? (cell v)).getD (defAfter body v))) lo
        unless tu.isEmpty do
          out := out.push (if lastCall ≥ max lo prevDispatch then lastCall else i, lo, tu)
        prevDispatch := i + 1
        lastCall := i + 1
        continue
    if let .call .. := s then lastCall := i + 1
    let some (g, args) := (match s with
      | .call g args _ => some (g, args)
      | .callIf _ g args => some (g, args)
      | .dispatch _ (g :: _) args _ => some (g, args)
      | _ => none) | continue
    if let .dispatch _ fs _ _ := s then
      if fs.any (fun f => semMap.getD (fnName f) [] != semMap.getD (fnName g) []) then
        throw s!"statement {i}: a dispatch's targets with different tuples"
    let tus := (semMap.getD (fnName g) []).filter (·.1 ≥ 2)
    if tus.isEmpty then continue
    let mut tu : List (ℕ × List ℕ) := []
    let mut lo := 0
    for (t, os) in tus do
      let vs := os.map fun o => (args.getD (o - 2) (.n 0)).idx
      let cs := vs.zipIdx.filter fun (v, _) => consts.contains v
      match cs with
      | [] => tu := tu ++ [(t, vs)]
      | [(v, k)] => tu := tu ++ [(Check.impTag t k (consts.getD v 0), vs)]
      | [(vn, 1), (vu, 2)] =>
        -- a level-0 `opening_queries`' `OqStartP` for `odd` on `[t, N, odd_g]`, both constants
        -- (`level_queries`): conditional on `N` for the `odd` that `odd_g` is, else on `odd_g`, where it
        -- holds vacuously
        unless 2 ≤ t && t < 2 ^ 21 && walkKind t == 3 do
          throw s!"statement {i}: a call's tuple with two constants"
        if consts.getD vu 0 == (if walkOdd t == 1 then 2 else 1) then
          tu := tu ++ [(Check.impTag t 1 (consts.getD vn 0), vs)]
        else tu := tu ++ [(Check.impTag t 2 (consts.getD vu 0), vs)]
      | _ => throw s!"statement {i}: a call's tuple with two constants"
      lo := vs.foldl (fun acc v => if consts.contains v then acc else max acc (defAfter body v)) lo
    out := out.push (i, lo, tu)
  return out.toList

/-- A statement and the statements of its nested blocks (an inlined walk's `match`es sit in a branch). -/
partial def flatStmt : Core.Stmt → List Core.Stmt
  | s@(.ite _ z n) => s :: (z.flatMap flatStmt ++ n.flatMap flatStmt)
  | s@(.match_ _ arms) => s :: arms.flatMap (·.flatMap flatStmt)
  | s => [s]

/-- The windows a walk function's `match`es (nested ones included) dispatch on, a load `L[w·g^i]` each: per
pointer `w`, `(statement of its first such match, statement after `w`'s definition, the triples
(w, i, arms))`; a cut before the first match takes them as bounds on memory read
(`Cut.knownIf`). A pointer only a nested statement defines, `w = L[w0·g^c]` (`opening_queries`'
odd first query, under its branch on `odd_g`), is not defined where the cut is: its windows are
bounds read twice through `w0`, `(w0, memTwice c i, arms)`. -/
def winObligations (body : List Core.Stmt) :
    List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := Id.run do
  let flat := body.flatMap flatStmt
  let loads : Std.HashMap ℕ (ℕ × ℕ) := flat.foldl (fun m s => match s with
    | .atom (.load d w off) => if m.contains d.idx then m else m.insert d.idx (w.idx, off)
    | _ => m) {}
  let defines (v : ℕ) : Core.Stmt → Bool
    | .atom a => (Check.atomVals a).head? == some (Core.V.n v)
    | _ => false
  let nestedDef (v : ℕ) : Bool := !body.any (defines v) && flat.any (defines v)
  let mut out : Array (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := #[]
  for (s, i) in body.zipIdx do
    for t in flatStmt s do
      let sel : Option (Core.V × ℕ) := match t with
        | .match_ v arms => some (v, arms.length)
        | _ => none
      if let some (v, n) := sel then
        if let some (w, off) := loads.get? v.idx then
          let (w, off) := match (if nestedDef w then loads.get? w else none) with
            | some (w0, c) => (w0, Check.memTwice c off)
            | none => (w, off)
          match out.findIdx? (fun o => o.2.2.any (·.1 == w)) with
          | some k => out := out.modify k fun (a, b, l) => (a, b, l ++ [(w, off, n)])
          | none => out := out.push (i, defAfter body w, [(w, off, n)])
  return out.toList

/-- The bounds of the functions whose table jumps are bounded outside them (the guest's design,
`Guest/`): before, after, and on memory (`(cell, offset, n)`, one word each), and the
memory bounds they take from named obligations. `verify_tables` dispatches on `g_bus_mu`
(argument 9) and on `dims_g[g^0]` (argument 10, cell 12: `kb[1]`, an unadjusted `kappa_g`,
`lean_ethereum.py`; the logs `t ≥ 1` it range checks itself),
`log2_ceil_in_the_exponent`'s returned power (cell 4); `claim_list_tail`, `claim_list_chain` and
`child_claim_list_any`/`child_claim_list_mono` on `list_split`'s `rest` (its cell 5, below
`CLAIM_GROUP = 17`; their arguments 2, 4 and 6);
`check_opening_terminal` on `kb[i] = kappa_base[g^i]` (argument 8, cell 10) and on `kb[0]·g^19`,
`kb[7]·g^6`, which `verify_sub` knows from an obligation: `kb[0] = g^0`, `kb[1..6] < g^31`,
`kb[7] < g^25` (`lean_ethereum.py`); `gkr_layers` on `rem_g` (argument 4, cell 6, below the four
arms of its dispatch), which `verify_bus_gkr` reads from its table `four_rem` (`Check.tabRead`). -/
def bounds (name : String) :
    List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) :=
  if name == "list_split" then ([], [(5, 17)], [], [])
  else if name == "child_claim_list_any" || name == "child_claim_list_mono" then ([(8, 17)], [], [], [])
  else if name == "claim_list_tail" then ([(4, 17)], [], [], [])
  else if name == "claim_list_chain" then ([(6, 17)], [], [], [])
  else if name == "verify_tables" then ([(11, 34)], [], [(12, 0, 34)], [])
  else if name == "log2_ceil_in_the_exponent__L0_L34" ||
    name == "log2_ceil_in_the_exponent__L15_L34" then
    ([], [(4, 34)], [], [])
  else if name.startsWith "open_stacked__L" then ([(2, 4)], [], [], [])
  else if name.startsWith "gkr_layers__L" then ([(6, 4)], [], [], [])
  else if name == "check_opening_terminal" then
    ([], [], [(10, 0, 1)] ++ (List.range 6).map (fun i => (10, i + 1, 31)) ++ [(10, 7, 25)], [])
  else ([], [], [], [])

/-- The selectors `1 + b·(1 + g)` (`b·b = b`, so `g^0` or `g^1`) a function dispatches on in
windows after the one computing them: each window hands on their bound `2`. None at `1a379148`
(`verify_keccak`'s `rem_g`, is passed on, not dispatched on). -/
def selsHeld (_name : String) : List ℕ := []

/-! ## Windows -/

/-- The cells an atom is filed under (`Check.keys`). -/
def keysG : Exec.Atom → List ℕ
  | .instr _ (.xor _ _ c) => [c]
  | .instr _ (.mul _ _ c) => [c]
  | .instr _ (.set o _ _) => [o]
  | .instr _ (.deref _ _ o3 .cell) => [o3]
  | .instr _ (.deref o1 _ _ .fp) => [o1]
  | .instr _ (.keccak _ _ _ _ _ _ _ out _ _ _) => [out]
  | .jump _ od _ => [od]
  | .copy d s => [d, s]
  | .eq a b => [a, b]
  | .range x _ _ => [x]
  | _ => []

/-- The cells whose facts a handed-on fact may need (`Check.addrOkC`: the factors of a frame
address and the pointer of a bounce; `Check.neAt`: the summands of a guard). -/
def needsG : Exec.Atom → List ℕ
  | .instr _ (.mul x y _) => [x, y]
  | .instr _ (.xor x y _) => [x, y]
  | .instr _ (.deref h _ _ .cell) => [h]
  | _ => []

def modeText : LeanVM.Semantics.DerefMode → String
  | .cell => ".cell"
  | .fp => ".fp"
  | .pc => ".pc"

def instrText : OffsetInstruction → String
  | .xor a b c => s!"(.xor {a} {b} {c})"
  | .mul a b c => s!"(.mul {a} {b} {c})"
  | .set o k0 k1 => s!"(.set {o} {k0} {k1})"
  | .deref a b c m => s!"(.deref {a} {b} {c} {modeText m})"
  | .jump a b c => s!"(.jump {a} {b} {c})"
  | .keccak a b c d t b8 cp o i j n =>
    let n := match n with | .one => "one" | .two => "two" | .all => "all"
    s!"(.keccak {a} {b} {c} {d} {t} {b8} {cp} {o} {i} {j} .{n})"

def atomText : Exec.Atom → String
  | .instr pc i => s!"(.instr {pc} {instrText i})"
  | .jump a b c => s!"(.jump {a} {b} {c})"
  | .copy a b => s!"(.copy {a} {b})"
  | .eq a b => s!"(.eq {a} {b})"
  | .nz x => s!"(.nz {x})"
  | .ne a b => s!"(.ne {a} {b})"
  | .bool x => s!"(.bool {x})"
  | .range x y k => s!"(.range {x} {y} {k})"
  | .powPair x y z => s!"(.powPair {x} {y} {z})"

/-- A window's start after the first, as `Check.Cut`, with the previous window's end `b`. -/
structure CutG where
  J : ℕ
  env : List (ℕ × Sym)
  start : ℕ
  facts : List (ℕ × Exec.Atom)
  bnd : List (ℕ × ℕ)
  known : List (ℕ × ℕ × ℕ)
  knownIf : List (ℕ × ℕ × ℕ)
  sems : List (ℕ × List ℕ)
  b : ℕ
  /-- Entered (a chained `match`'s window): the selector cell and the arms (`Check.Cert.entered`). -/
  sel : ℕ := 0
  succ : List ℕ := []

/-- The values of its own a group of arms of a split window names at most: a window of one
`match` naming more is split by arms. A group's kernel check grows with its values, and its fixed
part (arm `0`, the start, the cells) with the groups' number. -/
def groupVals : ℕ := 3072

/-- The most arms per group. -/
def maxGroup : ℕ := 32

/-- A `match` of more arms is a window of its own (and split if it names more than `groupVals`
values). -/
def bigArms : ℕ := 64

/-- The arms per group of a split `match` whose arms name `vals` values of their own, `n` arms:
the largest power of two, at most `maxG`, whose arms name at most `gv` values on average. -/
def armGroup (maxG gv vals n : ℕ) : ℕ :=
  let per := max 1 (vals / max 1 n)
  let rec grow (g : ℕ) : ℕ → ℕ
    | 0 => g
    | fuel + 1 => if 2 * g ≤ maxG && 2 * g * per ≤ gv then grow (2 * g) fuel else g
  grow 1 maxG

/-- The instructions a window runs over at most, when a function is cut for its size; `coarse`,
the larger windows for a function whose sharing check needs them. -/
def maxWin (coarse : Bool) (name : String) : ℕ :=
  if coarse then (if name == "verify_sig_lean_sphincs" then 600 else 1000)
  else if name == "verify_sig_lean_sphincs" then 150
  -- the windows of many hashes' facts, smaller to keep a module's kernel check small
  else if name == "verify_merkle_cap__L8" then 200
  else 600

/-- Where a window can start at a mark: its offset `J` and the previous window's end `b` (`J + 1`
at a segment's start the walk enters, `J` when the walk reaches `J` by the end of its segment),
with the facts passed there after the mark's (the returned words read back). -/
def cutAtMark (segMap : Std.HashMap ℕ GSeg) (entry : ℕ)
    (m : ℕ × Pos × ℕ × Option (ℕ × ℕ × ℕ)) : Option (ℕ × ℕ × Array Exec.Atom) := do
  let (_, p, _, loads) := m
  let s ← segMap.get? p.1
  let mut i := p.2
  let mut fs : Array Exec.Atom := #[]
  if let some (q, o, n) := loads then
    let mut need := n
    while need > 0 do
      match s.items[i]? with
      | some (.ins a) | some (.fact a) =>
        fs := fs.push a
        i := i + 1
        match a with
        | .instr _ (.deref q' o' _ .cell) => if q' == q && o ≤ o' && o' < o + n then need := need - 1
        | _ => pure ()
      | _ => none
  if i == 0 && loads.isNone then return (p.1, p.1 + 1, fs)
  let mut j := i
  repeat
    match s.items[j]? with
    | some (.ins (.instr pc _)) => return (pc - entry, pc - entry, fs)
    | some (.fact a) | some (.ins a) => fs := fs.push a; j := j + 1
    | some (.branch ..) => none
    | none => break
  match s.exit.kind with
  | .next t => if s.exit.succ == [t] then return (t, t, fs) else none
  | _ => none

/-- What later statements look up beyond the facts they find: the cells of frame addresses,
selectors and bounded call arguments, the arguments and guard of a call to a function with walk
obligations (`walk`: `Check.neAt`, a conditional tag's constant), and the constants' cells and
limbs. -/
partial def laterNeeds (walk : FnId → Bool) (cellOf : Core.V → ℕ) :
    List Core.Stmt → List ℕ × List (ℕ × ℕ × ℕ)
  | [] => ([], [])
  | s :: ss =>
    let preCells (g : FnId) (args : List Core.V) : List ℕ :=
      (bounds (fnName g)).1.filterMap fun (o, _) => (args[o - 2]?).map cellOf
    let (a, b) := laterNeeds walk cellOf ss
    let (a', b') : List ℕ × List (ℕ × ℕ × ℕ) := match s with
      | .atom (.frameAddr q _) => ([cellOf q], [])
      | .atom (.const v x) => let (k0, k1) := limbsOfE x; ([], [(cellOf v, k0, k1)])
      | .match_ x arms => arms.foldl (fun (a, b) arm => let (a2, b2) := laterNeeds walk cellOf arm; (a ++ a2, b ++ b2))
          ([cellOf x], [])
      | .ite _ z n => let (a1, b1) := laterNeeds walk cellOf z; let (a2, b2) := laterNeeds walk cellOf n; (a1 ++ a2, b1 ++ b2)
      | .dispatch x fs args _ =>
          (cellOf x :: (if fs.any walk then args.map cellOf else []) ++ fs.flatMap (preCells · args), [])
      | .call g args _ => ((if walk g then args.map cellOf else []) ++ preCells g args, [])
      | .callIf c g args =>
          ((if walk g then cellOf c :: args.map cellOf else []) ++ preCells g args, [])
      | _ => ([], [])
    (a' ++ a, b' ++ b)

/-- The windows of a function: a cut before each statement in `forced`, `(statement, earliest
statement, memory bounds, bounds on memory read, semantic tuples it starts knowing)`, at the last
statement a window can start at between the two, and, in a function longer than `maxWin` and a half (`coarse`:
three times `maxWin`), wherever the next window would grow past it. -/
def planCuts (coarse : Bool) (F : GFacts) (f : CompiledFunction) (cf : Core.Fn) (locs : List ℕ)
    (marks : Array (ℕ × Pos × ℕ × Option (ℕ × ℕ × ℕ))) (spine : Array Exec.Atom)
    (uses : Array (ℕ × ℕ)) (segMap : Std.HashMap ℕ GSeg)
    (pre : List (ℕ × ℕ)) (walk : FnId → Bool)
    (forced0 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (ℕ × List ℕ)))
    (entered : Array (ℕ × List ℕ)) :
    Except String (List CutG) := do
  let locA := locs.toArray
  let cellOf (v : Core.V) : ℕ := locA.getD v.idx 0
  -- the first `SET` of each top-level constant's cell and limbs: a window ends after it
  let setAt := f.code.zipIdx.foldl (fun (m : Std.HashMap (ℕ × ℕ × ℕ) ℕ) (ins, i) =>
    match ins with
    | .set o k0 k1 => if m.contains (o, k0, k1) then m else m.insert (o, k0, k1) i
    | _ => m) {}
  let constAt : Array ℕ := (cf.body.toArray.map fun
    | .atom (.const v x) => let (k0, k1) := limbsOfE x; (setAt.get? (cellOf v, k0, k1)).getD f.instructionCount
    | _ => 0)
  let constMax : Array ℕ := constAt.foldl (fun acc o => acc.push (max o (acc.back?.getD 0))) #[0]
  let cands0 := marks.filterMap fun m => (cutAtMark segMap f.entryPc m).bind fun c =>
    if constMax.getD m.1 0 < c.1 then some (m.1, c) else none
  -- a top-level copy into another cell runs where the compiler put its `MUL d = x·1`, which can
  -- follow later statements' code: a window ends after it
  let code := f.code.toArray
  let startOf : Std.HashMap ℕ ℕ := cands0.foldl (fun m (t, c) => m.insert t c.1) {}
  let copyAt : Array ℕ := (cf.body.toArray.zipIdx.map fun
    | (.atom (.copy d x), t) =>
      let (cd, cx) := (cellOf d, cellOf x)
      if cd == cx then 0 else
        let lo := (startOf.get? t).getD 0
        ((List.range (code.size - lo)).find? fun i => match code[lo + i]! with
          | .mul a b c => c == cd && (a == cx || b == cx)
          | _ => false).map (lo + · + 1) |>.getD 0
    | _ => 0)
  let copyMax : Array ℕ := copyAt.foldl (fun acc o => acc.push (max o (acc.back?.getD 0))) #[0]
  let cands := cands0.filter fun (t, c) => copyMax.getD t 0 ≤ c.1
  let mut forced : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (ℕ × List ℕ)) := []
  -- a forced cut avoids the start right after a call's returns (the window before would end
  -- before reading them back)
  let afterRets (k : ℕ) : Bool := k > 0 && match cf.body[k - 1]? with
    | some (.call _ _ (_ :: _)) | some (.dispatch _ _ _ (_ :: _)) => true
    | _ => false
  for (i, lo, kn, ki, sm) in forced0 do
    let inRange := cands.filter fun c => lo ≤ c.1 && c.1 ≤ i
    match ((inRange.filter fun c => c.1 == lo || !afterRets c.1).back?).orElse fun _ => inRange.back? with
    | some c => forced := forced ++ [(c.1, kn, ki, sm)]
    | none => throw s!"{f.name}: no window can start at statements {lo}..{i} (near: {(cands.filter fun c => c.1 + 40 ≥ lo && c.1 ≤ i + 40).toList.map (·.1)}, marks {(marks.filter fun m => m.1 + 40 ≥ lo && m.1 ≤ i + 40).toList.map (·.1)})"
  let mw := maxWin coarse f.name
  let big := if coarse then f.instructionCount > 3 * mw else f.instructionCount > mw + mw / 2
  let mut a := 0
  let mut env : List (ℕ × Sym) := F.env
  let mut known : List (ℕ × ℕ × ℕ) := []
  let mut knownIf : List (ℕ × ℕ × ℕ) := []
  let mut sems : List (ℕ × List ℕ) := []
  let mut out : Array CutG := #[]
  -- what the previous window starts with and the facts it passes: a window hands on only those
  let mut prevN := 0
  let mut prevHanded : Std.HashSet String := {}
  for k in [0:cands.size] do
    let (idx, J, b, extra) := cands[k]!
    let force : Option (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (ℕ × List ℕ)) :=
      match forced.filter (·.1 == idx) with
      | [] => none
      | fs => some (idx, fs.flatMap (·.2.1), fs.flatMap (·.2.2.1), fs.flatMap (·.2.2.2))
    let nextJ := if k + 1 < cands.size then cands[k + 1]!.2.1 else f.instructionCount
    -- a `match` of many arms is a window of its own, which `Check.checkWinS` splits by arms
    let isBig (i : ℕ) : Bool := match cf.body[i]? with
      | some (.match_ _ arms) => arms.length > bigArms
      | _ => false
    let bigCut := isBig idx || (idx > 0 && isBig (idx - 1))
    unless force.isSome || bigCut || (big && nextJ - a > mw && J ≥ a + mw / 4 && f.instructionCount - J > mw / 4) do continue
    if J ≤ a then
      if bigCut && force.isNone then continue
      throw s!"{f.name}: cut {idx} at {J} not after {a}"
    if let some (_, kn, ki, sm) := force then
      known := known ++ kn
      knownIf := knownIf ++ ki
      sems := sems ++ sm
    let segs := execG F f a b (env.foldl (fun m (o, s) => m.insert o s) {})
    let env' ← match segs.find? (fun s => s.start == J) with
      | some s => if b == J + 1 then pure s.env else throw s!"{f.name}: cut {idx}"
      | none => match segs.find? (fun s => s.exit.kind == .next J) with
        | some s => pure s.exit.env
        | none => throw s!"{f.name}: no exit to {J}"
    let n := ((marks.find? (·.1 == idx)).map (·.2.2.1)).getD 0
    -- the passed facts later statements found, and those under the cells of later frame
    -- addresses and selectors
    let later := cf.body.drop idx
    let (selL, consts) := laterNeeds walk cellOf later
    let sel : Std.HashSet ℕ := selL.foldl (·.insert ·) {}
    let constSet : Std.HashSet (ℕ × ℕ × ℕ) := consts.foldl (·.insert ·) {}
    let isConst : Exec.Atom → Bool
      | .instr _ (.set o k0 k1) => constSet.contains (o, k0, k1)
      | _ => false
    let used : Std.HashSet ℕ := uses.foldl (fun h (t, k) => if t ≥ idx && k < n + extra.size then h.insert k else h) {}
    let fs := spine.extract 0 n ++ extra
    let avail (a : Exec.Atom) (k : ℕ) : Bool := k ≥ prevN || prevHanded.contains (atomText a)
    let direct := fs.zipIdx.filter fun (a, k) =>
      avail a k && (used.contains k || isConst a || (keysG a).any sel.contains)
    let need : Std.HashSet ℕ := direct.foldl (fun h (a, _) => (needsG a).foldl (·.insert ·) h) {}
    -- a frame address is stepped from another (`Check.fpgChain`): the products under the cells of
    -- later frame addresses, and theirs, down to a bounce or a constant
    let mut chain : Std.HashSet ℕ := sel
    for _ in [0:Check.fpgDepth + 2] do
      chain := fs.foldl (fun h a => if (keysG a).any chain.contains then (needsG a).foldl (·.insert ·) h
        else h) chain
    let need := chain.fold (·.insert ·) need
    let hand := direct ++ fs.zipIdx.filter fun (a, k) => avail a k && (keysG a).any need.contains
    let (handed, seen) := (hand.toList.flatMap fun (a, _) => (keysG a).map (·, a)).foldl
      (fun (acc, seen) (k, a) => let key := s!"{k}{atomText a}"
        if seen.contains key then (acc, seen) else (acc.push (k, a), seen.insert key))
      ((#[] : Array (ℕ × Exec.Atom)), ({} : Std.HashSet String))
    let _ := seen
    let handed := handed.toList
    prevN := n + extra.size
    prevHanded := handed.foldl (fun h (_, a) => h.insert (atomText a)) {}
    let envL := (env'.toList.mergeSort (·.1 ≤ ·.1))
    -- the selectors bounded by booleanity before the cut, handed on as bounds
    let held := (selsHeld f.name).filterMap fun v =>
      (cf.body.findIdx? fun
        | .atom a => (Check.atomVals a).head? == some (Core.V.n v)
        | _ => false).bind fun d => if d < idx then some (cellOf (.n v), 2) else none
    -- the bounds earlier top-level calls return (`bounds`' after), handed on as bounds
    let posts := (cf.body.take idx).flatMap fun
      | .call g args rets => ((bounds (fnName g)).2.1).filterMap fun (o, n) =>
          ((args ++ rets)[o - 2]?).map fun v => (cellOf v, n)
      | _ => []
    -- a chained `match` is entered at its arms, the selector's cell its scrutinee's
    let (selC, succ) := match entered.find? (·.1 == idx), cf.body[idx]? with
      | some (_, succ), some (.match_ v _) => (cellOf v, succ)
      | _, _ => (0, [])
    out := out.push ⟨J, envL, idx, handed, (pre ++ held ++ posts).eraseDups, known, knownIf, sems, b,
      selC, succ⟩
    a := J
    env := envL
  return out.toList

/-- The largest frame cell an instruction names. -/
def offTop : OffsetInstruction → ℕ
  | .xor a b c | .mul a b c | .jump a b c => max a (max b c)
  | .set o _ _ => o
  | .deref o1 _ o3 _ => max o1 o3
  | .keccak m0 m1 m2 m3 tail b8 cap out _ _ oC =>
    max ((keccakIns m0 m1 m2 m3 tail b8 cap).foldl max 0) (out + oC.cellCount - 1)

structure CertOut where
  name : String
  text : String

def listText (l : List String) : String := "[" ++ ", ".intercalate l ++ "]"

/-- `listText` an element per line, each after `ind`, for a list of many references: Lean's `.ilean` output finds a
reference's position by walking its line from the start, so such a list on one line costs time quadratic in its
length. -/
def listLines (ind : String) (l : List String) : String := "[" ++ (",\n" ++ ind).intercalate l ++ "]"

def pairText (p : ℕ × ℕ) : String := s!"({p.1}, {p.2})"

def tripText (p : ℕ × ℕ × ℕ) : String := s!"({p.1}, {p.2.1}, {p.2.2})"

def tagText (p : ℕ × List ℕ) : String := s!"({p.1}, {listText (p.2.map toString)})"

/-- Separates a certificate's text: after each window's cells, before the certificate, and before
the signature and the callees (`Fn/<name>/Sig.lean`, the views of `Fn/<name>/Checked*.lean`). -/
def winMark : String := "--@win\n"
def certMark : String := "--@cert\n"
def sigMark : String := "--@sig\n"

/-- The values per definition of a certificate's cells. -/
def locChunk : ℕ := 2000

/-- The cuts a function's obligations force, as `planCuts` takes them, over the values' cells
`cell`: the memory bounds its calls need (`knownOf`), the exponent table after `exponent_tables`
(`semsOf`), the walk tuples of its calls (`callObligations`), and in a walk function the windows
it dispatches on (`winObligations`). -/
def forcedOf (semMap : Std.HashMap String (List (ℕ × List ℕ))) (cf : Core.Fn) (cell : ℕ → ℕ) :
    Except String (List (ℕ × ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (ℕ × List ℕ))) := do
  let none3 : List (ℕ × ℕ × ℕ) := []
  let noneS : List (ℕ × List ℕ) := []
  let walkFn := (semMap.getD (fnName cf.id) []).any (·.1 ≥ 2)
  return (knownOf cf.body (fun g => (bounds (fnName g)).2.2.1)).map (fun (i, v, c, n) =>
      (i, i, [(cell v, c, n)], none3, noneS)) ++
    (semsOf cf.body).map (fun (i, q) => (i, i, none3, none3, [(0, [cell q])])) ++
    (← callObligations semMap cf.body cell).map (fun (i, lo, tu) =>
      (i, lo, none3, none3, tu.map fun (t, vs) => (t, vs.map cell))) ++
    (if walkFn then (winObligations cf.body).map
      fun (i, lo, ws) =>
      (i, lo, none3, ws.map (fun (w, o, n) => (cell w, o, n)), noneS) else [])

/-- The functions whose windows take obligations (`forcedOf`), by index. -/
def oblFnsOf (semMap : Std.HashMap String (List (ℕ × List ℕ))) (P : List Core.Fn) : List ℕ :=
  P.zipIdx.filterMap fun (cf, i) => match forcedOf semMap cf id with
    | .ok (_ :: _) => some (i + 1)
    | _ => none

/-- The certificate of function `j`, its windows `coarse` or not (`planCuts`). -/
def certOf (coarse : Bool) (T : Tables) (fns : Array CompiledFunction)
    (semMap : Std.HashMap String (List (ℕ × List ℕ))) (j : ℕ) (cf : Core.Fn) : Except String (String × List ℕ × ℕ × List ℕ × Array GSeg ×
      (Array ℕ × Array ℕ × Array ℕ × Array (List (ℕ × ℕ × ℕ)) ×
        Array (List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (ℕ × List ℕ))) × List (ℕ × List (ℕ × Sym) × ℕ) ×
      List (ℕ × ℕ × List ℕ)) := do
  let f := fns[j]!
  let main := j == 1
  let F := factsOf T f main
  let segs := execG F f 0 f.instructionCount (F.env.foldl (fun m (o, s) => m.insert o s) {})
  let (locs, nr, marks, spine, uses, entered) ← (inferLocs segs f cf main).mapError (s!"{f.name}: " ++ ·)
  let callees := (calleesOf cf.body).eraseDups.mergeSort
  let (pre, post, mem, _) := bounds f.name
  let locA := locs.toArray
  let cell (v : ℕ) : ℕ := locA.getD v 0
  let forced ← (forcedOf semMap cf cell).mapError (s!"{f.name}: " ++ ·)
  let segMap := segs.foldl (fun m s => m.insert s.start s) ({} : Std.HashMap ℕ GSeg)
  let cuts ← planCuts coarse F f cf locs marks spine uses segMap pre
    (fun g => (semMap.getD (fnName g) []).any (·.1 ≥ 2)) forced entered
  let cutT := listText (cuts.map fun c =>
    s!"⟨{c.J}, {listLines "        " (c.env.map fun (o, s) => s!"({o}, {symText s})")}, {c.start},\n      " ++
    s!"{listLines "        " (c.facts.map fun (k, a) => s!"({k}, {atomText a})")},\n      " ++
    s!"{listText (c.bnd.map pairText)}, {listText (c.known.map tripText)}, " ++
    s!"{listText (c.knownIf.map tripText)}, {listText (c.sems.map tagText)}⟩")
  let envT := listText (F.env.map fun (o, s) => s!"({o}, {symText s})")
  -- the table jumps' arms; many (a chain's arms each end in a table jump into the next `match`'s
  -- arms): each list of arms defined once, the jumps' in a trie by offset (`Exec.Facts.armsT`)
  let armsL := F.arms.toList.mergeSort (·.1 ≤ ·.1)
  -- a `Bool`: a `Prop` would be decided again at each use, once an arm in `armsRef`
  let manyArms : Bool := armsL.foldl (· + ·.2.length) 0 > 8192
  let (tabIdx, tabs) := armsL.foldl (fun ((m : Std.HashMap String ℕ), (ts : Array (List ℕ))) (_, a) =>
    let k := toString a
    if m.contains k then (m, ts) else (m.insert k ts.size, ts.push a)) ({}, #[])
  let armsRef (a : List ℕ) : String := match tabIdx.get? (toString a) with
    | some k => if manyArms then s!"cert{j}_t{k}" else listText (a.map toString)
    | none => listText (a.map toString)
  let armsDefs := if !manyArms then "" else
    String.join (tabs.toList.zipIdx.map fun (a, k) =>
      s!"/-- `{f.name}`: a table's arms. -/\nnoncomputable def cert{j}_t{k} : List ℕ := data% (" ++
        " :: ".intercalate (a.map toString) ++ " :: [])\n\n") ++
    -- by offset: the executor looks up a table jump's arms in the trie, not along the list
    s!"/-- `{f.name}`: the table jumps' arms, by offset. -/\n" ++
    s!"noncomputable def cert{j}_armsT : Exec.Trie (List ℕ) :=\n  data% {trieLit (armsL.map fun (i, a) => (i, armsRef a))}\n\n" ++ winMark
  let armsT := if manyArms then "[], armsT := " ++ s!"cert{j}_armsT"
    else listText (armsL.map fun (i, a) => s!"({i}, {listText (a.map toString)})")
  let scaled := listText (F.env.map (toString ·.1))
  -- each window's cells: the values from where the previous window's end, up to the last value
  -- its statements name, and the earlier values they name with the window holding them
  let wStarts := (0 :: cuts.map (·.start)).toArray
  let nw := wStarts.size
  let mut los : Array ℕ := #[]
  let mut his : Array ℕ := #[]
  let mut insW : Array (List (ℕ × ℕ × ℕ)) := #[]
  let mut hi := 0
  for w in [0:nw] do
    let a := wStarts[w]!
    let b := if w + 1 < nw then wStarts[w + 1]! else cf.body.length
    let ws := (cf.body.drop a).take (b - a)
    let vs := (Check.stmtsVals ws ++ Memory.Stmt.usesList ws ++ Memory.Stmt.tmpsList ws).map (·.idx) ++
      (if w == 0 then cf.params.map (·.idx) else [])
    let lo := hi
    hi := vs.foldl (fun h v => max h (v + 1)) hi
    if w + 1 == nw then hi := max hi locs.length
    los := los.push lo
    his := his.push hi
    let homeOf (v : ℕ) : ℕ := ((List.range w).reverse.find? fun u => los[u]! ≤ v).getD 0
    -- a window ending in a `match` before another names the next one's selector: a chained
    -- `match`'s arms read the next table through it (`BytecodeLevel.armTg`, `BytecodeLevel.chainPre`)
    let nextSel : List ℕ := match ws.getLast?, cf.body[b]? with
      | some (.match_ _ _), some (.match_ y _) => [y.idx]
      | _, _ => []
    let ins := ((vs ++ nextSel).filter (· < lo)).eraseDups.mergeSort
    insW := insW.push (ins.map fun v => (v, locA.getD v 0, homeOf v))
  let litOf (l : List ℕ) : String := if l.length < 32 then listText (l.map toString)
    else "(" ++ " :: ".intercalate (l.map toString) ++ " :: [])"
  let mut locDefs := armsDefs
  let mut cellT : Array String := #[]
  for w in [0:nw] do
    let cs := (locs.drop los[w]!).take (his[w]! - los[w]!)
    let chunks := (List.range ((cs.length + locChunk - 1) / locChunk)).map fun c =>
      (cs.drop (c * locChunk)).take locChunk
    -- each chunk's list ends in the next chunk, so that the window's cells are one list the
    -- kernel walks without appending; the last chunk is defined first
    let nc := chunks.length
    locDefs := locDefs ++ String.join ((chunks.zipIdx.reverse).map fun (l, c) =>
      let tl := if c + 1 < nc then s!"cert{j}_w{w}_{c + 1}" else "[]"
      s!"/-- `{f.name}`: window {w}'s cells, of values {los[w]! + c * locChunk} on. -/\n" ++
      s!"def cert{j}_w{w}_{c} : List ℕ := data% " ++
        (if nc == 1 then litOf l else "(" ++ " :: ".intercalate (l.map toString) ++ s!" :: {tl})") ++
        "\n\n") ++ winMark
    cellT := cellT.push (if chunks.isEmpty then "[]" else s!"cert{j}_w{w}_0")
  let insT := listText (insW.toList.map fun l => listText (l.map fun (v, c, h) => s!"({v}, {c}, {h})"))
  let starts := 0 :: cuts.map (·.J)
  let stops := cuts.map (·.b) ++ [f.instructionCount]
  let sizes := (starts.zip stops).map fun (a, b) => b - a
  -- the frame size: a loop helper's is where its tail call puts the next frame, any other's past
  -- every frame cell its code names
  let tailS : Option ℕ := segs.toList.findSome? fun s =>
    let tail (x : GExit) : Option ℕ := match x.kind with
      | .jump (.gp e) (.fpg S) => if e == f.entryPc then some S else none
      | _ => none
    (tail s.exit).orElse fun _ => s.items.toList.findSome? fun
      | .branch _ _ _ x => tail x
      | _ => none
  let fsz := tailS.getD (f.code.foldl (fun m ins => max m (offTop ins)) (locs.foldl max 0) + 1)
  let wInfo := (starts.zip stops).zipIdx.map fun ((a, b), i) =>
    (a, if i == 0 then F.env else (cuts[i - 1]?.map (·.env)).getD [], b)
  let entW := (cuts.zipIdx.filter (!·.1.succ.isEmpty)).map fun (c, i) => (i + 1, c.sel, c.succ)
  let obs := cuts.toArray.map fun c => (c.known, c.knownIf, c.sems)
  return (·, sizes, fsz, locs, segs, (wStarts, los, his, insW, obs), wInfo, entW) <| locDefs ++ certMark ++ s!"/-- `{f.name}`. -/
noncomputable def cert{j} : Check.Cert where
  facts := \{ env := {envT}, fpOne := {main}, arms := {armsT}, scaled := {scaled} }
  los := {listText (los.toList.map toString)}
  cells := {listText cellT.toList}
  ins := {insT}
  nret := {nr}
  callees := {listText (callees.map toString)}
  pre := {listText (pre.map pairText)}
  post := {listText (post.map pairText)}
  mem := {listText (mem.map tripText)}
  sem := {listText ((semMap.getD f.name []).map tagText)}
  cuts := {cutT}
  ends := {listText (cuts.map (toString ·.b))}
  entered := {listText (entW.map fun (i, sel, succ) => s!"({i}, {sel}, {armsRef succ})")}
" ++ sigMark ++ s!"⟨{j}, {f.entryPc}, {cf.params.length}, {nr}, {envT}, {listText (pre.map pairText)},
    {listText (post.map pairText)}, {listText (mem.map tripText)}, {listText ((semMap.getD f.name []).map tagText)}⟩
" ++ sigMark ++ ",".intercalate (callees.map toString)


/-- Each function's signature as a call's tests read it (`Check.sigFrom`), by its entry pc. -/
def sigsOf (T : Tables) (fns : Array CompiledFunction) (P : List Core.Fn)
    (semMap : Std.HashMap String (List (ℕ × List ℕ))) : Std.HashMap ℕ LayoutGen.GSig :=
  P.zipIdx.foldl (fun m (cf, i) =>
    let f := fns[i + 1]!
    let (pre, post, mem, _) := bounds f.name
    m.insert f.entryPc ⟨i + 1, cf.params.length, (LayoutGen.retLen cf.body).getD 0, (factsOf T f (i == 0)).env,
      pre, post, mem, semMap.getD f.name []⟩) {}

/-- What function `f`'s tests read of its certificate, its cuts' obligations `obs`. -/
def obOf (f : CompiledFunction) (semMap : Std.HashMap String (List (ℕ × List ℕ)))
    (obs : Array (List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (ℕ × List ℕ))) : LayoutGen.GOb :=
  let (pre, post, mem, _) := bounds f.name
  ⟨pre, post, mem, semMap.getD f.name [], obs⟩
end GuestCert

namespace GuestCert

/-- Every atom of a block, in order, in every branch. -/
partial def allAtoms : List Core.Stmt → List Core.Atom
  | [] => []
  | s :: ss => (match s with
    | .atom a => [a]
    | .ite _ z n => allAtoms z ++ allAtoms n
    | .match_ _ arms => arms.flatMap allAtoms
    | _ => []) ++ allAtoms ss

/-- A short signature of an atom: kind, cells of its values, immediate or offset. -/
def atomSig (cell : Core.V → ℕ) : Core.Atom → String × List ℕ × String
  | .const d x => ("const", [cell d], toString (limbsOf x))
  | .add d a b => ("add", [cell d, cell a, cell b], "")
  | .mul d a b => ("mul", [cell d, cell a, cell b], "")
  | .copy d s => ("copy", [cell d, cell s], "")
  | .load d p off => ("load", [cell d, cell p], toString off)
  | .assertEq a b => ("assertEq", [cell a, cell b], "")
  | .assertNe x i p => ("assertNe", [cell x, cell i, cell p], "")
  | .rangeCheck x y t1 t2 k => ("range", [cell x, cell y, cell t1, cell t2, cell k], "")
  | .assertInK a b => ("inK", [cell a, cell b], "")
  | .keccak ins outs inOdd outOdd => ("keccak", (ins ++ outs).map cell, s!"{inOdd}{outOdd}")
  | .frameAddr p run => ("addr", (p :: run).map cell, "")
  | .hint h => ("hint", (Core.Hint.vals h).map cell, "")
  | .touch t p => ("touch", [cell t, cell p], "")

/-- The first occurrence of each value: its statement's signature. -/
partial def firsts (cell : Core.V → ℕ) (m : Std.HashMap ℕ (String × List ℕ × String × Core.Stmt))
    (ss : List Core.Stmt) : Std.HashMap ℕ (String × List ℕ × String × Core.Stmt) :=
  ss.foldl (fun m s =>
    let sig : String × List ℕ × String := match s with
      | .atom a => atomSig cell a
      | .call f args rets => (s!"call {f}", (args ++ rets).map cell, "")
      | .callIf _ f args => (s!"callIf {f}", args.map cell, "")
      | .dispatch _ fs args rets => ("dispatch " ++ toString fs.length, (args ++ rets).map cell, "")
      | .ite c _ _ => ("ite", [cell c], "")
      | .match_ x _ => ("match", [cell x], "")
      | .ret vs => ("ret", vs.map cell, "")
    let own := match s with
      | .ite c _ _ => [c]
      | .match_ x _ => [x]
      | s => Core.Stmt.vals s
    let m := own.foldl (fun m v => if m.contains v.idx then m else m.insert v.idx (sig.1, sig.2.1, sig.2.2, s)) m
    match s with
    | .ite _ z n => firsts cell (firsts cell m z) n
    | .match_ _ arms => arms.foldl (firsts cell) m
    | _ => m) m

end GuestCert

/-! ## Completeness certificates

The completeness walk (`CompletenessWalk.block`): the core function walked along the executor's segments as
the checker does, every instruction passed justified by what holds on the honest memory of a run
on the path (a core atom on the path, a fixed cell, a callee frame), and the sharing of cells
by values checked. It finds the call sites and table jumps the completeness data (`plumb`) lists. -/

namespace GuestCert
namespace CompletenessWalk

/-- Static plumbing content of a non-value cell. -/
inductive PC where
  | k (l : ℕ × ℕ)
  | fpg (e : ℕ)
  deriving BEq, Repr

/-- A callee frame cell's content. -/
inductive FC where
  | val (c : ℕ)
  | self
  | fp
  | pc (r : ℕ)
  | hdr (i : ℕ)
  | fpg (e : ℕ)
  deriving BEq, Repr

structure Ctx where
  fname : String
  cell : ℕ → ℕ
  vcells : Std.HashSet ℕ
  plumb : Std.HashMap ℕ PC
  pows : Std.HashMap ℕ ℕ
  segs : Std.HashMap ℕ GSeg
  entry : ℕ
  nargs : ℕ
  main : Bool
  envOf : ℕ → List ℕ   -- callee entry pc ↦ its self cells
  fsz : ℕ
  bitsOf : ℕ → ℕ
  /-- The selectors of the `match`es whose arms are counted separately. -/
  keyed : Std.HashSet ℕ := {}
  /-- A loop helper's tail call's arguments, by value (`BytecodeLevel.tailArgs`). -/
  ta : List ℕ := []

/-- A loop helper's tail call's arguments (`BytecodeLevel.tailArgs`): the `callIf` to itself before the closing
`ret []`, no `ret` before it. -/
def tailArgsOf (cf : Core.Fn) : List ℕ :=
  match cf.body.reverse with
  | .ret [] :: .callIf _ g args :: rpre =>
    if g == cf.id && Core.Stmt.noRetList rpre.reverse then args.map (·.idx) else []
  | _ => []

/-- A value's cell in the frame, or the next frame's cell of the tail call's `k`-th argument
(`BytecodeLevel.cellOkC`). -/
def cellOk (c : Ctx) (v : ℕ) : Bool :=
  (2 ≤ c.cell v && c.cell v < c.fsz) || c.ta.zipIdx.any fun (w, k) =>
    c.cell v == c.fsz + 2 + k && c.cell w == c.fsz + 2 + k

/-- An atom the walk files (`BytecodeLevel.fileB`): its cells in the frame, or a constant, sum, product, copy or
`assert ==` of `cellOk` values. -/
def filed (c : Ctx) (a : Core.Atom) : Bool :=
  (Core.Atom.vals a).all (fun v => 2 ≤ c.cell v.idx && c.cell v.idx < c.fsz) || (match a with
    | .const .. | .add .. | .mul .. | .copy .. | .assertEq .. => (Core.Atom.vals a).all (cellOk c ·.idx)
    | _ => false)

structure St where
  book : Std.HashMap ℕ (List Core.Atom) := {}
  inK : Std.HashSet ℕ := {}
  know : Std.HashMap ℕ (ℕ × ℕ) := {}
  occ : Std.HashSet ℕ := {}
  unk : Std.HashSet ℕ := {}
  keys : Std.HashMap String (ℕ × ℕ × List ℕ) := {}
  vconst : Std.HashMap ℕ (ℕ × ℕ) := {}
  vkeys : Std.HashMap ℕ (List (String × List ℕ)) := {}
  veqs : Std.HashMap ℕ (List ℕ) := {}
  named : Std.HashSet ℕ := {}
  pend : List (ℕ × ℕ) := []
  frames : Std.HashMap ℕ (List (ℕ × FC)) := {}
  targets : Std.HashMap ℕ (ℕ × ℕ) := {}
  next : List (ℕ × FC) := []
  passed : Array OffsetInstruction := #[]
  /-- The instructions passed on this path, per opcode. -/
  cnt : List ℕ := [0, 0, 0, 0, 0, 0]
  /-- The callee frame pointer and dispatch target cells set up on this path, a bit set. -/
  uq : ℕ := 0
  /-- A chained `match`'s arm ended in the next `match`'s table jump: through target cell `t`,
  read through selector cell `o` from the table at `b`, into the arms `succ`. -/
  chainEnd : Option (ℕ × ℕ × ℕ × List ℕ) := none

/-- What the walk finds: failures, the call sites `(args, rets, q, r, target)` and the table
jumps `(selector, target, base)`. -/
structure Out where
  fails : Array String := #[]
  sites : Array (List ℕ × List ℕ × ℕ × ℕ × Option ℕ) := #[]
  arms : Array (ℕ × ℕ × ℕ) := #[]
  /-- The most instructions of each opcode a path to a return passes. -/
  best : List ℕ := [0, 0, 0, 0, 0, 0]
  /-- Each separately counted `match`: its selector and each arm's counts to the join. -/
  armCosts : Array (ℕ × List (List ℕ)) := #[]
  /-- The chained top-level `match`es `(p, x, ts, y, b)` (`BytecodeLevel.Plumb.chains`). -/
  chains : Array (ℕ × ℕ × List ℕ × ℕ × ℕ) := #[]
  /-- The top-level `match`es entered from the arms of the one before: statement ↦ the selector
  cell and the arms' code offsets. -/
  entered : Std.HashMap ℕ (ℕ × List ℕ) := {}

abbrev M := ReaderT Ctx (StateT Out (Except String))

/-- The opcode index of an instruction (`Opcode`'s constructor order). -/
def opIdx : OffsetInstruction → ℕ
  | .xor .. => 0
  | .mul .. => 1
  | .set .. => 2
  | .deref .. => 3
  | .jump .. => 4
  | .keccak .. => 5

def bump (l : List ℕ) (i : ℕ) : List ℕ := l.mapIdx fun k x => if k == i then x + 1 else x

def maxL (a b : List ℕ) : List ℕ := (a.zip b).map fun (x, y) => max x y

def fail (msg : String) : M Unit := do
  let c ← read
  modify fun o => { o with fails := o.fails.push s!"{c.fname}: {msg}" }

def isK (l : ℕ × ℕ) : Bool := l.2 == 0

/-! ## Book and sharing -/

def addKey (st : St) (k : String) (d : ℕ) (ins : List ℕ) (c : ℕ) : St :=
  let st := { st with vkeys := st.vkeys.insert d ((k, ins) :: (st.vkeys.getD d [])) }
  if st.keys.contains k then st else { st with keys := st.keys.insert k (c, d, ins) }

def factOf (cell : ℕ → ℕ) (st : St) : Core.Atom → St
  | .const d x =>
    let l := limbsOf x
    let st := { st with vconst := st.vconst.insert d.idx l }
    let st := if isK l then { st with inK := st.inK.insert (cell d.idx) } else st
    if st.know.contains (cell d.idx) then st else { st with know := st.know.insert (cell d.idx) l }
  | .add d a b =>
    let (cd, ca, cb) := (cell d.idx, cell a.idx, cell b.idx)
    let st := addKey st s!"+{[ca, cb].mergeSort}" d.idx [a.idx, b.idx] cd
    let st := addKey st s!"+{[cd, cb].mergeSort}" a.idx [d.idx, b.idx] ca
    addKey st s!"+{[cd, ca].mergeSort}" b.idx [d.idx, a.idx] cb
  | .mul d a b => addKey st s!"*{[cell a.idx, cell b.idx].mergeSort}" d.idx [a.idx, b.idx] (cell d.idx)
  | .copy d x | .assertEq d x =>
    let e := (st.veqs.insert d.idx (x.idx :: st.veqs.getD d.idx [])).insert x.idx (d.idx :: st.veqs.getD x.idx [])
    { st with veqs := e }
  | .load d p off =>
    let st := { st with inK := st.inK.insert (cell p.idx) }
    addKey st s!"L{cell p.idx},{off}" d.idx [p.idx] (cell d.idx)
  | .keccak ins outs inOdd outOdd =>
    let cs := ins.map (cell ·.idx)
    let iv := ins.map (·.idx)
    outs.zipIdx.foldl (fun st (o, k) => addKey st s!"K{k},{inOdd},{outOdd}{cs}" o.idx iv (cell o.idx)) st
  | .assertInK a b => { st with inK := (st.inK.insert (cell a.idx)).insert (cell b.idx) }
  | .assertNe _ _ p =>
    if st.know.contains (cell p.idx) then st else { st with know := st.know.insert (cell p.idx) (1, 0) }
  | .rangeCheck x y _ _ _ => { st with inK := (st.inK.insert (cell x.idx)).insert (cell y.idx) }
  | .touch _ p => { st with inK := st.inK.insert (cell p.idx) }
  | .frameAddr p _ => { st with inK := st.inK.insert (cell p.idx) }
  | _ => st

def fileAtom (cell : ℕ → ℕ) (st : St) (a : Core.Atom) : St :=
  let cs := ((Core.Atom.vals a).map (cell ·.idx)).eraseDups
  { st with book := cs.foldl (fun b c => b.insert c (a :: b.getD c [])) st.book }

def nameV (cell : ℕ → ℕ) (st : St) (v : ℕ) : St :=
  if st.named.contains v then st
  else
    let c := cell v
    let st := { st with named := st.named.insert v }
    if c == 0 then st
    else if st.occ.contains c || st.unk.contains c then { st with pend := (v, c) :: st.pend }
    else { st with occ := st.occ.insert c }

def discharge (cell : ℕ → ℕ) (st : St) : St :=
  let ok (v c : ℕ) (pend : List (ℕ × ℕ)) : Bool :=
    let good (x : ℕ) : Bool := st.named.contains x && !pend.any (·.1 == x)
    let constOk := match st.vconst.get? v, st.know.get? c with
      | some X, some Y => X == Y
      | _, _ => false
    let keyOk := !st.unk.contains c && (st.vkeys.getD v []).any fun (k, ins) => match st.keys.get? k with
      | some (c', o, ins') => c' == c && o != v && good o && ins.all good && ins'.all good
      | none => false
    let eqOk := !st.unk.contains c && (st.veqs.getD v []).any fun x => x != v && cell x == c && good x
    constOk || keyOk || eqOk
  let rec go (n : ℕ) (p : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
    match n with
    | 0 => p
    | n + 1 => let p' := p.filter fun (v, c) => !ok v c p; if p'.length == p.length then p' else go n p'
  { st with pend := go 1000 st.pend }

def mayRet : Core.Stmt → Bool
  | .ret _ => true
  | .ite _ z n => Core.Stmt.noRetList z = false || Core.Stmt.noRetList n = false
  | .match_ _ arms => arms.any (Core.Stmt.noRetList · = false)
  | _ => false

/-- The statements up to and including the first that may return. -/
def run : List Core.Stmt → List Core.Stmt
  | [] => []
  | s :: ss => if mayRet s then [s] else s :: run ss

def stmtNames : Core.Stmt → List Core.V
  | .atom a => Core.Atom.vals a
  | .call _ args rets | .dispatch _ _ args rets => args ++ rets
  | .callIf c _ args => c :: args
  | .ret vs => vs
  | .ite c _ _ => [c]
  | .match_ x _ => [x]

def lookahead (c : Ctx) (st : St) (ss : List Core.Stmt) : St × List (ℕ × ℕ) :=
  let cell := c.cell
  let r := run ss
  let st := r.foldl (fun st s => match s with
    | .atom a => if filed c a then fileAtom cell (factOf cell st a) a else st
    | .ite c _ _ => { st with inK := st.inK.insert (cell c.idx) }
    | .callIf c _ _ => { st with inK := st.inK.insert (cell c.idx) }
    | _ => st) st
  let st := r.foldl (fun st s => (stmtNames s).foldl (fun st v => nameV cell st v.idx) st) st
  let st := discharge cell st
  (({ st with pend := [] }), st.pend)

/-! ## Justifying instructions -/

def contentK (c : Ctx) (st : St) (o : ℕ) : Option (ℕ × ℕ) :=
  match c.plumb.get? o with
  | some (.k l) => some l
  | _ => st.know.get? o

def isOne (c : Ctx) (st : St) (o : ℕ) : Bool := contentK c st o == some (1, 0)
def isZero (c : Ctx) (st : St) (o : ℕ) : Bool := contentK c st o == some (0, 0)

def bookAt (st : St) (o : ℕ) : List Core.Atom := st.book.getD o []

/-- Cell `o` past the frame is a self cell of the next frame (`Check.nextSelf`): it holds `fp·g^fsz`. -/
def nextSelfE (c : Ctx) (st : St) (o : ℕ) : Bool :=
  o ≥ c.fsz && (match st.next.find? (·.1 == o - c.fsz) with
    | some (_, .fpg _) => true
    | _ => false)

def cellK (c : Ctx) (st : St) (o : ℕ) : Bool :=
  o == 0 || o == 1 || st.inK.contains o || st.frames.contains o || st.targets.contains o || nextSelfE c st o ||
  (match c.plumb.get? o with
    | some (.k l) => isK l
    | some (.fpg _) => true
    | none => false) ||
  (match st.know.get? o with
    | some l => isK l
    | none => false)

def perm3 (x y z p q r : ℕ) : Bool :=
  [x, y, z].mergeSort == [p, q, r].mergeSort

/-- Two cells hold one word: one cell, or a copy/`assert ==` in the book. -/
def sameW (c : Ctx) (st : St) (a b : ℕ) : Bool :=
  a == b || (bookAt st a).any fun x => match x with
    | .copy d s | .assertEq d s => let (cd, cs) := (c.cell d.idx, c.cell s.idx)
        (cd == a && cs == b) || (cd == b && cs == a)
    | _ => false

def justify (c : Ctx) (st : St) (pc : ℕ) (ins : OffsetInstruction) : Bool :=
  let cell := c.cell
  match ins with
  | .set o k0 k1 => contentK c st o == some (k0, k1)
  | .xor a b d =>
    (bookAt st d).any (fun x => match x with
      | .add d' x y => perm3 a b d (cell d'.idx) (cell x.idx) (cell y.idx)
      | _ => false) ||
    (isZero c st d && sameW c st a b) || (a == d && isZero c st b) || (b == d && isZero c st a) ||
    (b == d && (bookAt st a).any fun x => match x with
      | .assertEq u w => (cell u.idx == a && isZero c st (cell w.idx)) || (cell w.idx == a && isZero c st (cell u.idx))
      | _ => false)
  | .mul a b d =>
    (bookAt st d).any (fun x => match x with
      | .mul d' x y => cell d'.idx == d && ((cell x.idx == a && cell y.idx == b) || (cell x.idx == b && cell y.idx == a))
      | .rangeCheck x y _ _ k => cell k.idx == d && ((cell x.idx == a && cell y.idx == b) || (cell x.idx == b && cell y.idx == a))
      | .assertNe x i p => cell p.idx == d && ((cell x.idx == a && cell i.idx == b) || (cell x.idx == b && cell i.idx == a))
      | .frameAddr p run => cell p.idx == d &&
          (let fa : Option CompletenessWalk.PC := match c.plumb.get? a with
            | some (.fpg e) => some (.fpg e)
            | _ => (bookAt st a).findSome? fun y => match y with
              | .frameAddr p0 (r :: _) => if cell p0.idx == a then some (.fpg (cell r.idx)) else none
              | _ => none
           match fa, contentK c st b with
            | some (.fpg e1), some (k0, 0) => match (if k0 == 1 then some 0 else c.pows.get? k0), run with
              | some e2, r :: _ => e1 + e2 == cell r.idx
              | _, _ => false
            | _, _ => false)
      | _ => false) ||
    (isOne c st b && sameW c st a d) || (isOne c st a && sameW c st b d) ||
    (match c.plumb.get? d, c.plumb.get? a, contentK c st b with
      | some (.fpg e), some (.fpg e1), some (k0, 0) =>
        (if k0 == 1 then some 0 else c.pows.get? k0) == some (e - e1)  && e1 ≤ e
      | _, _, _ => false) ||
    (d ≥ c.fsz && isOne c st b && (match st.next.find? (·.1 == d - c.fsz) with
      | some (_, .val cv) => sameW c st a cv
      | some (_, .hdr i) => a == i
      | some (_, .fpg e) => (match c.plumb.get? a with
          | some (.fpg e') => e' == e
          | _ => false)
      | _ => false)) ||
    (nextSelfE c st d && (match c.plumb.get? a, contentK c st b with
      | some (.fpg e1), some (k0, 0) => e1 ≤ c.fsz && (if k0 == 1 then some 0 else c.pows.get? k0) == some (c.fsz - e1)
      | _, _ => false))
  | .deref o1 o2 o3 .cell =>
    (bookAt st o3).any (fun x => match x with
      | .load d p off => cell d.idx == o3 && cell p.idx == o1 && off == o2
      | .rangeCheck x y t1 t2 _ => o2 == 0 && ((cell x.idx == o1 && cell t1.idx == o3) || (cell y.idx == o1 && cell t2.idx == o3))
      | .touch t p => o2 == 0 && cell p.idx == o1 && cell t.idx == o3
      | _ => false) ||
    (match st.frames.get? o1 with
      | some fcs => fcs.any fun (o, fc) => o == o2 && (match fc with
        | .val cv => sameW c st cv o3
        | .self => o3 == o1
        | .pc r => contentK c st o3 == some (c.bitsOf r, 0)
        | _ => false)
      | none => false) ||
    (st.targets.get? o3 == some (o1, o2)) ||
    (o2 == 0 && c.plumb.get? o1 == some (.fpg o3)) ||
    (nextSelfE c st o1 && (match st.next.find? (·.1 == o2) with
      | some (_, .val cv) => sameW c st cv o3
      | some (_, .hdr i) => o3 == i && i ≤ 1
      | _ => false))
  | .deref o1 o2 _ .fp =>
    (match st.frames.get? o1 with
      | some fcs => fcs.any fun (o, fc) => o == o2 && fc == .fp
      | none => false) ||
    (o2 == 0 && (match c.plumb.get? o1 with
      | some (.fpg x) => c.plumb.get? x == some (.fpg 0)
      | _ => false))
  | .deref o1 o2 _ .pc =>
    match st.frames.get? o1 with
    | some fcs => fcs.any fun (o, fc) => o == o2 && fc == .pc (pc + 2)
    | none => false
  | .keccak m0 m1 m2 m3 tail b8 cap out inOdd outOdd oC =>
    (bookAt st out).any fun x => match x with
      | .keccak ins outs iO oO =>
        ins.map (cell ·.idx) == keccakIns m0 m1 m2 m3 tail b8 cap &&
          outs.map (cell ·.idx) == keccakOuts out oC.cellCount &&
          iO == inOdd && oO == outOdd
      | _ => false
  | .jump .. => false

def passItem (st : St) (it : GItem) : M St := do
  let c ← read
  match it with
  | .ins (.instr pc ins) =>
    unless justify c st pc ins do fail s!"@{pc - c.entry} {instrText ins}"
    pure { st with passed := st.passed.push ins, cnt := bump st.cnt (opIdx ins) }
  | .ins (.jump oc od of) =>
    unless cellK c st oc && cellK c st od && cellK c st of do fail s!"jump K {oc} {od} {of}"
    pure { st with cnt := bump st.cnt 4 }
  | _ => pure st

def getSeg (g : ℕ) : M GSeg := do
  match (← read).segs.get? g with
  | some s => pure s
  | none => throw (s!"no segment {g}")

/-- Check a segment's entry environment against what is known. -/
def envCheck (st : St) (s : GSeg) : M Unit := do
  let c ← read
  for (o, sym) in s.env.toList do
    let ok : Bool := match sym with
      | .zero => contentK c st o == some (0, 0)
      | .gp e => match contentK c st o with
        | some (k0, 0) => (if k0 == 1 then some 0 else c.pows.get? k0) == some e
        | _ => false
      | .fpg e => c.plumb.get? o == some (.fpg e)
    unless ok do fail s!"env {o} {symText sym} at seg {s.start}"

/-- Pass items to the next branch or the end. -/
def toEnd (p : Pos) (st : St) : M (Pos × St × Option GExit) := do
  let s ← getSeg p.1
  let mut i := p.2
  let mut st := st
  repeat
    match s.items[i]? with
    | some (.branch ..) => break
    | some it => st ← passItem st it; i := i + 1
    | none => break
  return ((p.1, i), st, if i ≥ s.items.size then some s.exit else none)

/-- The next branch, without passing the items before it. -/
def peekBranch (p : Pos) : M (Pos × ℕ × ℕ × ℕ × GExit) := do
  let s ← getSeg p.1
  let mut i := p.2
  repeat
    match s.items[i]? with
    | some (.branch oc od of x) => return ((p.1, i), oc, od, of, x)
    | some _ => i := i + 1
    | none => break
  throw (s!"no branch after {p}")

def toBranch (p : Pos) (st : St) : M (Pos × St × ℕ × ℕ × ℕ × GExit) := do
  let (q, st, _) ← toEnd p st
  let s ← getSeg q.1
  match s.items[q.2]? with
  | some (.branch oc od of x) => return (q, st, oc, od, of, x)
  | _ => throw (s!"no branch at {q}")

partial def chain (p : Pos) (n : ℕ := 6) : M (List ℕ) := do
  if n == 0 then return []
  let s ← getSeg p.1
  let here := if p.2 == 0 then [p.1] else []
  if s.items.toList.drop p.2 |>.any (fun | .branch .. => true | _ => false) then return here
  match s.exit.kind with
  | .next t => if (← read).segs.contains t then return here ++ (← chain (t, 0) (n - 1)) else return here
  | _ => return here

def meetJ (ends : List Pos) : M (Option ℕ) := do
  let cs ← ends.mapM (chain ·)
  match cs with
  | [] => return none
  | c :: rest => return c.find? fun J => rest.all (·.contains J)

/-- After a join: the facts from before, the values named on every path, the cells occupied in
a branch unknown unless every branch knows one constant there. -/
def joinSt (pre : St) (bs : List St) : St :=
  let named := match bs with
    | [] => pre.named
    | b :: rest => b.named.fold (fun h v => if rest.all (·.named.contains v) then h.insert v else h) pre.named
  let newCells : Std.HashSet ℕ := bs.foldl (fun h b => b.occ.fold (fun h c => if pre.occ.contains c then h else h.insert c) h) {}
  let (know, unk) := newCells.fold (fun (know, unk) c =>
    let ks := bs.map fun b => if b.occ.contains c || b.unk.contains c then b.know.get? c else some (0, 0)
    match ks with
    | some k :: rest => if rest.all (· == some k) && !pre.know.contains c then (know.insert c k, unk.insert c) else (know, unk.insert c)
    | _ => (know, unk.insert c)) (pre.know, pre.unk)
  let unk := bs.foldl (fun h b => b.unk.fold (·.insert ·) h) unk
  let cnt := bs.foldl (fun c b => maxL c b.cnt) pre.cnt
  let uq := bs.foldl (fun u b => u ||| b.uq) pre.uq
  { pre with named := named, know := know, unk := unk, passed := pre.passed, cnt := cnt, uq := uq }

/-- The counts after passing a segment's items from `i` to its end, unchecked. -/
def countRest (s : GSeg) (i : ℕ) (cnt : List ℕ) : List ℕ :=
  (s.items.toList.drop i).foldl (fun c it => match it with
    | .ins (.instr _ ins) => bump c (opIdx ins)
    | .ins (.jump ..) => bump c 4
    | _ => c) cnt

mutual
partial def block (ss : List Core.Stmt) (p : Pos) (st : St) (top : Bool := false)
    (chainSel : Option ℕ := none) : M (Option (Pos × St)) := do
  let c ← read
  let (st0, pend) := lookahead c st ss
  for (v, cc) in pend do fail s!"share {v} at cell {cc}"
  let mut st := st0
  let mut p := p
  let mut ss := ss
  -- whether the walk passed items since it last stood at a segment's start
  let mut moved := p.2 != 0
  let mut nTop := 0
  -- the next `match` entered from the arms of a chained one: its selector cell and arms
  let mut entered : Option (ℕ × List ℕ) := none
  repeat
    if top then
      if let some e := entered then
        modify fun o => { o with entered := o.entered.insert nTop e }
    nTop := nTop + 1
    match ss with
    | [] =>
      -- an arm of a chained `match` ends in the next one's table jump through selector cell `o`
      if let some o := chainSel then
        let s ← getSeg p.1
        if let .jump (.cell t) _ := s.exit.kind then
          let base := (s.items.toList.drop p.2).findSome? fun
            | .ins (.instr _ (.deref o1 o2 o3 .cell)) => if o3 == t then some (o1, o2) else none
            | _ => none
          if let some (o1, b) := base then
            if o1 == o then
              let (q, st1, _) ← toEnd p { st with targets := st.targets.insert t (o1, b) }
              return some (q, { st1 with chainEnd := some (t, o1, b, s.exit.succ) })
      -- a block's end at a segment's start stays; otherwise it passes its segment
      if !moved then return some (p, st)
      let (q, st1, _) ← toEnd p st
      return some (q, st1)
    | s :: rest =>
      ss := rest
      moved := true
      match s with
      | .atom _ => pure ()
      | .ite cv z n =>
        let (q, st1, oc, od, of, x) ← toBranch p st
        let st1 := { st1 with cnt := bump st1.cnt 4 }
        unless oc == c.cell cv.idx do fail s!"ite cond cell {oc}"
        unless cellK c st1 od && cellK c st1 of do fail s!"ite jump K {od} {of}"
        let .next t := x.kind | throw ("ite kind")
        let rz ← block z (q.1, q.2 + 1) st1
        let sn ← getSeg t
        envCheck st1 sn
        let rn ← block n (t, 0) st1
        let ends := [rz, rn].filterMap id
        match ← meetJ (ends.map (·.1)) with
        | some J =>
          let sj ← getSeg J
          let st2 := joinSt st1 (ends.map (·.2))
          envCheck st2 sj
          p := (J, 0); st := st2; moved := false
        | none => return none
      | .match_ xv arms =>
        -- a `match` entered from the arms of the one before starts at its arms
        let (st1, succ) ← match entered with
          | some (o, succ) => do
            unless o == c.cell xv.idx do fail s!"entered match selector {o}"
            pure (st, succ)
          | none => do
            let (_, st1, x?) ← toEndPeek p st xv
            let some x := x? | throw ("match end")
            pure (st1, x.succ)
        entered := none
        -- a top-level `match` before another may be chained into it: its arms end in the next
        -- one's table jump
        let nextSel : Option Core.V := if top then (match rest with
          | .match_ yv _ :: _ => some yv
          | _ => none) else none
        -- a separately counted match's arms each count from zero, and the path after it from the jump
        let keyed := c.keyed.contains xv.idx
        let rs ← (arms.zip succ).mapM fun (a, t) => do
          let s ← getSeg t
          envCheck st1 s
          block a (t, 0) (if keyed then { st1 with cnt := [0, 0, 0, 0, 0, 0] } else st1)
            (chainSel := nextSel.map (c.cell ·.idx))
        let ends := rs.filterMap id
        if keyed then
          modify fun o => { o with armCosts := o.armCosts.push (xv.idx, rs.map fun r =>
            (r.map (·.2.cnt)).getD [0, 0, 0, 0, 0, 0]) }
        let chs := ends.filterMap (·.2.chainEnd)
        if !chs.isEmpty then
          -- chained: every arm ends in the next `match`'s table jump, through one selector
          -- into one table
          let some yv := nextSel | throw ("chain without a next match")
          let (_, o, b, succ') := chs.head!
          unless chs.length == arms.length && ends.length == arms.length &&
              chs.all (fun (_, o', b', s') => o' == o && b' == b && s' == succ') && !succ'.isEmpty do
            fail s!"chained match {xv.idx}: arms end apart"
            return none
          modify fun out => { out with chains := out.chains.push (nTop - 1, xv.idx, chs.map (·.1), yv.idx, b) }
          let st2 := joinSt st1 (ends.map fun e => { e.2 with chainEnd := none })
          -- separately counted arms: the path after them counts from the jump
          let st2 := if keyed then { st2 with cnt := st1.cnt } else st2
          entered := some (o, succ')
          p := (succ'.headD 0, 0); st := st2; moved := false
          continue
        match ← meetJ (ends.map (·.1)) with
        | some J =>
          let sj ← getSeg J
          let st2 := joinSt st1 (ends.map (·.2))
          let st2 := if keyed then { st2 with cnt := st1.cnt } else st2
          envCheck st2 sj
          p := (J, 0); st := st2; moved := false
        | none => return none
      | .call _ args rets | .dispatch _ _ args rets =>
        let s0 ← getSeg p.1
        let x := s0.exit
        let .call pt q r := x.kind | throw (s!"call kind at {p}")
        let envCells := match pt with
          | .gp e => c.envOf e
          | _ => []
        let fcs := (args.zipIdx.map fun (a, k) => (2 + k, FC.val (c.cell a.idx))) ++
          envCells.map (·, FC.self) ++ [(1, FC.fp), (0, FC.pc r)]
        if st.frames.contains q then fail s!"frame cell {q} reused"
        let tg : Option ℕ := match pt with
          | .cell t => some t
          | _ => none
        modify fun o => { o with sites := o.sites.push (args.map (·.idx), rets.map (·.idx), q, r, tg) }
        let uq := st.uq ||| (1 <<< q) ||| (match pt with
          | .cell t => 1 <<< t
          | _ => 0)
        let mut st1 := { st with frames := st.frames.insert q fcs, uq := uq }
        if let .cell t := pt then
          -- the table read into `t`
          let base := s0.items.toList.findSome? fun
            | .ins (.instr _ (.deref o1 o2 o3 .cell)) => if o3 == t then some (o1, o2) else none
            | _ => none
          match base with
          | some b => st1 := { st1 with targets := st1.targets.insert t b }
          | none => fail s!"dispatch base {t}"
        let (_, st2, _) ← toEnd p st1
        let rr := r - c.entry
        let sr ← getSeg rr
        envCheck st2 sr
        let fcs' := fcs ++ rets.zipIdx.map fun (v, k) => (2 + args.length + k, FC.val (c.cell v.idx))
        p := (rr, 0); st := { st2 with frames := st2.frames.insert q fcs' }; moved := !rets.isEmpty
      | .callIf cv _ args =>
        let (q, oc, od, of, x) ← peekBranch p
        unless oc == c.cell cv.idx && 2 ≤ oc && oc < c.fsz && args.all (cellOk c ·.idx) do
          fail s!"callIf cond cell {oc}"
        match x.kind with
        | .call (.gp e) fq r =>
          unless (fq :: args.map (c.cell ·.idx)).all fun o => 2 ≤ o && o < c.fsz do fail s!"callIf frame {fq}"
          let fcs := (args.zipIdx.map fun (a, k) => (2 + k, FC.val (c.cell a.idx))) ++
            (c.envOf e).map (·, FC.self) ++ [(1, FC.fp), (0, FC.pc r)]
          if st.frames.contains fq then fail s!"frame cell {fq} reused"
          modify fun o => { o with sites := o.sites.push (args.map (·.idx), [], fq, r, none) }
          -- the setup is before the branch: re-pass with the frame known
          let (_, st2, _) ← toEnd p { st with frames := st.frames.insert fq fcs }
          let st2 := { st2 with cnt := bump st2.cnt 4 }
          unless cellK c st2 od && cellK c st2 of do fail s!"callIf jump K {od} {of}"
          -- the path not taken passes the rest of the branch's segment
          let sq ← getSeg q.1
          let st2 := { st2 with cnt := countRest sq (q.2 + 1) st2.cnt, uq := st2.uq ||| (1 <<< fq) }
          let rr := r - c.entry
          let sr ← getSeg rr
          envCheck st2 sr
          p := (rr, 0); st := st2; moved := false
          let _ := q
        | .jump (.gp _) (.fpg S) =>
          let nxt := (args.zipIdx.map fun (a, k) => (2 + k, FC.val (c.cell a.idx))) ++
            [(0, FC.hdr 0), (1, FC.hdr 1)] ++ (c.envOf (c.entry)).map (·, FC.fpg S)
          let (_, st2, _) ← toEnd p { st with next := nxt }
          let st2 := { st2 with cnt := bump st2.cnt 4 }
          unless cellK c st2 od && cellK c st2 of do fail s!"tail jump K {od} {of}"
          p := (q.1, q.2 + 1); st := st2
        | _ => throw ("callIf kind")
      | .ret _ =>
        let (_, st1, x?) ← toEnd p st
        if x?.isNone then fail "ret not at end"
        modify fun o => { o with best := maxL o.best st1.cnt }
        return none
  return some (p, st)

/-- `toEnd` for a `match`: the target cell registered from the table read before the items are
passed. -/
partial def toEndPeek (p : Pos) (st : St) (xv : Core.V) : M (Pos × St × Option GExit) := do
  let c ← read
  let s0 ← getSeg p.1
  let mut st := st
  match s0.exit.kind with
  | .jump (.cell t) _ =>
    let base := s0.items.toList.findSome? fun
      | .ins (.instr _ (.deref o1 o2 o3 .cell)) => if o3 == t then some (o1, o2) else none
      | _ => none
    match base with
    | some (o1, o2) =>
      unless o1 == c.cell xv.idx do fail s!"match selector {o1}"
      modify fun o => { o with arms := o.arms.push (xv.idx, t, o2) }
      st := { st with targets := st.targets.insert t (o1, o2) }
    | none => fail s!"match base {t}"
  | _ => fail "match kind"
  toEnd p st
end

end CompletenessWalk

/-- Static plumbing of a function: its non-value cells' contents. -/
def plumbOf (f : CompiledFunction) (F : GFacts) (vcells : Std.HashSet ℕ) (pows : Std.HashMap ℕ ℕ)
    (constCell : ℕ → (ℕ × ℕ) → Bool) :
    Std.HashMap ℕ CompletenessWalk.PC × List String := Id.run do
  let code := f.code.toArray
  let mut m : Std.HashMap ℕ CompletenessWalk.PC := {}
  let mut errs : List String := []
  let put (m : Std.HashMap ℕ CompletenessWalk.PC) (o : ℕ) (v : CompletenessWalk.PC) : Std.HashMap ℕ CompletenessWalk.PC × Option String :=
    match m.get? o with
    | some v' => if v' == v then (m, none) else (m, some s!"{f.name}: plumbing conflict at {o}")
    | none => (m.insert o v, none)
  for (o, _) in F.env do
    let (m', e) := put m o (.fpg 0); m := m'; if let some e := e then errs := e :: errs
  let mut sets : Std.HashMap ℕ (List (ℕ × ℕ)) := {}
  for ins in code do
    match ins with
    | .set o k0 k1 => sets := sets.insert o (((sets.get? o).getD []).insert (k0, k1))
    | _ => pure ()
  for (o, ks) in sets.toList do
    match ks with
    | [l] => if !vcells.contains o || constCell o l then
        let (m', e) := put m o (.k l); m := m'; if let some e := e then errs := e :: errs
    | _ => if !vcells.contains o then errs := s!"{f.name}: several SETs at non-value cell {o}" :: errs
  -- the next frame `MUL nfp = self · g^S`, and bounces
  for i in [0:code.size] do
    match code[i]! with
    | .mul a b c => if !vcells.contains c then
        match m.get? a, m.get? b with
        | some (.fpg e1), some (.k (k0, 0)) =>
          match (if k0 == 1 then some 0 else pows.get? k0) with
          | some e2 => let (m', e) := put m c (.fpg (e1 + e2)); m := m'; if let some e := e then errs := e :: errs
          | none => pure ()
        | _, _ => pure ()
    | .deref h 0 0 .fp =>
      match code[i + 1]? with
      | some (.deref h' 0 x .cell) => if h' == h then
          let (m', e) := put m h (.fpg x); m := m'; if let some e := e then errs := e :: errs
          let (m', e) := put m x (.fpg 0); m := m'; if let some e := e then errs := e :: errs
      | _ => pure ()
    | _ => pure ()
  return (m, errs)

end GuestCert

/-! ## The sharing check's certificate

`ShareX.tabs` computes a function's local sharing certificate (`BytecodeLevel.ShareL.Tabs`): each value's
home (its first occurrence, the values being numbered in that order), each shared value's
justification at its home (a root, an `eq`, a fixed constant, an anchored constant, a key), its
neighbours at its cell in home order, each cell's owner, the anchors the justifications cite, the
arms' ends; and the pieces a large function's walk is checked in. The kernel's check
(`BytecodeLevel.ShareL.shareCheckL`) rechecks all of it, so nothing here is trusted. -/

namespace GuestCert
namespace ShareX

/-- A statement's own values, in numbering order (`BytecodeLevel.ShareL.ownVals`). -/
def ownVals : Core.Stmt → List Core.V
  | .atom a => a.vals
  | .ite c _ _ => [c]
  | .match_ x _ => [x]
  | .call _ args rets => args ++ rets
  | .callIf c _ args => c :: args
  | .dispatch x _ args rets => x :: (args ++ rets)
  | .ret vs => vs

mutual
/-- The positions a statement takes (`Local.size`). -/
partial def size : Core.Stmt → ℕ
  | .ite _ z n => sizeL z + sizeL n + 1
  | .match_ _ arms => arms.foldl (fun k a => k + sizeL a) 0 + 1
  | _ => 1

partial def sizeL (ss : List Core.Stmt) : ℕ := ss.foldl (fun k s => k + size s) 0
end

mutual
/-- What the walk of a statement costs: its subtree's occurrences and statements. -/
partial def cost (s : Core.Stmt) : ℕ :=
  (ownVals s).length + 1 + match s with
    | .ite _ z n => costL z + costL n
    | .match_ _ arms => arms.foldl (fun k a => k + costL a) 0
    | _ => 0

partial def costL (ss : List Core.Stmt) : ℕ := ss.foldl (fun k s => k + cost s) 0
end

mutual
/-- The arms a statement's subtree starts. -/
partial def armsN : Core.Stmt → ℕ
  | .ite _ z n => 2 + armsL z + armsL n
  | .match_ _ arms => arms.foldl (fun k a => k + 1 + armsL a) 0
  | _ => 0

partial def armsL (ss : List Core.Stmt) : ℕ := ss.foldl (fun k s => k + armsN s) 0
end

/-- An event of the walk, in pre-order: a statement at a position, in its context (block end,
branch, arm start); entering or leaving an arm. -/
inductive Ev where
  | stmt (q : ℕ) (s : Core.Stmt) (e t a : ℕ)
  | enter
  | leave

/-- The events of block `ss` from position `p` in context `(e, t, a)`, and the arms' ends in the
order the arms start. -/
partial def visit (ss : List Core.Stmt) (p e t a : ℕ) (acc : Array Ev × Array ℕ) : Array Ev × Array ℕ := Id.run do
  let mut acc := acc
  let mut p := p
  for s in ss do
    acc := (acc.1.push (.stmt p s e t a), acc.2)
    match s with
    | .ite _ z n =>
      let e1 := p + 1 + sizeL z
      acc := visit z (p + 1) e1 p (p + 1) (acc.1.push .enter, acc.2.push e1)
      let e2 := e1 + sizeL n
      acc := visit n e1 e2 p e1 ((acc.1.push .leave).push .enter, acc.2.push e2)
      acc := (acc.1.push .leave, acc.2)
    | .match_ _ arms =>
      let mut a1 := p + 1
      for b in arms do
        let e1 := a1 + sizeL b
        acc := visit b a1 e1 p a1 (acc.1.push .enter, acc.2.push e1)
        acc := (acc.1.push .leave, acc.2)
        a1 := e1
    | _ => pure ()
    p := p + size s
  return acc

def kRoot : ℕ := 0
def kEq : ℕ := 1
def kConstK : ℕ := 2
def kConstA : ℕ := 3
def kKey : ℕ := 4

/-- The constant operand `i` of an atom is given (`BytecodeLevel.ShareL.constAt`). -/
def constAt (a : Core.Atom) (i : ℕ) : Option (ℕ × ℕ) :=
  match a with
  | .const _ x => if i == 0 then some (limbNat x 0, limbNat x 1) else none
  | .assertNe _ _ _ => if i == 2 then some (1, 0) else none
  | _ => none

/-- The value operand `i` of a `copy` or `assert ==` equals (`BytecodeLevel.ShareL.eqAt`). -/
def eqAt (a : Core.Atom) (i : ℕ) : Option Core.V :=
  match a with
  | .copy d s => if i == 0 then some s else if i == 1 then some d else none
  | .assertEq x y => if i == 0 then some y else if i == 1 then some x else none
  | _ => none

/-- The key operand `i` of an atom is the output of (`BytecodeLevel.ShareL.keyAt`). -/
def keyAt (a : Core.Atom) (i : ℕ) : Option (ℕ × List Core.V) :=
  match a with
  | .add d x y => if i == 0 then some (0, [x, y]) else if i == 1 then some (0, [d, y])
      else if i == 2 then some (0, [d, x]) else none
  | .mul _ x y => if i == 0 then some (1, [x, y]) else none
  | .load _ p off => if i == 0 then some (off + 56, [p]) else none
  | .keccak ins outs inOdd outOdd =>
      if ins.length ≤ i && i - ins.length < outs.length then
        some (BytecodeLevel.keccakOp (i - ins.length) inOdd outOdd, ins) else none
  | _ => none

/-- A table of `w`-bit lanes in blocks of `2^b`, groups of `2^c` blocks (`BytecodeLevel.ShareL.tget`). -/
def tableText (vals : Array ℕ) (w b c : ℕ) : String := Id.run do
  let B := 1 <<< b
  let mut blocks : Array String := #[]
  for k in [0:(vals.size + B - 1) / B] do
    let mut n := 0
    for i in [0:B] do
      n := n ||| (vals.getD (k * B + i) 0 <<< (w * i))
    blocks := blocks.push (if n == 0 then "0" else s!"nat_hex% \"{LayoutGen.hexOf n}\"")
  let G := 1 <<< c
  return "[" ++ ", ".intercalate ((List.range ((blocks.size + G - 1) / G)).map fun g =>
    "[" ++ ", ".intercalate (blocks.extract (g * G) (g * G + G)).toList ++ "]") ++ "]"

/-- A home: position, operand, block end, branch, arm start; at a statement or not (the
parameters). -/
structure Home where
  q : ℕ
  i : ℕ
  e : ℕ
  t : ℕ
  a : ℕ
  atStmt : Bool
  deriving Inhabited

/-- An anchor: position, block end, cell, operand, operation, constant or not, input cells,
constant limbs. -/
structure Anchor where
  p : ℕ
  e : ℕ
  cell : ℕ
  j : ℕ
  op : ℕ
  isConst : Bool
  ins : List ℕ
  k : ℕ × ℕ
  deriving Inhabited

/-- A piece of a large function's walk (`BytecodeLevel.ShareL.segL`, `segHead`, `segArms`): statements
`[a, b)` of the body (`kind = 0`), the own step of `match` `m` of the body at position `t` (`1`),
its arms `[a, b)` (`2`); from position, value, anchor and arm end `s0` to `s1`. -/
structure Piece where
  kind : ℕ
  m : ℕ
  t : ℕ
  a : ℕ
  b : ℕ
  s0 : ℕ × ℕ × ℕ × ℕ
  s1 : ℕ × ℕ × ℕ × ℕ
  cost : ℕ
  deriving Inhabited

/-- A function's sharing certificate: its definitions (`shareTabs`), the walk's cost and the
once-per-function part's, the values the parameters name first, the walk's end (statement,
position, values, anchors, arm ends), the pieces of a large function's walk (none for a small
one). -/
structure Out where
  text : String
  cost : ℕ
  statCost : ℕ
  n0 : ℕ
  fin : ℕ × ℕ × ℕ × ℕ × ℕ
  pieces : List Piece

/-- The most a piece of a walk costs (`cost`). -/
def pieceCost : ℕ := 32000

/-- The once-per-function part's cost beyond its values and fixed cells, in `cost`'s units. -/
def staticBase : ℕ := 50

/-- **A function's sharing certificate**: core IR `cf`, its values' cells `locs`, its fixed cells
`stat`. -/
def tabs (name : String) (cf : Core.Fn) (locs : Array ℕ) (stat : List (ℕ × CompletenessWalk.PC)) : Except String Out := do
  let cell (v : ℕ) : ℕ := locs.getD v 0
  let mut cnt : Std.HashMap ℕ ℕ := {}
  for c in locs do
    if 2 ≤ c then cnt := cnt.insert c (cnt.getD c 0 + 1)
  let statList := stat.filterMap fun (o, pc) => match pc with
    | .k l => some (o, l)
    | .fpg _ => none
  let statk : Std.HashMap ℕ (ℕ × ℕ) := statList.foldl (fun m (o, l) => m.insert o l) {}
  let statIdx : Std.HashMap ℕ ℕ := statList.zipIdx.foldl (fun m ((o, _), n) => m.insert o n) {}
  let shared (v : ℕ) : Bool := let c := cell v; 2 ≤ c && (cnt.getD c 0 > 1 || statk.contains c)
  let E := 1 + sizeL cf.body
  let (evs, ends) := visit cf.body 1 E 0 0 (#[], #[])
  -- homes, by the next number
  let mut homes : Array Home := #[]
  for (v, i) in cf.params.zipIdx do
    if v.idx == homes.size then homes := homes.push ⟨0, i, E, 0, 0, false⟩
    else if v.idx > homes.size then throw s!"{name}: parameter {v.idx} out of order"
  for ev in evs do
    if let .stmt q s e t a := ev then
      for (v, i) in (ownVals s).zipIdx do
        if v.idx == homes.size then homes := homes.push ⟨q, i, e, t, a, true⟩
        else if v.idx > homes.size then throw s!"{name}: value {v.idx} out of order at {q}"
  unless homes.size == locs.size do throw s!"{name}: {homes.size} values named, {locs.size} cells"
  -- each shared cell's values in home order (the numbering's)
  let mut byCell : Std.HashMap ℕ (Array ℕ) := {}
  for v in [0:locs.size] do
    if shared v then byCell := byCell.insert (cell v) ((byCell.getD (cell v) #[]).push v)
  let mut sidx : Std.HashMap ℕ ℕ := {}
  let mut prev : Std.HashMap ℕ ℕ := {}
  let mut next : Std.HashMap ℕ ℕ := {}
  let mut head : Std.HashMap ℕ ℕ := {}
  for c in (byCell.toList.map (·.1)).mergeSort (· ≤ ·) do
    let vs := byCell.getD c #[]
    for k in [0:vs.size] do
      let v := vs[k]!
      sidx := sidx.insert v sidx.size
      if k > 0 then prev := prev.insert v vs[k - 1]!
      if k + 1 < vs.size then next := next.insert v vs[k + 1]!
      head := head.insert v vs[0]!
  -- justifications, with the anchors of the blocks around each home
  let rootOk (v : ℕ) (h : Home) : Bool :=
    !statk.contains (cell v) && match prev.get? v with
      | none => true
      | some p => h.t + 1 ≤ homes[head.getD v v]!.q && homes[p]!.q < h.a
  let mut kind : Std.HashMap ℕ ℕ := {}
  let mut aux : Std.HashMap ℕ ℕ := {}
  let mut anchors : Array Anchor := #[]
  let mut scope : Array (Array ℕ) := #[#[]]
  for v in [0:locs.size] do
    if shared v && !homes[v]!.atStmt then
      unless rootOk v homes[v]! do throw s!"{name}: parameter {v} not first at its cell"
      kind := kind.insert v kRoot
  for ev in evs do
    match ev with
    | .enter => scope := scope.push #[]
    | .leave => scope := scope.pop
    | .stmt q s e _ _ =>
      let vs := ownVals s
      let atom := match s with
        | .atom a => some a
        | _ => none
      let hs := vs.zipIdx.filter fun (v, i) =>
        shared v.idx && homes[v.idx]!.atStmt && homes[v.idx]!.q == q && homes[v.idx]!.i == i
      for (v, _) in hs do
        if rootOk v.idx homes[v.idx]! then kind := kind.insert v.idx kRoot
      for (v, i) in hs do
        if kind.contains v.idx then continue
        -- `kind` passed, not captured: a closure holding it would make each `insert` below copy it
        let known (kind : Std.HashMap ℕ ℕ) (w : ℕ) : Bool :=
          if !shared w then 2 ≤ cell w
          else homes[w]!.q < q || (homes[w]!.q == q && (kind.get? w == some kRoot || homes[w]!.i < i))
        let c := cell v.idx
        let mut done := false
        if let some a := atom then
          if let some u := eqAt a i then
            if shared u.idx && cell u.idx == c && known kind u.idx then
              kind := kind.insert v.idx kEq
              done := true
          if let some y := constAt a i then
            if !done && statk.get? c == some y then
              kind := kind.insert v.idx kConstK
              aux := aux.insert v.idx (statIdx.getD c 0)
              done := true
            if !done then
              for fr in scope do
                for k in fr do
                  let A := anchors[k]!
                  if !done && A.isConst && A.cell == c && A.k == y then
                    kind := kind.insert v.idx kConstA
                    aux := aux.insert v.idx k
                    done := true
          if let some (op, ins) := keyAt a i then
            if !done && ins.all fun w => 2 ≤ cell w.idx && known kind w.idx then
              let kc := BytecodeLevel.keyCells op (ins.map fun w => cell w.idx)
              for fr in scope do
                for k in fr do
                  let A := anchors[k]!
                  if !done && !A.isConst && A.cell == c && A.op == op && A.ins == kc then
                    kind := kind.insert v.idx kKey
                    aux := aux.insert v.idx k
                    done := true
        unless done do throw s!"{name}: value {v.idx} at position {q} has no justification"
      -- the anchors this statement makes
      if let some a := atom then
        for (w, j) in vs.zipIdx do
          let c := cell w.idx
          if c < 2 || !shared w.idx then continue
          if let some y := constAt a j then
            anchors := anchors.push ⟨q, e, c, j, 0, true, [], y⟩
            scope := scope.modify (scope.size - 1) (·.push (anchors.size - 1))
          if let some (op, ins) := keyAt a j then
            if ins.all fun x => 2 ≤ cell x.idx then
              anchors := anchors.push ⟨q, e, c, j, op, false, BytecodeLevel.keyCells op (ins.map fun x => cell x.idx), (0, 0)⟩
              scope := scope.modify (scope.size - 1) (·.push (anchors.size - 1))
  -- the anchors cited, renumbered in order
  let cites (v : ℕ) : Bool := kind.get? v == some kConstA || kind.get? v == some kKey
  let used := ((aux.toList.filter fun (v, _) => cites v).map (·.2)).eraseDups.mergeSort (· ≤ ·)
  let ren : Std.HashMap ℕ ℕ := used.zipIdx.foldl (fun m (k, n) => m.insert k n) {}
  let usedA := used.toArray.map (anchors[·]!)
  -- the lanes' fields fit their widths
  let maxCell := locs.foldl max (stat.foldl (fun m (o, _) => max m o) 0)
  let over (what : String) (x w : ℕ) : Except String Unit :=
    if x < 2 ^ w then pure () else throw s!"{name}: {what} {x} past {w} bits in the sharing certificate"
  over "position" E 18
  over "value" (locs.size + 1) 18
  over "cell" maxCell 16
  over "operand" (homes.foldl (fun m h => max m h.i) 0) 8
  over "aux" (max statList.length usedA.size) 20
  for A in usedA do
    unless (usedA.filter (·.p == A.p)).size ≤ BytecodeLevel.ShareL.anchorFuel do
      throw s!"{name}: more than {BytecodeLevel.ShareL.anchorFuel} anchors at position {A.p}"
    over "anchor operand" A.j 8
    over "anchor operation" A.op 16
    over "anchor inputs" (BytecodeLevel.packCells A.ins) 224
  -- the tables, each lane's fields at the bits `BytecodeLevel.ShareL.Tabs` documents and its accessors read
  -- (`vCell`, `vSh`, `vHp`, `vHj`, `vSe`; `sCell` … `sAux`; `aP` … `aK1`; `tO`, `tK0`, `tK1`)
  let vl := (Array.range locs.size).map fun v => match sidx.get? v with
    | none => cell v
    | some si => let h := homes[v]!
      cell v ||| ((si + 1) <<< 16) ||| (h.q <<< 34) ||| (h.i <<< 52) ||| (h.e <<< 60)
  let mut sl : Array ℕ := Array.replicate sidx.size 0
  for (v, si) in sidx.toList do
    let h := homes[v]!
    let x := if cites v then ren.getD (aux.getD v 0) 0 else aux.getD v 0
    let lk (m : Std.HashMap ℕ ℕ) : ℕ := match m.get? v with
      | some p => p + 1
      | none => 0
    sl := sl.set! si (cell v ||| (h.q <<< 16) ||| (h.i <<< 34) ||| (kind.getD v kRoot <<< 60) |||
      (lk prev <<< 63) ||| (lk next <<< 81) ||| (homes[head.getD v v]!.q <<< 99) ||| (x <<< 117))
  let mut ot : Array ℕ := Array.replicate (maxCell + 1) 0
  for v in [0:locs.size] do
    let c := cell v
    if c < 2 then continue
    ot := ot.set! c (if shared v then (if statk.contains c then 3 else 2) ||| ((head.getD v v + 1) <<< 2) else 4 * v + 1)
  for (o, _) in statList do
    if ot[o]! == 0 then ot := ot.set! o 3
  let st := statList.toArray.map fun (o, (k0, k1)) => o ||| (k0 <<< 16) ||| (k1 <<< 80)
  let an := usedA.map fun A =>
    A.p ||| (A.e <<< 18) ||| (A.cell <<< 36) ||| (A.j <<< 52) ||| (A.op <<< 60) ||| (A.isConst.toNat <<< 76) |||
      (if A.isConst then (A.k.1 <<< 304) ||| (A.k.2 <<< 368) else BytecodeLevel.packCells A.ins <<< 80)
  let text :=
    s!"/-- `{name}`'s sharing certificate: by value (`BytecodeLevel.ShareL.Tabs`). -/\n" ++
    s!"noncomputable def shareVl : List (List ℕ) := {tableText vl 80 8 5}\n\n" ++
    s!"/-- `{name}`'s sharing certificate: by shared value. -/\n" ++
    s!"noncomputable def shareSl : List (List ℕ) := {tableText sl 144 6 5}\n\n" ++
    s!"/-- `{name}`'s sharing certificate: by cell. -/\n" ++
    s!"noncomputable def shareOt : List (List ℕ) := {tableText ot 24 8 5}\n\n" ++
    s!"/-- `{name}`'s sharing certificate: the fixed constants. -/\n" ++
    s!"noncomputable def shareSt : List (List ℕ) := {tableText st 160 6 5}\n\n" ++
    s!"/-- `{name}`'s sharing certificate: the anchors. -/\n" ++
    s!"noncomputable def shareAn : List (List ℕ) := {tableText an 432 4 5}\n\n" ++
    s!"/-- `{name}`'s sharing certificate: the arms' ends. -/\n" ++
    s!"noncomputable def shareEnds : List ℕ := data% {listText (ends.toList.map toString)}\n\n" ++
    s!"/-- `{name}`'s sharing certificate. -/\n" ++
    s!"noncomputable def shareTabs : BytecodeLevel.ShareL.Tabs :=\n  ⟨shareVl, shareSl, shareOt, shareSt, shareAn, {st.size}, {an.size}, {locs.size}, {E}, shareEnds⟩\n\n"
  -- the walk's state before position `p` with arm end `x`: the values and anchors homed before
  let homeQ := homes.map (·.q)
  let stAt (p x : ℕ) : ℕ × ℕ × ℕ × ℕ :=
    (p, (homeQ.filter (· < p)).size, (usedA.filter (·.p < p)).size, x)
  let total := costL cf.body
  let body := cf.body.toArray
  let mut pieces : Array Piece := #[]
  if total > pieceCost then
    let mut pos : Array ℕ := #[1]
    let mut eix : Array ℕ := #[0]
    for s in body do
      pos := pos.push (pos.back! + size s)
      eix := eix.push (eix.back! + armsN s)
    let split (s : Core.Stmt) : Bool := match s with
      | .match_ _ arms => cost s > pieceCost && arms.length > 1
      | _ => false
    let mut m := 0
    while m < body.size do
      if let .match_ _ arms := body[m]! then
        if split body[m]! then
          let t := pos[m]!
          pieces := pieces.push ⟨1, m, t, 0, 0, stAt t eix[m]!, stAt (t + 1) eix[m]!, (ownVals body[m]!).length + 1⟩
          let arms := arms.toArray
          let mut a := 0
          let mut pa := t + 1
          let mut ea := eix[m]!
          while a < arms.size do
            let mut b := a
            let mut c := 0
            let mut pb := pa
            let mut eb := ea
            while b < arms.size && (b == a || c + costL arms[b]! ≤ pieceCost) do
              c := c + costL arms[b]!
              pb := pb + sizeL arms[b]!
              eb := eb + 1 + armsL arms[b]!
              b := b + 1
            pieces := pieces.push ⟨2, m, t, a, b, stAt pa ea, stAt pb eb, c⟩
            a := b
            pa := pb
            ea := eb
          m := m + 1
          continue
      let mut b := m
      let mut c := 0
      while b < body.size && (b == m || (c + cost body[b]! ≤ pieceCost && !split body[b]!)) do
        c := c + cost body[b]!
        b := b + 1
      pieces := pieces.push ⟨0, 0, 0, m, b, stAt pos[m]! eix[m]!, stAt pos[b]! eix[b]!, c⟩
      m := b
  return ⟨text, total, locs.size / 4 + stat.length + staticBase, (homeQ.filter (· < 1)).size,
    (body.size, E, locs.size, usedA.size, ends.size), pieces.toList⟩

/-- A piece's theorem, `shareS{k}`. -/
def pieceText (fname core : String) (k : ℕ) (pc : Piece) : String :=
  let (p, n, a, e) := pc.s0
  let (p', n', a', e') := pc.s1
  let cx := "⟨shareK.T.e, 0, 0⟩"
  s!"/-- `{fname}`'s sharing walk, piece {k}. -/\ntheorem shareS{k} : " ++ (match pc.kind with
    | 0 => s!"BytecodeLevel.ShareL.segL shareK {core}.body {cx} {pc.a} {pc.b} {p} ({n}, {a}) {e} {p'} ({n'}, {a'}) {e'}"
    | 1 => s!"BytecodeLevel.ShareL.segHead shareK {core}.body {cx} {pc.m} {p} ({n}, {a}) ({n'}, {a'})"
    | _ => s!"BytecodeLevel.ShareL.segArms shareK {core}.body {pc.m} {pc.t} {pc.a} {pc.b} {p} ({n}, {a}) {e} {p'} ({n'}, {a'}) {e'}") ++
    " = true := by\n  decide +kernel\n\n"

/-- The proof of the body's walk from its pieces' theorems (`BytecodeLevel.ShareL.segL_join`,
`segArms_join`, `seg_match`). -/
def joinText (pieces : List Piece) : String := Id.run do
  let le := "(by decide)"
  let ps := pieces.toArray
  let mut top : Array String := #[]
  let mut k := 0
  while k < ps.size do
    let pc := ps[k]!
    if pc.kind == 1 then
      let mut arms := ""
      let mut l := k + 1
      while l < ps.size && ps[l]!.kind == 2 && ps[l]!.m == pc.m do
        arms := if arms.isEmpty then s!"shareS{l}" else s!"(BytecodeLevel.ShareL.segArms_join {arms} shareS{l} {le} {le})"
        l := l + 1
      top := top.push s!"(BytecodeLevel.ShareL.seg_match shareS{k} {arms} (by decide +kernel))"
      k := l
    else
      top := top.push s!"shareS{k}"
      k := k + 1
  return top.toList.tail.foldl (fun acc t => s!"(BytecodeLevel.ShareL.segL_join {acc} {t} {le} {le})") (top[0]?.getD "")

end ShareX
end GuestCert

namespace GuestCert

/-- The functions whose top-level `match`es have their arms counted separately (`Data.cplArms`). -/
def armedKeys : List String := ["main_loop2"]

/-- A function's call sites `(args, rets, q, r, target)`, table jumps and chained `match`es, as its
`BytecodeLevel.Plumb` lists them. -/
structure PlumbD where
  sites : List (List ℕ × List ℕ × ℕ × ℕ × ℕ) := []
  arms : List (ℕ × ℕ × ℕ) := []
  chains : List (ℕ × ℕ × List ℕ × ℕ × ℕ) := []
  deriving Inhabited

/-- The completeness data of function `j`: the fixed cells, call sites, table jumps, temporaries
and runs, as a `BytecodeLevel.Plumb` literal; fails if the completeness walk does. -/
def plumbOfFn (T : Tables) (fns : Array CompiledFunction) (selfByEntry : Std.HashMap ℕ (List ℕ))
    (expTable : Std.HashMap ℕ ℕ) (armedFns : List String) (j : ℕ) (cf : Core.Fn) (locs : List ℕ) (segs : Array GSeg)
    (fsz : ℕ) : Except String (String × List (ℕ × CompletenessWalk.PC) × List (ℕ × ℕ) × List (ℕ × ℕ) ×
      Array (ℕ × List (List ℕ)) × Std.HashMap ℕ (ℕ × List ℕ) × PlumbD) := do
  let f := fns[j]!
  let F := factsOf T f (j == 1)
  let vcells : Std.HashSet ℕ := locs.foldl (·.insert ·) {}
  let locA := locs.toArray
  let fm := firsts (fun v => locA.getD v.idx 0) {} cf.body
  let byCell : Std.HashMap ℕ (List ℕ) := locs.zipIdx.foldl (fun m (c, v) => m.insert c (v :: m.getD c [])) {}
  -- a cell of constants `l`, and of loads the compiler put there as reading the same address as
  -- one of them (the sharing check proves each load's value the constant)
  let constCell (o : ℕ) (l : ℕ × ℕ) : Bool :=
    (byCell.getD o []).any (fun v => match fm.get? v with
      | some (k, _, imm, _) => k == "const" && imm == toString l
      | none => false) &&
    (byCell.getD o []).all fun v => match fm.get? v with
      | some (k, _, imm, _) => (k == "const" && imm == toString l) || k == "load"
      | none => true
  let (plumb, errs) := plumbOf f F vcells T.pows constCell
  unless errs.isEmpty do throw s!"{errs}"
  -- cells past the frame are the next iteration's; those holding its frame pointer `fp·g^fsz` (its self
  -- cells, where a loop helper computes it) are listed apart (`Plumb.nxt`)
  let nxt := ((plumb.toList.filter fun (o, pc) => fsz ≤ o && pc == .fpg fsz).map (·.1)).mergeSort
  let plumb := plumb.filter fun o _ => o < fsz
  let segMap := segs.foldl (fun m s => m.insert s.start s) ({} : Std.HashMap ℕ GSeg)
  let cell (v : ℕ) : ℕ := locA.getD v 0
  let ctx : CompletenessWalk.Ctx := ⟨f.name, cell, vcells, plumb, T.pows, segMap, f.entryPc, cf.params.length,
    j == 1, fun e => selfByEntry.getD e [], fsz, fun r => expTable.getD r 0,
    if armedFns.contains f.name then (cf.body.filterMap fun
      | .match_ v _ => some v.idx
      | _ => none).foldl (·.insert ·) {} else {}, CompletenessWalk.tailArgsOf cf⟩
  let st00 : CompletenessWalk.St := plumb.fold (fun st o pc => match pc with
    | .k l => if vcells.contains o then { st with know := st.know.insert o l, occ := st.occ.insert o } else st
    | _ => st) {}
  let st0 : CompletenessWalk.St := cf.params.foldl (fun st v => CompletenessWalk.nameV cell st v.idx) st00
  let (_, out) ← ((CompletenessWalk.block cf.body (0, 0) st0 (top := true)).run ctx).run {}
  unless out.fails.isEmpty do throw s!"completeness ({out.fails.size} fails): {out.fails.toList.take 12}"
  -- one site per key, its cells apart from the values and the fixed cells, and from each other
  let mut byKey : Std.HashMap (List ℕ × List ℕ) (ℕ × ℕ × Option ℕ) := {}
  let mut used : Std.HashSet ℕ := {}
  for (a, r, q, rp, tg) in out.sites do
    match byKey.get? (a, r) with
    | some x => if x != (q, rp, tg) then throw s!"{f.name}: site {a} {r} ambiguous"
    | none =>
      byKey := byKey.insert (a, r) (q, rp, tg)
      for c in q :: tg.toList do
        if vcells.contains c || plumb.contains c || used.contains c then
          throw s!"{f.name}: site cell {c} not apart"
        used := used.insert c
  let arms := out.arms.toList.eraseDups
  for (_, t, _) in arms do
    if vcells.contains t || plumb.contains t || used.contains t then
      throw s!"{f.name}: table cell {t} not apart"
    used := used.insert t
  -- a chained `match`'s targets: apart from the fixed cells, call sites and `match` targets
  -- (`BytecodeLevel.ChainApart`; they may be other arms' value cells)
  let chains := out.chains.toList
  let chainText (ch : ℕ × ℕ × List ℕ × ℕ × ℕ) : String :=
    s!"({ch.1}, {ch.2.1}, {listText (ch.2.2.1.map toString)}, {ch.2.2.2.1}, {ch.2.2.2.2})"
  let pcText : CompletenessWalk.PC → String
    | .k (k0, k1) => s!"(.k {k0} {k1})"
    | .fpg e => s!"(.fpg {e})"
  let stat := (plumb.toList.mergeSort (·.1 ≤ ·.1)).map fun (o, pc) => s!"({o}, {pcText pc})"
  let sites := (byKey.toList.mergeSort (fun a b => a.2.2.1 ≤ b.2.2.1)).map fun ((a, r), (q, rp, tg)) =>
    s!"⟨{listText (a.map toString)}, {listText (r.map toString)}, {q}, {rp}, {tg.getD 0}⟩"
  let atoms := allAtoms cf.body
  let tmps := atoms.flatMap fun
    | .rangeCheck _ _ t1 t2 _ => [t1, t2]
    | .touch t _ => [t]
    | _ => []
  let runs := (atoms.flatMap fun
    | .frameAddr _ run => run
    | _ => []).eraseDups
  let vc (v : Core.V) : String := s!"({v.idx}, {cell v.idx})"
  let tcells : Std.HashSet ℕ := (tmps ++ runs).foldl (fun h v => h.insert (cell v.idx)) {}
  for (_, _, ts, _, _) in chains do
    for t in ts do
      if plumb.contains t || used.contains t || tcells.contains t || t < 2 || fsz ≤ t then
        throw s!"{f.name}: chain target cell {t} not apart"
  -- no value a path through a chained `match`'s arm uses at that arm's target (`BytecodeLevel.chainWin`),
  -- by the values' cells here; the kernel's check reads them from each window's cells
  unless chains.isEmpty do
    let FA : Std.HashSet ℕ := chains.foldl (fun h ch => ch.2.2.1.foldl (·.insert ·) h) {}
    let body := cf.body.toArray
    for v in cf.params do
      if FA.contains (cell v.idx) then throw s!"{f.name}: parameter {v.idx} at a chain target"
    for s in [0:body.size] do
      match chains.find? (·.1 == s), body[s]! with
      | some ch, .match_ x arms =>
        if x != Core.V.n ch.2.1 || arms.length != ch.2.2.1.length then
          throw s!"{f.name}: chain at {s} not its match"
        if FA.contains (cell x.idx) then throw s!"{f.name}: selector {x.idx} at a chain target"
        for (a, t) in arms.zip ch.2.2.1 do
          for v in LeanVM.Guest.Memory.Stmt.usesList a do
            let c := cell v.idx
            if FA.contains c && (!ch.2.2.1.contains c || c == t) then
              throw s!"{f.name}: value {v.idx} of an arm of statement {s} at chain target {c}"
      | some _, _ => throw s!"{f.name}: chain at {s} not a match"
      | none, st =>
        for v in LeanVM.Guest.Memory.Stmt.uses st do
          if FA.contains (cell v.idx) then
            throw s!"{f.name}: value {v.idx} of statement {s} at chain target {cell v.idx}"
  let pmax := out.best
  let statL := plumb.toList.mergeSort (·.1 ≤ ·.1)
  let pd : PlumbD := ⟨(byKey.toList.mergeSort (fun a b => a.2.2.1 ≤ b.2.2.1)).map fun ((a, r), (q, rp, tg)) =>
    (a, r, q, rp, tg.getD 0), arms, chains⟩
  return (·, statL, tmps.map (fun v => (v.idx, cell v.idx)), runs.map (fun v => (v.idx, cell v.idx)),
    out.armCosts, out.entered, pd) <|
    s!"/-- `{f.name}`. -/
noncomputable def plumb{j} : BytecodeLevel.Plumb where
  stat := {listLines "    " stat}
  sites := {listText sites}
  arms := {listText (arms.map tripText)}
  tmps := {listText (tmps.map vc)}
  runs := {listText (runs.map vc)}
  pmax := {listText (pmax.map toString)}
" ++ (if chains.isEmpty then "" else s!"  chains := {listText (chains.map chainText)}
") ++ (if nxt.isEmpty then "" else s!"  nxt := {listText (nxt.map toString)}
")

end GuestCert

namespace GuestCert

/-! ## Files -/

def maxFile : ℕ := 800000

def header (mod what : String) : String :=
  s!"/-
  Guest.Data.{mod}

  Generated by `lake exe guest-cert` (guest/cli/GuestCert.lean); do not edit.
  {what}
-/

module

"


def preamble : String := "
namespace LeanVM.Guest.Data

open LeanVM.Guest LeanVM.Guest.Exec

set_option maxRecDepth 100000

@[expose] public section

"

def tail : String := "
end
end LeanVM.Guest.Data
"

/-- The levels of the power tree written out in `powTree`, its subtrees below them defined
apart (`powT{i}`), so that each is checked in a module of its own. -/
def powCut : ℕ := 6

/-- The top of a balanced tree over `ps`, the subtrees at depth `d` named `powT{i}` from `i`. -/
partial def powTop (ps : Array (ℕ × ℕ)) (d : ℕ) (i : ℕ) : String × List (Array (ℕ × ℕ)) :=
  if d == 0 then (s!"powT{i}", [ps])
  else if ps.isEmpty then (".leaf", [])
  else
    let m := ps.size / 2
    let (k, e) := ps[m]!
    let (l, ls) := powTop (ps.extract 0 m) (d - 1) i
    let (r, rs) := powTop (ps.extract (m + 1) ps.size) (d - 1) (i + ls.length)
    (s!"(.node {k} {e} {l} {r})", ls ++ rs)

/-- The proof of `powTree.OkW` from its subtrees', in the shape of `powTop`. -/
partial def powTopProof (ps : Array (ℕ × ℕ)) (d : ℕ) (i : ℕ) : String × ℕ :=
  if d == 0 then (s!"powT{i}_ok", 1)
  else if ps.isEmpty then ("trivial", 0)
  else
    let m := ps.size / 2
    let (l, nl) := powTopProof (ps.extract 0 m) (d - 1) i
    let (r, nr) := powTopProof (ps.extract (m + 1) ps.size) (d - 1) (i + nl)
    (s!"⟨by decide, gpowW_of_beq (by decide +kernel), {l}, {r}⟩", nl + nr)

/-- `g^(d·16^w)` for `w < 5`, `d < 16`. -/
def gtabText : String := Id.run do
  let mut rows : Array String := #[]
  let mut x : K := g
  for _ in List.range 5 do
    let mut row : Array String := #[]
    let mut y : K := 1
    for _ in List.range 16 do
      row := row.push (toString y.toBitVec.toNat)
      y := y * x
    rows := rows.push ("[" ++ ", ".intercalate row.toList ++ "]")
    x := y
  return "[" ++ ",\n  ".intercalate rows.toList ++ "]"

/-- `g^(s·d)` for `d < 1024`, in rows of 32 (`Pow.tabN`). -/
def gtabRowsText (s : K) : String := Id.run do
  let mut rows : Array String := #[]
  let mut y : K := 1
  for _ in List.range 32 do
    let mut row : Array String := #[]
    for _ in List.range 32 do
      row := row.push (toString y.toBitVec.toNat)
      y := y * s
    rows := rows.push ("[" ++ ", ".intercalate row.toList ++ "]")
  return "[" ++ ",\n  ".intercalate rows.toList ++ "]"

/-- The frame sizes, by compiled function index. -/
def framesFile (fsz : List ℕ) (jtSlots : ℕ) : String :=
  header "FrameSizes" "The frame size of each compiled function, by index." ++
  "public import Guest.ExecCore\n" ++ preamble ++
  "/-- Frame sizes by compiled function index (`__jump_tables` shares `main`'s frame): a loop\n" ++
  "helper's is where its tail call puts the next frame, any other's past every frame cell its\n" ++
  "code and certificate name. -/\n" ++
  s!"def frameSizes : List ℕ := {listText (fsz.map toString)}\n\n" ++
  "/-- `main`'s cells, below the jump table's slots (`BytecodeLevel.mainFrame`). -/\n" ++
  s!"abbrev mainCells : ℕ := {fsz.getD 1 0}\n\n" ++
  "/-- The jump table's slots, one `SET` of `__jump_tables` each (`BytecodeLevel.jtSets`). -/\n" ++
  s!"abbrev jtSlots : ℕ := {jtSlots}\n" ++ tail

/-- The digit tables of powers of `g`, the same for every program: `Pow.lean` imports them without the
guest's data. -/
def gtabFile : String :=
  header "GTab" "The digit tables of powers of `g`, the same for every program." ++
  "public import Guest.ExecCore\n" ++ preamble ++
  s!"/-- `g^(d·16^w)` at row `w`, column `d`, as bits. -/
def gtab : List (List ℕ) := {gtabText}

/-- `g^d` for `d < 1024`, at row `d / 32`, column `d % 32`, as bits. -/
def gtabLo : List (List ℕ) := {gtabRowsText g}

/-- `g^(1024·d)` for `d < 1024`, at row `d / 32`, column `d % 32`, as bits. -/
def gtabHi : List (List ℕ) := {gtabRowsText (g ^ 1024)}
" ++ tail

/-- The tables: the powers of `g` the guest names and the jump table. -/
def powsFile (T : Tables) : String :=
  let ps := (T.pows.toArray.qsort (·.1 < ·.1))
  let (top, subs) := powTop ps powCut 0
  let jt := trieLit ((T.jt.toList.mergeSort (·.1 ≤ ·.1)).map fun (s, e) => (s, toString e))
  header "Pows" "The powers of `g` the guest's constants name, and its jump table." ++
  "public import Guest.ExecCore\npublic import Guest.Data.GTab\n" ++ preamble ++
  String.join (subs.zipIdx.map fun (sub, i) =>
    s!"/-- Subtree {i} of `powTree`. -/\nnoncomputable def powT{i} : PowTree := {nodeLines (powTreeText sub)}\n\n") ++
  s!"/-- The powers of `g` the guest's `SET`s name, bits to exponent, a search tree. -/
noncomputable def powTree : PowTree := {top}

/-- The jump table: slot of `main`'s frame to the pc it holds (`__jump_tables`). -/
noncomputable def jtTrie : Trie ℕ := {jt}
" ++ tail

/-! ## The functions' own modules -/

/-- Compiled function `j`'s parts: its stable name (`Data.Names`), the module of its core IR, its
callees, the texts of its code (`codeText`) and certificate definitions, the modules of a large
certificate's cells, its signature's literal and its completeness and sharing data. -/
structure FnInfo where
  key : String
  coreMod : String
  callees : List ℕ
  code : String
  cert : String
  cellMods : List String
  sig : String
  /-- Its completeness and sharing data (`plumb`, `fs`). -/
  bytecodeData : String
  deriving Inhabited

def fnRoot : System.FilePath := "Guest/Fn"

def fnNs (key : String) : String := s!"LeanVM.Guest.Fn.«{key}»"

/-- The group holding pack `p`'s part of a family written by groups of packs (`scripts/genfiles.py`'s `pack_group`,
of its `GROUPS`). -/
def packGroup (p : String) : String := s!"G{packOf 8 p}"

/-- The glue module naming the index of the function whose core IR is module `m` (`CoreMode/GlueA/`, by the group of
the pack of its core: `scripts/core-mode/glue.py`). -/
def glueAOf (m : String) : String :=
  match (m.splitOn "«").drop 1 with
  | t :: _ => s!"Guest.CoreMode.GlueA.«{packGroup ((t.splitOn "»").headD "")}»"
  | [] => m

/-- The packs: a function's is `packOf packCount` of its stable name. -/
def packCount : ℕ := 64

def packRoot : System.FilePath := "Guest/Pack"

def packMod (dir m : String) : String := s!"Guest.Pack.«{dir}».{m}"

def packPath (dir m : String) : System.FilePath := packRoot / dir / (m ++ ".lean")

/-- The pack directory of function `key` by its hash. -/
def hashDir (key : String) : String := s!"P{packOf packCount key}"

def packHeader (dir m what : String) : String :=
  s!"/-
  {packMod dir m}

  Generated by `lake exe guest-cert` (guest/cli/GuestCert.lean); do not edit.
  {what}
-/

module

"

def coreRef (key : String) : String := s!"Fn.«{key}».core"

/-- The options of a module of generated data: its literals nest deeper than the default allows. -/
def dataOptions : String := "set_option maxRecDepth 100000\n\n"

/-- `s` with each numeral outside docstrings, string literals and instructions written `(nat_lit n)`,
which the elaborator takes as it is, without the `OfNat` instance a numeral costs (the readers of the
text undo it, `scripts/bridge-cert/data.py`'s `unlit`). An instruction's numerals stay as they are: there
the longer text costs more to parse than the instances save. -/
def natLits (s : String) : String :=
  "\n".intercalate ((s.splitOn "\n").map fun l =>
    if l.startsWith "/--" || l.startsWith "  (." then l else Id.run do
      let mut out := ""
      let mut num := ""
      let mut prev := ' '
      let mut inStr := false
      for c in l.toList do
        if inStr then
          out := out.push c
          inStr := c != '"'
        else if (c.isDigit && (!num.isEmpty || !(prev.isAlphanum || "_.«'".contains prev))) ||
            (!num.isEmpty && (c.isAlphanum)) then
          num := num.push c
        else
          if !num.isEmpty then
            out := out ++ s!"(nat_lit {num})"
            num := ""
          inStr := c == '"'
          out := out.push c
        prev := c
      return if num.isEmpty then out else out ++ s!"(nat_lit {num})")

def fnPreamble (key : String) : String :=
  s!"\nnamespace {fnNs key}\n\nopen LeanVM.Guest LeanVM.Guest.Exec\n\n" ++ dataOptions ++ "@[expose] public section\n\n"

def fnTail (key : String) : String := s!"\nend\nend {fnNs key}\n"

/-- The callees per list of a view (`viewList`): a proof that each is `glob`'s nests one term per
callee, past the elaborator's depth for a function of many callees. -/
def viewChunk : ℕ := 16

/-- Function `j`'s callees with their signatures, in lists of `viewChunk` appended: each callee by its index as the
glue names it (`CoreMode/GlueA/<pack>.lean`'s `Fn.«k».idx`, which its `Sig` module imports), not as a number. -/
def viewChunks (I : Array FnInfo) (j : ℕ) : List (List ℕ × String) :=
  let cs := I[j]!.callees
  ((List.range ((cs.length + viewChunk - 1) / viewChunk)).map fun k => (cs.drop (viewChunk * k)).take viewChunk).map
    fun l => (l, listLines "      " (l.map fun c => s!"(Fn.«{I[c]!.key}».idx, Fn.«{I[c]!.key}».sig)"))

def viewList (I : Array FnInfo) (j : ℕ) : String :=
  match viewChunks I j with
  | [] => "[]"
  | ls => "(" ++ " ++ ".intercalate (ls.map (·.2)) ++ ")"

/-- Function `j`'s view of the program: its callees' signatures, the jump table and the semantic
relations (`Check.Glob.ofSigs`). -/
def viewText (I : Array FnInfo) (j : ℕ) : String := s!"(Glob.ofSigs {viewList I j} Data.jtTrie globSem)"

/-- A copy of function `f`'s code, chunk by chunk as the statement's (`Data.functions`), built by
`data%` (`Guest/DataLit.lean`); only the kernel reads it, so it is not compiled. -/
def codeText (f : CompiledFunction) : String :=
  String.join (f.chunks.zipIdx.map fun (ch, k) =>
    s!"/-- `{f.name}`: chunk {k}. -/\nnoncomputable def c{k} : List OffsetInstruction := data% [\n  " ++
      ",\n  ".intercalate (ch.map instrText) ++ "]\n\n") ++
  s!"/-- `{f.name}`: pc {f.entryPc} to {f.entryPc + f.instructionCount - 1}. -/\n" ++
  "noncomputable def code : CompiledFunction :=\n" ++
  s!"  ⟨\"{f.name}\", {f.entryPc}, {f.instructionCount}, {listText ((List.range f.chunks.length).map (s!"c{·}"))}⟩\n\n"

/-! ## The checks -/

def checkedDir : System.FilePath := "Guest/Checked"

/-- The groups of a window that is one `match` of more than `bigArms` straight-line arms naming
more than `groupVals` values of the window: `(lo, hi, ranges)`, arms `lo ≤ k < hi` and arm `0`, the value
ranges of the window's cells they name (offsets in the window), each value the group names in a
range or below the window (`ins`), the arms of a group naming at most `gv` values on average
(`armGroup`). `[]` for any other window. -/
def splitOf (maxG : ℕ) (cf : Core.Fn) (start stop lo : ℕ) (ins : List ℕ) (gv : ℕ := groupVals) :
    List (ℕ × ℕ × List (ℕ × ℕ)) :=
  let isAtom : Core.Stmt → Bool := fun | .atom _ => true | _ => false
  match (cf.body.drop start).take (stop - start) with
  | [.match_ _ (a0 :: as)] =>
    let own (a : List Core.Stmt) : List ℕ := ((Check.stmtsVals a).map (·.idx)).filter (lo ≤ ·)
    let vals := (as.map fun a => (own a).length).foldl (· + ·) 0
    let armGroup := armGroup maxG gv vals as.length
    if as.length ≤ bigArms || vals ≤ groupVals || !(a0 :: as).all (·.all isAtom) then []
    else
      let span (vs : List ℕ) : Option (ℕ × ℕ) := match vs with
        | [] => none
        | v :: _ => some (vs.foldl min v, vs.foldl max v)
      let asA := as.toArray
      let a0r := span (own a0)
      let gs := (List.range ((as.length + armGroup - 1) / armGroup)).map fun k =>
        let glo := 1 + armGroup * k
        let ghi := min (glo + armGroup) (as.length + 1)
        -- the arms' own values, past those of arm `0` (the `match`'s results, named in every arm)
        let vs := ((List.range (ghi - glo)).flatMap fun e => own asA[glo - 1 + e]!).filter fun v =>
          match a0r with
          | some (_, b) => b < v
          | none => true
        let rs := (a0r.toList ++ (span vs).toList).map fun (a, b) => (a - lo, b - a + 1)
        (glo, ghi, rs)
      -- every value a group names: in a range or below the window, as `ins` has it
      let ok := gs.all fun (glo, ghi, rs) =>
        let vals := (Check.stmtsVals a0 ++ (List.range (ghi - glo)).flatMap fun e =>
          Check.stmtsVals asA[glo - 1 + e]!).map (·.idx)
        vals.all fun v => rs.any (fun (m, n) => lo + m ≤ v && v < lo + m + n) || ins.contains v
      if ok then gs else []
  | _ => []

/-- The cost of a function's windows past which its bundle is its own (`largeOf`): their instructions,
and `winFixed` each. -/
def maxChecked : ℕ := 6400

/-- A function with a window of more instructions has a bundle of its own. -/
def bigWin : ℕ := 2000

/-- What a window costs besides its instructions (`maxChecked`). -/
def winFixed : ℕ := 100

/-- A function with more windows has a bundle of its own. -/
def perFile : ℕ := 8

/-- The checks a pack's module of sharing checks (`Shared*`) holds at
most, within its budget: most are light, so the count binds and the module is mostly its import. -/
def packPerFile : ℕ := 24

/-- The subtrees of the power tree a module checks. -/
def powsPerFile : ℕ := 16

/-- Set at the top of a module of several kernel checks: elaborated asynchronously, a module of
several checks of the bytecode level's walks keeps the memory of each until the module ends. -/
def asyncOff : String := "set_option Elab.async false\n\n"

/-- `l` in consecutive chunks of at most `n`, each with the index of its first element. -/
def chunksOf {α : Type} (n : ℕ) (l : List α) : List (List α × ℕ) :=
  (List.range ((l.length + n - 1) / n)).map fun c => ((l.drop (n * c)).take n, n * c)

def checkedHeader (mod what : String) (root : String := "Guest.Checked") : String :=
  s!"/-
  {root}{if mod.isEmpty then "" else "." ++ mod}

  Generated by `lake exe guest-cert` (guest/cli/GuestCert.lean); do not edit.
  {what}
-/

module

"

def powName (k : ℕ) : String := if k < 10 then s!"Pow0{k}" else s!"Pow{k}"

/-- A proof of `motive j` for `j` from `lo` to `lo + n`, by halving the range, `lb : lo ≤ j` and
`ub : j < lo + n` named: `leaf k` at `j = k` (`at_of_bounds`). A branch per line, indented by `ind`:
Lean writes a reference's position in the `.ilean` by walking its line from the start, so a proof on
one line costs time quadratic in its length. -/
partial def okTree (motive : String) (leaf : ℕ → String) (lo n : ℕ) (lb ub : String) (ind := "  ") : String :=
  if n ≤ 1 then s!"(at_of_bounds (P := {motive}) {lb} {ub} {leaf lo})"
  else
    let m := lo + n / 2
    let sub := ind ++ "  "
    s!"(if hb{m} : j < {m} then\n{sub}{okTree motive leaf lo (n / 2) lb s!"hb{m}" sub}\n{ind}else\n{sub}" ++
      s!"{okTree motive leaf m (n - n / 2) s!"(Nat.le_of_not_lt hb{m})" ub sub})"

/-- The functions per declaration of an index's `∀ j` proofs (`okSplit`): one `okTree` over many
more times out in the elaborator. -/
def okBlock : ℕ := 256

/-- A theorem `thm : ∀ j, 1 ≤ j → j < nFns → hyps P j` for `j` from `1` to `n`, `leaf k` at
`j = k`: one theorem `thm_b` per `okBlock` functions (`okTree`), and `thm` from them by halving
the blocks. `leaf k` proves `hyps P k`; `intro` names the further hypotheses of `thm`, `args` passes
them on. -/
partial def okSplit (doc thm hyps P intro args : String) (leaf : ℕ → String) (n : ℕ) : String :=
  let nb := (n + okBlock - 1) / okBlock
  let lo (b : ℕ) : ℕ := 1 + b * okBlock
  let hi (b : ℕ) : ℕ := min (n + 1) (lo (b + 1))
  let blocks := String.join ((List.range nb).map fun b =>
    s!"theorem {thm}_{b} : ∀ j, {lo b} ≤ j → j < {hi b} → {hyps}{P} j := fun j h1 h2 ↦\n  " ++
      okTree s!"fun j ↦ {hyps}{P} j" leaf (lo b) (hi b - lo b) "h1" "h2" ++ "\n\n")
  let rec tree (b k : ℕ) : String :=
    if k ≤ 1 then s!"({thm}_{b} j (by omega) (by omega){args})"
    else s!"(if h : j < {lo (b + k / 2)} then {tree b (k / 2)} else {tree (b + k / 2) (k - k / 2)})"
  blocks ++ s!"/-- {doc} -/\n" ++
    s!"theorem {thm} : ∀ j, 1 ≤ j → j < nFns → {hyps}{P} j := fun j h1 h2 {intro}↦\n  " ++
    s!"have h2 : j < {n + 1} := h2\n  " ++ tree 0 nb

/-- The functions per module of the links to the program (`Checked/Fn*.lean`) and of what reads them by blocks
(`Checked/LocalPass*`, `BytecodeLevel/Shared/Fn*`, `BytecodeLevel/CplcFn/Fn*`): a module's imports cost more than a function's part. -/
def fnBlock : ℕ := 200

/-- The functions per module of the windows' static checks (`Checked/Static*.lean`): a few functions' checks take
gigabytes. -/
def staticBlock : ℕ := 100

/-- The functions per module of `Checked/Link*.lean`, a multiple of `fnBlock`. -/
def linkBlock : ℕ := 200

/-- Function `j`'s windows, but those of one `match` split by arms (`splitOf`), pass the budget
(`maxChecked`, `perFile`, a window over `bigWin`): its pack is its own. -/
def largeOf (wins : Array (ℕ × ℕ × ℕ)) (splits : Std.HashMap (ℕ × ℕ) (List (ℕ × ℕ × List (ℕ × ℕ))))
    (j : ℕ) : Bool :=
  let ws := wins.toList.filter fun (j', w, _) => j' == j && !splits.contains (j, w)
  ws.foldl (fun a (_, _, l) => a + l + winFixed) 0 > maxChecked || ws.length > perFile ||
    ws.any (·.2.2 > bigWin)

/-- The packs, `(directory, functions)`: a large function's own (`largeOf`), named after it, then the
others by the hash of their stable names (`hashDir`). Each module costs about a second to import,
so packs keep the number of modules near a constant, and a function changes its own pack only. -/
def packsOf (I : Array FnInfo) (wins : Array (ℕ × ℕ × ℕ))
    (splits : Std.HashMap (ℕ × ℕ) (List (ℕ × ℕ × List (ℕ × ℕ)))) : List (String × List ℕ) :=
  let js := (List.range I.size).drop 1
  let large := js.filter (largeOf wins splits)
  large.map (fun j => (I[j]!.key, [j])) ++
    ((List.range packCount).map fun k =>
      (s!"P{k}", js.filter fun j => !large.contains j && packOf packCount I[j]!.key == k)).filter
      (!·.2.isEmpty)

/-- Theorem `name`: function `j` is its bundle's code, core IR and certificate, its view giving its
callees `glob`'s signatures (`Check.Link`), each callee's signature `glob`'s (`Checked/Link*`), list
by list. -/
def linkThm (I : Array FnInfo) (name : String) (j : ℕ) : String :=
  let I_j := I[j]!
  let one (cs : List ℕ) : String :=
    cs.foldr (fun c t => s!"\n    (SigsOk.cons sig{c} rfl {t})") "SigsOk.nil"
  -- several lists: each suffix's proof stated first, so that `SigsOk.append` sees the lists
  let ls := viewChunks I j
  let suffix (k : ℕ) : String := "(" ++ " ++ ".intercalate ((ls.drop k).map (·.2)) ++ ")"
  let haves := if ls.length ≤ 1 then "" else
    String.join ((List.range ls.length).reverse.map fun k =>
      s!"  have h{k} : SigsOk {suffix k} :=" ++
        (if k + 1 == ls.length then one ls[k]!.1
          else s!"\n    SigsOk.append (l₁ := {ls[k]!.2}) (l₂ := {suffix (k + 1)})\n    {one ls[k]!.1} h{k + 1}") ++ "\n")
  let mem := match ls with
    | [] => "SigsOk.nil"
    | [(l, _)] => one l
    | _ => "h0"
  s!"theorem {name} : Link {j} {viewText I j}\n    Fn.«{I_j.key}».code {coreRef I_j.key} " ++
    s!"(Fn.«{I_j.key}».cert.withPows Data.powTree) :=\n" ++
    haves ++ s!"  Link.of code{j} core{j} cert{j} {mem}\n    (by decide +kernel)\n\n"

/-- The modules deciding the checks: each window's (`(function, window, instructions)`), over its
function's view of the program, in its pack's `Checked` (`packsOf`), a large function's in modules
of its own pack (`Pack/<name>/Checked{w}`, named after their first window), a window of one `match`
split by arms in modules of `Checked/`; the packs' data and signatures; each function as its pack
has it (`Checked/Link*`); the links of the windows over views to `WinOk` and each function's
`CheckOk` (`Checked/Fn*`), and each subtree of the power tree's checks; with the sharing data
(`bytecodeData`), each function's data as the bytecode level has it (`Checked/Link*`). -/
def checkedFiles (I : Array FnInfo) (packs : List (String × List ℕ)) (obl : List ℕ) (wins : Array (ℕ × ℕ × ℕ))
    (ps : Array (ℕ × ℕ)) (nPow : ℕ) (splits : Std.HashMap (ℕ × ℕ) (List (ℕ × ℕ × List (ℕ × ℕ))))
    (withBytecodeData : Bool) (static : Option (ℕ → Bool) := none) : List (System.FilePath × String) := Id.run do
  let fns := Data.functions.toArray
  -- a function cut in windows has its `CheckOk` from its windows'
  let cut (j : ℕ) : Bool := wins.any fun (j', w, _) => j' == j && w > 0
  let alone (j : ℕ) : Bool := largeOf wins splits j
  let dirOf (j : ℕ) : String := if alone j then I[j]!.key else hashDir I[j]!.key
  let bundleMod (j : ℕ) : String := packMod (dirOf j) "Bundle"
  let sigMod (j : ℕ) : String := packMod (hashDir I[j]!.key) "Sig"
  -- the packs: their functions' code and certificates
  let names (js : List ℕ) : String := match js with
    | [] => ""
    | [j] => s!"`{fns[j]!.name}`"
    | j :: js => s!"`{fns[j]!.name}` and {js.length} more"
  let packFiles := packs.flatMap fun (dir, js) =>
    let bundle := packHeader dir "Bundle"
        s!"The code, certificates and completeness and sharing data of compiled functions {names js}." ++
      "public import Guest.Check\npublic import Guest.BytecodeLevel.Types\nmeta import Guest.DataLit\n" ++
      String.join (js.flatMap fun j => I[j]!.cellMods.map fun m => s!"public import {m}\n") ++ "\n" ++
      String.join (js.map fun j =>
        let k := I[j]!.key
        s!"namespace {fnNs k}\n\nopen LeanVM.Guest LeanVM.Guest.Exec\n\n" ++ dataOptions ++
          "@[expose] public section\n\n" ++ natLits (I[j]!.code ++ I[j]!.cert ++ I[j]!.bytecodeData) ++ s!"\nend\nend {fnNs k}\n\n")
    [(packPath dir "Bundle", bundle)]
  -- the signatures, by hash
  let sigPacks := (List.range packCount).filterMap fun k =>
    let js := ((List.range I.size).drop 1).filter fun j => packOf packCount I[j]!.key == k
    if js.isEmpty then none else
    let dir := s!"P{k}"
    -- the entry by its stable name (`CoreMode/GlueE/`'s `Fn.«k».entry`, the glue), not as a number
    let sigText (j : ℕ) : String :=
      let lit := s!"⟨{j}, {fns[j]!.entryPc}, "
      if I[j]!.sig.startsWith lit then
        s!"⟨{j}, Fn.«{I[j]!.key}».entry, " ++ (I[j]!.sig.drop lit.length).toString
      else I[j]!.sig
    some (packPath dir "Sig", packHeader dir "Sig" s!"What a caller knows of compiled functions {names js}." ++
      "public import Guest.Check\n" ++
      String.join ((js.map fun j => packGroup (dirOf j)).eraseDups.mergeSort.map fun d =>
        s!"public import Guest.CoreMode.GlueE.«{d}»\n") ++
      String.join ((js.map fun j => glueAOf I[j]!.coreMod).eraseDups.mergeSort.map fun m =>
        s!"public import {m}\n") ++ "\n" ++ dataOptions ++
      String.join (js.map fun j =>
        let k := I[j]!.key
        s!"namespace {fnNs k}\n\n@[expose] public section\n\n" ++
        s!"/-- `{fns[j]!.name}`: index, entry, arguments, return words, entry environment, bounds, memory and\n" ++
        s!"semantic relations it assumes. -/\ndef sig : Check.Sig :=\n  {sigText j}\nend\nend {fnNs k}\n\n"))
  let powFiles := (chunksOf powsPerFile (List.range nPow)).map fun (is, c) =>
    (powName (c / powsPerFile), checkedHeader (powName (c / powsPerFile)) "The kernel's checks of subtrees of the powers of `g`." ++
      "public import Guest.Pow\npublic import Guest.Data.Pows\n\n" ++ asyncOff ++
      "namespace LeanVM.Guest.Checked\n\n@[expose] public section\n\n" ++
      String.join (is.map fun i =>
        s!"theorem powT{i}_ok : Data.powT{i}.OkW := Exec.PowTree.okW_of_okMB (by decide +kernel)\n\n") ++
      "end\nend LeanVM.Guest.Checked\n")
  -- each function is its bundle's code, core IR and certificate, and its signature `glob`'s, once
  -- (`Checked/Link*`), in modules of `linkBlock` functions
  let callees := ((List.range fns.size).flatMap fun j => if j == 0 then [] else I[j]!.callees).eraseDups
  let sigFiles := (chunksOf linkBlock ((List.range (fns.size - 1)).map (· + 1))).map fun (js, c) =>
    let n := s!"Link{c / linkBlock}"
    (n, checkedHeader n "Compiled functions as their packs have them, and their signatures as `glob` has them." ++
      "public import Guest.CheckWinC\npublic import Guest.BytecodeLevel.Defs\npublic import Guest.Bridge.Idx\n" ++
      "meta import Guest.KernelLit\nimport all Guest.Data.Functions\n" ++
      String.join ((js.map fun j => [bundleMod j, sigMod j, I[j]!.coreMod]).flatten.eraseDups.map
        fun m => s!"public import {m}\n") ++
      "\nnamespace LeanVM.Guest.Checked\n\nopen LeanVM.Guest.Check\n\n@[expose] public section\n\n" ++
      String.join (js.map fun j =>
        let k := I[j]!.key
        let C := s!"(Fn.«{k}».cert.withPows Data.powTree)"
        s!"kernel_rfl code{j} : fnOf {j} = Fn.«{k}».code using Bridge.fnOf_of_idx\n\n" ++
        s!"kernel_rfl core{j} : coreOf {j} = {coreRef k} using Bridge.coreOf_of_idx\n\n" ++
        s!"kernel_rfl cert{j} : certOf {j} = {C} using Bridge.certOf_of_idx\n\n" ++
        (if callees.contains j then
          s!"kernel_rfl sigBody{j} : sigFrom Fn.«{k}».code {coreRef k} {C} = Fn.«{k}».sig\n\n" ++
          s!"theorem sig{j} : glob.sig {j} = Fn.«{k}».sig := sig_of_link code{j} core{j} cert{j} sigBody{j}\n\n"
        else "") ++
        (if withBytecodeData then
          s!"kernel_rfl plumbEq{j} : BytecodeLevel.plumbOf {j} = Fn.«{k}».plumb using Bridge.plumbOf_of_idx\n\n" ++
          s!"kernel_rfl fsEq{j} : BytecodeLevel.fsN {j} = Fn.«{k}».fs using Bridge.fsN_of_idx\n\n"
        else "")) ++
      "end\nend LeanVM.Guest.Checked\n")
  let blocks := ((List.range ((fns.size - 1 + fnBlock - 1) / fnBlock)).map fun b =>
    ((List.range fnBlock).map (b * fnBlock + 1 + ·)).filter (· < fns.size))
  -- each function's view of the program linked to `glob` (`Check.Link`, `link{j}`, public: `BytecodeLevel/CplcFn/Fn*`,
  -- `BytecodeLevel/Shared/Fn*`, `Checked/LocalPass*` read them), in modules of `fnBlock` consecutive functions
  let okFiles := blocks.zipIdx.map fun (js, b) =>
    -- what the links' statements name
    let linked := (js.flatMap fun j =>
      [I[j]!.coreMod, bundleMod j] ++ I[j]!.callees.map sigMod).eraseDups
    (s!"Fn{b}", checkedHeader s!"Fn{b}" "Each compiled function's view of the program linked to the program." ++
      "public import Guest.CheckWinC\nmeta import Guest.KernelLit\n" ++
      String.join (sigFiles.map fun (n, _) => s!"import Guest.Checked.{n}\n") ++
      String.join (linked.map fun n => s!"public import {n}\n") ++
      "\nnamespace LeanVM.Guest.Checked\n\nopen LeanVM.Guest.Check\n\n@[expose] public section\n\n" ++
      String.join (js.map fun j => linkThm I s!"link{j}" j) ++
      "end\nend LeanVM.Guest.Checked\n")
  -- the powers of `g` alone, so that what reads them imports none of the functions' checks
  let powTree := ("PowTree", checkedHeader "PowTree" "Every power of `g` the guest names is one." ++
    "public import Guest.Pow\npublic import Guest.Data.Pows\n" ++
    String.join (powFiles.map fun (n, _) => s!"import Guest.Checked.{n}\n") ++
    "\nnamespace LeanVM.Guest.Checked\n\nopen LeanVM.Guest.Exec\n\n@[expose] public section\n\n" ++
    "/-- Every power of `g` the guest names is one. -/\ntheorem powTree_ok : Data.powTree.OkW :=\n  " ++
    (powTopProof ps powCut 0).1 ++ "\n\nend\nend LeanVM.Guest.Checked\n")
  -- each function's static checks (`Check.StaticOk`) and `Plain`, in modules of `staticBlock` functions: what
  -- the proofs read off the windows besides the main walk's `CheckOk` (`Checked/Static*`); with `static`
  -- (the second set), the static checks of the functions it keeps, the others' from the verified emitter
  let keepS := static.getD fun _ => true
  let sblocks := ((List.range ((fns.size - 1 + staticBlock - 1) / staticBlock)).map fun b =>
    ((List.range staticBlock).map (b * staticBlock + 1 + ·)).filter (· < fns.size))
  let plainText (j : ℕ) : String :=
    if obl.contains j then ""
    else if cut j then s!"theorem plain{j} : Plain {j} := by\n  unfold Plain\n  rw [cert{j}]\n  decide +kernel\n\n"
    else s!"theorem plain{j} : Plain {j} := plain_of_nil (by rw [cert{j}]; decide +kernel)\n\n"
  let staticFiles := sblocks.zipIdx.map fun (js, b) =>
    (s!"Static{b}", checkedHeader s!"Static{b}" "Each compiled function's windows' static checks, and its windows' obligations." ++
      "public import Guest.CheckWinC\npublic import Guest.CheckStatic\nmeta import Guest.KernelLit\n" ++
      String.join (sigFiles.map fun (n, _) => s!"import Guest.Checked.{n}\n") ++
      String.join ((js.flatMap fun j => [I[j]!.coreMod, bundleMod j]).eraseDups.map fun n => s!"import {n}\n") ++
      "\nnamespace LeanVM.Guest.Checked\n\nopen LeanVM.Guest.Check\n\n@[expose] public section\n\n" ++
      String.join (js.map fun j =>
        (if keepS j then
          s!"theorem static{j} : StaticOk (coreOf {j}) (certOf {j}) :=\n  staticOk_of_fast (by rw [core{j}, cert{j}]; decide +kernel)\n\n"
        else "") ++ plainText j) ++
      "end\nend LeanVM.Guest.Checked\n")
  let staticIndex := ("Static", checkedHeader "Static" "Every compiled function's windows' obligations and the static checks of those off the verified emitter (`Emit/All.lean`'s `staticOk_all`), and the powers of `g`." ++
    String.join ((staticFiles ++ [powTree]).map fun (n, _) => s!"public import Guest.Checked.{n}\n") ++
    "\nnamespace LeanVM.Guest.Checked\n\nopen LeanVM.Guest.Exec LeanVM.Guest.Check\n\n@[expose] public section\n\n" ++
    "/-- The functions whose windows take obligations (`Cut.known`, `Cut.knownIf`, `Cut.sems`): `main`,\n" ++
    "`verify_sub`, the windowed Merkle walk's (`opening_queries`, its loops, `walk_path`, `level_queries`,\n" ++
    "`open_stacked`) and the GKR layers' (`verify_bus_gkr`, its layer loop). -/\n" ++
    s!"def oblFns : List ℕ := {listText (obl.map toString)}\n\n" ++
    okSplit "No other function takes anything from obligations." "all_plain" "j ∉ oblFns → " "Plain"
      "hn " " hn" (fun k => if obl.contains k then "fun hn ↦ absurd (by decide) hn" else s!"fun _ ↦ plain{k}")
      (fns.size - 1) ++ "\n\nend\nend LeanVM.Guest.Checked\n")
  if static.isSome then return (staticFiles ++ [staticIndex]).map fun (n, t) => (checkedDir / (n ++ ".lean"), t)
  return (powFiles ++ [powTree] ++ sigFiles ++ okFiles).map
    (fun (n, t) => (checkedDir / (n ++ ".lean"), t)) ++ packFiles ++ sigPacks

def sharedDir : System.FilePath := "Guest/BytecodeLevel/Shared"

/-- The completeness glue, each function's `CplOk` from its pack's checks (`BytecodeLevel/CplcFn/Fn{b}`). -/
def cplcFnDir : System.FilePath := "Guest/BytecodeLevel/CplcFn"

/-- The index of the sharing checks, `BytecodeLevel/Shared.lean`: every function's `ShareChecked` from the glue
modules `glue` (`BytecodeLevel/Shared/Fn*`, `SharePack`). -/
def sharedIndex (n : ℕ) (glue : List String) : System.FilePath × String :=
  (("Guest/BytecodeLevel" : System.FilePath) / "Shared.lean", checkedHeader "BytecodeLevel.Shared" "Every compiled function's sharing check." "Guest" ++
    "public import Mathlib.Tactic.IntervalCases\n" ++ String.join (glue.map fun m => s!"public import {m}\n") ++
    "\nnamespace LeanVM.Guest.BytecodeLevel.Shared\n\n@[expose] public section\n\n" ++
    okSplit "Every function but `__jump_tables` passes the sharing check." "all" "" "ShareChecked" "" ""
      (fun k => s!"ok{k}") n ++ "\n\nend\nend LeanVM.Guest.BytecodeLevel.Shared\n")

namespace CplK

/-! ## The separately counted `match`es' data (`Data/CplArms.lean`) -/

def header (mod what : String) : String :=
  s!"/-
  Guest.{mod}

  Generated by `lake exe guest-cert` (guest/cli/GuestCert.lean); do not edit.
  {what}
-/

module

"

def partText (p : List ℕ) : String := listText (p.map toString)

/-- The most a path through `ss` passes of the separately counted arms `acs`, at opcode `k`
(`BytecodeLevel.costMaxW`). -/
partial def armMaxW (acs : Array (ℕ × List (List ℕ))) (k : ℕ) : List Core.Stmt → ℕ
  | [] => 0
  | .ite _ z n :: ss => max (armMaxW acs k z) (armMaxW acs k n) + armMaxW acs k ss
  | .match_ x arms :: ss =>
    let key := match acs.find? (·.1 == x.idx) with
      | some (_, cs) => cs.foldr (fun l m => max (l.getD k 0) m) 0
      | none => 0
    key + arms.foldr (fun a m => max (armMaxW acs k a) m) 0 + armMaxW acs k ss
  | _ :: ss => armMaxW acs k ss

/-- The text of `Data/CplArms.lean`. -/
def armsText (rows : List (Array (ℕ × List (List ℕ)))) (armFn : ℕ) (armMax : List ℕ) : String :=
  let n := (rows.zipIdx.filter (!·.1.isEmpty)).foldl (fun m (_, j) => max m (j + 1)) 0
  -- each counted `match`'s arms a definition of its own, a list of `::`s (no `[…]` notation's
  -- nesting)
  let defs := String.join ((rows.take n).zipIdx.flatMap fun (r, j) =>
    r.toList.zipIdx.map fun ((_, cs), k) =>
      s!"/-- Function {j}'s counted `match` {k}: its arms' counts. -/\nnoncomputable def cplArms{j}_{k} : List (List ℕ) :=\n  (" ++
        " ::\n    ".intercalate (cs.map partText) ++ " :: [])\n\n")
  let rowText (r : Array (ℕ × List (List ℕ))) (j : ℕ) : String :=
    listText (r.toList.zipIdx.map fun ((x, _), k) => s!"({x}, cplArms{j}_{k})")
  header "Data.CplArms" "The per-arm instruction counts of the `match`es whose arms the completeness walk counts\n  separately." ++
    "public import Guest.Code\n\n/-!\nFunction `j`'s entry is a list of `(x, costs)`: the `match` on the renumbered value `x` has its\n" ++
    "arms counted separately, arm `k` at most `costs[k]` instructions of each opcode (in `Opcode`'s\n" ++
    "order) from its segment to the join, the callees' apart. Every other `match` counts its arms by\n" ++
    "their maximum. Read by the local completeness checks (`BytecodeLevel.CompletenessCerts`).\n-/\n\nnamespace LeanVM.Guest.Data\n\nset_option maxRecDepth 100000\n\n@[expose] public section\n\n" ++
    defs ++
    "/-- The function whose `match`es count their arms separately (`0`: none). -/\n" ++
    s!"def armFn : ℕ := {armFn}\n\n" ++
    "/-- The most a path through its body passes of those arms, per opcode, in the order of `Opcode`. -/\n" ++
    s!"def armMax : List ℕ := {listText (armMax.map toString)}\n\n" ++
    "/-- The per-arm counts, by function. -/\nnoncomputable def cplArms : List (List (ℕ × List (List ℕ))) := " ++
    (if n == 0 then "[]" else "[\n  " ++ ",\n  ".intercalate ((rows.take n).zipIdx.map fun (r, j) => rowText r j) ++ "]") ++
    "\n\nend\nend LeanVM.Guest.Data\n"

/-- `Data/CplArms.lean`: by compiled function, its separately counted `match`es, the counts of
each arm; the one function with such `match`es (`armFn`, `0` if none) and the most a path through
its body passes of their arms, per opcode (`armMax`, `BytecodeLevel.costMaxCW_arm`). -/
def armsFile (P : List Core.Fn) (rows : List (Array (ℕ × List (List ℕ)))) : Except String String := do
  let armed := (rows.zipIdx.filter (!·.1.isEmpty)).map (·.2)
  if armed.length > 1 then throw s!"more than one function counts arms separately: {armed}"
  let armFn := armed.headD 0
  let armMax := match armed with
    | [j] => (List.range 6).map fun k => armMaxW (rows.getD j #[]) k ((P.getD (j - 1) default).body)
    | _ => List.replicate 6 0
  return armsText rows armFn armMax

/-! ## The chained `match`es' checks

`BytecodeLevel.chainFn j` and `BytecodeLevel.chainWin j i` (`BytecodeLevel/Chain.lean`) of each function with chains, by the
kernel, `chainedPer` windows a module (`BytecodeLevel/Chained/K_<key>_{n}`, by the function's stable name), each
window at the chains' targets `chainF{j}`, which the first module computes once (`kernel_lit`,
`BytecodeLevel.chainWin_of`); `BytecodeLevel/Chained.lean` gives `ChainOk j` of every function, the others having no chains. -/

def chainedDir : System.FilePath := "Guest/BytecodeLevel/Chained"

/-- Windows per module. -/
def chainedPer : ℕ := 6

/-- The chained check's files: per function with chains `(j, name, windows)`. -/
def chainedFiles (fns : List (ℕ × String × ℕ)) (key : ℕ → String) : List (System.FilePath × String) := Id.run do
  let mut files : Array (System.FilePath × String) := #[]
  let mut oks : String := ""
  for (j, name, nw) in fns do
    let groups := (List.range ((nw + chainedPer - 1) / chainedPer)).map fun g =>
      ((List.range nw).drop (g * chainedPer)).take chainedPer
    for (ws, g) in groups.zipIdx do
      let m := s!"K_{key j}_{g}"
      files := files.push (chainedDir / (m ++ ".lean"), header ("BytecodeLevel.Chained." ++ m)
        "The kernel's checks of the chained `match`es' targets, window by window." ++
        "public import Guest.BytecodeLevel.ChainDefs\n" ++
        (if g == 0 then "public import Guest.KernelLit\n\n" else s!"public import Guest.BytecodeLevel.Chained.K_{key j}_0\n\n") ++
        asyncOff ++
        "namespace LeanVM.Guest.BytecodeLevel.Chained\n\n@[expose] public section\n\n" ++
        (if g == 0 then s!"/-- `{name}`: its chains. -/\ntheorem fn{j} : chainFn {j} = true := by decide +kernel\n\n" ++
          s!"/-- `{name}`: its chains' targets. -/\nkernel_lit chainF{j} : ℕ := chainF {j}\n\n" else "") ++
        String.join (ws.map fun w =>
          s!"/-- `{name}`, window {w}. -/\ntheorem cw{j}_{w} : chainWin {j} {w} = true :=\n  chainWin_of chainF{j}_eq (by decide +kernel)\n\n") ++
        "end\nend LeanVM.Guest.BytecodeLevel.Chained\n")
    oks := oks ++ s!"theorem ok{j} : ChainOk {j} := by
  refine ⟨fn{j}, fun i hi ↦ ?_⟩
  have hc : (certOf {j}).cuts.length = {nw - 1} := by decide +kernel
  rw [hc] at hi
  interval_cases i
" ++ String.join ((List.range nw).map fun w => s!"  · exact cw{j}_{w}\n") ++ "\n"
  let js := fns.map (·.1)
  let jsText := listText (js.map toString)
  let index := header "BytecodeLevel.Chained" "Every compiled function passes the chained `match`es' check." ++
    "public import Guest.BytecodeLevel.ChainDefs\npublic import Mathlib.Tactic.IntervalCases\n" ++
    String.join (files.toList.map fun (p, _) => s!"public import Guest.BytecodeLevel.Chained.{(p.fileStem.getD "")}\n") ++
    "\nnamespace LeanVM.Guest.BytecodeLevel.Chained\n\n@[expose] public section\n\n" ++ oks ++
    s!"/-- The functions with chains are `{jsText}`, read off `Data.plumbs` in one pass (indexing it by `plumbOf`
for each function is quadratic in the kernel). -/
theorem chained_plumbs : Data.plumbs.zipIdx.all (fun p ↦ p.1.chains.isEmpty || {jsText}.contains p.2) = true := by
  decide +kernel

theorem plumbs_length : nFns ≤ Data.plumbs.length := by decide +kernel

/-- The functions with chains are `{jsText}`. -/
theorem chained_only : (List.range nFns).all (fun j ↦ (plumbOf j).chains.isEmpty || {jsText}.contains j) = true :=
  List.all_eq_true.mpr fun j hj ↦ List.all_eq_true.mp chained_plumbs (plumbOf j, j) <|
    List.mem_zipIdx_iff_getElem?.mpr <| nth_eq_getElem? _ <|
      Nat.lt_of_lt_of_le (List.mem_range.mp hj) plumbs_length

/-- **Every compiled function passes the chained `match`es' check.** -/
theorem chainOk_all : ∀ j, 1 ≤ j → j < nFns → ChainOk j := fun j _ hj ↦ by
  have h := List.all_eq_true.mp chained_only j (List.mem_range.mpr hj)
  simp only [Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with h | h
  · exact chainOk_of_nil h
" ++ (if js.isEmpty then "  · simp at h\n" else
    "  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h\n" ++
    s!"    rcases h with {" | ".intercalate (js.map fun _ => "rfl")}\n" ++
    String.join (js.map fun j => s!"    · exact ok{j}\n")) ++
    "\nend\nend LeanVM.Guest.BytecodeLevel.Chained\n"
  return files.toList ++ [(("Guest/BytecodeLevel" : System.FilePath) / "Chained.lean", index)]

end CplK

/-! ## The sharing checks in the packs

Every function has its sharing certificate and check (`BytecodeLevel.ShareL.shareCheckL`) in its pack
(`Pack/<dir>/Shared{g}`), a large one's walk in pieces (`ShareX.Piece`), with `shareL` in its last
module. The glue (`BytecodeLevel/Shared/Fn{b}`) gives `ShareChecked j` from them by the links of
`Checked/Fn{b}` and `Checked/Link{b}`. -/

namespace SharePack

/-- The most cost (`ShareX.Out.cost`, `statCost`, `Piece.cost`) of the sharing checks one module
decides. -/
def maxShareL : ℕ := 96000

/-- The pack modules and the glue of every function's sharing check (`shares`). -/
def files (I : Array FnInfo) (packs : List (String × List ℕ)) (shares : Array (ℕ × ShareX.Out))
    (mainCells : ℕ) : List (System.FilePath × String) × List String := Id.run do
  let fns := Data.functions.toArray
  let mut out : Array (System.FilePath × String) := #[]
  let ns (j : ℕ) (body : String) : String :=
    s!"namespace {fnNs I[j]!.key}\n\nopen LeanVM.Guest LeanVM.Guest.Check LeanVM.Guest.BytecodeLevel\n\n" ++
      s!"@[expose] public section\n\n{body}end\nend {fnNs I[j]!.key}\n\n"
  -- sharing: every function's certificate and check (`BytecodeLevel.ShareL.shareCheckL`), in modules of at
  -- most `maxShareL` cost; a large function's walk in pieces (`ShareX.Piece`), its certificate in
  -- its first module, its check from the pieces' in its last
  let shareOf : Std.HashMap ℕ ShareX.Out := shares.foldl (fun m (j, o) => m.insert j o) {}
  let mut shareHome : Std.HashMap ℕ String := {}
  for (dir, js) in packs do
    let items : List (ℕ × ℕ × ℕ) := js.flatMap fun j => match shareOf.get? j with
      | none => []
      | some o => if o.pieces.isEmpty then [(j, 0, o.cost + o.statCost)]
        else (j, 0, o.statCost) :: o.pieces.zipIdx.map fun (pc, k) => (j, k + 1, pc.cost)
    let mut groups : Array (Array (ℕ × ℕ)) := #[#[]]
    let mut size := 0
    for (j, k, c) in items do
      if (size + c > maxShareL || (groups.back!).size ≥ packPerFile) && size > 0 then
        groups := groups.push #[]
        size := 0
      groups := groups.modify (groups.size - 1) (·.push (j, k))
      size := size + c
    let mods := groups.toList.zipIdx.map fun (g, n) => (s!"Shared{n}", g)
    let modsOf (j : ℕ) : List String := (mods.filter fun (_, g) => g.any (·.1 == j)).map (·.1)
    for (m, g) in mods do
      let gjs := (g.toList.map (·.1)).eraseDups
      -- a piece's module imports its function's certificate's, the last one every piece's
      let home (j : ℕ) : List String := (mods.filter fun (_, g) => g.contains (j, 0)).map (·.1)
      let earlier := (gjs.flatMap fun j =>
        if (modsOf j).getLast? == some m then modsOf j else home j).eraseDups.filter (· != m)
      let fnText (j : ℕ) : String := Id.run do
        let some o := shareOf.get? j | return ""
        let fname := fns[j]!.name
        let core := coreRef I[j]!.key
        let args := s!"{core} (cert.withPows Data.powTree) plumb fs {j == 1} {if j == 1 then mainCells else 0}"
        let mut t := ""
        let last := (modsOf j).getLast? == some m
        if g.contains (j, 0) then
          t := t ++ o.text
          if o.pieces.isEmpty then
            t := t ++ s!"set_option maxHeartbeats 0 in\n/-- `{fname}` passes the sharing check. -/\n" ++
              s!"theorem shareL : BytecodeLevel.ShareL.shareCheckL {args} shareTabs = true := by\n  decide +kernel\n\n"
          else
            let (b, e, n, a, ea) := o.fin
            t := t ++ s!"/-- `{fname}`'s constants for the sharing walk. -/\n" ++
              s!"noncomputable def shareK : BytecodeLevel.ShareL.FnK := BytecodeLevel.ShareL.fnK {args} shareTabs\n\n" ++
              s!"set_option maxHeartbeats 0 in\n/-- `{fname}`: the sharing check's once-per-function part. -/\n" ++
              s!"theorem shareOnce : BytecodeLevel.ShareL.staticL {args} shareTabs = true := by\n  decide +kernel\n\n" ++
              s!"/-- `{fname}`'s parameters. -/\n" ++
              s!"theorem shareP : BytecodeLevel.ShareL.paramsOk shareK {core}.params = some {o.n0} := by\n  decide +kernel\n\n" ++
              s!"/-- `{fname}`'s sharing walk's end. -/\n" ++
              s!"theorem shareE : BytecodeLevel.ShareL.endOk shareK {core} {b} {e} {n} {a} {ea} = true := by\n  decide +kernel\n\n"
        for (pc, k) in o.pieces.zipIdx do
          if g.contains (j, k + 1) then
            t := t ++ "set_option maxHeartbeats 0 in\n" ++ ShareX.pieceText fname core k pc
        if last && !o.pieces.isEmpty then
          t := t ++ s!"/-- `{fname}` passes the sharing check, from its pieces. -/\n" ++
            s!"theorem shareL : BytecodeLevel.ShareL.shareCheckL {args} shareTabs = true :=\n" ++
            s!"  BytecodeLevel.ShareL.shareCheckL_of shareOnce (BytecodeLevel.ShareL.walkL_of' shareP\n    {ShareX.joinText o.pieces}\n    shareE)\n\n"
        return t
      out := out.push (packPath dir m, packHeader dir m
          "The sharing certificates and the kernel's sharing checks of compiled functions, over their data." ++
        "public import Guest.BytecodeLevel.ShareLSeg\npublic import Guest.Data.Pows\n" ++
        String.join ((gjs.map fun j => I[j]!.coreMod).eraseDups.map fun m => s!"public import {m}\n") ++
        s!"public import {packMod dir "Bundle"}\n" ++
        String.join (earlier.map fun m' => s!"public import {packMod dir m'}\n") ++
        "meta import Guest.DataLit\nmeta import Guest.Packed.NatLit\n\n" ++ asyncOff ++
        String.join (gjs.map fun j => ns j ("set_option maxRecDepth 100000\n\n" ++ fnText j)))
      for j in gjs do
        if (modsOf j).getLast? == some m then shareHome := shareHome.insert j (packMod dir m)
  -- the glue, in blocks of `fnBlock` functions as `Checked/Fn{b}`
  let blocks := ((List.range ((fns.size - 1 + fnBlock - 1) / fnBlock)).map fun b =>
    ((List.range fnBlock).map (b * fnBlock + 1 + ·)).filter (· < fns.size)).zipIdx
  let glue (dir fam P what : String) (home : Std.HashMap ℕ String) (proof : ℕ → String) :
      List (System.FilePath × String) × List String :=
    let fs := blocks.filterMap fun (js, b) => if js.isEmpty then none else
      some (("Guest/BytecodeLevel" : System.FilePath) / dir / s!"Fn{b}.lean",
        s!"/-\n  Guest.BytecodeLevel.{dir}.Fn{b}\n\n  Generated by `lake exe guest-cert` (guest/cli/GuestCert.lean); do not edit.\n" ++
        s!"  {what}\n-/\n\nmodule\n\npublic import Guest.BytecodeLevel.{fam}\n" ++
        s!"import Guest.Checked.Fn{b}\nimport Guest.Checked.Link{b / (linkBlock / fnBlock)}\n" ++
        String.join ((js.filterMap home.get?).eraseDups.map fun m => s!"import {m}\n") ++
        s!"\nnamespace LeanVM.Guest.BytecodeLevel.{dir}\n\nopen LeanVM.Guest.Checked\n\n@[expose] public section\n\n" ++
        String.join (js.map fun j => s!"theorem ok{j} : {P} {j} :=\n  {proof j}\n\n") ++
        s!"end\nend LeanVM.Guest.BytecodeLevel.{dir}\n")
    (fs, fs.map fun (p, _) => s!"Guest.BytecodeLevel.{dir}.{p.fileStem.getD ""}")
  let (sg, smods) := glue "Shared" "ShareChecked" "ShareChecked" "Compiled functions pass the sharing check, from their packs' checks."
    shareHome fun j => s!"shareChecked_of_link link{j} plumbEq{j} fsEq{j} rfl " ++
      (if j == 1 then "(fun _ ↦ rfl)" else "(fun h ↦ nomatch h)") ++ s!" Fn.«{I[j]!.key}».shareL"
  return (out.toList ++ sg, smods)

end SharePack


/-! ## The completeness walk's local certificates (`BytecodeLevel/CompletenessCerts/Check.lean`)

Each instruction a path runs is justified by one static fact of the statements of its block and
its ancestors (the layout's walk records them in pre-order), named in its lane: a rule tag and two
references (an atom by position, a control statement by index, an arm block). -/

namespace CompletenessCertsGen

open LeanVM.Parameters LeanVM.Guest LeanVM.Guest.Exec

instance : Inhabited Tgt := ⟨.gp 0⟩

/-- An atom on cells, the constant's limbs in place of the word. -/
inductive LA where
  | const (d : ℕ) (l : ℕ × ℕ)
  | add (d a b : ℕ)
  | mul (d a b : ℕ)
  | same (a b : ℕ)
  | load (d p off : ℕ)
  | ne (x i p : ℕ)
  | range (x y t1 t2 k : ℕ)
  | inK (a b : ℕ)
  | keccak (ins outs : List ℕ) (inOdd outOdd : Bool)
  | addr (p : ℕ) (run : List ℕ)
  | none
  deriving Inhabited, BEq

def laOf (cell : Core.V → ℕ) : Core.Atom → LA
  | .const d x => .const (cell d) (limbsOf x)
  | .add d a b => .add (cell d) (cell a) (cell b)
  | .mul d a b => .mul (cell d) (cell a) (cell b)
  | .copy d s => .same (cell d) (cell s)
  | .load d p off => .load (cell d) (cell p) off
  | .assertEq a b => .same (cell a) (cell b)
  | .assertNe x i p => .ne (cell x) (cell i) (cell p)
  | .rangeCheck x y t1 t2 k => .range (cell x) (cell y) (cell t1) (cell t2) (cell k)
  | .assertInK a b => .inK (cell a) (cell b)
  | .keccak ins outs inOdd outOdd => .keccak (ins.map cell) (outs.map cell) inOdd outOdd
  | .frameAddr p (r :: rs) => .addr (cell p) ((r :: rs).map cell)
  | .frameAddr _ [] => .none
  | .hint _ => .none
  | .touch t p => .load (cell t) (cell p) 0

def keysLA : LA → List ℕ
  | .const d _ | .add d _ _ | .mul d _ _ | .load d _ _ => [d]
  | .same a b | .inK a b => [a, b]
  | .ne _ _ p => [p]
  | .range x y _ _ _ => [x, y]
  | .keccak _ outs _ _ => outs.take 1
  | .addr p _ => [p]
  | .none => []

def cellsLA : LA → List ℕ
  | .const d _ => [d]
  | .add d a b | .mul d a b => [d, a, b]
  | .same a b | .inK a b => [a, b]
  | .load d p _ => [d, p]
  | .ne x i p => [x, i, p]
  | .range x y t1 t2 k => [x, y, t1, t2, k]
  | .keccak ins outs _ _ => ins ++ outs
  | .addr p run => p :: run.take 1
  | .none => []

/-- The rule tags (`Check.instrOk`). -/
def tagNames : Array String := #["none", "setStat", "setAtom", "xorAdd", "xorZS", "xorAD", "xorBD", "xorZB",
  "r8", "r9", "mulMul", "mulNe", "mulRange", "mulAddr", "mulOneB", "mulOneA", "mulFpg", "mulNext", "mulNextSelf",
  "r19", "dLoad", "dRange", "dArg", "dSelf", "dPc", "dRet", "dTbl", "dChain", "dFpg", "dNext",
  "fpFrame", "fpStat", "pcFrame", "r33", "r34", "r35", "r36", "r37", "r38", "r39", "keccak", "jump", "branch"]

/-- What a function's justifications read. Atoms and control statements are named by position
and by index; `calls` and `tabs` list the indices of the calls and of the table reads. -/
structure JC where
  fs : ℕ
  main : Bool
  stat : Std.HashMap ℕ CompletenessWalk.PC
  pows : Std.HashMap ℕ ℕ
  anc : ℕ → ℕ → Bool
  /-- By position: block, atom. -/
  atoms : Std.HashMap ℕ (ℕ × LA)
  byKey : Std.HashMap ℕ (Array ℕ)
  ctls : Array LayoutGen.CtlG
  calls : Array ℕ
  callByQ : Std.HashMap ℕ (Array ℕ)
  selfOf : ℕ → List ℕ
  cell : Core.V → ℕ
  tabs : Array ℕ
  chainArm : Std.HashSet ℕ
  nx : List (ℕ × CompletenessWalk.FC)

def JC.atomsAt (c : JC) (b o : ℕ) : List (ℕ × LA) :=
  ((c.byKey.getD o #[]).toList.filterMap fun a =>
    let (ab, la) := c.atoms.getD a (0, .none)
    if c.anc ab b then some (a, la) else none)

/-- A constant at cell `o` in block `b`: `0` a fixed cell, `a + 1` the atom at position `a`. -/
def JC.cst (c : JC) (b o : ℕ) : Option ((ℕ × ℕ) × ℕ) :=
  match c.stat.get? o with
  | some (.k l) => some (l, 0)
  | _ => (c.atomsAt b o).findSome? fun (a, la) => match la with
    | .const d l => if d == o then some (l, a + 1) else none
    | .ne _ _ p => if p == o then some ((1, 0), a + 1) else none
    | _ => none

def JC.cstIs (c : JC) (b o : ℕ) (l : ℕ × ℕ) : Option ℕ :=
  match c.cst b o with
  | some (l', r) => if l == l' then some r else none
  | none => none

def JC.known (c : JC) (b o : ℕ) : Option ℕ :=
  if o ≤ 1 || c.stat.contains o then some 0 else (c.atomsAt b o).head?.map (·.1 + 1)

def JC.same (c : JC) (b x y : ℕ) : Option ℕ :=
  if x == y then c.known b x else (c.atomsAt b x).findSome? fun (a, la) => match la with
    | .same u w => if (u == x && w == y) || (u == y && w == x) then some (a + 1) else none
    | _ => none

def JC.gpE (c : JC) (k0 : ℕ) : Option ℕ := if k0 == 1 then some 0 else c.pows.get? k0

/-- The calls in scope whose frame pointer is in cell `q`. -/
def JC.callsAt (c : JC) (b q : ℕ) : List ℕ :=
  (c.callByQ.getD q #[]).toList.filter fun i => c.anc (c.ctls[i]!).blk b

def perm3' (x y z p q r : ℕ) : Bool := [x, y, z].mergeSort == [p, q, r].mergeSort

def pairEq' (x y a b : ℕ) : Bool := (x == a && y == b) || (x == b && y == a)

def JC.eqv (c : JC) (b x y : ℕ) : Option ℕ := if x == y then some 0 else c.same b x y

def first? (l : List (Option (ℕ × ℕ × ℕ))) : Option (ℕ × ℕ × ℕ) := l.findSome? id

/-- The justification `(tag, r1, r2)` of instruction `ins` at offset `o` in block `b`. -/
def justW (c : JC) (b o entry : ℕ) (ins : OffsetInstruction) : Option (ℕ × ℕ × ℕ) :=
  match ins with
  | .set x k0 k1 => (c.cstIs b x (k0, k1)).map fun r => (if r == 0 then 1 else 2, r, 0)
  | .xor x y d => first? [
      (c.atomsAt b d ++ c.atomsAt b x ++ c.atomsAt b y).findSome? (fun (a, la) => match la with
        | .add d' u w => if perm3' x y d d' u w then some (3, a + 1, 0) else none
        | _ => none)]
  | .mul x y d => first? [
      (c.atomsAt b d).findSome? (fun (a, la) => match la with
        | .mul d' u w => if d' == d && pairEq' u w x y then some (10, a + 1, 0) else none
        | .ne u i p => if p == d && pairEq' u i x y then some (11, a + 1, 0) else none
        | .addr p (r :: _) =>
          if p != d then none else
          let fa : Option ℕ := match c.stat.get? x with
            | some (.fpg e) => some e
            | _ => (c.atomsAt b x).findSome? fun (_, la) => match la with
              | .addr p0 (r0 :: _) => if p0 == x then some r0 else none
              | _ => none
          match fa, c.cst b y with
          | some e1, some ((k0, 0), rb) => match c.gpE k0 with
            | some e2 => if e1 + e2 == r then some (13, a + 1, rb) else none
            | none => none
          | _, _ => none
        | _ => none),
      (c.atomsAt b x).findSome? (fun (a, la) => match la with
        | .range u w _ _ k => if k == d && pairEq' u w x y then some (12, a + 1, 0) else none
        | _ => none),
      do let r1 ← c.cstIs b y (1, 0); let r2 ← c.same b x d; pure (14, r1, r2),
      if d ≥ c.fs && (c.nx.any fun (o, fc) => o == d - c.fs && (fc == .self || (match fc with | .fpg _ => true | _ => false))) then
        match c.stat.get? x, c.cst b y with
        | some (.fpg e1), some ((k0, 0), rb) =>
          if e1 ≤ c.fs && c.gpE k0 == some (c.fs - e1) then some (18, rb, 0) else none
        | _, _ => none
      else none]
  | .deref o1 o2 o3 .cell => first? [
      (c.atomsAt b o3).findSome? (fun (a, la) => match la with
        | .load d p off => if d == o3 && p == o1 && off == o2 then some (20, a + 1, 0) else none
        | _ => none),
      (c.atomsAt b o1).findSome? (fun (a, la) => match la with
        | .range u w t1 t2 _ => if o2 == 0 && ((u == o1 && t1 == o3) || (w == o1 && t2 == o3)) then some (21, a + 1, 0) else none
        | _ => none),
      (c.callsAt b o1).findSome? (fun i =>
        let g := c.ctls[i]!
        let as := g.args.map c.cell
        let rs := g.rets.map c.cell
        let self := match g.pt with
          | .gp e => c.selfOf e
          | _ => []
        if 2 ≤ o2 && o2 < 2 + as.length then (c.eqv b (as[o2 - 2]!) o3).map fun r2 => (22, i + 1, r2)
        else if 2 + as.length ≤ o2 && o2 < 2 + as.length + rs.length then
          (c.eqv b (rs[o2 - 2 - as.length]!) o3).map fun r2 => (25, i + 1, r2)
        else if self.contains o2 && o3 == o1 then some (23, i + 1, 0)
        else if o2 == 0 then match c.cst b o3 with
          | some ((k0, 0), r2) => if c.gpE k0 == some (entry + g.r) then some (24, i + 1, r2) else none
          | _ => none
        else none),
      (c.tabs.toList.findSome? fun i =>
        let g := c.ctls[i]!
        if c.anc g.blk b && g.tcell == o3 && (g.sel.map c.cell) == some o1 then some (26, i + 1, 0) else none),
      if o2 == 0 && c.stat.get? o1 == some (.fpg o3) then (c.known b o3).map fun r => (28, r, 0) else none,
      if o1 ≥ c.fs && (c.nx.any fun (o, fc) => o == o1 - c.fs && (fc == .self || (match fc with | .fpg _ => true | _ => false))) then
        match c.nx.find? (·.1 == o2) with
        | some (_, .val cv) => (c.eqv b cv o3).map fun r => (29, r, 0)
        | some (_, .hdr i) => if o3 == i && i ≤ 1 then some (29, 0, 0) else none
        | _ => none
      else none,
      if c.chainArm.contains b then some (27, b, 0) else none]
  | .deref o1 o2 o3 .fp => (c.known b o3).bind fun rk => first? [
      if o2 == 1 then (c.callsAt b o1).head?.map fun i => (30, i + 1, rk) else none,
      if o2 == 0 then (match c.stat.get? o1 with
        | some (.fpg x) => if c.stat.get? x == some (.fpg 0) then some (31, rk, 0) else none
        | _ => none) else none]
  | .deref o1 o2 o3 .pc => (c.known b o3).bind fun rk =>
      if o2 == 0 then (c.callsAt b o1).findSome? fun i =>
        if (c.ctls[i]!).r == o + 2 then some (32, i + 1, rk) else none
      else none
  | .keccak m0 m1 m2 m3 tail b8 cap out inOdd outOdd oC =>
    (c.atomsAt b out).findSome? fun (a, la) => match la with
      | .keccak ins outs iO oO =>
        if ins == keccakIns m0 m1 m2 m3 tail b8 cap && outs == keccakOuts out oC.cellCount && iO == inOdd && oO == outOdd
        then some (40, a + 1, 0) else none
      | _ => none
  | .jump .. => none

/-- Cell `o` holds a word of `K`, in block `b`: a witness kind and reference. -/
def cellKW (c : JC) (b o : ℕ) : Option (ℕ × ℕ) :=
  if o ≤ 1 && !c.main then some (0, 0) else
  match c.stat.get? o with
  | some (.k (_, 0)) | some (.fpg _) => some (1, 0)
  | _ => first? [
    (c.atomsAt b o).findSome? (fun (a, la) => match la with
      | .const d (_, 0) => if d == o then some (2, a, 0) else none
      | .range u w _ _ _ => if u == o || w == o then some (2, a, 0) else none
      | .inK u w => if u == o || w == o then some (2, a, 0) else none
      | .addr p _ | .ne _ _ p => if p == o then some (2, a, 0) else none
      | _ => none),
    (c.callsAt b o).head?.map fun i => (3, i, 0),
    (c.tabs.toList.findSome? fun i => let g := c.ctls[i]!; if c.anc g.blk b && g.tcell == o then some (4, i, 0) else none),
    if c.chainArm.contains b then some (5, b, 0) else none,
    if o ≥ c.fs && (c.nx.any fun (x, fc) => x == o - c.fs && (fc == .self || (match fc with | .fpg _ => true | _ => false)))
    then some (6, 0, 0) else none] |>.map fun (k, r, _) => (k, r)

/-- A literal's text, past this many characters cut into definitions of their own. -/
def defCut : ℕ := 600000

/-- The most offsets one module checks: the kernel keeps about 150 KB per offset. -/
def rangeMax : ℕ := 16384

/-- A body past this many positions has its skeleton checked in pieces of about `skelPiece`. -/
def skelMax : ℕ := 40000
def skelPiece : ℕ := 30000

/-- A large body's atom rows are checked by runs of top-level statements of about this many positions
(`CompletenessCerts.rowsTo`). -/
def rowsPiece : ℕ := 6000

/-- The `PTree` of a map, leaves of about `per` slots, as a term of the definitions `name_k` it
adds to `defs` when large: its subtrees at the level where each is about `defCut` characters. -/
def ptreeT (name : String) (m : Std.HashMap ℕ ℕ) (w per : ℕ) : StateM (Array String) String := do
  let n := m.fold (fun a k _ => max a (k + 1)) 0
  let d := LayoutGen.depthFor n per
  -- the entries by leaf
  let mut leaves : Array (List (ℕ × ℕ)) := Array.replicate (2 ^ d) []
  for (k, v) in m.toList do
    leaves := leaves.modify (k % 2 ^ d) ((k >>> d, v) :: ·)
  let leaf (r : ℕ) : String :=
    let x := LayoutGen.pmapV leaves[r]! w
    if x == 0 then "(.leaf 0)" else s!"(.leaf nat_hex% \"{LayoutGen.hexOf x}\")"
  let rec go (r level : ℕ) (fuel : ℕ) : String :=
    match fuel with
    | 0 => leaf r
    | fuel + 1 => if level == d then leaf r else s!"(.node {go r (level + 1) fuel} {go (r ||| (1 <<< level)) (level + 1) fuel})"
  let size := n * w / 4
  if size ≤ defCut then return go 0 0 (d + 1)
  let mut s := 0
  while s < d && size >>> s > defCut do s := s + 1
  for r in [0:2 ^ s] do
    modify (·.push s!"noncomputable def {name}_{r} : Packed.PTree :=\n  data% {go r s (d + 1)}\n\n")
  let rec top (r level : ℕ) (fuel : ℕ) : String :=
    match fuel with
    | 0 => s!"{name}_{r}"
    | fuel + 1 => if level == s then s!"{name}_{r}" else s!"(.node {top r (level + 1) fuel} {top (r ||| (1 <<< level)) (level + 1) fuel})"
  return top 0 0 (s + 1)

/-- A map in blocks of `b` entries of `w` bits (`Local.blkGet`): block `k / b` holds entry `k` at
bits `w·(k % b)`. -/
def blocked (m : Std.HashMap ℕ ℕ) (w b : ℕ) : Std.HashMap ℕ ℕ :=
  m.fold (fun a k v => a.insert (k / b) (a.getD (k / b) 0 ||| (v <<< (w * (k % b))))) {}

/-- A long list of numbers as the term `name_0 ++ name_1 ++ …` of the definitions it adds, of
`128` each. -/
def listT (name : String) (xs : List String) : StateM (Array String) String := do
  if xs.length ≤ 128 then return s!"[{", ".intercalate xs}]"
  let parts := (List.range ((xs.length + 127) / 128)).map fun k => (xs.drop (128 * k)).take 128
  for (p, k) in parts.zipIdx do
    modify (·.push s!"noncomputable def {name}_{k} : List ℕ :=\n  data% [{", ".intercalate p}]\n\n")
  return " ++ ".intercalate ((List.range parts.length).map fun k => s!"{name}_{k}")

/-- An instruction's opcode in `Opcode` order (`xor`, `mul`, `set`, `deref`, `jump`, `keccak`). -/
def opIx : OffsetInstruction → ℕ
  | .xor .. => 0
  | .mul .. => 1
  | .set .. => 2
  | .deref .. => 3
  | .jump .. => 4
  | .keccak .. => 5

/-- A segment's exit (`Local.exFall`, …) and target: a branch's, or the segment's own last jump's. -/
def exitOf (entry : ℕ) (x : GExit) (br : Bool) : Except String (ℕ × ℕ) :=
  match x.kind with
  | .next t => pure (if br then 2 else 1, t)
  | .ret => pure (6, 0)
  | .call (.gp _) _ r => pure (3, r - entry)
  | .call _ _ r => pure (4, r - entry)
  | .jump (.cell _) _ => pure (5, 0)
  | .jump (.gp _) (.fpg _) => pure (8, 0)
  | .jump (.gp _) (.gp 0) => pure (7, 0)
  | _ => throw "a segment's exit of no kind"

mutual
/-- The ends of the arms of a block from position `p`, in the order `Local.foldL` enters them. -/
partial def armEndsL (p : ℕ) : List Core.Stmt → Array ℕ → Array ℕ
  | [], acc => acc
  | s :: ss, acc => armEndsL (p + Local.size s) ss (armEndsS p s acc)

partial def armEndsS (p : ℕ) : Core.Stmt → Array ℕ → Array ℕ
  | .ite _ z n, acc =>
    let ze := p + 1 + Local.sizeL z
    armEndsL ze n ((armEndsL (p + 1) z (acc.push ze)).push (ze + Local.sizeL n))
  | .match_ _ arms, acc => (arms.foldl (fun (a, acc) arm =>
      let e := a + Local.sizeL arm
      (e, armEndsL a arm (acc.push e))) (p + 1, acc)).2
  | _, acc => acc
end

/-! ### The skeleton's walk, compiled (`BytecodeLevel/CompletenessCerts/Skel.lean`): where it fails, and its states at the
top-level statements, where a large body's check is cut -/

namespace Sim

def cF (c k : ℕ) : ℕ := (c >>> (24 * k)) &&& (2 ^ 24 - 1)
def cOf (l : List ℕ) : ℕ := l.zipIdx.foldl (fun a (x, k) => a ||| (x <<< (24 * k))) 0
def cMax (a b : ℕ) : ℕ := cOf ((List.range 6).map fun k => max (cF a k) (cF b k))
def cLe (a b : ℕ) : Bool := (List.range 6).all fun k => cF a k ≤ cF b k
def sCnt (x : ℕ) : ℕ := cOf ((List.range 6).map fun k => (x >>> (80 + 20 * k)) &&& (2 ^ 20 - 1))
def fl (x o w : ℕ) : ℕ := (x >>> o) &&& (2 ^ w - 1)

structure P where
  e : ℕ
  left : ℕ
  c0 : ℕ
  cj : ℕ
  cm : ℕ
  J : ℕ
  t : ℕ
  caps : List (List ℕ)
  cnt : Bool
  ch : Bool
  k : ℕ
  par : ℕ
  u0 : ℕ
  um : ℕ
  nm0 : ℕ
  base : ℕ
  ct : List ℕ
  chn : ℕ

structure S where
  si : ℕ
  c : ℕ
  ci : ℕ
  ch : Bool
  dead : Bool
  stk : List P
  B : ℕ
  nb : ℕ
  es : List ℕ
  uq : ℕ
  nm : ℕ
  cn : ℕ
  deriving Inhabited

structure Ctx where
  seg : ℕ → ℕ
  ctl : ℕ → ℕ
  hi : ℕ → ℕ
  pmax : ℕ
  acs : List (ℕ × List (List ℕ))
  main : Bool
  /-- A value's cell and selector index `+ 1`. -/
  cell : ℕ → ℕ
  sid : ℕ → ℕ
  name : FnId
  nargs : ℕ
  fs : ℕ
  entry : ℕ
  pd : PlumbD
  jt : Std.HashMap ℕ ℕ
  callee : ℕ → Option (FnId × ℕ)
  chainRow : ℕ → ℕ

abbrev M := Except String

def selOk (X : Ctx) (nm : ℕ) (v : Core.V) : Bool :=
  v.path.isEmpty && v.tag == 0 && (v.idx < X.nargs || (X.sid v.idx != 0 && (nm >>> X.sid v.idx) % 2 == 1))

def nameV (X : Ctx) (vs : List Core.V) (nm : ℕ) : ℕ :=
  vs.foldl (fun nm v => if X.sid v.idx == 0 || !v.path.isEmpty || v.tag != 0 then nm else nm ||| (1 <<< X.sid v.idx)) nm

def inFr (X : Ctx) (cs : List ℕ) : Bool := cs.all fun c => 2 ≤ c && c < X.fs

def slot (X : Ctx) (base k s : ℕ) : M Unit := do
  unless base == 0 || X.jt.get? (base - 1 + k) == some (X.entry + s) do
    throw s!"slot {base - 1 + k} holds {X.jt.get? (base - 1 + k)}, not arm {k} at {X.entry + s}"

def chainRow (X : Ctx) (b : ℕ) (ct : List ℕ) (chn : ℕ) : M Unit := do
  let want := if chn == 0 then 0 else ct.headD 0 ||| (chn <<< 16)
  unless X.chainRow b == want do throw s!"block {b}'s chain row {X.chainRow b}, not {want}"

def site (X : Ctx) (args rets : List Core.V) (q r t : ℕ) : M Unit := do
  match X.pd.sites.find? (fun s => s.1 == args.map (·.idx) && s.2.1 == rets.map (·.idx)) with
  | some (_, _, q', r', t') =>
    unless q' == q && r' == r && t' == t do throw s!"site {(q', r', t')}, the code's {(q, r, t)}"
  | none => throw "no site"

def callee (X : Ctx) (f : FnId) (na e : ℕ) : M Unit := do
  match X.callee e with
  | some (g, n) => unless g == f && n == na do throw s!"callee at {e} is {g}/{n}, not {f}/{na}"
  | none => throw s!"no callee at {e}"

def closeArm (X : Ctx) (st : S) (p : P) (ps : List P) : M S := do
  let x := X.seg st.si
  let blk := fl x 64 16
  let own := blk == st.B
  let ca := if own then st.c + sCnt x else st.c
  let ex := fl x 40 4
  let J := if own then (if ex == 5 then 0 else if ex == 1 then fl x 44 20 + 1 else if ex == 0 then fl x 20 20 + 1 else 0)
    else fl x 0 20 + 1
  let ch := own && ex == 5
  unless !st.ch do throw s!"arm of block {st.B} closes in a chained state at segment {st.si}"
  unless (ch || J != 0) do throw s!"arm of block {st.B} at segment {st.si} leaves by exit {ex}"
  unless (p.k == 0 || p.ch == ch) do throw s!"arms of block {p.par} chained and not"
  unless (p.J == 0 || p.J == J) do throw s!"arms of block {p.par} join at {p.J - 1} and {J - 1}"
  unless (!p.cnt || cLe ca (cOf (p.caps.headD []))) do throw s!"arm {p.k} of block {p.par} past its cap"
  unless (!ch || p.chn != 0) do throw s!"arms of block {p.par} end in a table jump, no chain"
  unless (!ch || fl x 200 1 == 0) do throw s!"arm of block {st.B} ends in segment {st.si}, a match's own table jump"
  let cm := cMax p.cm ca
  let um := p.um ||| st.uq
  let si := if own then st.si + 1 else st.si
  if p.left == 0 then
    let c := if p.cnt then p.cj else cm
    if ch then return { st with si, c, ch := true, stk := ps, B := p.par, uq := um, nm := p.nm0, cn := p.chn }
    unless fl (X.seg si) 0 20 + 1 == J do throw s!"join {J - 1} not at segment {si}"
    return { st with si, c, ch := false, stk := ps, B := p.par, uq := um, nm := p.nm0, cn := 0 }
  match st.es with
  | e' :: es' =>
    unless (p.t == 0 || fl (X.seg si) 0 20 + 1 == p.t) do throw s!"nonzero arm not at segment {si}"
    let ct := p.ct.drop 1
    slot X p.base (p.k + 1) (fl (X.seg si) 0 20)
    chainRow X st.nb ct p.chn
    let c := if p.cnt then 0 else p.c0
    let p' : P := { p with e := e', left := p.left - 1, cm, J, caps := p.caps.drop 1, ch, k := p.k + 1, um, ct }
    return { st with si, c, ch := false, stk := p' :: ps, B := st.nb, nb := st.nb + 1, es := es', uq := p.u0, nm := p.nm0, cn := 0 }
  | [] => throw "no arm ends left"

partial def closeTo (X : Ctx) (q : ℕ) (st : S) : M S := do
  match st.stk with
  | p :: ps => if p.e ≤ q then closeTo X q (← closeArm X st p ps) else return st
  | [] => return st

def openArms (X : Ctx) (st : S) (si c0 t n : ℕ) (key : Option (List (List ℕ))) (base : ℕ) (ct : List ℕ) (chn : ℕ) : M S := do
  slot X base 0 (fl (X.seg si) 0 20)
  chainRow X st.nb ct chn
  match st.es with
  | e :: es =>
    let c := if key.isSome then 0 else c0
    let p : P := ⟨e, n, c, c0, 0, 0, t, key.getD [], key.isSome, false, 0, st.B, st.uq, 0, st.nm, base, ct, chn⟩
    return { st with si, c, ci := st.ci + 1, ch := false, stk := p :: st.stk, B := st.nb, nb := st.nb + 1, es, cn := 0 }
  | [] => throw "no arm ends left"

def exitAt (X : Ctx) (st : S) (k kd : ℕ) : M (ℕ × ℕ) := do
  let x := X.seg st.si
  let r := X.ctl st.ci
  let anc := fl x 64 16 ≤ st.B && st.B < X.hi (fl x 64 16)
  unless fl x 40 4 == k && fl r 0 4 == kd && fl r 20 20 == fl x 20 20 && fl r 4 16 == st.B && anc && !st.ch && !st.dead do
    throw s!"control statement {st.ci} (kind {fl r 0 4}, anchor {fl r 20 20}, block {fl r 4 16}) against segment {st.si} (exit {fl x 40 4} at {fl x 20 20}) in block {st.B}, wanted {k}/{kd}"
  return (x, r)

def chainPre (X : Ctx) (nm : ℕ) (v : Core.V) (n : ℕ) : M (List ℕ × ℕ) := do
  match X.pd.chains.find? (·.2.1 == v.idx) with
  | some (_, _, ts, y, b) =>
    unless ts.length == n && selOk X nm (Core.V.n y) && inFr X (X.cell y :: ts) do throw s!"chained match on {v.idx}"
    return (ts, X.cell y ||| (b <<< 16))
  | none => return ([], 0)

def step (X : Ctx) (st : S) (s : Core.Stmt) : M S := do
  let bit (u n : ℕ) : Bool := (u >>> n) % 2 == 1
  let cellsV (vs : List Core.V) : List ℕ := vs.map (X.cell ·.idx)
  let next (x : ℕ) (c : ℕ) (r : ℕ) (cells : List ℕ) (nm : ℕ) : M S := do
    unless fl (X.seg (st.si + 1)) 0 20 == fl x 20 20 + 1 do throw s!"no segment after the call at {fl x 20 20}"
    unless fl r 56 20 == fl x 20 20 + 1 && fl x 44 20 == fl r 56 20 do throw s!"call at {fl x 20 20}: return offset {fl r 56 20}"
    if cells.any (bit st.uq) || (cells.length == 2 && cells[0]! == cells[1]!) then throw s!"call at {fl x 20 20}: a site cell set up twice"
    return { st with si := st.si + 1, c, ci := st.ci + 1, uq := cells.foldl (fun u q => u ||| (1 <<< q)) st.uq, nm }
  match s with
  | .atom a => return { st with nm := nameV X (LeanVM.Guest.Memory.atomUses a) st.nm }
  | .ite c .. =>
    let (x, r) ← exitAt X st 2 1
    unless fl (X.seg (st.si + 1)) 0 20 == fl x 20 20 + 1 do throw s!"no zero arm after the branch at {fl x 20 20}"
    unless fl r 96 16 == X.cell c.idx && inFr X [fl r 96 16] do throw s!"ite at {fl x 20 20}: condition cell"
    openArms X st (st.si + 1) (st.c + sCnt x) (fl x 44 20 + 1) 1 none 0 [] 0
  | .match_ v arms =>
    let key := (X.acs.find? (·.1 == v.idx)).map (·.2)
    unless selOk X st.nm v && !arms.isEmpty do throw s!"match on {v.idx}: selector not named, or no arms"
    let (ct, chn) ← chainPre X st.nm v arms.length
    if st.ch then
      let r := X.ctl st.ci
      unless fl r 0 4 == 7 && fl r 4 16 == st.B do throw s!"control statement {st.ci}: no chained match"
      unless X.cell v.idx == st.cn &&& 65535 do throw s!"chained match on {v.idx}: selector cell {X.cell v.idx}, chain's {st.cn &&& 65535}"
      openArms X st st.si st.c 0 (arms.length - 1) key ((st.cn >>> 16) + 1) ct chn
    else
      let (x, r) ← exitAt X st 5 2
      unless fl r 96 16 == X.cell v.idx && inFr X [fl r 96 16, fl r 76 20] &&
          X.pd.arms.any (fun a => a.1 == v.idx && a.2.1 == fl r 76 20 && a.2.2 == fl r 112 20) do
        throw s!"match on {v.idx} at {fl x 20 20}: its table read"
      openArms X st (st.si + 1) (st.c + sCnt x) 0 (arms.length - 1) key (fl r 112 20 + 1) ct chn
  | .call f args rets =>
    let (x, r) ← exitAt X st 3 3
    callee X f args.length (fl r 76 20)
    site X args rets (fl r 40 16) (X.entry + fl r 56 20) 0
    unless inFr X (fl r 40 16 :: cellsV (args ++ rets)) && f != X.name do throw s!"call at {fl x 20 20}: cells"
    next x (st.c + sCnt x) r [fl r 40 16] (nameV X rets st.nm)
  | .dispatch v fs args rets =>
    let (x, r) ← exitAt X st 4 4
    unless fl r 96 16 == X.cell v.idx && selOk X st.nm v do throw s!"dispatch at {fl x 20 20}: selector"
    for (g, k) in fs.zipIdx do
      match X.jt.get? (fl r 112 20 + k) with
      | some pc => callee X g args.length pc
      | none => throw s!"dispatch at {fl x 20 20}: no slot {fl r 112 20 + k}"
    site X args rets (fl r 40 16) (X.entry + fl r 56 20) (fl r 76 20)
    unless inFr X (fl r 76 20 :: fl r 40 16 :: fl r 96 16 :: cellsV (args ++ rets)) && fs.all (· != X.name) do
      throw s!"dispatch at {fl x 20 20}: cells"
    next x (st.c + sCnt x) r [fl r 40 16, fl r 76 20] (nameV X rets st.nm)
  | .callIf cv f args =>
    if fl (X.ctl st.ci) 0 4 == 6 then
      let (x, r) ← exitAt X st 8 6
      let c := st.c + sCnt x
      unless cLe c X.pmax do throw "tail call past pmax"
      unless fl r 96 16 == X.cell cv.idx && f == X.name && args.length == X.nargs && !X.main &&
          (X.pd.sites.find? (fun s => s.1 == args.map (·.idx) && s.2.1.isEmpty)).isNone &&
          inFr X [fl r 96 16] && fl (X.seg (st.si + 1)) 0 20 == fl x 20 20 + 1 do
        throw s!"tail call at {fl x 20 20}"
      return { st with si := st.si + 1, c, ci := st.ci + 1 }
    else
      let (x, r) ← exitAt X st 3 5
      let y := X.seg (st.si + 1)
      let w := X.seg (st.si + 2)
      let rr := fl r 56 20
      let yJ := if fl y 40 4 == 1 then fl y 44 20 + 1 else if fl y 40 4 == 0 then fl y 20 20 + 1 else 0
      unless fl y 0 20 == fl x 20 20 + 1 && yJ == rr + 1 && fl w 0 20 == rr && !bit st.uq (fl r 40 16) && fl x 44 20 == rr &&
          fl y 64 16 ≤ st.B && st.B < X.hi (fl y 64 16) do
        throw s!"callIf at {fl x 20 20}"
      unless fl r 96 16 == X.cell cv.idx && inFr X [fl r 96 16] && f != X.name &&
          inFr X (fl r 40 16 :: cellsV args) do throw s!"callIf at {fl x 20 20}: cells"
      callee X f args.length (fl r 76 20)
      site X args [] (fl r 40 16) (X.entry + rr) 0
      return { st with si := st.si + 2, c := st.c + sCnt x + sCnt y, ci := st.ci + 1, uq := st.uq ||| (1 <<< fl r 40 16) }
  | .ret vs =>
    let (x, _) ← exitAt X st (if X.main then 7 else 6) 8
    let c := st.c + sCnt x
    unless cLe c X.pmax do throw "return past pmax"
    unless cellsV vs == (List.range vs.length).map (2 + X.nargs + ·) && inFr X (cellsV vs) do
      throw s!"return cells {cellsV vs}"
    return { st with c, ci := st.ci + 1, dead := true }

mutual
partial def walkL (X : Ctx) (q : ℕ) : List Core.Stmt → S → M (ℕ × S)
  | [], st => pure (q, st)
  | s :: ss, st => do let (q', st') ← walkS X q s st; walkL X q' ss st'

partial def walkS (X : Ctx) (q : ℕ) (s : Core.Stmt) (st : S) : M (ℕ × S) := do
  let st ← try closeTo X q st catch e => throw s!"position {q}: {e}"
  let st ← try step X st s catch e => throw s!"position {q}: {e}"
  match s with
  | .ite _ z n => let (q1, st) ← walkL X (q + 1) z st; walkL X q1 n st
  | .match_ _ arms => arms.foldlM (fun (q, st) a => walkL X q a st) (q + 1, st)
  | _ => pure (q + 1, st)
end

/-- The walk over a body: the state at each top-level statement with the arms before it closed
(index, position, state), and the end, checked as `skelOk` does. -/
def run (X : Ctx) (body : List Core.Stmt) (ends : List ℕ) (nseg : ℕ) : M (Array (ℕ × ℕ × S)) := do
  chainRow X 0 [] 0
  unless fl (X.seg 0) 0 20 == 0 do throw s!"segment 0 starts at {fl (X.seg 0) 0 20}, not at the entry"
  let mut st : S := ⟨0, 0, 0, false, false, [], 0, 1, ends, 0, 0, 0⟩
  let mut q := 0
  let mut out := #[]
  for (s, i) in body.zipIdx do
    st ← try closeTo X q st catch e => throw s!"position {q}: {e}"
    out := out.push (i, q, st)
    (q, st) ← walkS X q s st
  st ← closeTo X q st
  unless st.dead && st.stk.isEmpty && st.es.isEmpty && st.si + 1 == nseg do
    throw s!"the walk ends at segment {st.si} of {nseg}, {st.stk.length} arms open, {st.es.length} ends left"
  return out

end Sim

/-- The segments against the code (`CompletenessCerts.segOk`), compiled: the state `(si, acc, ci, lb, ev)` before
each offset of `at`, or where it fails. -/
def segSim (code : Array OffsetInstruction) (lanes : Array ℕ) (seg : ℕ → ℕ) (nseg : ℕ) (ctl : ℕ → ℕ)
    (stat chain nx : ℕ → ℕ) (pows : ℕ → Option ℕ) (entry fs : ℕ) (main : Bool) (at_ : List ℕ) :
    Except String (Std.HashMap ℕ (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ))) := do
  let fl := Sim.fl
  let mut si := 0
  let mut x := seg 0
  let mut acc := 0
  let mut ev : List (ℕ × ℕ) := []
  let mut ci := 0
  let mut lb := 0
  let mut out : Std.HashMap ℕ (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)) := {}
  let kOf (ev : List (ℕ × ℕ)) (o : ℕ) : ℕ := match ev.find? (·.1 == o) with
    | some p => p.2
    | none => if stat o &&& 3 == 2 then (stat o >>> 2) + 1 else 0
  let gw (ev : List (ℕ × ℕ)) (o e : ℕ) : Bool :=
    let w := kOf ev o
    w != 0 && w - 1 < 2 ^ 64 && (if w - 1 == 1 then e == 0 else pows (w - 1) == some e)
  let nz (ev : List (ℕ × ℕ)) (o : ℕ) : Bool := Nat.blt 1 (kOf ev o)
  let fpc (ev : List (ℕ × ℕ)) (o : ℕ) : Bool := stat o == 1 || (main && kOf ev o == 2)
  let opOne : OffsetInstruction → ℕ
    | .xor .. => 1 | .mul .. => 2 ^ 20 | .set .. => 2 ^ 40 | .deref .. => 2 ^ 60 | .jump .. => 2 ^ 80 | .keccak .. => 2 ^ 100
  for pc in [0:code.size + 1] do
    if at_.contains pc then out := out.insert pc (si, acc, ci, lb, ev)
    -- falls ending here
    let mut fuel := 4
    while fuel > 0 && si < nseg && fl x 40 4 == 0 && fl x 20 20 == pc do
      fuel := fuel - 1
      unless fl x 44 20 == pc && fl x 80 120 == acc && (lb == 0 || lb - 1 == fl x 64 16) do
        throw s!"fall segment {si} ending at {pc}"
      si := si + 1; x := seg si; acc := 0; ev := []; lb := 0
      if si < nseg && fl x 0 20 != pc then throw s!"segment {si} not at the fall {pc}"
    if pc == code.size then
      if si < nseg then throw s!"segment {si} of {nseg} left at the end"
      break
    let ins := code[pc]!
    let l := lanes[pc]!
    if si ≥ nseg || pc < fl x 0 20 then continue
    let t := (l >>> 16) &&& 63
    if t == 0 then throw s!"offset {pc} of segment {si} has no rule"
    if fl x 20 20 < pc then
      let d (i : ℕ) : String := s!"[{fl (seg i) 0 20}, {fl (seg i) 20 20}) exit {fl (seg i) 40 4} target {fl (seg i) 44 20}"
      throw s!"segment {si} passed at {pc}: {d (si - 1)}; {d si}; {d (si + 1)}; {(List.range (pc + 1 - fl x 0 20)).map fun i => instrText code[fl x 0 20 + i]!}"
    let acc' := acc + opOne ins
    if pc < fl x 20 20 then
      if let .jump oc .. := ins then
        unless kOf ev oc == 1 do throw s!"a jump at {pc} inside segment {si}, its condition {oc} not known 0"
      acc := acc'; lb := (l &&& 65535) + 1
      if let .set o k0 k1 := ins then ev := (o, k0 + 2 ^ 64 * k1 + 1) :: ev
      continue
    let .jump oc od of := ins | throw s!"segment {si} ends at {pc} on no jump"
    let mut c := ci
    while fl (ctl c) 0 4 == 7 do c := c + 1
    let r := ctl c
    let k := fl x 40 4
    let kr := fl r 0 4
    let atA := fl r 20 20 == pc
    let tgt := entry + fl x 44 20
    let used : Option Bool :=
      if k == 1 then (if nz ev oc && gw ev od tgt && fpc ev of then some false else none)
      else if k == 2 then (if atA && kr == 1 && oc == fl r 96 16 && gw ev od tgt && fpc ev of then some true else none)
      else if k == 3 then (if atA && ((kr == 3 && nz ev oc) || (kr == 5 && oc == fl r 96 16)) && gw ev od (fl r 76 20) &&
          of == fl r 40 16 then some true else none)
      else if k == 4 then (if atA && kr == 4 && nz ev oc && od == fl r 76 20 && of == fl r 40 16 then some true else none)
      else if k == 5 then
        (if fl x 200 1 == 0 then
           let ch := chain (fl x 64 16)
           if ch != 0 && nz ev oc && od == ch &&& 65535 && fpc ev of then some false else none
         else if atA && kr == 2 && nz ev oc && od == fl r 76 20 && fpc ev of then some true else none)
      else if k == 6 then (if atA && kr == 8 && !main && nz ev oc && od == 0 && of == 1 then some true else none)
      else if k == 7 then (if atA && kr == 8 && main && nz ev oc && gw ev od 524287 && kOf ev of == 2 then some true else none)
      else if k == 8 then (if atA && kr == 6 && oc == fl r 96 16 && gw ev od entry && fs ≤ of && nx (of - fs) == 3 then some true else none)
      else none
    let some u := used | throw s!"segment {si}'s exit {k} at {pc}: jump {oc} {od} {of}, control {c} (kind {kr} at {fl r 20 20}), known {kOf ev oc} {kOf ev od} {kOf ev of}, sel {fl r 96 16}, target {tgt} {pows (kOf ev od - 1)}, stat of {stat of}"
    unless fl x 80 120 == acc' && fl x 64 16 == (l &&& 65535) do throw s!"segment {si}'s counts or block at {pc}"
    if u then ci := c + 1
    si := si + 1; x := seg si; acc := 0; ev := []; lb := 0
  return out

/-- What function `j`'s certificate says: its lanes (a rule per offset), its failures, and the
text of its tables and certificate (`Local.Tables`, `CompletenessCerts.CD`, the layout named `layout`). -/
structure Out where
  lanes : Array ℕ
  fails : Array String
  /-- The definitions the large literals are cut into. -/
  defs : String
  /-- Its arms' ends in pre-order (`Local.foldL`). -/
  ends : String
  /-- A large body's skeleton in pieces: `skelPart`'s arguments after the context, and the
  `rowsOk` arguments after the context of the piece's rows by ranges. -/
  skParts : List (String × List String)
  /-- Its next frame's cells (`BytecodeLevel.nextCells`). -/
  nx : List ℕ
  /-- A large function's ranges `(a, n, jn, rn, e, B)` (`CompletenessCerts.pcRange`), else none. -/
  cuts : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
  tables : String
  cd : String
  /-- Its value table (`CompletenessCerts.vlane`), as definitions and `cplcVc`. -/
  vc : String
  /-- A large function's segment check by ranges: `segRange`'s arguments after the function. -/
  segCuts : List String
  /-- Its number of arms' ends. -/
  nEnds : ℕ
  deriving Inhabited

/-- Function `j`'s certificate, from its frame size `fsz`, its values' cells `locs`, its fixed
cells `statL`, its segments and its layout's walk `ws`. -/
def gen (T : Tables) (fns : Array CompiledFunction) (selfByEntry : Std.HashMap ℕ (List ℕ)) (j : ℕ) (cf : Core.Fn)
    (fsz : ℕ) (locs : List ℕ) (statL : List (ℕ × CompletenessWalk.PC)) (segs : Array GSeg) (lay : LayoutGen.Lay) (ws : LayoutGen.WS)
    (acs : List (ℕ × List (List ℕ))) (pd : PlumbD) (jt : Std.HashMap ℕ ℕ) (calleeOf : Std.HashMap ℕ (FnId × ℕ)) :
    Except String Out := do
  let f := fns[j]!
  let main := j == 1
  let locA := locs.toArray
  let cell (v : Core.V) : ℕ := locA.getD v.idx 0
  let blocks := ws.blocks
  let anc (a b : ℕ) : Bool := a ≤ b && b < (blocks[a]!).hi
  -- the atoms the walk files: on cells in the frame (the next frame's for a loop helper's tail call)
  let ta := CompletenessWalk.tailArgsOf cf
  let cellOk (v : ℕ) : Bool := (2 ≤ cell (Core.V.n v) && cell (Core.V.n v) < fsz) || ta.zipIdx.any fun (w, k) =>
    cell (Core.V.n v) == fsz + 2 + k && cell (Core.V.n w) == fsz + 2 + k
  let atoms : Std.HashMap ℕ (ℕ × LA) := ws.atoms.foldl (fun m (q, b, a) =>
    let la := laOf cell a
    let filed := (cellsLA la).all (fun o => 2 ≤ o && o < fsz) || (match a with
      | .const .. | .add .. | .mul .. | .copy .. | .assertEq .. => (Core.Atom.vals a).all (cellOk ·.idx)
      | _ => false)
    m.insert q (b, if filed then la else .none)) {}
  let byKey := atoms.fold (fun m q (_, la) =>
    (keysLA la).eraseDups.foldl (fun m o => m.insert o ((m.getD o #[]).push q)) m) ({} : Std.HashMap ℕ (Array ℕ))
  let byKey := byKey.map fun _ v => v.qsort (· < ·)
  let ctls := ws.ctls
  let calls := (List.range ctls.size).filter (fun i => [3, 4, 5].contains ctls[i]!.kind) |>.toArray
  let callByQ := calls.foldl (fun m i => m.insert ctls[i]!.q ((m.getD ctls[i]!.q #[]).push i)) ({} : Std.HashMap ℕ (Array ℕ))
  let tabs := (List.range ctls.size).filter (fun i => [2, 4].contains ctls[i]!.kind) |>.toArray
  let nx : List (ℕ × CompletenessWalk.FC) := if ta.isEmpty then [] else
    (ta.zipIdx.map fun (a, k) => (2 + k, CompletenessWalk.FC.val (cell (Core.V.n a)))) ++ [(0, .hdr 0), (1, .hdr 1)] ++
      (selfByEntry.getD f.entryPc []).map (·, CompletenessWalk.FC.fpg fsz)
  let stat : Std.HashMap ℕ CompletenessWalk.PC := statL.foldl (fun m (o, p) => m.insert o p) {}
  let c : JC := ⟨fsz, main, stat, T.pows, anc, atoms, byKey, ctls, calls, callByQ, fun e => selfByEntry.getD e [],
    cell, tabs, ws.chainArms, nx⟩
  let mut lanes : Array ℕ := Array.replicate f.instructionCount 0
  let mut fails : Array String := #[]
  let mut jw : Std.HashMap ℕ ℕ := {}
  let mut xw : Std.HashMap ℕ ℕ := {}
  let mut chainRow : Std.HashMap ℕ ℕ := {}
  let cw (b o : ℕ) : ℕ := match cellKW c b o with
    | some (k, r) => k ||| (r <<< 3)
    | none => 0
  for o in [0:f.instructionCount] do
    lanes := lanes.set! o (ws.owner.getD o 0)
  for s in segs do
    let (r, _) := LayoutGen.offs s
    for k in [0:s.items.size] do
      let o := r[k]!
      let some b := ws.owner.get? o | continue
      match s.items[k]! with
      | .ins (.instr _ ins) =>
        match justW c b o f.entryPc ins with
        | some (t, r1, r2) =>
          lanes := lanes.set! o (b ||| (t <<< 16) ||| (r1 <<< 22) ||| (r2 <<< 43))
          match ins, t with
          | .deref o1 o2 o3 .cell, 27 =>
            let row := o3 ||| (o1 <<< 16) ||| (o2 <<< 32)
            if (chainRow.get? b).any (· != row) then throw s!"{f.name}: chain arm {b} reads two ways"
            chainRow := chainRow.insert b row
          | .mul x _ _, 13 =>
            match stat.get? x with
            | some (.fpg _) => pure ()
            | _ => match (c.atomsAt b x).find? (fun (_, la) => match la with | .addr p0 (_ :: _) => p0 == x | _ => false) with
              | some (a, _) => xw := xw.insert o (a + 1)
              | none => throw s!"{f.name}: mul by a frame address at {o}"
          | _, _ => pure ()
        | none => fails := fails.push s!"@{o} b{b} {instrText ins}"
      | .ins (.jump oc od of) =>
        unless [oc, od, of].all (fun x => (cellKW c b x).isSome) do fails := fails.push s!"jump@{o} b{b} {oc} {od} {of}"
        lanes := lanes.set! o (b ||| (41 <<< 16) ||| (cw b od <<< 22) ||| (cw b of <<< 43))
        jw := jw.insert o (cw b oc)
      | .branch _ od of _ =>
        unless [od, of].all (fun x => (cellKW c b x).isSome) do fails := fails.push s!"branch@{o} b{b} {od} {of}"
        lanes := lanes.set! o (b ||| (42 <<< 16) ||| (cw b od <<< 22) ||| (cw b of <<< 43))
      | _ => pure ()
  -- each chained `match`'s arms: the next table read (`Plumb.chains`), as the skeleton checks it
  for g in ctls do
    if [2, 7].contains g.kind then
      if let some (_, _, ts, y, b) := pd.chains.find? (fun ch => some ch.2.1 == g.sel.map (·.idx)) then
        let armBs := ((List.range blocks.size).filter fun x => g.arm0 ≤ x && blocks[x]!.par == g.blk &&
          blocks[x]!.kind == Local.kindArm && x != g.blk).take ts.length
        for (bk, t) in armBs.zip ts do
          let row := t ||| (cell (Core.V.n y) <<< 16) ||| (b <<< 32)
          if (chainRow.get? bk).any (· != row) then throw s!"{f.name}: chain arm {bk} reads two ways"
          chainRow := chainRow.insert bk row
  -- the selectors, numbered in order (`CompletenessCerts.vlane`), and the atoms using one (the row's hint)
  let sels : List ℕ := ((ctls.toList.filterMap fun g => if [2, 4, 7].contains g.kind then g.sel.map (·.idx) else none) ++
    pd.chains.map (·.2.2.2.1)).eraseDups.mergeSort
  let sidOf : Std.HashMap ℕ ℕ := sels.zipIdx.foldl (fun m (v, k) => m.insert v (k + 1)) {}
  let selUse : Std.HashSet ℕ := ws.atoms.foldl (fun h (q, _, a) =>
    if (Memory.atomUses a).any (sidOf.contains ·.idx) then h.insert q else h) {}
  -- the records: atoms by position (`Local.AtomRec`), their constants and `KECCAK` cells by `aux`
  let mut atomRow : Std.HashMap ℕ ℕ := {}
  let mut cstIx : Std.HashMap ℕ ℕ := {}
  let mut cst : Std.HashMap ℕ ℕ := {}
  let mut wide : Std.HashMap ℕ ℕ := {}
  let pk (l : List ℕ) : ℕ := l.foldr (fun x n => (x &&& 65535) ||| (n <<< 16)) 0
  -- in position order: the `aux` of constants and of `KECCAK`s number them so, as the skeleton reads them
  for (q, (b, la)) in atoms.toList.mergeSort (fun x y => x.1 ≤ y.1) do
    if q ≥ 2 ^ 18 then throw s!"{f.name}: position {q} past 2^18"
    let cs (l : List ℕ) : ℕ := l.zipIdx.foldl (fun n (x, k) => n ||| (x <<< (4 + 16 * k))) 0
    let base := b <<< 104
    let mut row? : Option ℕ := none
    match la with
    | .const d (k0, k1) =>
      let v := k0 + (k1 <<< 64)
      let i := cstIx.getD v cstIx.size
      cstIx := cstIx.insert v i
      cst := cst.insert i v
      row? := some (1 ||| cs [d] ||| (i <<< 84))
    | .add d x y => row? := some (2 ||| cs [d, x, y])
    | .mul d x y => row? := some (3 ||| cs [d, x, y])
    | .same x y => row? := some (4 ||| cs [x, y])
    | .load d p off =>
      if off ≥ 2 ^ 20 then throw s!"{f.name}: load offset {off}"
      row? := some (5 ||| cs [d, p] ||| (off <<< 84))
    | .ne x i p => row? := some (6 ||| cs [x, i, p])
    | .range x y t1 t2 k => row? := some (7 ||| cs [x, y, t1, t2, k])
    | .inK x y => row? := some (8 ||| cs [x, y])
    | .keccak ins outs iO oO =>
      let i := wide.size
      wide := wide.insert i (pk ins)
      if outs == (List.range outs.length).map (outs.headD 0 + ·) then
        row? := some (9 ||| cs [outs.headD 0, (if iO then 1 else 0) + (if oO then 2 else 0), outs.length] ||| (i <<< 84))
    | .addr p (r :: _) => row? := some (10 ||| cs [p, r])
    | _ => pure ()
    -- an atom with no fact but a selector among its values: a row of kind none, with the hint
    let hint := if selUse.contains q then 1 <<< 180 else 0
    match row? with
    | some row => atomRow := atomRow.insert q (row ||| base ||| hint)
    | none => if hint != 0 then atomRow := atomRow.insert q (base ||| hint)
  -- the control statements by index (`Local.CtlRec`), their callee frames' cells
  -- each table read `(target cell, selector cell) ↦ (offset, base)`
  let mut reads : Std.HashMap (ℕ × ℕ) (Array (ℕ × ℕ)) := {}
  for s in segs do
    let (r, _) := LayoutGen.offs s
    for k in [0:s.items.size] do
      if let .ins (.instr _ (.deref o1 o2 o3 .cell)) := s.items[k]! then
        reads := reads.insert (o3, o1) ((reads.getD (o3, o1) #[]).push (r[k]!, o2))
  -- the jumps' witnesses of their condition cells, by ordinal
  let mut jwN : Std.HashMap ℕ ℕ := {}
  for o in [0:lanes.size] do
    if (lanes[o]! >>> 16) &&& 63 == 41 then jwN := jwN.insert jwN.size (jw.getD o 0)
  -- the callees' self cells, by callee
  let callees : Array ℕ := ctls.foldl (fun a g => match g.kind, g.pt with
    | 3, .gp e | 5, .gp e => if a.contains e then a else a.push e
    | _, _ => a) #[]
  let mut self : Std.HashMap ℕ ℕ := {}
  for (e, ci) in callees.toList.zipIdx do
    self := self.insert (256 * ci) (e + 2)
    for o in c.selfOf e do
      unless 0 < o && o < 256 do throw s!"{f.name}: self cell {o} of the callee at {e}"
      self := self.insert (256 * ci + o) 1
  let ff := ctls.foldl (fun m g => if [3, 4, 5].contains g.kind then max m (2 + g.args.length + g.rets.length) else m) 1
  let mut ctlRow : Std.HashMap ℕ ℕ := {}
  let mut frame : Std.HashMap ℕ ℕ := {}
  for (g, i) in ctls.toList.zipIdx do
    let tgt := if g.kind == 2 || g.kind == 4 then g.tcell else match g.pt with
      | .gp e => e
      | _ => 0
    -- a table's base: the read of its target cell through its selector last before its jump
    let base := if g.kind == 2 || g.kind == 4 then
        ((reads.getD (g.tcell, (g.sel.map cell).getD 0) #[]).foldl (fun (acc : Option (ℕ × ℕ)) (o, b) =>
          if o ≤ g.anchor && (acc.all fun (o', _) => o' < o) then some (o, b) else acc) none).map (·.2) |>.getD 0
      else 0
    ctlRow := ctlRow.insert i (g.kind ||| (g.blk <<< 4) ||| (g.anchor <<< 20) ||| (g.q <<< 40) ||| (g.r <<< 56) |||
      (tgt <<< 76) ||| ((g.sel.map cell).getD 0 <<< 96) ||| (base <<< 112) |||
      ((match g.kind, g.pt with
        | 3, .gp e | 5, .gp e => callees.idxOf e
        | _, _ => g.arm0) <<< 132))
    if [3, 4, 5].contains g.kind then
      for (x, k) in (g.args.map cell ++ g.rets.map cell).zipIdx do frame := frame.insert (i * ff + 2 + k) (1 + 4 * x)
  let statM := stat.fold (fun m o p => m.insert o (match p with
    | .k (k0, k1) => 4 * (k0 + (k1 <<< 64)) + 2
    | .fpg e => 4 * e + 1)) ({} : Std.HashMap ℕ ℕ)
  let nxM := nx.foldl (fun m (o, fc) => m.insert o (match fc with
    | .val cv => 1 + 4 * cv
    | .hdr i => 2 + 4 * i
    | _ => 3)) ({} : Std.HashMap ℕ ℕ)
  -- the segments (`Local.SegRec`) in code order: the executor's, cut after each branch
  let mut segRows : Std.HashMap ℕ ℕ := {}
  -- a table jump is its `match`'s own (`sUsed`) where a `match` is anchored, else its block's chained read
  let matchAt := ctls.foldl (fun (m : Std.HashSet ℕ) g => if g.kind == 2 then m.insert g.anchor else m) {}
  for s in segs.qsort (·.start < ·.start) do
    let (r, e) := LayoutGen.offs s
    let mut a := s.start
    let mut cnt : Array ℕ := Array.replicate 7 0
    let mut last : Option ℕ := none
    let row (a b k t : ℕ) (cnt : Array ℕ) : ℕ :=
      -- its block: its last instruction's (its exit's, or before a fall the one before it)
      let o := if k != 0 then b else if a < b then b - 1 else a
      a ||| (b <<< 20) ||| (k <<< 40) ||| (t <<< 44) ||| (ws.owner.getD o 0 <<< 64) |||
        (List.range 6).foldl (fun x i => x ||| (cnt[i]! <<< (80 + 20 * i))) 0 |||
        (if k == 5 && matchAt.contains b then 1 <<< 200 else 0)
    for k in [0:s.items.size] do
      match s.items[k]! with
      -- the exit is the segment's last item if it is a jump; one before (an `assert_in_k`) falls through
      | .ins (.instr _ ins) => cnt := cnt.modify (opIx ins) (· + 1); last := none
      | .ins (.jump ..) => cnt := cnt.modify 4 (· + 1); last := some r[k]!
      | .branch _ _ _ x =>
        last := none
        cnt := cnt.modify 4 (· + 1)
        let (kd, t) ← exitOf f.entryPc x true
        segRows := segRows.insert segRows.size (row a r[k]! kd t cnt)
        a := r[k]! + 1
        cnt := Array.replicate 7 0
      | _ => pure ()
    if cnt[6]! != 0 then throw s!"{f.name}: an instruction of no opcode in segment {s.start}"
    match last, s.exit.kind with
    | some o, _ => let (kd, t) ← exitOf f.entryPc s.exit false; segRows := segRows.insert segRows.size (row a o kd t cnt)
    | none, .next t => segRows := segRows.insert segRows.size (row a e 0 t cnt)
    | none, _ => throw s!"{f.name}: segment {s.start} leaves without a jump"
  let pcs := (List.range ((lanes.size + 63) / 64)).map fun g =>
    s!"nat_hex% \"{LayoutGen.hexOf (LayoutGen.packV (lanes.extract (64 * g) (64 * g + 64)).toList 64)}\""
  let texts : StateM (Array String) (String × String) := do
    let tablesT := s!"⟨{← listT "pcs" pcs},\n  {segRows.size}, {← ptreeT "segs" segRows Local.segW 20},\n  {← ptreeT "atoms" (blocked atomRow Local.atomW Local.atomB) (Local.atomW * Local.atomB + 1) 1},\n  " ++
      s!"{← ptreeT "ctls" ctlRow Local.ctlW 48}⟩"
    let cdT := s!"⟨{fsz}, {main}, {f.entryPc}, {ff}, layout, tables,\n  {← ptreeT "cst" (blocked cst 128 32) (128 * 32 + 1) 1},\n  " ++
      s!"{← ptreeT "wide" (blocked wide 208 16) (208 * 16 + 1) 1},\n  {← ptreeT "frame" frame 24 128},\n  {← ptreeT "self" self 21 128},\n  " ++
      s!"{← ptreeT "chain" chainRow 65 48},\n  {← ptreeT "stat" statM 136 24},\n  {← ptreeT "nx" nxM 24 128},\n  " ++
      s!"{← ptreeT "jw" jwN 22 128},\n  {← ptreeT "xw" xw 24 128}⟩"
    return (tablesT, cdT)
  let ((tablesT, cdT), defs) := texts.run #[]
  -- a large function's ranges, each from the walk's state at its start
  let n := f.instructionCount
  let runs := lay.runs
  let cuts := if n ≤ rangeMax then [] else (List.range ((n + rangeMax - 1) / rangeMax)).map fun k =>
    let a := k * rangeMax
    let jn := (List.range a).foldl (fun c o => if (lanes[o]! >>> 16) &&& 63 == 41 then c + 1 else c) 0
    let r := (List.range runs.size).foldl (fun r i => if runs[i]!.1 ≤ a then i else r) 0
    let rEnd := if r + 1 < runs.size then runs[r + 1]!.1 else n
    let st := if runs[r]!.1 == a then (r, a, 0) else (r + 1, rEnd, runs[r]!.2.1)
    (a, min rangeMax (n - a), jn, st)
  -- the segments against the code, compiled: where it fails, its states at the ranges' starts
  let segSt ← match segSim f.chunks.flatten.toArray lanes (segRows.getD · 0) segRows.size (ctlRow.getD · 0)
      (statM.getD · 0) (chainRow.getD · 0) (nxM.getD · 0) T.pows.get? f.entryPc fsz main (cuts.map (·.1)) with
    | .ok m => pure m
    | .error e => throw s!"{f.name}: its segments fail: {e}"
  let evText (ev : List (ℕ × ℕ)) : String := "[" ++ ", ".intercalate (ev.map fun (o, w) => s!"({o}, {w})") ++ "]"
  let segCuts := cuts.zipIdx.map fun ((a, m, _), k) =>
    let (si, acc, ci, lb, ev) := segSt.getD a (0, 0, 0, 0, [])
    let outT := match cuts[k + 1]? with
      | some (b, _) => let (si', acc', ci', lb', ev') := segSt.getD b (0, 0, 0, 0, [])
        s!"(BytecodeLevel.CompletenessCerts.segAt {si'} {acc'} {ci'} {lb'} {evText ev'})"
      | none => "(BytecodeLevel.CompletenessCerts.segEnd cplc)"
    s!"{a} {m} {si} {acc} {ci} {lb} {evText ev} {outT}"
  let ends := armEndsL 0 cf.body #[]
  -- the skeleton's walk, compiled: it fails here first; its states cut a large body
  -- the value table: each value's cell and selector index `+ 1` (`CompletenessCerts.vlane`), the selectors numbered in order
  let vlanes := (List.range locA.size).map fun u => (locA[u]! &&& 65535) ||| (sidOf.getD u 0 <<< 16)
  if locA.any (· ≥ 65536) then throw s!"{f.name}: a cell past 2^16"
  let nBlk := (vlanes.length + 127) / 128
  let vlanesA := vlanes.toArray
  let blkT (b : ℕ) : String := s!"nat_hex% \"{LayoutGen.hexOf (LayoutGen.packV (vlanesA.extract (128 * b) (128 * b + 128)).toList 32)}\""
  let nGrp := (nBlk + 31) / 32
  let vcDefs := String.join ((List.range nGrp).map fun g =>
    s!"/-- `{f.name}`: its value table's group {g}. -/\nnoncomputable def cplcVc_{g} : List ℕ :=\n  data% [" ++
      ", ".intercalate (((List.range nBlk).drop (32 * g)).take 32 |>.map blkT) ++ "]\n\n")
  let vcT := vcDefs ++ s!"/-- `{f.name}`: its value table (`BytecodeLevel.CompletenessCerts.vlane`). -/\nnoncomputable def cplcVc : List (List ℕ) :=\n  " ++
    s!"[{", ".intercalate ((List.range nGrp).map fun g => s!"cplcVc_{g}")}]\n\n"
  let X : Sim.Ctx := ⟨fun i => segRows.getD i 0, fun i => ctlRow.getD i 0, fun b => (ws.blocks[b]?.map (·.hi)).getD 0,
    Sim.cOf (List.replicate 6 (2 ^ 23)), acs, main, (locA.getD · 0), (sidOf.getD · 0), cf.id, cf.params.length, fsz,
    f.entryPc, pd, jt, calleeOf.get?, (chainRow.getD · 0)⟩
  let bounds ← match Sim.run X cf.body ends.toList segRows.size with
    | .ok b => pure b
    | .error e => throw s!"{f.name}: its skeleton fails at {e}"
  let npos := Local.sizeL cf.body
  let nE := ends.size
  let mut skParts : List (String × List String) := []
  if npos > skelMax then
    let mut last := 0
    let mut cutsAt : Array ℕ := #[]
    for (i, q, st) in bounds do
      if st.stk.isEmpty && !st.dead && q - (bounds[last]!.2.1) ≥ skelPiece then
        cutsAt := cutsAt.push i
        last := i
    let starts := #[0] ++ cutsAt
    for k in [0:starts.size] do
      let a := starts[k]!
      let (_, p, s0) := bounds[a]!
      let b := if k + 1 < starts.size then starts[k + 1]! else cf.body.length
      let outT := if k + 1 < starts.size then
          let (_, _, s1) := bounds[b]!
          s!"(BytecodeLevel.CompletenessCerts.partEnd {(bounds[b]!).2.1} {s1.si} {s1.c} {s1.ci} {s1.ch} {s1.nb} {s1.es.length} {s1.uq} {s1.nm} {s1.cn})"
        else s!"(BytecodeLevel.CompletenessCerts.lastEnd cplc {npos})"
      let pEnd := if k + 1 < starts.size then (bounds[b]!).2.1 else npos
      let ss := if k + 1 < starts.size then s!"((core.body.drop {a}).take {b - a})" else s!"(core.body.drop {a})"
      let es := s!"(cplcEnds.drop {nE - s0.es.length})"
      -- the piece's rows by runs of its top-level statements of about `rowsPiece` positions, each walked once
      let mut rows : List String := []
      let mut c := a
      while c < b do
        let (_, pc, sc) := bounds[c]!
        let mut d := c + 1
        while d < b && (bounds[d]!).2.1 - pc < rowsPiece do d := d + 1
        let pd := if d < b then (bounds[d]!).2.1 else pEnd
        rows := rows ++ [s!"{npos} ((core.body.drop {c}).take {d - c}) {pc} (cplcEnds.drop {nE - sc.es.length}) {pd}"]
        c := d
      skParts := skParts ++ [(s!"{npos} {ss} {p} {s0.si} {s0.c} {s0.ci} {s0.ch} {s0.nb} " ++
        s!"{es} {s0.uq} {s0.nm} {s0.cn} {outT}", rows)]
  let nx := (CompletenessWalk.tailArgsOf cf).zipIdx.filterMap fun (u, k) =>
    if locA.getD u 0 == fsz + 2 + k then some (fsz + 2 + k) else none
  return ⟨lanes, fails, String.join defs.toList, s!"[{", ".intercalate (ends.toList.map toString)}]", skParts, nx, cuts, tablesT, cdT, vcT, segCuts, ends.size⟩

end CompletenessCertsGen

/-- A function's certificate and what the files read of its data (`files`' `attempt`), computed once for both sets. -/
abbrev FnCert := String × List ℕ × ℕ × List ℕ × Array GSeg × Array ℕ × String × Array (ℕ × List (List ℕ)) ×
  Option ShareX.Out × List (ℕ × List (ℕ × ℕ × List (ℕ × ℕ))) × Std.HashMap ℕ (ℕ × List ℕ) × List (ℕ × CompletenessWalk.PC) ×
  PlumbD × Array (List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (ℕ × List ℕ))

set_option maxHeartbeats 400000 in
/-- The files of one set, and every function's certificate (`FnCert`), from `pre` where given. -/
def files (P : Core.Program) (keys : Array String) (armed : List String) (coreAt : String → String)
    (kOnly : Bool := false) (emitted : Option (List ℕ × List ℕ) := none) (pre : Array FnCert := #[]) :
    Except String (List (System.FilePath × String) × Array FnCert) := do
  -- with `emitted`: the functions whose local soundness checks are written, those not on the verified
  -- emitter, and those whose completeness certificates are, those whose completeness is not the emitter's
  let keep (j : ℕ) : Bool := match emitted with
    | some (on, _) => !on.contains j
    | none => false
  let keepC (j : ℕ) : Bool := match emitted with
    | some (_, cpl) => !cpl.contains j
    | none => false
  let fns := Data.functions.toArray
  let T := tables Data.functions
  let semMap := semTab P
  let sigs := sigsOf T fns P semMap
  let mut certs : Array String := #[]
  let mut plumbs : Array String := #[]
  let mut wins : Array (ℕ × ℕ × ℕ) := #[]
  let mut frames : Array ℕ := #[0]
  let selfByEntry : Std.HashMap ℕ (List ℕ) := (fns.toList.drop 1).foldl (fun m f =>
    m.insert f.entryPc ((factsOf T f false).env.map (·.1))) {}
  let jtab := jumpTable fns[0]!
  let calleeOf : Std.HashMap ℕ (FnId × ℕ) :=
    P.foldl (fun m cf => m.insert fns[cf.id]!.entryPc (cf.id, cf.params.length)) {}
  let expTable : Std.HashMap ℕ ℕ := logTable.fold (fun m k e => m.insert e k) {}
  let mut shares : Array (ℕ × ShareX.Out) := #[]
  let mut armRows : Array (Array (ℕ × List (List ℕ))) := #[#[]]
  let mut splits : Std.HashMap (ℕ × ℕ) (List (ℕ × ℕ × List (ℕ × ℕ))) := {}
  let mut chainedFns : Array (ℕ × String × ℕ) := #[]
  let mut layouts : Array String := #[]
  -- each function's completeness certificate: its tables and `CompletenessCerts.CD`
  let mut cplcs : Array (String × String × String) := #[]
  let mut cplcCuts : Array (List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) := #[]
  let mut segCutsOf : Array (List String) := #[]
  let mut cplcEndsOf : Array String := #[]
  let mut cplcSkParts : Array (List (String × List String)) := #[]
  let mut cplcNx : Array (List ℕ) := #[]
  let mut cplcNp : Array ℕ := #[]
  let mut cplcNEnds : Array ℕ := #[]
  -- each function's local soundness certificate (`Local.LCert`) and, if large, its ranges
  let mut locals : Array (String × Option (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ × ℕ))) := #[]
  -- each function's top-level statements, positions and code offsets (a small function's one range)
  let mut shapes : Array (ℕ × ℕ × ℕ) := #[]
  -- each function's lanes of the columns (`Local.ColHold`), code words and cells
  let mut colAtoms : Array (Array LayoutGen.DLane × Array ℕ × Array ℕ) := #[]
  -- each function's certificate and data, which depend on no other function's, in a task of its own
  let job (cf : Core.Fn) (i : ℕ) : Except String _ := do
    -- the smaller windows, or the larger ones where the smaller fail, and for `main` and
    -- `verify_sub`, whose windows `Sound`'s obligations name
    let attempt (coarse : Bool) := do
      let (c, sizes, fsz, locs, segs, (starts, los, _, insW, obs), _, _) ←
        certOf coarse T fns semMap (i + 1) cf
      let (pt, statL, _, _, acs, ent, pd) ← if kOnly then pure default else
        plumbOfFn T fns selfByEntry expTable armed (i + 1) cf locs segs fsz
      let sh ← if kOnly then pure none else some <$> ShareX.tabs (fnName cf.id) cf locs.toArray statL
      let nw := starts.size
      let sp := (List.range nw).filterMap fun w =>
        let a := starts[w]!
        let b := if w + 1 < nw then starts[w + 1]! else cf.body.length
        match splitOf maxGroup cf a b los[w]! ((insW[w]!).map (·.1)) with
        | [] => none
        | gs => some (w, gs)
      pure (c, sizes, fsz, locs, segs, starts, pt, acs, sh, sp, ent, statL, pd, obs)
    let r : FnCert ← if h : i < pre.size then pure pre[i] else if i + 1 == 1 || fnName cf.id == vsName then attempt true
      else match attempt false with
        | .ok r => pure r
        | .error _ => attempt true
    let (_, _, fsz, locs, segs, starts, _, acs, _, _, _, statL, pd, obs) := r
    -- its layout, completeness certificate, local soundness certificate and columns: only where this set has
    -- them (`keep`, `keepC`)
    let j := i + 1
    if kOnly || !(keep j || keepC j) then return (r, "", none, none)
    let (lay, ws) ← LayoutGen.layoutWith fns[j]! cf segs
    let o ← if !keepC j then pure none else do
      let o ← CompletenessCertsGen.gen T fns selfByEntry j cf fsz locs statL segs lay ws acs.toList pd jtab calleeOf
      unless o.fails.isEmpty do throw s!"{fnName cf.id}: {o.fails.size} offsets unjustified: {o.fails.toList.take 4}"
      pure (some o)
    let loc ← if !keep j then pure none else do
      let t ← LayoutGen.soundOf (factsOf T fns[j]! (i == 0)) fns[j]! locs lay ws cf (starts.toList.drop 1)
        sigs.get? (obOf fns[j]! semMap obs) T.jt.get?
      unless t.misses.isEmpty do throw s!"{fnName cf.id}: no witness for {t.misses.toList.take 4}"
      let lc ← LayoutGen.lcertText fns[j]! locs lay ws t "layout"
      let (cls, cws) ← LayoutGen.colLanes fns[j]! lay ws t
      pure (some ((lc, LayoutGen.localParts cf ws lay LayoutGen.localCode LayoutGen.localBody), (cls, cws, locs.toArray),
        (cf.body.length, (cf.body.map Local.size).foldl (· + ·) 0, fns[j]!.code.length)))
    pure (r, LayoutGen.layoutText lay, o, loc)
  -- a task per function, the largest (by instructions) started first; read back in order, so the first error is
  -- still the first function's. Lean runs them on `LEAN_NUM_THREADS` threads, each of which reserves about a
  -- gigabyte of address space (`regen-guest.sh` sets it under its limit).
  let Pa := P.toArray
  let size (i : ℕ) : ℕ := fns[i + 1]!.instructionCount
  let bySize := (Array.range Pa.size).qsort fun a b => size a > size b || (size a == size b && a < b)
  let tasks := bySize.map fun i => (i, Task.spawn fun _ => job Pa[i]! i)
  let mut results := Array.replicate Pa.size none
  let mut cache : Array FnCert := #[]
  for (i, t) in tasks do
    results := results.set! i (some t.get)
  for (cf, i) in P.zipIdx do
    let some res := results[i]! | throw s!"{fnName cf.id}: no result"
    let (r, layText, o, lc) ← res
    cache := cache.push r
    let (c, sizes, fsz, _, _, starts, pt, acs, sh, sp, ent, _, _, _) := r
    certs := certs.push c
    layouts := layouts.push layText
    -- placeholders where this run writes none of them, so each array stays indexed by function
    let o := o.getD default
    let (loc, col, shape) := lc.getD default
    cplcs := cplcs.push (o.defs ++ o.vc, o.tables, o.cd)
    cplcEndsOf := cplcEndsOf.push o.ends
    cplcSkParts := cplcSkParts.push o.skParts
    cplcNx := cplcNx.push o.nx
    cplcNp := cplcNp.push (Local.sizeL cf.body)
    cplcNEnds := cplcNEnds.push o.nEnds
    cplcCuts := cplcCuts.push o.cuts
    segCutsOf := segCutsOf.push o.segCuts
    locals := locals.push loc
    colAtoms := colAtoms.push col
    shapes := shapes.push shape
    if !ent.isEmpty then chainedFns := chainedFns.push (i + 1, fnName cf.id, starts.size)
    for (w, gs) in sp do splits := splits.insert (i + 1, w) gs
    armRows := armRows.push acs
    plumbs := plumbs.push pt
    if let some o := sh then shares := shares.push (i + 1, o)
    frames := frames.push fsz
    wins := wins ++ (sizes.zipIdx.map fun (sz, w) => (i + 1, w, sz)).toArray
  -- each function's parts (`FnInfo`): a large certificate's cells in modules of their own
  -- (`Fn/<name>/Cells{k}`), by windows
  let mut fnFiles : Array (System.FilePath × String) := #[]
  let mut infos : Array FnInfo := #[default]
  let bytecodeDataText (j : ℕ) : String :=
    let pt := (plumbs.getD (j - 1) "").replace s!"noncomputable def plumb{j} :" "noncomputable def plumb :"
    let fsz := if j == 1 then frames[1]! + fns[0]!.instructionCount else max 2 frames[j]!
    pt ++ s!"\n/-- `{fns[j]!.name}`: its frame size (`BytecodeLevel.fsN`). -/\ndef fs : ℕ := {fsz}\n"
  for (c, i) in certs.zipIdx do
    let j := i + 1
    let key := keys.getD j ""
    if key.isEmpty then throw s!"{fns[j]!.name}: no stable name in Data/NameStrings.lean"
    let parts := c.splitOn certMark
    let cells := parts.getD 0 ""
    let rest := (parts.getD 1 "").splitOn sigMark
    let defn := rest.getD 0 ""
    let callees := ((rest.getD 2 "").splitOn ",").filterMap String.toNat?
    let ren (t : String) : String := (t.replace s!"cert{j}_" "cert_").replace s!"def cert{j} :" "def cert :"
    let mut cellMods : List String := []
    let mut own := cells.replace winMark ""
    if c.length > maxFile then
      let cwins := (cells.splitOn winMark).filter (!·.isEmpty)
      let mut groups : Array String := #[""]
      for w in cwins do
        if (groups.back!).length + w.length > maxFile && !(groups.back!).isEmpty then
          groups := groups.push ""
        groups := groups.modify (groups.size - 1) (· ++ w)
      -- a window's chunks name later chunks of the same window only, so the files are independent
      for (g, k) in groups.zipIdx do
        fnFiles := fnFiles.push (packPath key s!"Cells{k}", packHeader key s!"Cells{k}"
          s!"The cells of the certificate of compiled function `{fns[j]!.name}`." ++
          "public import Guest.Check\nmeta import Guest.DataLit\n" ++ fnPreamble key ++ ren g ++ fnTail key)
      cellMods := (List.range groups.size).map fun k => packMod key s!"Cells{k}"
      own := ""
    infos := infos.push ⟨key, coreAt key, callees, codeText fns[j]!, ren own ++ ren defn, cellMods,
      (rest.getD 1 "").trimAsciiEnd.toString, if kOnly then "" else bytecodeDataText j⟩
  let packs := packsOf infos wins splits
  let n := P.length
  let bundles := String.join (packs.map fun (dir, _) => s!"public import {packMod dir "Bundle"}\n")
  let refRows (names : List String) (per : ℕ) : String :=
    "\n".intercalate ((List.range ((names.length + per - 1) / per)).map fun r =>
      "  " ++ " ".intercalate (((names.drop (per * r)).take per).map (· ++ " ::")))
  let plumbIndex := header "Plumb" "The completeness data of the guest's compiled functions, by index." ++
    bundles ++ preamble ++ "/-- `__jump_tables`: nothing. -/\ndef plumb0 : BytecodeLevel.Plumb := {}\n\n" ++
    "/-- The completeness data, by compiled function index (`Fn.«name».plumb`). -/\nnoncomputable def plumbs : List BytecodeLevel.Plumb :=\n" ++
    refRows ("plumb0" :: (List.range n).map fun i => s!"Fn.«{infos[i + 1]!.key}».plumb") 4 ++ " []\n" ++ tail
  let names := "cert0" :: (List.range n).map fun i => s!"Fn.«{infos[i + 1]!.key}».cert"
  let rows := (List.range ((names.length + 3) / 4)).map fun r =>
    "  " ++ " ".intercalate (((names.drop (4 * r)).take 4).map (· ++ " ::"))
  let index := header "Cert" "The certificates of the guest's compiled functions, by index." ++
    String.join (packs.map fun (dir, _) => s!"public import {packMod dir "Bundle"}\n") ++
    preamble ++ "/-- `__jump_tables`: its facts only. -/
noncomputable def cert0 : Check.Cert where
  facts := {}
  los := []
  cells := []
  ins := []
  nret := 0
  callees := []

/-- The certificates, by compiled function index. -/
noncomputable def certs : List Check.Cert :=
" ++ "\n".intercalate rows ++ " []
" ++ tail
  -- the layouts and the kernel's checks of them, by hash pack (`Layout`)
  let lnames (js : List ℕ) : String := match js with
    | [j] => s!"`{fns[j]!.name}`"
    | j :: js => s!"`{fns[j]!.name}` and {js.length} more"
    | [] => ""
  let layFiles := (List.range packCount).filterMap fun k =>
    let js := ((List.range (n + 1)).drop 1).filter fun j => packOf packCount (keys.getD j "") == k && (keep j || keepC j)
    if js.isEmpty then none else
    let dir := s!"P{k}"
    some (packPath dir "Layout", packHeader dir "Layout"
        s!"The layouts of compiled functions {lnames js} (`Local.Layout`), and the kernel's checks of them." ++
      "public import Guest.Local.Layout\nmeta import Guest.Packed.NatLit\n\n" ++ dataOptions ++ asyncOff ++
      String.join (js.map fun j =>
        s!"namespace {fnNs (keys.getD j "")}\n\n@[expose] public section\n\n" ++
        s!"/-- `{fns[j]!.name}`: its layout. -/\nnoncomputable def layout : Local.Layout :=\n  " ++
        layouts[j - 1]! ++ "\n\n" ++
        s!"/-- `{fns[j]!.name}`: its layout passes. -/\ntheorem layout_ok : layout.ok = true := by decide +kernel\n\n" ++
        s!"end\nend {fnNs (keys.getD j "")}\n\n"))
  -- the completeness certificates, by hash pack: the data (`Cplc`), the kernel's checks (`CplcOk`), which read
  -- each function's code from its bundle
  let bundleOf : Std.HashMap ℕ String := packs.foldl (fun m (dir, js) => js.foldl (fun m j => m.insert j dir) m) {}
  let small (j : ℕ) : Bool := (cplcCuts.getD (j - 1) []).isEmpty
  let skSmall (j : ℕ) : Bool := (cplcSkParts.getD (j - 1) []).isEmpty
  let nxOf (j : ℕ) : String := s!"{cplcNx.getD (j - 1) []}"
  let sxOf (j : ℕ) : String :=
    s!"(BytecodeLevel.CompletenessCerts.sxOf cplc (listElementOrDefault Data.cplArms {j} []) {j == 1}\n      " ++
    s!"(Check.Glob.ofSigs {viewList infos j} Data.jtTrie globSem) code {coreRef (keys.getD j "")} cert fs plumb cplcVc\n      " ++
    s!"{nxOf j} {fns[j]!.instructionCount} {cplcNp.getD (j - 1) 0})"
  let okNs (j : ℕ) (body : String) : String :=
    s!"namespace {fnNs (keys.getD j "")}\n\n@[expose] public section\n\n" ++ body ++ s!"end\nend {fnNs (keys.getD j "")}\n\n"
  let cplcFiles := ((List.range packCount).filterMap fun k =>
    let js := ((List.range (n + 1)).drop 1).filter fun j => packOf packCount (keys.getD j "") == k && keepC j
    if js.isEmpty || kOnly then none else
    let dir := s!"P{k}"
    let okHeader (m what : String) (js' : List ℕ) : String := packHeader dir m what ++
      s!"public import {packMod dir "Cplc"}\n" ++
      String.join ((js'.map fun j => bundleOf.getD j dir).eraseDups.map fun d => s!"public import {packMod d "Bundle"}\n") ++
      "public import Guest.Data.Pows\npublic import Guest.BytecodeLevel.CompletenessCerts.Seg\n\n" ++ asyncOff
    let skHeader (m what : String) (js' : List ℕ) : String := packHeader dir m what ++
      s!"public import {packMod dir "Cplc"}\npublic import Guest.BytecodeLevel.CompletenessCerts.Skel\npublic import Guest.Data.CplArms\n" ++
      "public import Guest.Data.Pows\n" ++
      String.join ((js'.map fun j => bundleOf.getD j dir).eraseDups.map fun d => s!"public import {packMod d "Bundle"}\n") ++
      String.join ((js'.flatMap fun j => infos[j]!.callees.map fun c => packMod (hashDir infos[c]!.key) "Sig").eraseDups.map
        fun m => s!"public import {m}\n") ++
      String.join ((js'.map fun j => coreAt (keys.getD j "")).eraseDups.map fun m => s!"public import {m}\n") ++ "\n" ++ asyncOff
    some <| [(packPath dir "Cplc", packHeader dir "Cplc" s!"The completeness certificates of compiled functions {lnames js} (`BytecodeLevel.CompletenessCerts.CD`)." ++
        s!"public import {packMod dir "Layout"}\npublic import Guest.BytecodeLevel.CompletenessCerts.Check\nmeta import Guest.Packed.NatLit\nmeta import Guest.DataLit\n\n" ++
        dataOptions ++
        String.join (js.map fun j =>
          let (ds, tt, ct) := cplcs[j - 1]!
          s!"namespace {fnNs (keys.getD j "")}\n\n@[expose] public section\n\n" ++ ds ++
          s!"/-- `{fns[j]!.name}`: its tables. -/\nnoncomputable def tables : Local.Tables :=\n  data% {tt}\n\n" ++
          s!"/-- `{fns[j]!.name}`: its completeness certificate. -/\nnoncomputable def cplc : BytecodeLevel.CompletenessCerts.CD :=\n  data% {ct}\n\n" ++
          s!"/-- `{fns[j]!.name}`: its arms' ends in pre-order. -/\nnoncomputable def cplcEnds : List ℕ :=\n  data% {(cplcEndsOf.getD (j - 1) "[]")}\n\n" ++
          s!"end\nend {fnNs (keys.getD j "")}\n\n")),
      (packPath dir "CplcOk", okHeader "CplcOk" s!"The kernel's completeness checks of compiled functions {lnames js}." (js.filter small) ++
        String.join ((js.filter small).map fun j => okNs j
          (s!"/-- `{fns[j]!.name}`: its offsets pass. -/\ntheorem cplc_ok : BytecodeLevel.CompletenessCerts.pcOk cplc Data.powTree code = true := by decide +kernel\n\n" ++
          s!"/-- `{fns[j]!.name}`: its segments are its code's. -/\ntheorem seg_ok : BytecodeLevel.CompletenessCerts.segOk cplc Data.powTree fs code = true := by decide +kernel\n\n")) ++
        String.join ((js.filter (!small ·)).map fun j => okNs j
          (s!"/-- `{fns[j]!.name}`: its offsets' ranges cover its code. -/\ntheorem cuts_ok :\n    BytecodeLevel.CompletenessCerts.cutsCover cplc.L 0 " ++
          listText ((cplcCuts[j - 1]!).map fun (a, m, jn, rn, e, B) => s!"({a}, {m}, {jn}, {rn}, {e}, {B})") ++
          " = true := by decide +kernel\n\n")))] ++
      -- the skeletons, a large body's in pieces, a module each
      [(packPath dir "CplcSk", skHeader "CplcSk" s!"The kernel's completeness skeletons of compiled functions {lnames js}." js ++
        String.join (js.map fun j => okNs j
          ((if skSmall j then s!"/-- `{fns[j]!.name}`: its skeleton passes. -/\ntheorem skel_ok :\n    BytecodeLevel.CompletenessCerts.skelOk {sxOf j} core.body cplcEnds = true := " ++
            "by decide +kernel\n\n" ++
            s!"/-- `{fns[j]!.name}`: its atom rows pass. -/\ntheorem rows_ok :\n    BytecodeLevel.CompletenessCerts.rowsOk {sxOf j} " ++
            "(Local.sizeLR core.body) core.body 0 cplcEnds 0 (Local.sizeLR core.body) = true := by decide +kernel\n\n" else "") ++
            s!"/-- `{fns[j]!.name}`: its instruction count. -/\ntheorem ni_ok : code.chunks.flatten.length = {fns[j]!.instructionCount} := " ++
            "by rw [← BytecodeLevel.CompletenessCerts.lenFlat_eq]; decide +kernel\n\n" ++
            s!"/-- `{fns[j]!.name}`: its parameters are its first values. -/\ntheorem params_ok :\n    (core.params == (List.range core.params.length).map Core.V.n) = true := by decide +kernel\n\n" ++
            s!"/-- `{fns[j]!.name}`: its fixed cells', next frame's and callees' tables. -/\ntheorem tabs_ok : BytecodeLevel.CompletenessCerts.tabsOk {sxOf j} = true := by decide +kernel\n\n")))] ++
      -- the function-wide checks that read no table but the value table, apart from the skeletons'
      [(packPath dir "CplcSkFn", packHeader dir "CplcSkFn" s!"The kernel's checks of the bodies, value tables and next frames of compiled functions {lnames js}." ++
        s!"public import {packMod dir "Cplc"}\npublic import Guest.BytecodeLevel.CompletenessCerts.Skel\n" ++
        String.join ((js.map fun j => bundleOf.getD j dir).eraseDups.map fun d => s!"public import {packMod d "Bundle"}\n") ++
        String.join ((js.map fun j => coreAt (keys.getD j "")).eraseDups.map fun m => s!"public import {m}\n") ++ "\n" ++ asyncOff ++
        String.join (js.map fun j => okNs j (
            s!"/-- `{fns[j]!.name}`: its next frame's cells. -/\ntheorem nx_ok :\n    BytecodeLevel.nextCells cert.locs fs (BytecodeLevel.tailArgsL core) = {nxOf j} := " ++
            "by decide +kernel\n\n" ++
            s!"/-- `{fns[j]!.name}`: its body returns only at its end. -/\ntheorem last_ok : BytecodeLevel.CompletenessCerts.lastOkS core.body = true := " ++
            "by rw [← BytecodeLevel.CompletenessCerts.lastOkR_eq]; decide +kernel\n\n" ++
            s!"/-- `{fns[j]!.name}`: its value table holds its cells. -/\ntheorem vc_ok : BytecodeLevel.CompletenessCerts.vcOk cplcVc cert.locs = true := by decide +kernel\n\n" ++
            (if skSmall j then "" else
              s!"/-- `{fns[j]!.name}`: its body's positions. -/\ntheorem size_ok : Local.sizeL core.body = {cplcNp.getD (j - 1) 0} := " ++
              "by rw [← Local.sizeLR_eq]; decide +kernel\n\n" ++
              s!"/-- `{fns[j]!.name}`: its arms' ends. -/\ntheorem ends_ok : cplcEnds.length = {cplcNEnds.getD (j - 1) 0} := by decide +kernel\n\n"))))] ++
      (((js.filter (!skSmall ·)).flatMap fun j => (cplcSkParts[j - 1]!).zipIdx.map fun ((t, rs), k) => (j, k, t, rs)).zipIdx.map
        fun ((j, k, t, rs), i) =>
          (packPath dir s!"CplcSk{i + 1}", skHeader s!"CplcSk{i + 1}" s!"The kernel's completeness skeleton of `{fns[j]!.name}`, piece {k}." [j] ++
            okNs j (s!"/-- `{fns[j]!.name}`: its skeleton's piece {k} passes. -/\ntheorem skel_ok_{k} :\n    " ++
              s!"BytecodeLevel.CompletenessCerts.skelPart {sxOf j} {t} = true := by decide +kernel\n\n" ++
              String.join (rs.zipIdx.map fun (r, m) =>
                s!"/-- `{fns[j]!.name}`: its piece {k}'s atom rows, run {m}. -/\ntheorem rows_ok_{k}_{m} :\n    " ++
                s!"BytecodeLevel.CompletenessCerts.rowsTo {sxOf j} {r} = true := by decide +kernel\n\n")))) ++
      -- a large function's offsets by ranges, a module each
      ((js.filter (!small ·)).flatMap fun j => (cplcCuts[j - 1]!).zipIdx.map fun (c, k) => (j, k, c)).zipIdx.map
        fun ((j, k, (a, m, jn, rn, e, B)), i) =>
          (packPath dir s!"CplcOk{i + 1}", okHeader s!"CplcOk{i + 1}" s!"The kernel's completeness check of `{fns[j]!.name}`'s offsets from {a}." [j] ++
            okNs j (s!"/-- `{fns[j]!.name}`: its offsets from {a} pass. -/\ntheorem cplc_ok_{k} :\n    " ++
              s!"BytecodeLevel.CompletenessCerts.pcRange cplc Data.powTree code {a} {m} {jn} {rn} {e} {B} = true := by decide +kernel\n\n" ++
              s!"/-- `{fns[j]!.name}`: its segments against its offsets from {a}. -/\ntheorem seg_ok_{k} :\n    " ++
              s!"BytecodeLevel.CompletenessCerts.segRange cplc Data.powTree fs code {(segCutsOf.getD (j - 1) []).getD k ""} = true := by decide +kernel\n\n"))).flatten
  -- each function's completeness from its pack's checks and the links (`CompletenessCerts.cplcOk_mk`), in blocks of
  -- `fnBlock` functions as `Checked/Fn{b}` (`BytecodeLevel/CplcFn/Fn{b}`), and their index (`BytecodeLevel/CplcFn`)
  let piecesOf (j : ℕ) (k : String) (count : ℕ → ℕ) : List String :=
    let js := ((List.range (n + 1)).drop 1).filter fun j' =>
      packOf packCount (keys.getD j' "") == packOf packCount (keys.getD j "") && keepC j'
    ((js.flatMap fun j' => (List.range (count j')).map fun _ => j').zipIdx.filter (·.1 == j)).map fun (_, i) =>
      packMod (hashDir (keys.getD j "")) s!"{k}{i + 1}"
  let cplcGlue (j : ℕ) : String :=
    let F := s!"Fn.«{keys.getD j ""}»"
    let K := (cplcSkParts.getD (j - 1) []).length
    let hp (i : ℕ) : String := (List.range i).foldl (fun acc k => s!"(at_next {F}.skel_ok_{k} rfl {F}.size_ok {acc})") "rfl"
    let walk := if skSmall j then s!"(skelWalk_of_skelOk {F}.skel_ok)" else
      let chain := (List.range K).foldr (fun i rest =>
        if i + 1 == K then s!"(walkFrom_last {F}.skel_ok_{i} {F}.size_ok {hp i})"
        else s!"(walkFrom_piece {F}.skel_ok_{i} {F}.size_ok {hp i} (by rw [{F}.ends_ok])\n      {rest})") ""
      s!"(skelWalk_of_pieces {F}.skel_ok_0 {F}.size_ok\n      {chain})"
    let rows := if skSmall j then s!"(rowsOn_allR {F}.rows_ok)" else
      let rs := (cplcSkParts.getD (j - 1) []).zipIdx.flatMap fun ((_, ms), i) =>
        (List.range ms.length).map fun m => s!"{F}.rows_ok_{i}_{m}"
      "(" ++ rs.foldr (fun r acc => s!"rowsFrom_step {r} rfl {F}.size_ok\n      ({acc})") "rowsFrom_end" ++ " rfl)"
    let R := (cplcCuts.getD (j - 1) []).length
    let segs := if small j then s!"(fun _ ↦ segOk_sound {F}.seg_ok)" else
      let chain := (List.range R).foldr (fun r rest =>
        if r + 1 == R then s!"(RangesOk.last rfl {F}.seg_ok_{r})"
        else s!"(RangesOk.cons rfl rfl (by rw [{F}.ni_ok]; decide) {F}.seg_ok_{r}\n      {rest})") ""
      s!"(fun hf ↦ segFacts_of_rangesOk hf\n      {chain})"
    let just := if small j then s!"(fun _ ↦ pcOk_sound {F}.layout_ok {F}.cplc_ok)" else
      let mems := (List.range R).foldr (fun r rest => s!"(List.forall_mem_cons.mpr ⟨{F}.cplc_ok_{r}, {rest}⟩)")
        "(List.forall_mem_nil _)"
      s!"(fun hf i hi ↦ offJust_of_cuts (D := {F}.cplc) {F}.layout_ok hf _ 0 {F}.cuts_ok\n      {mems} i (Nat.zero_le _) hi)"
    s!"theorem ok{j} : CplOk {j} :=\n  cplOk_of <| cplcOk_mk (by decide) (by decide) link{j} plumbEq{j} fsEq{j} rfl {F}.nx_ok\n    {walk}\n" ++
      s!"    {if skSmall j then "rfl" else s!"{F}.size_ok"} {rows}\n" ++
      s!"    {F}.layout_ok {F}.tabs_ok {F}.vc_ok {F}.last_ok {F}.params_ok {F}.ni_ok (by decide)\n" ++
      s!"    {segs}\n    {just}\n\n"
  let cplcBlocks := (((List.range ((n + fnBlock - 1) / fnBlock)).map fun b =>
    ((List.range fnBlock).map (b * fnBlock + 1 + ·)).filter fun j => j ≤ n && keepC j).zipIdx).filter (!·.1.isEmpty)
  let glueFiles := if kOnly then [] else cplcBlocks.map fun (js, b) =>
    let mods := js.flatMap fun j =>
      let d := hashDir (keys.getD j "")
      [packMod d "CplcSk", packMod d "CplcSkFn", packMod d "CplcOk", packMod d "Layout"] ++
        piecesOf j "CplcSk" (fun j' => if skSmall j' then 0 else (cplcSkParts.getD (j' - 1) []).length) ++
        piecesOf j "CplcOk" (fun j' => (cplcCuts.getD (j' - 1) []).length)
    (cplcFnDir / s!"Fn{b}.lean",
      s!"/-\n  Guest.BytecodeLevel.CplcFn.Fn{b}\n\n  Generated by `lake exe guest-cert` (guest/cli/GuestCert.lean); do not edit.\n" ++
      "  Compiled functions are complete, from their packs' local checks and the links.\n-/\n\nmodule\n\n" ++
      "public import Guest.BytecodeLevel.CplOk\nimport Guest.BytecodeLevel.CompletenessCerts.Ok\n" ++
      s!"import Guest.Checked.Fn{b}\nimport Guest.Checked.Link{b / (linkBlock / fnBlock)}\n" ++
      String.join (mods.eraseDups.map fun m => s!"import {m}\n") ++
      "\nnamespace LeanVM.Guest.BytecodeLevel.CplcFn\n\nopen LeanVM.Guest.Checked LeanVM.Guest.BytecodeLevel.CompletenessCerts\n\n@[expose] public section\n\n" ++
      String.join (js.map cplcGlue) ++ "end\nend LeanVM.Guest.BytecodeLevel.CplcFn\n")
  let glueIndex := if kOnly then [] else [(("Guest/BytecodeLevel" : System.FilePath) / "CplcFn.lean",
    "/-\n  Guest.BytecodeLevel.CplcFn\n\n  Generated by `lake exe guest-cert` (guest/cli/GuestCert.lean); do not edit.\n" ++
      "  The compiled functions whose completeness is not the verified emitter's (`Emit/All.lean`'s `onCpl`) are\n" ++
      "  complete, from their packs' local checks.\n-/\n\nmodule\n\n" ++
      String.join (cplcBlocks.map fun (_, b) => s!"public import Guest.BytecodeLevel.CplcFn.Fn{b}\n"))]
  -- the local soundness certificates, by hash pack (`Local`)
  let localFiles := ((List.range packCount).filterMap fun k =>
    let js := ((List.range (n + 1)).drop 1).filter fun j => packOf packCount (keys.getD j "") == k && keep j
    if js.isEmpty || kOnly then none else
    let dir := s!"P{k}"
    some [(packPath dir "Local", packHeader dir "Local" s!"The local soundness certificates of compiled functions {lnames js} (`Local.LCert`)." ++
        s!"public import {packMod dir "Layout"}\npublic import Guest.Local.Check\nmeta import Guest.Packed.NatLit\nmeta import Guest.DataLit\n\n" ++
        dataOptions ++
        String.join (js.map fun j =>
          okNs j (s!"/-- `{fns[j]!.name}`: its local soundness certificate. -/\nnoncomputable def lcert : Local.LCert :=\n  " ++
            (locals[j - 1]!).1 ++ "\n\n")))]).flatten
  -- the local soundness checks, the atoms by columns (`Local.LocalPass.of_cols`), in `Pack/Cols`: the small
  -- functions in batches of whole packs (`W{b}`, their atoms' chunks `K{b}_{c}`), each large function apart
  -- (its whole-vector checks `GW{j}`, code ranges `GC{j}_{i}`, body parts `GP{j}_{g}`, atoms' chunks
  -- `GK{j}_{c}`, and what they give, `GL{j}`)
  let colDir := "Cols"
  -- the modules' prefix, and their namespaces' (the namespace kept apart from the module)
  let colPre := s!"Guest.Pack.«{colDir}»."
  let colNs := s!"LeanVM.Guest.Pack.«{colDir}»."
  let isSmall (j : ℕ) : Bool := (locals[j - 1]!).2.isNone
  let view (j : ℕ) : String := s!"(Check.Glob.ofSigs {viewList infos j} Data.jtTrie globSem)"
  let thm (j : ℕ) (name what stmt : String) : String :=
    s!"/-- `{fns[j]!.name}`: {what}. -/\ntheorem {name} :\n    {stmt} = true := by decide +kernel\n\n"
  let total (j : ℕ) : ℕ := (shapes.getD (j - 1) default).2.1
  let codeN (j : ℕ) : ℕ := (shapes.getD (j - 1) default).2.2
  let imports (js : List ℕ) : String :=
    String.join ((js.map fun j => hashDir (keys.getD j "")).eraseDups.map fun d =>
      s!"public import {packMod d "Local"}\npublic import {packMod d "Layout"}\n") ++
    String.join ((js.map fun j => bundleOf.getD j (hashDir (keys.getD j ""))).eraseDups.map fun d =>
      s!"public import {packMod d "Bundle"}\n") ++
    String.join ((js.map fun j => infos[j]!.coreMod).eraseDups.map fun m => s!"public import {m}\n") ++
    String.join ((js.flatMap fun j => infos[j]!.callees.map fun c => packMod (hashDir infos[c]!.key) "Sig").eraseDups.map
      fun m => s!"public import {m}\n") ++
    "public import Guest.Data.Pows\npublic import Guest.CheckView\npublic import Guest.Local.ColHold\n"
  let colHeader (m what : String) (js : List ℕ) (more : List String) : String :=
    packHeader colDir m what ++ imports js ++ String.join (more.map fun x => s!"public import {x}\n") ++ "\n" ++ asyncOff
  let colPart (j : ℕ) (a m p pN arms i : ℕ) : String :=
    thm j s!"local_col_ok_{i}" s!"its body from position {p} passes, its atoms by columns"
      s!"lcert.partOkA (lcert.atomColC (cert.withPows Data.powTree)) {view j} (cert.withPows Data.powTree) ((core.body.drop {a}).take ({a + m} - {a})) {p} {pN} {arms}"
  -- the segments `(t, a, len)` of the positions of functions `js` (`t` an index into `js`), in chunks of
  -- `colAtomChunk` lanes
  let segsOf (js : List ℕ) : List (List (ℕ × ℕ × ℕ)) := Id.run do
    let cap := LayoutGen.colAtomChunk
    let mut out : Array (List (ℕ × ℕ × ℕ)) := #[]
    let mut cur : Array (ℕ × ℕ × ℕ) := #[]
    let mut used := 0
    for (j, t) in js.zipIdx do
      let tot := total j
      let mut a := 0
      for _ in [0:tot] do
        if a ≥ tot then break
        if used == cap then
          out := out.push cur.toList
          cur := #[]
          used := 0
        let len := min (tot - a) (cap - used)
        cur := cur.push (t, a, len)
        used := used + len
        a := a + len
    unless cur.isEmpty do out := out.push cur.toList
    return out.toList
  -- a chunk's module: its witness words, its segments, the networks of its joins, and its checks
  let chunkText (m what : String) (js : List ℕ) (segs : List (ℕ × ℕ × ℕ)) : String :=
    let lanes := (segs.toArray.flatMap fun (t, a, len) =>
      let j := js[t]!
      ((colAtoms.getD (j - 1) default).1.extract a (a + len)).map fun l => (l.cols (codeN j) t, t))
    let fnsT := (js.map fun j => let c := colAtoms.getD (j - 1) default; (c.2.1, c.2.2)).toArray
    let cols := lanes.map (·.1)
    let J := LayoutGen.joinData cols (lanes.map (·.2)) fnsT
    let N := lanes.size
    let hexL (vs : List ℕ) (dg : ℕ) : String := s!"nat_hex% \"{LayoutGen.lanesHex vs dg}\""
    let listL (vss : List (List ℕ)) (dg : ℕ) : String := "[" ++ ", ".intercalate (vss.map (hexL · dg)) ++ "]"
    let stagesL (ctl : String) (st : Array (Bool × ℕ)) : String :=
      "[" ++ ", ".intercalate (st.toList.zipIdx.map fun ((i, d), s) => s!"⟨true, {i}, {d}, {ctl}, {s}⟩") ++ "]"
    let col (f : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) : String := hexL (cols.toList.map f) 64
    let ns := colNs ++ m
    let d0 := s!"{fnNs (keys.getD (js.headD 0) "")}.lcert"
    let segsT := "[" ++ ", ".intercalate (segs.map fun (t, a, len) => s!"({t}, {a}, {len})") ++ "]"
    packHeader colDir m what ++ "public import Guest.Local.ColHold\n" ++
      String.join ((js.map fun j => hashDir (keys.getD j "")).eraseDups.map fun d => s!"public import {packMod d "Local"}\n") ++
      "meta import Guest.Packed.NatLit\n\n" ++ dataOptions ++
      s!"namespace {ns}\n\nopen Local.ColJoin Local.ColHold\n\n@[expose] public section\n\n" ++
      s!"noncomputable def wit0 : ℕ := {col (·.2.1)}\n\nnoncomputable def wit1 : ℕ := {col (·.2.2.1)}\n\n" ++
      s!"noncomputable def wit2 : ℕ := {col (·.2.2.2.1)}\n\n" ++
      s!"/-- The local certificates, by the segments' function index. -/\nnoncomputable def certs : List Local.LCert :=\n  [{", ".intercalate (js.map fun j => s!"{fnNs (keys.getD j "")}.lcert")}]\n\n" ++
      s!"/-- The segments: function, first position, positions. -/\nnoncomputable def segs : List (ℕ × ℕ × ℕ) := {segsT}\n\n" ++
      s!"/-- The columns: the records' atom lanes, the witness words, the records' pointer lanes and VCELL blocks. -/\n" ++
      s!"noncomputable def cols : ℕ → ℕ := colsX certs {d0} segs wit0 wit1 wit2\n\n" ++
      s!"noncomputable def codeSegs : List (List (ℕ × ℕ × ℕ)) := {J.codeSegs}\n\n" ++
      s!"noncomputable def codeCtl : List ℕ := {listL J.codeCtl 64}\n\n" ++
      s!"noncomputable def codeStages : List Packed.MStage := {stagesL "codeCtl" J.codeSt}\n\n" ++
      s!"noncomputable def cellSegs : List (List (ℕ × ℕ × ℕ)) := {J.cellSegs}\n\n" ++
      s!"noncomputable def cellCtl : List ℕ := {listL J.cellCtl 16}\n\n" ++
      s!"noncomputable def cellStages : List Packed.MStage := {stagesL "cellCtl" J.cellSt}\n\nend\n\n" ++
      s!"/-- The atom test, the readers' pins and the CODE and VCELL joins pass on the records' lanes. -/\npublic theorem chk :\n" ++
      s!"    (Nat.beq {N} ((segs.map (·.2.2)).sum) && holdSegsOk certs {d0} segs &&\n" ++
      s!"      Packed.allOne Local.ColAtom.atomW {N} cols Local.ColAtom.atomT.toL && Packed.allOne Local.ColAtom.atomW {N} cols pinT.toL &&\n" ++
      s!"      codeJoinOk certs {d0} {J.d} {J.mc} codeStages (fun k ↦ cols (1 + k)) {J.S} codeSegs &&\n" ++
      s!"      cellJoinOk certs {d0} {N} {J.d} {J.mv} cellStages (cols 0) (cols 5) {J.SV} cellSegs) = true := by\n  decide +kernel\n\n" ++
      s!"/-- **Every segment's atoms hold.** -/\npublic theorem hold : ∀ n < segs.length, (certs.getD (segs.getD n (0, 0, 0)).1 {d0}).HoldRange\n" ++
      s!"    (segs.getD n (0, 0, 0)).2.1 ((segs.getD n (0, 0, 0)).2.1 + (segs.getD n (0, 0, 0)).2.2) :=\n  chunk_hold chk\n\n" ++
      s!"end {ns}\n"
  -- the atoms of function `j` hold at its positions, from its pieces `(chunk, segment, first, count)`
  let holdThm (pieces : List (String × ℕ × ℕ × ℕ)) (j : ℕ) : String :=
    let one (p : String × ℕ × ℕ × ℕ) : String :=
      s!"(Local.ColHold.hold_of {colNs}{p.1}.hold (n := {p.2.1}) (by decide) rfl rfl rfl :\n      lcert.HoldRange {p.2.2.1} {p.2.2.1 + p.2.2.2})"
    let chain := match pieces.reverse with
      | [] => "Local.HoldRange.empty 0"
      | last :: rest => rest.foldl (fun acc p => s!"(Local.HoldRange.trans {one p}\n    {acc})") (one last)
    s!"/-- `{fns[j]!.name}`: the atoms its records name hold. -/\ntheorem atoms_hold : lcert.HoldRange 0 {total j} :=\n  {chain}\n\n"
  let passThm (j : ℕ) (nc np : ℕ) : String :=
    let names (pre : String) (k : ℕ) : String := (List.range k).foldr (fun i t => s!"(And.intro {pre}{i} {t})") "trivial"
    s!"/-- `{fns[j]!.name}`: what its local soundness checks give. -/\n" ++
      s!"theorem local_pass : Local.LocalPass lcert {view j} code core (cert.withPows Data.powTree) :=\n  " ++
      s!"Local.LocalPass.of_cols layout_ok local_whole_ok local_cover_ok\n    {names "local_code_ok_" nc}\n    " ++
      s!"{names "local_col_ok_" np} atoms_hold (by decide +kernel)\n\n"
  let colRoute : List (System.FilePath × String) × Std.HashMap ℕ String := if kOnly then ([], {}) else Id.run do
    let mut files : Array (System.FilePath × String) := #[]
    -- the chunks' modules, each computed in a task of its own (`chunkText` sorts its networks), by their index in `files`
    let mut pend : Array (ℕ × Task String) := #[]
    let mut pass : Std.HashMap ℕ String := {}
    -- the small functions in batches of whole packs of about `colRows` positions and offsets
    let packJs := (List.range packCount).map fun k =>
      ((List.range (n + 1)).drop 1).filter fun j => packOf packCount (keys.getD j "") == k && isSmall j && keep j
    let mut batches : Array (List ℕ) := #[]
    let mut cur : Array ℕ := #[]
    let mut rows := 0
    for js in packJs do
      let r := js.foldl (fun a j => a + LayoutGen.colCostOf (total j) (codeN j)) 0
      if !cur.isEmpty && rows + r > LayoutGen.colCost then
        batches := batches.push cur.toList
        cur := #[]
        rows := 0
      cur := cur ++ js.toArray
      rows := rows + r
    unless cur.isEmpty do batches := batches.push cur.toList
    -- the atoms' chunks over every small function, in the batches' order (`t` an index into `small`),
    -- each module naming the functions of its segments only
    let small := batches.toList.flatten
    let chunks := segsOf small
    for (segs, c) in chunks.zipIdx do
      let ts := (segs.map (·.1)).eraseDups
      let segsL := segs.map fun (t, a, len) => (ts.idxOf t, a, len)
      let jsL := ts.map fun t => small.getD t 0
      pend := pend.push (files.size, Task.spawn fun _ =>
        chunkText s!"K{c}" s!"The columnar atom checks of compiled functions {lnames jsL}." jsL segsL)
      files := files.push (packPath colDir s!"K{c}", "")
    let pieces (t : ℕ) : List (String × ℕ × ℕ × ℕ) := chunks.zipIdx.flatMap fun (segs, c) =>
      segs.zipIdx.filterMap fun ((t', a, len), i) =>
        if t' == t then some (s!"K{c}", i, a, len) else none
    let mut t0 := 0
    for (js, b) in batches.toList.zipIdx do
      let tb := t0
      t0 := t0 + js.length
      let ks := (chunks.zipIdx.filter fun (segs, _) => segs.any fun (t, _, _) => tb ≤ t && t < tb + js.length).map (·.2)
      let body := String.join (js.zipIdx.map fun (j, t) =>
        let t := tb + t
        let (len, tot, nn) := shapes[j - 1]!
        okNs j (thm j "local_whole_ok" "its whole-vector checks pass" "lcert.wholeOk code core (cert.withPows Data.powTree)" ++
          thm j "local_cover_ok" "its code and body are one range each"
            s!"(Local.rangesCover 0 [(0, {nn}, 0)] lcert.lay.n && [(0, {nn}, 0)].all (fun t ↦ Nat.blt t.2.2 lcert.lay.nr) && Local.partsCover 0 0 [(0, {len}, 0, {tot}, 0)] core.body.length)" ++
          thm j "local_code_ok_0" "its code passes" s!"(lcert.codeRange code 0 {nn} 0 && lcert.spineRange 0 {nn})" ++
          colPart j 0 len 0 tot 0 0 ++ holdThm (pieces t) j ++ passThm j 1 1))
      files := files.push (packPath colDir s!"W{b}", colHeader s!"W{b}"
        s!"The local soundness checks of compiled functions {lnames js}, their atoms by columns." js
        (ks.map fun c => colPre ++ s!"K{c}") ++ body)
      for j in js do pass := pass.insert j (colPre ++ s!"W{b}")
    -- each large function apart
    for j in ((List.range (n + 1)).drop 1).filter (fun j => !isSmall j && keep j) do
      match (locals[j - 1]!).2 with
      | none => pure ()
      | some (_, codes, parts) =>
        let codesT := "[" ++ ", ".intercalate (codes.map fun (a, m, r) => s!"({a}, {m}, {r})") ++ "]"
        let partsT := "[" ++ ", ".intercalate (parts.map fun (a, m, p, pN, arms) => s!"({a}, {a + m}, {p}, {pN}, {arms})") ++ "]"
        let mut mods : Array String := #[]
        -- the whole-vector checks in three modules: the root block's and the cuts' each walk the whole body
        files := files.push (packPath colDir s!"GW{j}", colHeader s!"GW{j}" s!"The whole-vector checks of `{fns[j]!.name}` but its root's and cuts'." [j] [] ++
          okNs j (thm j "local_whole_r" "its whole-vector checks but the root's and the cuts' pass" "lcert.wholeR code core (cert.withPows Data.powTree)" ++
            thm j "local_cover_ok" "its code's and body's ranges cover them"
              (s!"(Local.rangesCover 0 {codesT} lcert.lay.n && {codesT}.all (fun t ↦ Nat.blt t.2.2 lcert.lay.nr) && " ++
                s!"Local.partsCover 0 0 {partsT} core.body.length)")))
        files := files.push (packPath colDir s!"GR{j}", colHeader s!"GR{j}" s!"The root block's check of `{fns[j]!.name}`." [j] [] ++
          okNs j (thm j "local_root_ok" "its root block passes" "lcert.rootOk (Local.sizeLR core.body)"))
        files := files.push (packPath colDir s!"GU{j}", colHeader s!"GU{j}" s!"The cuts' check of `{fns[j]!.name}`." [j] [] ++
          okNs j (thm j "local_cuts_ok" "its cuts pass" "lcert.cutsOk (cert.withPows Data.powTree) core"))
        mods := mods.push (colPre ++ s!"GW{j}") |>.push (colPre ++ s!"GR{j}") |>.push (colPre ++ s!"GU{j}")
        for ((a, m, r), i) in codes.zipIdx do
          files := files.push (packPath colDir s!"GC{j}_{i}", colHeader s!"GC{j}_{i}" s!"A code range of `{fns[j]!.name}`." [j] [] ++
            okNs j (thm j s!"local_code_ok_{i}" s!"its code from offset {a} passes"
              s!"(lcert.codeRange code {a} {m} {r} && lcert.spineRange {a} {m})"))
          mods := mods.push (colPre ++ s!"GC{j}_{i}")
        let g := LayoutGen.partGroup
        for k in [0:(parts.length + g - 1) / g] do
          let ps := (parts.zipIdx.drop (k * g)).take g
          files := files.push (packPath colDir s!"GP{j}_{k}", colHeader s!"GP{j}_{k}"
            s!"Body ranges of `{fns[j]!.name}`, their atoms by columns." [j] [] ++
            okNs j (String.join (ps.map fun ((a, m, p, pN, arms), i) => colPart j a m p pN arms i)))
          mods := mods.push (colPre ++ s!"GP{j}_{k}")
        let chunks := segsOf [j]
        for (segs, c) in chunks.zipIdx do
          pend := pend.push (files.size, Task.spawn fun _ =>
            chunkText s!"GK{j}_{c}" s!"The columnar atom checks of `{fns[j]!.name}`, chunk {c}." [j] segs)
          files := files.push (packPath colDir s!"GK{j}_{c}", "")
          mods := mods.push (colPre ++ s!"GK{j}_{c}")
        let pieces := chunks.zipIdx.flatMap fun (segs, c) => segs.zipIdx.map fun ((_, a, len), i) => (s!"GK{j}_{c}", i, a, len)
        files := files.push (packPath colDir s!"GL{j}", colHeader s!"GL{j}"
          s!"What the local soundness checks of `{fns[j]!.name}` give." [j] mods.toList ++
          okNs j (holdThm pieces j ++
            s!"/-- `{fns[j]!.name}`: its whole-vector checks pass. -/\ntheorem local_whole_ok :\n" ++
            "    lcert.wholeOk code core (cert.withPows Data.powTree) = true :=\n" ++
            "  Local.LCert.wholeOk_of _ local_root_ok local_cuts_ok local_whole_r\n\n" ++
            passThm j codes.length parts.length))
        pass := pass.insert j (colPre ++ s!"GL{j}")
    for (i, t) in pend do
      files := files.modify i fun (p, _) => (p, t.get)
    return (files.toList, pass)
  let colFiles := colRoute.1
  let passMod := colRoute.2
  -- each function's `LocalPass`, its code, core IR and certificate the program's (`Checked/Link*`), its view
  -- `glob` (`Checked/Fn*`'s `link{j}`), in modules of `fnBlock` functions, and their index (`Checked/LocalPass`)
  let lpBlocks := ((List.range ((n + fnBlock - 1) / fnBlock)).map fun b =>
    (((List.range fnBlock).map (b * fnBlock + 1 + ·)).filter fun j => j ≤ n && keep j, b)).filter (!·.1.isEmpty)
  let lpFiles := if kOnly then [] else lpBlocks.map fun (js, b) =>
    (checkedDir / s!"LocalPass{b}.lean", checkedHeader s!"LocalPass{b}" "Each compiled function's local soundness checks, for the program's code, core IR and certificate." ++
      "public import Guest.Local.Pass\npublic import Guest.CheckWinC\n" ++
      String.join ((List.range ((n + linkBlock - 1) / linkBlock)).map fun c => s!"import Guest.Checked.Link{c}\n") ++
      s!"import Guest.Checked.Fn{b}\n" ++
      String.join ((js.map fun j => passMod.getD j "").eraseDups.map fun m => s!"import {m}\n") ++
      "\nnamespace LeanVM.Guest.Checked\n\nopen LeanVM.Guest.Check\n\n@[expose] public section\n\n" ++
      String.join (js.map fun j =>
        s!"theorem localPass{j} : (∃ D, Local.LocalPass D glob (fnOf {j}) (coreOf {j}) (certOf {j})) ∧\n" ++
          s!"    (certOf {j}).facts.fpOne = ({j} == 1) := by\n" ++
          s!"  rw [code{j}, core{j}, cert{j}]\n" ++
          s!"  exact ⟨⟨_, Fn.«{keys.getD j ""}».local_pass.congr link{j}.view.symm⟩, rfl⟩\n\n") ++
      "end\nend LeanVM.Guest.Checked\n")
  let lpIndex := if kOnly then [] else [(checkedDir / "LocalPass.lean", checkedHeader "LocalPass"
    "The local soundness checks of the compiled functions the verified emitter does not cover (`Emit/All.lean`)." ++
    String.join (lpBlocks.map fun (_, b) => s!"public import Guest.Checked.LocalPass{b}\n"))]
  let nPow := (powTop (T.pows.toArray.qsort (·.1 < ·.1)) powCut 0).2.length
  let checked := checkedFiles infos packs (oblFnsOf semMap P) wins (T.pows.toArray.qsort (·.1 < ·.1)) nPow splits
    !kOnly
  let kFiles := (([("Pows", powsFile T), ("GTab", gtabFile),
      ("FrameSizes", framesFile frames.toList fns[0]!.instructionCount)] ++
      [("Cert", index)]).map fun (n, t) => (dataDir / (n ++ ".lean"), t)) ++ fnFiles.toList ++ checked
  if kOnly then return (kFiles, cache)
  if emitted.isSome then
    return (localFiles ++ colFiles ++ lpFiles ++ lpIndex ++ layFiles ++ cplcFiles ++ glueFiles ++ glueIndex ++
      checkedFiles infos packs (oblFnsOf semMap P) wins (T.pows.toArray.qsort (·.1 < ·.1)) nPow splits true keep, cache)
  let armsText ← CplK.armsFile P armRows.toList
  let (packed, shareGlue) := SharePack.files infos packs shares frames[1]!
  return ((([("Pows", powsFile T), ("GTab", gtabFile),
      ("FrameSizes", framesFile frames.toList fns[0]!.instructionCount)] ++
      [("Cert", index), ("Plumb", plumbIndex)]).map fun (n, t) =>
    (dataDir / (n ++ ".lean"), t)) ++ fnFiles.toList ++ checked ++
    [sharedIndex P.length shareGlue] ++
    [(dataDir / "CplArms.lean", armsText)] ++ CplK.chainedFiles chainedFns.toList (fun j => infos[j]!.key) ++ packed,
    cache)

/-- A module of the checks the verified emitter replaces (the second set): a pack's `Local.lean`, `Layout.lean` and
`Cplc*`, `Pack/Cols/`, `Checked/LocalPass*`, `Checked/Static*`, `BytecodeLevel/CplcFn*`. -/
def localFamily (p : System.FilePath) : Bool :=
  let n := p.fileName.getD ""
  n == "Local.lean" || n == "Layout.lean" || (n.startsWith "Cplc" && p.toString.startsWith packRoot.toString) ||
    p.toString.startsWith (packRoot / "Cols").toString ||
    p.toString.startsWith (checkedDir / "LocalPass").toString || p.toString.startsWith (checkedDir / "Static").toString ||
    p.toString.startsWith cplcFnDir.toString || p.toString == (cplcFnDir.toString ++ ".lean")

/-! ## Packs by groups

A pack's module of a small family costs Lake and `lean` a fixed price, its imports' closure listed and loaded, above
its pack's part. The families `groupedFams` are written by groups of packs, as `scripts/genfiles.py`'s `group_packs`
writes the core route's: pack `dir`'s part of family `fam` sits in `Pack/«G<i>»/<fam>.lean`, `i` its `packGroup`, so
an edit to a function rebuilds its group's importers, which its group's modules of the core route rebuild already; so
does a pack's sharing checks when they fit one module (`Shared0`, no `Shared1`), in `Pack/«G<i>»/Shared.lean`. The
columnar atom checks' chunks (`Cols/K<c>`, a large function's `Cols/GK<j>_<c>`) go two to a module (`Cols/KM<c/2>`,
`Cols/GKM<j>_<c/2>`): each its own declarations, the kernel's memory by declaration. -/

/-- The families written by groups of packs. -/
def groupedFams : List String := ["Sig", "Layout", "Local", "Cplc", "CplcOk", "CplcSk", "CplcSkFn"]

/-- Whether `s` is an import line, and the module it names. -/
def importOf? (s : String) : Option String :=
  if ["import ", "public import ", "meta import ", "public meta import "].any (s.startsWith ·) then
    (s.splitOn " ").getLast?
  else none

/-- Pack `dir` and family `fam` of a file `Pack/<dir>/<fam>.lean`. -/
def packFileOf? (p : System.FilePath) : Option (String × String) :=
  match (p.toString.splitOn "/").reverse with
  | f :: dir :: "Pack" :: "Guest" :: [] =>
    if f.endsWith ".lean" then some (dir, ((f.dropEnd 5).toString)) else none
  | _ => none

/-- A generated module's head (to its `module` line and the blank line after), its import lines and the rest. -/
def splitModule (t : String) : List String × List String × List String :=
  let ls := t.splitOn "\n"
  match ls.findIdx? (· == "module") with
  | none => (ls, [], [])
  | some i =>
    let rest := ls.drop (i + 2)
    let k := rest.takeWhile (importOf? · |>.isSome) |>.length
    (ls.take (i + 2), rest.take k, rest.drop k)

/-- The group and family of the module holding pack `dir`'s module `fam`, if merged, among the files `paths`. -/
def packTarget? (paths : List System.FilePath) (dir fam : String) : Option (String × String) :=
  if dir.startsWith "G" && (dir.drop 1).all Char.isDigit then none
  else if groupedFams.contains fam then some (packGroup dir, fam)
  else if fam == "Shared0" && !paths.contains (packPath dir "Shared1") then some (packGroup dir, "Shared")
  else if dir == "Cols" && fam.startsWith "K" then ((fam.drop 1).toString.toNat?).map fun c => ("Cols", s!"KM{c / 2}")
  else if dir == "Cols" && fam.startsWith "GK" then
    match ((fam.drop 2).toString.splitOn "_").map String.toNat? with
    | [some j, some c] => some ("Cols", s!"GKM{j}_{c / 2}")
    | _ => none
  else none

/-- The group's module of a pack's module `m` of a family `groupedFams` names, whichever run of `guest-cert` writes it
(the second set has Layout, Local and Cplc*, the first Sig, and each imports the other's). -/
def groupedMod? (m : String) : Option String :=
  match m.splitOn "Guest.Pack.«" with
  | ["", r] =>
    match r.splitOn "»." with
    | [dir, fam] =>
      if groupedFams.contains fam && !(dir.startsWith "G" && (dir.drop 1).all Char.isDigit) then
        some (packMod (packGroup dir) fam)
      else none
    | _ => none
  | _ => none

/-- `fs` with the modules of the families `groupedFams`, and the packs' single sharing modules, merged by group: each
group's module holds its packs' parts (their imports, but each other, then their bodies in order), and an import of a
merged module names its group's. -/
def mergePacks (fs : List (System.FilePath × String)) : Except String (List (System.FilePath × String)) := do
  let paths := fs.map (·.1)
  let mut tgt : Std.HashMap String String := {}
  for (p, _) in fs do
    if let some (dir, fam) := packFileOf? p then
      if let some (g, f) := packTarget? paths dir fam then tgt := tgt.insert (packMod dir fam) (packMod g f)
  let fix (own : Option String) (imps : List String) : Except String (List String) := do
    let mut out : Array String := #[]
    for l in imps do
      let m := (importOf? l).getD ""
      let l' := match tgt.get? m <|> groupedMod? m with
        | some g => if own == some g then none else some ((l.dropEnd m.length).toString ++ g)
        | none => some l
      if let some l' := l' then
        if !out.contains l' then
          if out.any fun o => importOf? o == importOf? l' then throw s!"{own}: {m} imported twice, differently"
          out := out.push l'
    return out.toList
  let mut groups : Std.HashMap (String × String) (Array (String × List String × List String)) := {}
  let mut order : Array (String × String) := #[]
  let mut out : Array (System.FilePath × String) := #[]
  for (p, t) in fs do
    let (head, imps, rest) := splitModule t
    if let some (dir, fam) := packFileOf? p then
      if let some gf := packTarget? paths dir fam then
        if !groups.contains gf then order := order.push gf
        groups := groups.alter gf fun v => some ((v.getD #[]).push (s!"{dir}/{fam}", imps, rest))
        continue
    let imps' ← fix none imps
    out := out.push (p, if imps' == imps then t else "\n".intercalate (head ++ imps' ++ rest))
  for (g, fam) in order do
    let parts := groups.getD (g, fam) #[]
    let imps ← fix (some (packMod g fam)) (parts.toList.flatMap (·.2.1))
    let what := s!"The modules {", ".intercalate (parts.toList.map (·.1))} of `Pack/`, one module (`mergePacks`)."
    out := out.push (packPath g fam, packHeader g fam what ++ "\n".intercalate (imps.mergeSort (· ≤ ·)) ++ "\n" ++
      "\n".intercalate (parts.toList.map fun (_, _, rest) => "\n".intercalate rest))
  return out.toList

/-- The generated files on disk. -/
def existing : IO (List System.FilePath) := do
  let gen (pre : String) (n : String) : Bool :=
    let cs := n.toList
    let mid := (cs.drop pre.length).take (cs.length - pre.length - 5)
    -- a module by index (`F12_3`), or a split window's by its function's stable name (`F_<key>_3`)
    cs.take pre.length == pre.toList && cs.reverse.take 5 == ".lean".toList.reverse &&
      ((mid.all fun c => c.isDigit || c == '_') || (mid.head? == some '_' && mid.all fun c => c.isAlphanum || c == '_'))
  let ds ← dataDir.readDir
  let cs ← if ← checkedDir.isDir then checkedDir.readDir else pure #[]
  let ss ← if ← sharedDir.isDir then sharedDir.readDir else pure #[]
  let ks ← if ← CplK.chainedDir.isDir then CplK.chainedDir.readDir else pure #[]
  let gs ← if ← cplcFnDir.isDir then cplcFnDir.readDir else pure #[]
  -- the main walk's index, which this no longer writes
  let walk : System.FilePath := ("Guest" : System.FilePath) / "Checked.lean"
  let old := if ← walk.pathExists then [walk] else []
  -- the functions' modules this writes, beside their core IR (`guest-core`)
  let mut fs : Array System.FilePath := #[]
  for root in [fnRoot, packRoot] do
    if ← root.isDir then
      for d in ← root.readDir do
        if ← d.path.isDir then
          for e in ← d.path.readDir do
            if ["Bundle.lean", "Cert.lean", "Code.lean", "Sig.lean", "SharedOk.lean",
                "Layout.lean", "LayoutOk.lean", "Cplc.lean", "CplcSkFn.lean", "Local.lean"].contains e.fileName ||
                gen "CplcSk" e.fileName || gen "CplcOk" e.fileName ||
                gen "W" e.fileName || gen "K" e.fileName || gen "GW" e.fileName || gen "GC" e.fileName || gen "GP" e.fileName ||
                gen "GK" e.fileName || gen "GL" e.fileName || gen "GR" e.fileName || gen "GU" e.fileName ||
                gen "KM" e.fileName || gen "GKM" e.fileName ||
                gen "Cells" e.fileName || gen "Checked" e.fileName || gen "Shared" e.fileName then
              fs := fs.push e.path
  return old ++ fs.toList ++ (ds.toList.filter (fun e => gen "Cert" e.fileName || gen "Plumb" e.fileName ||
      gen "Snaps" e.fileName)).map (·.path) ++
    (cs.toList.filter fun e => gen "F" e.fileName || gen "G" e.fileName || gen "Fn" e.fileName || gen "Pow" e.fileName || gen "Link" e.fileName || gen "Static" e.fileName ||
      gen "LocalPass" e.fileName ||
      gen "X" e.fileName).map (·.path) ++
    (ss.toList.filter fun e => gen "S" e.fileName || gen "H" e.fileName || gen "T" e.fileName ||
      gen "B" e.fileName || gen "N" e.fileName || gen "Fn" e.fileName).map (·.path) ++
    (ks.toList.filter fun e => gen "K" e.fileName).map (·.path) ++
    (gs.toList.filter fun e => gen "Fn" e.fileName).map (·.path)

end GuestCert

open GuestCert in
def main (args : List String) : IO UInt32 := do
  -- `--first-done FILE`: FILE written once the first set is (`regen-guest.sh`'s part `cert`, whose readers start then)
  let (firstDone, args) := match args with
    | "--first-done" :: f :: rest => (some f, rest)
    | _ => (none, args)
  let check := args == ["--check"]
  -- `--k`: the soundness certificates and their checks only (`Fn/<name>/`, `Data/Cert`, `Pows`,
  -- `FrameSizes`, `Checked`), the other files left as they are
  let kOnly := args == ["--k"]
  unless args.isEmpty || check || kOnly || args.head? == some "--windows" || args.head? == some "--tables" ||
      args.head? == some "--local" do
    IO.eprintln "usage: guest-cert [--first-done FILE] [--check | --k] | --windows [j] | --tables [j] | --local j FILE"
    return 2
  unless ← dataDir.isDir do
    IO.eprintln s!"{dataDir} not found: run from guest"
    return 2
  let P ← match Expand.expandProgram Data.guest with
    | .ok P => pure (P.map Core.Fn.renumber)
    | .error e => do IO.eprintln s!"expansion failed: {e}"; return 1
  -- `--windows [j]`: the soundness certificates only, each failing function (or function `j`'s
  -- windows, `(instructions, first statement)`), nothing written
  -- `--local j FILE`: function `j`'s local certificate (`Local.LCert`) as a term, into `FILE`
  if args.head? == some "--local" then
    let fns := Data.functions.toArray
    let T := tables Data.functions
    let semMap := semTab P
    let j := (args[1]?).map String.toNat! |>.getD 0
    let cf := P[j - 1]!
    let r := match certOf false T fns semMap j cf with
      | .ok r => Except.ok r
      | .error _ => certOf true T fns semMap j cf
    match r >>= fun (_, _, _, locs, segs, (ws, _, _, _, obs), _, _) => do
        let (L, st) ← LayoutGen.layoutWith fns[j]! cf segs
        let t ← LayoutGen.soundOf (factsOf T fns[j]! (j == 1)) fns[j]! locs L st cf (ws.toList.drop 1)
          (sigsOf T fns P semMap).get? (obOf fns[j]! semMap obs) T.jt.get?
        unless t.misses.isEmpty do throw s!"no witness for {t.misses.toList.take 4}"
        let text ← LayoutGen.lcertText fns[j]! locs L st t (LayoutGen.layoutText L)
        -- each top-level statement's index, position and the arms before it; each run's start
        let mut p := 0
        let mut parts : Array String := #[]
        for (s, k) in cf.body.zipIdx do
          let nb := (st.blocks.toList.drop 1).countP (·.sa < p)
          parts := parts.push s!"s {k} {p} {nb}"
          p := p + Local.size s
        parts := parts.push s!"s {cf.body.length} {p} {st.blocks.size - 1}"
        for (r, k) in L.runs.toList.zipIdx do parts := parts.push s!"r {k} {r.1}"
        pure (text, "\n".intercalate parts.toList)
    with
    | .error e => IO.eprintln e; return 1
    | .ok (text, parts) =>
      let file := args[2]?.getD "lcert.txt"
      IO.FS.writeFile (System.FilePath.mk file) text
      IO.FS.writeFile (System.FilePath.mk (file ++ ".parts")) parts
      return 0
  -- `--tables [j]`: each function's segments and soundness records (`Local`), what found no witness, nothing written
  if args.head? == some "--tables" then
    let fns := Data.functions.toArray
    let T := tables Data.functions
    let semMap := semTab P
    let only := (args[1]?).map String.toNat!
    let sigs := sigsOf T fns P semMap
    let mut tot := (0, 0, 0, 0, 0)
    let mut tot2 := 0
    for (cf, i) in P.zipIdx do
      if only.isSome && only != some (i + 1) then continue
      let r := match certOf false T fns semMap (i + 1) cf with
        | .ok r => Except.ok r
        | .error _ => certOf true T fns semMap (i + 1) cf
      match r with
      | .error e => IO.println s!"{i + 1} {fnName cf.id}: {e}"
      | .ok (_, _, _, locs, segs, (ws, _, _, _, obs), _, _) =>
        match LayoutGen.layoutWith fns[i + 1]! cf segs >>= fun (L, st) =>
            (LayoutGen.soundOf (factsOf T fns[i + 1]! (i == 0)) fns[i + 1]! locs L st cf (ws.toList.drop 1)
              sigs.get? (obOf fns[i + 1]! semMap obs) T.jt.get?).map
              fun t => (L, t) with
        | .error e => IO.println s!"{i + 1} {fnName cf.id}: {e}"
        | .ok (L, t) =>
          tot2 := tot2 + t.nodes.size
          tot := (tot.1 + 1, tot.2.1, tot.2.2.1 + t.atoms.size, tot.2.2.2.1 + t.ctls.size,
            tot.2.2.2.2 + t.misses.size)
          for (_, r) in t.ctls do
            if r % 16 == 8 then
              let b := (r >>> 4) % (1 <<< 16)
              let x := (r >>> 20) % (1 <<< 20)
              let ce := (L.blocks.getD b default).2.2.2.1
              if x + 1 != ce then IO.println s!"RETMID {i + 1} {fnName cf.id}: ret at {x}, block {b} ends at {ce}"
          if only.isSome || !t.misses.isEmpty then
            IO.println s!"{i + 1} {fnName cf.id}: {L.blocks.size} blocks, {t.atoms.size} atoms, {t.ctls.size} controls, {t.misses.size} misses {t.misses.toList.take 6}"
    IO.println s!"{tot.1} functions, {tot.2.2.1} atoms, {tot.2.2.2.1} controls, {tot.2.2.2.2} misses, {tot2} nodes"
    return 0
  if args.head? == some "--windows" then
    let fns := Data.functions.toArray
    let T := tables Data.functions
    let semMap := semTab P
    let only := (args[1]?).map String.toNat!
    for (cf, i) in P.zipIdx do
      if only.isSome && only != some (i + 1) then continue
      let r1 := certOf false T fns semMap (i + 1) cf
      match r1, (match r1 with | .ok r => Except.ok r | .error _ => certOf true T fns semMap (i + 1) cf) with
      | _, .ok (_, sizes, _, _, _, (ws, _), _, entW) =>
        if only.isSome then IO.println s!"{i + 1} {fnName cf.id}: {sizes.zip ws.toList}, entered {entW.map (·.1)}"
      | .error e1, .error e => IO.println s!"{i + 1} {fnName cf.id}: {e1} / coarse: {e}"
      | .ok _, .error _ => pure ()
    return 0
  -- each compiled function's stable name (`Data.NameStrings`, `I.«s»`: its core index)
  let names ← IO.FS.readFile (dataDir / "NameStrings.lean")
  let mut keys : Array String := Array.replicate (P.length + 1) ""
  let mut inI := false
  for l in names.splitOn "\n" do
    if l == "namespace I" then inI := true
    else if l.startsWith "end" then inI := false
    else if inI && l.startsWith "abbrev «" then
      let key := ((l.drop 8).takeWhile (· != '»')).toString
      match (l.splitOn ":= ").getLast?.bind (·.toNat?) with
      | some k => if k + 1 < keys.size then keys := keys.set! (k + 1) key
      | none => pure ()
  -- each function's core IR module (`guest-core`): the `Core.lean` declaring it, in `Fn/` or `Pack/`
  let mut cores : Std.HashMap String String := {}
  for (root, pre) in [(fnRoot, "Guest.Fn"), (packRoot, "Guest.Pack")] do
    if ← root.isDir then
      for d in ← root.readDir do
        let f := d.path / "Core.lean"
        if ← f.pathExists then
          for l in (← IO.FS.readFile f).splitOn "\n" do
            if l.startsWith "namespace LeanVM.Guest.Fn.«" then
              cores := cores.insert ((l.drop 27).takeWhile (· != '»')).toString s!"{pre}.«{d.fileName}».Core"
  -- the names of `armedKeys`' functions
  let armed := armedKeys.filterMap fun k => (keys.toList.zipIdx.find? (·.1 == k)).bind fun (_, j) => P[j - 1]?.map (fnName ·.id)
  unless armed.length == armedKeys.length do
    IO.eprintln s!"{armedKeys} not all in {dataDir / "NameStrings.lean"}"
    return 1
  -- One set of files, written or checked (`--check`): without `emitted`, all but the local soundness checks
  -- (`localFamily`); with it, those of the functions the verified emitter does not cover. Its code, and every
  -- function's certificate for the next set, or none if one failed.
  let write (emitted : Option (List ℕ × List ℕ)) (pre : Array FnCert) : IO (UInt32 × Option (Array FnCert)) := do
    let (fs, cache) ← match files P keys armed (fun k => cores.getD k s!"Guest.Fn.«{k}».Core") kOnly emitted pre with
      | .ok r => pure r
      | .error e => do IO.eprintln s!"certificate failed: {e}"; return (1, none)
    let fs ← match mergePacks fs with
      | .ok fs => pure fs
      | .error e => do IO.eprintln s!"merging packs failed: {e}"; return (1, none)
    let fs := fs.map fun (p, t) => (p, LeanVM.Generated.mark t)
    unless check do
      IO.FS.createDirAll checkedDir
      IO.FS.createDirAll sharedDir
      IO.FS.createDirAll cplcFnDir
      IO.FS.createDirAll CplK.chainedDir
    let paths := fs.map (·.1)
    let stale := (← existing).filter fun p => !paths.contains p && localFamily p == emitted.isSome &&
      (!kOnly || p.toString.startsWith checkedDir.toString || p.toString.startsWith fnRoot.toString ||
        ((p.fileName.getD "").startsWith "Cert"))
    let mut bad := false
    for (path, text) in fs do
      if check then
        let old ← if ← path.pathExists then IO.FS.readFile path else pure ""
        if old != text then
          IO.eprintln s!"{path} is stale"
          bad := true
      else
        if let some d := path.parent then IO.FS.createDirAll d
        IO.FS.writeFile path text
    for path in stale do
      if check then
        IO.eprintln s!"{path} is not generated"
        bad := true
      else
        IO.FS.removeFile path
    if bad then
      IO.eprintln "regenerate with `lake exe guest-cert`"
      return (1, some cache)
    unless check do
      IO.println s!"{P.length} certificates in {fs.length} files"
    return (0, some cache)
  let (code, cache) ← write none #[]
  let some cache := cache | return code
  if kOnly || (code != 0 && !check) then return code
  if let some f := firstDone then IO.FS.writeFile f ""
  -- the verified emitter's modules, from the files just written (`scripts/emit/packs.py`): the functions on it, and
  -- those whose completeness is its (`Emit/All.lean`); then the others' local soundness checks, from the same
  -- certificates
  let packs ← (← IO.Process.spawn { cmd := "python3", args := #["-I", "scripts/emit/packs.py"] ++
    (if check then #["--check"] else #[]) }).wait
  if packs != 0 && !check then return packs
  let all ← IO.FS.readFile (("Guest/Emit" : System.FilePath) / "All.lean")
  let list (name : String) : Option (List ℕ) :=
    let pre := s!"def {name} : List ℕ := ["
    ((all.splitOn "\n").find? (·.startsWith pre)).map fun l =>
      ((l.drop pre.length).takeWhile (· != ']')).toString.splitOn "," |>.filterMap (·.trimAscii.toString.toNat?)
  let some emitted := (list "onEmitter").bind fun on => (list "onCpl").map fun cpl => (on, cpl)
    | do IO.eprintln "no `onEmitter` or `onCpl` in Guest/Emit/All.lean"; return 1
  let (code', _) ← write (some emitted) cache
  return max code (max packs code')
