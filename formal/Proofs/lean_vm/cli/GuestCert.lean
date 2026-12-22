import LeanVM.Guest.Data.Source
import LeanVM.Generated
import LeanVM.Cli.Functions
import LeanVM.Guest.Code
import LeanVM.Guest.Expand
import LeanVM.Guest.Renumber
import LeanVM.Guest.Check
import LeanVM.Guest.Memory.Fresh
import LeanVM.Guest.Interp
import LeanVM.Guest.WalkTags
import LeanVM.Guest.PackHash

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
function's `plumb`, `fs` in its `Bundle.lean`), the frame sizes; and the modules the kernel decides the
checks in (`Checked/`, which link the packs or check what is not in them). Then it runs `scripts/emit/packs.py`,
which writes the verified emitter's modules from these files; they decide every function's sharing facts too.
`--check` writes nothing and fails when the files differ. Run it from `lean_vm`.

Nothing here is trusted: the checker (`Check.chkL`) validates every certificate, so a wrong
cell here makes a check fail, never a false theorem. The cells are inferred by walking the core
function along a mirror of `Exec.exec` (same segments, items and exits, computed with hash maps),
matching each core atom with the first instruction that fits the cells known so far, as the
compiler emits them in order; a constant takes the cell of the instruction that uses it, and a
frame run (`addr`) its consecutive cells.

Each function's windows (the certificate's cuts) take obligations or none (`Checked/Static*`'s `Plain`,
`oblFns`); their static checks are the verified emitter's. The kernel's
time on one declaration grows faster than its work, so many small checks beat one large one. A
certificate too large for one module has its cells in modules of their own
(`Pack/<name>/Cells{k}`). An edit of a function that keeps its length rebuilds its pack, the links
(`Checked/Link*`), and the packs of the callers whose signatures it changes.
-/

open LeanVM.Parameters LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check

namespace GuestCert

instance : Inhabited OffsetInstruction := ⟨.padding⟩
instance : Inhabited Exec.Atom := ⟨.nz 0⟩
instance : Inhabited CompiledFunction := ⟨⟨"", 0, 0, []⟩⟩

def dataDir : System.FilePath := "LeanVM/Guest/Data"

/-- The compiled functions' names, by index (`FnId`): for messages, documentation and the name patterns of
the generator's choices; the core IR names its callees by index. -/
def fnNames : Array String := LeanVM.Cli.guestFunctions.toArray.map (·.name)

/-- The name of function `f`. -/
def fnName (f : FnId) : String := fnNames.getD f s!"#{f}"

/-! ## Powers of `g` -/

/-- The bits of `g^e` for `e < 2^20` (`Pow.gpowW`'s range), by exponent. -/
def logTable : Std.HashMap ℕ ℕ := Id.run do
  let mut m : Std.HashMap ℕ ℕ := {}
  let mut x : K := 1
  for e in List.range (2 ^ 20) do
    let k := x.lane.toNat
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

def symOf (F : GFacts) (k0 k1 k2 : ℕ) : Option Sym :=
  if k1 == 0 && k2 == 0 then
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
      | .set o k0 k1 k2 =>
        if k0 == 1 && k1 == 0 && k2 == 0 then
          match prev with
          | (_, .mul x _ p') :: rest =>
            if p' == o then
              fs := fs.push (.nz x)
              match rest with
              | [(_, .xor a' b' x')] => if x' == x then fs := fs.push (.ne a' b')
              | _ => pure ()
          | _ => pure ()
        if let some v := symOf F k0 k1 k2 then env2 := env.insert o v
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
    | .set _ k0 0 0 => if k0 == 0 || k0 == 1 then none else (logTable.get? k0).map (k0, ·)
    | _ => none

/-- The jump table: slot to target pc, from `__jump_tables`. -/
def jumpTable (f0 : CompiledFunction) : Std.HashMap ℕ ℕ :=
  f0.code.foldl (fun m ins => match ins with
    | .set s k0 0 0 => match logTable.get? k0 with
      | some e => m.insert s e
      | none => m
    | _ => m) {}

/-- A table jump `DEREF *(fp[x]·g^t) = fp[c]; JUMP .., fp[c], fp[f]`: its target the cell just read, its frame
another cell. An `assert_in_k(v, v)` of a value just loaded is the same pair but for its frame, `v`'s cell again. -/
def tableJump (o3 od of : ℕ) : Bool := o3 == od && od != of

/-- The table bases of every table jump (`tableJump`), and the size of each table region, up to the next base. -/
def tableRegions (fns : List CompiledFunction) (jtEnd : ℕ) : Std.HashMap ℕ ℕ := Id.run do
  let mut bases : Array ℕ := #[]
  for f in fns do
    let c := f.code.toArray
    for i in [1:c.size] do
      match c[i - 1]!, c[i]! with
      | .deref _ t o3 .cell, .jump _ od of => if tableJump o3 od of then bases := bases.push t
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
              | .set o k0 0 0 => if o == od then logTable.get? k0 else none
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
  pend : Std.HashMap ℕ (ℕ × ℕ × ℕ) := {}
  /-- A copy's destination not yet placed, by its source: it takes its source's cell (the compiler having removed
  the copy) unless an atom places it at a copy fact's out of that cell (`allowed`). -/
  copyOf : Std.HashMap ℕ ℕ := {}
  /-- An open copy destination's cell if no atom places it: the destination of the copy instruction out of its
  source's cell that follows the copy at once (a `match`'s result that no statement reads). -/
  copyAt : Std.HashMap ℕ ℕ := {}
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
  setCells : Std.HashMap (ℕ × ℕ × ℕ) (List ℕ)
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

/-- The open copy destinations placed at their copy instruction's destination (`copyAt`), else at the cell a placed
copy of theirs is copied from (a copy the compiler materializes at its own copy's use), else at their default
cells (`defaultIn`), in order. -/
def settleCopies (st : WSt) (outs : Std.HashMap ℕ (List ℕ)) (loc0 : Loc) : Loc := Id.run do
  let mut loc := loc0
  for v in (st.copyOf.toList.map (·.1)).mergeSort do
    unless loc.contains v do
      let st' := { st with loc := loc }
      let kidCells := (st.copyOf.toList.filter (·.2 == v)).filterMap fun (w, _) => loc.get? w
      let viaKid := ((allowedIn st' outs 64 v).getD []).find? fun b =>
        kidCells.any fun cw => (outs.getD b []).contains cw
      if let some c := (st.copyAt.get? v).orElse fun _ => viaKid.orElse fun _ => defaultIn st' 64 v then
        loc := loc.insert v c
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
fact is the shared one unless the instruction follows at once (a write into a given cell). Counted in
instructions, copies left out: a statement's copies the compiler materializes lazily come between. -/
def nearWindow : ℕ := 24

/-- How far forward, within `nearWindow`, a fact may place a constant not yet placed in another cell than the
shared fact's: the compiler places a constant it pools once, and one a buffer holds in the buffer's slot, which the
statement's own instruction reads at once. -/
def nearConst : ℕ := 8

/-- The fact `pred` matches, among those passed (one fully known first), else forward (only
`nearWindow` instructions when a passed one fits but for one value, which is then taken), else any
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
  let fits : Exec.Atom × List (ℕ × ℕ) × ℕ → Bool := fun (_, r, _) =>
    (r.filter fun (v, c) => st.loc.get? v != some c && !st.pend.contains v).length ≤ 1
  -- a pure result the compiler shares is its latest, a cell read or written through `(p, off)` its first
  -- (`load_cells`)
  let shared := (cons.toList.find? fun e => fits e && match e.1 with
    | .instr _ (.deref _ _ _ .cell) => true
    | _ => false).orElse fun _ => cons.toList.reverse.find? fits
  let mut q := p
  let mut fs := facts
  -- the instructions passed but copies (a `MUL` by one, its `copy` fact following it)
  let mut n := 0
  repeat
    if shared.isSome && nearWindow ≤ n then break
    match ← consume q fs with
    | none => break
    | some (q', fs') =>
      q := q'
      fs := fs'
      match fs.back! with
      | .instr .. => n := n + 1
      | .copy .. => n := n - 1
      | _ => pure ()
      if let some r ← pred fs.back! then
        -- past `nearConst` instructions, a constant not yet placed keeps the cell the shared fact gives it: a
        -- forward fact that puts it in another cell holding the same literal (a buffer's slot set to it) is a
        -- later statement's
        let moved := nearConst < n && match shared with
          | some (_, rs, _) => r.any fun (v, c) => st.pend.contains v && rs.any fun (v', c') => v' == v && c' != c
          | none => false
        unless moved do return (q, fs, fs.back!, r)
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

def limbsOfE (x : E) : ℕ × ℕ × ℕ := limbsOf x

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

def setPred (c : ℕ) (l : ℕ × ℕ × ℕ) (ft : Exec.Atom) : WM (Option (List (ℕ × ℕ))) := do
  match ft with
  | .instr _ (.set o k0 k1 k2) => return if o == c && (k0, k1, k2) == l then some [] else none
  | _ => return none

def derefPred (off : ℕ) (p d : ℕ) (ft : Exec.Atom) : WM (Option (List (ℕ × ℕ))) := do
  match ft with
  | .instr _ (.deref o1 o2 o3 .cell) =>
    if o2 == off && !(← read).bounces.contains o1 then unify [(p, o1), (d, o3)] else return none
  | _ => return none

/-- A load through `addr(run)`, a name bound to the run's address: the compiler folds it into one through a cell
`self` holding the frame pointer, at the run's cell `base + off`. -/
def derefRunPred (self : ℕ → Bool) (base off d : ℕ) (ft : Exec.Atom) : WM (Option (List (ℕ × ℕ))) := do
  match ft with
  | .instr _ (.deref o1 o2 o3 .cell) => if self o1 && o2 == base + off then unify [(d, o3)] else return none
  | _ => return none

def copyPred (d x : ℕ) (ft : Exec.Atom) : WM (Option (List (ℕ × ℕ))) := do
  match ft with
  | .copy a b | .eq a b =>
    if let some bs ← unify [(d, a), (x, b)] then return some bs
    unify [(d, b), (x, a)]
  | _ => return none

/-- Place an open copy destination at its copy instruction's destination (`copyAt`), else at its default cell: a
`match`'s result copied into its join cell in every arm, then asserted, sits in the join cell, not in the last arm's
source. -/
def settle (v : ℕ) : WM Unit :=
  modify fun st => if st.loc.contains v then st else match (st.copyAt.get? v).orElse fun _ => defaultIn st 64 v with
    | some c => { st with loc := st.loc.insert v c }
    | none => st

/-- The cell the next `MUL` by one writes a copy of cell `cx` to (its `copy` fact), or the next `DEREF` through a
cell `self` accepts (the frame pointer's) reads frame cell `cx` into, past the `SET`s of constants not yet placed,
which the walk passes only at their uses, a call's returned words' loads, which follow its return point, and the
copies of other cells before it (the statement's earlier copies'). -/
def copyDest (cx : ℕ) (taken self : ℕ → Bool) : List GItem → Option ℕ
  | .ins (.instr _ (.mul ..)) :: .fact (.copy a b) :: rest =>
    if b == cx && !taken a then some a else copyDest cx taken self rest
  | .ins (.instr _ (.deref o1 o2 o3 .cell)) :: rest =>
    if self o1 && o2 == cx && !taken o3 then some o3 else copyDest cx taken self rest
  | .ins (.instr _ (.set ..)) :: rest => copyDest cx taken self rest
  | _ => none

/-- Infer the cells of one atom's values. -/
def atom (a : Core.Atom) (p : Pos) (facts : Array Exec.Atom) : WM (Pos × Array Exec.Atom) := do
  match a with
  | .copy d x =>
    -- the destination left open, placed by its source unless an atom places it
    let st ← get
    if !st.loc.contains (vi d) && (st.loc.contains (vi x) || st.copyOf.contains (vi x) ||
        st.fa.any (·.1 == vi x)) then
      let s ← getSeg p.1
      -- a destination another copy of the source already took is that copy's
      let taken (a : ℕ) : Bool := st.copyOf.toList.any fun (w, y) =>
        y == vi x && (st.copyAt.get? w == some a || st.loc.get? w == some a)
      -- the frame pointer's cell may be set within the segment: any `DEREF` base, the emitter checks it
      let at_ := (st.loc.get? (vi x)).bind fun cx => copyDest cx taken (fun _ => true) (s.items.toList.drop p.2)
      modify fun st => { st with copyOf := st.copyOf.insert (vi d) (vi x), copyAt := match at_ with
        | some a => st.copyAt.insert (vi d) a
        | none => st.copyAt }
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
        | .instr _ (.set o k0 k1 k2) => if (k0, k1, k2) == l then some o else none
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
    | some c, some c' =>
      if c == c' then return (p, facts)
      -- a copy by a `MUL` by one, or one read through the frame's own address (`DEREF fpc c' c`)
      go p facts fun ft => do
        match ← copyPred (vi d) (vi x) ft with
        | some r => return some r
        | none => derefRunPred (fun _ => true) c' 0 (vi d) ft
    | none, some cx =>
      modify fun st => { st with loc := st.loc.insert (vi d) cx }
      return (p, facts)
    | _, _ => go p facts (copyPred (vi d) (vi x))
  | .load d q off =>
    -- through a frame address whose run is placed: the folded form too, its pointer a cell the segment starts
    -- with the frame pointer in
    let st ← get
    let env := (← getSeg p.1).env
    let base := (st.fa.toList.find? (·.1 == vi q)).bind fun (_, run) =>
      run.zipIdx.findSome? fun (v, j) => (loc.get? v).bind fun c => if j ≤ c then some (c - j) else none
    match base with
    | some b => go p facts fun ft => do
        match ← derefPred off (vi q) (vi d) ft with
        | some r => return some r
        | none => derefRunPred (fun o => env.get? o == some (.fpg 0)) b off (vi d) ft
    | none => go p facts (derefPred off (vi q) (vi d))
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
    go p facts (setPred c (1, 0, 0))
  | .rangeCheck x y t1 t2 k =>
    let (p, facts) ← go p facts (derefPred 0 (vi x) (vi t1))

    let (p, facts) ← go p facts (mulPred (vi k) (vi x) (vi y))
    go p facts (derefPred 0 (vi y) (vi t2))
  | .assertInK x y =>
    go p facts fun ft => match ft with
      | .jump _ od of => unify [(vi x, od), (vi y, of)]
      | _ => return none
  | .keccak ins outs flags =>
    go p facts fun ft => match ft with
      | .instr _ (.keccak m0 m1 m2 m3 tail b8 cap out x0 x1 fl) =>
        if fl == flags && ins.length == 17 && outs.length == Core.keccakOutCount flags then
          unify ((ins.map vi).zip (keccakIns m0 m1 m2 m3 tail b8 cap x0 x1) ++
            (outs.map vi).zip (keccakOuts out outs.length))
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
    | .set o k0 k1 k2 => m.insert (k0, k1, k2) (o :: (m.get? (k0, k1, k2)).getD [])
    | _ => m) ({} : Std.HashMap (ℕ × ℕ × ℕ) (List ℕ))
  let bounces := f.code.foldl (fun m ins => match ins with
    | .deref o1 _ _ .fp => m.insert o1
    | _ => m) ({} : Std.HashSet ℕ)
  -- a copy's cells: a copy fact's, or a frame cell read through a cell holding the frame pointer (`DEREF fpc s d`)
  let outs := segs.foldl (fun m s => s.items.foldl (fun m it => match it with
    | .fact (.copy a b) => m.insert b ((m.getD b []) ++ [a])
    | .ins (.instr _ (.deref o1 o2 o3 .cell)) =>
      if s.env.get? o1 == some (.fpg 0) then m.insert o2 ((m.getD o2 []) ++ [o3]) else m
    | _ => m) m) ({} : Std.HashMap ℕ (List ℕ))
  let ctx : WCtx := ⟨segMap, setCells, f.entryPc, cf.params.length, main, bounces, outs⟩
  let loc0 : Loc := (cf.params.zipIdx.map fun (v, i) => (vi v, 2 + i)).foldl
    (fun m (v, c) => m.insert v c) {}
  let init : WSt := { loc := loc0 }
  let (_, st) ← ((block cf.body (0, 0) #[] true).run ctx).run init
  let mut loc := settleCopies st outs st.loc
  -- a frame address only copied (`fs_ptr`'s returned pointer): the cell its placed copy's `MUL` by one reads
  for (d, x) in st.copyOf.toList do
    if !loc.contains x && st.fa.any (·.1 == x) then
      if let some cd := loc.get? d then
        if let some (b, _) := outs.toList.find? (fun (_, as) => as.contains cd) then loc := loc.insert x b
  for (q, run) in st.fa do
    let _ := q
    match (run.zipIdx.find? fun (v, _) => loc.contains v) with
    | some (v, j) =>
      let base := loc.get! v - j
      for (v', j') in run.zipIdx do
        unless loc.contains v' do loc := loc.insert v' (base + j')
    | none =>
      -- a run of constants alone, none placed by an instruction: the base where each has its `SET` (a constant
      -- that occurs twice has two cells)
      let lits := run.filterMap st.pend.get?
      if lits.length == run.length then
        let fits (b : ℕ) : Bool := lits.zipIdx.all fun (l, j) => ((setCells.get? l).getD []).contains (b + j)
        if let some base := (((lits.head?.bind setCells.get?).getD []).mergeSort).find? fits then
          for (v', j') in run.zipIdx do loc := loc.insert v' (base + j')
  for (v, l) in st.pend.toList do
    unless loc.contains v do
      let cs := (setCells.get? l).getD []
      loc := loc.insert v ((st.pref.get? v).getD (cs.foldl min (cs.headD 0)))
  -- open copies of values placed only now
  loc := settleCopies st outs loc
  let m := loc.fold (fun m v _ => max m (v + 1)) 0
  return ((List.range m).map fun v => loc.getD v 0, st.nr, st.marks, st.spine, st.uses, st.entered)

end GuestCert

namespace GuestCert

/-- `n` in hexadecimal, as `Nat.toDigits 16` writes it, by halves: `toDigits` divides the whole number once
per digit, quadratic in its length. -/
partial def hexOf (n : ℕ) : String :=
  if n < 2 ^ 256 then String.ofList (Nat.toDigits 16 n) else
  -- the low half's bits, a multiple of 4: the high half is nonzero
  let h := (n.log2 + 1) / 8 * 4
  let lo := hexOf (n &&& (2 ^ h - 1))
  hexOf (n >>> h) ++ "".pushn '0' (h / 4 - lo.length) ++ lo

end GuestCert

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
    | .deref _ t o3 .cell, .jump _ od of =>
      if tableJump o3 od of then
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

/-- `opening_queries__L{base}_L{folds}_L{leaf_cells}_L{path_depth}`'s `(base, path_depth)` (`opening_queries`,
`guests/lean_ethereum.py`). -/
def oqParams (name : String) : Option (ℕ × ℕ) :=
  if name.startsWith "opening_queries__L" then
    match (((name.drop 18).toString).splitOn "_L").map String.toNat? with
    | [some base, some _, some _, some pd] => some (base, pd)
    | _ => none
  else none

/-- `level_queries__L{n_queries}_L{base}_L{folds}_L{leaf_cells}_L{depth}_L{cap_depth}_L{mu}_L{final}`'s
`(n_queries, base, depth, cap_depth)`. -/
def lqParams (name : String) : Option (ℕ × ℕ × ℕ × ℕ) :=
  if name.startsWith "level_queries__L" then
    match (((name.drop 16).toString).splitOn "_L").map String.toNat? with
    | [some q, some base, some _, some _, some d, some cd, some _, some _] => some (q, base, d, cd)
    | _ => none
  else none

/-- A level-0 `opening_queries`' loop helper, `__loop{k}_opening_queries__L1_…`. -/
def oqLoop1 (name : String) : Bool :=
  name.startsWith "__loop" &&
    match name.splitOn "_opening_queries__L" with
    | [_, rest] => (oqParams ("opening_queries__L" ++ rest)).any (·.1 == 1)
    | _ => false

/-- The loops a function's body calls at its top level (`callIf`). -/
def loopsOf (body : List Core.Stmt) : List String :=
  body.filterMap fun
    | .callIf _ g _ => if (fnName g).startsWith "__loop" then some (fnName g) else none
    | _ => none

/-- The cell of the parameter a function passes on as a callee's window table: an argument of a top-level call,
loop or dispatch that is a parameter itself, at the cell where the callee assumes the table (`tagTabs`, in `m`). -/
def tabsParam (m : Std.HashMap String (List (ℕ × List ℕ))) (cf : Core.Fn) : Option ℕ :=
  cf.body.findSome? fun s =>
    let call : Option (FnId × List Core.V) := match s with
      | .call g args _ | .callIf _ g args | .dispatch _ (g :: _) args _ => some (g, args)
      | _ => none
    call.bind fun (g, args) => (m.getD (fnName g) []).findSome? fun (t, os) =>
      if t == tagTabs then os.head?.bind fun o => (args[o - 2]?).bind fun v => (cf.params.idxOf? v).map (2 + ·)
      else none

/-- The tagged tuples of frame cells each function assumes in the semantic relations
(`Glob.sem`, `WalkTags.lean`): the exponent table (tag `0`) at `verify_sub`'s argument 4 and at
`__loop7_main`'s argument 5, which passes it on; the query records whose windows a walk dispatches on,
keyed by its path depth `pd` (`qwTag`), on `[queries, n_last]`: `opening_queries` (arguments 3 and 7), its
loop (arguments 3 and 4) and `opening_first` (arguments 3 and 6); `level_queries`' records (argument 3,
`lqTag`), `n_last` its constant `g^(n_queries - 1)`, which it hands `opening_queries`; the window table
`tabs` of `open_stacked` (argument 7, `tagTabs`) and of `level_positions` (argument 3), whose decodes and
grinds read it. The window table's other entries are derived (`tabsParam`): a function that passes one of its
parameters, unchanged, as the argument a callee assumes the table of, assumes the table of that parameter, and so
do its callers in turn. They are the leanPCS opening's functions, from `main`'s raw loop down to `pcs_level` and
`pcs_final`, which dispatch into `level_positions`. -/
def semTab (P : List Core.Fn) : Std.HashMap String (List (ℕ × List ℕ)) := Id.run do
  let mut m : Std.HashMap String (List (ℕ × List ℕ)) := {}
  m := m.insert "verify_sub" [(0, [6])]
  m := m.insert "__loop7_main" [(0, [7])]
  for cf in P do
    let name := fnName cf.id
    if let some (_, pd) := oqParams name then
      m := m.insert name [(qwTag pd, [5, 9])]
      for g in loopsOf cf.body do
        m := m.insert g [(qwTag pd, [5, 6])]
    if name.startsWith "opening_first__L" then
      if let [_, _, some pd] := (((name.drop 16).toString).splitOn "_L").map String.toNat? then
        m := m.insert name [(qwTag pd, [5, 8])]
    -- `open_stacked`'s window table `tabs` (argument 7, cell 9), which its grinds read and its
    -- rate dispatch hands `level_positions` (argument 3, cell 5, its decodes'): `verify_sub` hands
    -- it on at its dispatch
    if name.startsWith "open_stacked__L" then
      m := m.insert name [(tagTabs, [9])]
    if name.startsWith "level_positions__L" then
      m := m.insert name [(tagTabs, [5])]
    if let some (q, _, d, cd) := lqParams name then
      m := m.insert name [(lqTag (q - 1) (d - cd), [5])]
  -- the window table goes down from parameter to parameter (`tabsParam`), to a fixed point: the chain ends at
  -- the function that computes the table (`main`, `verify_sub`), whose cut hands it on
  for _ in [0:P.length] do
    let mut grew := false
    for cf in P do
      let name := fnName cf.id
      if (m.getD name []).isEmpty then
        if let some c := tabsParam m cf then
          m := m.insert name [(tagTabs, [c])]
          grew := true
    unless grew do break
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
      | (k0, 0, 0) => m.insert d.idx k0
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
`LeanVM/Guest/`): before, after, and on memory (`(cell, offset, n)`, one word each), and the
memory bounds they take from named obligations. `verify_tables` dispatches on `g_bus_mu`
(argument 5) and on `dims_g[g^0]` (argument 6, cell 8: `kb[1]`, an unadjusted `kappa_g`,
`lean_ethereum.py`; the logs `t ≥ 1` it range checks itself),
`log2_ceil_in_the_exponent`'s returned power (cell 4); `claim_list_tail`, `claim_list_chain` and
`child_claim_list_any`/`child_claim_list_mono` on `list_split`'s `rest` (its cell 5, below
`CLAIM_GROUP = 17`; their arguments 2, 4 and 6);
`check_opening_terminal` on `kb[i] = kappa_base[g^i]` (argument 8, cell 10) and on `kb[0]·g^19`,
`kb[7]·g^6`, which `verify_sub` knows from an obligation: `kb[0] = g^0`, `kb[1..6] < g^31`,
`kb[7] < g^25` (`lean_ethereum.py`); `gkr_layers` on `rem_g` (argument 4, cell 6, below the four
arms of its dispatch), which `verify_bus_gkr` reads from its table `four_rem` (`Check.tabRead`);
a level-0 `opening_queries`' loop (argument 5) and `opening_first` (argument 7) on `zeros` (below
`ZERO_LANES_CAP = 32`, the arms of their rows' dispatch), which a level-0 `opening_queries` (argument 8) and a
level-0 `level_queries` (argument 4) hand on and `open_stacked` range checks. -/
def bounds (name : String) :
    List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) :=
  -- `f` or a specialization of it
  let isSrc (f : String) : Bool := name == f || name.startsWith (f ++ "__L")
  if name == "list_split" then ([], [(5, 17)], [], [])
  else if isSrc "child_claim_list_any" || isSrc "child_claim_list_mono" then ([(8, 17)], [], [], [])
  else if isSrc "claim_list_tail" then ([(4, 17)], [], [], [])
  else if isSrc "claim_list_chain" then ([(6, 17)], [], [], [])
  else if name == "verify_tables" then ([(7, 34)], [], [(8, 0, 34)], [])
  else if name.startsWith "log2_ceil_in_the_exponent__L" && name.endsWith "_L34" then
    ([], [(4, 34)], [], [])
  else if name.startsWith "open_stacked__L" then ([(2, 4)], [], [], [])
  else if name.startsWith "opening_first__L" then ([(9, 32)], [], [], [])
  else if (oqParams name).any (·.1 == 1) then ([(10, 32)], [], [], [])
  else if oqLoop1 name then ([(7, 32)], [], [], [])
  else if (lqParams name).any (·.2.1 == 1) then ([(6, 32)], [], [], [])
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
  | .instr _ (.set o _ _ _) => [o]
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
  | .set o k0 k1 k2 => s!"(.set {o} {k0} {k1} {k2})"
  | .deref a b c m => s!"(.deref {a} {b} {c} {modeText m})"
  | .jump a b c => s!"(.jump {a} {b} {c})"
  | .keccak a b c d t b8 cap o x0 x1 fl =>
    s!"(.keccak {a} {b} {c} {d} {t} {b8} {cap} {o} {x0} {x1} {keccakFlagsTerm fl})"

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
    List Core.Stmt → List ℕ × List (ℕ × ℕ × ℕ × ℕ)
  | [] => ([], [])
  | s :: ss =>
    let preCells (g : FnId) (args : List Core.V) : List ℕ :=
      (bounds (fnName g)).1.filterMap fun (o, _) => (args[o - 2]?).map cellOf
    let (a, b) := laterNeeds walk cellOf ss
    let (a', b') : List ℕ × List (ℕ × ℕ × ℕ × ℕ) := match s with
      | .atom (.frameAddr q _) => ([cellOf q], [])
      | .atom (.const v x) => let (k0, k1, k2) := limbsOfE x; ([], [(cellOf v, k0, k1, k2)])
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
  let setAt := f.code.zipIdx.foldl (fun (m : Std.HashMap (ℕ × ℕ × ℕ × ℕ) ℕ) (ins, i) =>
    match ins with
    | .set o k0 k1 k2 => if m.contains (o, k0, k1, k2) then m else m.insert (o, k0, k1, k2) i
    | _ => m) {}
  let constAt : Array ℕ := (cf.body.toArray.map fun
    | .atom (.const v x) =>
      let (k0, k1, k2) := limbsOfE x; (setAt.get? (cellOf v, k0, k1, k2)).getD f.instructionCount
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
  -- nor right after an `addr()` value: its address is written by the statement that reads it (the
  -- emitter's `fasOk`), which a window must not separate from it
  let afterFa (t : ℕ) : Bool := t > 0 && match cf.body[t - 1]? with
    | some (.atom (.frameAddr ..)) => true
    | _ => false
  let cands := cands0.filter fun (t, c) => copyMax.getD t 0 ≤ c.1 && !afterFa t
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
    -- a `match` of many arms is a window of its own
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
    let constSet : Std.HashSet (ℕ × ℕ × ℕ × ℕ) := consts.foldl (·.insert ·) {}
    let isConst : Exec.Atom → Bool
      | .instr _ (.set o k0 k1 k2) => constSet.contains (o, k0, k1, k2)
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
    -- a cut at a `match` a chain enters hands on no obligation, unless one forces it: it would be listed with the
    -- chain pending (`Emit.cutEnd`), and the cuts before it already serve every later offset
    let (kn, ki, sm) := if entered.any (·.1 == idx) && force.isNone then ([], [], []) else (known, knownIf, sems)
    out := out.push ⟨J, envL, idx, handed, (pre ++ held ++ posts).eraseDups, kn, ki, sm, b,
      selC, succ⟩
    a := J
    env := envL
  return out.toList

/-- The largest frame cell an instruction names. -/
def offTop : OffsetInstruction → ℕ
  | .xor a b c | .mul a b c | .jump a b c => max a (max b c)
  | .set o _ _ _ => o
  | .deref o1 _ o3 _ => max o1 o3
  | .keccak m0 m1 m2 m3 tail b8 cap out x0 x1 fl =>
    max ((keccakIns m0 m1 m2 m3 tail b8 cap x0 x1).foldl max 0) (out + Core.keccakOutCount fl - 1)

structure CertOut where
  name : String
  text : String

def listText (l : List String) : String := "[" ++ ", ".intercalate l ++ "]"

/-- `listText` an element per line, each after `ind`, for a list of many references: Lean's `.ilean` output finds a
reference's position by walking its line from the start, so such a list on one line costs time quadratic in its
length. -/
def listLines (ind : String) (l : List String) : String := "[" ++ (",\n" ++ ind).intercalate l ++ "]"

/-- A field's list literal, read by `data%` (`Guest/DataLit.lean`) unless empty: the elaborator would
elaborate each of its entries. -/
def dataList (t : String) : String := if t == "[]" then t else "data% " ++ t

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
    -- `match`'s arms read the next table through it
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
      s!"noncomputable def cert{j}_w{w}_{c} : List ℕ := data% " ++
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
  los := {dataList (listText (los.toList.map toString))}
  cells := {dataList (listText cellT.toList)}
  ins := {dataList insT}
  nret := {nr}
  callees := {dataList (listText (callees.map toString))}
  pre := {dataList (listText (pre.map pairText))}
  post := {dataList (listText (post.map pairText))}
  mem := {dataList (listText (mem.map tripText))}
  sem := {dataList (listText ((semMap.getD f.name []).map tagText))}
  cuts := {dataList cutT}
  ends := {dataList (listText (cuts.map (toString ·.b)))}
  entered := {dataList (listText (entW.map fun (i, sel, succ) => s!"({i}, {sel}, {armsRef succ})"))}
" ++ sigMark ++ s!"⟨{j}, {f.entryPc}, {cf.params.length}, {nr}, {envT}, {listText (pre.map pairText)},
    {listText (post.map pairText)}, {listText (mem.map tripText)}, {listText ((semMap.getD f.name []).map tagText)}⟩
" ++ sigMark ++ ",".intercalate (callees.map toString)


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
  | .keccak ins outs fl => ("keccak", (ins ++ outs).map cell, s!"{repr fl}")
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

The completeness walk (`Cpl.block`): the core function walked along the executor's segments as
the checker does, every instruction passed justified by what holds on the honest memory of a run
on the path (a core atom on the path, a fixed cell, a callee frame), and the sharing of cells
by values checked. It finds the call sites and table jumps the completeness data (`plumb`) lists. -/

namespace GuestCert
namespace Cpl

/-- Static plumbing content of a non-value cell. -/
inductive PC where
  | k (l : ℕ × ℕ × ℕ)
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
  /-- A loop helper's tail call's arguments, by value (`B2C.tailArgs`). -/
  ta : List ℕ := []

/-- A loop helper's tail call's arguments (`B2C.tailArgs`): the `callIf` to itself before the closing
`ret []`, no `ret` before it. -/
def tailArgsOf (cf : Core.Fn) : List ℕ :=
  match cf.body.reverse with
  | .ret [] :: .callIf _ g args :: rpre =>
    if g == cf.id && Core.Stmt.noRetList rpre.reverse then args.map (·.idx) else []
  | _ => []

/-- A value's cell in the frame, or the next frame's cell of the tail call's `k`-th argument
(`B2C.cellOkC`). -/
def cellOk (c : Ctx) (v : ℕ) : Bool :=
  (2 ≤ c.cell v && c.cell v < c.fsz) || c.ta.zipIdx.any fun (w, k) =>
    c.cell v == c.fsz + 2 + k && c.cell w == c.fsz + 2 + k

/-- An atom the walk files (`B2C.fileB`): its cells in the frame, or a constant, sum, product, copy or
`assert ==` of `cellOk` values. -/
def filed (c : Ctx) (a : Core.Atom) : Bool :=
  let inF (v : Core.V) : Bool := 2 ≤ c.cell v.idx && c.cell v.idx < c.fsz
  (Core.Atom.vals a).all inF || (match a with
    | .const .. | .add .. | .mul .. | .copy .. | .assertEq .. => (Core.Atom.vals a).all (cellOk c ·.idx)
    -- a load through a frame address no instruction writes, folded into one through the frame pointer's cell
    | .load d _ _ => inF d
    | .frameAddr _ run => run.all inF
    | _ => false)

structure St where
  book : Std.HashMap ℕ (List Core.Atom) := {}
  inK : Std.HashSet ℕ := {}
  know : Std.HashMap ℕ (ℕ × ℕ × ℕ) := {}
  occ : Std.HashSet ℕ := {}
  unk : Std.HashSet ℕ := {}
  /-- Each key's values `(cell, value, inputs)`: a pure op the compiler shares may be computed into a cell
  other than the one an earlier op with its key used. -/
  keys : Std.HashMap String (List (ℕ × ℕ × List ℕ)) := {}
  vconst : Std.HashMap ℕ (ℕ × ℕ × ℕ) := {}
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
  /-- The chained top-level `match`es `(p, x, ts, y, b)` (`B2C.Plumb.chains`). -/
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

def isK (l : ℕ × ℕ × ℕ) : Bool := l.2.1 == 0 && l.2.2 == 0

/-! ## Book and sharing -/

def addKey (st : St) (k : String) (d : ℕ) (ins : List ℕ) (c : ℕ) : St :=
  let st := { st with vkeys := st.vkeys.insert d ((k, ins) :: (st.vkeys.getD d [])) }
  { st with keys := st.keys.insert k ((c, d, ins) :: st.keys.getD k []) }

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
  | .keccak ins outs fl =>
    -- a placed write's cells hold bytes besides the output's: not a function of the inputs
    if fl.place.isSome then st else
    let cs := ins.map (cell ·.idx)
    let iv := ins.map (·.idx)
    outs.zipIdx.foldl (fun st (o, k) =>
      addKey st s!"K{k},{repr fl}{cs}" o.idx iv (cell o.idx)) st
  | .assertInK a b => { st with inK := (st.inK.insert (cell a.idx)).insert (cell b.idx) }
  | .assertNe _ _ p =>
    if st.know.contains (cell p.idx) then st else { st with know := st.know.insert (cell p.idx) (1, 0, 0) }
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
    let keyOk := !st.unk.contains c && (st.vkeys.getD v []).any fun (k, ins) => (st.keys.getD k []).any
      fun (c', o, ins') => c' == c && o != v && good o && ins.all good && ins'.all good
    -- a copy, or a copy of one's source (two copies of one value in one cell)
    let eqOk := !st.unk.contains c && (st.veqs.getD v []).any fun x =>
      (x != v && cell x == c && good x) || (st.veqs.getD x []).any fun y => y != v && cell y == c && good y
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

def contentK (c : Ctx) (st : St) (o : ℕ) : Option (ℕ × ℕ × ℕ) :=
  match c.plumb.get? o with
  | some (.k l) => some l
  | _ => st.know.get? o

def isOne (c : Ctx) (st : St) (o : ℕ) : Bool := contentK c st o == some (1, 0, 0)
def isZero (c : Ctx) (st : St) (o : ℕ) : Bool := contentK c st o == some (0, 0, 0)

def bookAt (st : St) (o : ℕ) : List Core.Atom := st.book.getD o []

/-- Cell `o` past the frame is a self cell of the next frame: it holds `fp·g^fsz`. -/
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
  | .set o k0 k1 k2 => contentK c st o == some (k0, k1, k2)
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
          (let fa : Option Cpl.PC := match c.plumb.get? a with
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
    -- a load through `addr(run)` folded into one through the frame pointer's cell, at the run's cell
    (c.plumb.get? o1 == some (.fpg 0) && (bookAt st o3).any fun x => match x with
      | .load d p off => cell d.idx == o3 && (bookAt st o2).any fun y => match y with
          | .frameAddr p' (r :: _) => p'.idx == p.idx && cell r.idx + off == o2
          | _ => false
      | _ => false) ||
    -- a copy of frame cell `o2` into `o3` read through the frame pointer's cell (`copy` form 2)
    (c.plumb.get? o1 == some (.fpg 0) && (bookAt st o3).any fun x => match x with
      | .copy d s => (cell d.idx == o3 && cell s.idx == o2) || (cell s.idx == o3 && cell d.idx == o2)
      | _ => false) ||
    -- a store into the next frame, through its pointer past the frame or, where an `addr()` fixes the layout,
    -- in a cell of the frame, which is then stored at the next frame's self cell
    ((nextSelfE c st o1 || c.plumb.get? o1 == some (.fpg c.fsz)) && (match st.next.find? (·.1 == o2) with
      | some (_, .val cv) => sameW c st cv o3
      | some (_, .hdr i) => o3 == i && i ≤ 1
      | some (_, .fpg e) => c.plumb.get? o3 == some (.fpg e)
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
  | .keccak m0 m1 m2 m3 tail b8 cap out x0 x1 fl =>
    (bookAt st out).any fun x => match x with
      | .keccak ins outs f =>
        ins.map (cell ·.idx) == keccakIns m0 m1 m2 m3 tail b8 cap x0 x1 &&
          outs.map (cell ·.idx) == keccakOuts out outs.length && f == fl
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
      | .zero => contentK c st o == some (0, 0, 0)
      | .gp e => match contentK c st o with
        | some (k0, 0) => (if k0 == 1 then some 0 else c.pows.get? k0) == some e
        | _ => false
      -- a fixed cell, or a value's: the frame address `addr(run)` of a run at cell `e`
      | .fpg e => c.plumb.get? o == some (.fpg e) || (bookAt st o).any fun
          | .frameAddr p (r :: _) => c.cell p.idx == o && c.cell r.idx == e
          | _ => false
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
a branch unknown unless every branch knows one constant there, and a cell occupied before, its
value unknown, known where every branch learns one constant of it. -/
def joinSt (pre : St) (bs : List St) : St :=
  let named := match bs with
    | [] => pre.named
    | b :: rest => b.named.fold (fun h v => if rest.all (·.named.contains v) then h.insert v else h) pre.named
  let newCells : Std.HashSet ℕ := bs.foldl (fun h b => b.occ.fold (fun h c => if pre.occ.contains c then h else h.insert c) h) {}
  let (know, unk) := newCells.fold (fun (know, unk) c =>
    let ks := bs.map fun b => if b.occ.contains c || b.unk.contains c then b.know.get? c else some (0, 0, 0)
    match ks with
    | some k :: rest => if rest.all (· == some k) && !pre.know.contains c then (know.insert c k, unk.insert c) else (know, unk.insert c)
    | _ => (know, unk.insert c)) (pre.know, pre.unk)
  let unk := bs.foldl (fun h b => b.unk.fold (·.insert ·) h) unk
  -- a cell occupied before, its value unknown, that every branch learns one constant of (a hinted
  -- value each branch checks): known after the join
  let learned : Std.HashSet ℕ := bs.foldl (fun h b => b.know.fold (fun h c _ =>
    if pre.occ.contains c && !pre.know.contains c then h.insert c else h) h) {}
  let know := learned.fold (fun know c =>
    match bs.map (·.know.get? c) with
    | some k :: rest => if rest.all (· == some k) then know.insert c k else know
    | _ => know) know
  let cnt := bs.foldl (fun c b => maxL c b.cnt) pre.cnt
  let uq := bs.foldl (fun u b => u ||| b.uq) pre.uq
  { pre with named := named, know := know, unk := unk, passed := pre.passed, cnt := cnt, uq := uq }

/-- The counts after passing a segment's items from `i` to its end, unchecked. -/
def countRest (s : GSeg) (i : ℕ) (cnt : List ℕ) : List ℕ :=
  (s.items.toList.drop i).foldl (fun c it => match it with
    | .ins (.instr _ ins) => bump c (opIdx ins)
    | .ins (.jump ..) => bump c 4
    | _ => c) cnt

/-- A block's end `(p, st)` passed on to the join `J`: the counts of the segments between (a nested join's segment
that jumps on to this one), as `chain` follows them. -/
partial def toJoin (J : ℕ) (e : Pos × St) (n : ℕ := 6) : M (Pos × St) := do
  let (p, st) := e
  if p.1 == J || n == 0 then return e
  let s ← getSeg p.1
  let st := { st with cnt := countRest s p.2 st.cnt }
  match s.exit.kind with
  | .next t => toJoin J ((t, 0), st) (n - 1)
  | _ => return (p, st)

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
          let ends ← ends.mapM (toJoin J)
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
          let ends ← ends.mapM (toJoin J)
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

end Cpl

/-- Static plumbing of a function: its non-value cells' contents. -/
def plumbOf (f : CompiledFunction) (F : GFacts) (vcells : Std.HashSet ℕ) (pows : Std.HashMap ℕ ℕ)
    (constCell : ℕ → (ℕ × ℕ × ℕ) → Bool) :
    Std.HashMap ℕ Cpl.PC × List String := Id.run do
  let code := f.code.toArray
  let mut m : Std.HashMap ℕ Cpl.PC := {}
  let mut errs : List String := []
  let put (m : Std.HashMap ℕ Cpl.PC) (o : ℕ) (v : Cpl.PC) : Std.HashMap ℕ Cpl.PC × Option String :=
    match m.get? o with
    | some v' => if v' == v then (m, none) else (m, some s!"{f.name}: plumbing conflict at {o}")
    | none => (m.insert o v, none)
  for (o, _) in F.env do
    let (m', e) := put m o (.fpg 0); m := m'; if let some e := e then errs := e :: errs
  let mut sets : Std.HashMap ℕ (List (ℕ × ℕ × ℕ)) := {}
  for ins in code do
    match ins with
    | .set o k0 k1 k2 => sets := sets.insert o (((sets.get? o).getD []).insert (k0, k1, k2))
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

namespace GuestCert

/-- The functions whose top-level `match`es have their arms counted separately (`Data.cplArms`). -/
def armedKeys : List String := ["main_loop3"]

/-- A function's call sites `(args, rets, q, r, target)`, table jumps and chained `match`es, as its
`B2C.Plumb` lists them. -/
structure PlumbD where
  sites : List (List ℕ × List ℕ × ℕ × ℕ × ℕ) := []
  arms : List (ℕ × ℕ × ℕ) := []
  chains : List (ℕ × ℕ × List ℕ × ℕ × ℕ) := []
  deriving Inhabited

/-- The completeness data of function `j`: the fixed cells, call sites, table jumps, temporaries
and runs, as a `B2C.Plumb` literal; fails if the completeness walk does. -/
def plumbOfFn (T : Tables) (fns : Array CompiledFunction) (selfByEntry : Std.HashMap ℕ (List ℕ))
    (expTable : Std.HashMap ℕ ℕ) (armedFns : List String) (j : ℕ) (cf : Core.Fn) (locs : List ℕ) (segs : Array GSeg)
    (fsz : ℕ) : Except String (String × List (ℕ × Cpl.PC) × List (ℕ × ℕ) × List (ℕ × ℕ) ×
      Array (ℕ × List (List ℕ)) × Std.HashMap ℕ (ℕ × List ℕ) × PlumbD) := do
  let f := fns[j]!
  let F := factsOf T f (j == 1)
  let vcells : Std.HashSet ℕ := locs.foldl (·.insert ·) {}
  let locA := locs.toArray
  let fm := firsts (fun v => locA.getD v.idx 0) {} cf.body
  let byCell : Std.HashMap ℕ (List ℕ) := locs.zipIdx.foldl (fun m (c, v) => m.insert c (v :: m.getD c [])) {}
  -- a cell of constants `l`, and of loads the compiler put there as reading the same address as
  -- one of them (the sharing check proves each load's value the constant)
  let constCell (o : ℕ) (l : ℕ × ℕ × ℕ) : Bool :=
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
  let ctx : Cpl.Ctx := ⟨f.name, cell, vcells, plumb, T.pows, segMap, f.entryPc, cf.params.length,
    j == 1, fun e => selfByEntry.getD e [], fsz, fun r => expTable.getD r 0,
    if armedFns.contains f.name then (cf.body.filterMap fun
      | .match_ v _ => some v.idx
      | _ => none).foldl (·.insert ·) {} else {}, Cpl.tailArgsOf cf⟩
  let st00 : Cpl.St := plumb.fold (fun st o pc => match pc with
    | .k l => if vcells.contains o then { st with know := st.know.insert o l, occ := st.occ.insert o } else st
    | _ => st) {}
  let st0 : Cpl.St := cf.params.foldl (fun st v => Cpl.nameV cell st v.idx) st00
  let (_, out) ← ((Cpl.block cf.body (0, 0) st0 (top := true)).run ctx).run {}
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
  -- (`B2C.ChainApart`; they may be other arms' value cells)
  let chains := out.chains.toList
  let chainText (ch : ℕ × ℕ × List ℕ × ℕ × ℕ) : String :=
    s!"({ch.1}, {ch.2.1}, {listText (ch.2.2.1.map toString)}, {ch.2.2.2.1}, {ch.2.2.2.2})"
  let pcText : Cpl.PC → String
    | .k (k0, k1, k2) => s!"(.k {k0} {k1} {k2})"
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
  -- no value a path through a chained `match`'s arm uses at that arm's target (`B2C.chainWin`),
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
noncomputable def plumb{j} : B2C.Plumb where
  stat := {dataList (listLines "    " stat)}
  sites := {dataList (listText sites)}
  arms := {dataList (listText (arms.map tripText))}
  tmps := {dataList (listText (tmps.map vc))}
  runs := {dataList (listText (runs.map vc))}
  pmax := {dataList (listText (pmax.map toString))}
" ++ (if chains.isEmpty then "" else s!"  chains := {dataList (listText (chains.map chainText))}
") ++ (if nxt.isEmpty then "" else s!"  nxt := {dataList (listText (nxt.map toString))}
")

end GuestCert

namespace GuestCert

/-! ## Files -/

def maxFile : ℕ := 800000

def header (mod what : String) : String :=
  s!"/-
  LeanVM.Guest.Data.{mod}

  Generated by `lake exe guest-cert` (Proofs/lean_vm/cli/GuestCert.lean); do not edit.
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
      row := row.push (toString y.lane.toNat)
      y := y * x
    rows := rows.push ("[" ++ ", ".intercalate row.toList ++ "]")
    x := y
  return "[" ++ ",\n  ".intercalate rows.toList ++ "]"

/-- `g^(s·d)` for `d < 1024` at bits `64 d` of one hexadecimal numeral (`Pow.tabN`). -/
def gtabPackedText (s : K) : String := Id.run do
  let mut words : Array String := #[]
  let mut y : K := 1
  for _ in List.range 1024 do
    let h := String.ofList (Nat.toDigits 16 y.lane.toNat)
    words := words.push ("".pushn '0' (16 - h.length) ++ h)
    y := y * s
  return "0x" ++ String.join words.reverse.toList

/-- The frame sizes, by compiled function index. -/
def framesFile (fsz : List ℕ) (jtSlots : ℕ) : String :=
  header "FrameSizes" "The frame size of each compiled function, by index." ++
  "public import LeanVM.Guest.ExecCore\n" ++ preamble ++
  "/-- Frame sizes by compiled function index (`__jump_tables` shares `main`'s frame): a loop\n" ++
  "helper's is where its tail call puts the next frame, any other's past every frame cell its\n" ++
  "code and certificate name. -/\n" ++
  s!"def frameSizes : List ℕ := {listText (fsz.map toString)}\n\n" ++
  "/-- `main`'s cells, below the jump table's slots (`B2C.mainFrame`). -/\n" ++
  s!"abbrev mainCells : ℕ := {fsz.getD 1 0}\n\n" ++
  "/-- The jump table's slots, one `SET` of `__jump_tables` each (`B2C.jtSets`). -/\n" ++
  s!"abbrev jtSlots : ℕ := {jtSlots}\n" ++ tail

/-- The digit tables of powers of `g`, the same for every program: `Pow.lean` imports them without the
guest's data. -/
def gtabFile : String :=
  header "GTab" "The digit tables of powers of `g`, the same for every program." ++
  "public import LeanVM.Guest.ExecCore\n" ++ preamble ++
  s!"/-- `g^(d·16^w)` at row `w`, column `d`, as bits. -/
def gtab : List (List ℕ) := {gtabText}

/-- `g^d` for `d < 1024`, its bits at bits `64 d`. -/
def gtabLo : ℕ := {gtabPackedText g}

/-- `g^(1024·d)` for `d < 1024`, its bits at bits `64 d`. -/
def gtabHi : ℕ := {gtabPackedText (g ^ 1024)}
" ++ tail

/-- The tables: the powers of `g` the guest names and the jump table. -/
def powsFile (T : Tables) : String :=
  let ps := (T.pows.toArray.qsort (·.1 < ·.1))
  let (top, subs) := powTop ps powCut 0
  let jt := trieLit ((T.jt.toList.mergeSort (·.1 ≤ ·.1)).map fun (s, e) => (s, toString e))
  header "Pows" "The powers of `g` the guest's constants name, and its jump table." ++
  "public import LeanVM.Guest.ExecCore\npublic import LeanVM.Guest.Data.GTab\nmeta import LeanVM.Guest.DataLit\n" ++
  preamble ++
  String.join (subs.zipIdx.map fun (sub, i) =>
    s!"/-- Subtree {i} of `powTree`. -/\nnoncomputable def powT{i} : PowTree := data% {nodeLines (powTreeText sub)}\n\n") ++
  s!"/-- The powers of `g` the guest's `SET`s name, bits to exponent, a search tree. -/
noncomputable def powTree : PowTree := data% {top}

/-- The jump table: slot of `main`'s frame to the pc it holds (`__jump_tables`). -/
noncomputable def jtTrie : Trie ℕ := data% {jt}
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
  b2c : String
  deriving Inhabited

def fnRoot : System.FilePath := "LeanVM/Guest/Fn"

def fnNs (key : String) : String := s!"LeanVM.Guest.Fn.«{key}»"

/-- The group holding pack `p`'s part of a family written by groups of packs (`scripts/genfiles.py`'s `pack_group`,
of its `GROUPS`). -/
def packGroup (p : String) : String := s!"G{packOf 2 p}"

/-- The glue module naming the index of the function whose core IR is module `m` (`CoreMode/GlueA/`, by the group of
the pack of its core: `scripts/core-mode/glue.py`). -/
def glueAOf (m : String) : String :=
  match (m.splitOn "«").drop 1 with
  | t :: _ => s!"LeanVM.Guest.CoreMode.GlueA.«{packGroup ((t.splitOn "»").headD "")}»"
  | [] => m

def packRoot : System.FilePath := "LeanVM/Guest/Pack"

def packMod (dir m : String) : String := s!"LeanVM.Guest.Pack.«{dir}».{m}"

def packPath (dir m : String) : System.FilePath := packRoot / dir / (m ++ ".lean")

/-- The pack directory of function `key` by its hash. -/
def hashDir (key : String) : String := s!"P{packOf packCount key}"

def packHeader (dir m what : String) : String :=
  s!"/-
  {packMod dir m}

  Generated by `lake exe guest-cert` (Proofs/lean_vm/cli/GuestCert.lean); do not edit.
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

def checkedDir : System.FilePath := "LeanVM/Guest/Checked"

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

/-- The subtrees of the power tree a module checks. -/
def powsPerFile : ℕ := 16

/-- Set at the top of a module of several kernel checks: elaborated asynchronously, a module of
several checks of the `B2C` walks keeps the memory of each until the module ends. -/
def asyncOff : String := "set_option Elab.async false\n\n"

/-- `l` in consecutive chunks of at most `n`, each with the index of its first element. -/
def chunksOf {α : Type} (n : ℕ) (l : List α) : List (List α × ℕ) :=
  (List.range ((l.length + n - 1) / n)).map fun c => ((l.drop (n * c)).take n, n * c)

def checkedHeader (mod what : String) (root : String := "LeanVM.Guest.Checked") : String :=
  s!"/-
  {root}{if mod.isEmpty then "" else "." ++ mod}

  Generated by `lake exe guest-cert` (Proofs/lean_vm/cli/GuestCert.lean); do not edit.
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

/-- The functions per module of the windows' obligations (`Checked/Static*.lean`). -/
def staticBlock : ℕ := 100

/-- The functions per module of `Checked/Link*.lean`: a module's imports cost more than a function's part. -/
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

/-- The packs' data (`Pack/*/Bundle`, by `packsOf`) and signatures (`Pack/*/Sig`); each function as its pack has
it, and its signature as `glob` has it (`Checked/Link*`), with the sharing data (`b2c`) its data as `B2C` has it; each function's windows'
obligations (`Checked/Static*`); and each subtree of the power tree's checks (`Checked/Pow*`, `Checked/PowTree`). -/
def checkedFiles (I : Array FnInfo) (packs : List (String × List ℕ)) (obl : List ℕ) (wins : Array (ℕ × ℕ × ℕ))
    (ps : Array (ℕ × ℕ)) (nPow : ℕ) (splits : Std.HashMap (ℕ × ℕ) (List (ℕ × ℕ × List (ℕ × ℕ))))
    (b2c : Bool) : List (System.FilePath × String) := Id.run do
  let fns := LeanVM.Cli.guestFunctions.toArray
  -- a function cut in windows has its `Plain` from its windows'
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
      "public import LeanVM.Guest.Check\npublic import LeanVM.Guest.B2C.Types\nmeta import LeanVM.Guest.DataLit\n" ++
      String.join (js.flatMap fun j => I[j]!.cellMods.map fun m => s!"public import {m}\n") ++ "\n" ++
      String.join (js.map fun j =>
        let k := I[j]!.key
        s!"namespace {fnNs k}\n\nopen LeanVM.Guest LeanVM.Guest.Exec\n\n" ++ dataOptions ++
          "@[expose] public section\n\n" ++ natLits (I[j]!.code ++ I[j]!.cert ++ I[j]!.b2c) ++ s!"\nend\nend {fnNs k}\n\n")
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
      "public import LeanVM.Guest.Check\nmeta import LeanVM.Guest.DataLit\n" ++
      String.join ((js.map fun j => packGroup (dirOf j)).eraseDups.mergeSort.map fun d =>
        s!"public import LeanVM.Guest.CoreMode.GlueE.«{d}»\n") ++
      String.join ((js.map fun j => glueAOf I[j]!.coreMod).eraseDups.mergeSort.map fun m =>
        s!"public import {m}\n") ++ "\n" ++ dataOptions ++
      String.join (js.map fun j =>
        let k := I[j]!.key
        s!"namespace {fnNs k}\n\n@[expose] public section\n\n" ++
        s!"/-- `{fns[j]!.name}`: index, entry, arguments, return words, entry environment, bounds, memory and\n" ++
        s!"semantic relations it assumes. -/\nnoncomputable def sig : Check.Sig :=\n  data% {sigText j}\nend\nend {fnNs k}\n\n"))
  let powFiles := (chunksOf powsPerFile (List.range nPow)).map fun (is, c) =>
    (powName (c / powsPerFile), checkedHeader (powName (c / powsPerFile)) "The kernel's checks of subtrees of the powers of `g`." ++
      "public import LeanVM.Guest.Pow\npublic import LeanVM.Guest.Data.Pows\n\n" ++ asyncOff ++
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
      "public import LeanVM.Guest.CheckWinC\npublic import LeanVM.Guest.B2C.Defs\npublic import LeanVM.Guest.Bridge.Idx\n" ++
      "meta import LeanVM.Guest.KernelLit\nimport all LeanVM.Guest.Data.Functions\n" ++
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
        (if b2c then
          s!"kernel_rfl plumbEq{j} : B2C.plumbOf {j} = Fn.«{k}».plumb using Bridge.plumbOf_of_idx\n\n" ++
          s!"kernel_rfl fsEq{j} : B2C.fsN {j} = Fn.«{k}».fs using Bridge.fsN_of_idx\n\n"
        else "")) ++
      "end\nend LeanVM.Guest.Checked\n")
  -- the powers of `g` alone, so that what reads them imports none of the functions' checks
  let powTree := ("PowTree", checkedHeader "PowTree" "Every power of `g` the guest names is one." ++
    "public import LeanVM.Guest.Pow\npublic import LeanVM.Guest.Data.Pows\n" ++
    String.join (powFiles.map fun (n, _) => s!"import LeanVM.Guest.Checked.{n}\n") ++
    "\nnamespace LeanVM.Guest.Checked\n\nopen LeanVM.Guest.Exec\n\n@[expose] public section\n\n" ++
    "/-- Every power of `g` the guest names is one. -/\ntheorem powTree_ok : Data.powTree.OkW :=\n  " ++
    (powTopProof ps powCut 0).1 ++ "\n\nend\nend LeanVM.Guest.Checked\n")
  -- each function's `Plain`, in modules of `staticBlock` functions (`Checked/Static*`); the windows' static checks
  -- are the verified emitter's
  let sblocks := ((List.range ((fns.size - 1 + staticBlock - 1) / staticBlock)).map fun b =>
    ((List.range staticBlock).map (b * staticBlock + 1 + ·)).filter (· < fns.size))
  let plainText (j : ℕ) : String :=
    if obl.contains j then ""
    else if cut j then s!"theorem plain{j} : Plain {j} := by\n  unfold Plain\n  rw [cert{j}]\n  decide +kernel\n\n"
    else s!"theorem plain{j} : Plain {j} := plain_of_nil (by rw [cert{j}]; decide +kernel)\n\n"
  let staticFiles := sblocks.zipIdx.map fun (js, b) =>
    (s!"Static{b}", checkedHeader s!"Static{b}" "Each compiled function's windows' obligations." ++
      "public import LeanVM.Guest.CheckWinC\nmeta import LeanVM.Guest.KernelLit\n" ++
      String.join (sigFiles.map fun (n, _) => s!"import LeanVM.Guest.Checked.{n}\n") ++
      String.join ((js.flatMap fun j => [I[j]!.coreMod, bundleMod j]).eraseDups.map fun n => s!"import {n}\n") ++
      "\nnamespace LeanVM.Guest.Checked\n\nopen LeanVM.Guest.Check\n\n@[expose] public section\n\n" ++
      String.join (js.map plainText) ++
      "end\nend LeanVM.Guest.Checked\n")
  let staticIndex := ("Static",
    checkedHeader "Static" "Every compiled function's windows' obligations, and the powers of `g`." ++
    String.join ((staticFiles ++ [powTree]).map fun (n, _) => s!"public import LeanVM.Guest.Checked.{n}\n") ++
    "\nnamespace LeanVM.Guest.Checked\n\nopen LeanVM.Guest.Exec LeanVM.Guest.Check\n\n@[expose] public section\n\n" ++
    "/-- The functions whose windows take obligations (`Cut.known`, `Cut.knownIf`, `Cut.sems`): `main`,\n" ++
    "`verify_sub`, the windowed Merkle walk's (`opening_queries`, its loops, `walk_path`, `level_queries`,\n" ++
    "`open_stacked`), the GKR layers' (`verify_bus_gkr`, its layer loop) and the leanPCS opening's, which\n" ++
    "pass the window table on. -/\n" ++
    s!"def oblFns : List ℕ := {listText (obl.map toString)}\n\n" ++
    okSplit "No other function takes anything from obligations." "all_plain" "j ∉ oblFns → " "Plain"
      "hn " " hn" (fun k => if obl.contains k then "fun hn ↦ absurd (by decide) hn" else s!"fun _ ↦ plain{k}")
      (fns.size - 1) ++ "\n\nend\nend LeanVM.Guest.Checked\n")
  return (powFiles ++ [powTree] ++ sigFiles ++ staticFiles ++ [staticIndex]).map
    (fun (n, t) => (checkedDir / (n ++ ".lean"), t)) ++ packFiles ++ sigPacks

namespace CplK

/-! ## The separately counted `match`es' data (`Data/CplArms.lean`) -/

def header (mod what : String) : String :=
  s!"/-
  LeanVM.Guest.{mod}

  Generated by `lake exe guest-cert` (Proofs/lean_vm/cli/GuestCert.lean); do not edit.
  {what}
-/

module

"

def partText (p : List ℕ) : String := listText (p.map toString)

/-- The most a path through `ss` passes of the separately counted arms `acs`, at opcode `k`
(`B2C.costMaxW`). -/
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
      s!"/-- Function {j}'s counted `match` {k}: its arms' counts. -/\nnoncomputable def cplArms{j}_{k} : List (List ℕ) :=\n  data% (" ++
        " ::\n    ".intercalate (cs.map partText) ++ " :: [])\n\n")
  let rowText (r : Array (ℕ × List (List ℕ))) (j : ℕ) : String :=
    listText (r.toList.zipIdx.map fun ((x, _), k) => s!"({x}, cplArms{j}_{k})")
  header "Data.CplArms" "The per-arm instruction counts of the `match`es whose arms the completeness walk counts\n  separately." ++
    "public import LeanVM.Guest.Code\nmeta import LeanVM.Guest.DataLit\n\n/-!\nFunction `j`'s entry is a list of `(x, costs)`: the `match` on the renumbered value `x` has its\n" ++
    "arms counted separately, arm `k` at most `costs[k]` instructions of each opcode (in `Opcode`'s\n" ++
    "order) from its segment to the join, the callees' apart. Every other `match` counts its arms by\n" ++
    "their maximum. Read by the verified emitter's completeness check (`Emit.CplK`).\n-/\n\nnamespace LeanVM.Guest.Data\n\nset_option maxRecDepth 100000\n\n@[expose] public section\n\n" ++
    defs ++
    "/-- The function whose `match`es count their arms separately (`0`: none). -/\n" ++
    s!"def armFn : ℕ := {armFn}\n\n" ++
    "/-- The most a path through its body passes of those arms, per opcode, in the order of `Opcode`. -/\n" ++
    s!"def armMax : List ℕ := {listText (armMax.map toString)}\n\n" ++
    "/-- The per-arm counts, by function. -/\nnoncomputable def cplArms : List (List (ℕ × List (List ℕ))) := " ++
    (if n == 0 then "[]" else "data% [\n  " ++ ",\n  ".intercalate ((rows.take n).zipIdx.map fun (r, j) => rowText r j) ++ "]") ++
    "\n\nend\nend LeanVM.Guest.Data\n"

/-- `Data/CplArms.lean`: by compiled function, its separately counted `match`es, the counts of
each arm; the one function with such `match`es (`armFn`, `0` if none) and the most a path through
its body passes of their arms, per opcode (`armMax`, `B2C.costMaxA_arm`). -/
def armsFile (P : List Core.Fn) (rows : List (Array (ℕ × List (List ℕ)))) : Except String String := do
  let armed := (rows.zipIdx.filter (!·.1.isEmpty)).map (·.2)
  if armed.length > 1 then throw s!"more than one function counts arms separately: {armed}"
  let armFn := armed.headD 0
  let armMax := match armed with
    | [j] => (List.range 6).map fun k => armMaxW (rows.getD j #[]) k ((P.getD (j - 1) default).body)
    | _ => List.replicate 6 0
  return armsText rows armFn armMax

/-! ## The chained `match`es' checks

`B2C.chainFn j` and `B2C.chainWin j i` (`B2C/Chain.lean`) of each function with chains, by the
kernel, `chainedPer` windows a module (`B2C/Chained/K_<key>_{n}`, by the function's stable name), each
window at the chains' targets `chainF{j}`, which the first module computes once (`kernel_lit`,
`B2C.chainWin_of`); `B2C/Chained.lean` gives `ChainOk j` of every function, the others having no chains. -/

def chainedDir : System.FilePath := "LeanVM/Guest/B2C/Chained"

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
      files := files.push (chainedDir / (m ++ ".lean"), header ("B2C.Chained." ++ m)
        "The kernel's checks of the chained `match`es' targets, window by window." ++
        "public import LeanVM.Guest.B2C.ChainDefs\n" ++
        (if g == 0 then "public import LeanVM.Guest.KernelLit\n\n" else s!"public import LeanVM.Guest.B2C.Chained.K_{key j}_0\n\n") ++
        asyncOff ++
        "namespace LeanVM.Guest.B2C.Chained\n\n@[expose] public section\n\n" ++
        (if g == 0 then s!"/-- `{name}`: its chains. -/\ntheorem fn{j} : chainFn {j} = true := by decide +kernel\n\n" ++
          s!"/-- `{name}`: its chains' targets. -/\nkernel_lit chainF{j} : ℕ := chainF {j}\n\n" else "") ++
        String.join (ws.map fun w =>
          s!"/-- `{name}`, window {w}. -/\ntheorem cw{j}_{w} : chainWin {j} {w} = true :=\n  chainWin_of chainF{j}_eq (by decide +kernel)\n\n") ++
        "end\nend LeanVM.Guest.B2C.Chained\n")
    oks := oks ++ s!"theorem ok{j} : ChainOk {j} := by
  refine ⟨fn{j}, fun i hi ↦ ?_⟩
  have hc : (certOf {j}).cuts.length = {nw - 1} := by decide +kernel
  rw [hc] at hi
  interval_cases i
" ++ String.join ((List.range nw).map fun w => s!"  · exact cw{j}_{w}\n") ++ "\n"
  let js := fns.map (·.1)
  let jsText := listText (js.map toString)
  let index := header "B2C.Chained" "Every compiled function passes the chained `match`es' check." ++
    "public import LeanVM.Guest.B2C.ChainDefs\npublic import Mathlib.Tactic.IntervalCases\n" ++
    String.join (files.toList.map fun (p, _) => s!"public import LeanVM.Guest.B2C.Chained.{(p.fileStem.getD "")}\n") ++
    "\nnamespace LeanVM.Guest.B2C.Chained\n\n@[expose] public section\n\n" ++ oks ++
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
    "\nend\nend LeanVM.Guest.B2C.Chained\n"
  return files.toList ++ [(("LeanVM/Guest/B2C" : System.FilePath) / "Chained.lean", index)]

end CplK




set_option maxHeartbeats 400000 in
/-- The files. -/
def files (P : Core.Program) (keys : Array String) (armed : List String) (coreAt : String → String)
    (kOnly : Bool := false) : Except String (List (System.FilePath × String)) := do
  let fns := LeanVM.Cli.guestFunctions.toArray
  let T := tables LeanVM.Cli.guestFunctions
  let semMap := semTab P
  let mut certs : Array String := #[]
  let mut plumbs : Array String := #[]
  let mut wins : Array (ℕ × ℕ × ℕ) := #[]
  let mut frames : Array ℕ := #[0]
  let selfByEntry : Std.HashMap ℕ (List ℕ) := (fns.toList.drop 1).foldl (fun m f =>
    m.insert f.entryPc ((factsOf T f false).env.map (·.1))) {}
  let expTable : Std.HashMap ℕ ℕ := logTable.fold (fun m k e => m.insert e k) {}
  let mut armRows : Array (Array (ℕ × List (List ℕ))) := #[#[]]
  let mut splits : Std.HashMap (ℕ × ℕ) (List (ℕ × ℕ × List (ℕ × ℕ))) := {}
  let mut chainedFns : Array (ℕ × String × ℕ) := #[]
  -- each function's certificate and data, which depend on no other function's, in a task of its own
  let job (cf : Core.Fn) (i : ℕ) : Except String _ := do
    -- the smaller windows, or the larger ones where the smaller fail, and for `main` and
    -- `verify_sub`, whose windows `Sound`'s obligations name
    let attempt (coarse : Bool) := do
      let (c, sizes, fsz, locs, segs, (starts, los, _, insW, _), _, _) ←
        certOf coarse T fns semMap (i + 1) cf
      let (pt, _, _, _, acs, ent, _) ← if kOnly then pure default else
        plumbOfFn T fns selfByEntry expTable armed (i + 1) cf locs segs fsz
      let nw := starts.size
      let sp := (List.range nw).filterMap fun w =>
        let a := starts[w]!
        let b := if w + 1 < nw then starts[w + 1]! else cf.body.length
        match splitOf maxGroup cf a b los[w]! ((insW[w]!).map (·.1)) with
        | [] => none
        | gs => some (w, gs)
      pure (c, sizes, fsz, starts, pt, acs, sp, ent)
    if i + 1 == 1 || fnName cf.id == vsName then attempt true
      else match attempt false with
        | .ok r => pure r
        | .error _ => attempt true
  -- a task per function, the largest (by instructions) started first; read back in order, so the first error is
  -- still the first function's. Lean runs them on `LEAN_NUM_THREADS` threads, each of which reserves about a
  -- gigabyte of address space (`regen-guest.sh` sets it under its limit).
  let Pa := P.toArray
  let size (i : ℕ) : ℕ := fns[i + 1]!.instructionCount
  let bySize := (Array.range Pa.size).qsort fun a b => size a > size b || (size a == size b && a < b)
  let tasks := bySize.map fun i => (i, Task.spawn fun _ => job Pa[i]! i)
  let mut results := Array.replicate Pa.size none
  for (i, t) in tasks do
    results := results.set! i (some t.get)
  -- every failing function's error, not only the first's
  let errs := results.toList.filterMap fun
    | some (.error e) => some e
    | _ => none
  unless errs.length ≤ 1 do throw ("\n".intercalate errs)
  for (cf, i) in P.zipIdx do
    let some res := results[i]! | throw s!"{fnName cf.id}: no result"
    let (c, sizes, fsz, starts, pt, acs, sp, ent) ← res
    certs := certs.push c
    if !ent.isEmpty then chainedFns := chainedFns.push (i + 1, fnName cf.id, starts.size)
    for (w, gs) in sp do splits := splits.insert (i + 1, w) gs
    armRows := armRows.push acs
    plumbs := plumbs.push pt
    frames := frames.push fsz
    wins := wins ++ (sizes.zipIdx.map fun (sz, w) => (i + 1, w, sz)).toArray
  -- each function's parts (`FnInfo`): a large certificate's cells in modules of their own
  -- (`Fn/<name>/Cells{k}`), by windows
  let mut fnFiles : Array (System.FilePath × String) := #[]
  let mut infos : Array FnInfo := #[default]
  let b2cText (j : ℕ) : String :=
    let pt := (plumbs.getD (j - 1) "").replace s!"noncomputable def plumb{j} :" "noncomputable def plumb :"
    let fsz := if j == 1 then frames[1]! + fns[0]!.instructionCount else max 2 frames[j]!
    pt ++ s!"\n/-- `{fns[j]!.name}`: its frame size (`B2C.fsN`). -/\ndef fs : ℕ := {fsz}\n"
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
          "public import LeanVM.Guest.Check\nmeta import LeanVM.Guest.DataLit\n" ++ fnPreamble key ++ ren g ++ fnTail key)
      cellMods := (List.range groups.size).map fun k => packMod key s!"Cells{k}"
      own := ""
    infos := infos.push ⟨key, coreAt key, callees, codeText fns[j]!, ren own ++ ren defn, cellMods,
      (rest.getD 1 "").trimAsciiEnd.toString, if kOnly then "" else b2cText j⟩
  let packs := packsOf infos wins splits
  let n := P.length
  let bundles := String.join (packs.map fun (dir, _) => s!"public import {packMod dir "Bundle"}\n")
  let refRows (names : List String) (per : ℕ) : String :=
    "\n".intercalate ((List.range ((names.length + per - 1) / per)).map fun r =>
      "  " ++ " ".intercalate (((names.drop (per * r)).take per).map (· ++ " ::")))
  let plumbIndex := header "Plumb" "The completeness data of the guest's compiled functions, by index." ++
    bundles ++ preamble ++ "/-- `__jump_tables`: nothing. -/\ndef plumb0 : B2C.Plumb := {}\n\n" ++
    "/-- The completeness data, by compiled function index (`Fn.«name».plumb`). -/\nnoncomputable def plumbs : List B2C.Plumb :=\n" ++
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
  let nPow := (powTop (T.pows.toArray.qsort (·.1 < ·.1)) powCut 0).2.length
  let checked := checkedFiles infos packs (oblFnsOf semMap P) wins (T.pows.toArray.qsort (·.1 < ·.1)) nPow splits
    (!kOnly)
  let kFiles := (([("Pows", powsFile T), ("GTab", gtabFile),
      ("FrameSizes", framesFile frames.toList fns[0]!.instructionCount)] ++
      [("Cert", index)]).map fun (n, t) => (dataDir / (n ++ ".lean"), t)) ++ fnFiles.toList ++ checked
  if kOnly then return kFiles
  let armsText ← CplK.armsFile P armRows.toList
  return ((([("Pows", powsFile T), ("GTab", gtabFile),
      ("FrameSizes", framesFile frames.toList fns[0]!.instructionCount)] ++
      [("Cert", index), ("Plumb", plumbIndex)]).map fun (n, t) =>
    (dataDir / (n ++ ".lean"), t)) ++ fnFiles.toList ++ checked ++
    [(dataDir / "CplArms.lean", armsText)] ++ CplK.chainedFiles chainedFns.toList (fun j => infos[j]!.key))

/-! ## Packs by groups

A pack's module of a small family costs Lake and `lean` a fixed price, its imports' closure listed and loaded, above
its pack's part. The signatures are written by groups of packs, as `scripts/genfiles.py`'s `group_packs` writes the
core route's: pack `dir`'s part sits in `Pack/«G<i>»/Sig.lean`, `i` its `packGroup`, so an edit to a function rebuilds
its group's importers, which its group's modules of the core route rebuild already. -/

/-- Whether `s` is an import line, and the module it names. -/
def importOf? (s : String) : Option String :=
  if ["import ", "public import ", "meta import ", "public meta import "].any (s.startsWith ·) then
    (s.splitOn " ").getLast?
  else none

/-- Pack `dir` and family `fam` of a file `Pack/<dir>/<fam>.lean`. -/
def packFileOf? (p : System.FilePath) : Option (String × String) :=
  match (p.toString.splitOn "/").reverse with
  | f :: dir :: "Pack" :: "Guest" :: "LeanVM" :: [] =>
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

/-- The group and family of the module holding pack `dir`'s module `fam`, if merged. -/
def packTarget? (dir fam : String) : Option (String × String) :=
  if dir.startsWith "G" && (dir.drop 1).all Char.isDigit then none
  else if fam == "Sig" then some (packGroup dir, fam)
  else none

/-- `fs` with the packs' signatures merged by group: each group's module holds its packs' parts (their imports, but
each other, then their bodies in order), and an import of a merged module names its group's. -/
def mergePacks (fs : List (System.FilePath × String)) : Except String (List (System.FilePath × String)) := do
  let mut tgt : Std.HashMap String String := {}
  for (p, _) in fs do
    if let some (dir, fam) := packFileOf? p then
      if let some (g, f) := packTarget? dir fam then tgt := tgt.insert (packMod dir fam) (packMod g f)
  let fix (own : Option String) (imps : List String) : Except String (List String) := do
    let mut out : Array String := #[]
    for l in imps do
      let m := (importOf? l).getD ""
      let l' := match tgt.get? m with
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
      if let some gf := packTarget? dir fam then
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

/-- The directories of checks the verified emitter replaced, which nothing writes now: the local sharing checks, the
completeness glue and the windowed completeness walk. Their files, and their indexes beside them, are removed where an
older run left them. -/
def oldDirs : List System.FilePath := ["LeanVM/Guest/B2C/Shared", "LeanVM/Guest/B2C/CplcFn", "LeanVM/Guest/B2C/Cplw"]

/-- The generated files on disk, with those older runs wrote that nothing writes now. -/
def existing : IO (List System.FilePath) := do
  let gen (pre : String) (n : String) : Bool :=
    let cs := n.toList
    let mid := (cs.drop pre.length).take (cs.length - pre.length - 5)
    -- a module by index (`F12_3`), or a split window's by its function's stable name (`F_<key>_3`)
    cs.take pre.length == pre.toList && cs.reverse.take 5 == ".lean".toList.reverse &&
      ((mid.all fun c => c.isDigit || c == '_') || (mid.head? == some '_' && mid.all fun c => c.isAlphanum || c == '_'))
  let ds ← dataDir.readDir
  let cs ← if ← checkedDir.isDir then checkedDir.readDir else pure #[]
  let ks ← if ← CplK.chainedDir.isDir then CplK.chainedDir.readDir else pure #[]
  -- the main walk's index, which this no longer writes, and the old directories' files and indexes
  let mut old : Array System.FilePath := #[]
  for f in ("LeanVM/Guest/Checked.lean" : System.FilePath) :: oldDirs.map (·.addExtension "lean") do
    if ← f.pathExists then old := old.push f
  for d in oldDirs do
    if ← d.isDir then
      for e in ← d.readDir do
        if e.fileName.endsWith ".lean" then old := old.push e.path
  -- the functions' modules this writes, beside their core IR (`guest-core`)
  let mut fs : Array System.FilePath := #[]
  for root in [fnRoot, packRoot] do
    if ← root.isDir then
      for d in ← root.readDir do
        if ← d.path.isDir then
          for e in ← d.path.readDir do
            if ["Bundle.lean", "Cert.lean", "Code.lean", "Sig.lean", "SharedOk.lean", "CplwOk.lean",
                "Layout.lean", "LayoutOk.lean", "Cplc.lean", "CplcSkFn.lean", "Local.lean"].contains e.fileName ||
                gen "CplcSk" e.fileName || gen "CplcOk" e.fileName || gen "Cplw" e.fileName ||
                gen "W" e.fileName || gen "K" e.fileName || gen "GW" e.fileName || gen "GC" e.fileName || gen "GP" e.fileName ||
                gen "GK" e.fileName || gen "GL" e.fileName || gen "GR" e.fileName || gen "GU" e.fileName ||
                gen "KM" e.fileName || gen "GKM" e.fileName ||
                gen "Cells" e.fileName || gen "Checked" e.fileName || gen "Shared" e.fileName then
              fs := fs.push e.path
  return old.toList ++ fs.toList ++ (ds.toList.filter (fun e => gen "Cert" e.fileName || gen "Plumb" e.fileName ||
      gen "Snaps" e.fileName)).map (·.path) ++
    (cs.toList.filter fun e => gen "F" e.fileName || gen "G" e.fileName || gen "Fn" e.fileName || gen "Pow" e.fileName || gen "Link" e.fileName || gen "Static" e.fileName ||
      gen "LocalPass" e.fileName ||
      gen "X" e.fileName).map (·.path) ++
    (ks.toList.filter fun e => gen "K" e.fileName).map (·.path)

end GuestCert

open GuestCert in
def main (args : List String) : IO UInt32 := do
  -- `--files-done FILE`: FILE written once this program's own files are, before the emitter's modules
  -- (`regen-guest.sh`'s part `cert`, whose readers start then)
  let (filesDone, args) := match args with
    | "--files-done" :: f :: rest => (some f, rest)
    | _ => (none, args)
  let check := args == ["--check"]
  -- `--k`: the soundness certificates and their checks only (`Fn/<name>/`, `Data/Cert`, `Pows`,
  -- `FrameSizes`, `Checked`), the other files left as they are
  let kOnly := args == ["--k"]
  unless args.isEmpty || check || kOnly || args.head? == some "--windows" do
    IO.eprintln "usage: guest-cert [--files-done FILE] [--check | --k] | --windows [j]"
    return 2
  if let .error e := LeanVM.Cli.guestFunctions? then
    IO.eprintln s!"guest-cert: {e}"
    return 1
  unless ← dataDir.isDir do
    IO.eprintln s!"{dataDir} not found: run from lean_vm"
    return 2
  let P ← match Expand.expandProgram Data.guest with
    | .ok P => pure (P.map Core.Fn.renumber)
    | .error e => do IO.eprintln s!"expansion failed: {e}"; return 1
  -- `--windows [j]`: the soundness certificates only, each failing function (or function `j`'s
  -- windows, `(instructions, first statement)`), nothing written
  if args.head? == some "--windows" then
    let fns := LeanVM.Cli.guestFunctions.toArray
    let T := tables LeanVM.Cli.guestFunctions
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
  for (root, pre) in [(fnRoot, "LeanVM.Guest.Fn"), (packRoot, "LeanVM.Guest.Pack")] do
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
  -- The files, written or checked (`--check`)
  let (fs : List (System.FilePath × String)) ← match files P keys armed (fun k => cores.getD k s!"LeanVM.Guest.Fn.«{k}».Core") kOnly with
    | .ok r => pure r
    | .error e => do IO.eprintln s!"certificate failed: {e}"; return 1
  let fs ← match mergePacks fs with
    | .ok fs => pure fs
    | .error e => do IO.eprintln s!"merging packs failed: {e}"; return 1
  let fs := fs.map fun (p, t) => (p, LeanVM.Generated.mark t)
  unless check do
    IO.FS.createDirAll checkedDir
    IO.FS.createDirAll CplK.chainedDir
  let paths := fs.map (·.1)
  let stale := (← existing).filter fun p => !paths.contains p &&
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
    return 1
  unless check do
    IO.println s!"{P.length} certificates in {fs.length} files"
  if kOnly then return 0
  if let some f := filesDone then IO.FS.writeFile f ""
  -- the verified emitter's modules, from the files just written (`scripts/emit/packs.py`)
  (← IO.Process.spawn { cmd := "python3", args := #["-I", "scripts/emit/packs.py"] ++
    (if check then #["--check"] else #[]) }).wait
