module

public import X86.Auto.Cmd

/-!
# `auto_cuts`: a function's cuts from its skeleton

A skeleton (`Skel`) names the cuts a proof needs by what they are in the Rust, never by directive, register or
offset: the `k`th loop head, the return from the call a walk from another cut reaches, an element carved from a
heap range at another cut. `autoCuts` infers every template (`inferAt`, `inferCall`, the carve's aliases by
`aliasCands`) and prunes each loop head by every edge into it (`prune`, with `solveσ` solving a named value kept only
inside a pointer), round after round until nothing changes. `auto_cuts [c₁, …] := sk` adds the templates as
definitions. Untrusted: every edge is decided in the proof.
-/

namespace X86.Auto

open X86.Sym X86.Cfg

@[expose] public section

/-- A cut of the skeleton; cut `0` is the entry, the skeleton's `j`th is cut `j + 1`. -/
inductive CutKind where
  /-- The `k`th loop head (back edges' targets, by address); its heap ranges (`none`: the skeleton's), the named
  values born here with their values at the first edge, element regions `(g, sz, h)` placed here (base ghost `g` a
  named value, heap range `h`), affine forms over the named values the loop steps (`q + 24 j`), preferred as
  locations (at the first edge they may coincide with a named value, `j = 0`), the cuts whose edges into it are
  feasible (the first defines it; `[]`: every walked cut), the named values its loop steps (`none`: `Skel.stepped`). -/
  | head (k : Nat) (heap : Option (List (Sym × Sym)) := none) (init : List (Nat × Sym) := [])
      (elems : List (Nat × Nat × Nat) := []) (forms : List Sym := []) (srcs : List Nat := [])
      (stepped : Option (List Nat) := none)
  /-- Back from the call the walk from cut `src` reaches, its results `res`, its heap ranges (`none`: `src`'s), the
  named values born at the call `born` (ghost, term over `src`'s environment: a value loaded before the call and
  kept in a callee-saved register, e.g. `.un .trunc .W32 (.load 1 72 4)`; the rule's `σ0`), and words the callee
  wrote as results `resM` (region, offset, ghost: a `Vec` header's new pointer after `grow_one`). -/
  | call (src : Nat) (res : List (Reg64 × Nat)) (heap : Option (List (Sym × Sym)) := none)
      (born : List (Nat × Sym) := []) (resM : List (Nat × Nat × Nat) := [])
  /-- Back from the call returning to directive `i` (`callAt`: a call by its callee and source line), from the first
  walked cut whose walk reaches it; results and heap ranges as `.call`. -/
  | callRet (i : Nat) (res : List (Reg64 × Nat)) (heap : Option (List (Sym × Sym)) := none)
      (born : List (Nat × Sym) := []) (resM : List (Nat × Nat × Nat) := [])
  /-- A cut at directive `i` (`lineAt`, `labelAt`), walks stopping there (inside a walk: a join after a store, the
  instruction after a pointer is loaded); inferred as a head is, its fields as `.head`'s. -/
  | stop (i : Nat) (heap : Option (List (Sym × Sym)) := none) (init : List (Nat × Sym) := [])
      (elems : List (Nat × Nat × Nat) := []) (forms : List Sym := []) (srcs : List Nat := [])
      (stepped : Option (List Nat) := none)
  /-- Cut `src` with one more heap range `e` (`At2H.outToHeap`, `At2H.addHeap`), no instruction; walks start here. -/
  | heapAdd (src : Nat) (e : Sym × Sym)
  /-- Cut `src` without its last heap range (`At2H.heapToOut`), no instruction; walks start here. -/
  | heapDrop (src : Nat)
  /-- Cut `src` with an element region of `sz` bytes carved from heap range `h`, its base ghost `g` at address `x`
  (over the named values); walks start here, not at `src`. -/
  | carve (src : Nat) (g : Nat) (x : Sym) (sz : Nat) (h : Nat)
  /-- Cut `src` with two element regions carved at once from heap range `h` (`At2H.carve2S`), base ghosts `g1` and
  `g2` at `x1` and `x2`, of `n1` and `n2` bytes, apart; the template keeps both carves' aliases and element regions.
  Walks start here. -/
  | carve2 (src : Nat) (g1 : Nat) (x1 : Sym) (n1 : Nat) (g2 : Nat) (x2 : Sym) (n2 : Nat) (h : Nat)
  /-- Back from the `nth` call leaf of cut `src`'s walk that returns to directive `i`: one template per source (a
  callee reached from several states, each its own cut), results and heap ranges as `.call`. -/
  | callFrom (src : Nat) (i : Nat) (res : List (Reg64 × Nat)) (heap : Option (List (Sym × Sym)) := none)
      (born : List (Nat × Sym) := []) (resM : List (Nat × Nat × Nat) := []) (nth : Nat := 0)

/-- A function's skeleton: its code, the entry's cut, the named values with their values at the entry, the heap
ranges over the named values (from the first loop head on), the cuts. -/
structure Skel where
  code : List Directive
  jumps : List (Nat × Nat)
  fsz : Nat
  entry : Cut2H
  named : List (Nat × Sym)
  heap : List (Sym × Sym) := []
  /-- Regions every cut after the entry keeps, by base ghost (a caller's buffer), reached by their ghost's value. -/
  regions : List (Nat × Nat) := []
  /-- Ranges `(region, lo, hi)` of those regions every cut after the entry has dirty: what the function or a callee
  writes (a `&mut` header a callee changes, `clim`). -/
  dirty : List (Nat × Nat × Nat) := []
  /-- The named values loops step (`some l`): on an edge from a cut after the entry into a head, every other named
  value is kept as it is (`keepσ`), instead of solved from the leaf (`solveσ` may rebind a loop-invariant value
  located only inside a pointer). `none`: solved. A head's own `stepped` overrides it. -/
  stepped : Option (List Nat) := none
  /-- The directives walks stop at, when not the loop heads and the `.stop` cuts (`some l`): inner loops whose
  frame accesses are indexed by their counter are unrolled by walks that do not stop at their heads. -/
  stopList : Option (List Nat) := none
  /-- The frame's alignment: walks start with its base a multiple of `2 ^ align` (`alS`; `0`: none). A frame with
  aligned vector moves at its offsets takes `fsz` with its base so aligned (`fsz ≡ 8 mod 16` for `align = 4`, the
  calls' return slot then at offset 8). -/
  align : Nat := 0
  /-- Hook: the named values kept as they are on an edge from cut `s` into head `j` (template `A`): `keepAt j s A`
  replaces `keepσ`'s rule (`stepped`). -/
  keepAt : Option (Nat → Nat → Cut2H → List (Nat × Sym)) := none
  /-- Hook: head `j`'s defining edge (`some s`), replacing `defSrc`'s (the edge locating the most named values). -/
  defAt : Option (Nat → Option Nat) := none
  /-- Location hints `(j, regs, words)`: at the skeleton's head or `.stop` `j`, these registers and frame words hold
  these terms, replacing what the defining edge inferred there (values coinciding at the first edge: counters and
  accumulators all zero, `len` equal to `i`). Untrusted like every location: an edge that breaks one prunes it. -/
  locs : List (Nat × List (Reg64 × Sym) × List Write) := []
  /-- Registers forgotten at the skeleton's head or `.stop` `j` (`(j, regs)`): a scratch register holding a named
  value's first value by coincidence (`movl $25, %eax` before the counter's store), which the inference would take as
  its location and then solve the value from on back edges. -/
  unlocs : List (Nat × List Reg64) := []
  /-- On a call edge from a cut after the entry, the named values the source locates are kept as they are (the
  rule's `σ0` then `born ++ Skel.callσ src A`), so a callee-saved register or frame word holding an affine form of one
  (`rounds - 1` after a `decq`) stays in the template. `false`: only `born`. -/
  keepCalls : Bool := false
  /-- Words compared modulo affine forms and ghosts solved from affine words in the inference (`relinEI`,
  `solveσ … words`; the edge decisions always compare them so). `false` keeps the templates of skeletons inferred
  before. -/
  wordsLin : Bool := false
  /-- Bounds `(i, x, B)`: walks from a cut at directive `i` start with `x < B` (`SState.withBound`; the proof's walk is
  `At2H.walkB`), so the inference walks through an indexed loop (`movb (%r9,%r11), %bl` with `r11 < 64`) and infers
  the cuts reached only through it. -/
  bounds : List (Nat × Sym × Nat) := []
  /-- Stack arguments `(a, n)`: `n` words above the return address, the entry region whose base ghost is `a`
  (`entryCutS`); every walk reaches them through the frame's pointer (`stkS`, `stackAl`). -/
  stack : Option (Nat × Nat) := none
  /-- Label regions `(g, label)`: the kept region of base ghost `g` (in `regions`) is the static data at `label`
  (`.rodata`, `entryCutL`); every template places it (`Cut2.labels`). -/
  labels : List (Nat × Label) := []
  /-- Words `(g, off, n, v)` of the kept region of base ghost `g` that every template knows: a static table's bytes,
  or a named value's definition as a load (`defsOf`: `20 := load 1 24 8` is the word at offset 24 of the region of
  ghost `5`, `.var 20`). -/
  known : List (Nat × Nat × Nat × Sym) := []
  /-- Alignments `(g, a)`: walks from a cut keeping the region of base ghost `g` start with its base a multiple of
  `2 ^ a` (a static table read by aligned vector moves). -/
  aligns : List (Nat × Nat) := []
  /-- `Skel.autoBorn` also names a join's path-dependent registers (a head or `.stop` whose sources give a register in
  different forms: a fresh ghost, `init` and `locs`). `false` keeps the hints of skeletons written before. -/
  joins : Bool := false
  cuts : List CutKind

/-- `x` in an increasing list without repetition. -/
def insertN (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertN x ys

/-- A trap's block: `ud2` after the label. -/
def trapAt (code : List Directive) (t : Nat) : Bool := match code[t + 1]? with
  | some (.instr (.regular _ _ .ud2)) => true
  | _ => false

/-- The loop heads: back edges' targets that are not traps, by address. -/
def heads (code : List Directive) (jumps : List (Nat × Nat)) : List Nat :=
  (jumps.filter fun p => p.2 ≤ p.1 && !trapAt code p.2).foldr (fun p acc => insertN p.2 acc) []

/-- The directives walks stop at: the loop heads and the skeleton's `.stop` cuts `extra`. -/
def stopsOf (code : List Directive) (jumps : List (Nat × Nat)) (extra : List Nat) : List Nat :=
  extra.foldr insertN (heads code jumps)

/-- The directive of a label (`".LFoo_3"`); `0` if none. -/
def labelAt (code : List Directive) (l : String) : Nat :=
  (code.findIdx? fun d => match d with
    | .label l' => l' == l
    | _ => false).getD 0

/-- The named values kept as they are. -/
def keepNamed (named : List (Nat × Sym)) : List (Nat × Sym) := named.map fun p => (p.1, .var p.1)

/-- The named values (ghosts 18 and up) a term reads. -/
def ghostsOf : Sym → List Nat
  | .var j => if 18 ≤ j then [j] else []
  | .bin _ _ a b => ghostsOf a ++ ghostsOf b
  | .un _ _ a => ghostsOf a
  | _ => []

/-- The named values a template locates (in a register or a frame word). -/
def locN (c : Cut2H) : List Nat :=
  ((c.regs.map (·.2) ++ c.words.map (·.v)).flatMap ghostsOf).eraseDups

/-- `b` locates every named value `a` does. -/
def locKeeps (a b : Cut2H) : Bool := (locN a).all (locN b).contains

/-! ## Anchors by source location

`X86.Code.Loc.<Fn>` gives `locFiles` and `locs` (`(directive, file, line, column)` where the location changes). A
cut anchored by a source line survives a recompilation that reorders blocks (loop heads by address) as long as the
Rust line stays. -/

/-- The source line of directive `i` (the last location change at or before it), with its file's name. -/
def locAt (files : List String) (locs : List (Nat × Nat × Nat × Nat)) (i : Nat) : Option (String × Nat) :=
  (locs.filter (·.1 ≤ i)).getLast?.map fun q => (files.getD q.2.1 "", q.2.2.1)

/-- The first directive at or after `i` with a nonzero line (a label or line-0 directive has none of its own). -/
def lineAfter (files : List String) (locs : List (Nat × Nat × Nat × Nat)) (i : Nat) : Option (String × Nat) :=
  (locs.find? fun q => i ≤ q.1 && q.2.2.1 != 0).map fun q => (files.getD q.2.1 "", q.2.2.1)

/-- **The loop head at a source line**: the index `k` (for `.head k`) of the first loop head whose first located
instruction is in a file ending with `file`, at `line`; `0` if none (the edges then fail to decide). -/
def headAt (code : List Directive) (jumps : List (Nat × Nat)) (files : List String)
    (locs : List (Nat × Nat × Nat × Nat)) (file : String) (line : Nat) : Nat :=
  ((heads code jumps).findIdx? fun h => match lineAfter files locs h with
    | some (f, l) => f.endsWith file && l == line
    | none => false).getD 0

/-- The label a `call` directive calls. -/
def callLabel? : Directive → Option Label
  | .instr (.regular _ _ (.call (.rel (.sub (.label l) _)))) => some l
  | _ => none

/-- **A call by its callee and source line**: the return directive (for `.callRet`) of the `nth` call, in code order,
to `callee` (a symbol, `X86.Code.F.<Fn>.sym`, or `"malloc"`; `""`: any) whose source line is `file:line` (`line = 0`:
any); `0` if none (the edges then fail to decide). -/
def callAt (code : List Directive) (files : List String) (locs : List (Nat × Nat × Nat × Nat)) (callee : String)
    (file : String := "") (line : Nat := 0) (nth : Nat := 0) : Nat :=
  let hits := (List.range code.length).filter fun i => match code[i]?.bind callLabel? with
    | some l => (callee.isEmpty || l == callee) && (line == 0 || match locAt files locs i with
      | some (f, ln) => f.endsWith file && ln == line
      | none => false)
    | none => false
  (hits[nth]?.map (· + 1)).getD 0

/-- **The entry cut**: the frame (`fsz` bytes from the lowest return-address slot a call pushes, i.e. RSP after the
prologue minus 8 when the function calls, to the caller's return address), the caller's regions `rs` by register
ghost, the return its walk's call (if any) comes back to. -/
def entryCut (code : List Directive) (jumps : List (Nat × Nat)) (fsz : Nat) (rs : List (Nat × Nat))
    (extra : List Nat := []) (stops : Option (List Nat) := none) (align : Nat := 0) : Cut2H :=
  { toCut2 := Cut2.entry fsz rs [] []
      (retOf code jumps (stops.getD (stopsOf code jumps extra)) { toCut2 := Cut2.entry fsz rs [] [] } align) }

/-- The aliases of the first `n` stack words above the return address, through the frame's pointer, into region `r`. -/
def stackAl (fsz r n : Nat) : List (Sym × Nat × Int) :=
  (List.range n).map fun i => (Sym.ptr 0 ((fsz + 8 + 8 * i : Nat) : Int), r, ((8 * i : Nat) : Int))

/-- A walk's start with the stack arguments `(a, n)` reachable, if the cut has the region of base ghost `a`. -/
def stkS (st : Option (Nat × Nat)) (fsz : Nat) (c : Cut2H) (S : SState) : SState := match st with
  | some (a, n) => match c.rs.findIdx? (·.1 == a) with
    | some r => { S with aliases := stackAl fsz r n ++ S.aliases }
    | none => S
  | none => S

/-- **The entry cut with stack arguments**: `entryCut`, the region of base ghost `a` among `rs` holding the `n` words
above the return address, reached through the frame's pointer (`stackAl`, also the entry walk's). -/
def entryCutS (code : List Directive) (jumps : List (Nat × Nat)) (fsz : Nat) (rs : List (Nat × Nat)) (a n : Nat)
    (extra : List Nat := []) (stops : Option (List Nat) := none) (align : Nat := 0) : Cut2H :=
  let al := stackAl fsz ((rs.findIdx? (·.1 == a)).getD 0 + 1) n
  { toCut2 := { Cut2.entry fsz rs [] [] (retOf code jumps (stops.getD (stopsOf code jumps extra))
      { toCut2 := { Cut2.entry fsz rs [] [] with aliases := al } } align) with aliases := al } }

/-- The entry's template with label regions `labs` at base ghosts `a + j` (`entryGL`) and known words `lw`. -/
def Cut2.entryL (fsz : Nat) (rest : List (Nat × Nat)) (labs : List (Label × Nat)) (a : Nat) (lw : List Write)
    (ret : Nat := 0) : Cut2 :=
  { Cut.entry fsz (rest ++ labs.mapIdx fun j q => (a + j, q.2)) ret with
    words := ⟨0, fsz, 8, .var 16⟩ :: lw
    labels := labs.mapIdx fun j q => (q.1, 1 + rest.length + j) }

/-- **The entry cut with label regions** (`.rodata` tables the function reads): `entryCut`, then label `j` of `labs`
a region of base ghost `a + j` (any ghosts no named value uses), its words `lw` known (a table's bytes, by region
index: the labels' regions follow `rs`'s). -/
def entryCutL (code : List Directive) (jumps : List (Nat × Nat)) (fsz : Nat) (rs : List (Nat × Nat))
    (labs : List (Label × Nat)) (a : Nat) (lw : List Write := []) (extra : List Nat := [])
    (stops : Option (List Nat) := none) (align : Nat := 0) : Cut2H :=
  { toCut2 := Cut2.entryL fsz rs labs a lw
      (retOf code jumps (stops.getD (stopsOf code jumps extra)) { toCut2 := Cut2.entryL fsz rs labs a lw } align) }

/-- The words `(g, off, 8, .var j)` of the named values defined as 8-byte loads from a region of the entry `c`
(`j := load r off 8`, region `r` of base ghost `g`), outside the ranges `dirty` (`(r, lo, hi)` by region index):
`Skel.known`. -/
def defsOf (c : Cut2H) (named : List (Nat × Sym)) (dirty : List (Nat × Nat × Nat) := []) :
    List (Nat × Nat × Nat × Sym) :=
  named.filterMap fun p => match p.2 with
    | .load r o 8 => if r == 0 || dirty.any (fun d => d.1 == r && decide (d.2.1 < o + 8) && decide (o < d.2.2))
        then none else (c.rs[r]?).map fun q => (q.1, o, 8, .var p.1)
    | _ => none

/-- The named values' definitions as the entry's known words: `⟨r, off, 8, load r off 8⟩` for `j := load r off 8` (a
word read back as itself, `selfLoadOk`). -/
def selfLoads (named : List (Nat × Sym)) : List Write :=
  (named.filterMap fun p => match p.2 with
    | .load r o 8 => if r == 0 then none else some (⟨r, o, 8, .load r o 8⟩ : Write)
    | _ => none).eraseDups

/-- **The entry cut with definitions** (`entryCut` with `selfLoads named` known, `V.At2H.entryVD`): an edge from it
decides a template word `.var j` of a named value `j := load r off 8` (`defsOf`, `Skel.known`). -/
def entryCutD (code : List Directive) (jumps : List (Nat × Nat)) (fsz : Nat) (rs : List (Nat × Nat))
    (named : List (Nat × Sym)) (extra : List Nat := []) (stops : Option (List Nat) := none) (align : Nat := 0) :
    Cut2H :=
  { toCut2 := Cut2.entry fsz rs [] (selfLoads named)
      (retOf code jumps (stops.getD (stopsOf code jumps extra)) { toCut2 := Cut2.entry fsz rs [] [] } align) }

/-- The bounds a walk from a cut at directive `i` starts with (`Skel.bounds`). -/
def bndS (l : List (Nat × Sym × Nat)) (i : Nat) (S : SState) : SState :=
  l.foldl (fun S q => if q.1 == i then S.withBound q.2.1 q.2.2 else S) S

/-- A carve's template: `A` with region `(g, sz)` at `x` from heap range `h`, its aliases the register forms of
`x + o` at offset `o`, `o = 0, 8, …, sz` (an element read through `base + 16 (j + 1)` with displacement `-16`). -/
def carveTemplate (A : Cut2H) (g : Nat) (x : Sym) (sz h : Nat) : Cut2H :=
  let r := A.rs.length
  let al : List (Sym × Nat × Int) := (List.range (sz / 8 + 1)).flatMap fun i =>
    (aliasCands A.toCut2.S (if i == 0 then x else .bin .add .W64 x (.lit (8 * i)))).map
      fun t => (t, r, ((8 * i : Nat) : Int))
  -- elements of other heap ranges stay placed, with their aliases (`carveOkD`)
  let keep := !A.hregs.isEmpty && A.hregs.all (·.2 != h)
  { A with
    rs := A.rs ++ [(g, sz)]
    hregs := (if keep then A.hregs else []) ++ [(r, h)]
    aliases := ((if keep then A.aliases else []) ++ al).eraseDups }

/-- Two carves' template (`.carve2`): `A` with regions `(g1, n1)` at `x1` and `(g2, n2)` at `x2` from heap range `h`,
both element regions, both carves' aliases (`carveOk2S`). -/
def carveTemplate2 (A : Cut2H) (g1 : Nat) (x1 : Sym) (n1 g2 : Nat) (x2 : Sym) (n2 h : Nat) : Cut2H :=
  let c1 := carveTemplate A g1 x1 n1 h
  let c2 := carveTemplate { A with rs := c1.rs } g2 x2 n2 h
  { c2 with hregs := [(A.rs.length, h), (A.rs.length + 1, h)], aliases := (c1.aliases ++ c2.aliases).eraseDups }

namespace Skel

variable (sk : Skel)

/-- The directives walks stop at. -/
def stops : List Nat := sk.stopList.getD (stopsOf sk.code sk.jumps (sk.cuts.filterMap fun c => match c with
  | .stop i .. => some i
  | _ => none))

/-- Cut `j`'s walk is run (not the source of a carve or a heap change). -/
def walked (j : Nat) : Bool := !(sk.cuts.any fun c => match c with
  | .carve src _ _ _ _ => src == j
  | .carve2 src .. => src == j
  | .heapAdd src _ => src == j
  | .heapDrop src => src == j
  | _ => false)

/-- The alignments `al` (by base ghost) of the regions `c` keeps. -/
def alR (al : List (Nat × Nat)) (c : Cut2H) (S : SState) : SState :=
  al.foldl (fun S q => match c.rs.findIdx? (·.1 == q.1) with
    | some r => S.withAlign r q.2
    | none => S) S

/-- A walk's start at cut `c`: aligned (`align`, `aligns`), the stack arguments reachable (`stack`), the bounds
(`bounds`). The walk files run `sk.startS c`. -/
def startS (c : Cut2H) : SState :=
  bndS sk.bounds c.i (stkS sk.stack sk.fsz c (alR sk.aligns c (alS sk.align c.toCut2.S)))

/-- The leaves of the walk from a cut. -/
def leaves (c : Cut2H) : List Leaf :=
  ((runU sk.code sk.jumps sk.stops c.i (sk.startS c)).getD []).map fun lf =>
    { lf with S := alFold lf.S }

/-- Every heap range the skeleton names. -/
def heaps : List (Sym × Sym) := sk.heap ++ sk.cuts.flatMap fun c => match c with
  | .head _ (some h) _ _ _ _ _ => h
  | .stop _ (some h) _ _ _ _ _ => h
  | .heapAdd _ e => [e]
  | .call _ _ (some h) _ _ => h
  | .callRet _ _ (some h) _ _ => h
  | .callFrom _ _ _ (some h) _ _ _ => h
  | _ => []

/-- The named values that are locations' candidates: not a heap range's ghost whose entry value is a compound
affine form (the slots' base `base + 8 s` is no register's value, though at the entry a pointer has it). -/
def live : List (Nat × Sym) := sk.named.filter fun p =>
  !(sk.heaps.any fun h => h.1 == .var p.1 || h.2 == .var p.1) || (lin p.2).ts.length ≤ 1 && (lin p.2).c == 0

/-- Every named value a cut after the entry keeps: the live entry ones, those born at a head, the results. -/
def kept : List (Nat × Sym) := keepNamed (sk.live ++ sk.cuts.flatMap fun c => match c with
  | .head _ _ init _ _ _ _ => init
  | .stop _ _ init _ _ _ _ => init
  | .call _ res _ born resM => res.map (fun q => (q.2, Sym.var q.2)) ++ born ++ resM.map fun q => (q.2.2, .var q.2.2)
  | .callRet _ res _ born resM | .callFrom _ _ res _ born resM _ =>
    res.map (fun q => (q.2, Sym.var q.2)) ++ born ++ resM.map fun q => (q.2.2, .var q.2.2)
  | .carve _ g x _ _ => [(g, x)]
  | .carve2 _ g1 x1 _ g2 x2 _ _ => [(g1, x1), (g2, x2)]
  | _ => [])

/-- The regions every cut keeps and element regions, each reached through its base ghost. -/
def withRegions (c : Cut2H) (elems : List (Nat × Nat × Nat)) : Cut2H :=
  let rs := c.rs ++ sk.regions ++ elems.map fun e => (e.1, e.2.1)
  let r0 := c.rs.length + sk.regions.length
  let hregs := elems.zipIdx.map fun q => (r0 + q.2, q.1.2.2)
  let al : List (Sym × Nat × Int) :=
    (sk.regions ++ elems.map fun e => (e.1, e.2.1)).zipIdx.map fun q => (.var q.1.1, c.rs.length + q.2, 0)
  let labels := (rs.zipIdx.filterMap fun q => (sk.labels.lookup q.1.1).map (·, q.2))
  let has := fun (w : Write) => c.words.any fun w' => w'.r == w.r && decide (w'.off < w.off + w.n) &&
    decide (w.off < w'.off + w'.n)
  let kn : List Write := sk.known.filterMap fun q => (rs.findIdx? (·.1 == q.1)).bind fun r =>
    let w : Write := ⟨r, q.2.1, q.2.2.1, q.2.2.2⟩
    if has w then none else some w
  { c with
    rs, hregs, aliases := al
    dirty := c.dirty ++ sk.dirty.filter fun d => !c.dirty.contains d
    labels := c.labels ++ labels.filter fun l => !c.labels.contains l
    words := c.words ++ kn }

/-- The identity substitution of the named values `l`. -/
def idσ (l : List Nat) : List (Nat × Sym) := l.map fun v => (v, .var v)

/-- Cut `j` is the entry, or made from it with no instruction run (`.heapAdd`, `.carve`, `.heapDrop`): its edges
give the named values their entry terms (an entry region made a heap element: `.heapAdd 0`, then `.carve 1`). -/
def isEntry : Nat → Bool
  | 0 => true
  | j + 1 => match sk.cuts[j]? with
    | some (.heapAdd src _) | some (.heapDrop src) | some (.carve src _ _ _ _) | some (.carve2 src ..) =>
      if _h : src < j + 1 then isEntry src else false
    | _ => false

/-- The named values at an edge from cut `j`: their values at the entry, else kept. -/
def σE (j : Nat) : List (Nat × Sym) := if sk.isEntry j then sk.named else []

/-- `t` with the named values `σ` gives replaced. -/
def substV (σ : List (Nat × Sym)) : Sym → Sym
  | .var j => (σ.lookup j).getD (.var j)
  | .bin op w a b => .bin op w (substV σ a) (substV σ b)
  | .un op w a => .un op w (substV σ a)
  | t => t

/-- Each register whose leaf value is a form's at the first edge holds that form. -/
def withForms (nm : List (Nat × Sym)) (forms : List Sym) (S : SState) (c : Cut2H) : Cut2H :=
  let pick := fun r => (S.reg r).bind fun v => forms.find? fun f => linEq (substV nm f) v
  { c with regs := (regOrder.filter (· != .rsp)).foldl (fun regs r => match pick r with
      | some f => regs.filter (·.1 != r) ++ [(r, f)]
      | none => regs) c.regs }

/-- Registers and frame words a leaf of a walk from `A` holds as pointers into a region `c` keeps (by base ghost), as
`c`'s. -/
def fixPtrs (A : Cut2H) (S : SState) (c : Cut2H) (only : List Reg64 := regOrder) : Cut2H :=
  let tr : Sym → Option Sym := fun v => match v with
    | .ptr ra o => if ra == 0 then none else (A.rs[ra]?).bind fun q =>
        (c.rs.findIdx? (·.1 == q.1)).map fun rb => Sym.ptr rb o
    | _ => none
  let extra := only.filterMap fun r =>
    if c.regs.any (·.1 == r) then none else (S.reg r).bind fun v => (tr v).map (r, ·)
  let ws := S.mem ++ S.known
  let offs := ((ws.filter fun w => w.r == 0 && w.n == 8).map (·.off)).eraseDups
  let words := offs.filterMap fun o => if c.words.any (·.off == o) then none else match findWrite 0 o ws with
    | some (v, 0) => if (List.range 8).all (fun i => findWrite 0 (o + i) ws == some (v, i)) then
        (tr v).map fun t => (⟨0, o, 8, t⟩ : Write) else none
    | _ => none
  { c with regs := c.regs ++ extra, words := c.words ++ words }

/-- Registers a leaf of a walk from `A` holds as pointers into a region `c` does not keep (an entry region the loop
reaches again as a heap element): the region's base ghost plus the offset, over the named values. -/
def unPtrs (nm : List (Nat × Sym)) (forms : List Sym) (A : Cut2H) (S : SState) (c : Cut2H) : Cut2H :=
  let extra := regOrder.filterMap fun r => if r == .rsp || c.regs.any (·.1 == r) then none else
    match S.reg r with
    | some (.ptr ra o) => if ra == 0 then none else (A.rs[ra]?).bind fun q =>
        if c.rs.any (·.1 == q.1) then none else
        let t := if o == 0 then .var q.1 else .bin .add .W64 (.var q.1) (.lit o.toNat)
        match forms.find? fun f => linEq (substV nm f) (substV nm t) with
        | some f => some (r, f)
        | none => (nameLin nm (keptOf nm) t).map (r, ·)
    | _ => none
  { c with regs := c.regs ++ extra }

/-- Head `j`'s location hints (`Skel.locs`) in place of the inferred registers and words they name. -/
def withLocs (j : Nat) (c : Cut2H) : Cut2H :=
  let rs := sk.locs.flatMap fun q => if q.1 == j then q.2.1 else []
  let ws := sk.locs.flatMap fun q => if q.1 == j then q.2.2 else []
  let clash := fun (w : Write) => ws.any fun w' => w'.r == w.r && decide (w'.off < w.off + w.n) &&
    decide (w.off < w'.off + w'.n)
  let un : List Reg64 := sk.unlocs.flatMap fun q => if q.1 == j then q.2 else []
  let keep := fun (p : Reg64 × Sym) => !(rs.any fun q => q.1 == p.1) && !(un.contains p.1)
  { c with regs := c.regs.filter keep ++ rs, words := c.words.filter (!clash ·) ++ ws }

/-- The named values born at the skeleton's head `j` (its own, so two heads at one directive, a loop unrolled, each
have theirs). -/
def initOf (j : Nat) : List (Nat × Sym) := match sk.cuts[j]? with
  | some (.head _ _ init _ _ _ _) => init
  | some (.stop _ _ init _ _ _ _) => init
  | _ => []

/-- The cuts whose edges into the skeleton's head `j` are feasible (`[]`: all). -/
def srcsOf (j : Nat) : List Nat := match sk.cuts[j]? with
  | some (.head _ _ _ _ _ srcs _) => srcs
  | some (.stop _ _ _ _ _ srcs _) => srcs
  | _ => []

/-- An edge from cut `s` into the skeleton's head `j` is one the proof takes. -/
def feasible (j s : Nat) : Bool := sk.walked s && ((sk.srcsOf j).isEmpty || (sk.srcsOf j).contains s)

/-- The walked cuts before `j + 1` whose walks reach directive `i`. -/
def reaching (cs : List Cut2H) (j i : Nat) : List Nat := (sk.srcsOf j ++ List.range (j + 1)).filter fun s =>
  sk.feasible j s && ((cs[s]?.map fun c => (sk.leaves c).any (·.stop == .at i)).getD false)

/-- A head's defining edge: the reaching cut whose edge locates the most named values in `B`'s inference (`B`
itself was inferred from it), the first among equals. -/
def defSrc (cs : List Cut2H) (j i : Nat) : Option Nat := match sk.defAt with
  | some f => f j
  | none =>
  let rs := sk.reaching cs j i
  let score : Nat → Nat := fun s => match cs[s]? with
    | some c => (((sk.leaves c).find? fun lf : Leaf => lf.stop == Stop.at i).map fun lf : Leaf =>
        (locN (inferAt i sk.fsz (sk.initOf j ++ if sk.isEntry s then sk.live else sk.kept) lf.S)).length).getD 0
    | none => 0
  rs.foldl (fun (b : Option Nat) (s : Nat) => match b with
    | some p => if score p < score s then some s else b
    | none => some s) none

/-- The named values kept on a call edge from cut `src` (template `A`) after the entry (`Skel.keepCalls`). -/
def callσ (src : Nat) (A : Cut2H) : List (Nat × Sym) :=
  if sk.keepCalls && !sk.isEntry src then idσ ((sk.kept.map (·.1)).filter (locN A).contains) else []

/-- Back from the call leaf `lf` of the walk from cut `src` (template `A`). -/
def inferRet (src : Nat) (A : Cut2H) (lf : Leaf) (res : List (Reg64 × Nat)) (heap : Option (List (Sym × Sym)))
    (born : List (Nat × Sym)) (resM : List (Nat × Nat × Nat)) : Option Cut2H := do
  let i ← match lf.stop with
    | .call _ i => some i
    | _ => none
  let nm := born ++ if sk.isEntry src then sk.live else sk.kept
  -- a call keeps only the callee-saved registers
  let c := fixPtrs A lf.S (sk.withRegions (inferCall i sk.fsz nm lf.S res (heap.getD A.heap)) [])
    [.rbx, .rbp, .r12, .r13, .r14, .r15]
  let σ0 := born ++ if sk.isEntry src then sk.named else sk.callσ src A
  let S' := relinEI sk.wordsLin σ0 A.toCut c.toCut lf.S
  let σ := infer σ0 (exOf res resM) A.toCut c.toCut S'
  let isRes := fun (w : Write) => resM.any fun q => q.1 == w.r && q.2.1 == w.off
  let c := { c with words := (c.words.filter fun w => !isRes w && wordOk σ (exOf res resM) A.toCut c.toCut S' w) ++
    (resM.map fun (q : Nat × Nat × Nat) => (⟨q.1, q.2.1, 8, .var q.2.2⟩ : Write)) }
  some { c with ret := retOf sk.code sk.jumps sk.stops c sk.align }

/-- The forms of element regions placed at a head (`elems`): a carve's address `x` for its ghost, so a register
holding it (`rsi` after `addq %r8, %rsi`) locates the ghost. -/
def elemForms (elems : List (Nat × Nat × Nat)) : List (Nat × Sym) :=
  elems.filterMap fun e => sk.cuts.findSome? fun c => match c with
    | .carve _ g x _ _ => if g == e.1 then some (g, x) else none
    | .carve2 _ g1 x1 _ g2 x2 _ _ => if g1 == e.1 then some (g1, x1) else if g2 == e.1 then some (g2, x2) else none
    | _ => none

/-- `c` with each placed element's aliases from its form (`elemForms`): the register forms of `x + 8 i` (`40(%rsi,%r8)`
with `rsi + r8` the element's address), as a carve's. -/
def elemAliases (elems : List (Nat × Nat × Nat)) (c : Cut2H) : Cut2H :=
  let S := c.toCut2.S
  let al : List (Sym × Nat × Int) := (sk.elemForms elems).flatMap fun p =>
    match c.rs.findIdx? (·.1 == p.1), elems.find? (·.1 == p.1) with
    | some r, some e => (List.range (e.2.1 / 8 + 1)).flatMap fun i =>
        (aliasCands S (if i == 0 then p.2 else .bin .add .W64 p.2 (.lit (8 * i)))).filterMap fun t =>
          if t == .var p.1 then none else some (t, r, ((8 * i : Nat) : Int))
    | _, _ => []
  { c with aliases := (c.aliases ++ al).eraseDups }

/-- A head's (or `.stop`'s) template at directive `hd`, from its defining edge. -/
def inferHead (cs : List Cut2H) (j hd : Nat) (heap : Option (List (Sym × Sym))) (init : List (Nat × Sym))
    (elems : List (Nat × Nat × Nat)) (forms : List Sym) (srcs : List Nat) : Option Cut2H := do
  let cand := (srcs ++ List.range (j + 1)).filterMap fun s =>
    if !sk.walked s || !(srcs.isEmpty || srcs.contains s) then none else
    (cs[s]?.bind fun c => (sk.leaves c).find? (·.stop == .at hd)).map fun lf =>
      let nm := init ++ sk.elemForms elems ++ (if sk.isEntry s then sk.live else sk.kept)
      let c := sk.withRegions (inferAt hd sk.fsz nm lf.S (heap := heap.getD sk.heap)) elems
      let c := sk.elemAliases elems c
      let c := match cs[s]? with
        | some A => unPtrs nm forms A lf.S (fixPtrs A lf.S c)
        | none => c
      let c := sk.withLocs j (withForms nm forms lf.S c)
      (s, { c with ret := retOf sk.code sk.jumps sk.stops c sk.align })
  -- the defining edge (`defSrc`): the one locating the most named values (an infeasible edge, e.g. one
  -- skipping an allocation, locates fewer), the first among equals
  let d ← sk.defSrc cs j hd
  (cand.find? (·.1 == d)).map (·.2)

/-- Cut `j + 1`'s template from the current ones `cs` (entry first). -/
def infer1 (cs : List Cut2H) (j : Nat) : CutKind → Option Cut2H
  | .head k heap init elems forms srcs _ => do
    let hd ← (heads sk.code sk.jumps)[k]?
    sk.inferHead cs j hd heap init elems forms srcs
  | .stop i heap init elems forms srcs _ => sk.inferHead cs j i heap init elems forms srcs
  | .call src res heap born resM => do
    let A ← cs[src]?
    let lf ← (sk.leaves A).find? fun lf => match lf.stop with
      | .call _ _ => true
      | _ => false
    sk.inferRet src A lf res heap born resM
  | .callRet i res heap born resM => do
    let src ← (List.range (j + 1)).find? fun s => sk.walked s &&
      ((cs[s]?.map fun c => (sk.leaves c).any fun lf => match lf.stop with
        | .call _ i' => i' == i
        | _ => false).getD false)
    let A ← cs[src]?
    let lf ← (sk.leaves A).find? fun lf => match lf.stop with
      | .call _ i' => i' == i
      | _ => false
    sk.inferRet src A lf res heap born resM
  | .callFrom src i res heap born resM nth => do
    let A ← cs[src]?
    let lf ← ((sk.leaves A).filter fun lf => match lf.stop with
      | .call _ i' => i' == i
      | _ => false)[nth]?
    sk.inferRet src A lf res heap born resM
  | .heapAdd src e => do
    let A ← cs[src]?
    some { A with heap := A.heap ++ [e], hregs := [] }
  | .heapDrop src => do
    let A ← cs[src]?
    some { A with heap := A.heap.dropLast, hregs := [] }
  | .carve src g x sz h => do
    let A ← cs[src]?
    let c := carveTemplate A g x sz h
    some { c with ret := retOf sk.code sk.jumps sk.stops c sk.align }
  | .carve2 src g1 x1 n1 g2 x2 n2 h => do
    let A ← cs[src]?
    let c := carveTemplate2 A g1 x1 n1 g2 x2 n2 h
    some { c with ret := retOf sk.code sk.jumps sk.stops c sk.align }

/-- The named values head `j` steps: its own `stepped`, else the skeleton's. -/
def steppedOf (j : Nat) : Option (List Nat) := match sk.cuts[j]? with
  | some (.head _ _ _ _ _ _ (some st)) => some st
  | some (.stop _ _ _ _ _ _ (some st)) => some st
  | _ => sk.stepped

/-- On an edge from cut `s` (after the entry) into the skeleton's head `j`: the named values kept as they are (every
kept one `A` locates but the stepped and the born, `steppedOf`). The proof's edge decision takes the same `σ0`
(`idσ [..]`). -/
def keepσ (j s : Nat) (A : Cut2H) : List (Nat × Sym) := match sk.keepAt with
  | some f => f j s A
  | none => match sk.steppedOf j with
  | some st => if sk.isEntry s then [] else
    idσ ((sk.kept.map (·.1)).filter fun v => !st.contains v && !(sk.initOf j).any (·.1 == v) && (locN A).contains v)
  | none => []

/-- A loop head pruned by every edge into it from a walked cut. -/
def prune1 (cs : List Cut2H) (j : Nat) (B : Cut2H) : Cut2H :=
  let d := sk.defSrc cs j B.i
  (List.range cs.length).foldl (fun B s =>
    if !sk.feasible j s then B else match cs[s]? with
      | some A => (sk.leaves A).foldl (fun B lf =>
        if lf.stop == .at B.i then
          let B' := prune (sk.σE s ++ (if d == some s then sk.initOf j else []) ++ sk.keepσ j s A) A B lf.S sk.wordsLin
          -- an edge whose leaf leaves a named value nowhere is infeasible (the proof refutes it): skipped
          if (sk.srcsOf j).isEmpty && !locKeeps B B' then B else B' else B) B
      | none => B) B

/-- Two templates agree. -/
def cutEq (a b : Cut2H) : Bool :=
  a.i == b.i && a.rs == b.rs && a.regs == b.regs && a.words == b.words && a.aliases == b.aliases && a.ret == b.ret &&
    a.heap == b.heap && a.hregs == b.hregs && a.dirty == b.dirty

/-- One round: each cut inferred from the templates before it, each loop head pruned by its edges, the other cuts
inferred again from the pruned heads. -/
def round (cs : List Cut2H) : List Cut2H :=
  let cs1 := sk.cuts.zipIdx.foldl (fun acc q => acc.set (q.2 + 1) ((sk.infer1 acc q.2 q.1).getD sk.entry)) cs
  let cs2 := sk.cuts.zipIdx.foldl (fun acc q => match q.1 with
    | .head .. | .stop .. => acc.set (q.2 + 1) (sk.prune1 cs1 q.2 (acc[q.2 + 1]?.getD sk.entry))
    | _ => acc) cs1
  sk.cuts.zipIdx.foldl (fun acc q => match q.1 with
    | .head .. | .stop .. => acc
    | _ => acc.set (q.2 + 1) ((sk.infer1 acc q.2 q.1).getD sk.entry)) cs2

/-- Rounds until nothing changes. -/
def fix : Nat → List Cut2H → List Cut2H
  | 0, cs => cs
  | n + 1, cs => let cs' := sk.round cs; if (cs'.zip cs).all fun p => cutEq p.1 p.2 then cs else fix n cs'

end Skel

/-- The skeleton's `.call` and `.callRet` cuts (numbered from the entry's `0`) whose source walk reaches their call
by leaves whose templates differ (a callee-saved register or a word set differently on two paths): `inferRet` takes
the first such leaf. `cs` the templates, the entry's first. -/
def Skel.ambiguous (sk : Skel) (cs : List Cut2H) : List Nat :=
  let check := fun (src : Nat) (sel : Nat → Bool) (res : List (Reg64 × Nat)) (heap : Option (List (Sym × Sym)))
      (born : List (Nat × Sym)) (resM : List (Nat × Nat × Nat)) => match cs[src]? with
    | some A =>
      let lvs := (sk.leaves A).filter fun lf => match lf.stop with
        | .call _ i => sel i
        | _ => false
      let ts := lvs.filterMap fun lf => sk.inferRet src A lf res heap born resM
      match ts with
      | t :: rest => !(rest.all fun t' => Skel.cutEq t t')
      | [] => false
    | none => false
  (sk.cuts.zipIdx.filter fun q => match q.1 with
    | .call src res heap born resM =>
      let i0 := (cs[src]?.bind fun A => (sk.leaves A).findSome? fun lf => match lf.stop with
        | .call _ i => some i
        | _ => none).getD 0
      check src (· == i0) res heap born resM
    | .callRet i res heap born resM => match (List.range (q.2 + 1)).find? (fun s => sk.walked s &&
        ((cs[s]?.map fun c => (sk.leaves c).any fun lf => match lf.stop with
          | .call _ i' => i' == i
          | _ => false).getD false)) with
      | some src => check src (· == i) res heap born resM
      | none => false
    | _ => false).map (·.2 + 1)

/-- A term reads memory. -/
def hasLoad : Sym → Bool
  | .load .. | .loadx .. => true
  | .bin _ _ a b => hasLoad a || hasLoad b
  | .un _ _ a => hasLoad a
  | .tern _ _ a b c => hasLoad a || hasLoad b || hasLoad c
  | .ite _ a b => hasLoad a || hasLoad b
  | _ => false

/-- The skeleton's cuts (by index in `cuts`) whose location hints hold a load (`addAutoCuts` rejects them). -/
def Skel.loadHints (sk : Skel) : List Nat :=
  (sk.locs.filter fun q => q.2.1.any (hasLoad ·.2) || q.2.2.any (hasLoad ·.v)).map (·.1)

/-- **The cuts of a skeleton**, the entry's excluded. -/
def autoCuts (sk : Skel) : List Cut2H :=
  (sk.fix 8 (sk.entry :: sk.cuts.map fun _ => sk.entry)).drop 1

end

open Lean Elab Command

/-- Adds each cut of `cs` under its name. -/
public meta def addCuts (names : List Name) (cs : List Cut2H) : CommandElabM Unit := do
  unless names.length == cs.length do throwError "auto_cuts: {names.length} names for {cs.length} cuts"
  for (n, c) in names.zip cs do addCut n c

/-- `auto_cuts_from [c₁, …, cₙ] := cs`: the templates `cs` (a `List Cut2H` computed by a custom inference), as the
definitions `c₁ … cₙ`. Every use is checked: each edge the proof takes is a kernel decision. -/
syntax (name := autoCutsFrom) "auto_cuts_from " "[" ident,* "]" " := " term : command

macro_rules
  | `(auto_cuts_from [$ns,*] := $t) => do
    let names := ns.getElems.toList.map (·.getId)
    `(#eval show Lean.Elab.Command.CommandElabM Unit from X86.Auto.addCuts $(quote names) ($t))

/-- `auto_cuts [c₁, …, cₙ] := sk`: the templates of the skeleton `sk`'s cuts, as the definitions `c₁ … cₙ`. -/
syntax (name := autoCutsCmd) "auto_cuts " "[" ident,* "]" " := " term : command

/-- Adds the templates `cs`, after checking no call cut is ambiguous (`amb`, `Skel.ambiguous`). -/
public meta def addAutoCuts (names : List Name) (cs : List Cut2H) (amb : List Nat) (lds : List Nat := []) :
    CommandElabM Unit := do
  unless lds.isEmpty do
    throwError "auto_cuts: the location hints (`locs`) of cuts {lds} hold a load, which no edge can check (it is \
      pruned): name the value (`init := [(g, .load r o 8)]` with `locs` `(reg, .var g)`, or `born` on a call), or \
      give its definition as a known word (`Skel.known`, `defsOf`)"
  unless amb.isEmpty do
    throwError "auto_cuts: call cuts {amb} are reached by leaves whose templates differ (a callee-saved register or \
      word set differently on two paths); split the paths (`.callFrom src i` per source, `.callRet` by source \
      line, a `.stop` before the call) or name the value (`born`)"
  addCuts names cs

macro_rules
  | `(auto_cuts [$ns,*] := $t) => do
    let names := ns.getElems.toList.map (·.getId)
    `(#eval show Lean.Elab.Command.CommandElabM Unit from
      let sk := $t
      let cs := X86.Auto.autoCuts sk
      X86.Auto.addAutoCuts $(quote names) cs (sk.ambiguous (sk.entry :: cs)) sk.loadHints)

end X86.Auto
