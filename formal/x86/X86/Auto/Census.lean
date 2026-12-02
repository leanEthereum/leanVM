module

public import X86.Auto.Why
public import X86.Auto.BornInfer
public meta import X86.Auto.Why
public meta import X86.Auto.BornInfer

/-!
# `auto_census`: a skeleton's cuts discovered, every walk and edge decision evaluated

For `scripts/auto/gen_fn.py`. `auto_discover x base g0 extra` grows a skeleton from its entry (`Census.discover`):
every loop head or `.stop` a walk reaches becomes a cut (`.head k`, `.stop i`, in the order walks reach them, so a
head's defining edge is listed before it), every call leaf a `.callFrom` cut (its results the registers `x.resOf`
gives for its return directive, fresh ghosts from `x.gR`); a call gets a `.stop` when a walk reaches two different
calls (one return address per walk), each `DIV` one (its walk starts after it, `At2H.div`), and the walks of the
pruned templates (`autoCuts`) are walked again until they reach no cut the skeleton lacks. It prints the cuts as
Lean. `auto_census x sk0 g0` runs `Skel.autoBorn` and `autoCuts` on a skeleton and prints, per walk, each leaf's
state index (as `auto_walk` numbers them), its stop, the edge decision a proof would take with its value, and the
first failing conjuncts (`Why.lean`). Untrusted diagnostics: the generated files decide every edge again with
`decide +kernel`.
-/

namespace X86.Auto.Census

open X86.Sym X86.Cfg

@[expose] public section

/-- A cut's name in the generated files. -/
def cutN (j : Nat) : String := if j == 0 then "cE" else s!"c{j}"

/-- A walk's name in the generated files. -/
def walkN (j : Nat) : String := if j == 0 then "wE" else s!"w{j}"

/-- The last component of a constructor's `repr` (`X86.Sym.BinOp.add` to `add`). -/
def lastC (s : String) : String := ((s.splitOn ".").getLast?.getD s)

/-- A register as Lean (`.rax`). -/
def regL (r : Reg64) : String := "." ++ lastC (reprStr r)

/-- A string on one line. -/
def oneLine (s : String) : String := s.map fun c => if c == '\n' then ' ' else c

/-- A term as Lean source, opened `X86.Sym`. -/
def symL : Sym → String
  | .lit n => s!"(.lit {n})"
  | .var i => s!"(.var {i})"
  | .reg r => s!"(.reg {regL r})"
  | .ptr r o => s!"(.ptr {r} ({o}))"
  | .load r o n => s!"(.load {r} {o} {n})"
  | .bin op w a b => s!"(.bin .{lastC (reprStr op)} .{lastC (reprStr w)} {symL a} {symL b})"
  | t => s!"({oneLine (reprStr t)})"

/-- A list as Lean source. -/
def listL {α : Type} (f : α → String) (l : List α) : String := "[" ++ ", ".intercalate (l.map f) ++ "]"

/-- A substitution as Lean source. -/
def σL (σ : List (Nat × Sym)) : String := listL (fun q => s!"({q.1}, {symL q.2})") σ

/-- Results as Lean source. -/
def resL (res : List (Reg64 × Nat)) : String := listL (fun q => s!"({regL q.1}, {q.2})") res

/-- Word results as Lean source. -/
def resML (r : List (Nat × Nat × Nat)) : String := listL (fun q => s!"({q.1}, {q.2.1}, {q.2.2})") r

/-- A head's sources as Lean source (none when empty). -/
def srcsL (l : List Nat) : String := if l.isEmpty then "" else s!" (srcs := {l})"

/-- A skeleton cut as Lean source (the kinds `discover` makes, with their non-default fields). -/
def cutKindL : CutKind → String
  | .head k _ _ _ _ srcs _ => s!".head {k}" ++ srcsL srcs
  | .stop i _ _ _ _ srcs _ => s!".stop {i}" ++ srcsL srcs
  | .callFrom s i res _ _ _ n => s!".callFrom {s} {i} {resL res}" ++ (if n == 0 then "" else s!" (nth := {n})")
  | .call s res _ _ _ => s!".call {s} {resL res}"
  | .callRet i res _ _ _ => s!".callRet {i} {resL res}"
  | .heapAdd s _ => s!".heapAdd {s} _"
  | .heapDrop s => s!".heapDrop {s}"
  | .carve s g _ _ _ => s!".carve {s} {g} _"
  | .carve2 s .. => s!".carve2 {s} _"

/-- The directive a head or `.stop` cut stops walks at. -/
def kindDir (sk : Skel) : CutKind → Option Nat
  | .head k .. => (heads sk.code sk.jumps)[k]?
  | .stop i .. => some i
  | _ => none

/-- What the discovery needs beside the skeleton: each call's result registers by return directive, the `DIV`s by
directive (a cut stops before each; its walk starts after it, in `divState`'s state), the first result ghost, the loop
heads walks do not stop at (a stack probe's). -/
structure Ctx where
  resOf : List (Nat × List Reg64) := []
  divs : List (Nat × Width × Reg64) := []
  gR : Nat := 2000
  excl : List Nat := []
  allSrcs : Bool := false

/-- A walk's start at cut `c`: after the `DIV` when `c` sits at one (`At2H.div`), else `sk.startS c`. -/
def startOf (x : Ctx) (sk : Skel) (c : Cut2H) : Option (Nat × SState) :=
  match x.divs.find? (·.1 == c.i) with
  | some (_, w, r) => (divState w r c.toCut2.S).map (c.i + 1, ·)
  | none => some (c.i, sk.startS c)

/-- The raw leaves of the walk from a cut, as `auto_walk` runs it (`sk.startS`, no `alFold`). -/
def rawLeaves (x : Ctx) (sk : Skel) (c : Cut2H) : Option (List Leaf) := do
  let (i, S) ← startOf x sk c
  runU sk.code sk.jumps sk.stops i S

/-- The return directive of a call leaf. -/
def callRetOf : Stop → Option Nat
  | .call _ i => some i
  | _ => none

/-- How many leaves before position `p` call returning to `i`. -/
def nthCall (lvs : List Leaf) (p i : Nat) : Nat :=
  ((lvs.take p).filter fun lf => callRetOf lf.stop == some i).length

/-- The skeleton cut (index into `cuts`) that is a head or `.stop` at directive `i`. -/
def atCut (sk : Skel) (i : Nat) : Option Nat := sk.cuts.findIdx? fun c => kindDir sk c == some i

/-- The skeleton cut back from the `n`th call leaf of cut `s`'s walk returning to `i`. -/
def callCut (sk : Skel) (s i n : Nat) : Option Nat := sk.cuts.findIdx? fun c => match c with
  | .callFrom s' i' _ _ _ _ n' => s' == s && i' == i && n' == n
  | _ => false

/-- The cuts the walk from cut `idx` (template `c`) reaches that the skeleton lacks, appended. -/
def extend (x : Ctx) (sk : Skel) (c : Cut2H) (g idx : Nat) : Skel × Nat × List CutKind := Id.run do
  if !sk.walked idx then return (sk, g, [])
  let some lvs := rawLeaves x sk c | return (sk, g, [])
  let mut sk := sk
  let mut g := g
  let mut added : List CutKind := []
  for (lf, p) in lvs.zipIdx do
    let add : Option CutKind := match lf.stop with
      | .at i => if (atCut sk i).isSome then none else
          some (match (heads sk.code sk.jumps).idxOf? i with
            | some k => .head k
            | none => .stop i)
      | .call _ i =>
        let n := nthCall lvs p i
        if (callCut sk idx i n).isSome then none else
        let rs := (x.resOf.lookup i).getD []
        some (.callFrom idx i (rs.zipIdx.map fun q => (q.1, g + q.2)) none [] [] n)
      | _ => none
    if let some k := add then
      if let .callFrom _ _ rs .. := k then g := g + rs.length
      sk := { sk with cuts := sk.cuts ++ [k] }
      added := added ++ [k]
  return (sk, g, added)

/-- The breadth-first discovery from the entry, walks stopping at `stops`, each new cut's template from those before
it (no pruning). -/
def bfs (x : Ctx) (base : Skel) (stops : List Nat) (g fuel : Nat) : Skel × Nat :=
  let sk0 := { base with cuts := [], stopList := some stops }
  let rec go : Nat → Skel → List Cut2H → Nat → Nat → Skel × Nat
    | 0, sk, _, g, _ => (sk, g)
    | f + 1, sk, cs, g, idx => match cs[idx]? with
      | none => (sk, g)
      | some c =>
        let (sk', g', added) := extend x sk c g idx
        let cs' := added.foldl (fun cs k => cs ++ [(sk'.infer1 cs (cs.length - 1) k).getD sk'.entry]) cs
        go f sk' cs' g' (idx + 1)
  go fuel sk0 [base.entry] g 0

/-- The call directives (each the one before its return directive) of walks reaching two different calls. -/
def multiCalls (x : Ctx) (sk : Skel) (cs : List Cut2H) : List Nat :=
  ((List.range cs.length).flatMap fun j => match cs[j]?.bind (rawLeaves x sk ·) with
    | some lvs =>
      let rets := (lvs.filterMap fun lf => callRetOf lf.stop).eraseDups
      if 1 < rets.length then rets.map (· - 1) else []
    | none => []).eraseDups

/-- The final templates (`autoCuts`, after `autoBorn` from `g0` when `born`), the entry's first. -/
def finalCuts (sk : Skel) (g0 : Nat) (born : Bool := false) : Skel × List Cut2H :=
  let sk' := if born then sk.autoBorn g0 else sk
  (sk', sk'.entry :: autoCuts sk')

/-- Cuts the final templates' walks reach that the skeleton lacks, appended (rounds until none). -/
def close (x : Ctx) (sk : Skel) (g g0 : Nat) : Nat → Skel × Nat
  | 0 => (sk, g)
  | f + 1 =>
    let (skB, cs) := finalCuts sk g0
    let (g', added) := (List.range cs.length).foldl (fun (acc : Nat × List CutKind) j => match cs[j]? with
      | some c =>
        let (_, g', new) := extend x { skB with cuts := skB.cuts ++ acc.2 } c acc.1 j
        (g', acc.2 ++ new)
      | none => acc) (g, [])
    if added.isEmpty then (sk, g) else close x { sk with cuts := sk.cuts ++ added } g' g0 f

/-- Each head and `.stop` with its sources: every walked cut whose walk (over the pruned templates) reaches it,
so that `prune` takes every edge into it (no edge skipped as infeasible). -/
def withSrcs (x : Ctx) (sk : Skel) (g0 : Nat) : Skel :=
  let cs := (finalCuts sk g0).2
  let reach := fun (i : Nat) => (List.range cs.length).filter fun s => sk.walked s &&
    ((cs[s]?.bind (rawLeaves x sk ·)).map fun lvs => lvs.any (·.stop == .at i)).getD false
  { sk with cuts := sk.cuts.map fun c => match c with
    | .head k h i e f _ st => match kindDir sk c with
      | some d => .head k h i e f (reach d) st
      | none => c
    | .stop d h i e f _ st => .stop d h i e f (reach d) st
    | _ => c }

/-- **The discovered skeleton**: rounds of `bfs` and `close`, each adding a `.stop` at the calls of walks reaching two
(and before each `DIV`); the skeleton with `stopList` only when some heads are excluded, and the next result ghost. -/
def discover (x : Ctx) (base : Skel) (g0 : Nat) (extra0 : List Nat := []) (rounds : Nat := 4) : Skel × Nat :=
  let hs := (heads base.code base.jumps).filter (!x.excl.contains ·)
  let fin := fun (extra : List Nat) =>
    let stops := (extra ++ x.divs.map (·.1)).foldr insertN hs
    let (sk, g) := bfs x base stops x.gR 100000
    let sk := { sk with stopList := if x.excl.isEmpty then none else some stops }
    close x sk g g0 3
  let rec go : Nat → List Nat → Skel × Nat
    | 0, extra => fin extra
    | f + 1, extra =>
      let (sk, g) := fin extra
      let more := (multiCalls x sk (finalCuts sk g0).2).filter (!extra.contains ·)
      if more.isEmpty then (sk, g) else go f (extra ++ more)
  let (sk, g) := go rounds extra0
  if x.allSrcs then (withSrcs x sk g0, g) else (sk, g)

/-- The regions a leaf writes besides the frame (`retOkW`'s `ws`). -/
def wsOf (A : Cut2H) (S : SState) : List Nat :=
  ((A.dirty ++ limOf S).map (·.1)).eraseDups.filter (· != 0)

/-- A state's name: `wX.Sk` as `auto_walk` numbers the distinct states. -/
def stName (j : Nat) (lvs : List Leaf) (S : SState) : String :=
  let st := lvs.foldl (fun (acc : List SState) lf => if acc.contains lf.S then acc else acc ++ [lf.S]) []
  s!"{walkN j}.S{(st.idxOf? S).getD 0}"

/-- The callee-saved registers as at the entry. -/
def savedOk (S : SState) : Bool :=
  [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all fun r => S.reg r == some (.var r.idx)

/-- The value of each register at a leaf, as Lean source (for a stuck leaf). -/
def regsL (S : SState) : String :=
  " ".intercalate (regOrder.filterMap fun r => (S.reg r).map fun v => s!"{lastC (reprStr r)}={symL v}")

/-- Cut `j`'s census lines: per leaf of its walk, its decision and value. -/
def cutLines (x : Ctx) (sk : Skel) (cs : List Cut2H) (j : Nat) : List String := Id.run do
  let some A := cs[j]? | return []
  if !sk.walked j then return [s!"WALK {j} unwalked"]
  let some lvs := rawLeaves x sk A | return [s!"WALK {j} none"]
  let al := fun (S : SState) => if sk.align == 0 then S else alFold S
  let alT := fun (s : String) => if sk.align == 0 then s else s!"(alFold {s})"
  let mut out := [s!"WALK {j} leaves={lvs.length}"]
  for (lf, p) in lvs.zipIdx do
    let S := al lf.S
    let sn := alT (stName j lvs lf.S)
    let line : String := match lf.stop with
      | .at i => match atCut sk i with
        | some jj =>
          let B := (cs[jj + 1]?).getD sk.entry
          let σ0 := sk.σE j ++ (if sk.defSrc cs jj i == some j then sk.initOf jj else []) ++ sk.keepσ jj j A
          let ok := nextOkHD σ0 A B S
          let why := if ok then [] else ((whyNextOkHD σ0 A B S).take 3).map oneLine
          s!"LEAF {j} {p} at {i} -> {jj + 1} ok={ok} dec=nextOkHD {σL σ0} {cutN j} {cutN (jj + 1)} {sn}" ++
            (if why.isEmpty then "" else " WHY " ++ " | ".intercalate why)
        | none => s!"LEAF {j} {p} at {i} -> none ok=false"
      | .call l i =>
        let n := nthCall lvs p i
        match callCut sk j i n with
        | some jj =>
          let B := (cs[jj + 1]?).getD sk.entry
          let (res, born, resM) := match sk.cuts[jj]? with
            | some (.callFrom _ _ res _ born resM _) => (res, born, resM)
            | _ => ([], [], [])
          let σ0 := born ++ if sk.isEntry j then sk.named else sk.callσ j A
          let S' := relinE σ0 A.toCut B.toCut S
          let o := match S.reg .rsp with
            | some (.ptr 0 o) => o.toNat
            | _ => 0
          let (ok, why, dec) := if sk.align == 0 then
              (callOk2H σ0 res resM A B S' (limOf S) [], whyCallOk2H σ0 res resM A B S' (limOf S) [],
                s!"callOk2H {σL σ0} {resL res} {resML resM} {cutN j} {cutN (jj + 1)} " ++
                s!"(relinE {σL σ0} {cutN j}.toCut {cutN (jj + 1)}.toCut {sn}) (limOf {sn}) []")
            else
              (callOkOL σ0 sk.fsz o res resM A B S [(0, 0, o)], whyCallOkOL σ0 sk.fsz o res resM A B S [(0, 0, o)],
                s!"callOkOL {σL σ0} {sk.fsz} {o} {resL res} {resML resM} {cutN j} {cutN (jj + 1)} {sn} [(0, 0, {o})]")
          let why := if ok then [] else (why.take 3).map oneLine
          s!"LEAF {j} {p} call {i} {l} -> {jj + 1} ok={ok} dec={dec}" ++
            (if why.isEmpty then "" else " WHY " ++ " | ".intercalate why)
        | none => s!"LEAF {j} {p} call {i} {l} -> none ok=false"
      | .ret a =>
        let ws := wsOf A S
        let ok := retOkW sk.fsz A S (.var 16) ws
        let parts := s!"exit={exitOk sk.fsz A.toCut S (.var 16) (limOf S)} r0={A.rs[0]? == some (17, sk.fsz + 8)}" ++
          s!" foot={footIn A sk.fsz ((A.dirty ++ limOf S).filter fun q => !ws.contains q.1)} a={symL a}"
        s!"LEAF {j} {p} ret ok={ok} dec=retOkW {sk.fsz} {cutN j} {sn} (.var 16) {ws} {if ok then "" else parts}"
      | .out l =>
        let ok := limOf S == [] && S.reg .rsp == some (.ptr 0 (sk.fsz : Nat)) && savedOk S
        s!"LEAF {j} {p} out {l} ok={ok} lim={(limOf S).length} rsp={((S.reg .rsp).map symL).getD "none"} " ++
          s!"saved={savedOk S}"
      | .stuck i =>
        let trap := match sk.code[i]? with
          | some (.instr (.regular _ _ .ud2)) => true
          | _ => false
        if trap then s!"LEAF {j} {p} trap {i}" else s!"LEAF {j} {p} stuck {i} REGS {regsL S}"
    out := out ++ [line]
  return out

/-- The census of a discovered skeleton `sk0` (autoBorn from `g0`): the cuts' kinds and templates' directives,
fallbacks (a template the inference could not make: the entry's), then every walk's leaves. -/
def lines (x : Ctx) (sk0 : Skel) (g0 : Nat) (born : Bool := true) : List String :=
  let sk := if born then sk0.autoBorn g0 else sk0
  let cs := sk.entry :: autoCuts sk
  let kinds := sk.cuts.zipIdx.map fun q =>
    let fb := match q.1 with
      | .head .. | .stop .. | .call .. | .callRet .. | .callFrom .. =>
        (cs[q.2 + 1]?.map fun (c : Cut2H) => c.i == sk.entry.i).getD true
      | _ => false
    s!"CUT {q.2 + 1} i={(cs[q.2 + 1]?.map fun (c : Cut2H) => c.i).getD 0} fb={fb} {cutKindL q.1}"
  kinds ++ (List.range cs.length).flatMap (cutLines x sk cs)

end

open Lean Elab Command in
/-- Prints the census lines between markers. -/
public meta def showCensus (ls : List String) : CommandElabM Unit := do
  logInfo m!"CENSUS-BEGIN\n{"\n".intercalate ls}\nCENSUS-END"

/-- `auto_discover x base g0 extra`: the discovered skeleton's cuts as Lean (`SK0 [...]`), the next result ghost and
the walks' stops when some heads are excluded. -/
syntax (name := autoDiscoverCmd) "auto_discover " term:max term:max term:max term:max : command

macro_rules
  | `(auto_discover $x $b $g $e) => `(#eval show Lean.Elab.Command.CommandElabM Unit from
      let d := X86.Auto.Census.discover $x $b $g $e
      X86.Auto.Census.showCensus
        [s!"SK0 {X86.Auto.Census.listL X86.Auto.Census.cutKindL d.1.cuts}", s!"G0 {d.2}",
          s!"STOPS {d.1.stopList}"])

/-- `auto_census x sk0 g0`: the census of a skeleton (`Census.lines`). -/
syntax (name := autoCensusCmd) "auto_census " term:max term:max term:max : command

macro_rules
  | `(auto_census $x $s $g) => `(#eval show Lean.Elab.Command.CommandElabM Unit from
      X86.Auto.Census.showCensus (X86.Auto.Census.lines $x $s $g))

end X86.Auto.Census
