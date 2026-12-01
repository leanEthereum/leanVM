module

public import X86.Auto.RulesHD
public import X86.Auto.AlignJ
public import X86.Auto.Outer
public import X86.Auto.Cuts
public meta import X86.Auto.RulesHD
public meta import X86.Auto.AlignJ
public meta import X86.Auto.Outer
public meta import X86.Auto.Cuts

/-!
# Why an edge decision is false

`auto_why e`, `e` one of `whyAt sk A B (whyNextOkHD σ0 A B)` (the leaves from the skeleton's walk),
`whyNextOkHD σ0 A B S`, `whyCallOk2H σ0 res resM A B S lim clim`,
`whyCallOkOL σ0 fsz o res resM A B S clim`, `whyCallOkO σ0 fsz res resM A B S clim`, prints each conjunct of
`nextOkHD`/`callOk2H`/`callOkOL`/`callOkO` that fails, with what it compared: a register or word of `B` and what the
leaf holds there, a range no dirty range covers, the heaps (a range `B` drops: a `.heapDrop` cut before it), the
ghosts `infer` bound. Untrusted diagnostics: nothing here is used by a proof.
-/

namespace X86.Auto

open X86.Sym X86.Cfg

@[expose] public section

/-- The leaf's value of the word `w` would read: the write holding its first byte. -/
def leafWord (S : SState) (w : Write) : String := reprStr (findWrite w.r w.off (S.mem ++ S.known))

/-- `[s]` when `b` fails. -/
def failIf (b : Bool) (s : String) : List String := if b then [] else [s]

/-- The heaps compared: `B`'s rewritten against `A`'s. -/
def whyHeap (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut2H) (bh ah : List (Sym × Sym)) : List String :=
  failIf (hsub σ ex A.toCut B.toCut bh ah) <|
    s!"heap: B's {reprStr bh} is not A's {reprStr ah}" ++
      (if bh.length < ah.length then " (B drops A's last ranges: a `.heapDrop` cut before B, `At2H.heapDropJ`)"
       else if ah.length < bh.length then " (B adds ranges: a `.heapAdd` cut, or the call's fresh blocks)" else "")

/-- The failing conjuncts of `edgeOk2H`. -/
def whyEdge2H (σ0 : List (Nat × Sym)) (A B : Cut2H) (p : Nat) (S : SState) (lim : List (Nat × Nat × Nat)) :
    List String :=
  let σ := infer σ0 [] A.toCut B.toCut S
  failIf (σ.all fun q => decide (18 ≤ q.1)) s!"infer binds a fixed ghost (below 18): {reprStr σ}" ++
  (B.regs.filter (!regOk σ [] A.toCut B.toCut S ·)).map (fun q =>
    s!"register {reprStr q.1} := {reprStr q.2}: the leaf holds {reprStr (S.reg q.1)}") ++
  (B.words.filter (!wordOk σ [] A.toCut B.toCut S ·)).map (fun w =>
    s!"word (region {w.r}, offset {w.off}, {w.n} bytes) := {reprStr w.v}: the leaf holds {leafWord S w}") ++
  failIf (inherits σ [] A.toCut B.toCut p) s!"regions: B's first {p} are not distinct regions of A, no larger" ++
  failIf (writesWithin S lim) "writes outside `lim`" ++
  ((A.dirty ++ lim).filter (!coveredH σ [] A B ·)).map (fun q =>
    s!"range {reprStr q} (region, lo, hi) neither in B's dirty ranges nor in an element region of A") ++
  failIf (bornOk σ [] A.toCut2 B.toCut2 p) "born regions" ++ failIf (labelsOk σ [] A.toCut2 B.toCut2) "labels" ++
  whyHeap σ [] A B B.heap A.heap ++
  failIf (hregsOk σ [] A B p) s!"element regions: B's regions from {p} on are not element regions of positive size"

/-- The failing conjuncts of `nextOkHD`, the ghosts `solveσ` bound first. -/
def whyNextOkHD (σ0 : List (Nat × Sym)) (A B : Cut2H) (S : SState) : List String :=
  let σ1 := solveσ σ0 A.toCut B.toCut S
  let S' := relinE σ1 A.toCut B.toCut S
  let ws := whyEdge2H σ1 A B (B.rs.length - B.hregs.length) S' (limOf S) ++
    failIf (decide (B.hregs.map (·.2)).Nodup) "two element regions in one heap range" ++
    (B.aliases.filter (!aliasOkL (infer σ1 [] A.toCut B.toCut S') A.toCut B.toCut ·)).map fun q =>
      s!"alias {reprStr q}"
  if ws.isEmpty then [] else ws ++ [s!"ghosts: {reprStr (infer σ1 [] A.toCut B.toCut S')}"]

/-- The failing conjuncts of `callOk2H`. -/
def whyCallOk2H (σ0 : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat)) (A B : Cut2H)
    (S : SState) (lim clim : List (Nat × Nat × Nat)) : List String :=
  let ex := exOf res resM
  let σ := infer σ0 ex A.toCut B.toCut S
  let ws := failIf (σ.all fun q => decide (18 ≤ q.1)) s!"infer binds a fixed ghost (below 18): {reprStr σ}" ++
    failIf (ex.all fun j => decide (18 ≤ j)) "a result ghost below 18" ++
    (B.regs.filter (!cregOk2 σ res ex A.toCut B.toCut S ·)).map (fun q =>
      s!"register {reprStr q.1} := {reprStr q.2}: the leaf holds {reprStr (S.reg q.1)} (callee-saved or a result?)") ++
    (B.words.filter (!cwordOk2 σ res resM A.toCut B.toCut S clim [] B.rs.length ·)).map (fun w =>
      s!"word (region {w.r}, offset {w.off}, {w.n} bytes) := {reprStr w.v}: the leaf holds {leafWord S w} \
        (or it meets `clim`)") ++
    failIf (inherits σ ex A.toCut B.toCut B.rs.length) "regions: B's are not distinct regions of A, no larger" ++
    failIf (writesWithin S lim) "writes outside `lim`" ++
    ((A.dirty ++ lim ++ clim).filter (!coveredH σ ex A B ·)).map (fun q =>
      s!"range {reprStr q} (region, lo, hi) neither in B's dirty ranges nor in an element region of A") ++
    failIf (bornOk σ ex A.toCut2 B.toCut2 B.rs.length) "born regions" ++
    failIf (labelsOk σ ex A.toCut2 B.toCut2) "labels" ++
    whyHeap σ ex A B (B.heap.take A.heap.length) A.heap ++
    failIf B.hregs.isEmpty "B has element regions (carve them after the call)" ++
    failIf (hregsOk σ ex A B B.rs.length) "element regions"
  if ws.isEmpty then [] else ws ++ [s!"ghosts: {reprStr σ}"]

/-- The failing conjuncts of `callOkOL` (an aligned frame, the callees' RSP `o` above its base). -/
def whyCallOkOL (σ0 : List (Nat × Sym)) (fsz o : Nat) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat))
    (A B : Cut2H) (S : SState) (clim : List (Nat × Nat × Nat)) : List String :=
  whyCallOk2H σ0 res resM A B (relinE σ0 A.toCut B.toCut S) (limOf S) clim ++
    failIf (frameCallAt A.toCut S fsz o) s!"frame: A's region 0 is not (17, {fsz + 8}) or RSP is not {o} above it" ++
    failIf (decide (B.heap.length ≤ A.heap.length)) "B's heap longer than A's" ++
    failIf (aliasVarOk B) "B's aliases are not its regions' base ghosts" ++
    failIf (clim.contains (0, 0, o)) s!"`clim` lacks the return slot (0, 0, {o})" ++
    failIf (decide (o ≤ fsz + 8)) "o above the frame"

/-- The failing conjuncts of `callOkO`. -/
def whyCallOkO (σ0 : List (Nat × Sym)) (fsz : Nat) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat))
    (A B : Cut2H) (S : SState) (clim : List (Nat × Nat × Nat)) : List String :=
  whyCallOk2H σ0 res resM A B (relinE σ0 A.toCut B.toCut S) (limOf S) clim ++
    failIf (frameCall A.toCut S fsz) "frame: A's region 0 or RSP" ++
    failIf (decide (B.heap.length ≤ A.heap.length)) "B's heap longer than A's" ++
    failIf (aliasVarOk B) "B's aliases are not its regions' base ghosts"

/-- Per leaf of the walk from `A` (the skeleton's walk) ending at `B` (a cut at `B.i`, or a call returning there):
its index and the failing conjuncts `f` gives (`whyNextOkHD σ0 A B`, `whyCallOkOL σ0 fsz o res resM A B · clim`).
Takes the leaves from `Skel.leaves`, so no walk state need be compiled. -/
def whyAt (sk : Skel) (A B : Cut2H) (f : SState → List String) : List String :=
  let ls := (sk.leaves A).zipIdx.filter fun q => match q.1.stop with
    | .at i | .call _ i => i == B.i
    | _ => false
  if ls.isEmpty then [s!"no leaf of the walk from A ends at directive {B.i}"] else
  ls.flatMap fun q => (f q.1.S).map (s!"leaf {q.2}: " ++ ·)

open Lean Elab Command in
/-- Prints the failing conjuncts, or that there are none. -/
public meta def showWhy (ls : List String) : CommandElabM Unit := do
  if ls.isEmpty then logInfo m!"the decision holds"
  for l in ls do logInfo m!"{l}"

/-- `auto_why e`: the failing conjuncts `e` lists (`whyNextOkHD …`, `whyCallOk2H …`, `whyCallOkOL …`,
`whyCallOkO …`). -/
syntax (name := autoWhyCmd) "auto_why " term : command

macro_rules
  | `(auto_why $t) => `(#eval show Lean.Elab.Command.CommandElabM Unit from X86.Auto.showWhy ($t))

end

end X86.Auto
