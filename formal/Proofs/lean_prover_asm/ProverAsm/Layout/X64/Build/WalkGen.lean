module

public import ProverAsm.Layout.X64.Build.S6Cuts
public import ProverAsm.Layout.X64.Build.D3Walks
public import ProverAsm.Layout.X64.Build.S4Walks
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2

/-!
# D4 to S6's leaf checks

From D4 on, a walk's leaf is checked by one function (`leafGen`) over the segment's cuts (`cutOf`), its calls
(`callOf`) and its `div`s:

- a stop call (RSP 8 into the frame);
- an edge to the cut at its directive (`edgeOkF 200`, `EdgeFast`'s check), its ghosts `σGen` (each of the target's
  ghosts from 231 on a register or a frame word holds, each new region's base a register points to) and the wake
  loop's (`σWake`), the regions from `pGen` on new, the writes within `limGen` (the frame, `IN_TASK`, the `Pool` from
  a dispatch's cuts, and the source's
  own born regions that are not read-only), the source's dirty ranges covered at the target;
- a call returning to the cut after it (`callOf`);
- a `div` the executor stops at (`divs`), which the proof steps over with `Elf.X64.Sym.Cfg.Div`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The ghosts of an edge into `B` from the leaf `S`: each ghost from 231 on that a register or an 8-byte frame word
of `B` holds, and each base of a region of `B` from `p` on that a register points to, the leaf's value there. -/
def σGen (B : Cut2) (p : Nat) (S : SState) : List (Nat × Sym) :=
  B.regs.filterMap (fun q => match q.2 with
    | .var j => if 231 ≤ j then (S.reg q.1).map fun v => (j, v) else none
    | .ptr r 0 => if p ≤ r then match B.rs[r]? with
        | some (j, _) => (S.reg q.1).map fun v => (j, v)
        | none => none
      else none
    | _ => none) ++
  B.words.filterMap fun w => match w.v with
    | .var j => if 231 ≤ j && w.r == 0 && w.n == 8 then some (j, wordOf8 S 0 w.off) else none
    | _ => none

/-- The wake loops' heads (D4's 3447, D5's 2771) and parked workers (3455, 2779). -/
def wakeHeads : List Nat := [3447, 2771]

/-- The wake loops' ghosts: worker `1` from a dispatch's start, else the next worker; a parked worker's. -/
def σWake (A B : Cut2) : List (Nat × Sym) :=
  if wakeHeads.contains B.i then (if wakeHeads.contains A.i || A.i == 3465 || A.i == 2789 || A.i == 3455 ||
    A.i == 2779 then σWW3 else σDW3)
  else if B.i == 3455 || B.i == 2779 then σWP3 else []

/-- The first new region of an edge into `B`: past a parked worker's thread's, else past S3's. -/
def pGen (B : Cut2) : Nat := if B.i == 3455 || B.i == 2779 then rN + 1 else rN

/-- The ghosts of `B`'s regions from `p` on that only an alias at offset `0` places (a slot at a computed index): the
alias's address, rewritten by `σ` into the source's environment (`tsub`), for each base ghost `σ` does not give. -/
def σAl (σ : List (Nat × Sym)) (A B : Cut2) (p : Nat) : List (Nat × Sym) :=
  B.aliases.filterMap fun q =>
    if p ≤ q.2.1 && q.2.2 == 0 then
      match B.rs[q.2.1]? with
      | some (j, _) => if (σ.lookup j).isNone then (tsub σ [] A.toCut B.toCut q.1).map ((j, ·)) else none
      | none => none
    else none

/-- An edge's ghosts into `B` from the leaf `S`: the wake loop's, `σGen`'s, and the bases the aliases place
(`σAl`). -/
def σE (A B : Cut2) (S : SState) : List (Nat × Sym) :=
  σWake A B ++ σGen B (pGen B) S ++ σAl (σWake A B ++ σGen B (pGen B) S) A B (pGen B)

/-- **`B`'s aliases at offset `0` into its regions from `pGen B` hold** at the edge from `A` at the leaf `S`: each
rewrites (`tsub` by `σE`) to the value `σE` gives its region's base ghost. -/
def alOk (A B : Cut2) (S : SState) : Bool :=
  B.aliases.all fun q => !(pGen B ≤ q.2.1 && q.2.2 == 0) ||
    match B.rs[q.2.1]?, tsub (σE A B S) [] A.toCut B.toCut q.1 with
    | some (j, _), some e => decide ((σE A B S).lookup j = some e)
    | _, _ => false

/-- The cuts whose walks write the `Pool`: D4's and D5's dispatches (the publication, the wake loops, `drain`'s
call and the join). -/
def poolCuts : List Nat := [2158, 2229, 2232, 3447, 3455, 3465, 2447, 2505, 2508, 2771, 2779, 2789]

/-- `A`'s own new regions that are born and not read-only, whole. -/
def limNew (A : Cut2) : List (Nat × Nat × Nat) :=
  (List.range (A.rs.length - rN)).filterMap fun i =>
    if !A.ro.contains (rN + i) && A.born.contains (rN + i) then some (rN + i, 0, sizeAt A.toCut (rN + i))
    else none

/-- A walk's writes from `A`: the frame and `IN_TASK` (`lim4`), the `Pool` from a dispatch's cuts (`poolCuts`), and
`A`'s own new regions (`limNew`). -/
def limGen (A : Cut2) : List (Nat × Nat × Nat) :=
  lim4 ++ (if poolCuts.contains A.i then [(rPool, 0, 640)] else []) ++ limNew A

/-- The edge from `A` to `B` at the leaf `S`. -/
def edgeGen (A B : Cut2) (S : SState) : Bool :=
  let σ := σE A B S
  edgeOkF 200 σ A B (pGen B) S (limGen A) && (A.dirty ++ c3.dirty).all (covered σ [] A B)

/-- **A leaf of a walk from `A`** over the cuts `cutOf`, the calls `callOf` and the `div`s `divs`. -/
def leafGen (cutOf : Nat → Option Cut2) (callOf : Cut2 → Label → Nat → SState → Bool) (divs : List Nat)
    (A : Cut2) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at j =>
    if stopSites.contains j then lf.S.reg .rsp == some (.ptr 0 8)
    else match cutOf j with
      | some B => edgeGen A B lf.S
      | none => false
  | .call l r => lf.S.reg .rsp == some (.ptr 0 0) && r == A.ret && callOf A l r lf.S
  | .stuck j => divs.contains j
  | _ => false

/-- **An edge's aliases hold** (`alOk`), for a leaf at a cut of `cutOf`. -/
def alEdge (cutOf : Nat → Option Cut2) (A : Cut2) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at j => match cutOf j with
    | some B => alOk A B lf.S
    | none => true
  | _ => true

/-- A call from `A` returning to `B`: results `resM` (words), the callee's writes `clim`. -/
def callGen (resM : List (Nat × Nat × Nat)) (clim : List (Nat × Nat × Nat)) (A B : Cut2) (S : SState) : Bool :=
  callOk2 (σGen B rN S) [] resM A B rN S (limGen A) clim [] && (A.dirty ++ c3.dirty ++ clim).all (covered [] [] A B)

end

end ProverAsm.Layout.X64.Build
