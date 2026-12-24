module

public import ProverAsm.Bus.X64.Balance.Auto
public import ProverAsm.Bus.X64.Balance.Cuts
public import Elf.X64.Sym.Walk
public import Elf.X64.Sym.Cfg.Call2

/-!
# `prove_balance`'s part B: what each walk's leaves are

Each walk of part B (1584 to 3466) ends its leaves at a cut, a panic block or a call. `walkB A es lv` says what
each leaf `lv[i]` of the walk from `A` is (`es[i]`, `LeafB`), and checks it (`leafOk`):

- `.edge B p`: at `B`, `edgeOk2` with the ghosts `sigmaOf` and the leaf's writes `limOf`, `B`'s regions from `p`
  on new, and every range `A` or the leaf may have dirtied covered by `B`'s dirty ranges or in a born region of `A`
  (`coveredB`: a born region's bytes are outer memory or were not data memory at the entry, the heap part); the
  leaf writes only the frame below the pushes and the blocks' regions (`limB`); the ghosts below 31 kept
  (`keepsLow`);
- an edge or a call that states its ghosts `σ` or its writes `ws`: they are `sigmaOf`'s and the leaf's, so that a
  proof reads them;
- `.stop`: at a panic block, RSP 8 into the frame (`stop_leaf`);
- `.call`: a call, direct or through a value, which the callee's contract continues;
- `.callTo c`: a call returning to `c.B`: `callOk2` with the ghosts `sigmaOf` but the results' (`c.res`, `c.resM`),
  the leaf's writes `limOf` and the callee's ranges `c.clim`, `c.B`'s regions from `c.p` on new (from the callee, or
  copies `c.cp`), and every range `A`, the leaf or the callee may have dirtied covered as for an edge, the leaf's
  writes `limB`, the ghosts below 31 kept (`keepsLow`, and no result's below 31), RSP at the frame's base;
- `.noTasks`, `.panicked k`: at an infeasible stop, its conditions contradictory (`Infeasible`): the tasks' `Vec`
  of no bytes (`tasksEmpty`, its length at least four), a nonzero `GLOBAL_PANIC_COUNT` (region `k`, `unpanicked` false);
- `.wordIs k o n v`: at a dispatch's slow path (`slowPaths`: a `Once` not done, a lock taken), a condition that the
  `n`-byte word at `o` of region `k` decides (`wbool`) the other way when it is `v`.

Each walk module states `walkB` of its walks, by `decide +kernel` on the walk's leaves.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- A call's return to `B`: `B`'s regions from `p` on new, the results `res` (registers) and `resM` (words of `A`'s
regions), the callee's ranges `clim` of `A`'s regions, the copies `cp` (`callOk2`). -/
structure CallB where
  B : Cut2
  p : Nat
  res : List (Reg64 × Nat)
  resM : List (Nat × Nat × Nat) := []
  clim : List (Nat × Nat × Nat) := []
  cp : List (Nat × Nat × Nat) := []
  /-- The ghosts after the return but the results' (`sigmaOf`), when stated. -/
  σ : Option (List (Nat × Sym)) := none
  /-- The leaf's writes (`SState.mem`), when stated. -/
  ws : Option (List Write) := none
  /-- Argument registers and their values at the call, checked. -/
  args : List (Reg64 × Sym) := []

/-- What a leaf is: an edge to `B` (its new regions from `p`, its ghosts `σ` and writes `ws` when stated), a panic, a call (unchecked, or returning as `c`), an
infeasible stop. -/
inductive LeafB
  | edge (B : Cut2) (p : Nat) (σ : Option (List (Nat × Sym)) := none) (ws : Option (List Write) := none)
  | stop
  | call
  | callTo (c : CallB)
  | noTasks
  | panicked (k : Nat)
  | wordIs (k o n v : Nat)

/-- The tasks' `Vec`'s bytes, `24 · max(R, 4)`, for the tasks' count `R` (2319 to 2323). -/
def tasksSize (R : Sym) : Sym :=
  let M := Sym.ite (.not (.cmp .ult .W64 R (.lit 5))) R (.lit 4)
  .bin .add .W64 (.bin .mul .W64 M (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 M (.lit 8)) (.lit 2))

/-- The tasks' `Vec` of no bytes (2334). -/
def tasksEmpty (R : Sym) : SBool := .cmp .eq .W64 (.bin .and .W64 (tasksSize R) (tasksSize R)) (.lit 0)

/-- The tasks' count fits `isize` in 24-byte entries (2325). -/
def tasksFit (R : Sym) : SBool :=
  .or (.cmp .ult .W64 R (.lit 384307168202282325)) (.cmp .eq .W64 R (.lit 384307168202282325))

/-- `GLOBAL_PANIC_COUNT`, region `k`, is `0` but for its high bit (`ALWAYS_ABORT`, shifted out); a leaf at a
panicking guard has it false. -/
def unpanicked (k : Nat) : SBool :=
  let x := Sym.bin .shl .W64 (.load k 0 8) (.lit 1)
  .cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)

/-- The dispatch's slow paths that its state rules out: `TOPOLOGY`'s and `POOL`'s `Once`s not done (4107, 4174),
the dispatch lock and the panic lock taken (`lock_contended`, 4179, 4215), the locks' wakes (4242, 4252). -/
def slowPaths : List Nat := [4107, 4174, 4179, 4215, 4242, 4252]

/-- A value that reads at most the `n`-byte word at `o` of region `k`, that word `v`. -/
def wval (k o n : Nat) (v : BitVec 64) : Sym → Option (BitVec 64)
  | .lit m => some (BitVec.ofNat 64 m)
  | .load r o' n' => if r = k ∧ o' = o ∧ n' = n then some v else none
  | .bin op w a b => match wval k o n v a, wval k o n v b with
    | some x, some y => some (op.apply w x y)
    | _, _ => none
  | .un op w a => (wval k o n v a).map (op.apply w)
  | _ => none

/-- A condition that reads at most the `n`-byte word at `o` of region `k`, that word `v`. -/
def wbool (k o n : Nat) (v : BitVec 64) : SBool → Option Bool
  | .lit b => some b
  | .not c => (wbool k o n v c).map (!·)
  | .and a c => match wbool k o n v a, wbool k o n v c with
    | some x, some y => some (x && y)
    | _, _ => none
  | .or a c => match wbool k o n v a, wbool k o n v c with
    | some x, some y => some (x || y)
    | _, _ => none
  | .cmp op w a b => match wval k o n v a, wval k o n v b with
    | some x, some y => some (op.apply w x y)
    | _, _ => none
  | _ => none

/-- `A`'s range `q` is covered by `B`'s dirty ranges, or lies in a born region of `A`. -/
def coveredB (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut2) (q : Nat × Nat × Nat) : Bool :=
  covered σ ex A B q || A.born.contains q.1 && decide (q.2.2 ≤ sizeAt A.toCut q.1)

/-- The ranges `lim` a leaf of a walk from `A` writes are the frame below the pushes or regions from 7 on (the
blocks the function allocated), each within its region: never the result or a GOT slot (regions 1 to 6). -/
def limB (A : Cut2) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => ((q.1 == 0 && decide (q.2.2 ≤ 2416)) || (q.1 != 0 && ![1, 2, 3, 4, 5, 6].contains q.1)) &&
    decide (q.2.2 ≤ sizeAt A.toCut q.1)

/-- The ghosts `σ` keeps those below 31: the frame's, the result's, the GOT slots', the stack arguments'. -/
def keepsLow (σ : List (Nat × Sym)) : Bool := (List.range 31).all fun j => sv σ j == .var j

/-- **An edge** from `A` to `B` at the leaf `S`, `B`'s regions from `p` new. -/
def edgeB (A B : Cut2) (p : Nat) (S : SState) : Bool :=
  let σ := sigmaOf A B S
  edgeOk2 σ A B p S (limOf S) && (A.dirty ++ limOf S).all (coveredB σ [] A B) && limB A (limOf S) &&
    keepsLow σ

/-- **A call's return** from `A` at the leaf `S` as `c`. -/
def callB (A : Cut2) (c : CallB) (S : SState) : Bool :=
  let ex := exOf c.res c.resM
  let σ := sigmaOf A c.B S ex
  callOk2 σ c.res c.resM A c.B c.p S (limOf S) c.clim c.cp &&
    (A.dirty ++ limOf S ++ c.clim).all (coveredB σ ex A c.B) && limB A (limOf S) && keepsLow σ &&
    (ex.all fun j => decide (31 ≤ j)) && S.reg .rsp == some (.ptr 0 0)

/-- The leaf `lf` of a walk from `A` is `e`. -/
def leafOk (A : Cut2) : LeafB → Leaf → Bool
  | .edge B p σ ws, lf => lf.stop == .at B.i && edgeB A B p lf.S && σ.all (· == sigmaOf A B lf.S) &&
      ws.all (· == lf.S.mem)
  | .stop, lf => (match lf.stop with | .at j => panics.contains j | _ => false) &&
      lf.S.reg .rsp == some (.ptr 0 8)
  | .call, lf => match lf.stop with
    | .call _ _ => true
    | .callAt _ _ => true
    | _ => false
  | .callTo c, lf => (match lf.stop with
    | .call _ i => i == c.B.i
    | .callAt _ i => i == c.B.i
    | _ => false) && callB A c lf.S && c.σ.all (· == sigmaOf A c.B lf.S (exOf c.res c.resM)) &&
      c.ws.all (· == lf.S.mem) && c.args.all fun q => lf.S.reg q.1 == some q.2
  | .noTasks, lf => lf.stop == .at 2344 && match lf.S.reg .rsi with
    | some R => lf.conds.contains (tasksEmpty R, true) && lf.conds.contains (tasksFit R, true)
    | none => false
  | .panicked k, lf => [4184, 4220, 4322, 4328].any (lf.stop == .at ·) &&
      (lf.conds.contains (unpanicked k, false) || lf.conds.contains (.not (unpanicked k), true))
  | .wordIs k o n v, lf => slowPaths.any (lf.stop == .at ·) &&
      lf.conds.any fun q => wbool k o n (BitVec.ofNat 64 v) q.1 == some !q.2

/-- **The leaves `lv` of a walk from `A`** are `es`, one by one. -/
def walkB (A : Cut2) (es : List LeafB) (lv : List Leaf) : Bool :=
  es.length == lv.length && (es.zip lv).all fun q => leafOk A q.1 q.2

end

end ProverAsm.Bus.X64.Balance
