module

public import ProverAsm.Bus.X64.Balance.Auto
public import ProverAsm.Bus.X64.Balance.Cuts
public import Elf.X64.Sym.Walk

/-!
# `prove_balance`'s part B: what each walk's leaves are

Each walk of part B (1584 to 3466) ends its leaves at a cut, a panic block or a call. `walkB A es lv` says what
each leaf `lv[i]` of the walk from `A` is (`es[i]`, `LeafB`), and checks it (`leafOk`):

- `.edge B p`: at `B`, `edgeOk2` with the ghosts `sigmaOf` and the leaf's writes `limOf`, `B`'s regions from `p`
  on new, and every range `A` or the leaf may have dirtied covered by `B`'s dirty ranges or in a born region of `A`
  (`coveredB`: a born region's bytes are outer memory or were not data memory at the entry, the heap part);
- `.stop`: at a panic block, RSP 8 into the frame (`stop_leaf`);
- `.call`: a call, direct or through a value, which the callee's contract continues;
- `.noTasks`, `.panicked k`: at an infeasible stop, its conditions contradictory (`Infeasible`): the tasks' `Vec`
  of no bytes (`tasksEmpty`, its length at least four), a nonzero `GLOBAL_PANIC_COUNT` (region `k`, `unpanicked` false).

Each walk module states `walkB` of its walks, by `heavy_decide` on the walk's leaves.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- What a leaf is: an edge to `B` (its new regions from `p`), a panic, a call, an infeasible stop. -/
inductive LeafB
  | edge (B : Cut2) (p : Nat)
  | stop
  | call
  | noTasks
  | panicked (k : Nat)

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

/-- `A`'s range `q` is covered by `B`'s dirty ranges, or lies in a born region of `A`. -/
def coveredB (σ : List (Nat × Sym)) (A B : Cut2) (q : Nat × Nat × Nat) : Bool :=
  covered σ [] A B q || A.born.contains q.1 && decide (q.2.2 ≤ sizeAt A.toCut q.1)

/-- **An edge** from `A` to `B` at the leaf `S`, `B`'s regions from `p` new. -/
def edgeB (A B : Cut2) (p : Nat) (S : SState) : Bool :=
  let σ := sigmaOf A B S
  edgeOk2 σ A B p S (limOf S) && (A.dirty ++ limOf S).all (coveredB σ A B)

/-- The leaf `lf` of a walk from `A` is `e`. -/
def leafOk (A : Cut2) : LeafB → Leaf → Bool
  | .edge B p, lf => lf.stop == .at B.i && edgeB A B p lf.S
  | .stop, lf => (match lf.stop with | .at j => panics.contains j | _ => false) &&
      lf.S.reg .rsp == some (.ptr 0 8)
  | .call, lf => match lf.stop with
    | .call _ _ => true
    | .callAt _ _ => true
    | _ => false
  | .noTasks, lf => lf.stop == .at 2344 && match lf.S.reg .rsi with
    | some R => lf.conds.contains (tasksEmpty R, true) && lf.conds.contains (tasksFit R, true)
    | none => false
  | .panicked k, lf => [4184, 4220, 4322, 4328].any (lf.stop == .at ·) &&
      (lf.conds.contains (unpanicked k, false) || lf.conds.contains (.not (unpanicked k), true))

/-- **The leaves `lv` of a walk from `A`** are `es`, one by one. -/
def walkB (A : Cut2) (es : List LeafB) (lv : List Leaf) : Bool :=
  es.length == lv.length && (es.zip lv).all fun q => leafOk A q.1 q.2

end

end ProverAsm.Bus.X64.Balance
