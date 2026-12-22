module

public import ProverAsm.Layout.X64.Build.S4Cuts
public import ProverAsm.Layout.X64.Build.Walks3
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.S4Cuts
public meta import ProverAsm.Layout.X64.Build.Walks3
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The tables' loop (S4): its walks and edge checks

- `wk4` from `c4`: `IN_TASK` cleared, the padding block's `free` (to `cF1`) or not; `wkF1`: the `Blocks`' `free`
  (to `cF2`) or not; `wkF2`: the pairs laid out, to the loop's head at table `0`;
- for each table `k < 6`: `wkH k` to `n_committed_columns`' call, `wkN k` to `padding`'s, `wkP k` to `fill`'s
  (or a window range past `N_COLUMNS`: `slice_end_index_len_fail`), `wkFl k` to the padding row's `free` or past it
  (or `filled` not the column count: `assert_failed`), `wkR k` to the next table's head or, after the last, the
  windows' lengths' checks and `c5`.

The walks from `cF2`, `cH k`, `cN k` and `cP k` read the program's `Vec` header (2049), `GLOBAL_COLUMN_BASES` (2063)
and call through the tables' vtables; they wait for those to be regions of every cut (S1's label regions, and the
program's header, a statement change to `buildReads`).

`leafS4Ok k A` checks every leaf of a walk from `A`, a cut of table `k`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution
open ProverAsm.Statement.Build.X64 (TableVtable tableVtables)

set_option Elab.async false

@[expose] public section

/-- Table `k`'s method `f`'s label. -/
def methodOf (k : Nat) (f : TableVtable → Label) : Label := ((tableVtables[k]?).map f).getD ""

/-- An edge from `A` to `B` with the ghosts `σ`. -/
def edgeS4 (σ : List (Nat × Sym)) (A B : Cut2) (S : SState) : Bool :=
  edgeOk2 σ A B rs3.length S c3.dirty && (A.dirty ++ c3.dirty).all (covered σ [] A B)

/-- A call from `A` returning to `B`: results `res` (registers) and `resM` (words), the callee's writes `clim`. -/
def callS4 (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat)) (A B : Cut2) (S : SState)
    (clim : List (Nat × Nat × Nat)) : Bool :=
  callOk2 [] res resM A B rs3.length S c3.dirty clim [] &&
    (A.dirty ++ c3.dirty ++ clim).all (covered [] (res.map (·.2) ++ resM.map (·.2.2)) A B)

/-- The ghosts of the edge to `c5`: the first four windows' buffers. -/
def σ5 (S : SState) : List (Nat × Sym) :=
  [(227, wordOf8 S 0 968), (228, wordOf8 S 0 976), (229, wordOf8 S 0 984), (230, wordOf8 S 0 992)]

/-- **A leaf of a walk of S4 from `A`, a cut of table `k`.** -/
def leafS4Ok (k : Nat) (A : Cut2) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at j =>
    if stopSites.contains j then lf.S.reg .rsp == some (.ptr 0 8)
    else if j == 2022 then edgeS4 [] A cF1 lf.S
    else if j == 2027 then edgeS4 [] A cF2 lf.S
    else if j == 2060 then
      if A.i == 2027 then edgeS4 [(221, wordOf8 lf.S 0 296)] A (cH 0) lf.S else edgeS4 [] A (cH (k + 1)) lf.S
    else if j == 2158 then k == 5 && edgeS4 (σ5 lf.S) A c5 lf.S
    else false
  | .call l r =>
    lf.S.reg .rsp == some (.ptr 0 0) &&
    if l == "free" && r == 2022 then lf.S.reg .rdi == some (.var 211) && callS4 [] [] A cF1 lf.S []
    else if l == "free" && r == 2027 then lf.S.reg .rdi == some (.var 28) && callS4 [] [] A cF2 lf.S []
    else if l == "free" && r == 2125 then lf.S.reg .rdi == some (.var 224) && callS4 [] [] A (cR k) lf.S []
    else if l == methodOf k (·.nCommitted) && r == 2068 then
      lf.S.reg .rdi == some (tableData.getD k (.lit 0)) && callS4 [(.rax, 222)] [] A (cN k) lf.S []
    else if l == methodOf k (·.padding) && r == 2076 then
      lf.S.reg .rdi == some (.ptr 0 328) && lf.S.reg .rsi == some (tableData.getD k (.lit 0)) &&
        callS4 [] [(0, 328, 223), (0, 336, 224), (0, 344, 225)] A (cP k) lf.S [(0, 328, 352)]
    else if l == methodOf k (·.fill) && r == 2113 then
      lf.S.reg .rdi == some (tableData.getD k (.lit 0)) && lf.S.reg .rsi == some (.ptr 0 1352) &&
        lf.S.reg .rcx == some (.var 222) && callS4 [] [(0, 1448, 226)] A (cFl k) lf.S [(0, 1448, 1456)]
    else false
  | _ => false

sym_walk wk4 := run code jt cuts4 c4.i c4.S
sym_walk wkF1 := run code jt cuts4 cF1.i cF1.S
sym_walk wkFl0 := run code jt cuts4 (cFl 0).i (cFl 0).S
sym_walk wkR0 := run code jt cuts4 (cR 0).i (cR 0).S
sym_walk wkFl1 := run code jt cuts4 (cFl 1).i (cFl 1).S
sym_walk wkR1 := run code jt cuts4 (cR 1).i (cR 1).S
sym_walk wkFl2 := run code jt cuts4 (cFl 2).i (cFl 2).S
sym_walk wkR2 := run code jt cuts4 (cR 2).i (cR 2).S
sym_walk wkFl3 := run code jt cuts4 (cFl 3).i (cFl 3).S
sym_walk wkR3 := run code jt cuts4 (cR 3).i (cR 3).S
sym_walk wkFl4 := run code jt cuts4 (cFl 4).i (cFl 4).S
sym_walk wkR4 := run code jt cuts4 (cR 4).i (cR 4).S
sym_walk wkFl5 := run code jt cuts4 (cFl 5).i (cFl 5).S
sym_walk wkR5 := run code jt cuts4 (cR 5).i (cR 5).S

/-! ## The edge checks, each in the module of its walk -/

theorem wk4_ok : leavesOk (run code jt cuts4 (c4).i (c4).S) (leafS4Ok 0 (c4)) = true := by
  rw [wk4]; decide +kernel

theorem wkF1_ok : leavesOk (run code jt cuts4 (cF1).i (cF1).S) (leafS4Ok 0 (cF1)) = true := by
  rw [wkF1]; decide +kernel

theorem wkFl0_ok : leavesOk (run code jt cuts4 (cFl 0).i (cFl 0).S) (leafS4Ok 0 (cFl 0)) = true := by
  rw [wkFl0]; decide +kernel

theorem wkR0_ok : leavesOk (run code jt cuts4 (cR 0).i (cR 0).S) (leafS4Ok 0 (cR 0)) = true := by
  rw [wkR0]; decide +kernel

theorem wkFl1_ok : leavesOk (run code jt cuts4 (cFl 1).i (cFl 1).S) (leafS4Ok 1 (cFl 1)) = true := by
  rw [wkFl1]; decide +kernel

theorem wkR1_ok : leavesOk (run code jt cuts4 (cR 1).i (cR 1).S) (leafS4Ok 1 (cR 1)) = true := by
  rw [wkR1]; decide +kernel

theorem wkFl2_ok : leavesOk (run code jt cuts4 (cFl 2).i (cFl 2).S) (leafS4Ok 2 (cFl 2)) = true := by
  rw [wkFl2]; decide +kernel

theorem wkR2_ok : leavesOk (run code jt cuts4 (cR 2).i (cR 2).S) (leafS4Ok 2 (cR 2)) = true := by
  rw [wkR2]; decide +kernel

theorem wkFl3_ok : leavesOk (run code jt cuts4 (cFl 3).i (cFl 3).S) (leafS4Ok 3 (cFl 3)) = true := by
  rw [wkFl3]; decide +kernel

theorem wkR3_ok : leavesOk (run code jt cuts4 (cR 3).i (cR 3).S) (leafS4Ok 3 (cR 3)) = true := by
  rw [wkR3]; decide +kernel

theorem wkFl4_ok : leavesOk (run code jt cuts4 (cFl 4).i (cFl 4).S) (leafS4Ok 4 (cFl 4)) = true := by
  rw [wkFl4]; decide +kernel

theorem wkR4_ok : leavesOk (run code jt cuts4 (cR 4).i (cR 4).S) (leafS4Ok 4 (cR 4)) = true := by
  rw [wkR4]; decide +kernel

theorem wkFl5_ok : leavesOk (run code jt cuts4 (cFl 5).i (cFl 5).S) (leafS4Ok 5 (cFl 5)) = true := by
  rw [wkFl5]; decide +kernel

theorem wkR5_ok : leavesOk (run code jt cuts4 (cR 5).i (cR 5).S) (leafS4Ok 5 (cR 5)) = true := by
  rw [wkR5]; decide +kernel

end

end ProverAsm.Layout.X64.Build
