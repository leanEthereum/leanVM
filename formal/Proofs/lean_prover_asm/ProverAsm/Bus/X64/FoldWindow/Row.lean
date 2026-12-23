module

public import ProverAsm.Bus.X64.FoldWindow.Edges
public import ProverAsm.Bus.X64.FoldWindow.RowArith
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.FoldWindow.Edges
public meta import ProverAsm.Bus.X64.FoldWindow.RowArith
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldScalarClosure2

/-!
# `fold_scalar`'s window: a row's fold, its walks

From the row's loads (`rw`) to its four scalars (`st`): the first two products' unreduced words
(`q1`), reduced and the last two's unreduced (`q2`), the last two reduced (`p2`), each child `v[c]`
plus its product (`st`). Each cut's ghosts' facts over `RowArith`'s atoms (`Fq1` … `Fst`, generated
by `Closure.deriveFacts`), each edge and its facts checked (`Closure.factsOk`).
-/

namespace ProverAsm.Bus.X64.FoldWindow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.FoldScalarClosure2 (code)

set_option Elab.async false

@[expose] public section

/-- The row's first four scalars' limbs: ghost `115 + 3 c + m` limb `m` of `v[c]`. -/
def Flo : List (Nat × Fact RA) := (List.range 12).map fun j => (115 + j, .lim [.lo (j / 3)] (j % 3) 0)

/-- `q1`'s facts: the first two products' unreduced words, the row's low half, the challenge. -/
def Fq1 : List (Nat × Fact RA) :=
  [(50, .net (.prd 0) 0 0 false), (51, .net (.prd 0) 0 0 true), (52, .net (.prd 1) 0 0 false),
    (53, .net (.prd 1) 0 0 true), (54, .net (.prd 0) 1 0 false), (55, .net (.prd 0) 1 0 true),
    (56, .net (.prd 1) 1 0 false), (57, .net (.prd 1) 1 0 true), (58, .net (.prd 0) 2 0 false),
    (59, .net (.prd 0) 2 0 true), (60, .net (.prd 1) 2 0 false), (61, .net (.prd 1) 2 0 true)] ++ Flo ++
    [(127, .lim [.ch] 0 0), (128, .lim [.ch] 1 0), (129, .lim [.ch] 2 0)]

/-- The first two products reduced. -/
def Fp1 : List (Nat × Fact RA) :=
  [(62, .lim [.prd 0] 0 0), (63, .lim [.prd 0] 1 0), (64, .lim [.prd 1] 0 0), (65, .lim [.prd 1] 1 0),
    (66, .lim [.prd 0] 2 0), (68, .lim [.prd 1] 2 0)]

/-- `q2`'s facts: the row's low half, the first two products reduced, the last two's unreduced words. -/
def Fq2 : List (Nat × Fact RA) :=
  Flo ++ Fp1 ++
    [(70, .net (.prd 2) 0 0 false), (71, .net (.prd 2) 0 0 true), (72, .net (.prd 3) 0 0 false),
      (73, .net (.prd 3) 0 0 true), (74, .net (.prd 2) 1 0 false), (75, .net (.prd 2) 1 0 true),
      (76, .net (.prd 3) 1 0 false), (77, .net (.prd 3) 1 0 true), (78, .net (.prd 2) 2 0 false),
      (79, .net (.prd 2) 2 0 true), (80, .net (.prd 3) 2 0 false), (81, .net (.prd 3) 2 0 true)]

/-- `p2`'s facts: the row's low half, the four products reduced. -/
def Fp2 : List (Nat × Fact RA) :=
  Flo ++ Fp1 ++
    [(82, .lim [.prd 2] 0 0), (83, .lim [.prd 2] 1 0), (84, .lim [.prd 3] 0 0), (85, .lim [.prd 3] 1 0),
      (86, .lim [.prd 2] 2 0), (88, .lim [.prd 3] 2 0)]

/-- `st`'s facts: ghost `90 + 3 c + m` limb `m` of `v[c]` plus product `c`. -/
def Fst : List (Nat × Fact RA) := (List.range 12).map fun j => (90 + j, .lim [.prd (j / 3), .lo (j / 3)] (j % 3) 0)

end

sym_walk wRw := run code jt cuts rw.i rw.S
sym_walk wQ1 := run code jt cuts q1.i q1.S
sym_walk wQ2 := run code jt cuts q2.i q2.S
sym_walk wP2 := run code jt cuts p2.i p2.S

public section

theorem eRw : edgeOk2 (σE wRw.S0 q1 []) rw q1 13 wRw.S0 limS = true := by heavy_decide
theorem fRw : factsOk RX (σE wRw.S0 q1 []) [] Fq1 (fun _ _ _ => []) = true := by heavy_decide
theorem eQ1 : edgeOk2 (σE wQ1.S0 q2 []) q1 q2 13 wQ1.S0 limS = true := by heavy_decide
theorem fQ1 : factsOk RX (σE wQ1.S0 q2 []) Fq1 Fq2 (fun _ _ _ => []) = true := by heavy_decide
theorem eQ2 : edgeOk2 (σE wQ2.S0 p2 []) q2 p2 13 wQ2.S0 limS = true := by heavy_decide
theorem fQ2 : factsOk RX (σE wQ2.S0 p2 []) Fq2 Fp2 (fun _ _ _ => []) = true := by heavy_decide
theorem eP2 : edgeOk2 (σE wP2.S0 st []) p2 st 12 wP2.S0 limS = true := by heavy_decide
theorem fP2 : factsOk RX (σE wP2.S0 st []) Fp2 Fst (fun _ _ _ => []) = true := by heavy_decide

/-- The ghosts the row's fold keeps: the slot's, the iterator's, the callees' return slot, the half,
the row, the rows' buffer, the label regions and the environment's objects. -/
@[expose] def keepG : List Nat := [17, 25, 26, 32, 33, 43, 44, 45, 46, 112, 113, 35, 36, 37, 38, 39, 40, 41, 42, 27, 48,
  49, 114, 18, 19, 20, 21, 22, 23, 24]

theorem kRw : keepG.all (fun j => (σE wRw.S0 q1 []).lookup j == none) = true := by heavy_decide
theorem kQ1 : keepG.all (fun j => (σE wQ1.S0 q2 []).lookup j == none) = true := by heavy_decide
theorem kQ2 : keepG.all (fun j => (σE wQ2.S0 p2 []).lookup j == none) = true := by heavy_decide
theorem kP2 : keepG.all (fun j => (σE wP2.S0 st []).lookup j == none) = true := by heavy_decide
theorem kP2f : (σE wP2.S0 st []).lookup 102 = some (.lit 0) := by heavy_decide

end

end ProverAsm.Bus.X64.FoldWindow
