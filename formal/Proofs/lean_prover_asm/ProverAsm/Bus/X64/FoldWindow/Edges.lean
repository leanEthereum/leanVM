module

public import ProverAsm.Bus.X64.FoldWindow.Search
public import ProverAsm.Bus.X64.Products.Closure.KitAbs
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.FoldWindow.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldScalarClosure2

/-!
# `fold_scalar`'s window: the loops' walks and edges

The walks from the cuts of the slots' loop (`j5` to `c65`, but the row's fold, whose walks are
`Row`'s), and the edge check (`edgeOk2`) of each leaf that reaches a cut. An edge's `σ` gives each
ghost the target holds as it is (in a register, a lane or a word) the leaf's value there (`σE`, from
`Products.Closure.σAt`), and `extra` the others: the rows' `Vec` and the challenge (25, 26) on the
edge to `h7`, the peeked run's base (47). The leaves a walk cannot reach (a run found empty, the rows
ended while a slot needs one) have no edge.

- the stream copy's loop (`c360`) and its tail (`c55`, `c65`) hold the frame read-only (its stage,
  region 13, lies in it); the edge from `c65` back to `h7` takes every region as new (`p = 0`), so
  that the frame is writable again;
- the stream copy's stores are in the output's 64 bytes, region 12 (`limO`);
- the walks of the loops write the frame but its stage (`limS`), the stage only `h7`'s and the
  calls'; a walk to a call also the callee's return address (`limC`).
-/

namespace ProverAsm.Bus.X64.FoldWindow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.FoldScalarClosure2 (code)

set_option Elab.async false

@[expose] public section

/-- An edge's `σ`: the leaf's values of the ghosts from 28 on that `B` holds as they are, but those
the leaf leaves as they are, and `extra`. -/
def σE (S : SState) (B : Cut2) (extra : List (Nat × Sym)) : List (Nat × Sym) :=
  (Products.Closure.σAt S B 28).filter (fun q => q.2 != .var q.1) ++ extra

/-- The frame's writes. -/
def limF : List (Nat × Nat × Nat) := [(0, 0, 440)]

/-- The frame but the stage (its bytes 96 to 288): what the walks of the loops write. -/
def limS : List (Nat × Nat × Nat) := [(0, 0, 96), (0, 288, 440)]

/-- The frame but the stage, and the callee's return address: what a walk to a call writes. -/
def limC : List (Nat × Nat × Nat) := [(0, 0, 96), (0, 288, 440), (9, 0, 8)]

/-- The frame's and the output's 64 bytes. -/
def limO : List (Nat × Nat × Nat) := [(0, 0, 440), (12, 0, 64)]

/-- The rows' `Vec` and the challenge, loaded from the fold's environment. -/
def σRows : List (Nat × Sym) := [(25, .load 8 0 8), (26, .load 8 8 8)]

sym_walk wJ5 := run code jt cuts j5.i j5.S
sym_walk wH7 := run code jt cuts h7.i h7.S
sym_walk wH8 := run code jt cuts h8.i h8.S
sym_walk wN22 := run code jt cuts n22.i n22.S
sym_walk wPk := run code jt cuts pk.i pk.S
sym_walk wR18 := run code jt cuts r18.i r18.S
sym_walk wSt := run code jt cuts st.i st.S
sym_walk wSt2 := run code jt cuts st2.i st2.S
sym_walk wC304 := run code jt cuts c304.i c304.S
sym_walk wC328 := run code jt cuts c328.i c328.S
sym_walk wC348 := run code jt cuts c348.i c348.S
sym_walk wC360 := run code jt cuts c360.i c360.S
sym_walk wC55 := run code jt cuts c55.i c55.S
sym_walk wC65 := run code jt cuts c65.i c65.S

/-! ## The edges' `σ`s, as `σE` gives them -/

/-- `j5` to `h7` (wJ5.S1). -/
def σH7 : List (Nat × Sym) :=
  [(34, (.bin .merge .W8 (.reg .rbx) (.lit 2))),
    (35, (.reg .r13)),
    (36, (.reg .r14)),
    (37, (.var 4)),
    (38, (.lit 0)),
    (39, (.reg .r9)),
    (40, (.bin .add .W64 (.var 112) (.bin .shl .W64 (.var 29) (.lit 4)))),
    (41, (.reg .r12)),
    (42, (.reg .r8)),
    (33, (.var 2)),
    (32, (.var 3)),
    (25, (.load 8 0 8)),
    (26, (.load 8 8 8))]

/-- `h7` to `h8` (wH7.S0). -/
def σH8 : List (Nat × Sym) :=
  [(45, (.ite (.cmp .ult .W64 (.var 33) (.lit 8)) (.var 33) (.lit 8))),
    (46, (.ptr 0 96)),
    (32, (.bin .add .W64 (.var 32) (.bin .mul .W64 (.bin .add .W64 (.ite (.cmp .ult .W64 (.var 33) (.lit 8)) (.var 33) (.lit 8)) (.bin .mul .W64 (.ite (.cmp .ult .W64 (.var 33) (.lit 8)) (.var 33) (.lit 8)) (.lit 2))) (.lit 8)))),
    (43, (.var 32)),
    (44, (.ite (.cmp .ult .W64 (.var 33) (.lit 8)) (.var 33) (.lit 8))),
    (33, (.bin .sub .W64 (.var 33) (.ite (.cmp .ult .W64 (.var 33) (.lit 8)) (.var 33) (.lit 8))))]

/-- `h8` to `n22` (wH8.S0). -/
def σH8n : List (Nat × Sym) :=
  [(34, (.bin .merge .W8 (.var 34) (.lit 2))),
    (35, (.var 37)),
    (48, (.ite (.cmp .ult .W64 (.var 45) (.lit 4)) (.var 45) (.lit 4)))]

/-- `h8` to `r18` (wH8.S2). -/
def σH8r : List (Nat × Sym) :=
  [(48, (.ite (.cmp .ult .W64 (.var 45) (.lit 4)) (.var 45) (.lit 4)))]

/-- `n22` to `r18` (wN22.S2). -/
def σN22r : List (Nat × Sym) :=
  [(34, (.lit 0)),
    (36, (.bin .add .W64 (.bin .shr .W64 (.var 2) (.lit 2)) (.var 4))),
    (37, (.bin .add .W64 (.bin .shr .W64 (.var 2) (.lit 2)) (.var 4))),
    (38, (.lit 1)),
    (41, (.load 8 0 8)),
    (42, (.load 8 8 8))]

/-- `n22` to `pk` (wN22.S3). -/
def σN22p : List (Nat × Sym) :=
  [(38, (.lit 1)),
    (47, (.var 39))]

/-- `n22` to `r18` (wN22.S5). -/
def σN22r' : List (Nat × Sym) :=
  [(34, (.lit 0)),
    (36, (.bin .add .W64 (.bin .shr .W64 (.var 2) (.lit 2)) (.var 4))),
    (37, (.bin .add .W64 (.bin .shr .W64 (.var 2) (.lit 2)) (.var 4))),
    (38, (.lit 1)),
    (39, (.ite (.not (.cmp .eq .W64 (.var 40) (.bin .add .W64 (.var 112) (.bin .shl .W64 (.var 113) (.lit 4))))) (.var 40) (.lit 0))),
    (40, (.bin .add .W64 (.bin .shl .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W64 (.var 40) (.bin .add .W64 (.var 112) (.bin .shl .W64 (.var 113) (.lit 4))))) (.lit 1) (.lit 0))) (.lit 4)) (.var 40))),
    (41, (.load 8 0 8)),
    (42, (.load 8 8 8))]

/-- `n22` to `pk` (wN22.S6). -/
def σN22p' : List (Nat × Sym) :=
  [(38, (.lit 1)),
    (40, (.bin .add .W64 (.bin .shl .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W64 (.var 40) (.bin .add .W64 (.var 112) (.bin .shl .W64 (.var 113) (.lit 4))))) (.lit 1) (.lit 0))) (.lit 4)) (.var 40))),
    (47, (.ite (.not (.cmp .eq .W64 (.var 40) (.bin .add .W64 (.var 112) (.bin .shl .W64 (.var 113) (.lit 4))))) (.var 40) (.lit 0)))]

/-- `pk` to `r18` (wPk.S1). -/
def σPkr : List (Nat × Sym) :=
  [(34, (.bin .merge .W8 (.var 34) (.lit 1))),
    (36, (.ite (.cmp .ult .W64 (.bin .add .W64 (.bin .shr .W64 (.var 2) (.lit 2)) (.var 4)) (.load 12 8 8)) (.bin .add .W64 (.bin .shr .W64 (.var 2) (.lit 2)) (.var 4)) (.load 12 8 8))),
    (37, (.ite (.cmp .ult .W64 (.bin .add .W64 (.bin .shr .W64 (.var 2) (.lit 2)) (.var 4)) (.load 12 8 8)) (.bin .add .W64 (.bin .shr .W64 (.var 2) (.lit 2)) (.var 4)) (.load 12 8 8))),
    (38, (.lit 0)),
    (39, (.ptr 12 0)),
    (41, (.load 8 0 8)),
    (42, (.load 8 8 8))]

/-- `pk` to `r18` (wPk.S4). -/
def σPkr' : List (Nat × Sym) :=
  [(34, (.lit 0)),
    (36, (.ite (.cmp .ult .W64 (.bin .add .W64 (.bin .shr .W64 (.var 2) (.lit 2)) (.var 4)) (.load 12 0 8)) (.bin .add .W64 (.bin .shr .W64 (.var 2) (.lit 2)) (.var 4)) (.load 12 0 8))),
    (37, (.ite (.cmp .ult .W64 (.bin .add .W64 (.bin .shr .W64 (.var 2) (.lit 2)) (.var 4)) (.load 12 0 8)) (.bin .add .W64 (.bin .shr .W64 (.var 2) (.lit 2)) (.var 4)) (.load 12 0 8))),
    (39, (.ptr 12 0)),
    (41, (.load 8 0 8)),
    (42, (.load 8 8 8))]

/-- `r18` to `st` (wR18.S0). -/
def σR18s : List (Nat × Sym) :=
  [(102, (.bin .merge .W8 (.var 34) (.lit 1))),
    (90, (.lit 1)),
    (91, (.lit 0)),
    (92, (.lit 0)),
    (93, (.lit 1)),
    (94, (.lit 0)),
    (95, (.lit 0)),
    (96, (.lit 1)),
    (97, (.lit 0)),
    (98, (.lit 0)),
    (99, (.lit 1)),
    (100, (.lit 0)),
    (101, (.lit 0))]

/-- `r18` to `rw` (wR18.S2), and the row's base (ghost 49). -/
def σR18w : List (Nat × Sym) :=
  [(34, (.bin .merge .W8 (.var 34) (.lit 1))),
    (114, (.load 10 8 8)),
    (49, rowAtL)]

/-- `st` to `st2` (wSt.S1). -/
def σSt : List (Nat × Sym) :=
  []

/-- `c304` to `h8` (wC304.S0). -/
def σC304h : List (Nat × Sym) :=
  [(34, (.var 102))]

/-- `c304` to `c328` (wC304.S0). -/
def σC304c : List (Nat × Sym) :=
  []

/-- `c348` to `c55` (wC348.S0). -/
def σC348t : List (Nat × Sym) :=
  [(108, (.bin .and .W64 (.var 104) (.lit 18446744073709551552)))]

/-- `c348` to `c360` (wC348.S1), and the streamed 64 bytes' destination and source (ghosts 105, 106). -/
def σC348l : List (Nat × Sym) :=
  [(107, (.lit 0)),
    (108, (.bin .and .W64 (.var 104) (.lit 18446744073709551552))),
    (109, (.bin .add .W64 (.var 43) (.var 103))),
    (110, (.bin .add .W64 (.var 103) (.ptr 0 128))),
    (111, (.bin .add .W64 (.lit 32) (.bin .add .W64 (.var 103) (.var 43)))),
    (105, (.bin .add .W64 (.var 43) (.var 103))),
    (106, (.bin .add .W64 (.var 103) (.ptr 0 96)))]

/-- `c360` to `c360` (wC360.S0), the next 64 bytes' destination and source. -/
def σC360l : List (Nat × Sym) :=
  [(107, (.bin .add .W64 (.lit 64) (.var 107))),
    (105, (.bin .add .W64 (.lit 64) (.var 105))),
    (106, (.bin .add .W64 (.lit 64) (.var 106)))]

/-- `c360` to `c55` (wC360.S0). -/
def σC360t : List (Nat × Sym) :=
  []

/-- `c65` to `h7` (wC65.S1). -/
def σC65 : List (Nat × Sym) :=
  [(34, (.var 102))]

/-- `st2` to `c304` (wSt2.S0). -/
def σcSt2 : List (Nat × Sym) :=
  [(35, (.bin .add .W64 (.var 35) (.lit 1))),
    (46, (.bin .add .W64 (.var 46) (.bin .mul .W64 (.un .trunc .W32 (.bin .add .W64 (.var 48) (.bin .mul .W64 (.var 48) (.lit 2)))) (.lit 8)))),
    (45, (.bin .sub .W64 (.var 45) (.var 48)))]

/-- `c328` to `c348` (wC328.S0). -/
def σcC328 : List (Nat × Sym) :=
  [(103, (.ite (.cmp .ult .W64 (.bin .add .W64 (.bin .shl .W64 (.var 44) (.lit 3)) (.bin .mul .W64 (.bin .shl .W64 (.var 44) (.lit 3)) (.lit 2))) (.bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.var 43) (.lit 56)) (.lit 18446744073709551552)) (.var 43))) (.bin .add .W64 (.bin .shl .W64 (.var 44) (.lit 3)) (.bin .mul .W64 (.bin .shl .W64 (.var 44) (.lit 3)) (.lit 2))) (.bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.var 43) (.lit 56)) (.lit 18446744073709551552)) (.var 43)))),
    (104, (.bin .sub .W64 (.bin .add .W64 (.bin .shl .W64 (.var 44) (.lit 3)) (.bin .mul .W64 (.bin .shl .W64 (.var 44) (.lit 3)) (.lit 2))) (.ite (.cmp .ult .W64 (.bin .add .W64 (.bin .shl .W64 (.var 44) (.lit 3)) (.bin .mul .W64 (.bin .shl .W64 (.var 44) (.lit 3)) (.lit 2))) (.bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.var 43) (.lit 56)) (.lit 18446744073709551552)) (.var 43))) (.bin .add .W64 (.bin .shl .W64 (.var 44) (.lit 3)) (.bin .mul .W64 (.bin .shl .W64 (.var 44) (.lit 3)) (.lit 2))) (.bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.var 43) (.lit 56)) (.lit 18446744073709551552)) (.var 43)))))]

/-- `c55` to `c65` (wC55.S0). -/
def σcC55 : List (Nat × Sym) :=
  []
/-! ## The edges -/

theorem eJ5 : edgeOk2 σH7 j5 h7 10 wJ5.S1 limS = true := by decide +kernel

theorem eH7 : edgeOk2 σH8 h7 h8 12 wH7.S0 limF = true := by decide +kernel

theorem eH8n : edgeOk2 σH8n h8 n22 12 wH8.S0 limS = true := by decide +kernel
theorem eH8r : edgeOk2 σH8r h8 r18 12 wH8.S2 limS = true := by decide +kernel
theorem eN22r : edgeOk2 σN22r n22 r18 12 wN22.S2 limS = true := by decide +kernel
theorem eN22p : edgeOk2 σN22p n22 pk 12 wN22.S3 limS = true := by
  decide +kernel
theorem eN22r' : edgeOk2 σN22r' n22 r18 12 wN22.S5 limS = true := by decide +kernel
theorem eN22p' : edgeOk2 σN22p' n22 pk 12 wN22.S6 limS = true := by
  decide +kernel
theorem ePkr : edgeOk2 σPkr pk r18 12 wPk.S1 limS = true := by decide +kernel
theorem ePkr' : edgeOk2 σPkr' pk r18 12 wPk.S4 limS = true := by decide +kernel
theorem eR18s : edgeOk2 σR18s r18 st 12 wR18.S0 limS = true := by decide +kernel
theorem eR18w : edgeOk2 σR18w r18 rw 12 wR18.S2 limS = true := by decide +kernel
theorem eSt : edgeOk2 σSt st st2 12 wSt.S1 limS = true := by decide +kernel
theorem eC304h : edgeOk2 σC304h c304 h8 12 wC304.S0 limS = true := by decide +kernel
theorem eC304c : edgeOk2 σC304c c304 c328 12 wC304.S0 limS = true := by decide +kernel
theorem eC348t : edgeOk2 σC348t c348 c55 12 wC348.S0 limS = true := by decide +kernel
theorem eC348l : edgeOk2 σC348l c348 c360 12 wC348.S1 limS = true := by decide +kernel
theorem eC360l : edgeOk2 σC360l c360 c360 12 wC360.S0 limO = true := by decide +kernel
theorem eC360t : edgeOk2 σC360t c360 c55 12 wC360.S0 limO = true := by decide +kernel
theorem eC65 : edgeOk2 σC65 c65 h7 0 wC65.S1 limS = true := by decide +kernel

/-! ## The calls and the returns -/

theorem cSt2 : callOk2 σcSt2 [] [] st2 c304 12 wSt2.S0 limC [(0, 96, 288)] [] = true := by
  decide +kernel
theorem cC328 : callOk2 σcC328 [] [] c328 c348 12 wC328.S0 limC [] [] = true := by decide +kernel
theorem cC55 : callOk2 σcC55 [] [] c55 c65 12 wC55.S0 limC [] [] = true := by decide +kernel
theorem xJ5 : exitOk 440 j5.toCut wJ5.S0 (.var 16) limS = true := by decide +kernel
theorem xC65 : exitOk 440 c65.toCut wC65.S0 (.var 16) limS = true := by decide +kernel


/-- A walk to a call writes the frame only below its stage, and the callee's return address. -/
def lowW (S : SState) : Bool :=
  S.mem.all fun w => (w.r == 0 && decide (w.off + w.n ≤ 96)) || (w.r == 9 && decide (w.off + w.n ≤ 8))

/-- The calls' arguments: RSP the callee's return slot, RDI, RSI, RDX. -/
theorem aSt2 : wSt2.S0.reg .rsp = some (.ptr 0 (-8)) ∧ wSt2.S0.reg .rdi = some (.var 46) ∧
    wSt2.S0.reg .rsi = some (.ptr 0 296) ∧
    wSt2.S0.reg .rdx = some (.bin .add .W64 (.bin .shl .W64 (.var 48) (.lit 3))
      (.bin .mul .W64 (.bin .shl .W64 (.var 48) (.lit 3)) (.lit 2))) := by decide +kernel
theorem aC328 : wC328.S0.reg .rsp = some (.ptr 0 (-8)) ∧ wC328.S0.reg .rdi = some (.var 43) ∧
    wC328.S0.reg .rsi = some (.ptr 0 96) ∧ wC328.S0.reg .rdx = σcC328.lookup 103 := by decide +kernel
theorem aC55 : wC55.S0.reg .rsp = some (.ptr 0 (-8)) ∧
    wC55.S0.reg .rdi = some (.bin .add .W64 (.bin .or .W64 (.var 108) (.var 103)) (.var 43)) ∧
    wC55.S0.reg .rsi = some (.bin .add .W64 (.lit 96) (.bin .add .W64 (.ptr 0 0) (.bin .or .W64 (.var 108) (.var 103)))) ∧
    wC55.S0.reg .rdx = some (.bin .and .W32 (.var 104) (.lit 56)) := by decide +kernel

/-- The stream copy's loop writes only region 12, the destination's 64 bytes: byte `q` of the
stage's 64 (region 13). -/
theorem wC360_r12 : wC360.S0.mem.all (fun w => w.r == 12 && decide (w.off + w.n ≤ 64)) = true := by decide +kernel
theorem wC360_cp : (List.range 64).all (fun q =>
    findWrite 12 q wC360.S0.mem == some (.load 13 (8 * (q / 8)) 8, q % 8)) = true := by decide +kernel

theorem lSt2 : lowW wSt2.S0 = true := by decide +kernel
theorem lC328 : lowW wC328.S0 = true := by decide +kernel
theorem lC55 : lowW wC55.S0 = true := by decide +kernel

/-- No edge sets the ghosts `Bs` keeps. -/
theorem keepAll : [σH7, σH8, σH8n, σH8r, σN22r, σN22p, σN22r', σN22p', σPkr, σPkr', σR18s, σR18w, σSt, σC304h, σC304c, σC348t, σC348l, σC360l, σC360t, σC65, σcSt2, σcC328, σcC55].all (fun σ =>
    [18, 19, 20, 21, 22, 23, 24, 27].all (fun j => σ.lookup j == none)) = true := by decide

end

end ProverAsm.Bus.X64.FoldWindow
