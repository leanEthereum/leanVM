module

public import ProverAsm.Bus.X64.FoldWindow.Search
public import ProverAsm.Bus.X64.Products.Closure.KitAbs
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.FoldWindow.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldScalarClosure2

/-!
# `fold_scalar`'s window: the loops' walks and edges

The walks from the cuts of the slots' loop (`j5` to `c65`, but the row's fold, whose walks are
`Row`'s), and the edge check (`edgeOk2`) of each leaf that reaches a cut. An edge's `σ` gives each
ghost the target holds as it is (in a register, a lane or a word) the leaf's value there (`σE`, from
`Products.Closure.σAt`), and `extra` the others: the rows' `Vec` and the challenge (25, 26) on the
edge to `h7`, the peeked run's base (47).

- the stream copy's loop (`c360`) and its tail (`c55`, `c65`) hold the frame read-only (its stage,
  region 13, lies in it); the edge from `c65` back to `h7` takes every region as new (`p = 0`), so
  that the frame is writable again;
- the stream copy's stores are in the output's 64 bytes, region 12 (`limO`).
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
sym_walk wC304 := run code jt cuts c304.i c304.S
sym_walk wC348 := run code jt cuts c348.i c348.S
sym_walk wC360 := run code jt cuts c360.i c360.S
sym_walk wC65 := run code jt cuts c65.i c65.S

/-! ## The edges -/

theorem eJ5 : edgeOk2 (σE wJ5.S1 h7 σRows) j5 h7 10 wJ5.S1 limF = true := by decide +kernel

theorem eH7 : edgeOk2 (σE wH7.S0 h8 []) h7 h8 12 wH7.S0 limF = true := by decide +kernel

theorem eH8n : edgeOk2 (σE wH8.S0 n22 []) h8 n22 12 wH8.S0 limF = true := by decide +kernel
theorem eH8c : edgeOk2 (σE wH8.S1 c328 []) h8 c328 12 wH8.S1 limF = true := by decide +kernel
theorem eH8r : edgeOk2 (σE wH8.S2 r18 []) h8 r18 12 wH8.S2 limF = true := by decide +kernel
theorem eN22c : edgeOk2 (σE wN22.S0 c328 [(47, (wN22.S0.reg .r9).getD (.lit 0))]) n22 c328 12 wN22.S0 limF = true := by decide +kernel
theorem eN22n : edgeOk2 (σE wN22.S1 n22 [(47, (wN22.S1.reg .r9).getD (.lit 0))]) n22 n22 12 wN22.S1 limF = true := by decide +kernel
theorem eN22r : edgeOk2 (σE wN22.S2 r18 [(47, (wN22.S2.reg .r9).getD (.lit 0))]) n22 r18 12 wN22.S2 limF = true := by decide +kernel
theorem eN22p : edgeOk2 (σE wN22.S3 pk [(47, (wN22.S3.reg .r9).getD (.lit 0))]) n22 pk 12 wN22.S3 limF = true := by decide +kernel
theorem eN22n' : edgeOk2 (σE wN22.S4 n22 [(47, (wN22.S4.reg .r9).getD (.lit 0))]) n22 n22 12 wN22.S4 limF = true := by decide +kernel
theorem eN22r' : edgeOk2 (σE wN22.S5 r18 [(47, (wN22.S5.reg .r9).getD (.lit 0))]) n22 r18 12 wN22.S5 limF = true := by decide +kernel
theorem eN22p' : edgeOk2 (σE wN22.S6 pk [(47, (wN22.S6.reg .r9).getD (.lit 0))]) n22 pk 12 wN22.S6 limF = true := by decide +kernel
theorem ePkn : edgeOk2 (σE wPk.S0 n22 []) pk n22 12 wPk.S0 limF = true := by decide +kernel
theorem ePkr : edgeOk2 (σE wPk.S1 r18 []) pk r18 12 wPk.S1 limF = true := by decide +kernel
theorem ePkc : edgeOk2 (σE wPk.S2 c328 []) pk c328 12 wPk.S2 limF = true := by decide +kernel
theorem ePkn' : edgeOk2 (σE wPk.S3 n22 []) pk n22 12 wPk.S3 limF = true := by decide +kernel
theorem ePkr' : edgeOk2 (σE wPk.S4 r18 []) pk r18 12 wPk.S4 limF = true := by decide +kernel
theorem eR18s : edgeOk2 (σE wR18.S0 st []) r18 st 12 wR18.S0 limF = true := by decide +kernel
theorem eR18w : edgeOk2 (σE wR18.S2 rw []) r18 rw 12 wR18.S2 limF = true := by decide +kernel
theorem eC304h : edgeOk2 (σE wC304.S0 h8 []) c304 h8 12 wC304.S0 limF = true := by decide +kernel
theorem eC304c : edgeOk2 (σE wC304.S0 c328 []) c304 c328 12 wC304.S0 limF = true := by decide +kernel
theorem eC348t : edgeOk2 (σE wC348.S0 c55 []) c348 c55 12 wC348.S0 limF = true := by decide +kernel
theorem eC348l : edgeOk2 (σE wC348.S1 c360 []) c348 c360 12 wC348.S1 limF = true := by decide +kernel
theorem eC360l : edgeOk2 (σE wC360.S0 c360 []) c360 c360 12 wC360.S0 limO = true := by decide +kernel
theorem eC360t : edgeOk2 (σE wC360.S0 c55 []) c360 c55 12 wC360.S0 limO = true := by decide +kernel
theorem eC65 : edgeOk2 (σE wC65.S1 h7 []) c65 h7 0 wC65.S1 limF = true := by decide +kernel

end

end ProverAsm.Bus.X64.FoldWindow
