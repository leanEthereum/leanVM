module

public import ProverAsm.Bus.X64.Balance.Decompose.Block
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Decompose.Block
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance
public import ProverAsm.Bus.X64.Balance.Forms.Edges
public meta import ProverAsm.Bus.X64.Balance.Forms.Edges
import ProverAsm.Heavy

/-!
# `decompose_prove`'s blocks loop: the walks of the framework blocks

The walks from the cuts of a framework block's coordinates, the claims' and jobs' scans (`Decompose.Block`), one per side.

The coordinates loop's leaves write nothing: `cK s` steps to the loop's step (`cKs s`, a tag not `1` or `2`) or to
`cKv s` (its column read), `cKs s` to the blocks loop's head (the coordinates' end) or to the next coordinate.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.LeafProveBalance

set_option Elab.async false

@[expose] public section

sym_walk w_cK0 := run code jumpTargets cutsB (cK 0).i (cK 0).S

sym_walk w_cK1 := run code jumpTargets cutsB (cK 1).i (cK 1).S

sym_walk w_cK2 := run code jumpTargets cutsB (cK 2).i (cK 2).S

sym_walk w_cKs0 := run code jumpTargets cutsB (cKs 0).i (cKs 0).S

sym_walk w_cKs1 := run code jumpTargets cutsB (cKs 1).i (cKs 1).S

sym_walk w_cKs2 := run code jumpTargets cutsB (cKs 2).i (cKs 2).S

/-- The coordinate's address (ghost 94) as region 8's base, which `cK s` holds it as. -/
def σK : List (Nat × Sym) := [(94, .ptr 8 0)]

/-- The next coordinate's address, 32 bytes on. -/
def σKs : List (Nat × Sym) := [(94, addS (.lit 32) (.var 94))]

/-- `cK s`'s walk: the loop's step (`S0`, a tag not `1` or `2`), `cKv s` (the same state, a tag `1` or `2`). -/
def cKChk (s : Nat) (S : SState) : Bool := quietChk σK (cK s) (cKs s) 8 S && quietChk [] (cK s) (cKv s) 8 S

theorem w_cK0_ok : cKChk 0 w_cK0.S0 = true := by heavy_decide

theorem w_cK1_ok : cKChk 1 w_cK1.S0 = true := by heavy_decide

theorem w_cK2_ok : cKChk 2 w_cK2.S0 = true := by heavy_decide

/-- `cKs s`'s walk: the blocks loop's head (the coordinates' end), the next coordinate (the same state). -/
def cKsChk (s : Nat) (S : SState) : Bool := quietChk [] (cKs s) (cH s) 8 S && quietChk σKs (cKs s) (cK s) 8 S

theorem w_cKs0_ok : cKsChk 0 w_cKs0.S0 = true := by heavy_decide

theorem w_cKs1_ok : cKsChk 1 w_cKs1.S0 = true := by heavy_decide

theorem w_cKs2_ok : cKsChk 2 w_cKs2.S0 = true := by heavy_decide

sym_walk w_cKv0 := run code jumpTargets cutsB (cKv 0).i (cKv 0).S

sym_walk w_cKv1 := run code jumpTargets cutsB (cKv 1).i (cKv 1).S

sym_walk w_cKv2 := run code jumpTargets cutsB (cKv 2).i (cKv 2).S

/-- Ghost 94 the coordinate's address (region 8's base), 96 its column. -/
def σKv : List (Nat × Sym) := [(94, .ptr 8 0), (96, .load 8 8 8)]

/-- The jobs' scan from its first job: RAX the jobs' bytes (ghost 122), RDX their buffer (123). -/
def σKJ : List (Nat × Sym) := σKv ++ [(122, .bin .shl .W64 (.var 83) (.lit 4)), (123, .var 82)]

/-- The claims' scan from its first claim at `κ = 0`: RAX its offset (ghost 124), region 8 at the claims' buffer. -/
def σKQ0 : List (Nat × Sym) := σKv ++ [(124, .lit 0), (125, .var 35)]

/-- The claims' scan from its first claim at `κ > 0`: region 8 at the claims' buffer. -/
def σKQ : List (Nat × Sym) := σKv ++ [(125, .var 35)]

/-- `cKv s`'s walk: the jobs' scan (no claims), the claims' scan at `κ > 0` or at `κ = 0`. -/
def cKvChk (s : Nat) (S0 S1 S2 : SState) : Bool :=
  quietChk σKJ (cKv s) (cJh s) 8 S0 && quietChk σKQ (cKv s) (cQ s) 8 S1 && quietChk σKQ0 (cKv s) (cQ0 s) 8 S2

theorem w_cKv0_ok : cKvChk 0 w_cKv0.S0 w_cKv0.S1 w_cKv0.S2 = true := by heavy_decide

theorem w_cKv1_ok : cKvChk 1 w_cKv1.S0 w_cKv1.S1 w_cKv1.S2 = true := by heavy_decide

theorem w_cKv2_ok : cKvChk 2 w_cKv2.S0 w_cKv2.S1 w_cKv2.S2 = true := by heavy_decide

/-- The next claim at `κ = 0`: its offset (ghost 124) and address (125), 56 bytes on. -/
def σQ0n : List (Nat × Sym) :=
  [(124, .bin .add .W64 (.lit 56) (.var 124)), (125, .bin .add .W64 (.var 35) (.bin .add .W64 (.lit 56) (.var 124)))]

/-- The jobs' scan from its first job: RAX the jobs' bytes (ghost 122), RDX their buffer (123). -/
def σJh : List (Nat × Sym) := [(122, .bin .shl .W64 (.var 83) (.lit 4)), (123, .var 82)]

/-- The next job: the bytes left (ghost 122) 16 fewer, its address (123) 16 bytes on. -/
def σJn : List (Nat × Sym) := [(122, .bin .add .W64 (.lit 18446744073709551600) (.var 122)), (123, .ptr 8 16)]

/-- `cQ0 s`'s walk: the scan's head (a claim not a match, `S0` and `S1`) or the loop's step (a match, `S1`). -/
def cQ0Chk (s : Nat) (S0 S1 : SState) : Bool :=
  quietChk [] (cQ0 s) (cQ0h s) 8 S0 && quietChk [] (cQ0 s) (cQ0h s) 8 S1 && quietChk [] (cQ0 s) (cKs s) 8 S1

/-- `cQ0h s`'s walk: the jobs' scan (the claims' end) or the next claim. -/
def cQ0hChk (s : Nat) (S0 S1 : SState) : Bool := quietChk σJh (cQ0h s) (cJh s) 8 S0 && quietChk σQ0n (cQ0h s) (cQ0 s) 8 S1

/-- `cJ s`'s walk: the scan's head (a job not a match, `S0` and `S1`) or the loop's step (a match, `S1`). -/
def cJChk (s : Nat) (S0 S1 : SState) : Bool :=
  quietChk σJn (cJ s) (cJh s) 8 S0 && quietChk σJn (cJ s) (cJh s) 8 S1 && quietChk [] (cJ s) (cKs s) 8 S1

/-- `cJh s` to its job (`S2`). -/
def cJhJChk (s : Nat) (S2 : SState) : Bool := quietChk [] (cJh s) (cJ s) 8 S2

sym_walk w_cQ00 := run code jumpTargets cutsB (cQ0 0).i (cQ0 0).S

sym_walk w_cQ01 := run code jumpTargets cutsB (cQ0 1).i (cQ0 1).S

sym_walk w_cQ02 := run code jumpTargets cutsB (cQ0 2).i (cQ0 2).S

sym_walk w_cQ0h0 := run code jumpTargets cutsB (cQ0h 0).i (cQ0h 0).S

sym_walk w_cQ0h1 := run code jumpTargets cutsB (cQ0h 1).i (cQ0h 1).S

sym_walk w_cQ0h2 := run code jumpTargets cutsB (cQ0h 2).i (cQ0h 2).S

sym_walk w_cQ0 := run code jumpTargets cutsB (cQ 0).i (cQ 0).S

sym_walk w_cQ1 := run code jumpTargets cutsB (cQ 1).i (cQ 1).S

sym_walk w_cQ2 := run code jumpTargets cutsB (cQ 2).i (cQ 2).S

sym_walk w_cQh0 := run code jumpTargets cutsB (cQh 0).i (cQh 0).S

sym_walk w_cQh1 := run code jumpTargets cutsB (cQh 1).i (cQh 1).S

sym_walk w_cQh2 := run code jumpTargets cutsB (cQh 2).i (cQh 2).S

sym_walk w_cPt0 := run code jumpTargets cutsB (cPt 0).i (cPt 0).S

sym_walk w_cPt1 := run code jumpTargets cutsB (cPt 1).i (cPt 1).S

sym_walk w_cPt2 := run code jumpTargets cutsB (cPt 2).i (cPt 2).S

sym_walk w_cJ0 := run code jumpTargets cutsB (cJ 0).i (cJ 0).S

sym_walk w_cJ1 := run code jumpTargets cutsB (cJ 1).i (cJ 1).S

sym_walk w_cJ2 := run code jumpTargets cutsB (cJ 2).i (cJ 2).S

sym_walk w_cJh0 := run code jumpTargets cutsB (cJh 0).i (cJh 0).S

sym_walk w_cJh1 := run code jumpTargets cutsB (cJh 1).i (cJh 1).S

sym_walk w_cJh2 := run code jumpTargets cutsB (cJh 2).i (cJh 2).S

sym_walk w_cN0 := run code jumpTargets cutsB (cN 0).i (cN 0).S

sym_walk w_cN1 := run code jumpTargets cutsB (cN 1).i (cN 1).S

sym_walk w_cN2 := run code jumpTargets cutsB (cN 2).i (cN 2).S

sym_walk w_cG0 := run code jumpTargets cutsB (cG 0).i (cG 0).S

sym_walk w_cG1 := run code jumpTargets cutsB (cG 1).i (cG 1).S

sym_walk w_cG2 := run code jumpTargets cutsB (cG 2).i (cG 2).S

sym_walk w_cGr0 := run code jumpTargets cutsB (cGr 0).i (cGr 0).S

sym_walk w_cGr1 := run code jumpTargets cutsB (cGr 1).i (cGr 1).S

sym_walk w_cGr2 := run code jumpTargets cutsB (cGr 2).i (cGr 2).S

sym_walk w_cKc0 := run code jumpTargets cutsB (cKc 0).i (cKc 0).S

sym_walk w_cKc1 := run code jumpTargets cutsB (cKc 1).i (cKc 1).S

sym_walk w_cKc2 := run code jumpTargets cutsB (cKc 2).i (cKc 2).S

theorem w_cQ00_ok : cQ0Chk 0 w_cQ00.S0 w_cQ00.S1 = true := by heavy_decide

theorem w_cQ0h0_ok : cQ0hChk 0 w_cQ0h0.S0 w_cQ0h0.S1 = true := by heavy_decide

theorem w_cJ0_ok : cJChk 0 w_cJ0.S0 w_cJ0.S1 = true := by heavy_decide

theorem w_cJh0_J : cJhJChk 0 w_cJh0.S2 = true := by heavy_decide

theorem w_cQ01_ok : cQ0Chk 1 w_cQ01.S0 w_cQ01.S1 = true := by heavy_decide

theorem w_cQ0h1_ok : cQ0hChk 1 w_cQ0h1.S0 w_cQ0h1.S1 = true := by heavy_decide

theorem w_cJ1_ok : cJChk 1 w_cJ1.S0 w_cJ1.S1 = true := by heavy_decide

theorem w_cJh1_J : cJhJChk 1 w_cJh1.S2 = true := by heavy_decide

theorem w_cQ02_ok : cQ0Chk 2 w_cQ02.S0 w_cQ02.S1 = true := by heavy_decide

theorem w_cQ0h2_ok : cQ0hChk 2 w_cQ0h2.S0 w_cQ0h2.S1 = true := by heavy_decide

theorem w_cJ2_ok : cJChk 2 w_cJ2.S0 w_cJ2.S1 = true := by heavy_decide

theorem w_cJh2_J : cJhJChk 2 w_cJh2.S2 = true := by heavy_decide

end

end ProverAsm.Bus.X64.Balance
