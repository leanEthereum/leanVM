module

public import ProverAsm.Commit.X64.Complete.Cuts
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Div
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Complete.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderComplete

/-!
# `MerkleBuilder::complete`: the whole level's walks

The walk from `c2` (`w2`): a zero `n`'s panic (`w2P`), no level to climb (the return) or the loop (`c5`); from
`c5` (`w5`) to the call of `hash_many_from_state_uninit`; from `c5r` (`w5r`) to the next level (`c5`) or the
return; the edges' checks.
-/

namespace ProverAsm.Commit.X64.Complete

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Commit.MerkleBuilderComplete

set_option Elab.async false

@[expose] public section

sym_walk w2 := run code (jumpTable code) cuts c2.i c2.S
sym_walk w2P := run code (jumpTable code) cuts 181 w2.S0
sym_walk w5 := run code (jumpTable code) cuts c5.i c5.S
sym_walk w5r := run code (jumpTable code) cuts c5r.i c5r.S

/-- The panic's state does not read the return address. -/
theorem w2_noRet : stFree none w2.S0 = true := by decide +kernel

theorem e2_exit : exitOk fsz c2.toCut w2.S1 (.var 16) limF = true := by decide +kernel

/-- The ghosts at `c5`: `(2N) >> cut`, the level, the count, `log2 n` levels left, `2N`. -/
def σ2_5 : List (Nat × Sym) := [(25, aSym), (26, .var 21), (28, .var 20), (29, logSym), (30, twoNSym), (43, .load 1 248 8)]

theorem e2_5_ok : edgeOkF 18 σ2_5 c2 c5 2 w2.S2 limF = true := by decide +kernel
theorem e2_5_cov : (c2.dirty ++ limF).all (covered σ2_5 [] c2 c5) = true := by decide +kernel
theorem e2_5_ww : writesWithin w2.S2 limF = true := by decide +kernel

/-- The call's arguments: the level's nodes (RDI, RSI bytes), 64 bytes each, `ZERO_STATE` (RCX), the next
level's (R8, R9 bytes). -/
theorem w5_regs : w5.S0.reg .rdi = some (.bin .add .W64 (.var 43)
      (.bin .shl .W64 (.bin .sub .W64 (.var 25) (.bin .shr .W64 (.var 30) (.un .trunc .W32 (.var 26))))
        (.lit 5))) ∧
    w5.S0.reg .rsi = some (.bin .shl .W64 (.var 28) (.lit 5)) ∧ w5.S0.reg .rdx = some (.lit 64) ∧
    w5.S0.reg .rcx = some (.label ".Lanon.8452a034753561ef8dfe2924a1481160.226") ∧
    w5.S0.reg .r8 = some (.bin .add .W64 (.var 43)
      (.bin .shl .W64 (.bin .sub .W64 (.var 25) (.bin .shr .W64 (.var 30) (.bin .add .W64 (.var 26) (.lit 1))))
        (.lit 5))) ∧
    w5.S0.reg .r9 = some (.bin .shl .W64 (.bin .shr .W64 (.var 28) (.lit 1)) (.lit 5)) ∧
    w5.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel

/-- The ghosts after the call: the next level and its count. -/
def σ5 : List (Nat × Sym) := [(26, .bin .add .W64 (.var 26) (.lit 1)), (28, .bin .shr .W64 (.var 28) (.lit 1))]

theorem e5_ok : callOk2 σ5 [] [] c5 c5r 2 w5.S0 limF [] [] = true := by decide +kernel
theorem e5_cov : (c5.dirty ++ limF ++ []).all (covered σ5 (exOf [] []) c5 c5r) = true := by decide +kernel
theorem e5_ww : writesWithin w5.S0 limF = true := by decide +kernel

/-- The ghosts at the next level: one level left fewer. -/
def σ5r : List (Nat × Sym) := [(29, .bin .sub .W64 (.var 29) (.lit 1))]

theorem e5r_ok : edgeOkF 18 σ5r c5r c5 2 w5r.S0 limF = true := by decide +kernel
theorem e5r_cov : (c5r.dirty ++ limF).all (covered σ5r [] c5r c5) = true := by decide +kernel
theorem e5r_ww : writesWithin w5r.S0 limF = true := by decide +kernel
theorem e5r_exit : exitOk fsz c5r.toCut w5r.S1 (.var 16) limF = true := by decide +kernel

end

end ProverAsm.Commit.X64.Complete
