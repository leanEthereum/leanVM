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
# `MerkleBuilder::complete`: the climb's loop's walks

The walk from `c10` (`w10`) to the call of `hash_many_from_state_uninit`, and from `c10r` (`w10r`) to the next
level (`c10`) or the climb's end (`c12`); the edges' checks.
-/

namespace ProverAsm.Commit.X64.Complete

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Commit.MerkleBuilderComplete

set_option Elab.async false

@[expose] public section

sym_walk w10 := run code (jumpTable code) cuts c10.i c10.S
sym_walk w10r := run code (jumpTable code) cuts c10r.i c10r.S

/-- The call's arguments: the level's nodes from `first` (RDI, RSI bytes), 64 bytes each, `ZERO_STATE`
(RCX), the next level's (R8, R9 bytes). -/
theorem w10_regs : w10.S0.reg .rdi = some (.bin .add .W64 (.bin .add .W64 (.var 43)
      (.bin .shl .W64 (.bin .sub .W64 (.var 25) (.bin .shr .W64 (.var 30) (.un .trunc .W32 (.var 26))))
        (.lit 5))) (.bin .shl .W64 (.var 27) (.lit 5))) ∧
    w10.S0.reg .rsi = some (.bin .shl .W64 (.var 28) (.lit 5)) ∧ w10.S0.reg .rdx = some (.lit 64) ∧
    w10.S0.reg .rcx = some (.label ".Lanon.8452a034753561ef8dfe2924a1481160.226") ∧
    w10.S0.reg .r8 = some (.bin .add .W64 (.bin .add .W64 (.var 43)
      (.bin .shl .W64 (.bin .sub .W64 (.var 25) (.bin .shr .W64 (.var 30) (.bin .add .W64 (.var 26) (.lit 1))))
        (.lit 5))) (.bin .shl .W64 (.bin .shr .W64 (.var 27) (.lit 1)) (.lit 5))) ∧
    w10.S0.reg .r9 = some (.bin .shl .W64 (.bin .shr .W64 (.var 28) (.lit 1)) (.lit 5)) ∧
    w10.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel

/-- The ghosts after the call: the next level, its first node and count. -/
def σ10 : List (Nat × Sym) :=
  [(26, .bin .add .W64 (.var 26) (.lit 1)), (27, .bin .shr .W64 (.var 27) (.lit 1)),
    (28, .bin .shr .W64 (.var 28) (.lit 1))]

theorem e10_ok : callOk2 σ10 [] [] c10 c10r 2 w10.S0 limF [] [] = true := by decide +kernel
theorem e10_cov : (c10.dirty ++ limF ++ []).all (covered σ10 (exOf [] []) c10 c10r) = true := by decide +kernel
theorem e10_ww : writesWithin w10.S0 limF = true := by decide +kernel

/-- The ghosts at the next level: one level left fewer. -/
def σ10r : List (Nat × Sym) := [(29, .bin .sub .W64 (.var 29) (.lit 1))]

theorem e10r_ok : edgeOkF 18 σ10r c10r c10 2 w10r.S0 limF = true := by decide +kernel
theorem e10r_cov : (c10r.dirty ++ limF).all (covered σ10r [] c10r c10) = true := by decide +kernel
theorem e10r_ww : writesWithin w10r.S0 limF = true := by decide +kernel
/-- The ghosts at `c12`: `N` reloaded. -/
def σ10r12 : List (Nat × Sym) := [(42, .load 1 256 8)]

theorem e10r12_ok : edgeOkF 18 σ10r12 c10r c12 2 w10r.S1 limF = true := by decide +kernel
theorem e10r12_cov : (c10r.dirty ++ limF).all (covered σ10r12 [] c10r c12) = true := by decide +kernel
theorem e10r12_ww : writesWithin w10r.S1 limF = true := by decide +kernel

end

end ProverAsm.Commit.X64.Complete
