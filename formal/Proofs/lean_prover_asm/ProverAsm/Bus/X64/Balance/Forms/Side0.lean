module

public import ProverAsm.Bus.X64.Balance.Forms.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Rt
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Forms.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# `prove_balance`'s forms: side 0
-/

namespace ProverAsm.Bus.X64.Balance.Forms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Balance
open ProverX64V3Clmul.Bus.LeafProveBalance

set_option Elab.async false

@[expose] public section

sym_walk wS := run code jumpTargets fcuts cS.i cS.S
sym_walk wM0 := run code jumpTargets fcuts (cM 0).i (cM 0).S
sym_walk wB0 := run code jumpTargets fcuts (cB 0).i (cB 0).S
sym_walk wA00 := run code jumpTargets fcuts (cA 0 0).i (cA 0 0).S
sym_walk wZ00 := run code jumpTargets fcuts (cZ 0 0).i (cZ 0 0).S
sym_walk wA01 := run code jumpTargets fcuts (cA 0 1).i (cA 0 1).S

end

end ProverAsm.Bus.X64.Balance.Forms

namespace ProverAsm.Bus.X64.Balance.Forms
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Balance
open ProverX64V3Clmul.Bus.LeafProveBalance
set_option Elab.async false
sym_walk wZ05 := run code jumpTargets fcuts (cZ 0 5).i (cZ 0 5).S
sym_walk wM1 := run code jumpTargets fcuts (cM 1).i (cM 1).S
sym_walk wZ25 := run code jumpTargets fcuts (cZ 2 5).i (cZ 2 5).S

example : callOk2 [] [(.rax, 201)] [] cS (cM 0) 7 wS.S0 [(0, 0, 2416)] [] [] = true := by decide +kernel
example : edgeOk2 [(78, .var 201)] (cM 0) (cB 0) 7 wM0.S1 [] = true := by decide +kernel
example : callOk2 [] [(.rax, 200)] [] (cB 0) (cA 0 0) 9 wB0.S0 [(0, 0, 2416)] [] [] = true := by decide +kernel
example : callOk2 [] [] [] (cA 0 0) (cZ 0 0) 9 wA00.S0 [(0, 0, 2416)] [] [] = true := by decide +kernel
example : callOk2 [(210, .ptr 9 0)] [(.rax, 200)] [] (cZ 0 0) (cA 0 1) 9 wZ00.S0 [(0, 0, 2416), (8, 0, 432), (9, 0, 360)] [] [] = true := by decide +kernel
example : callOk2 [(78, .ptr 8 0)] [(.rax, 201)] [] (cZ 0 5) (cM 1) 8 wZ05.S0 [(0, 0, 2416), (8, 0, 432), (9, 0, 24 * 137)] [] [] = true := by decide +kernel
example : edgeOk2 [(34, .lit 0), (35, .lit 8), (36, .lit 0), (80, .ptr 8 0)] (cZ 2 5) (cD 0) 7 wZ25.S0 [(0, 0, 2416), (8, 0, 432), (9, 0, 24 * 137)] = true := by decide +kernel
end ProverAsm.Bus.X64.Balance.Forms
