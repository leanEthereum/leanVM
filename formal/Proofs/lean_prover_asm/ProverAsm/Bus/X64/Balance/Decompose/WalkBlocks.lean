module

public import ProverAsm.Bus.X64.Balance.Decompose.Block
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Decompose.Block
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance
import ProverAsm.Heavy

/-!
# `decompose_prove`'s blocks loop: the walks of the owned blocks

The walks from the blocks loop's cuts through an owned block (`Decompose.Block`), one per side, and their leaves'
checks: the head's walk (`w_cD s`) is its label, an edge to `cO s` that writes nothing (`w_cD_ok`).
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.LeafProveBalance

set_option Elab.async false

@[expose] public section

sym_walk w_cD0 := run code jumpTargets cutsB (cD 0).i (cD 0).S

sym_walk w_cD1 := run code jumpTargets cutsB (cD 1).i (cD 1).S

sym_walk w_cD2 := run code jumpTargets cutsB (cD 2).i (cD 2).S

/-- The head's walk to `cO s`: an edge that writes nothing, `cO s`'s new region from 7 on. -/
def cDChk (s : Nat) (S : SState) : Bool :=
  edgeOk2 [] (cD s) (cO s) 7 S [] && ((cD s).dirty ++ []).all (covered [] [] (cD s) (cO s)) && S.mem.isEmpty

theorem w_cD0_ok : cDChk 0 w_cD0.S0 = true := by heavy_decide

theorem w_cD1_ok : cDChk 1 w_cD1.S0 = true := by heavy_decide

theorem w_cD2_ok : cDChk 2 w_cD2.S0 = true := by heavy_decide

sym_walk w_cO0 := run code jumpTargets cutsB (cO 0).i (cO 0).S

sym_walk w_cO1 := run code jumpTargets cutsB (cO 1).i (cO 1).S

sym_walk w_cO2 := run code jumpTargets cutsB (cO 2).i (cO 2).S

sym_walk w_cH0 := run code jumpTargets cutsB (cH 0).i (cH 0).S

sym_walk w_cH1 := run code jumpTargets cutsB (cH 1).i (cH 1).S

sym_walk w_cH2 := run code jumpTargets cutsB (cH 2).i (cH 2).S

sym_walk w_cBk0 := run code jumpTargets cutsB (cBk 0).i (cBk 0).S

sym_walk w_cBk1 := run code jumpTargets cutsB (cBk 1).i (cBk 1).S

sym_walk w_cBk2 := run code jumpTargets cutsB (cBk 2).i (cBk 2).S

sym_walk w_cOw0 := run code jumpTargets cutsB (cOw 0).i (cOw 0).S

sym_walk w_cOw1 := run code jumpTargets cutsB (cOw 1).i (cOw 1).S

sym_walk w_cOw2 := run code jumpTargets cutsB (cOw 2).i (cOw 2).S

sym_walk w_cA0 := run code jumpTargets cutsB (cA 0).i (cA 0).S

sym_walk w_cA1 := run code jumpTargets cutsB (cA 1).i (cA 1).S

sym_walk w_cA2 := run code jumpTargets cutsB (cA 2).i (cA 2).S

sym_walk w_cSel0 := run code jumpTargets cutsB (cSel 0).i (cSel 0).S

sym_walk w_cSel1 := run code jumpTargets cutsB (cSel 1).i (cSel 1).S

sym_walk w_cSel2 := run code jumpTargets cutsB (cSel 2).i (cSel 2).S

sym_walk w_cP20 := run code jumpTargets cutsB (cP2 0).i (cP2 0).S

sym_walk w_cP21 := run code jumpTargets cutsB (cP2 1).i (cP2 1).S

sym_walk w_cP22 := run code jumpTargets cutsB (cP2 2).i (cP2 2).S

sym_walk w_cS10 := run code jumpTargets cutsB (cS1 0).i (cS1 0).S

sym_walk w_cS11 := run code jumpTargets cutsB (cS1 1).i (cS1 1).S

sym_walk w_cS12 := run code jumpTargets cutsB (cS1 2).i (cS1 2).S

sym_walk w_cE0 := run code jumpTargets cutsB (cE 0).i (cE 0).S

sym_walk w_cE1 := run code jumpTargets cutsB (cE 1).i (cE 1).S

sym_walk w_cE2 := run code jumpTargets cutsB (cE 2).i (cE 2).S

sym_walk w_cF0 := run code jumpTargets cutsB (cF 0).i (cF 0).S

sym_walk w_cF1 := run code jumpTargets cutsB (cF 1).i (cF 1).S

sym_walk w_cF2 := run code jumpTargets cutsB (cF 2).i (cF 2).S

sym_walk w_cC0 := run code jumpTargets cutsB (cC 0).i (cC 0).S

sym_walk w_cC1 := run code jumpTargets cutsB (cC 1).i (cC 1).S

sym_walk w_cC2 := run code jumpTargets cutsB (cC 2).i (cC 2).S

sym_walk w_cAc0 := run code jumpTargets cutsB (cAc 0).i (cAc 0).S

sym_walk w_cAc1 := run code jumpTargets cutsB (cAc 1).i (cAc 1).S

sym_walk w_cAc2 := run code jumpTargets cutsB (cAc 2).i (cAc 2).S

sym_walk w_cFr0 := run code jumpTargets cutsB (cFr 0).i (cFr 0).S

sym_walk w_cFr1 := run code jumpTargets cutsB (cFr 1).i (cFr 1).S

sym_walk w_cFr2 := run code jumpTargets cutsB (cFr 2).i (cFr 2).S

end

end ProverAsm.Bus.X64.Balance
