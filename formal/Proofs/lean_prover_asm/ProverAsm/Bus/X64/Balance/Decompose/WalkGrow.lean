module

public import ProverAsm.Bus.X64.Balance.Decompose.WalkClaims
public import ProverAsm.Bus.X64.Balance.LeafChk
public import ProverAsm.Contract.Bus.BalanceCallees
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Decompose.Block
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# `decompose_prove`'s blocks loop: the walks around the jobs' `grow_one`

The jobs' scan's head (`cJh s`) steps to a new job's slot (`cN s`, room in the jobs' buffer), calls
`RawVec<(usize, usize)>::grow_one` on the jobs when they are full (back at `cG s`), or to the next job (`cJ s`).
After the call the walk reloads the jobs' new buffer (`cGr s`) and goes to the new job's slot.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.LeafProveBalance

set_option Elab.async false

@[expose] public section

sym_walk w_cJh0 := run code jumpTargets cutsB (cJh 0).i (cJh 0).S

sym_walk w_cJh1 := run code jumpTargets cutsB (cJh 1).i (cJh 1).S

sym_walk w_cJh2 := run code jumpTargets cutsB (cJh 2).i (cJh 2).S

sym_walk w_cG0 := run code jumpTargets cutsB (cG 0).i (cG 0).S

sym_walk w_cG1 := run code jumpTargets cutsB (cG 1).i (cG 1).S

sym_walk w_cG2 := run code jumpTargets cutsB (cG 2).i (cG 2).S

sym_walk w_cGr0 := run code jumpTargets cutsB (cGr 0).i (cGr 0).S

sym_walk w_cGr1 := run code jumpTargets cutsB (cGr 1).i (cGr 1).S

sym_walk w_cGr2 := run code jumpTargets cutsB (cGr 2).i (cGr 2).S

/-- The call of `grow_one` on the jobs at 5020: their capacity and buffer (`736`, `744`) its memory results
(ghosts 84, 82), the other ghosts as they were. -/
def cbG (s : Nat) : CallB :=
  { B := cG s, p := 8, res := [], resM := [(0, 744, 84), (0, 752, 82)], clim := [(0, 744, 760)], σ := some [],
    ws := some [⟨0, 0, 8, .retAddr⟩], args := [(.rdi, .ptr 0 744)] }

/-- `cJh s`'s walk: a new job's slot (`S0`, the jobs' length not their capacity), `grow_one` (`S1`, the jobs full),
the job (`S2`). -/
def cJhChk (s : Nat) (S0 S1 S2 : SState) : Bool :=
  quietChk [] (cJh s) (cN s) 8 S0 &&
    leafOk (cJh s) (.callTo (cbG s)) ⟨[], S1, .call ProverAsm.Contract.Bus.BalanceCallees.pairGrowOneLabel 5021⟩ &&
    quietChk [] (cJh s) (cJ s) 8 S2

/-- `cG s`'s walk to the jobs' reload, writing nothing. -/
def cGChk (s : Nat) (S : SState) : Bool := quietChk [] (cG s) (cGr s) 8 S

/-- The new job's slot's address (ghost 123), past the jobs in the new buffer. -/
def σGr : List (Nat × Sym) := [(123, addS (.var 82) (.bin .shl .W64 (.var 83) (.lit 4)))]

/-- `cGr s`'s walk: the new buffer copied to `8`, to the new job's slot (region 8, new). -/
def cGrChk (s : Nat) (S : SState) : Bool :=
  edgeOk2 σGr (cGr s) (cN s) 8 S limO && ((cGr s).dirty ++ limO).all (covered σGr [] (cGr s) (cN s))

theorem w_cJh0_ok : cJhChk 0 w_cJh0.S0 w_cJh0.S1 w_cJh0.S2 = true := by decide +kernel

theorem w_cJh1_ok : cJhChk 1 w_cJh1.S0 w_cJh1.S1 w_cJh1.S2 = true := by decide +kernel

theorem w_cJh2_ok : cJhChk 2 w_cJh2.S0 w_cJh2.S1 w_cJh2.S2 = true := by decide +kernel

theorem w_cG0_ok : cGChk 0 w_cG0.S0 = true := by decide +kernel

theorem w_cG1_ok : cGChk 1 w_cG1.S0 = true := by decide +kernel

theorem w_cG2_ok : cGChk 2 w_cG2.S0 = true := by decide +kernel

theorem w_cGr0_ok : cGrChk 0 w_cGr0.S0 = true := by decide +kernel

theorem w_cGr1_ok : cGrChk 1 w_cGr1.S0 = true := by decide +kernel

theorem w_cGr2_ok : cGrChk 2 w_cGr2.S0 = true := by decide +kernel

end

end ProverAsm.Bus.X64.Balance
