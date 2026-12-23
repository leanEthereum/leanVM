module

public import ProverAsm.Bus.X64.Balance.Decompose.Block
public import ProverAsm.Bus.X64.Balance.LeafChk
public import ProverAsm.Bus.X64.Balance.Forms.Edges
public meta import ProverAsm.Bus.X64.Balance.Forms.Edges
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Contract.Bus.BalanceCallees
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Decompose.Block
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# `decompose_prove`'s jobs loop: the walks

The walks from the jobs loop's cuts and the side's end (`Decompose.Block`), one per side, and their leaves' checks.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.LeafProveBalance

set_option Elab.async false

@[expose] public section

sym_walk w_cJb0 := run code jumpTargets cutsB (cJb 0).i (cJb 0).S

sym_walk w_cJb1 := run code jumpTargets cutsB (cJb 1).i (cJb 1).S

sym_walk w_cJb2 := run code jumpTargets cutsB (cJb 2).i (cJb 2).S

sym_walk w_cJc0 := run code jumpTargets cutsB (cJc 0).i (cJc 0).S

sym_walk w_cJc1 := run code jumpTargets cutsB (cJc 1).i (cJc 1).S

sym_walk w_cJc2 := run code jumpTargets cutsB (cJc 2).i (cJc 2).S

/-- Job `j`'s `κ` (ghost 141), column (142) and the column's slice's address (148), from region 7, the job. -/
def σJc : List (Nat × Sym) :=
  [(141, .load 7 8 8), (142, .load 7 0 8), (148, addS (.var 24) (.bin .shl .W64 (.load 7 0 8) (.lit 4)))]

/-- `cJb s`'s walk: the panics at `κ` past `μ` (`S0`) and at the column past `cols`' length (`S1`), and the column's
slice (`S1`, an edge that writes nothing, region 8 new). -/
def cJbChk (s : Nat) (S0 S1 : SState) : Bool :=
  Forms.stopChk S0 && Forms.stopChk S1 && quietChk σJc (cJb s) (cJc s) 8 S1

theorem w_cJb0_ok : cJbChk 0 w_cJb0.S0 w_cJb0.S1 = true := by decide +kernel

theorem w_cJb1_ok : cJbChk 1 w_cJb1.S0 w_cJb1.S1 = true := by decide +kernel

theorem w_cJb2_ok : cJbChk 2 w_cJb2.S0 w_cJb2.S1 = true := by decide +kernel

/-- `primitives::multilinear::mle_eval_par`'s symbol. -/
def mleEvalParSym : String := "_RNvNtCs7VU6Pm764Vb_21primitives_x86v3clmul11multilinear12mle_eval_par"

/-- The call of `mle_eval_par` at 5273: the result at `1248` (ghosts 144 to 146) its memory results, the job's address
(ghost 143) region 7's base, the table the column's slice (region 8), the point `ζ`'s buffer (ghost 55) and `κ`
(141). -/
def cbM (s : Nat) : CallB :=
  { B := cJm s, p := 7, res := [], resM := [(0, 1256, 144), (0, 1264, 145), (0, 1272, 146)],
    clim := [(0, 1256, 1280)], σ := some [(143, .ptr 7 0)], ws := some [⟨0, 0, 8, .retAddr⟩],
    args := [(.rdi, .ptr 0 1256), (.rsi, .load 8 0 8), (.rdx, .load 8 8 8), (.rcx, .var 55), (.r8, .var 141)] }

/-- `cJc s`'s walk's one leaf, the call of `mle_eval_par`. -/
def cJcChk (s : Nat) (S : SState) : Bool := leafOk (cJc s) (.callTo (cbM s)) ⟨[], S, .call mleEvalParSym 5274⟩

theorem w_cJc0_ok : cJcChk 0 w_cJc0.S0 = true := by decide +kernel

theorem w_cJc1_ok : cJcChk 1 w_cJc1.S0 = true := by decide +kernel

theorem w_cJc2_ok : cJcChk 2 w_cJc2.S0 = true := by decide +kernel

sym_walk w_cJm0 := run code jumpTargets cutsB (cJm 0).i (cJm 0).S

sym_walk w_cJm1 := run code jumpTargets cutsB (cJm 1).i (cJm 1).S

sym_walk w_cJm2 := run code jumpTargets cutsB (cJm 2).i (cJm 2).S

/-- The call of `observe` at 5276: the `ProverState` (ghost 30) at RDI, job `j`'s value at `1248` at RSI; it
returns to 5277 writing nothing of the cut's regions but the return address. -/
def cbO (s : Nat) : CallB :=
  { B := cJo s, p := 7, res := [], σ := some [], ws := some [⟨0, 0, 8, .retAddr⟩],
    args := [(.rdi, .var 30), (.rsi, .ptr 0 1256)] }

/-- `cJm s`'s walk's one leaf, the call of `observe`. -/
def cJmChk (s : Nat) (S : SState) : Bool :=
  leafOk (cJm s) (.callTo (cbO s)) ⟨[], S, .call ProverAsm.Statement.TranscriptTier.observeSym 5277⟩

theorem w_cJm0_ok : cJmChk 0 w_cJm0.S0 = true := by decide +kernel

theorem w_cJm1_ok : cJmChk 1 w_cJm1.S0 = true := by decide +kernel

theorem w_cJm2_ok : cJmChk 2 w_cJm2.S0 = true := by decide +kernel

sym_walk w_cJo0 := run code jumpTargets cutsB (cJo 0).i (cJo 0).S

sym_walk w_cJo1 := run code jumpTargets cutsB (cJo 1).i (cJo 1).S

sym_walk w_cJo2 := run code jumpTargets cutsB (cJo 2).i (cJo 2).S

/-- The call of `send` at 5283: the `ProverState` (ghost 30) at RDI, job `j`'s value copied to `272` at RSI; it
returns to 5284 writing the copy (frame `280` to `304`) and the return address. -/
def cbS (s : Nat) : CallB :=
  { B := cJs s, p := 7, res := [], σ := some [],
    ws := some [⟨0, 0, 8, .retAddr⟩, ⟨0, 296, 8, .var 146⟩, ⟨0, 288, 8, .var 145⟩, ⟨0, 280, 8, .var 144⟩],
    args := [(.rdi, .var 30), (.rsi, .ptr 0 280)] }

/-- `cJo s`'s walk's one leaf, the call of `send`. -/
def cJoChk (s : Nat) (S : SState) : Bool :=
  leafOk (cJo s) (.callTo (cbS s)) ⟨[], S, .call ProverAsm.Contract.Bus.BalanceCallees.sendLabel 5284⟩

theorem w_cJo0_ok : cJoChk 0 w_cJo0.S0 = true := by decide +kernel

theorem w_cJo1_ok : cJoChk 1 w_cJo1.S0 = true := by decide +kernel

theorem w_cJo2_ok : cJoChk 2 w_cJo2.S0 = true := by decide +kernel

sym_walk w_cJs0 := run code jumpTargets cutsB (cJs 0).i (cJs 0).S

sym_walk w_cJs1 := run code jumpTargets cutsB (cJs 1).i (cJs 1).S

sym_walk w_cJs2 := run code jumpTargets cutsB (cJs 2).i (cJs 2).S

sym_walk w_cJa0 := run code jumpTargets cutsB (cJa 0).i (cJa 0).S

sym_walk w_cJa1 := run code jumpTargets cutsB (cJa 1).i (cJa 1).S

sym_walk w_cJa2 := run code jumpTargets cutsB (cJa 2).i (cJa 2).S

sym_walk w_cJp0 := run code jumpTargets cutsB (cJp 0).i (cJp 0).S

sym_walk w_cJp1 := run code jumpTargets cutsB (cJp 1).i (cJp 1).S

sym_walk w_cJp2 := run code jumpTargets cutsB (cJp 2).i (cJp 2).S

sym_walk w_cJg0 := run code jumpTargets cutsB (cJg 0).i (cJg 0).S

sym_walk w_cJg1 := run code jumpTargets cutsB (cJg 1).i (cJg 1).S

sym_walk w_cJg2 := run code jumpTargets cutsB (cJg 2).i (cJg 2).S

sym_walk w_cJw0 := run code jumpTargets cutsB (cJw 0).i (cJw 0).S

sym_walk w_cJw1 := run code jumpTargets cutsB (cJw 1).i (cJw 1).S

sym_walk w_cJw2 := run code jumpTargets cutsB (cJw 2).i (cJw 2).S

sym_walk w_cS0 := run code jumpTargets cutsB (cS 0).i (cS 0).S

sym_walk w_cS1 := run code jumpTargets cutsB (cS 1).i (cS 1).S

sym_walk w_cS2 := run code jumpTargets cutsB (cS 2).i (cS 2).S

end

end ProverAsm.Bus.X64.Balance
