module

public import ProverAsm.Bus.X64.Balance.Decompose.Block
public import ProverAsm.Bus.X64.Balance.LeafChk
public import ProverAsm.Bus.X64.Balance.Forms.Edges
public meta import ProverAsm.Bus.X64.Balance.Forms.Edges
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Contract.Bus.BalanceCallees
public import Bridge.ProverAsm.Statement.Runtime.Alloc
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

sym_walk w_cJz0 := run code jumpTargets cutsB (cJz 0).i (cJz 0).S

sym_walk w_cJz1 := run code jumpTargets cutsB (cJz 1).i (cJz 1).S

sym_walk w_cJz2 := run code jumpTargets cutsB (cJz 2).i (cJz 2).S

sym_walk w_cJg0 := run code jumpTargets cutsB (cJg 0).i (cJg 0).S

sym_walk w_cJg1 := run code jumpTargets cutsB (cJg 1).i (cJg 1).S

sym_walk w_cJg2 := run code jumpTargets cutsB (cJg 2).i (cJg 2).S

sym_walk w_cJw0 := run code jumpTargets cutsB (cJw 0).i (cJw 0).S

sym_walk w_cJw1 := run code jumpTargets cutsB (cJw 1).i (cJw 1).S

sym_walk w_cJw2 := run code jumpTargets cutsB (cJw 2).i (cJw 2).S

sym_walk w_cS0 := run code jumpTargets cutsB (cS 0).i (cS 0).S

sym_walk w_cS1 := run code jumpTargets cutsB (cS 1).i (cS 1).S

sym_walk w_cS2 := run code jumpTargets cutsB (cS 2).i (cS 2).S

/-- The point's copy's bytes, `24 κ` (ghost 141). -/
abbrev ptBytes : Sym := addS (mulS (.var 141) (.lit 8)) (mulS (mulS (.var 141) (.lit 8)) (.lit 2))

/-- The claim's slot (ghost 149): the claims' end. -/
abbrev slotS : Sym := addS (.var 35) (mulS (.var 36) (.lit 56))

/-- The call of `__rust_alloc(24 κ, 8)` at 5290: the point's copy at ghost 147 (RAX). -/
def cbA (s : Nat) : CallB :=
  { B := cJa s, p := 7, res := [(.rax, 147)], σ := some [], ws := some [⟨0, 0, 8, .retAddr⟩],
    args := [(.rdi, ptBytes), (.rsi, .lit 8)] }

/-- The call of `grow_one` on the claims at 5306: their capacity and buffer (`256`, `264`) its memory results
(ghosts 34, 35), the point's copy `σ`'s. -/
def cbCg (s : Nat) (σ : List (Nat × Sym)) : CallB :=
  { B := cJg s, p := 7, res := [], resM := [(0, 256, 34), (0, 264, 35)], clim := [(0, 256, 272)], σ := some σ,
    ws := some [⟨0, 0, 8, .retAddr⟩], args := [(.rdi, .ptr 0 256)] }

/-- The call of `memcpy` at 5297: `ζ`'s first `κ` scalars to the point's copy. -/
def cbMc (s : Nat) : CallB :=
  { B := cJp s, p := 7, res := [], σ := some [], ws := some [⟨0, 0, 8, .retAddr⟩],
    args := [(.rdi, .var 147), (.rsi, .var 55), (.rdx, ptBytes)] }



/-- `cJs s`'s walk: the claims' room test at `κ = 0`, the point's copy dangling (`S0`), `__rust_alloc` (`S1`,
`κ > 0`). -/
def cJsChk (s : Nat) (S0 S1 : SState) : Bool :=
  leafOk (cJs s) (.edge (cJz s) 7 (some [(147, .lit 8)]) (some [])) ⟨[], S0, .at 5301⟩ &&
    leafOk (cJs s) (.callTo (cbA s)) ⟨[], S1, .call ProverAsm.Runtime.rustAllocLabel 5291⟩

/-- `cJa s`'s walk: the allocation's failure (`S0`), `memcpy` (`S1`). -/
def cJaChk (s : Nat) (S0 S1 : SState) : Bool :=
  leafOk (cJa s) .stop ⟨[], S0, .at 5430⟩ && leafOk (cJa s) (.callTo (cbMc s)) ⟨[], S1, .call "memcpy" 5298⟩

/-- `cJp s`'s walk: the claims' room test. -/
def cJpChk (s : Nat) (S0 : SState) : Bool :=
  leafOk (cJp s) (.edge (cJz s) 7 (some []) (some [])) ⟨[], S0, .at 5301⟩

/-- `cJz s`'s walk: the claim's slot (`S0`, room), `grow_one` (`S1`, the claims full). -/
def cJzChk (s : Nat) (S0 S1 : SState) : Bool :=
  leafOk (cJz s) (.edge (cJw s) 7 (some [(149, slotS)]) (some [])) ⟨[], S0, .at 5241⟩ &&
    leafOk (cJz s) (.callTo (cbCg s [])) ⟨[], S1, .call ProverAsm.Contract.Bus.BalanceCallees.columnClaimGrowOneLabel 5307⟩

/-- `cJg s`'s walk: the claim's slot. -/
def cJgChk (s : Nat) (S0 : SState) : Bool :=
  leafOk (cJg s) (.edge (cJw s) 7 (some [(149, slotS)]) (some [])) ⟨[], S0, .at 5241⟩

/-- The claim's words and the claims' new length, written by `cJw s`'s leaves. -/
def claimWs : List Write :=
  [⟨0, 272, 8, addS (.var 36) (.lit 1)⟩, ⟨7, 48, 8, .var 146⟩, ⟨7, 40, 8, .var 145⟩, ⟨7, 32, 8, .var 144⟩,
    ⟨7, 24, 8, .var 142⟩, ⟨7, 16, 8, .var 141⟩, ⟨7, 8, 8, .var 147⟩, ⟨7, 0, 8, .var 141⟩]

/-- The call of `free` on the jobs' buffer at 5313, after the last job's claim, the leaf writing the claim. -/
def cbFw (s : Nat) : CallB :=
  { B := cS s, p := 7, res := [], σ := some [(36, addS (.var 36) (.lit 1))],
    ws := some (⟨0, 0, 8, .retAddr⟩ :: claimWs), args := [(.rdi, .var 82)] }

/-- `cJw s`'s walk: the side's end with no jobs' buffer (`S0`), `free` of it (`S1`), the next job (`S2`). -/
def cJwChk (s : Nat) (S0 S1 S2 : SState) : Bool :=
  leafOk (cJw s) (.edge (cS s) 7 (some [(36, addS (.var 36) (.lit 1))]) (some claimWs)) ⟨[], S0, .at 5314⟩ &&
    leafOk (cJw s) (.callTo (cbFw s)) ⟨[], S1, .call "free" 5314⟩ &&
    leafOk (cJw s) (.edge (cJb s) 7 (some [(143, addS (.lit 16) (.var 143)), (36, addS (.var 36) (.lit 1))])
      (some claimWs)) ⟨[], S2, .at 5257⟩

theorem w_cJs0_ok : cJsChk 0 w_cJs0.S0 w_cJs0.S1 = true := by decide +kernel
theorem w_cJs1_ok : cJsChk 1 w_cJs1.S0 w_cJs1.S1 = true := by decide +kernel
theorem w_cJs2_ok : cJsChk 2 w_cJs2.S0 w_cJs2.S1 = true := by decide +kernel
theorem w_cJa0_ok : cJaChk 0 w_cJa0.S0 w_cJa0.S1 = true := by decide +kernel
theorem w_cJa1_ok : cJaChk 1 w_cJa1.S0 w_cJa1.S1 = true := by decide +kernel
theorem w_cJa2_ok : cJaChk 2 w_cJa2.S0 w_cJa2.S1 = true := by decide +kernel
theorem w_cJp0_ok : cJpChk 0 w_cJp0.S0 = true := by decide +kernel
theorem w_cJp1_ok : cJpChk 1 w_cJp1.S0 = true := by decide +kernel
theorem w_cJp2_ok : cJpChk 2 w_cJp2.S0 = true := by decide +kernel
theorem w_cJz0_ok : cJzChk 0 w_cJz0.S0 w_cJz0.S1 = true := by decide +kernel
theorem w_cJz1_ok : cJzChk 1 w_cJz1.S0 w_cJz1.S1 = true := by decide +kernel
theorem w_cJz2_ok : cJzChk 2 w_cJz2.S0 w_cJz2.S1 = true := by decide +kernel
theorem w_cJg0_ok : cJgChk 0 w_cJg0.S0 = true := by decide +kernel
theorem w_cJg1_ok : cJgChk 1 w_cJg1.S0 = true := by decide +kernel
theorem w_cJg2_ok : cJgChk 2 w_cJg2.S0 = true := by decide +kernel
theorem w_cJw0_ok : cJwChk 0 w_cJw0.S0 w_cJw0.S1 w_cJw0.S2 = true := by decide +kernel
theorem w_cJw1_ok : cJwChk 1 w_cJw1.S0 w_cJw1.S1 w_cJw1.S2 = true := by decide +kernel
theorem w_cJw2_ok : cJwChk 2 w_cJw2.S0 w_cJw2.S1 w_cJw2.S2 = true := by decide +kernel

end

end ProverAsm.Bus.X64.Balance
