module

public import ProverAsm.Heavy
public import ProverAsm.Transcript.X64Tier.DuplexCut
public meta import ProverAsm.Transcript.X64Tier.DuplexCut
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirStateDuplex
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirStateDuplex

/-!
# `duplex`'s second rounds and its epilogue, through the symbolic executor

The walks of `FiatShamirState::duplex` (`Duplex.cuts`) from the second round's start in each turn
`k < 11` (`wM0` to `wM10`), each to one leaf, the loop's head in the next turn, and from the last
(`wX`, from `exitS`: `xmm0`'s lanes its own, which the epilogue zeroes) to the return. `chkM` and
`chkX` are their checks (`EdgeChk`, `ExitChk`), the second round of turn `k` round `2 k + 1`.
-/

namespace ProverAsm.Transcript.X64Tier.Duplex

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Keccak.X64.Scalar (sigmaOf)
open ProverX64V3Clmul.Transcript.FiatShamirStateDuplex (code)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_walk wM0 := run code (jumpTable code) cuts 258 (mid 0).S
sym_walk wM1 := run code (jumpTable code) cuts 258 (mid 1).S
sym_walk wM2 := run code (jumpTable code) cuts 258 (mid 2).S
sym_walk wM3 := run code (jumpTable code) cuts 258 (mid 3).S
sym_walk wM4 := run code (jumpTable code) cuts 258 (mid 4).S
sym_walk wM5 := run code (jumpTable code) cuts 258 (mid 5).S
sym_walk wM6 := run code (jumpTable code) cuts 258 (mid 6).S
sym_walk wM7 := run code (jumpTable code) cuts 258 (mid 7).S
sym_walk wM8 := run code (jumpTable code) cuts 258 (mid 8).S
sym_walk wM9 := run code (jumpTable code) cuts 258 (mid 9).S
sym_walk wM10 := run code (jumpTable code) cuts 258 (mid 10).S
sym_walk wX := run code (jumpTable code) cuts 258 exitS

@[expose] public section

/-- The second round's leaf in turn `k`. -/
def outM : Nat → SState
  | 0 => wM0.S0
  | 1 => wM1.S0
  | 2 => wM2.S0
  | 3 => wM3.S0
  | 4 => wM4.S0
  | 5 => wM5.S0
  | 6 => wM6.S0
  | 7 => wM7.S0
  | 8 => wM8.S0
  | 9 => wM9.S0
  | 10 => wM10.S0
  | _ => wX.S0

/-- The last leaf. -/
def outX : SState := wX.S0

/-- The second round's edge in turn `k < 11`. -/
def σM (k : Nat) : List (Nat × Sym) := sigmaOf (outM k) headLoc headPar

end

/-- **The second round's walk** in each turn but the last: one leaf, at the loop's head. -/
public theorem runM : ∀ k < 11, run code (jumpTable code) cuts 258 (mid k).S =
    some [⟨[], outM k, .at 78⟩] := by
  intro k hk
  match k, hk with
  | 0, _ => exact wM0
  | 1, _ => exact wM1
  | 2, _ => exact wM2
  | 3, _ => exact wM3
  | 4, _ => exact wM4
  | 5, _ => exact wM5
  | 6, _ => exact wM6
  | 7, _ => exact wM7
  | 8, _ => exact wM8
  | 9, _ => exact wM9
  | 10, _ => exact wM10

/-- **The last turn's second round and the epilogue**: one leaf, the return. -/
public theorem runX : run code (jumpTable code) cuts 258 exitS = some [⟨[], outX, .ret (.var 16)⟩] :=
  wX

/-- Each second round's leaf but the last is the loop's head a round further. -/
public theorem chkM : ∀ k < 11, EdgeChk (σM k) (mid k) (head (k + 1)) (outM k) (8 * (2 * k + 1)) := by
  heavy_decide

/-- The last leaf returns with the state `duplexed` and the challenge. -/
public theorem chkX : ExitChk outX := by heavy_decide

end ProverAsm.Transcript.X64Tier.Duplex
