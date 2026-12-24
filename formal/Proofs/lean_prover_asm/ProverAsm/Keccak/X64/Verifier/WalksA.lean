module

public import ProverAsm.Keccak.X64.Verifier.Cut
public meta import ProverAsm.Keccak.X64.Verifier.Cut
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Verifier.HashKeccakF
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.HashKeccakF

/-!
# The verifier's `keccak_f`, its prologue and first turns, through the symbolic executor

The walks of `verifier::hash::keccak_f` (`Verifier.cuts`) from its entry (`wE`, the pushes), from `pro`
(`wP`, the round constants' copy and the lanes' loads) and from the loop's head in turns `0` to `11`
(`wH0` to `wH11`), each to one leaf; `chkP`, `chkE` and `chkA` their checks.
-/

namespace ProverAsm.Keccak.X64.Verifier

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.HashKeccakF
open ProverAsm.Keccak.X64.Scalar (sigmaOf)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_walk wE := run code (jumpTable code) cuts 0 entry.S
sym_walk wP := run code (jumpTable code) cuts 8 pro.S
sym_walk wH0 := run code (jumpTable code) cuts 62 (head 0).S
sym_walk wH1 := run code (jumpTable code) cuts 62 (head 1).S
sym_walk wH2 := run code (jumpTable code) cuts 62 (head 2).S
sym_walk wH3 := run code (jumpTable code) cuts 62 (head 3).S
sym_walk wH4 := run code (jumpTable code) cuts 62 (head 4).S
sym_walk wH5 := run code (jumpTable code) cuts 62 (head 5).S
sym_walk wH6 := run code (jumpTable code) cuts 62 (head 6).S
sym_walk wH7 := run code (jumpTable code) cuts 62 (head 7).S
sym_walk wH8 := run code (jumpTable code) cuts 62 (head 8).S
sym_walk wH9 := run code (jumpTable code) cuts 62 (head 9).S
sym_walk wH10 := run code (jumpTable code) cuts 62 (head 10).S
sym_walk wH11 := run code (jumpTable code) cuts 62 (head 11).S

@[expose] public section

/-- The pushes' leaf. -/
def outE : SState := wE.S0

/-- The prologue's leaf. -/
def outP : SState := wP.S0

/-- The leaf of the walk from `head k`, for `k` 0 to 11. -/
def outA : Nat → SState
  | 0 => wH0.S0
  | 1 => wH1.S0
  | 2 => wH2.S0
  | 3 => wH3.S0
  | 4 => wH4.S0
  | 5 => wH5.S0
  | 6 => wH6.S0
  | 7 => wH7.S0
  | 8 => wH8.S0
  | 9 => wH9.S0
  | 10 => wH10.S0
  | 11 => wH11.S0
  | _ => wH0.S0

/-- The substitution of turn `k`'s edge: each lane the leaf's at its location. -/
def σA (k : Nat) : List (Nat × Sym) := sigmaOf (outA k) headLoc []

end

/-- **The pushes' walk**: one leaf, at `pro`. -/
public theorem runE : run code (jumpTable code) cuts 0 entry.S = some [⟨[], outE, .at 8⟩] := wE

/-- **The prologue's walk**: one leaf, at the loop's head. -/
public theorem runP : run code (jumpTable code) cuts 8 pro.S = some [⟨[], outP, .at 62⟩] := wP

/-- The pushes' leaf is at `pro`. -/
public theorem chkP : ProChk outE := by decide +kernel

/-- The prologue's leaf is the loop's head before the first round. -/
public theorem chkE : EntryChk (σ0 outP) outP := by decide +kernel

/-- **The walk from `head k`**, `0 ≤ k ≤ 11`: one leaf, at the next head. -/
public theorem runA : ∀ k, 0 ≤ k → k ≤ 11 → run code (jumpTable code) cuts 62 (head k).S =
    some [⟨[], outA k, .at 62⟩] := by
  intro k h0 h1
  match k, h0, h1 with
  | 0, _, _ => exact wH0
  | 1, _, _ => exact wH1
  | 2, _, _ => exact wH2
  | 3, _, _ => exact wH3
  | 4, _, _ => exact wH4
  | 5, _, _ => exact wH5
  | 6, _, _ => exact wH6
  | 7, _, _ => exact wH7
  | 8, _, _ => exact wH8
  | 9, _, _ => exact wH9
  | 10, _, _ => exact wH10
  | 11, _, _ => exact wH11

/-- Each turn's leaf is the next head a round further. -/
public theorem chkA : ∀ k, 0 ≤ k → k ≤ 11 → RoundChk (σA k) k (outA k) := by
  decide +kernel

end ProverAsm.Keccak.X64.Verifier
