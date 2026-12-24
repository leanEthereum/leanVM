module

public import ProverAsm.Keccak.X64.Verifier.Cut
public meta import ProverAsm.Keccak.X64.Verifier.Cut
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Verifier.HashKeccakF
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.HashKeccakF

/-!
# The verifier's `keccak_f`, its last turns and its return, through the symbolic executor

The walks of `verifier::hash::keccak_f` (`Verifier.cuts`) from the loop's head in turns `12` to `23`
(`wH12` to `wH23`), each to one leaf: the next head, or in the last turn the epilogue's return; `chkB`
and `chkX` their checks.
-/

namespace ProverAsm.Keccak.X64.Verifier

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.HashKeccakF
open ProverAsm.Keccak.X64.Scalar (sigmaOf)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_walk wH12 := run code (jumpTable code) cuts 62 (head 12).S
sym_walk wH13 := run code (jumpTable code) cuts 62 (head 13).S
sym_walk wH14 := run code (jumpTable code) cuts 62 (head 14).S
sym_walk wH15 := run code (jumpTable code) cuts 62 (head 15).S
sym_walk wH16 := run code (jumpTable code) cuts 62 (head 16).S
sym_walk wH17 := run code (jumpTable code) cuts 62 (head 17).S
sym_walk wH18 := run code (jumpTable code) cuts 62 (head 18).S
sym_walk wH19 := run code (jumpTable code) cuts 62 (head 19).S
sym_walk wH20 := run code (jumpTable code) cuts 62 (head 20).S
sym_walk wH21 := run code (jumpTable code) cuts 62 (head 21).S
sym_walk wH22 := run code (jumpTable code) cuts 62 (head 22).S
sym_walk wH23 := run code (jumpTable code) cuts 62 (head 23).S

@[expose] public section

/-- The leaf of the walk from `head k`, for `k` 12 to 23. -/
def outB : Nat → SState
  | 12 => wH12.S0
  | 13 => wH13.S0
  | 14 => wH14.S0
  | 15 => wH15.S0
  | 16 => wH16.S0
  | 17 => wH17.S0
  | 18 => wH18.S0
  | 19 => wH19.S0
  | 20 => wH20.S0
  | 21 => wH21.S0
  | 22 => wH22.S0
  | 23 => wH23.S0
  | _ => wH12.S0

/-- The substitution of turn `k`'s edge: each lane the leaf's at its location. -/
def σB (k : Nat) : List (Nat × Sym) := sigmaOf (outB k) headLoc []

end

/-- **The walk from `head k`**, `12 ≤ k < 23`: one leaf, at the next head. -/
public theorem runB : ∀ k, 12 ≤ k → k < 23 → run code (jumpTable code) cuts 62 (head k).S =
    some [⟨[], outB k, .at 62⟩] := by
  intro k h0 h1
  match k, h0, h1 with
  | 12, _, _ => exact wH12
  | 13, _, _ => exact wH13
  | 14, _, _ => exact wH14
  | 15, _, _ => exact wH15
  | 16, _, _ => exact wH16
  | 17, _, _ => exact wH17
  | 18, _, _ => exact wH18
  | 19, _, _ => exact wH19
  | 20, _, _ => exact wH20
  | 21, _, _ => exact wH21
  | 22, _, _ => exact wH22
  | _ + 23, _, h => exact absurd h (by omega)

/-- **The last turn's walk**: one leaf, the return. -/
public theorem runBX : run code (jumpTable code) cuts 62 (head 23).S =
    some [⟨[], outB 23, .ret (.var 16)⟩] := wH23

/-- Each turn's leaf is the next head a round further. -/
public theorem chkB : ∀ k, 12 ≤ k → k < 23 → RoundChk (σB k) k (outB k) := by
  decide +kernel

/-- The last turn's leaf returns with the state the model's. -/
public theorem chkX : ExitChk (outB 23) := by decide +kernel

end ProverAsm.Keccak.X64.Verifier
