module

public import ProverAsm.Heavy
public import ProverAsm.Keccak.X64.ScalarCut
public meta import ProverAsm.Keccak.X64.ScalarCut
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Keccak.Keccak256KeccakF
public meta import Bridge.ProverX64V3Clmul.Code.Keccak.Keccak256KeccakF

/-!
# The scalar `keccak_f`'s second rounds and its return, through the symbolic executor

The walks of `keccak256_x86v3clmul::keccak_f` (`Scalar.cuts`) from the second round's start in
each turn `k < 12` (`wM0` to `wM11`), each to one leaf: the loop's head in the next turn, or in the
last turn, its counter at 200, the epilogue's return. `chkM` and `chkX` are their checks
(`EdgeChk`, `ExitChk`), the second round of turn `k` round `2 k + 1`.
-/

namespace ProverAsm.Keccak.X64.Scalar

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Keccak.Keccak256KeccakF

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_walk wM0 := run code (jumpTable code) cuts 251 (mid 0).S
sym_walk wM1 := run code (jumpTable code) cuts 251 (mid 1).S
sym_walk wM2 := run code (jumpTable code) cuts 251 (mid 2).S
sym_walk wM3 := run code (jumpTable code) cuts 251 (mid 3).S
sym_walk wM4 := run code (jumpTable code) cuts 251 (mid 4).S
sym_walk wM5 := run code (jumpTable code) cuts 251 (mid 5).S
sym_walk wM6 := run code (jumpTable code) cuts 251 (mid 6).S
sym_walk wM7 := run code (jumpTable code) cuts 251 (mid 7).S
sym_walk wM8 := run code (jumpTable code) cuts 251 (mid 8).S
sym_walk wM9 := run code (jumpTable code) cuts 251 (mid 9).S
sym_walk wM10 := run code (jumpTable code) cuts 251 (mid 10).S
sym_walk wM11 := run code (jumpTable code) cuts 251 (mid 11).S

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
  | 11 => wM11.S0
  | _ => wM0.S0

/-- The second round's edge in turn `k < 11`. -/
def σM (k : Nat) : List (Nat × Sym) := sigmaOf (outM k) headLoc headPar

end

/-- **The second round's walk** in each turn but the last: one leaf, at the loop's head. -/
public theorem runM : ∀ k < 11, run code (jumpTable code) cuts 251 (mid k).S =
    some [⟨[], outM k, .at 74⟩] := by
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
public theorem runM11 : run code (jumpTable code) cuts 251 (mid 11).S =
    some [⟨[], outM 11, .ret (.var 16)⟩] := wM11

/-- Each second round's leaf but the last is the loop's head a round further. -/
public theorem chkM : ∀ k < 11, EdgeChk (σM k) (mid k) (head (k + 1)) (outM k) (8 * (2 * k + 1)) := by
  decide +kernel

/-- The last leaf returns with the state's lanes the last round's. -/
public theorem chkX : ExitChk (outM 11) := by decide +kernel

end ProverAsm.Keccak.X64.Scalar
