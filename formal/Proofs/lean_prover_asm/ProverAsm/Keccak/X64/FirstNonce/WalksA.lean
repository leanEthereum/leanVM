module

public import ProverAsm.Keccak.X64.FirstNonce.Cuts
public meta import ProverAsm.Keccak.X64.FirstNonce.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Keccak.LanesFirstNonce
public meta import Bridge.ProverX64V3Clmul.Code.Keccak.LanesFirstNonce

/-!
# `first_nonce`'s walks: the prologue and the batches' heads

The walks of `keccak256_x86v3clmul::lanes::first_nonce` from its entry to the aligned frame
(`wE`), from there to the first batch (`wF`: the empty range returns, `at > 24` panics), and from
each batch's head to the rounds (`wB0` to `wB24`, one per lane `at`).
-/

namespace ProverAsm.Keccak.X64.FirstNonce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Keccak.LanesFirstNonce

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_walk wE := run code (jumpTable code) [7] 0 entry.S

sym_walk wF := run code (jumpTable code) cuts 7 frameC.S

sym_walk wB0 := run code (jumpTable code) cuts 73 (batch 0).S
sym_walk wB1 := run code (jumpTable code) cuts 73 (batch 1).S
sym_walk wB2 := run code (jumpTable code) cuts 73 (batch 2).S
sym_walk wB3 := run code (jumpTable code) cuts 73 (batch 3).S
sym_walk wB4 := run code (jumpTable code) cuts 73 (batch 4).S
sym_walk wB5 := run code (jumpTable code) cuts 73 (batch 5).S
sym_walk wB6 := run code (jumpTable code) cuts 73 (batch 6).S
sym_walk wB7 := run code (jumpTable code) cuts 73 (batch 7).S
sym_walk wB8 := run code (jumpTable code) cuts 73 (batch 8).S
sym_walk wB9 := run code (jumpTable code) cuts 73 (batch 9).S
sym_walk wB10 := run code (jumpTable code) cuts 73 (batch 10).S
sym_walk wB11 := run code (jumpTable code) cuts 73 (batch 11).S
sym_walk wB12 := run code (jumpTable code) cuts 73 (batch 12).S
sym_walk wB13 := run code (jumpTable code) cuts 73 (batch 13).S
sym_walk wB14 := run code (jumpTable code) cuts 73 (batch 14).S
sym_walk wB15 := run code (jumpTable code) cuts 73 (batch 15).S
sym_walk wB16 := run code (jumpTable code) cuts 73 (batch 16).S
sym_walk wB17 := run code (jumpTable code) cuts 73 (batch 17).S
sym_walk wB18 := run code (jumpTable code) cuts 73 (batch 18).S
sym_walk wB19 := run code (jumpTable code) cuts 73 (batch 19).S
sym_walk wB20 := run code (jumpTable code) cuts 73 (batch 20).S
sym_walk wB21 := run code (jumpTable code) cuts 73 (batch 21).S
sym_walk wB22 := run code (jumpTable code) cuts 73 (batch 22).S
sym_walk wB23 := run code (jumpTable code) cuts 73 (batch 23).S
sym_walk wB24 := run code (jumpTable code) cuts 73 (batch 24).S

@[expose] public section

/-- The batch's leaf at the rounds' head, lane `at` the `p`th. -/
def outB : Nat → SState
  | 0 => wB0.S0
  | 1 => wB1.S0
  | 2 => wB2.S0
  | 3 => wB3.S0
  | 4 => wB4.S0
  | 5 => wB5.S0
  | 6 => wB6.S0
  | 7 => wB7.S0
  | 8 => wB8.S0
  | 9 => wB9.S0
  | 10 => wB10.S0
  | 11 => wB11.S0
  | 12 => wB12.S0
  | 13 => wB13.S0
  | 14 => wB14.S0
  | 15 => wB15.S0
  | 16 => wB16.S0
  | 17 => wB17.S0
  | 18 => wB18.S0
  | 19 => wB19.S0
  | 20 => wB20.S0
  | 21 => wB21.S0
  | 22 => wB22.S0
  | 23 => wB23.S0
  | 24 => wB24.S0
  | _ => wB0.S0

end

/-- **The batch's walk**: one leaf, at the rounds' head. -/
public theorem runB : ∀ p < 25, run code (jumpTable code) cuts 73 (batch p).S =
    some [⟨[], outB p, .at 183⟩] := by
  intro p hp
  match p with
  | 0 => exact wB0
  | 1 => exact wB1
  | 2 => exact wB2
  | 3 => exact wB3
  | 4 => exact wB4
  | 5 => exact wB5
  | 6 => exact wB6
  | 7 => exact wB7
  | 8 => exact wB8
  | 9 => exact wB9
  | 10 => exact wB10
  | 11 => exact wB11
  | 12 => exact wB12
  | 13 => exact wB13
  | 14 => exact wB14
  | 15 => exact wB15
  | 16 => exact wB16
  | 17 => exact wB17
  | 18 => exact wB18
  | 19 => exact wB19
  | 20 => exact wB20
  | 21 => exact wB21
  | 22 => exact wB22
  | 23 => exact wB23
  | 24 => exact wB24
  | _ + 25 => omega

end ProverAsm.Keccak.X64.FirstNonce
