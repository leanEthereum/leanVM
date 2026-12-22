module

public import ProverAsm.Keccak.X64.FirstNonce.Cuts
public meta import ProverAsm.Keccak.X64.FirstNonce.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Keccak.LanesFirstNonce
public meta import Bridge.ProverX64V3Clmul.Code.Keccak.LanesFirstNonce

/-!
# `first_nonce`'s walks: the rounds and the test

The walks of `keccak256_x86v3clmul::lanes::first_nonce` from the rounds' head in each turn
(`wH0` to `wH10`, the turn's first round), from the second round's start (`wM0` to `wM10`, the
last to the rounds' end), from the rounds' end to the test (`wP`: round 22 and the first row of
round 23), and from the test at each lane (`wT0` to `wT3`: the lane passes and the call returns
it, the next lane, the next batch, or the range is done and the call returns none).
-/

namespace ProverAsm.Keccak.X64.FirstNonce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Keccak.LanesFirstNonce

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_walk wH0 := run code (jumpTable code) cuts 183 (head 0).S
sym_walk wH1 := run code (jumpTable code) cuts 183 (head 1).S
sym_walk wH2 := run code (jumpTable code) cuts 183 (head 2).S
sym_walk wH3 := run code (jumpTable code) cuts 183 (head 3).S
sym_walk wH4 := run code (jumpTable code) cuts 183 (head 4).S
sym_walk wH5 := run code (jumpTable code) cuts 183 (head 5).S
sym_walk wH6 := run code (jumpTable code) cuts 183 (head 6).S
sym_walk wH7 := run code (jumpTable code) cuts 183 (head 7).S
sym_walk wH8 := run code (jumpTable code) cuts 183 (head 8).S
sym_walk wH9 := run code (jumpTable code) cuts 183 (head 9).S
sym_walk wH10 := run code (jumpTable code) cuts 183 (head 10).S
sym_walk wM0 := run code (jumpTable code) cuts 376 (mid 0).S
sym_walk wM1 := run code (jumpTable code) cuts 376 (mid 1).S
sym_walk wM2 := run code (jumpTable code) cuts 376 (mid 2).S
sym_walk wM3 := run code (jumpTable code) cuts 376 (mid 3).S
sym_walk wM4 := run code (jumpTable code) cuts 376 (mid 4).S
sym_walk wM5 := run code (jumpTable code) cuts 376 (mid 5).S
sym_walk wM6 := run code (jumpTable code) cuts 376 (mid 6).S
sym_walk wM7 := run code (jumpTable code) cuts 376 (mid 7).S
sym_walk wM8 := run code (jumpTable code) cuts 376 (mid 8).S
sym_walk wM9 := run code (jumpTable code) cuts 376 (mid 9).S
sym_walk wM10 := run code (jumpTable code) cuts 376 (mid 10).S
sym_walk wP := run code (jumpTable code) cuts 626 post.S
sym_walk wT0 := run code (jumpTable code) cuts 890 (test 0).S
sym_walk wT1 := run code (jumpTable code) cuts 890 (test 1).S
sym_walk wT2 := run code (jumpTable code) cuts 890 (test 2).S
sym_walk wT3 := run code (jumpTable code) cuts 890 (test 3).S

@[expose] public section

/-- The first round's leaf in turn `k`. -/
def outH : Nat → SState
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
  | _ => wH0.S0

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
  | _ => wM0.S0

end

/-- **The first round's walk** in each turn: one leaf, at the second round's start. -/
public theorem runH : ∀ k < 11, run code (jumpTable code) cuts 183 (head k).S =
    some [⟨[], outH k, .at 376⟩] := by
  intro k hk
  match k, hk with
  | 0, _ => exact wH0
  | 1, _ => exact wH1
  | 2, _ => exact wH2
  | 3, _ => exact wH3
  | 4, _ => exact wH4
  | 5, _ => exact wH5
  | 6, _ => exact wH6
  | 7, _ => exact wH7
  | 8, _ => exact wH8
  | 9, _ => exact wH9
  | 10, _ => exact wH10

/-- **The second round's walk** in each turn but the last: one leaf, at the rounds' head. -/
public theorem runM : ∀ k < 10, run code (jumpTable code) cuts 376 (mid k).S =
    some [⟨[], outM k, .at 183⟩] := by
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

/-- **The last turn's second round**: one leaf, at the rounds' end. -/
public theorem runM10 : run code (jumpTable code) cuts 376 (mid 10).S =
    some [⟨[], outM 10, .at 626⟩] := wM10

@[expose] public section

/-- The test's lane `j` passes: its tested lane and the mask have no bit in common. -/
def cT (j : Nat) : SBool := .cmp .eq .W64 (.bin .and .W64 (.var (testG j)) (.var 8)) (.lit 0)

/-- More lanes to test: the count less 8 is not zero. -/
def cZ : SBool := (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551608) (.var rdiG)) (.lit 0)).not

/-- The next batch's first nonce: `first.saturating_add(4)`. -/
def nxtS : Sym := .ite (.cmp .addC .W64 (.lit 4) (.var firstG)) (.lit 18446744073709551615)
  (.bin .add .W64 (.lit 4) (.var firstG))

/-- The next batch is in the range. -/
def cB : SBool := .cmp .ult .W64 nxtS (.var 2)

/-- The test's leaves at lane `j`. -/
def sT : Nat → Nat → SState
  | 0, 0 => wT0.S0 | 0, 1 => wT0.S1 | 0, 2 => wT0.S2 | 0, _ => wT0.S3
  | 1, 0 => wT1.S0 | 1, 1 => wT1.S1 | 1, 2 => wT1.S2 | 1, _ => wT1.S3
  | 2, 0 => wT2.S0 | 2, 1 => wT2.S1 | 2, 2 => wT2.S2 | 2, _ => wT2.S3
  | _, 0 => wT3.S0 | _, 1 => wT3.S1 | _, 2 => wT3.S2 | _, _ => wT3.S3

end

/-- **The test's walk** at lane `j`: the lane passes and the call returns, the next lane, the next
batch, or the range is done and the call returns. -/
public theorem runT : ∀ j < 4, run code (jumpTable code) cuts 890 (test j).S =
    some [⟨[(cT j, true)], sT j 0, .ret (.var 16)⟩,
      ⟨[(cZ, true), (cT j, false)], sT j 1, .at 890⟩,
      ⟨[(cB, true), (cZ, false), (cT j, false)], sT j 2, .at 73⟩,
      ⟨[(cB, false), (cZ, false), (cT j, false)], sT j 3, .ret (.var 16)⟩] := by
  intro j hj
  match j with
  | 0 => exact wT0
  | 1 => exact wT1
  | 2 => exact wT2
  | 3 => exact wT3
  | _ + 4 => omega

end ProverAsm.Keccak.X64.FirstNonce
