module

public import ProverAsm.Keccak.X64.Layout

/-!
# The whole-block 4-way Keccak-f loop, as the symbolic executor sees it

`hash_many_from_state_uninit` permutes the four states with all 24 rounds after absorbing each
whole block (`hash_group`'s `permute`): the loop `fullBlk` (at `fullLabel`) runs two rounds an
iteration, 12 iterations, RDI the counter `8 + 16 * k` and RCX rustc's round constants. `RoundA`
is the first round of an iteration (its first 194 instructions), `RoundB` the second.

`base k`: region 0 the stack frame from the aligned RSP, region 1 the round constants, regions 2 and
3 the byte masks `vpshufb` rotates with. `inLoc` is where the lanes are at the loop's head (and at
its end), `outLoc` where the first round leaves them, `parReg` the registers of the column
parities at the loop's head. The loop's lanes and normal forms are `ProverAsm.Keccak.X64`'s
(`Layout`, `Norm`).
-/

namespace ProverAsm.Keccak.X64.Full

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit in
/-- The loop: the ingested code's block at `fullLabel`. -/
abbrev fullBlk : List Directive := b45

open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit in
/-- Where the loop starts in the code. -/
abbrev fullOff : Nat := b45Offset

open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit in
theorem fullBlk_in_code : fullBlk.IsInfixAt code fullOff := b45_in_code

open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit in
theorem fullBlk_length : fullBlk.length = 439 := b45_length

/-- The loop's label. -/
def fullLabel : Label := ".LLanesHashManyFromStateUninit_32"

/-- The bytes of the frame the loop writes: its spill slots. -/
def fullLim : List (Nat × Nat × Nat) :=
  [(0, 0, 96), (0, 128, 416), (0, 448, 608), (0, 768, 1056), (0, 1440, 1472)]

/-- The general-purpose registers the loop keeps: all but RSP, RDI (its counter) and RCX (the
round constants' table). -/
def keepRegs : List Reg64 :=
  [.rax, .rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- Iteration `k`'s state before either round. -/
def base (k : Nat) : SState :=
  initRo [1, 2, 3] [frameSize, 192, 32, 32]
      [(.rsp, .ptr 0 0), (.rdi, .lit (8 + 16 * k)), (.rcx, .ptr 1 0)]
      (labels := [(maskLabel0, 2), (maskLabel1, 3)])
    |>.withBound (alignFact 0 32).1 (alignFact 0 32).2
    |>.withBound (alignFact 2 32).1 (alignFact 2 32).2
    |>.withBound (alignFact 3 32).1 (alignFact 3 32).2
    |>.withKnownBytes 2 0 8 (.lit 0x0605040302010007) |>.withKnownBytes 2 8 8 (.lit 0x0e0d0c0b0a09080f)
    |>.withKnownBytes 2 16 8 (.lit 0x1615141312111017) |>.withKnownBytes 2 24 8 (.lit 0x1e1d1c1b1a19181f)
    |>.withKnownBytes 3 0 8 (.lit 0x0007060504030201) |>.withKnownBytes 3 8 8 (.lit 0x080f0e0d0c0b0a09)
    |>.withKnownBytes 3 16 8 (.lit 0x1017161514131211) |>.withKnownBytes 3 24 8 (.lit 0x181f1e1d1c1b1a19)

/-- The loop's head in iteration `k`. -/
def startA (k : Nat) : SState :=
  base k |> vin .mm13 |> vin .mm14 |> vin .mm10 |> vin .mm6 |> vin .mm12 |> vin .mm7 |> vin .mm15
    |> vin .mm8 |> vin .mm3 |> vin .mm0 |> vin .mm1 |> vin .mm11 |> vin .mm9

/-- The second round's start in iteration `k`, the registers that also hold a stored lane holding
its slot's lanes. -/
def startB (k : Nat) : SState :=
  base k |> vin .mm0 |> vin .mm1 |> vin .mm2 |> vin .mm3 |> vin .mm7 |> vin .mm9 |> vin .mm15
    |>.setVReg .mm4 (slotL 512) |>.setVReg .mm5 (slotL 0) |>.setVReg .mm6 (slotL 64)
    |>.setVReg .mm8 (slotL 928) |>.setVReg .mm10 (slotL 192) |>.setVReg .mm11 (slotL 448)
    |>.setVReg .mm12 (slotL 480) |>.setVReg .mm13 (slotL 544) |>.setVReg .mm14 (slotL 768)

/-- Where lane `i` is at the loop's head and end. -/
def inLoc : Vector Loc 25 :=
  #v[.reg .mm13, .slot 352, .slot 32, .slot 320, .slot 384, .slot 64, .slot 288, .slot 192, .slot 0,
    .slot 160, .slot 128, .slot 544, .reg .mm14, .slot 256, .slot 480, .reg .mm10, .slot 224,
    .slot 512, .slot 576, .slot 448, .reg .mm6, .reg .mm12, .reg .mm7, .reg .mm15, .reg .mm8]

/-- Where lane `i` is after the first round. -/
def outLoc : Vector Loc 25 :=
  #v[.slot 896, .slot 576, .slot 864, .slot 832, .slot 288, .slot 960, .slot 320, .slot 128,
    .slot 1024, .slot 160, .slot 192, .slot 224, .slot 352, .slot 256, .slot 992, .slot 512,
    .slot 64, .slot 544, .slot 384, .slot 768, .slot 448, .slot 928, .slot 0, .slot 480, .reg .mm7]

/-- The registers of the column parities at the loop's head and end. -/
def parReg : Vector RegMm 5 := #v[.mm3, .mm0, .mm1, .mm11, .mm9]

end

end ProverAsm.Keccak.X64.Full
