module

public import ProverAsm.Keccak.X64.Layout
public import ProverAsm.Layout.FillJob.Keccak

/-!
# `KECCAK`'s block closure: its 4-way Keccak-f loop, as the symbolic executor sees it

The block closure of `KECCAK`'s trampoline (`Contract.Layout.FillJobKeccak.code`) inlines `keccak_f_many`'s AVX2
permutation of four states at once (`.LBB420_39`, directives `permOff` to `permOff + 439`): two rounds an iteration,
12 iterations, RAX the counter `8 + 16 * k` and RCX rustc's round constants. `PermA` is the first round of an
iteration (its first 192 directives, the label among them), `PermB` the second. The lanes are gathered from the
stack buffer at `1760(%rsp)` before the loop and scattered back after it. The loop's lanes and normal forms are
`ProverAsm.Keccak.X64`'s (`Layout`, `Norm`), as `Keccak.X64.Full`'s for `hash_many_from_state_uninit`'s loop.

`base k`: region 0 the trampoline's frame from its aligned RSP, region 1 the round constants, regions 2 and 3 the
byte masks `vpshufb` rotates with (`.LCPI420_0`, `.LCPI420_1`). `inLoc` is where the lanes are at the loop's head
(and at its end), `outLoc` where the first round leaves them, `parReg` the registers of the column parities at the
loop's head.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Keccak.X64

@[expose] public section

/-- The trampoline's code. -/
abbrev code : List Directive := ProverAsm.Contract.Layout.FillJobKeccak.code

/-- Where the loop starts in the code: its label `.LClosure0Closure2_39`. -/
def permOff : Nat := 502

/-- The loop: 439 directives from `permOff`. -/
def permBlk : List Directive := (code.drop permOff).take 439

theorem permBlk_in_code : permBlk.IsInfixAt code permOff := List.take_prefix _ _

theorem permBlk_length : permBlk.length = 439 := by decide +kernel

/-- The loop's label. -/
def permLabel : Label := ".LClosure0Closure2_39"

theorem permLabel_in_code : code[permOff]? = some (.label permLabel) := by decide +kernel

/-- The label of the byte mask of `vpshufb`'s rotation by 8. -/
def maskLabel0 : Label := ".LCPI420_0"
/-- The label of the byte mask of `vpshufb`'s rotation by 56. -/
def maskLabel1 : Label := ".LCPI420_1"

/-- The bytes of the frame the loop writes: its spill slots. -/
def permLim : List (Nat × Nat × Nat) := [(0, 64, 288), (0, 352, 608), (0, 672, 896), (0, 1120, 1280)]

/-- The general-purpose registers the loop keeps: all but RSP, RAX (its counter) and RCX (the round constants'
table). -/
def keepRegs : List Reg64 :=
  [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- Iteration `k`'s state before either round. -/
def base (k : Nat) : SState :=
  initRo [1, 2, 3] [ProverAsm.Contract.Layout.FillJobKeccak.frameSize, 192, 32, 32]
      [(.rsp, .ptr 0 0), (.rax, .lit (8 + 16 * k)), (.rcx, .ptr 1 0)]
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
  base k |> vin .mm12 |> vin .mm5 |> vin .mm6 |> vin .mm7 |> vin .mm8
    |> vin .mm13 |> vin .mm0 |> vin .mm1 |> vin .mm15 |> vin .mm10

/-- The second round's start in iteration `k`, the registers that also hold a stored lane holding its slot's
lanes. -/
def startB (k : Nat) : SState :=
  base k |> vin .mm0 |> vin .mm1 |> vin .mm2 |> vin .mm3 |> vin .mm4 |> vin .mm5 |> vin .mm6
    |> vin .mm7 |> vin .mm8 |> vin .mm9 |> vin .mm10 |> vin .mm11 |> vin .mm12 |> vin .mm13
    |> vin .mm14 |> vin .mm15
    |>.setVReg .mm3 (slotL 864) |>.setVReg .mm4 (slotL 832) |>.setVReg .mm5 (slotL 64)
    |>.setVReg .mm6 (slotL 704) |>.setVReg .mm10 (slotL 672) |>.setVReg .mm11 (slotL 1248)
    |>.setVReg .mm12 (slotL 256) |>.setVReg .mm14 (slotL 1216)

/-- Where lane `i` is at the loop's head and end. -/
def inLoc : Vector Loc 25 :=
  #v[.slot 192, .slot 480, .slot 352, .slot 224, .slot 512, .slot 256, .slot 160, .reg .mm12, .slot 64,
    .slot 96, .slot 128, .slot 384, .slot 800, .slot 448, .slot 672, .slot 704, .slot 416, .slot 736,
    .reg .mm5, .slot 768, .reg .mm6, .slot 832, .reg .mm7, .slot 864, .reg .mm8]

/-- Where lane `i` is after the first round. -/
def outLoc : Vector Loc 25 :=
  #v[.slot 192, .slot 800, .slot 576, .slot 1120, .slot 160, .slot 416, .slot 224, .slot 128, .slot 544,
    .slot 96, .slot 1216, .slot 768, .slot 480, .slot 448, .slot 1248, .slot 864, .slot 256, .slot 384,
    .slot 512, .slot 736, .slot 832, .slot 704, .slot 64, .slot 672, .reg .mm13]

/-- The registers of the column parities at the loop's head and end. -/
def parReg : Vector RegMm 5 := #v[.mm13, .mm0, .mm1, .mm15, .mm10]

end

end ProverAsm.Layout.FillJob.Keccak
