module

public import Elf.X64.Sym
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Twiddle
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Twiddle

/-!
# `twiddle`'s blocks from `2^24` on, run by the symbolic executor (x86-64)

For a block of `2^24` or more `twiddle` sums row `r = dim - layer - 1` of the evaluations past its
first entry over the block's bits (`span_get`), `layer` entries from `rowv = ev + 8 (start + 1)`,
`start` the row's offset: a 16-wide AVX2 loop (`b14`, `.LAdditiveNttF64Twiddle_11`) over the first
`n16 = layer & ~15` entries, four accumulators of four lanes (YMM2, YMM9, YMM10, YMM11), a 4-wide
loop (`b18`, `_15`) up to `n4 = layer & ~3`, one accumulator (YMM1), and a scalar loop (`b23`,
`b24`, `b22`) up to `layer`. A lane loads entry `j` with `vpmaskmovq` under the mask
`(block >> (j & 63)) << 63`, the lane indices in YMM3 (YMM2 in the 4-wide loop).

The executor runs each piece from a state of its own (each a fresh environment of the machine
state it starts from):
- `preS`: the entry to the 16-wide loop's head (`b0`, `b4`, `b5`, `b6`, `b7`, `b8`, `b11`,
  `b13`): region 0 the frame (the three pushes and the return address), region 1 the table's 48
  bytes at RDI, regions 2 to 7 the constant pools (read-only, their words known);
- `S16`: an iteration of the 16-wide loop, region 0 the 128 bytes it reads, at RAX + 8 R14 - 96;
- `S15`, `S16b`: the 16 lanes' XOR (`b15`) and the test of `layer & 12` (`b16`), YMM0 kept;
- `S17`: the 4-wide loop's set-up (`b17`), regions the three constant pools it reads;
- `S18`: an iteration of the 4-wide loop, region 0 the 32 bytes at R10 + 8 R14;
- `S19`: the four lanes' XOR (`b19`); `b20`: the scalar loop's bounds;
- `b23`, `S24`, `b22`: the scalar loop's bit test, its XOR (region 0 the word at R9), its step;
- `S3`: the return (`b3`), region 0 the frame.
-/

namespace ProverAsm.Commit.X64.TwiddleSlow

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle

@[expose] public section

/-- The state `exec ds S` ends in (`S` where it fails). -/
def after (ds : List Directive) (S : SState) : SState :=
  match exec ds S with
  | some (S', _) => S'
  | none => S

/-- Vector register `r` its atoms. -/
def vin (r : RegMm) (S : SState) : SState := S.setVReg r (mkLanes 8 (Sym.vreg r))

/-! ## To the 16-wide loop -/

/-- The constant pools' regions. -/
def lcpi : List (Label × Nat) :=
  [(".LCPI638_0", 2), (".LCPI638_1", 3), (".LCPI638_2", 4), (".LCPI638_3", 5), (".LCPI638_4", 6),
    (".LCPI638_5", 7)]

/-- At the entry. -/
def preS : SState :=
  ((initRo [1, 2, 3, 4, 5, 6, 7] [32, 48, 32, 8, 8, 8, 8, 8] [(.rsp, .ptr 0 24), (.rdi, .ptr 1 0)]
      (labels := lcpi))
    |>.withKnownBytes 2 0 8 (.lit 0) |>.withKnownBytes 2 8 8 (.lit 1) |>.withKnownBytes 2 16 8 (.lit 2)
    |>.withKnownBytes 2 24 8 (.lit 3) |>.withKnownBytes 3 0 8 (.lit 4) |>.withKnownBytes 4 0 8 (.lit 8)
    |>.withKnownBytes 5 0 8 (.lit 12) |>.withKnownBytes 6 0 8 (.lit 63) |>.withKnownBytes 7 0 8 (.lit 16)
    |>.withBound (alignFact 2 32).1 (alignFact 2 32).2)
    |> vin .mm2 |> vin .mm9 |> vin .mm10 |> vin .mm11

/-- The row `dim + !layer`. -/
def tS : Sym := .bin .add .W64 (.load 1 40 8) (.un .not .W64 (.reg .rsi))
/-- `r - 1`, saturated. -/
def satS : Sym := .ite (.not (.cmp .ult .W64 tS (.lit 1))) (.bin .sub .W64 tS (.lit 1)) (.lit 0)
/-- `r (r - 1) / 2`. -/
def hS : Sym := .bin .shr .W64 (.bin .mul .W64 satS tS) (.lit 1)
/-- `dim r`. -/
def prodS : Sym := .bin .mul .W64 (.load 1 40 8) tS
/-- The row's offset. -/
def startS : Sym := .bin .sub .W64 prodS hS
/-- The row's first entry past its first, `ev + 8 (start + 1)`. -/
def rowS : Sym := .bin .add .W64 (.lit 8) (.bin .add .W64 (.load 1 8 8) (.bin .mul .W64 startS (.lit 8)))
/-- `8 layer - 8`. -/
def lenS : Sym := .bin .add .W64 (.lit 18446744073709551608) (.bin .mul .W64 (.reg .rsi) (.lit 8))
/-- `layer`. -/
def layS : Sym := .bin .add .W64 (.bin .shr .W64 lenS (.lit 3)) (.lit 1)
/-- `layer & ~15`. -/
def n16S : Sym := .bin .and .W64 layS (.lit 4611686018427387888)
/-- RAX at the 16-wide loop: `rowv + 96`. -/
def raxS : Sym :=
  .bin .add .W64 (.lit 104) (.bin .sub .W64 (.bin .add .W64 (.load 1 8 8) (.bin .mul .W64 prodS (.lit 8)))
    (.bin .shl .W64 hS (.lit 3)))
/-- `start + layer + 1`, the row's end. -/
def endS : Sym := .bin .add .W64 (.bin .add .W64 (.reg .rsi) (.lit 1)) startS

/-- The broadcast of a word. -/
def bc (v : Sym) : List Sym := [v, v, v, v]

end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_part q0 := exec b0 preS
sym_part q4 := exec b4 (after b0 preS)
sym_part q5 := exec b5 (after b4 (after b0 preS))
sym_part q6 := exec b6 (after b5 (after b4 (after b0 preS)))
sym_part q7 := exec b7 (after b6 (after b5 (after b4 (after b0 preS))))
sym_part q8 := exec b8 (after b7 (after b6 (after b5 (after b4 (after b0 preS)))))
sym_part q11 := exec b11 (after b8 (after b7 (after b6 (after b5 (after b4 (after b0 preS))))))
sym_part q13 := exec b13 (after b11 (after b8 (after b7 (after b6 (after b5 (after b4 (after b0 preS)))))))

public section

theorem q0_after : after b0 preS = q0.out := by rw [after, q0.run]
theorem q4_after : after b4 (after b0 preS) = q4.out := by rw [after, q4.run]
theorem q5_after : after b5 (after b4 (after b0 preS)) = q5.out := by rw [after, q5.run]
theorem q6_after : after b6 (after b5 (after b4 (after b0 preS))) = q6.out := by rw [after, q6.run]
theorem q7_after : after b7 (after b6 (after b5 (after b4 (after b0 preS)))) = q7.out := by
  rw [after, q7.run]
theorem q8_after : after b8 (after b7 (after b6 (after b5 (after b4 (after b0 preS))))) = q8.out := by
  rw [after, q8.run]
theorem q11_after :
    after b11 (after b8 (after b7 (after b6 (after b5 (after b4 (after b0 preS)))))) = q11.out := by
  rw [after, q11.run]

theorem q0_exit : q0.exit = .cond (.not (.cmp .ult .W64 (.reg .rdx) (.lit 16777216))) label_1 := by
  decide +kernel
theorem q4_exit : q4.exit = .cond (.cmp .addC .W64 (.bin .add .W64 (.reg .rsi) (.lit 1)) startS) label_25 := by
  decide +kernel
theorem q5_exit : q5.exit = .cond (.and (.not (.cmp .ult .W64 endS (.load 1 16 8)))
    (.not (.cmp .eq .W64 endS (.load 1 16 8)))) label_25 := by decide +kernel
theorem q6_exit : q6.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.bin .add .W64 (.reg .rsi) (.lit 1))
    (.bin .add .W64 (.reg .rsi) (.lit 1))) (.lit 0)) label_26 := by decide +kernel
theorem q7_exit : q7.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0)) label_5 := by
  decide +kernel
theorem q8_exit : q8.exit = .cond (.not (.cmp .ult .W64 lenS (.lit 24))) label_8 := by decide +kernel
theorem q11_exit : q11.exit = .cond (.not (.cmp .ult .W64 lenS (.lit 120))) label_10 := by decide +kernel
theorem q13_exit : q13.exit = .fall := by decide +kernel

/-- The registers at the 16-wide loop's head. -/
theorem q13_regs : q13.out.reg .rax = some raxS ∧ q13.out.reg .rbx = some (.lit 4611686018427387888) ∧
    q13.out.reg .rcx = some n16S ∧ q13.out.reg .rdx = some (.reg .rdx) ∧ q13.out.reg .rdi = some startS ∧
    q13.out.reg .rsi = some (.reg .rsi) ∧ q13.out.reg .r8 = some (.load 1 8 8) ∧
    q13.out.reg .r9 = some (.bin .add .W64 rowS (.bin .mul .W64 n16S (.lit 8))) ∧
    q13.out.reg .r10 = some rowS ∧ q13.out.reg .r11 = some layS ∧ q13.out.reg .r14 = some (.lit 0) ∧
    q13.out.reg .rsp = some (.ptr 0 0) ∧ q13.out.reg .rbp = some (.reg .rbp) ∧
    q13.out.reg .r12 = some (.reg .r12) ∧ q13.out.reg .r13 = some (.reg .r13) ∧
    q13.out.reg .r15 = some (.reg .r15) := by decide +kernel

/-- The vector registers at the 16-wide loop's head. -/
theorem q13_vregs : q13.out.vreg .mm0 = some [.reg .rdx] ∧ q13.out.vreg .mm1 = some (bc (.reg .rdx)) ∧
    q13.out.vreg .mm2 = some [.lit 0, .lit 0] ∧ q13.out.vreg .mm3 = some [.lit 0, .lit 1, .lit 2, .lit 3] ∧
    q13.out.vreg .mm4 = some (bc (.lit 4)) ∧ q13.out.vreg .mm5 = some (bc (.lit 8)) ∧
    q13.out.vreg .mm6 = some (bc (.lit 12)) ∧ q13.out.vreg .mm7 = some (bc (.lit 63)) ∧
    q13.out.vreg .mm8 = some (bc (.lit 16)) ∧ q13.out.vreg .mm9 = some [.lit 0, .lit 0] ∧
    q13.out.vreg .mm10 = some [.lit 0, .lit 0] ∧ q13.out.vreg .mm11 = some [.lit 0, .lit 0] := by
  decide +kernel

/-- The writes are the three pushes, the frame's first 24 bytes. -/
theorem q13_mem : q13.out.mem.all (fun w => w.r == 0 && w.off + w.n ≤ 24) = true := by decide +kernel

/-- The pushes: R14 at 16, RBX at 8. -/
theorem q13_pushes : ∀ i < 8, findWrite 0 (16 + i) q13.out.mem = some (.reg .r14, i) ∧
    findWrite 0 (8 + i) q13.out.mem = some (.reg .rbx, i) := by decide +kernel

/-! ## The 16-wide loop -/

end

@[expose] public section

/-- The 128 bytes an iteration of the 16-wide loop reads: RAX + 8 R14 - 96. -/
def x16 : Sym := .bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .r14) (.lit 8))

/-- An iteration of the 16-wide loop. -/
def S16 : SState :=
  (init [128] (aliases := [(x16, 0, 96)])) |> vin .mm0 |> vin .mm1 |> vin .mm2 |> vin .mm3 |> vin .mm4 |> vin .mm5
    |> vin .mm6 |> vin .mm7 |> vin .mm8 |> vin .mm9 |> vin .mm10 |> vin .mm11

/-- A lane loaded under its mask: lane `j` of `x` shifted right by the index `c` (masked by lane `j`
of `m`), its low bit moved to the sign, selecting the load `ld`. -/
def selS (x : RegMm) (c : Sym) (m : RegMm) (j : Nat) (ld : Sym) : Sym :=
  .ite (.msb .W64 (.bin .shl .W64 (.ite (.cmp .ult .W64 (.bin .and .W64 c (.vreg m j)) (.lit 64))
    (.bin .shr .W64 (.vreg x j) (.bin .and .W64 c (.vreg m j))) (.lit 0)) (.lit 63))) ld (.lit 0)

/-- Lane `j` of accumulator `k` of the 16-wide loop after an iteration: its index lane `j` of YMM3
plus `4 k` (YMM4, YMM5, YMM6 hold 4, 8, 12). -/
def acc16 (k : Nat) (j : Nat) : Sym :=
  match k with
  | 0 => .bin .xor .W64 (selS .mm1 (.vreg .mm3 j) .mm7 j (.load 0 (8 * j) 8)) (.vreg .mm2 j)
  | 1 => .bin .xor .W64 (.vreg .mm9 j)
      (selS .mm1 (.bin .add .W64 (.vreg .mm3 j) (.vreg .mm4 j)) .mm7 j (.load 0 (32 + 8 * j) 8))
  | 2 => .bin .xor .W64 (.vreg .mm10 j)
      (selS .mm1 (.bin .add .W64 (.vreg .mm3 j) (.vreg .mm5 j)) .mm7 j (.load 0 (64 + 8 * j) 8))
  | _ => .bin .xor .W64 (.vreg .mm11 j)
      (selS .mm1 (.bin .add .W64 (.vreg .mm3 j) (.vreg .mm6 j)) .mm7 j (.load 0 (96 + 8 * j) 8))

end

sym_part l16 := exec b14 S16

public section

theorem l16_exit : l16.exit = .cond (.not (.cmp .eq .W64 (.reg .rcx) (.bin .add .W64 (.lit 16) (.reg .r14))))
    label_11 := by decide +kernel

theorem l16_regs : l16.out.reg .r14 = some (.bin .add .W64 (.lit 16) (.reg .r14)) ∧
    ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15],
      l16.out.reg r = some (.reg r) := by decide +kernel

theorem l16_vregs : l16.out.vreg .mm2 = some ((List.range 4).map (acc16 0)) ∧
    l16.out.vreg .mm9 = some ((List.range 4).map (acc16 1)) ∧
    l16.out.vreg .mm10 = some ((List.range 4).map (acc16 2)) ∧
    l16.out.vreg .mm11 = some ((List.range 4).map (acc16 3)) ∧
    l16.out.vreg .mm3 = some ((List.range 4).map fun j => .bin .add .W64 (.vreg .mm8 j) (.vreg .mm3 j)) ∧
    ∀ r ∈ [RegMm.mm0, .mm1, .mm4, .mm5, .mm6, .mm7, .mm8], l16.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by
  decide +kernel

theorem l16_mem : l16.out.mem = [] := by decide +kernel

/-! ## Between the loops -/

end

@[expose] public section

/-- The 16 lanes' XOR. -/
def S15 : SState := init [] |> vin .mm0 |> vin .mm2 |> vin .mm9 |> vin .mm10 |> vin .mm11

/-- The test of `layer & 12`. -/
def S16b : SState := init [] |> vin .mm0

/-- The 4-wide loop's set-up: region 0 `.LCPI638_0`, 1 `.LCPI638_4`, 2 `.LCPI638_1`. -/
def lcpi17 : List (Label × Nat) := [(".LCPI638_0", 0), (".LCPI638_4", 1), (".LCPI638_1", 2)]

def S17 : SState :=
  ((initRo [0, 1, 2] [32, 8, 8] (labels := lcpi17)) |>.withKnownBytes 0 0 8 (.lit 0)
    |>.withKnownBytes 0 8 8 (.lit 1) |>.withKnownBytes 0 16 8 (.lit 2) |>.withKnownBytes 0 24 8 (.lit 3)
    |>.withKnownBytes 1 0 8 (.lit 63) |>.withKnownBytes 2 0 8 (.lit 4))
    |> vin .mm0

/-- The four lanes' XOR in `b15` and `b19` as `vpshufd $238` leaves it: lane 1 in two halves. -/
def halves (x : Sym) : Sym :=
  .bin .or .W64 (.un .trunc .W32 x) (.bin .shl .W64 (.bin .shr .W64 x (.lit 32)) (.lit 32))

/-- Lane `j` of the four accumulators' XOR. -/
def x4 (j : Nat) : Sym :=
  .bin .xor .W64 (.vreg .mm11 j) (.bin .xor .W64 (.vreg .mm10 j) (.bin .xor .W64 (.vreg .mm9 j) (.vreg .mm2 j)))

end

sym_part p15 := exec b15 S15
sym_part p16 := exec b16 S16b
sym_part p17 := exec b17 S17

public section

theorem p15_exit : p15.exit = .cond (.cmp .eq .W64 (.reg .r11) (.reg .rcx)) label_21 := by decide +kernel

theorem p15_rax : p15.out.reg .rax = some (.bin .xor .W64 (.bin .xor .W64 (x4 0) (x4 2))
    (halves (.bin .xor .W64 (x4 1) (x4 3)))) := by decide +kernel

theorem p15_regs : ∀ r ∈ [Reg64.rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
    .r14, .r15], p15.out.reg r = some (.reg r) := by decide +kernel

theorem p15_mem : p15.out.mem = [] := by decide +kernel

theorem p15_mm0 : p15.out.vreg .mm0 = some (mkLanes 8 (Sym.vreg .mm0)) := by decide +kernel

theorem p16_exit : p16.exit = .cond (.cmp .eq .W8 (.bin .and .W8 (.reg .r11) (.lit 12)) (.lit 0)) label_17 := by
  decide +kernel

theorem p16_regs : ∀ r ∈ allRegs, p16.out.reg r = some (.reg r) := by decide +kernel

theorem p16_mem : p16.out.mem = [] := by decide +kernel

theorem p16_mm0 : p16.out.vreg .mm0 = some (mkLanes 8 (Sym.vreg .mm0)) := by decide +kernel

theorem p17_exit : p17.exit = .fall := by decide +kernel

theorem p17_regs : p17.out.reg .rbx = some (.bin .add .W64 (.lit 12) (.reg .rbx)) ∧
    p17.out.reg .rcx = some (.bin .and .W64 (.bin .add .W64 (.lit 12) (.reg .rbx)) (.reg .r11)) ∧
    p17.out.reg .r9 = some (.bin .add .W64 (.reg .r10)
      (.bin .mul .W64 (.bin .and .W64 (.bin .add .W64 (.lit 12) (.reg .rbx)) (.reg .r11)) (.lit 8))) ∧
    p17.out.reg .r14 = some (.reg .rcx) ∧
    ∀ r ∈ [Reg64.rax, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r10, .r11, .r12, .r13, .r15],
      p17.out.reg r = some (.reg r) := by decide +kernel

theorem p17_vregs : p17.out.vreg .mm0 = some (bc (.vreg .mm0 0)) ∧ p17.out.vreg .mm1 = some [.reg .rax] ∧
    p17.out.vreg .mm2 = some [.reg .rcx, .bin .or .W64 (.reg .rcx) (.lit 1), .bin .or .W64 (.reg .rcx) (.lit 2),
      .bin .or .W64 (.reg .rcx) (.lit 3)] ∧
    p17.out.vreg .mm3 = some (bc (.lit 63)) ∧ p17.out.vreg .mm4 = some (bc (.lit 4)) := by decide +kernel

theorem p17_mem : p17.out.mem = [] := by decide +kernel

/-! ## The 4-wide loop -/

end

@[expose] public section

/-- The 32 bytes an iteration of the 4-wide loop reads: R10 + 8 R14. -/
def x4w : Sym := .bin .add .W64 (.reg .r10) (.bin .mul .W64 (.reg .r14) (.lit 8))

/-- An iteration of the 4-wide loop. -/
def S18 : SState :=
  (init [32] (aliases := [(x4w, 0, 0)])) |> vin .mm0 |> vin .mm1 |> vin .mm2 |> vin .mm3 |> vin .mm4

/-- Lane `j` of the accumulator after an iteration of the 4-wide loop. -/
def acc4 (j : Nat) : Sym :=
  .bin .xor .W64 (.vreg .mm1 j) (selS .mm0 (.vreg .mm2 j) .mm3 j (.load 0 (8 * j) 8))

/-- The 4 lanes' XOR. -/
def S19 : SState := init [] |> vin .mm1

end

sym_part l4 := exec b18 S18
sym_part p19 := exec b19 S19

public section

theorem l4_exit : l4.exit = .cond (.not (.cmp .eq .W64 (.reg .rcx) (.bin .add .W64 (.lit 4) (.reg .r14))))
    label_15 := by decide +kernel

theorem l4_regs : l4.out.reg .r14 = some (.bin .add .W64 (.lit 4) (.reg .r14)) ∧
    ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15],
      l4.out.reg r = some (.reg r) := by decide +kernel

theorem l4_vregs : l4.out.vreg .mm1 = some ((List.range 4).map acc4) ∧
    l4.out.vreg .mm2 = some ((List.range 4).map fun j => .bin .add .W64 (.vreg .mm2 j) (.vreg .mm4 j)) ∧
    ∀ r ∈ [RegMm.mm0, .mm3, .mm4], l4.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel

theorem l4_mem : l4.out.mem = [] := by decide +kernel

theorem p19_exit : p19.exit = .cond (.cmp .eq .W64 (.reg .r11) (.reg .rcx)) label_21 := by decide +kernel

theorem p19_rax : p19.out.reg .rax = some (.bin .xor .W64 (.bin .xor .W64 (.vreg .mm1 0) (.vreg .mm1 2))
    (halves (.bin .xor .W64 (.vreg .mm1 1) (.vreg .mm1 3)))) := by decide +kernel

theorem p19_regs : ∀ r ∈ [Reg64.rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
    .r14, .r15], p19.out.reg r = some (.reg r) := by decide +kernel

theorem p19_mem : p19.out.mem = [] := by decide +kernel

/-! ## The scalar loop and the return -/

end

@[expose] public section

/-- The scalar loop's XOR: region 0 the word at R9. -/
def S24 : SState := init [8] [(.r9, .ptr 0 0)]

/-- The return: region 0 the frame from RSP. -/
def S3 : SState := init [32] [(.rsp, .ptr 0 0)]

end

sym_part p20 := exec b20 (init [])
sym_part p23 := exec b23 (init [])
sym_part p24 := exec b24 S24
sym_part p22 := exec b22 (init [])
sym_part p3 := exec b3 S3

public section

theorem p20_exit : p20.exit = .jump label_18 := by decide +kernel

theorem p20_regs : p20.out.reg .rdi = some (.bin .add .W64 (.reg .r8) (.bin .mul .W64 (.reg .rdi) (.lit 8))) ∧
    p20.out.reg .rsi = some (.bin .add .W64 (.lit 8) (.bin .add .W64 (.bin .add .W64 (.reg .r8)
      (.bin .mul .W64 (.reg .rdi) (.lit 8))) (.bin .mul .W64 (.reg .rsi) (.lit 8)))) ∧
    ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
      p20.out.reg r = some (.reg r) := by decide +kernel

theorem p20_mem : p20.out.mem = [] := by decide +kernel

theorem p23_exit : p23.exit = .cond (.not (.cmp .bit .W64 (.reg .rdx) (.reg .rcx))) label_20 := by decide +kernel

theorem p23_regs : ∀ r ∈ allRegs, p23.out.reg r = some (.reg r) := by decide +kernel

theorem p23_mem : p23.out.mem = [] := by decide +kernel

theorem p24_exit : p24.exit = .jump label_20 := by decide +kernel

theorem p24_regs : p24.out.reg .rax = some (.bin .xor .W64 (.reg .rax) (.load 0 0 8)) ∧
    p24.out.reg .r9 = some (.ptr 0 0) ∧
    ∀ r ∈ [Reg64.rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r10, .r11, .r12, .r13, .r14, .r15],
      p24.out.reg r = some (.reg r) := by decide +kernel

theorem p24_mem : p24.out.mem = [] := by decide +kernel

theorem p22_exit : p22.exit = .cond (.cmp .eq .W64 (.bin .add .W64 (.lit 8) (.reg .r9)) (.reg .rsi)) label_21 := by
  decide +kernel

theorem p22_regs : p22.out.reg .rcx = some (.bin .add .W64 (.reg .rcx) (.lit 1)) ∧
    p22.out.reg .r9 = some (.bin .add .W64 (.lit 8) (.reg .r9)) ∧
    ∀ r ∈ [Reg64.rax, .rbx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r10, .r11, .r12, .r13, .r14, .r15],
      p22.out.reg r = some (.reg r) := by decide +kernel

theorem p22_mem : p22.out.mem = [] := by decide +kernel

theorem p3_exit : p3.exit = .ret (.load 0 24 8) := by decide +kernel

theorem p3_regs : p3.out.reg .rbx = some (.load 0 8 8) ∧ p3.out.reg .r14 = some (.load 0 16 8) ∧
    p3.out.reg .rsp = some (.ptr 0 32) ∧
    ∀ r ∈ [Reg64.rax, .rbp, .r12, .r13, .r15], p3.out.reg r = some (.reg r) := by decide +kernel

theorem p3_mem : p3.out.mem = [] := by decide +kernel

end

end ProverAsm.Commit.X64.TwiddleSlow
