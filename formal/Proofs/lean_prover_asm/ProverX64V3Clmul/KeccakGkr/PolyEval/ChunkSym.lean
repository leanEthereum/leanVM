module

public import ProverX64V3Clmul.KeccakGkr.PolyEval.Table
public meta import ProverX64V3Clmul.KeccakGkr.PolyEval.Table
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public import Elf.X64.Sym.Tactic
public meta import Elf.X64.Sym.Tactic
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.PolyEvalNew
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.PolyEvalNew

/-!
# One chunk of `PolyEval::new`, symbolically

Inside `PolyEval::new`'s loop over the chunks of eight powers, after `memset` has zeroed the
6144-byte table at RSP + 392, rustc's inlined `byte_sums` fills the table in three parts:

- `b13`, straight-line: entries 1 to 31 by scalar xors, then entries 32 to 63 four at a time in
  `ymm` registers (entry `m` xor weight 5, transposed by `vpermpd`, `vblendps`, `vshufps`, ... and
  back); it leaves weight 6's limbs broadcast in `ymm0` to `ymm2` and RAX zero;
- `b14`, a loop of 16 iterations: entries `64 + 4 i` to `64 + 4 i + 3` from entries `4 i` to
  `4 i + 3` and weight 6;
- `b15` broadcasts weight 7's limbs; `b16`, 32 iterations: entries `128 + 4 i ..` from `4 i ..` and
  weight 7.

Here each part runs once in the symbolic executor (`q13`, `q14`, `q15`, `q16`), and the checks name
what it does: `q13_cells`, each entry `b < 64` a cell whose halves are the xors of the weights' limbs
that `b`'s bits pick (`leaves`); `q14_cells`, `q16_cells`, each written cell the cell below xor a
broadcast limb. The environments:

- `s13`, `s15`: region 0 the 6536-byte frame from RSP, region 1 the chunk's 192 bytes of weights
  (at R15 + R14 in `b13`, the word at RSP + 344 in `b15`);
- `s14`, `s16`: region 0 the window from RSP + RAX + 392, the iteration's source at its start and
  its destination 1536 (or 3072) bytes above; the broadcast limbs are the variables 0 to 2.
-/

namespace ProverX64V3Clmul.KeccakGkr.PolyEval

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.PolyEvalNew

set_option Elab.async false

@[expose] public section

/-- The frame below the pushes: `subq $4096` and `subq $2440`. -/
def frameSize : Nat := 6536

/-- The weights' address in `b13`: R15 + R14, the powers plus `192 · chunk`. -/
def wAddr : Sym := .bin .add .W64 (.reg .r15) (.reg .r14)

/-- Limb `j` of weight `i`, a load from region 1. -/
def wLeaf (j i : Nat) : Sym := .load 1 (24 * i + 8 * j) 8

/-- Four lanes of one value. -/
def bcast (v : Sym) : List Sym := [v, v, v, v]

/-- `b13`'s state: the frame, the weights at R15 + R14, the powers' pointer at RSP + 8, entry 0
zero. -/
def s13 : SState :=
  { init [frameSize, 192] [(.rsp, .ptr 0 0)] [] [] [(wAddr, 1, 0)] with
    known := [⟨0, 8, 8, .reg .r15⟩, ⟨0, 392, 8, .lit 0⟩, ⟨0, 400, 8, .lit 0⟩, ⟨0, 408, 8, .lit 0⟩] }

/-- `b15`'s state: the frame, the weights at the word at RSP + 344. -/
def s15 : SState :=
  { init [frameSize, 192] [(.rsp, .ptr 0 0)] with known := [⟨0, 344, 8, .ptr 1 0⟩] }

/-- A loop iteration's state: region 0 the window of `n` bytes from RSP + RAX + 392, the
broadcast limbs the variables 0 to 2. -/
def sLoop (n : Nat) : SState :=
  { init [n] [] [] [] [(.bin .add .W64 (.reg .rsp) (.reg .rax), 0, -392)] with
    vregs := [(.mm0, bcast (.var 0)), (.mm1, bcast (.var 1)), (.mm2, bcast (.var 2))] }

end

sym_part q13 := exec b13 s13
sym_part q14 := exec b14 (sLoop 1632)
sym_part q15 := exec b15 s15
sym_part q16 := exec b16 (sLoop 3168)

@[expose] public section

/-! ## `b13` -/

/-- The scalar slots but `out`'s and the chunk count's at RSP + 144 and RSP + 152, and the table's
entries 1 to 63: what `b13` writes. -/
def in13 (w : Write) : Bool :=
  w.r == 0 && (decide (32 ≤ w.off ∧ w.off + w.n ≤ 144) || decide (160 ≤ w.off ∧ w.off + w.n ≤ 344) ||
    decide (416 ≤ w.off ∧ w.off + w.n ≤ 1928))

theorem q13_exit : q13.exit = .fall := by decide +kernel
theorem q13_regs : q13.out.reg .rsp = some (.ptr 0 0) ∧ q13.out.reg .rax = some (.lit 0) ∧
    q13.out.vreg .mm0 = some (bcast (wLeaf 0 6)) ∧ q13.out.vreg .mm1 = some (bcast (wLeaf 1 6)) ∧
    q13.out.vreg .mm2 = some (bcast (wLeaf 2 6)) := by decide +kernel
theorem q13_writes : q13.out.mem.all in13 = true := by heavy_decide
/-- **Entries 1 to 63**: limb `j` of entry `b`, the xor of the weights' limbs `j` that `b` picks. -/
theorem q13_cells : (List.range' 1 63).all (fun b ↦ (List.range 3).all fun j ↦
    cellIs q13.out.mem 0 (392 + 24 * b + 8 * j) (leaves (wLeaf j) b false)
      (leaves (wLeaf j) b true)) = true := by heavy_decide

/-! ## The loops -/

/-- Cell `q` of a loop's destination: the source's cell `q` xor broadcast limb `q mod 3`. -/
def loopLeaves (q : Nat) (h : Bool) : List (Sym × Bool) := [(.load 0 (8 * q) 8, h), (.var (q % 3), h)]

/-- A loop iteration's writes: the destination's 96 bytes from `dst`. -/
def inDst (dst : Nat) (w : Write) : Bool := w.r == 0 && decide (dst ≤ w.off ∧ w.off + w.n ≤ dst + 96)

theorem q14_exit : q14.exit = .cond (.not (.cmp .eq .W64 (.bin .add .W64 (.lit 96) (.reg .rax))
    (.lit 1536))) label_10 := by decide +kernel
theorem q14_regs : q14.out.reg .rax = some (.bin .add .W64 (.lit 96) (.reg .rax)) ∧
    q14.out.reg .rsp = some (.reg .rsp) ∧ q14.out.reg .r14 = some (.reg .r14) ∧
    q14.out.vreg .mm0 = some (bcast (.var 0)) ∧
    q14.out.vreg .mm1 = some (bcast (.var 1)) ∧ q14.out.vreg .mm2 = some (bcast (.var 2)) := by
  decide +kernel
theorem q14_writes : q14.out.mem.all (inDst 1536) = true := by heavy_decide
theorem q14_cells : (List.range 12).all (fun q ↦
    cellIs q14.out.mem 0 (1536 + 8 * q) (loopLeaves q false) (loopLeaves q true)) = true := by
  heavy_decide

theorem q15_exit : q15.exit = .fall := by decide +kernel
theorem q15_regs : q15.out.reg .rsp = some (.ptr 0 0) ∧ q15.out.reg .rax = some (.lit 0) ∧
    q15.out.reg .r14 = some (.load 0 152 8) ∧
    q15.out.vreg .mm0 = some (bcast (wLeaf 0 7)) ∧ q15.out.vreg .mm1 = some (bcast (wLeaf 1 7)) ∧
    q15.out.vreg .mm2 = some (bcast (wLeaf 2 7)) := by decide +kernel
theorem q15_mem : q15.out.mem = [] := by decide +kernel

theorem q16_exit : q16.exit = .cond (.not (.cmp .eq .W64 (.bin .add .W64 (.lit 96) (.reg .rax))
    (.lit 3072))) label_12 := by decide +kernel
theorem q16_regs : q16.out.reg .rax = some (.bin .add .W64 (.lit 96) (.reg .rax)) ∧
    q16.out.reg .rsp = some (.reg .rsp) ∧ q16.out.reg .r14 = some (.reg .r14) ∧
    q16.out.vreg .mm0 = some (bcast (.var 0)) ∧
    q16.out.vreg .mm1 = some (bcast (.var 1)) ∧ q16.out.vreg .mm2 = some (bcast (.var 2)) := by
  decide +kernel
theorem q16_writes : q16.out.mem.all (inDst 3072) = true := by heavy_decide
theorem q16_cells : (List.range 12).all (fun q ↦
    cellIs q16.out.mem 0 (3072 + 8 * q) (loopLeaves q false) (loopLeaves q true)) = true := by
  heavy_decide

theorem b14_label : label_10Offset = b14Offset := by decide +kernel
theorem b16_label : label_12Offset = b16Offset := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.PolyEval
