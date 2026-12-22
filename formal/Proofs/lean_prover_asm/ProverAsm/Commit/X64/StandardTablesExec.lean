module

public import ProverAsm.Commit.X64.StandardEpilogue
public meta import ProverAsm.Commit.X64.StandardEpilogue

/-!
# `standard`'s tables' loop, run by the symbolic executor

The tables' loop (`b49` to `b126`) builds, for each row `i`, its three tables of 256 span sums in a 6144-byte
buffer at `440(%rsp)` and copies it to the tables' block. Each block runs from a state of its own:

- `setupS` (`b49`): the frame and the five constant pools it broadcasts;
- `gotS "memset"`, `gotS "memcpy"` (`b51`, `b55`, `b58`, `b82`, `b105`): the frame and the callee's GOT slot;
- `rbxS` (`b52`, `b53`): the frame, `memset`'s address in RBX;
- `slotS` (`b62`, `b85`, `b108`): the frame below the buffer and the buffer's word the block writes;
- `lanesS` (`b73`, `b96`, `b119`): the frame and the lane indices `.LCPI615_12`;
- `wideS` (`b74`, `b97`, `b120`): the four words an iteration of a 4-wide loop reads;
- `redS` (`b75`, `b98`, `b121`): the four lanes' XOR;
- `wordS` (`b80`, `b103`, `b126`): the word a scalar loop's XOR reads;
- `frameV`: a part's others, `frameS` the rest.

A part's blocks keep YMM11 and YMM12 (`vk`), the lanes `63` and `4` its 4-wide loop uses.

The 16-wide loops (`b69` to `b72`, `b92` to `b95`, `b115` to `b118`) never run: a part has at most eight entries.
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The constant pools `b49` broadcasts: `63`, `4`, `8`, `12`, `16`. -/
def setupTables : List (Label × List UInt8) :=
  [(".LCPI615_18", wordBytes 63), (".LCPI615_14", wordBytes 4), (".LCPI615_16", wordBytes 8),
    (".LCPI615_17", wordBytes 12), (".LCPI615_19", wordBytes 16)]

/-- At `b49`: the frame, the five pools read-only, their words known. -/
def setupS : SState :=
  kw 5 [16] (kw 4 [12] (kw 3 [8] (kw 2 [4] (kw 1 [63] (initRo [1, 2, 3, 4, 5] [6648, 8, 8, 8, 8, 8] [(.rsp, .ptr 0 8)]
    [(".LCPI615_18", 1), (".LCPI615_14", 2), (".LCPI615_16", 3), (".LCPI615_17", 4), (".LCPI615_19", 5)])))))

/-- At `b52`, `b53`: the frame, `memset`'s address in RBX. -/
def rbxS : SState := init [6648] [(.rsp, .ptr 0 8), (.rbx, .label "memset")]

/-- `S` with YMM11 and YMM12, the lanes `63` and `4` of the 4-wide loops, their atoms: a part's blocks keep them. -/
def vk (S : SState) : SState := S |> vin .mm11 |> vin .mm12

/-- At a part's block that reads only the frame. -/
def frameV : SState := vk frameS

/-- At a block that writes the buffer's word at `o(%rsp, r)`: region 0 the frame below the buffer, region 1 the
word. -/
def slotS (r : Reg64) (o : Nat) : SState :=
  vk (init [448, 8] [(.rsp, .ptr 0 8)] (aliases := [(.bin .add .W64 (.ptr 0 8) (.reg r), 1, -(o : Int))]))

/-- The lane indices `0, 1, 2, 3` a 4-wide loop's set-up reads. -/
def lanesTables : List (Label × List UInt8) := (standardTables.drop 12).take 1

/-- At a 4-wide loop's set-up: the frame, the lane indices read-only, XMM0 its atoms. -/
def lanesS : SState :=
  vk ((initRo [1] [6648, 32] [(.rsp, .ptr 0 8)] [(".LCPI615_12", 1)] [alignFact 1 32] |> kw 1 [0, 1, 2, 3]) |> vin .mm0)

/-- At an iteration of a 4-wide loop: the 32 bytes at `x + o` it reads, the vector registers' atoms. -/
def wideS (x : Sym) (o : Int) : SState :=
  init [32] (aliases := [(x, 0, o)]) |> vin .mm0 |> vin .mm1 |> vin .mm2 |> vin .mm11 |> vin .mm12

/-- The address part 0's 4-wide loop reads at, `8 + R15 + 8 R13`. -/
def wide0 : Sym := .bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r13) (.lit 8))
/-- Part 1's, `RSI + 8 R8`. -/
def wide1 : Sym := .bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.reg .r8) (.lit 8))
/-- Part 2's, `RAX + 8 R14`. -/
def wide2 : Sym := .bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .r14) (.lit 8))

/-- At a 4-wide loop's XOR of its lanes: the frame, YMM1 its atoms. -/
def redS : SState := vk (frameS |> vin .mm1)

/-- At a scalar loop's XOR: the word at `r`. -/
def wordS (r : Reg64) : SState := vk (init [8] [(r, .ptr 0 0)])

/-- What `vpshufd $238` leaves of lane 1, in two halves. -/
def halves (x : Sym) : Sym :=
  .bin .or .W64 (.un .trunc .W32 x) (.bin .shl .W64 (.bin .shr .W64 x (.lit 32)) (.lit 32))

/-- The four lanes' XOR, as `b75`, `b98`, `b121` fold them. -/
def red4 : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.vreg .mm1 0) (.vreg .mm1 2)) (halves (.bin .xor .W64 (.vreg .mm1 1) (.vreg .mm1 3)))

/-- Lane `j` of a 4-wide loop's load: word `j` where bit `63 & YMM2[j]` of `YMM0[j]` is set, else zero. -/
def sel4 (j : Nat) : Sym :=
  .ite (.msb .W64 (.bin .shl .W64 (.ite (.cmp .ult .W64 (.bin .and .W64 (.vreg .mm11 j) (.vreg .mm2 j)) (.lit 64))
    (.bin .shr .W64 (.vreg .mm0 j) (.bin .and .W64 (.vreg .mm11 j) (.vreg .mm2 j))) (.lit 0)) (.lit 63)))
    (.load 0 (8 * j) 8) (.lit 0)

/-- Lane `j` of a 4-wide loop's accumulator after an iteration. -/
def acc4 (j : Nat) : Sym := .bin .xor .W64 (.vreg .mm1 j) (sel4 j)

end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_part u49 := exec b49 setupS
sym_part u51 := exec b51 (gotS "memset")
sym_part u52 := exec b52 rbxS
sym_part u53 := exec b53 rbxS
sym_part u54 := exec b54 frameS
sym_part u55 := exec b55 (gotS "memcpy")
sym_part u56 := exec b56 frameS
sym_part u57 := exec b57 frameS
sym_part u58 := exec b58 (gotS "memset")
sym_part u59 := exec b59 frameS
sym_part u60 := exec b60 frameS
sym_part u82 := exec b82 (gotS "memset")
sym_part u83 := exec b83 frameS
sym_part u105 := exec b105 (gotS "memset")
sym_part u106 := exec b106 frameS

public section

theorem u49_exit : u49.exit = .jump label_48 := by decide +kernel
theorem u49_regs : u49.out.reg .rcx = some (.lit 0) ∧ u49.out.reg .rdx = some (.bin .mul .W64 (.reg .r12) (.lit 8)) ∧ u49.out.reg .rsi = some (.bin .add .W64 (.reg .r12) (.lit 18446744073709551615)) ∧ u49.out.reg .rdi = some (.reg .rbx) ∧ u49.out.reg .rsp = some (.ptr 0 8) ∧ u49.out.reg .r9 = some (.reg .r12) ∧ ∀ r ∈ [.rax, .rbx, .rbp, .r8, .r10, .r11, .r12, .r13, .r14, .r15], u49.out.reg r = some (.reg r) := by decide +kernel
theorem u49_mem : u49.out.mem = [⟨0, 304, 8, (.lit 16)⟩, ⟨0, 296, 8, (.lit 16)⟩, ⟨0, 288, 8, (.lit 16)⟩, ⟨0, 280, 8, (.lit 16)⟩, ⟨0, 336, 8, (.lit 12)⟩, ⟨0, 328, 8, (.lit 12)⟩, ⟨0, 320, 8, (.lit 12)⟩, ⟨0, 312, 8, (.lit 12)⟩, ⟨0, 368, 8, (.lit 8)⟩, ⟨0, 360, 8, (.lit 8)⟩, ⟨0, 352, 8, (.lit 8)⟩, ⟨0, 344, 8, (.lit 8)⟩, ⟨0, 400, 8, (.lit 4)⟩, ⟨0, 392, 8, (.lit 4)⟩, ⟨0, 384, 8, (.lit 4)⟩, ⟨0, 376, 8, (.lit 4)⟩, ⟨0, 432, 8, (.lit 63)⟩, ⟨0, 424, 8, (.lit 63)⟩, ⟨0, 416, 8, (.lit 63)⟩, ⟨0, 408, 8, (.lit 63)⟩, ⟨0, 224, 8, (.reg .rbx)⟩, ⟨0, 232, 8, (.bin .add .W64 (.reg .r12) (.lit 18446744073709551615))⟩, ⟨0, 128, 8, (.reg .r15)⟩, ⟨0, 152, 8, (.bin .add .W64 (.reg .r15) (.lit 8))⟩, ⟨0, 160, 8, (.bin .add .W64 (.reg .r15) (.lit 104))⟩] := by decide +kernel
theorem u51_exit : u51.exit = .call "memset" := by decide +kernel
theorem u51_regs : u51.out.reg .rbx = some (.label "memset") ∧ u51.out.reg .rdx = some (.lit 2048) ∧ u51.out.reg .rsi = some (.lit 0) ∧ u51.out.reg .rdi = some (.reg .r13) ∧ u51.out.reg .rsp = some (.ptr 0 0) ∧ ∀ r ∈ [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], u51.out.reg r = some (.reg r) := by decide +kernel
theorem u51_mem : u51.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem u52_exit : u52.exit = .call "memset" := by decide +kernel
theorem u52_regs : u52.out.reg .rbx = some (.label "memset") ∧ u52.out.reg .rdx = some (.lit 2048) ∧ u52.out.reg .rsi = some (.lit 0) ∧ u52.out.reg .rdi = some (.ptr 0 2496) ∧ u52.out.reg .rsp = some (.ptr 0 0) ∧ ∀ r ∈ [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], u52.out.reg r = some (.reg r) := by decide +kernel
theorem u52_mem : u52.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem u53_exit : u53.exit = .call "memset" := by decide +kernel
theorem u53_regs : u53.out.reg .rbx = some (.label "memset") ∧ u53.out.reg .rdx = some (.lit 2048) ∧ u53.out.reg .rsi = some (.lit 0) ∧ u53.out.reg .rdi = some (.ptr 0 4544) ∧ u53.out.reg .rsp = some (.ptr 0 0) ∧ ∀ r ∈ [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], u53.out.reg r = some (.reg r) := by decide +kernel
theorem u53_mem : u53.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem u54_exit : u54.exit = .fall := by decide +kernel
theorem u54_regs : u54.out.reg .rsi = some (.ptr 0 448) ∧ u54.out.reg .rsp = some (.ptr 0 8) ∧ u54.out.reg .r12 = some (.load 0 176 8) ∧ ∀ r ∈ [.rax, .rbx, .rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15], u54.out.reg r = some (.reg r) := by decide +kernel
theorem u54_mem : u54.out.mem = [] := by decide +kernel
theorem u55_exit : u55.exit = .call "memcpy" := by decide +kernel
theorem u55_regs : u55.out.reg .rbx = some (.bin .add .W64 (.load 0 264 8) (.lit 1)) ∧ u55.out.reg .rdx = some (.lit 6144) ∧ u55.out.reg .rdi = some (.bin .add .W64 (.load 0 96 8) (.bin .shl .W64 (.bin .add .W64 (.load 0 264 8) (.bin .mul .W64 (.load 0 264 8) (.lit 2))) (.lit 11))) ∧ u55.out.reg .rsp = some (.ptr 0 0) ∧ u55.out.reg .r15 = some (.bin .add .W64 (.reg .r12) (.reg .r15)) ∧ ∀ r ∈ [.rax, .rcx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14], u55.out.reg r = some (.reg r) := by decide +kernel
theorem u55_mem : u55.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem u56_exit : u56.exit = .cond (.cmp .eq .W64 (.reg .rbx) (.load 0 8 8)) label_100 := by decide +kernel
theorem u56_regs : u56.out.reg .rbx = some (.load 0 224 8) ∧ u56.out.reg .rcx = some (.reg .rbx) ∧ u56.out.reg .rdx = some (.bin .add .W64 (.reg .r12) (.lit 18446744073709551608)) ∧ u56.out.reg .rsi = some (.bin .sub .W64 (.load 0 256 8) (.lit 1)) ∧ u56.out.reg .rdi = some (.load 0 248 8) ∧ u56.out.reg .rsp = some (.ptr 0 8) ∧ u56.out.reg .r9 = some (.load 0 8 8) ∧ ∀ r ∈ [.rax, .rbp, .r8, .r10, .r11, .r12, .r13, .r14, .r15], u56.out.reg r = some (.reg r) := by decide +kernel
theorem u56_mem : u56.out.mem = [⟨0, 152, 8, (.bin .add .W64 (.reg .r12) (.load 0 152 8))⟩, ⟨0, 160, 8, (.bin .add .W64 (.reg .r12) (.load 0 160 8))⟩] := by decide +kernel
theorem u57_exit : u57.exit = .cond (.cmp .ult .W64 (.reg .rdi) (.bin .sub .W64 (.reg .r9) (.reg .rcx))) label_102 := by decide +kernel
theorem u57_regs : u57.out.reg .rax = some (.bin .sub .W64 (.reg .r9) (.reg .rcx)) ∧ u57.out.reg .rbx = some (.ite (.cmp .ult .W64 (.reg .rsi) (.lit 8)) (.reg .rsi) (.lit 8)) ∧ u57.out.reg .rdx = some (.ite (.cmp .ult .W64 (.reg .rsi) (.lit 16)) (.reg .rsi) (.lit 16)) ∧ u57.out.reg .rdi = some (.bin .sub .W64 (.reg .rdi) (.bin .sub .W64 (.reg .r9) (.reg .rcx))) ∧ u57.out.reg .rsp = some (.ptr 0 8) ∧ u57.out.reg .rbp = some (.ite (.cmp .ult .W64 (.reg .rsi) (.lit 24)) (.reg .rsi) (.lit 24)) ∧ u57.out.reg .r8 = some (.ite (.cmp .ult .W64 (.bin .sub .W64 (.load 0 232 8) (.reg .rcx)) (.lit 16)) (.bin .sub .W64 (.load 0 232 8) (.reg .rcx)) (.lit 16)) ∧ u57.out.reg .r10 = some (.ite (.cmp .ult .W64 (.bin .sub .W64 (.load 0 232 8) (.reg .rcx)) (.lit 8)) (.bin .sub .W64 (.load 0 232 8) (.reg .rcx)) (.lit 8)) ∧ u57.out.reg .r12 = some (.ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.load 0 232 8) (.reg .rcx)) (.lit 24))) (.lit 24) (.bin .sub .W64 (.load 0 232 8) (.reg .rcx))) ∧ ∀ r ∈ [.rcx, .rsi, .r9, .r11, .r13, .r14, .r15], u57.out.reg r = some (.reg r) := by decide +kernel
theorem u57_mem : u57.out.mem = [⟨0, 176, 8, (.reg .rdx)⟩] := by decide +kernel
theorem u58_exit : u58.exit = .call "memset" := by decide +kernel
theorem u58_regs : u58.out.reg .rax = some (.label "memset") ∧ u58.out.reg .rdx = some (.lit 6144) ∧ u58.out.reg .rsi = some (.lit 0) ∧ u58.out.reg .rdi = some (.ptr 0 448) ∧ u58.out.reg .rsp = some (.ptr 0 0) ∧ u58.out.reg .r13 = some (.ptr 0 448) ∧ u58.out.reg .r14 = some (.bin .add .W64 (.reg .rax) (.lit 18446744073709551615)) ∧ ∀ r ∈ [.rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15], u58.out.reg r = some (.reg r) := by decide +kernel
theorem u58_mem : u58.out.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 168, 8, (.reg .rax)⟩, ⟨0, 264, 8, (.reg .rcx)⟩, ⟨0, 256, 8, (.reg .rsi)⟩, ⟨0, 248, 8, (.reg .rdi)⟩, ⟨0, 64, 8, (.reg .rdx)⟩, ⟨0, 40, 8, (.reg .r8)⟩, ⟨0, 24, 8, (.reg .r10)⟩] := by decide +kernel
theorem u59_exit : u59.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)) (.lit 0)) label_44 := by decide +kernel
theorem u59_regs : u59.out.reg .rsp = some (.ptr 0 8) ∧ u59.out.reg .r8 = some (.ite (.cmp .ult .W64 (.reg .r14) (.lit 8)) (.reg .r14) (.lit 8)) ∧ ∀ r ∈ [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15], u59.out.reg r = some (.reg r) := by decide +kernel
theorem u59_mem : u59.out.mem = [] := by decide +kernel
theorem u60_exit : u60.exit = .jump label_52 := by decide +kernel
theorem u60_regs : u60.out.reg .rax = some (.bin .add .W64 (.bin .add .W64 (.reg .r15) (.lit 8)) (.bin .mul .W64 (.bin .and .W64 (.bin .add .W64 (.bin .bzhi .W64 (.bin .add .W64 (.load 0 24 8) (.lit 18446744073709551615)) (.bin .merge .W8 (.load 0 152 8) (.lit 61))) (.lit 1)) (.lit 4611686018427387900)) (.lit 8))) ∧ u60.out.reg .rbx = some (.bin .and .W64 (.bin .add .W64 (.bin .bzhi .W64 (.bin .sub .W64 (.reg .rbx) (.lit 1)) (.bin .merge .W8 (.load 0 152 8) (.lit 61))) (.lit 1)) (.lit 18446744073709551612)) ∧ u60.out.reg .rcx = some (.lit 0) ∧ u60.out.reg .rdx = some (.bin .bzhi .W64 (.bin .add .W64 (.load 0 24 8) (.lit 18446744073709551615)) (.bin .merge .W8 (.load 0 152 8) (.lit 61))) ∧ u60.out.reg .rsi = some (.bin .add .W64 (.load 0 152 8) (.un .trunc .W32 (.bin .mul .W64 (.reg .rbx) (.lit 8)))) ∧ u60.out.reg .rdi = some (.bin .and .W64 (.bin .add .W64 (.bin .bzhi .W64 (.bin .sub .W64 (.reg .rbx) (.lit 1)) (.bin .merge .W8 (.load 0 152 8) (.lit 61))) (.lit 1)) (.lit 18446744073709551600)) ∧ u60.out.reg .rsp = some (.ptr 0 8) ∧ u60.out.reg .rbp = some (.bin .and .W64 (.bin .add .W64 (.bin .shr .W64 (.bin .add .W64 (.lit 18446744073709551608) (.bin .sub .W64 (.bin .shl .W32 (.load 0 64 8) (.lit 3)) (.un .trunc .W32 (.bin .mul .W64 (.reg .rbx) (.lit 8))))) (.lit 3)) (.lit 1)) (.lit 18446744073709551612)) ∧ u60.out.reg .r8 = some (.bin .add .W64 (.lit 8) (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.un .trunc .W32 (.reg .r8)) (.lit 8)))) ∧ u60.out.reg .r9 = some (.lit 0) ∧ u60.out.reg .r10 = some (.bin .add .W64 (.load 0 160 8) (.un .trunc .W32 (.bin .mul .W64 (.reg .rbx) (.lit 8)))) ∧ u60.out.reg .r11 = some (.bin .add .W64 (.load 0 160 8) (.bin .shl .W32 (.load 0 64 8) (.lit 3))) ∧ ∀ r ∈ [.r12, .r13, .r14, .r15], u60.out.reg r = some (.reg r) := by decide +kernel
theorem u60_mem : u60.out.mem = [⟨0, 40, 8, (.bin .bzhi .W64 (.bin .add .W64 (.load 0 24 8) (.lit 18446744073709551615)) (.bin .merge .W8 (.load 0 152 8) (.lit 61)))⟩, ⟨0, 80, 8, (.bin .add .W64 (.bin .add .W64 (.reg .r15) (.lit 8)) (.bin .mul .W64 (.bin .and .W64 (.bin .add .W64 (.bin .bzhi .W64 (.bin .add .W64 (.load 0 24 8) (.lit 18446744073709551615)) (.bin .merge .W8 (.load 0 152 8) (.lit 61))) (.lit 1)) (.lit 4611686018427387900)) (.lit 8)))⟩, ⟨0, 88, 8, (.bin .and .W64 (.bin .add .W64 (.bin .bzhi .W64 (.bin .add .W64 (.load 0 24 8) (.lit 18446744073709551615)) (.bin .merge .W8 (.load 0 152 8) (.lit 61))) (.lit 1)) (.lit 4611686018427387900))⟩, ⟨0, 112, 8, (.bin .add .W64 (.bin .add .W64 (.reg .r15) (.lit 8)) (.bin .mul .W64 (.bin .and .W64 (.bin .add .W64 (.bin .bzhi .W64 (.bin .add .W64 (.load 0 24 8) (.lit 18446744073709551615)) (.bin .merge .W8 (.load 0 152 8) (.lit 61))) (.lit 1)) (.lit 4611686018427387888)) (.lit 8)))⟩, ⟨0, 72, 8, (.bin .and .W64 (.bin .add .W64 (.bin .bzhi .W64 (.bin .add .W64 (.load 0 24 8) (.lit 18446744073709551615)) (.bin .merge .W8 (.load 0 152 8) (.lit 61))) (.lit 1)) (.lit 4611686018427387888))⟩, ⟨0, 144, 8, (.lit 4611686018427387900)⟩, ⟨0, 32, 8, (.bin .add .W64 (.bin .bzhi .W64 (.bin .add .W64 (.load 0 24 8) (.lit 18446744073709551615)) (.bin .merge .W8 (.load 0 152 8) (.lit 61))) (.lit 1))⟩, ⟨0, 216, 8, (.reg .r8)⟩, ⟨0, 56, 8, (.bin .add .W64 (.bin .shr .W64 (.bin .add .W64 (.lit 18446744073709551608) (.bin .sub .W64 (.bin .shl .W64 (.un .trunc .W32 (.reg .r12)) (.lit 3)) (.bin .shl .W32 (.load 0 40 8) (.lit 3)))) (.lit 3)) (.lit 1))⟩, ⟨0, 120, 8, (.bin .add .W64 (.lit 18446744073709551608) (.bin .sub .W64 (.bin .shl .W64 (.un .trunc .W32 (.reg .r12)) (.lit 3)) (.bin .shl .W32 (.load 0 40 8) (.lit 3))))⟩, ⟨0, 24, 8, (.bin .add .W64 (.bin .shr .W64 (.bin .add .W64 (.lit 18446744073709551608) (.bin .sub .W64 (.bin .shl .W32 (.load 0 40 8) (.lit 3)) (.bin .shl .W32 (.load 0 24 8) (.lit 3)))) (.lit 3)) (.lit 1))⟩, ⟨0, 184, 8, (.bin .add .W64 (.lit 18446744073709551608) (.bin .sub .W64 (.bin .shl .W32 (.load 0 40 8) (.lit 3)) (.bin .shl .W32 (.load 0 24 8) (.lit 3))))⟩, ⟨0, 64, 8, (.bin .and .W64 (.bin .add .W64 (.bin .shr .W64 (.bin .add .W64 (.lit 18446744073709551608) (.bin .sub .W64 (.bin .shl .W32 (.load 0 64 8) (.lit 3)) (.un .trunc .W32 (.bin .mul .W64 (.reg .rbx) (.lit 8))))) (.lit 3)) (.lit 1)) (.lit 18446744073709551600))⟩, ⟨0, 240, 8, (.bin .and .W64 (.bin .add .W64 (.bin .shr .W64 (.bin .add .W64 (.lit 18446744073709551608) (.bin .sub .W64 (.bin .shl .W64 (.un .trunc .W32 (.reg .rbp)) (.lit 3)) (.bin .shl .W32 (.load 0 64 8) (.lit 3)))) (.lit 3)) (.lit 1)) (.lit 18446744073709551600))⟩, ⟨0, 272, 8, (.bin .and .W64 (.bin .add .W64 (.bin .shr .W64 (.bin .add .W64 (.lit 18446744073709551608) (.bin .sub .W64 (.bin .shl .W64 (.un .trunc .W32 (.reg .rbp)) (.lit 3)) (.bin .shl .W32 (.load 0 64 8) (.lit 3)))) (.lit 3)) (.lit 1)) (.lit 18446744073709551612))⟩, ⟨0, 104, 8, (.bin .add .W64 (.load 0 152 8) (.bin .shl .W32 (.load 0 64 8) (.lit 3)))⟩] := by decide +kernel
theorem u82_exit : u82.exit = .cond (.cmp .ult .W64 (.load 0 168 8) (.lit 10)) label_45 := by decide +kernel
theorem u82_regs : u82.out.reg .rax = some (.load 0 168 8) ∧ u82.out.reg .rbx = some (.label "memset") ∧ u82.out.reg .rcx = some (.ite (.cmp .ult .W64 (.bin .add .W64 (.load 0 168 8) (.lit 18446744073709551615)) (.lit 16)) (.bin .add .W64 (.load 0 168 8) (.lit 18446744073709551615)) (.lit 16)) ∧ u82.out.reg .rsp = some (.ptr 0 8) ∧ u82.out.reg .r13 = some (.bin .add .W64 (.load 0 168 8) (.lit 18446744073709551615)) ∧ ∀ r ∈ [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15], u82.out.reg r = some (.reg r) := by decide +kernel
theorem u82_mem : u82.out.mem = [] := by decide +kernel
theorem u83_exit : u83.exit = .jump label_69 := by decide +kernel
theorem u83_regs : u83.out.reg .rax = some (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.reg .r15) (.lit 8)) (.bin .mul .W64 (.load 0 216 8) (.lit 8))) (.bin .mul .W64 (.bin .and .W64 (.load 0 24 8) (.load 0 144 8)) (.lit 8))) ∧ u83.out.reg .rbx = some (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.reg .r15) (.lit 8)) (.bin .mul .W64 (.load 0 216 8) (.lit 8))) (.bin .shl .W32 (.bin .sub .W32 (.un .trunc .W32 (.reg .rcx)) (.load 0 216 8)) (.lit 3))) ∧ u83.out.reg .rcx = some (.lit 0) ∧ u83.out.reg .rdx = some (.load 0 24 8) ∧ u83.out.reg .rdi = some (.lit 0) ∧ u83.out.reg .rsp = some (.ptr 0 8) ∧ u83.out.reg .r9 = some (.bin .add .W64 (.bin .add .W64 (.reg .r15) (.lit 8)) (.bin .mul .W64 (.load 0 216 8) (.lit 8))) ∧ u83.out.reg .r14 = some (.bin .and .W64 (.load 0 24 8) (.lit 4611686018427387888)) ∧ ∀ r ∈ [.rsi, .rbp, .r8, .r10, .r11, .r12, .r13, .r15], u83.out.reg r = some (.reg r) := by decide +kernel
theorem u83_mem : u83.out.mem = [⟨0, 32, 8, (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.reg .r15) (.lit 8)) (.bin .mul .W64 (.load 0 216 8) (.lit 8))) (.bin .mul .W64 (.bin .and .W64 (.load 0 24 8) (.load 0 144 8)) (.lit 8)))⟩, ⟨0, 40, 8, (.bin .and .W64 (.load 0 24 8) (.load 0 144 8))⟩, ⟨0, 88, 8, (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.reg .r15) (.lit 8)) (.bin .mul .W64 (.load 0 216 8) (.lit 8))) (.bin .mul .W64 (.bin .and .W64 (.load 0 24 8) (.lit 4611686018427387888)) (.lit 8)))⟩, ⟨0, 72, 8, (.reg .rcx)⟩, ⟨0, 80, 8, (.reg .r13)⟩] := by decide +kernel
theorem u105_exit : u105.exit = .cond (.cmp .ult .W64 (.load 0 168 8) (.lit 18)) label_46 := by decide +kernel
theorem u105_regs : u105.out.reg .rax = some (.lit 24) ∧ u105.out.reg .rbx = some (.label "memset") ∧ u105.out.reg .rcx = some (.load 0 56 8) ∧ u105.out.reg .rsp = some (.ptr 0 8) ∧ u105.out.reg .r13 = some (.ite (.not (.cmp .ult .W64 (.load 0 80 8) (.lit 24))) (.lit 24) (.load 0 80 8)) ∧ ∀ r ∈ [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15], u105.out.reg r = some (.reg r) := by decide +kernel
theorem u105_mem : u105.out.mem = [] := by decide +kernel
theorem u106_exit : u106.exit = .jump label_86 := by decide +kernel
theorem u106_regs : u106.out.reg .rax = some (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.reg .r15) (.lit 8)) (.bin .mul .W64 (.load 0 72 8) (.lit 8))) (.bin .mul .W64 (.bin .and .W64 (.load 0 144 8) (.reg .rcx)) (.lit 8))) ∧ u106.out.reg .rcx = some (.lit 0) ∧ u106.out.reg .rdx = some (.load 0 72 8) ∧ u106.out.reg .rsi = some (.ptr 0 448) ∧ u106.out.reg .rdi = some (.bin .add .W64 (.bin .add .W64 (.reg .r15) (.lit 8)) (.bin .mul .W64 (.load 0 72 8) (.lit 8))) ∧ u106.out.reg .rsp = some (.ptr 0 8) ∧ u106.out.reg .rbp = some (.lit 0) ∧ u106.out.reg .r8 = some (.bin .and .W64 (.reg .rcx) (.lit 4611686018427387888)) ∧ u106.out.reg .r10 = some (.bin .and .W64 (.load 0 144 8) (.reg .rcx)) ∧ u106.out.reg .r12 = some (.load 0 176 8) ∧ u106.out.reg .r13 = some (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.reg .r15) (.lit 8)) (.bin .mul .W64 (.load 0 72 8) (.lit 8))) (.bin .shl .W32 (.bin .sub .W32 (.reg .r13) (.load 0 72 8)) (.lit 3))) ∧ ∀ r ∈ [.rbx, .r9, .r11, .r14, .r15], u106.out.reg r = some (.reg r) := by decide +kernel
theorem u106_mem : u106.out.mem = [⟨0, 40, 8, (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.reg .r15) (.lit 8)) (.bin .mul .W64 (.load 0 72 8) (.lit 8))) (.bin .mul .W64 (.bin .and .W64 (.load 0 144 8) (.reg .rcx)) (.lit 8)))⟩] := by decide +kernel
theorem u60_vregs : u60.out.vreg .mm11 = some [(.load 0 408 8), (.load 0 416 8), (.load 0 424 8), (.load 0 432 8)] ∧
    u60.out.vreg .mm12 = some [(.load 0 376 8), (.load 0 384 8), (.load 0 392 8), (.load 0 400 8)] := by decide +kernel
theorem u83_vregs : u83.out.vreg .mm11 = some [(.load 0 408 8), (.load 0 416 8), (.load 0 424 8), (.load 0 432 8)] ∧
    u83.out.vreg .mm12 = some [(.load 0 376 8), (.load 0 384 8), (.load 0 392 8), (.load 0 400 8)] := by decide +kernel
theorem u106_vregs : u106.out.vreg .mm11 = some [(.load 0 408 8), (.load 0 416 8), (.load 0 424 8), (.load 0 432 8)] ∧
    u106.out.vreg .mm12 = some [(.load 0 376 8), (.load 0 384 8), (.load 0 392 8), (.load 0 400 8)] := by decide +kernel

end

end ProverAsm.Commit.X64.Standard
