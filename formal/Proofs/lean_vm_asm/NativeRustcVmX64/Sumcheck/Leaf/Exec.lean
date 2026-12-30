module

public import NativeRustcVmX64.Transcript.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.Keccak256WordsOfQueryOpenings
public import Bridge.NativeRustcVmX64.Code.Vm.Keccak256WordsOfQueryOpenings.Names
public import Bridge.NativeRustcVmX64.Code.Vm.KeccakF.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Memset.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.Keccak256WordsOfQueryOpenings
public meta import NativeRustcVmX64.Transcript.Frame

/-!
# `keccak256_words::<query_openings's closure>`'s blocks, run by the symbolic executor (x86-64)

Region 0 of a block in the body is the frame: the 336 bytes below the entry's RSP and the return
address (`F = 336`): a callee's return address (offset `0`), the slots (`8(%rsp)` to `72(%rsp)`,
offsets `16` to `80`; the overflow byte at `23`), the 25 lanes (`80(%rsp)`, offsets `88` to
`287`), the pushed registers (RBX at `288` to RBP at `328`) and the return address (`336`). RSP is
at offset `8` in the body, `0` at a call.

- `entryS` at `b0` (the prologue and `memset`; region 1 `memset`'s GOT slot);
- `rowsS` at `b1`, `b2`, `b3`: region 1 the `Rows` (RBP);
- `wordS a`: region 1 the leaf's word a lane block reads, at `a`;
- `outS` at `b170`: region 1 the output (R12);
- `bodyS`, the frame only: the other blocks.

The 17 lanes of a rate block are absorbed by the same few blocks each, in the whole blocks' loop
and in the last block: the tables `chkA`, `rdA`, `jmpA` (and `chkB`, `rdB`, `zeroB`, `jmpB`) list
them, and `_cert` gives each family's run.
-/

namespace NativeRustcVmX64.Sumcheck.Leaf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Keccak256WordsOfQueryOpenings
open NativeRustcVmX64.Transcript

@[expose] public section
/-- The frame's slots. -/
def slots : Slots :=
  [(328, .rbp), (320, .r15), (312, .r14), (304, .r13), (296, .r12), (288, .rbx)]

def entryS : SState :=
  (init [344, 8] [(.rsp, .ptr 0 336)] [] [] [(.gotSlot "memset", 1, 0)]).withKnownBytes
    1 0 8 (.label "memset")
def rowsS : SState := init [344, 40] [(.rsp, .ptr 0 8), (.rbp, .ptr 1 0)]
def bodyS : SState := init [344] [(.rsp, .ptr 0 8)]
def outS : SState := init [344, 32] [(.rsp, .ptr 0 8), (.r12, .ptr 1 0)]

/-- A block's state with region 1 the word at `a`. -/
def wordS (a : Sym) : SState := init [344, 8] [(.rsp, .ptr 0 8)] (aliases := [(a, (1, 0))])

/-- `b169`'s parts: the padding's word and lane, its `xorq`, the rest. -/
def b169a : List Directive := b169.take 13
def b169b : List Directive := (b169.drop 13).take 1
def b169c : List Directive := b169.drop 14
/-- `RSP + R14 + 80`, the padded lane. -/
def l169 : Sym := .bin .add .W64 (.bin .add .W64 (.reg .rsp) (.reg .r14)) (.lit 80)
/-- A block's state with region 0 the lane at `a`, no frame. -/
def laneS (a : Sym) : SState := init [8] [] (aliases := [(a, (0, 0))])

/-- What a block keeps: the frame, and the registers outside `rs`; no write. -/
def RegsOk (S0 S : SState) (rs : List Reg64) : Prop :=
  MidOk 336 8 slots S = true ∧ S.mem = [] ∧
    ∀ r ∈ allRegs, rs.contains r = false → S.reg r = S0.reg r

instance (S0 S : SState) (rs : List Reg64) : Decidable (RegsOk S0 S rs) := by
  unfold RegsOk; infer_instance

/-- What a lane block keeps: the registers outside `rs`. -/
def KeepOk (S0 S : SState) (rs : List Reg64) : Prop :=
  ∀ r ∈ allRegs, rs.contains r = false → S.reg r = S0.reg r

instance (S0 S : SState) (rs : List Reg64) : Decidable (KeepOk S0 S rs) := by
  unfold KeepOk; infer_instance

/-- A lane block: the frame's slots kept, the writes `wr`, the registers outside `rs` kept. -/
def LaneOk (S0 S : SState) (wr : List Write) (rs : List Reg64) : Prop :=
  MidOk 336 8 slots S = true ∧ S.mem = wr ∧ KeepOk S0 S rs

instance (S0 S : SState) (wr : List Write) (rs : List Reg64) : Decidable (LaneOk S0 S wr rs) := by
  unfold LaneOk; infer_instance

/-! ## The blocks' values -/

/-- The whole blocks' count, from the frame's slot. -/
def nbS : Sym := .load 0 32 8
/-- `nb / 136`, as rustc divides a 32-bit count: `q136`. -/
def q136 : Sym := .bin .shr .W64 (.bin .mul .W64 (.lit 4042322161) (.un .trunc .W32 (.reg .r14)))
  (.lit 39)
/-- The bytes past the whole blocks. -/
def tailS : Sym := .bin .sub .W32 (.reg .r14) (.un .trunc .W32 (.bin .add .W64
  (.bin .shl .W32 q136 (.lit 7)) (.bin .mul .W64 (.un .trunc .W32 q136) (.lit 8))))
/-- The padding's shift. -/
def rcxP : Sym := .un .trunc .W32 (.bin .mul .W64 tailS (.lit 8))
/-- The padding's word. -/
def raxP : Sym := .bin .shl .W64 (.lit 1) rcxP
/-- The padded lane's offset. -/
def r14P : Sym := .bin .and .W32 tailS (.lit 248)
/-- The whole blocks' count, `blocks / 136` of a 16-bit count. -/
def nbP : Sym := .bin .shr .W32 (.bin .mul .W32 (.un (.zext .W16) .W32 (.reg .r14)) (.lit 61681))
  (.lit 23)

/-- `k · 8 W`, as `b2` computes it. -/
def kr2 : Sym := .bin .mul .W64 (.reg .r13) (.bin .shl .W64 (.reg .rcx) (.lit 3))
/-- `8 W`, as `b2` computes it. -/
def row2 : Sym := .bin .shl .W64 (.reg .rcx) (.lit 3)
/-- `b2`'s `mulq` leaves in RDX the product's high half, its low byte the overflow. -/
def rdx2 : Sym := .bin .merge .W8 (.bin .mulhi .W64 (.reg .r13) row2)
  (.ite (.cmp .mulC .W64 (.reg .r13) row2) (.lit 1) (.lit 0))

/-- `8 W`, as `b3` computes it. -/
def row3 : Sym := .bin .mul .W64 (.reg .rcx) (.lit 8)
/-- `k · 8 W`, as `b3` computes it. -/
def kr3 : Sym := .bin .mul .W64 (.reg .r13) row3
/-- `b3`'s overflow byte. -/
def ovf3 : Sym := .bin .merge .W8 (.bin .mulhi .W64 (.reg .r13) row3)
  (.ite (.cmp .mulC .W64 (.reg .r13) row3) (.lit 1) (.lit 0))
/-- `k · 8 W` with `setb`'s borrow. -/
def br3 : Sym := .bin .merge .W8 kr3 (.ite (.cmp .ult .W64 (.reg .rsi) kr3) (.lit 1) (.lit 0))
/-- `b3`'s flag: a borrow or an overflow. -/
def al3 : Sym := .bin .merge .W8 br3 (.bin .or .W8 br3 ovf3)
/-- The leaf's end. -/
def stop3 : Sym := .bin .sub .W64 (.reg .rsi) kr3
/-- The leaf's start. -/
def start3 : Sym := .bin .sub .W64 stop3 row3

/-- `136 nb`, the whole blocks' bytes, as `b13` computes it. -/
def nb13 : Sym := .bin .add .W64 (.bin .shl .W32 (.un .trunc .W32 nbS) (.lit 7))
  (.bin .mul .W64 nbS (.lit 8))
/-- `b13`'s leaf start, plus `128`. -/
def r13b : Sym := .bin .add .W64 (.lit 128) (.bin .add .W64 (.bin .add .W64 (.load 0 24 8)
  (.bin .mul .W64 (.bin .mul .W64 (.un .not .W64 (.reg .r13)) (.reg .rcx)) (.lit 8)))
  (.reg .rbp))

/-- `b98`'s test: a borrow or an overflow. -/
def flag98 : SBool := .not (.cmp .eq .W8 (.bin .or .W8
  (.bin .merge .W8 (.reg .rax) (.ite (.cmp .ult .W64 (.reg .rsi) (.reg .rax)) (.lit 1) (.lit 0)))
  (.reg .rdx)) (.lit 0))

/-- `x ≤ y`, as `jbe` after `cmp x, y` tests it. -/
def leC (x y : Sym) : SBool := .or (.cmp .ult .W64 x y) (.cmp .eq .W64 x y)

/-- `x < y`, as `jb` tests it. -/
def ltC (x y : Sym) : SBool := .cmp .ult .W64 x y

/-! ## The lanes' blocks -/

/-- A block and its position. -/
structure Blk where
  code : List Directive
  pos : Nat

/-- Whole blocks, lane `j + 1`'s offset test. -/
def chkA (j : Fin 16) : Blk :=
  (#[
    ⟨b24, b24Offset⟩,
    ⟨b28, b28Offset⟩,
    ⟨b32, b32Offset⟩,
    ⟨b36, b36Offset⟩,
    ⟨b40, b40Offset⟩,
    ⟨b44, b44Offset⟩,
    ⟨b49, b49Offset⟩,
    ⟨b54, b54Offset⟩,
    ⟨b59, b59Offset⟩,
    ⟨b64, b64Offset⟩,
    ⟨b69, b69Offset⟩,
    ⟨b74, b74Offset⟩,
    ⟨b79, b79Offset⟩,
    ⟨b84, b84Offset⟩,
    ⟨b89, b89Offset⟩,
    ⟨b94, b94Offset⟩
  ] : Array Blk)[j.val]'(by simp)

/-- Whole blocks, lane `j`'s read and XOR. -/
def rdA (j : Fin 16) : Blk :=
  (#[
    ⟨b20, b20Offset⟩,
    ⟨b25, b25Offset⟩,
    ⟨b29, b29Offset⟩,
    ⟨b33, b33Offset⟩,
    ⟨b37, b37Offset⟩,
    ⟨b41, b41Offset⟩,
    ⟨b45, b45Offset⟩,
    ⟨b50, b50Offset⟩,
    ⟨b55, b55Offset⟩,
    ⟨b60, b60Offset⟩,
    ⟨b65, b65Offset⟩,
    ⟨b70, b70Offset⟩,
    ⟨b75, b75Offset⟩,
    ⟨b80, b80Offset⟩,
    ⟨b85, b85Offset⟩,
    ⟨b90, b90Offset⟩
  ] : Array Blk)[j.val]'(by simp)

/-- Whole blocks, the jump after lane `j + 1`. -/
def jmpA (j : Fin 15) : Blk :=
  (#[
    ⟨b26, b26Offset⟩,
    ⟨b30, b30Offset⟩,
    ⟨b34, b34Offset⟩,
    ⟨b38, b38Offset⟩,
    ⟨b42, b42Offset⟩,
    ⟨b46, b46Offset⟩,
    ⟨b51, b51Offset⟩,
    ⟨b56, b56Offset⟩,
    ⟨b61, b61Offset⟩,
    ⟨b66, b66Offset⟩,
    ⟨b71, b71Offset⟩,
    ⟨b76, b76Offset⟩,
    ⟨b81, b81Offset⟩,
    ⟨b86, b86Offset⟩,
    ⟨b91, b91Offset⟩
  ] : Array Blk)[j.val]'(by simp)

/-- Last block, lane `j + 1`'s offset test. -/
def chkB (j : Fin 16) : Blk :=
  (#[
    ⟨b105, b105Offset⟩,
    ⟨b109, b109Offset⟩,
    ⟨b113, b113Offset⟩,
    ⟨b117, b117Offset⟩,
    ⟨b121, b121Offset⟩,
    ⟨b125, b125Offset⟩,
    ⟨b129, b129Offset⟩,
    ⟨b133, b133Offset⟩,
    ⟨b137, b137Offset⟩,
    ⟨b141, b141Offset⟩,
    ⟨b145, b145Offset⟩,
    ⟨b149, b149Offset⟩,
    ⟨b153, b153Offset⟩,
    ⟨b157, b157Offset⟩,
    ⟨b161, b161Offset⟩,
    ⟨b165, b165Offset⟩
  ] : Array Blk)[j.val]'(by simp)

/-- Last block, lane `j`'s read and XOR. -/
def rdB (j : Fin 16) : Blk :=
  (#[
    ⟨b102, b102Offset⟩,
    ⟨b106, b106Offset⟩,
    ⟨b110, b110Offset⟩,
    ⟨b114, b114Offset⟩,
    ⟨b118, b118Offset⟩,
    ⟨b122, b122Offset⟩,
    ⟨b126, b126Offset⟩,
    ⟨b130, b130Offset⟩,
    ⟨b134, b134Offset⟩,
    ⟨b138, b138Offset⟩,
    ⟨b142, b142Offset⟩,
    ⟨b146, b146Offset⟩,
    ⟨b150, b150Offset⟩,
    ⟨b154, b154Offset⟩,
    ⟨b158, b158Offset⟩,
    ⟨b162, b162Offset⟩
  ] : Array Blk)[j.val]'(by simp)

/-- Last block, lane `j` past the leaf. -/
def zeroB (j : Fin 16) : Blk :=
  (#[
    ⟨b104, b104Offset⟩,
    ⟨b108, b108Offset⟩,
    ⟨b112, b112Offset⟩,
    ⟨b116, b116Offset⟩,
    ⟨b120, b120Offset⟩,
    ⟨b124, b124Offset⟩,
    ⟨b128, b128Offset⟩,
    ⟨b132, b132Offset⟩,
    ⟨b136, b136Offset⟩,
    ⟨b140, b140Offset⟩,
    ⟨b144, b144Offset⟩,
    ⟨b148, b148Offset⟩,
    ⟨b152, b152Offset⟩,
    ⟨b156, b156Offset⟩,
    ⟨b160, b160Offset⟩,
    ⟨b164, b164Offset⟩
  ] : Array Blk)[j.val]'(by simp)

/-- Last block, the jump after lane `j + 1`. -/
def jmpB (j : Fin 15) : Blk :=
  (#[
    ⟨b107, b107Offset⟩,
    ⟨b111, b111Offset⟩,
    ⟨b115, b115Offset⟩,
    ⟨b119, b119Offset⟩,
    ⟨b123, b123Offset⟩,
    ⟨b127, b127Offset⟩,
    ⟨b131, b131Offset⟩,
    ⟨b135, b135Offset⟩,
    ⟨b139, b139Offset⟩,
    ⟨b143, b143Offset⟩,
    ⟨b147, b147Offset⟩,
    ⟨b151, b151Offset⟩,
    ⟨b155, b155Offset⟩,
    ⟨b159, b159Offset⟩,
    ⟨b163, b163Offset⟩
  ] : Array Blk)[j.val]'(by simp)

/-- Whole blocks, the label of lane `j` past the leaf. -/
def zLblA (j : Fin 17) : Label :=
  (#[
    label_16,
    label_20,
    label_24,
    label_28,
    label_32,
    label_36,
    label_40,
    label_44,
    label_48,
    label_52,
    label_56,
    label_60,
    label_64,
    label_68,
    label_72,
    label_77,
    label_11
  ] : Array Label)[j.val]'(by simp)

/-- Whole blocks, the label of lane `j + 1`'s offset test. -/
def aLblA (j : Fin 16) : Label :=
  (#[
    label_17,
    label_21,
    label_25,
    label_29,
    label_33,
    label_37,
    label_41,
    label_45,
    label_49,
    label_53,
    label_57,
    label_61,
    label_65,
    label_69,
    label_73,
    label_78
  ] : Array Label)[j.val]'(by simp)

/-- Last block, the label of lane `j` past the leaf. -/
def zLblB (j : Fin 17) : Label :=
  (#[
    label_88,
    label_92,
    label_96,
    label_100,
    label_104,
    label_108,
    label_112,
    label_116,
    label_120,
    label_124,
    label_128,
    label_132,
    label_136,
    label_140,
    label_144,
    label_148,
    label_153
  ] : Array Label)[j.val]'(by simp)

/-- Last block, the label of lane `j + 1`'s offset test. -/
def aLblB (j : Fin 16) : Label :=
  (#[
    label_89,
    label_93,
    label_97,
    label_101,
    label_105,
    label_109,
    label_113,
    label_117,
    label_121,
    label_125,
    label_129,
    label_133,
    label_137,
    label_141,
    label_145,
    label_149
  ] : Array Label)[j.val]'(by simp)


/-- Lane `j`'s word in a whole block: `-128 + 8 j (%r13,%r14)`, `(%r13,%r14)` for lane `16`. -/
def srcA (j : Nat) : Sym :=
  .bin .add .W64 (.bin .add .W64 (.reg .r13) (.reg .r14)) (.lit (18446744073709551488 + 8 * j))
/-- Lane `16`'s word in a whole block. -/
def srcA16 : Sym := .bin .add .W64 (.reg .r13) (.reg .r14)
/-- A lane's word in the last block: `(%rbp,%rcx)`. -/
def srcB : Sym := .bin .add .W64 (.reg .rbp) (.reg .rcx)
/-- Lane `16`'s word in the last block: `(%rbp,%rax)`. -/
def srcB16 : Sym := .bin .add .W64 (.reg .rbp) (.reg .rax)

/-- The XOR of the word read into lane `j`. -/
def xorW (j : Nat) : Write := ⟨0, 88 + 8 * j, 8, .bin .xor .W64 (.load 0 (88 + 8 * j) 8) (.load 1 0 8)⟩

/-- The next word's index in a whole block: `-(15 - j)(%r12)`. -/
def nextA (j : Nat) : Sym :=
  if j < 15 then .bin .add .W64 (.reg .r12) (.lit (18446744073709551601 + j)) else .reg .r12
/-- The next word's index in the last block: `j + 1 (%rax)`. -/
def nextB (j : Nat) : Sym :=
  if j < 15 then .bin .add .W64 (.reg .rax) (.lit (j + 1))
  else .bin .add .W64 (.lit 16) (.reg .rax)

/-- A whole block's read of lane `j`: lane `0` jumps on to lane `1` while its word is in the leaf,
the others leave the loop's line past the leaf. -/
def rdAExit (j : Fin 16) : Exit :=
  if j.val = 0 then .cond (ltC (nextA 0) (.reg .r15)) (aLblA 0)
  else .cond (.not (ltC (nextA j) (.reg .r15))) (zLblA j.succ)
/-- The last block's read of lane `j`. -/
def rdBExit (j : Fin 16) : Exit :=
  if j.val = 0 then .cond (ltC (nextB 0) (.reg .r15)) (aLblB 0)
  else .cond (.not (ltC (nextB j) (.reg .r15))) (zLblB j.succ)

/-- The registers the last block's lane `j` changes. -/
def regsB (j : Nat) : List Reg64 := if j < 15 then [.rcx] else [.rax, .rcx]

/-- Lane `j + 1`'s offset in the last block: `8 · RCX` (`8 · RAX` for lane `16`). -/
def chkReg (j : Nat) : Reg64 := if j < 15 then .rcx else .rax

end

/-- A block's exit gives its run. -/
public theorem exit_of {b : List Directive} {S : SState} {x : Exit}
    (h : (exec b S).map Prod.snd = some x) : exec b S = some (after b S, x) := by
  unfold after
  rcases he : exec b S with _ | ⟨S', x'⟩ <;> rw [he] at h
  · cases h
  · cases h; rfl

public section

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 rowsS
sym_block run_b2 := exec b2 rowsS
sym_block run_b3 := exec b3 rowsS
sym_block run_b8 := exec b8 bodyS
sym_block run_b13 := exec b13 bodyS
sym_block run_b16 := exec b16 bodyS
sym_block run_b17 := exec b17 bodyS
sym_block run_b18 := exec b18 bodyS
sym_block run_b19 := exec b19 bodyS
sym_block run_b94 := exec b94 bodyS
sym_block run_b95 := exec b95 (wordS srcA16)
sym_block run_b96 := exec b96 bodyS
sym_block run_b97 := exec b97 bodyS
sym_block run_b98 := exec b98 bodyS
sym_block run_b99 := exec b99 bodyS
sym_block run_b100 := exec b100 bodyS
sym_block run_b101 := exec b101 bodyS
sym_block run_b103 := exec b103 bodyS
sym_block run_b104 := exec b104 bodyS
sym_block run_b165 := exec b165 bodyS
sym_block run_b166 := exec b166 (wordS srcB16)
sym_block run_b167 := exec b167 bodyS
sym_block run_b168 := exec b168 bodyS
sym_block run_b170 := exec b170 outS
sym_block run_b169a := exec b169a bodyS
sym_block run_b169b := exec b169b (laneS l169)
sym_block run_b169c := exec b169c bodyS

/-! ## The entry and the set up -/

theorem exit_b0 : exec b0 entryS = some (after b0 entryS, .call NativeRustcVmX64.Vm.Memset.entryLabel) :=
  run_b0.trans (by rw [after_eq run_b0])
theorem ok_b0 : ProOk 336 0 slots (after b0 entryS) = true ∧
    KeepOk entryS (after b0 entryS) [.rdx, .rsi, .rdi, .rsp, .rbp, .r12, .r13, .r14, .r15] ∧
    (after b0 entryS).reg .rdi = some (.ptr 0 88) ∧
    (after b0 entryS).reg .rdx = some (.lit 200) ∧
    (after b0 entryS).reg .rsi = some (.lit 0) ∧
    (after b0 entryS).reg .rbp = some (.reg .rcx) ∧
    (after b0 entryS).reg .r12 = some (.reg .rdi) ∧
    (after b0 entryS).reg .r13 = some (.reg .r8) ∧
    (after b0 entryS).reg .r14 = some (.reg .rdx) ∧
    (after b0 entryS).reg .r15 = some (.reg .rsi) ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ 288 ≤ w.off)) := by
  decide +kernel

theorem exit_b1 : exec b1 rowsS = some (after b1 rowsS, .cond (.and (.not (.cmp .ult .W64 (.reg .r14) (.lit 135)))
      (.not (.cmp .eq .W64 (.reg .r14) (.lit 135)))) label_2) :=
  run_b1.trans (by rw [after_eq run_b1])
theorem ok_b1 : MidOk 336 8 slots (after b1 rowsS) = true ∧
    (after b1 rowsS).mem = [⟨0, 32, 8, nbP⟩] ∧
    KeepOk rowsS (after b1 rowsS) [.rax, .rcx, .rsi] ∧
    (after b1 rowsS).reg .rcx = some (.load 1 32 8) ∧
    (after b1 rowsS).reg .rsi = some (.load 1 8 8) := by
  decide +kernel

theorem exit_b2 : exec b2 rowsS = some (after b2 rowsS, .jump label_83) :=
  run_b2.trans (by rw [after_eq run_b2])
theorem ok_b2 : MidOk 336 8 slots (after b2 rowsS) = true ∧
    (after b2 rowsS).mem = [⟨0, 72, 8, .bin .sub .W64 (.reg .rsi) kr2⟩] ∧
    KeepOk rowsS (after b2 rowsS) [.rax, .rbx, .rcx, .rdx, .rdi, .rbp] ∧
    (after b2 rowsS).reg .rax = some kr2 ∧
    (after b2 rowsS).reg .rbx = some row2 ∧
    (after b2 rowsS).reg .rdx = some rdx2 ∧
    (after b2 rowsS).reg .rdi = some (.bin .sub .W64 (.bin .sub .W64 (.reg .rsi) kr2) row2) ∧
    (after b2 rowsS).reg .rbp = some (.load 1 0 8) := by
  decide +kernel

theorem exit_b3 : exec b3 rowsS = some (after b3 rowsS, .cond (.not (.cmp .eq .W8 al3 (.lit 1))) label_6) :=
  run_b3.trans (by rw [after_eq run_b3]; rfl)
theorem ok_b3 : MidOk 336 8 slots (after b3 rowsS) = true ∧
    (after b3 rowsS).mem = [⟨0, 72, 8, stop3⟩, ⟨0, 48, 8, start3⟩, ⟨0, 23, 1, .un .trunc .W8 ovf3⟩, ⟨0, 56, 8, kr3⟩,
      ⟨0, 24, 8, .reg .rsi⟩] ∧
    KeepOk rowsS (after b3 rowsS) [.rax, .rbx, .rdx, .rsi, .rbp] ∧
    (after b3 rowsS).reg .rbx = some row3 ∧
    (after b3 rowsS).reg .rsi = some stop3 ∧
    (after b3 rowsS).reg .rbp = some (.load 1 0 8) := by
  decide +kernel

theorem exit_b8 : exec b8 bodyS = some (after b8 bodyS, .cond (.not (ltC (.reg .rsi) (.reg .rbx))) label_10) :=
  run_b8.trans (by rw [after_eq run_b8]; rfl)
theorem ok_b8 : MidOk 336 8 slots (after b8 bodyS) = true ∧
    (after b8 bodyS).mem = [⟨0, 64, 8, .reg .r14⟩] ∧
    KeepOk bodyS (after b8 bodyS) [] := by
  decide +kernel

theorem exit_b13 : exec b13 bodyS = some (after b13 bodyS, .jump label_13) :=
  run_b13.trans (by rw [after_eq run_b13])
theorem ok_b13 : MidOk 336 8 slots (after b13 bodyS) = true ∧
    (after b13 bodyS).mem = [⟨0, 80, 8, .reg .rbp⟩, ⟨0, 40, 8, .reg .r12⟩] ∧
    KeepOk bodyS (after b13 bodyS) [.rax, .rcx, .rbp, .r12, .r13, .r14] ∧
    (after b13 bodyS).reg .rbp = some nb13 ∧
    (after b13 bodyS).reg .r12 = some (.lit 16) ∧
    (after b13 bodyS).reg .r13 = some r13b ∧
    (after b13 bodyS).reg .r14 = some (.lit 0) := by
  decide +kernel

/-! ## The whole blocks' loop -/

theorem exit_b16 : exec b16 bodyS = some (after b16 bodyS, .call NativeRustcVmX64.Vm.KeccakF.entryLabel) :=
  run_b16.trans (by rw [after_eq run_b16])
theorem ok_b16 : MidOk 336 0 slots (after b16 bodyS) = true ∧
    (after b16 bodyS).mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 216, 8, .bin .xor .W64 (.load 0 216 8) (.reg .rax)⟩] ∧
    KeepOk bodyS (after b16 bodyS) [.rdi, .rsp] ∧
    (after b16 bodyS).reg .rdi = some (.ptr 0 88) := by
  decide +kernel

theorem exit_b17 : exec b17 bodyS = some (after b17 bodyS, .cond (.cmp .eq .W64 (.reg .rbp) (.bin .add .W64 (.lit 136) (.reg .r14))) label_81) :=
  run_b17.trans (by rw [after_eq run_b17])
theorem ok_b17 : RegsOk bodyS (after b17 bodyS) [.r12, .r14] ∧
    (after b17 bodyS).reg .r12 = some (.bin .add .W64 (.lit 17) (.reg .r12)) ∧
    (after b17 bodyS).reg .r14 = some (.bin .add .W64 (.lit 136) (.reg .r14)) := by
  decide +kernel

theorem exit_b18 : exec b18 bodyS = some (after b18 bodyS, .cond (.not (ltC (.bin .add .W64 (.reg .r12) (.lit 18446744073709551600)) (.reg .r15))) label_16) :=
  run_b18.trans (by rw [after_eq run_b18]; rfl)
theorem ok_b18 : RegsOk bodyS (after b18 bodyS) [.rax] := by
  decide +kernel

theorem exit_b19 : exec b19 bodyS = some (after b19 bodyS, .cond (leC (.reg .rbx) (.reg .r14)) label_16) :=
  run_b19.trans (by rw [after_eq run_b19]; rfl)
theorem ok_b19 : RegsOk bodyS (after b19 bodyS) [] := by
  decide +kernel

theorem exit_b94 : exec b94 bodyS = some (after b94 bodyS, .cond (leC (.reg .rbx) (.bin .add .W64 (.reg .r14) (.lit 128))) label_11) :=
  run_b94.trans (by rw [after_eq run_b94]; rfl)
theorem ok_b94 : RegsOk bodyS (after b94 bodyS) [.rax] := by
  decide +kernel

theorem exit_b95 : exec b95 (wordS srcA16) = some (after b95 (wordS srcA16), .jump label_12) :=
  run_b95.trans (by rw [after_eq run_b95])
theorem ok_b95 : LaneOk (wordS srcA16) (after b95 (wordS srcA16)) [] [.rax] ∧
    (after b95 (wordS srcA16)).reg .rax = some (.load 1 0 8) := by
  decide +kernel

theorem exit_b96 : exec b96 bodyS = some (after b96 bodyS, .fall) :=
  run_b96.trans (by rw [after_eq run_b96])
theorem ok_b96 : RegsOk bodyS (after b96 bodyS) [.rbp, .r12, .r14] ∧
    (after b96 bodyS).reg .rbp = some (.load 0 80 8) ∧
    (after b96 bodyS).reg .r12 = some (.load 0 40 8) ∧
    (after b96 bodyS).reg .r14 = some (.load 0 64 8) := by
  decide +kernel

theorem exit_b97 : exec b97 bodyS = some (after b97 bodyS, .fall) :=
  run_b97.trans (by rw [after_eq run_b97])
theorem ok_b97 : RegsOk bodyS (after b97 bodyS) [.rax, .rdx, .rsi, .rdi] ∧
    (after b97 bodyS).reg .rax = some (.load 0 56 8) ∧
    (after b97 bodyS).reg .rdx = some (.un (.zext .W8) .W32 (.load 0 23 1)) ∧
    (after b97 bodyS).reg .rsi = some (.load 0 24 8) ∧
    (after b97 bodyS).reg .rdi = some (.load 0 48 8) := by
  decide +kernel

/-! ## The last block, the padding, the output -/

theorem exit_b98 : exec b98 bodyS = some (after b98 bodyS, .cond flag98 label_155) :=
  run_b98.trans (by rw [after_eq run_b98]; rfl)
theorem ok_b98 : RegsOk bodyS (after b98 bodyS) [.rax, .rdx] ∧
    (after b98 bodyS).reg .rdx = some (.load 0 32 8) := by
  decide +kernel

theorem exit_b99 : exec b99 bodyS = some (after b99 bodyS, .cond (ltC (.load 0 72 8) (.reg .rbx)) label_155) :=
  run_b99.trans (by rw [after_eq run_b99]; rfl)
theorem ok_b99 : RegsOk bodyS (after b99 bodyS) [] := by
  decide +kernel

theorem exit_b100 : exec b100 bodyS = some (after b100 bodyS, .cond (.not (ltC (.bin .add .W64 (.reg .rdx)
      (.bin .shl .W32 (.un .trunc .W32 (.reg .rdx)) (.lit 4))) (.reg .r15))) label_88) :=
  run_b100.trans (by rw [after_eq run_b100]; rfl)
theorem ok_b100 : RegsOk bodyS (after b100 bodyS) [.rax, .rbp] ∧
    (after b100 bodyS).reg .rax = some (.bin .add .W64 (.reg .rdx) (.bin .shl .W32 (.un .trunc .W32 (.reg .rdx)) (.lit 4))) ∧
    (after b100 bodyS).reg .rbp = some (.bin .add .W64 (.reg .rdi) (.reg .rbp)) := by
  decide +kernel

theorem exit_b101 : exec b101 bodyS = some (after b101 bodyS, .cond (leC (.reg .rbx) (.bin .add .W64 (.bin .shl .W32 (.un .trunc .W32 (.reg .rdx)) (.lit 7))
      (.bin .mul .W64 (.reg .rdx) (.lit 8)))) label_88) :=
  run_b101.trans (by rw [after_eq run_b101]; rfl)
theorem ok_b101 : RegsOk bodyS (after b101 bodyS) [.rcx] ∧
    (after b101 bodyS).reg .rcx = some (.bin .add .W64 (.bin .shl .W32 (.un .trunc .W32 (.reg .rdx)) (.lit 7))
      (.bin .mul .W64 (.reg .rdx) (.lit 8))) := by
  decide +kernel

theorem exit_b103 : exec b103 bodyS = some (after b103 bodyS, .jump label_92) :=
  run_b103.trans (by rw [after_eq run_b103])
theorem ok_b103 : RegsOk bodyS (after b103 bodyS) [] := by
  decide +kernel

theorem exit_b165 : exec b165 bodyS = some (after b165 bodyS, .cond (leC (.reg .rbx) (.bin .shl .W32 (.reg .rax) (.lit 3))) label_153) :=
  run_b165.trans (by rw [after_eq run_b165]; rfl)
theorem ok_b165 : RegsOk bodyS (after b165 bodyS) [.rax] ∧
    (after b165 bodyS).reg .rax = some (.bin .shl .W32 (.reg .rax) (.lit 3)) := by
  decide +kernel

theorem exit_b166 : exec b166 (wordS srcB16) = some (after b166 (wordS srcB16), .jump label_154) :=
  run_b166.trans (by rw [after_eq run_b166])
theorem ok_b166 : LaneOk (wordS srcB16) (after b166 (wordS srcB16)) [] [.rax] ∧
    (after b166 (wordS srcB16)).reg .rax = some (.load 1 0 8) := by
  decide +kernel

theorem exit_b167 : exec b167 bodyS = some (after b167 bodyS, .fall) :=
  run_b167.trans (by rw [after_eq run_b167])
theorem ok_b167 : RegsOk bodyS (after b167 bodyS) [.rax] ∧
    (after b167 bodyS).reg .rax = some (.lit 0) := by
  decide +kernel

theorem exit_b104 : exec b104 bodyS = some (after b104 bodyS, .cond (.not (ltC (nextB 0) (.reg .r15))) label_92) :=
  run_b104.trans (by rw [after_eq run_b104]; rfl)
theorem ok_b104 : LaneOk bodyS (after b104 bodyS) [⟨0, 88, 8, .load 0 88 8⟩] [.rcx] ∧
    (after b104 bodyS).reg .rcx = some (nextB 0) := by
  decide +kernel

theorem exit_b168 : exec b168 bodyS = some (after b168 bodyS, .fall) :=
  run_b168.trans (by rw [after_eq run_b168])
theorem ok_b168 : LaneOk bodyS (after b168 bodyS)
    [⟨0, 216, 8, .bin .xor .W64 (.load 0 216 8) (.reg .rax)⟩] [] := by
  decide +kernel

theorem exit_b169a : exec b169a bodyS = some (after b169a bodyS, .fall) :=
  run_b169a.trans (by rw [after_eq run_b169a])
theorem ok_b169a : RegsOk bodyS (after b169a bodyS) [.rax, .rcx, .r14] ∧
    (after b169a bodyS).reg .rax = some raxP ∧
    (after b169a bodyS).reg .r14 = some r14P := by
  decide +kernel

theorem exit_b169b : exec b169b (laneS l169) = some (after b169b (laneS l169), .fall) :=
  run_b169b.trans (by rw [after_eq run_b169b])
theorem ok_b169b : KeepOk (laneS l169) (after b169b (laneS l169)) [] ∧
    (after b169b (laneS l169)).mem = [⟨0, 0, 8, .bin .xor .W64 (.load 0 0 8) (.reg .rax)⟩] := by
  decide +kernel

theorem exit_b169c : exec b169c bodyS = some (after b169c bodyS, .call NativeRustcVmX64.Vm.KeccakF.entryLabel) :=
  run_b169c.trans (by rw [after_eq run_b169c])
theorem ok_b169c : MidOk 336 0 slots (after b169c bodyS) = true ∧
    (after b169c bodyS).mem = [⟨0, 0, 8, .retAddr⟩,
      ⟨0, 223, 1, .bin .xor .W8 (.load 0 223 1) (.lit 18446744073709551488)⟩] ∧
    KeepOk bodyS (after b169c bodyS) [.rdi, .rsp] ∧
    (after b169c bodyS).reg .rdi = some (.ptr 0 88) := by
  decide +kernel

theorem exit_b170 : exec b170 outS = some (after b170 outS, .ret (.load 0 336 8)) :=
  run_b170.trans (by rw [after_eq run_b170])
theorem ok_b170 : EpiOk 336 slots (after b170 outS) = true ∧
    (after b170 outS).mem = [⟨1, 24, 8, .load 0 112 8⟩, ⟨1, 16, 8, .load 0 104 8⟩,
      ⟨1, 8, 8, .load 0 96 8⟩, ⟨1, 0, 8, .load 0 88 8⟩] := by
  decide +kernel

/-! ## The lanes' certificates -/

theorem chkA_cert (j : Fin 16) :
    exec (chkA j).code bodyS = some (after (chkA j).code bodyS,
      .cond (leC (.reg .rbx) (.bin .add .W64 (.reg .r14) (.lit (8 * (j.val + 1))))) (zLblA j.succ)) ∧
    RegsOk bodyS (after (chkA j).code bodyS) [.rax] := by
  refine ⟨exit_of ?_, ?_⟩ <;> revert j <;> decide +kernel

theorem rdA_cert (j : Fin 16) :
    exec (rdA j).code (wordS (srcA j)) = some (after (rdA j).code (wordS (srcA j)), rdAExit j) ∧
    LaneOk (wordS (srcA j)) (after (rdA j).code (wordS (srcA j))) [xorW j] [.rax] := by
  refine ⟨exit_of ?_, ?_⟩ <;> revert j <;> decide +kernel

theorem jmpA_cert (j : Fin 15) :
    exec (jmpA j).code bodyS = some (after (jmpA j).code bodyS, .jump (aLblA j.succ)) ∧
    RegsOk bodyS (after (jmpA j).code bodyS) [] := by
  refine ⟨exit_of ?_, ?_⟩ <;> revert j <;> decide +kernel

theorem chkB_cert (j : Fin 16) :
    exec (chkB j).code bodyS = some (after (chkB j).code bodyS,
      .cond (leC (.reg .rbx) (.bin .shl .W32 (.reg (chkReg j)) (.lit 3))) (zLblB j.succ)) ∧
    RegsOk bodyS (after (chkB j).code bodyS) [chkReg j] ∧
    (after (chkB j).code bodyS).reg (chkReg j) = some (.bin .shl .W32 (.reg (chkReg j)) (.lit 3)) := by
  refine ⟨exit_of ?_, ?_⟩ <;> revert j <;> decide +kernel

theorem rdB_cert (j : Fin 16) :
    exec (rdB j).code (wordS srcB) = some (after (rdB j).code (wordS srcB), rdBExit j) ∧
    LaneOk (wordS srcB) (after (rdB j).code (wordS srcB)) [xorW j] (regsB j) ∧
    (j.val = 15 → (after (rdB j).code (wordS srcB)).reg .rax = some (nextB j)) ∧
    (j.val < 15 → (after (rdB j).code (wordS srcB)).reg .rcx = some (nextB j)) := by
  refine ⟨exit_of ?_, ?_⟩ <;> revert j <;> decide +kernel

theorem zeroB_cert (j : Fin 16) (hj : j.val ≠ 0) :
    exec (zeroB j).code bodyS = some (after (zeroB j).code bodyS,
      .cond (.not (ltC (nextB j) (.reg .r15))) (zLblB j.succ)) ∧
    LaneOk bodyS (after (zeroB j).code bodyS) [⟨0, 88 + 8 * j.val, 8, .load 0 (88 + 8 * j.val) 8⟩]
      (regsB j) ∧
    (j.val = 15 → (after (zeroB j).code bodyS).reg .rax = some (nextB j)) ∧
    (j.val < 15 → (after (zeroB j).code bodyS).reg .rcx = some (nextB j)) := by
  refine ⟨exit_of ?_, ?_⟩ <;> revert hj <;> revert j <;> decide +kernel

theorem jmpB_cert (j : Fin 15) :
    exec (jmpB j).code bodyS = some (after (jmpB j).code bodyS, .jump (aLblB j.succ)) ∧
    RegsOk bodyS (after (jmpB j).code bodyS) [] := by
  refine ⟨exit_of ?_, ?_⟩ <;> revert j <;> decide +kernel

/-! ## Where the lanes' blocks are -/

/-- The position after each block of `chkA`. -/
@[expose] def chkANext (j : Fin 16) : Nat :=
  (#[
    b25Offset,
    b29Offset,
    b33Offset,
    b37Offset,
    b41Offset,
    b45Offset,
    b50Offset,
    b55Offset,
    b60Offset,
    b65Offset,
    b70Offset,
    b75Offset,
    b80Offset,
    b85Offset,
    b90Offset,
    b95Offset
  ] : Array Nat)[j.val]'(by simp)

theorem chkA_placed (j : Fin 16) : (chkA j).code.IsInfixAt code (chkA j).pos ∧ (chkA j).code ≠ [] ∧
    (chkA j).pos + (chkA j).code.length = chkANext j := by
  obtain ⟨j, hj⟩ := j
  interval_cases j
  · exact ⟨b24_in_code, (by decide +kernel : b24 ≠ []), b24_next⟩
  · exact ⟨b28_in_code, (by decide +kernel : b28 ≠ []), b28_next⟩
  · exact ⟨b32_in_code, (by decide +kernel : b32 ≠ []), b32_next⟩
  · exact ⟨b36_in_code, (by decide +kernel : b36 ≠ []), b36_next⟩
  · exact ⟨b40_in_code, (by decide +kernel : b40 ≠ []), b40_next⟩
  · exact ⟨b44_in_code, (by decide +kernel : b44 ≠ []), b44_next⟩
  · exact ⟨b49_in_code, (by decide +kernel : b49 ≠ []), b49_next⟩
  · exact ⟨b54_in_code, (by decide +kernel : b54 ≠ []), b54_next⟩
  · exact ⟨b59_in_code, (by decide +kernel : b59 ≠ []), b59_next⟩
  · exact ⟨b64_in_code, (by decide +kernel : b64 ≠ []), b64_next⟩
  · exact ⟨b69_in_code, (by decide +kernel : b69 ≠ []), b69_next⟩
  · exact ⟨b74_in_code, (by decide +kernel : b74 ≠ []), b74_next⟩
  · exact ⟨b79_in_code, (by decide +kernel : b79 ≠ []), b79_next⟩
  · exact ⟨b84_in_code, (by decide +kernel : b84 ≠ []), b84_next⟩
  · exact ⟨b89_in_code, (by decide +kernel : b89 ≠ []), b89_next⟩
  · exact ⟨b94_in_code, (by decide +kernel : b94 ≠ []), b94_next⟩

/-- The position after each block of `rdA`. -/
@[expose] def rdANext (j : Fin 16) : Nat :=
  (#[
    b21Offset,
    b26Offset,
    b30Offset,
    b34Offset,
    b38Offset,
    b42Offset,
    b46Offset,
    b51Offset,
    b56Offset,
    b61Offset,
    b66Offset,
    b71Offset,
    b76Offset,
    b81Offset,
    b86Offset,
    b91Offset
  ] : Array Nat)[j.val]'(by simp)

theorem rdA_placed (j : Fin 16) : (rdA j).code.IsInfixAt code (rdA j).pos ∧ (rdA j).code ≠ [] ∧
    (rdA j).pos + (rdA j).code.length = rdANext j := by
  obtain ⟨j, hj⟩ := j
  interval_cases j
  · exact ⟨b20_in_code, (by decide +kernel : b20 ≠ []), b20_next⟩
  · exact ⟨b25_in_code, (by decide +kernel : b25 ≠ []), b25_next⟩
  · exact ⟨b29_in_code, (by decide +kernel : b29 ≠ []), b29_next⟩
  · exact ⟨b33_in_code, (by decide +kernel : b33 ≠ []), b33_next⟩
  · exact ⟨b37_in_code, (by decide +kernel : b37 ≠ []), b37_next⟩
  · exact ⟨b41_in_code, (by decide +kernel : b41 ≠ []), b41_next⟩
  · exact ⟨b45_in_code, (by decide +kernel : b45 ≠ []), b45_next⟩
  · exact ⟨b50_in_code, (by decide +kernel : b50 ≠ []), b50_next⟩
  · exact ⟨b55_in_code, (by decide +kernel : b55 ≠ []), b55_next⟩
  · exact ⟨b60_in_code, (by decide +kernel : b60 ≠ []), b60_next⟩
  · exact ⟨b65_in_code, (by decide +kernel : b65 ≠ []), b65_next⟩
  · exact ⟨b70_in_code, (by decide +kernel : b70 ≠ []), b70_next⟩
  · exact ⟨b75_in_code, (by decide +kernel : b75 ≠ []), b75_next⟩
  · exact ⟨b80_in_code, (by decide +kernel : b80 ≠ []), b80_next⟩
  · exact ⟨b85_in_code, (by decide +kernel : b85 ≠ []), b85_next⟩
  · exact ⟨b90_in_code, (by decide +kernel : b90 ≠ []), b90_next⟩

/-- The position after each block of `chkB`. -/
@[expose] def chkBNext (j : Fin 16) : Nat :=
  (#[
    b106Offset,
    b110Offset,
    b114Offset,
    b118Offset,
    b122Offset,
    b126Offset,
    b130Offset,
    b134Offset,
    b138Offset,
    b142Offset,
    b146Offset,
    b150Offset,
    b154Offset,
    b158Offset,
    b162Offset,
    b166Offset
  ] : Array Nat)[j.val]'(by simp)

theorem chkB_placed (j : Fin 16) : (chkB j).code.IsInfixAt code (chkB j).pos ∧ (chkB j).code ≠ [] ∧
    (chkB j).pos + (chkB j).code.length = chkBNext j := by
  obtain ⟨j, hj⟩ := j
  interval_cases j
  · exact ⟨b105_in_code, (by decide +kernel : b105 ≠ []), b105_next⟩
  · exact ⟨b109_in_code, (by decide +kernel : b109 ≠ []), b109_next⟩
  · exact ⟨b113_in_code, (by decide +kernel : b113 ≠ []), b113_next⟩
  · exact ⟨b117_in_code, (by decide +kernel : b117 ≠ []), b117_next⟩
  · exact ⟨b121_in_code, (by decide +kernel : b121 ≠ []), b121_next⟩
  · exact ⟨b125_in_code, (by decide +kernel : b125 ≠ []), b125_next⟩
  · exact ⟨b129_in_code, (by decide +kernel : b129 ≠ []), b129_next⟩
  · exact ⟨b133_in_code, (by decide +kernel : b133 ≠ []), b133_next⟩
  · exact ⟨b137_in_code, (by decide +kernel : b137 ≠ []), b137_next⟩
  · exact ⟨b141_in_code, (by decide +kernel : b141 ≠ []), b141_next⟩
  · exact ⟨b145_in_code, (by decide +kernel : b145 ≠ []), b145_next⟩
  · exact ⟨b149_in_code, (by decide +kernel : b149 ≠ []), b149_next⟩
  · exact ⟨b153_in_code, (by decide +kernel : b153 ≠ []), b153_next⟩
  · exact ⟨b157_in_code, (by decide +kernel : b157 ≠ []), b157_next⟩
  · exact ⟨b161_in_code, (by decide +kernel : b161 ≠ []), b161_next⟩
  · exact ⟨b165_in_code, (by decide +kernel : b165 ≠ []), b165_next⟩

/-- The position after each block of `rdB`. -/
@[expose] def rdBNext (j : Fin 16) : Nat :=
  (#[
    b103Offset,
    b107Offset,
    b111Offset,
    b115Offset,
    b119Offset,
    b123Offset,
    b127Offset,
    b131Offset,
    b135Offset,
    b139Offset,
    b143Offset,
    b147Offset,
    b151Offset,
    b155Offset,
    b159Offset,
    b163Offset
  ] : Array Nat)[j.val]'(by simp)

theorem rdB_placed (j : Fin 16) : (rdB j).code.IsInfixAt code (rdB j).pos ∧ (rdB j).code ≠ [] ∧
    (rdB j).pos + (rdB j).code.length = rdBNext j := by
  obtain ⟨j, hj⟩ := j
  interval_cases j
  · exact ⟨b102_in_code, (by decide +kernel : b102 ≠ []), b102_next⟩
  · exact ⟨b106_in_code, (by decide +kernel : b106 ≠ []), b106_next⟩
  · exact ⟨b110_in_code, (by decide +kernel : b110 ≠ []), b110_next⟩
  · exact ⟨b114_in_code, (by decide +kernel : b114 ≠ []), b114_next⟩
  · exact ⟨b118_in_code, (by decide +kernel : b118 ≠ []), b118_next⟩
  · exact ⟨b122_in_code, (by decide +kernel : b122 ≠ []), b122_next⟩
  · exact ⟨b126_in_code, (by decide +kernel : b126 ≠ []), b126_next⟩
  · exact ⟨b130_in_code, (by decide +kernel : b130 ≠ []), b130_next⟩
  · exact ⟨b134_in_code, (by decide +kernel : b134 ≠ []), b134_next⟩
  · exact ⟨b138_in_code, (by decide +kernel : b138 ≠ []), b138_next⟩
  · exact ⟨b142_in_code, (by decide +kernel : b142 ≠ []), b142_next⟩
  · exact ⟨b146_in_code, (by decide +kernel : b146 ≠ []), b146_next⟩
  · exact ⟨b150_in_code, (by decide +kernel : b150 ≠ []), b150_next⟩
  · exact ⟨b154_in_code, (by decide +kernel : b154 ≠ []), b154_next⟩
  · exact ⟨b158_in_code, (by decide +kernel : b158 ≠ []), b158_next⟩
  · exact ⟨b162_in_code, (by decide +kernel : b162 ≠ []), b162_next⟩

theorem jmpA_placed (j : Fin 15) : (jmpA j).code.IsInfixAt code (jmpA j).pos ∧ (jmpA j).code ≠ [] := by
  obtain ⟨j, hj⟩ := j
  interval_cases j
  · exact ⟨b26_in_code, (by decide +kernel : b26 ≠ [])⟩
  · exact ⟨b30_in_code, (by decide +kernel : b30 ≠ [])⟩
  · exact ⟨b34_in_code, (by decide +kernel : b34 ≠ [])⟩
  · exact ⟨b38_in_code, (by decide +kernel : b38 ≠ [])⟩
  · exact ⟨b42_in_code, (by decide +kernel : b42 ≠ [])⟩
  · exact ⟨b46_in_code, (by decide +kernel : b46 ≠ [])⟩
  · exact ⟨b51_in_code, (by decide +kernel : b51 ≠ [])⟩
  · exact ⟨b56_in_code, (by decide +kernel : b56 ≠ [])⟩
  · exact ⟨b61_in_code, (by decide +kernel : b61 ≠ [])⟩
  · exact ⟨b66_in_code, (by decide +kernel : b66 ≠ [])⟩
  · exact ⟨b71_in_code, (by decide +kernel : b71 ≠ [])⟩
  · exact ⟨b76_in_code, (by decide +kernel : b76 ≠ [])⟩
  · exact ⟨b81_in_code, (by decide +kernel : b81 ≠ [])⟩
  · exact ⟨b86_in_code, (by decide +kernel : b86 ≠ [])⟩
  · exact ⟨b91_in_code, (by decide +kernel : b91 ≠ [])⟩

theorem jmpB_placed (j : Fin 15) : (jmpB j).code.IsInfixAt code (jmpB j).pos ∧ (jmpB j).code ≠ [] := by
  obtain ⟨j, hj⟩ := j
  interval_cases j
  · exact ⟨b107_in_code, (by decide +kernel : b107 ≠ [])⟩
  · exact ⟨b111_in_code, (by decide +kernel : b111 ≠ [])⟩
  · exact ⟨b115_in_code, (by decide +kernel : b115 ≠ [])⟩
  · exact ⟨b119_in_code, (by decide +kernel : b119 ≠ [])⟩
  · exact ⟨b123_in_code, (by decide +kernel : b123 ≠ [])⟩
  · exact ⟨b127_in_code, (by decide +kernel : b127 ≠ [])⟩
  · exact ⟨b131_in_code, (by decide +kernel : b131 ≠ [])⟩
  · exact ⟨b135_in_code, (by decide +kernel : b135 ≠ [])⟩
  · exact ⟨b139_in_code, (by decide +kernel : b139 ≠ [])⟩
  · exact ⟨b143_in_code, (by decide +kernel : b143 ≠ [])⟩
  · exact ⟨b147_in_code, (by decide +kernel : b147 ≠ [])⟩
  · exact ⟨b151_in_code, (by decide +kernel : b151 ≠ [])⟩
  · exact ⟨b155_in_code, (by decide +kernel : b155 ≠ [])⟩
  · exact ⟨b159_in_code, (by decide +kernel : b159 ≠ [])⟩
  · exact ⟨b163_in_code, (by decide +kernel : b163 ≠ [])⟩

theorem zeroB_placed (j : Fin 16) : (zeroB j).code.IsInfixAt code (zeroB j).pos ∧ (zeroB j).code ≠ [] := by
  obtain ⟨j, hj⟩ := j
  interval_cases j
  · exact ⟨b104_in_code, (by decide +kernel : b104 ≠ [])⟩
  · exact ⟨b108_in_code, (by decide +kernel : b108 ≠ [])⟩
  · exact ⟨b112_in_code, (by decide +kernel : b112 ≠ [])⟩
  · exact ⟨b116_in_code, (by decide +kernel : b116 ≠ [])⟩
  · exact ⟨b120_in_code, (by decide +kernel : b120 ≠ [])⟩
  · exact ⟨b124_in_code, (by decide +kernel : b124 ≠ [])⟩
  · exact ⟨b128_in_code, (by decide +kernel : b128 ≠ [])⟩
  · exact ⟨b132_in_code, (by decide +kernel : b132 ≠ [])⟩
  · exact ⟨b136_in_code, (by decide +kernel : b136 ≠ [])⟩
  · exact ⟨b140_in_code, (by decide +kernel : b140 ≠ [])⟩
  · exact ⟨b144_in_code, (by decide +kernel : b144 ≠ [])⟩
  · exact ⟨b148_in_code, (by decide +kernel : b148 ≠ [])⟩
  · exact ⟨b152_in_code, (by decide +kernel : b152 ≠ [])⟩
  · exact ⟨b156_in_code, (by decide +kernel : b156 ≠ [])⟩
  · exact ⟨b160_in_code, (by decide +kernel : b160 ≠ [])⟩
  · exact ⟨b164_in_code, (by decide +kernel : b164 ≠ [])⟩

theorem aLblA_at (j : Fin 16) : NativeRustcVmX64.Vm.Keccak256WordsOfQueryOpenings.code[(chkA j).pos]? = some (⸨dir| ❰aLblA j❱: ⸩) := by
  obtain ⟨j, hj⟩ := j
  interval_cases j
  · exact label_17_at
  · exact label_21_at
  · exact label_25_at
  · exact label_29_at
  · exact label_33_at
  · exact label_37_at
  · exact label_41_at
  · exact label_45_at
  · exact label_49_at
  · exact label_53_at
  · exact label_57_at
  · exact label_61_at
  · exact label_65_at
  · exact label_69_at
  · exact label_73_at
  · exact label_78_at

theorem aLblB_at (j : Fin 16) : NativeRustcVmX64.Vm.Keccak256WordsOfQueryOpenings.code[(chkB j).pos]? = some (⸨dir| ❰aLblB j❱: ⸩) := by
  obtain ⟨j, hj⟩ := j
  interval_cases j
  · exact label_89_at
  · exact label_93_at
  · exact label_97_at
  · exact label_101_at
  · exact label_105_at
  · exact label_109_at
  · exact label_113_at
  · exact label_117_at
  · exact label_121_at
  · exact label_125_at
  · exact label_129_at
  · exact label_133_at
  · exact label_137_at
  · exact label_141_at
  · exact label_145_at
  · exact label_149_at

theorem zLblB_at (j : Fin 16) : NativeRustcVmX64.Vm.Keccak256WordsOfQueryOpenings.code[(zeroB j).pos]? = some (⸨dir| ❰zLblB j.castSucc❱: ⸩) := by
  obtain ⟨j, hj⟩ := j
  interval_cases j
  · exact label_88_at
  · exact label_92_at
  · exact label_96_at
  · exact label_100_at
  · exact label_104_at
  · exact label_108_at
  · exact label_112_at
  · exact label_116_at
  · exact label_120_at
  · exact label_124_at
  · exact label_128_at
  · exact label_132_at
  · exact label_136_at
  · exact label_140_at
  · exact label_144_at
  · exact label_148_at

end

end NativeRustcVmX64.Sumcheck.Leaf
