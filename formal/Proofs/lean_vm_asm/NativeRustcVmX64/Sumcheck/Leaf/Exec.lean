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
offsets `16` to `80`; the overflow byte at `15`), the 25 lanes (`80(%rsp)`, offsets `88` to
`287`), the pushed registers (RBX at `288` to RBP at `328`) and the return address (`336`). RSP is
at offset `8` in the body, `0` at a call.

- `entryS` at `b0` (the prologue and `memset`; region 1 `memset`'s GOT slot);
- `rowsS` at `b1`, `b2`, `b4`: region 1 the `Rows` (RBP);
- `bodyS`, the frame only: the other blocks;
- `wordS a` at `b24` (`a24`), `b37` (`a37`): region 1 the row's word the block loads;
- `laneS a` at `b21` (`l21`), `b34` (`l34`), `b29`'s `xorq` (`l29`): region 0 the lane the block
  XORs, no frame;
- `outS` at `b30`: region 1 the output (R12).
-/

namespace NativeRustcVmX64.Sumcheck.Leaf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Keccak256WordsOfQueryOpenings
open NativeRustcVmX64.Transcript

@[expose] public section

/-- The frame's slots. -/
def slots : Slots :=
  [(328, .rbp), (320, .r15), (312, .r14), (304, .r13), (296, .r12), (288, .rbx)]

def entryS : SState :=
  (init [344, 8] [(.rsp, .ptr 0 336)] [] [] [(.label "memset@GOTPCREL", 1, 0)]).withKnownBytes
    1 0 8 (.label "memset")
def rowsS : SState := init [344, 48] [(.rsp, .ptr 0 8), (.rbp, .ptr 1 0)]
def bodyS : SState := init [344] [(.rsp, .ptr 0 8)]
def outS : SState := init [344, 32] [(.rsp, .ptr 0 8), (.r12, .ptr 1 0)]

/-- A block's state with region 1 the word at `a`. -/
def wordS (a : Sym) : SState := init [344, 8] [(.rsp, .ptr 0 8)] (aliases := [(a, (1, 0))])
/-- A block's state with region 0 the lane at `a`, no frame. -/
def laneS (a : Sym) : SState := init [8] [] (aliases := [(a, (0, 0))])

/-- `RBP + 8 RCX`. -/
def a24 : Sym := .bin .add .W64 (.reg .rbp) (.bin .mul .W64 (.reg .rcx) (.lit 8))
/-- `R9 + RCX`. -/
def a37 : Sym := .bin .add .W64 (.reg .r9) (.reg .rcx)
/-- `RSP + 8 RCX + 80`. -/
def l21 : Sym :=
  .bin .add .W64 (.bin .add .W64 (.reg .rsp) (.bin .mul .W64 (.reg .rcx) (.lit 8))) (.lit 80)
/-- `RSP + 8 RDX + 80`. -/
def l34 : Sym :=
  .bin .add .W64 (.bin .add .W64 (.reg .rsp) (.bin .mul .W64 (.reg .rdx) (.lit 8))) (.lit 80)
/-- `RSP + R14 + 80`. -/
def l29 : Sym := .bin .add .W64 (.bin .add .W64 (.reg .rsp) (.reg .r14)) (.lit 80)

/-- `b29`'s parts: the padding's word and lane, its `xorq`, the rest. -/
def b29a : List Directive := b29.take 13
def b29b : List Directive := (b29.drop 13).take 1
def b29c : List Directive := b29.drop 14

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

/-- `R14 + RCX`, word `i` of the full block. -/
def iA : Sym := .bin .add .W64 (.reg .r14) (.reg .rcx)
/-- `RAX + RDX`, word `i` of the last block. -/
def iB : Sym := .bin .add .W64 (.reg .rax) (.reg .rdx)

/-- A word is zero: below the zeros or past the count (`setb`, `setae`, `or`). -/
def zeroC (i : Sym) (r : Reg64) : SBool :=
  .not (.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 i (.ite (.cmp .ult .W64 i (.reg .rbx))
    (.lit 1) (.lit 0))) (.bin .merge .W8 (.reg r) (.ite (.not (.cmp .ult .W64 i (.reg .r15)))
    (.lit 1) (.lit 0)))) (.lit 0))

/-- The whole blocks' count, from the frame's slot. -/
def nbS : Sym := .load 0 16 8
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

/-- `k · 8 row`, as `b2` computes it. -/
def kr2 : Sym := .bin .mul .W64 (.reg .r13) (.bin .shl .W64 (.reg .rcx) (.lit 3))
/-- `8 row`, as `b2` computes it. -/
def row2 : Sym := .bin .shl .W64 (.reg .rcx) (.lit 3)
/-- `b2`'s test: the row out of the bytes (a borrow or an overflow). -/
def flag2 : SBool := .not (.cmp .eq .W8 (.bin .or .W8
  (.bin .merge .W8 kr2 (.ite (.cmp .ult .W64 (.reg .rsi) kr2) (.lit 1) (.lit 0)))
  (.bin .merge .W8 (.reg .r10) (.ite (.cmp .mulC .W64 (.reg .r13) row2) (.lit 1) (.lit 0))))
  (.lit 0))

/-- `k · 8 row`, as `b4` computes it. -/
def kr4 : Sym := .bin .mul .W64 (.reg .r13) (.bin .mul .W64 (.reg .rcx) (.lit 8))
/-- `8 row`, as `b4` computes it. -/
def row4 : Sym := .bin .mul .W64 (.reg .rcx) (.lit 8)
/-- `b4`'s overflow byte. -/
def ovf4 : Sym := .bin .merge .W8 (.reg .r10) (.ite (.cmp .mulC .W64 (.reg .r13) row4) (.lit 1) (.lit 0))
/-- `b4`'s flag: a borrow or an overflow. -/
def al4 : Sym := .bin .merge .W8 (.bin .merge .W8 kr4 (.ite (.cmp .ult .W64 (.reg .rsi) kr4)
  (.lit 1) (.lit 0))) (.bin .or .W8 (.bin .merge .W8 kr4 (.ite (.cmp .ult .W64 (.reg .rsi) kr4)
  (.lit 1) (.lit 0))) ovf4)
/-- `b4`'s row end. -/
def stop4 : Sym := .bin .sub .W64 (.reg .rsi) kr4
/-- `b4`'s row start. -/
def start4 : Sym := .bin .sub .W64 stop4 row4

/-- `b14`'s row address, less the zeros. -/
def rbp14 : Sym := .bin .add .W64 (.reg .rdx) (.bin .sub .W64 (.bin .add .W64 (.reg .rsi)
  (.bin .mul .W64 (.bin .mul .W64 (.un .not .W64 (.reg .r13)) (.reg .rcx)) (.lit 8)))
  (.bin .mul .W64 (.reg .rbx) (.lit 8)))

/-- `b27`'s test, from the slots. -/
def flag27 : SBool := .not (.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.load 0 48 8)
  (.ite (.cmp .ult .W64 (.load 0 56 8) (.load 0 48 8)) (.lit 1) (.lit 0)))
  (.un (.zext .W8) .W32 (.load 0 15 1))) (.lit 0))

/-- `x ≤ y`, as `jbe` after `cmp x, y` tests it. -/
def leC (x y : Sym) : SBool := .or (.cmp .ult .W64 x y) (.cmp .eq .W64 x y)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 rowsS
sym_block run_b2 := exec b2 rowsS
sym_block run_b3 := exec b3 bodyS
sym_block run_b4 := exec b4 rowsS
sym_block run_b9 := exec b9 bodyS
sym_block run_b14 := exec b14 bodyS
sym_block run_b16 := exec b16 bodyS
sym_block run_b17 := exec b17 bodyS
sym_block run_b18 := exec b18 bodyS
sym_block run_b20 := exec b20 bodyS
sym_block run_b21 := exec b21 (laneS l21)
sym_block run_b22 := exec b22 bodyS
sym_block run_b23 := exec b23 bodyS
sym_block run_b24 := exec b24 (wordS a24)
sym_block run_b25 := exec b25 bodyS
sym_block run_b26 := exec b26 bodyS
sym_block run_b27 := exec b27 bodyS
sym_block run_b28 := exec b28 bodyS
sym_block run_b29a := exec b29a bodyS
sym_block run_b29b := exec b29b (laneS l29)
sym_block run_b29c := exec b29c bodyS
sym_block run_b30 := exec b30 outS
sym_block run_b31 := exec b31 bodyS
sym_block run_b33 := exec b33 bodyS
sym_block run_b34 := exec b34 (laneS l34)
sym_block run_b35 := exec b35 bodyS
sym_block run_b36 := exec b36 bodyS
sym_block run_b37 := exec b37 (wordS a37)

/-! ## The lane loops -/

public theorem exit_b22 : exec b22 bodyS = some (after b22 bodyS, .cond (zeroC iA .rsi) label_13) :=
  run_b22.trans (by rw [after_eq run_b22]; rfl)
public theorem ok_b22 : RegsOk bodyS (after b22 bodyS) [.rdx, .rsi] := by decide +kernel

public theorem exit_b20 : exec b20 bodyS = some (after b20 bodyS, .fall) :=
  run_b20.trans (by rw [after_eq run_b20])
public theorem ok_b20 : RegsOk bodyS (after b20 bodyS) [.rdx] ∧
    (after b20 bodyS).reg .rdx = some (.lit 0) := by decide +kernel

public theorem exit_b23 : exec b23 bodyS =
    some (after b23 bodyS, .cond (leC (.reg .r8) (.reg .rax)) label_13) :=
  run_b23.trans (by rw [after_eq run_b23]; rfl)
public theorem ok_b23 : RegsOk bodyS (after b23 bodyS) [] := by decide +kernel

public theorem exit_b24 : exec b24 (wordS a24) = some (after b24 (wordS a24), .jump label_14) :=
  run_b24.trans (by rw [after_eq run_b24])
public theorem ok_b24 : MidOk 336 8 slots (after b24 (wordS a24)) = true ∧
    (after b24 (wordS a24)).mem = [] ∧ KeepOk (wordS a24) (after b24 (wordS a24)) [.rdx] ∧
    (after b24 (wordS a24)).reg .rdx = some (.load 1 0 8) := by decide +kernel

public theorem exit_b21 : exec b21 (laneS l21) = some (after b21 (laneS l21),
    .cond (.cmp .eq .W64 (.bin .add .W64 (.reg .rcx) (.lit 1)) (.lit 17)) label_11) :=
  run_b21.trans (by rw [after_eq run_b21])
public theorem ok_b21 : KeepOk (laneS l21) (after b21 (laneS l21)) [.rax, .rcx] ∧
    (after b21 (laneS l21)).reg .rax = some (.bin .add .W64 (.lit 8) (.reg .rax)) ∧
    (after b21 (laneS l21)).reg .rcx = some (.bin .add .W64 (.reg .rcx) (.lit 1)) ∧
    (after b21 (laneS l21)).mem = [⟨0, 0, 8, .bin .xor .W64 (.load 0 0 8) (.reg .rdx)⟩] := by
  decide +kernel

public theorem exit_b35 : exec b35 bodyS = some (after b35 bodyS, .cond (zeroC iB .rdi) label_25) :=
  run_b35.trans (by rw [after_eq run_b35]; rfl)
public theorem ok_b35 : RegsOk bodyS (after b35 bodyS) [.rsi, .rdi] := by decide +kernel

public theorem exit_b33 : exec b33 bodyS = some (after b33 bodyS, .fall) :=
  run_b33.trans (by rw [after_eq run_b33])
public theorem ok_b33 : RegsOk bodyS (after b33 bodyS) [.rsi] ∧
    (after b33 bodyS).reg .rsi = some (.lit 0) := by decide +kernel

public theorem exit_b36 : exec b36 bodyS =
    some (after b36 bodyS, .cond (leC (.reg .r8) (.reg .rcx)) label_25) :=
  run_b36.trans (by rw [after_eq run_b36]; rfl)
public theorem ok_b36 : RegsOk bodyS (after b36 bodyS) [] := by decide +kernel

public theorem exit_b37 : exec b37 (wordS a37) = some (after b37 (wordS a37), .jump label_26) :=
  run_b37.trans (by rw [after_eq run_b37])
public theorem ok_b37 : MidOk 336 8 slots (after b37 (wordS a37)) = true ∧
    (after b37 (wordS a37)).mem = [] ∧ KeepOk (wordS a37) (after b37 (wordS a37)) [.rsi] ∧
    (after b37 (wordS a37)).reg .rsi = some (.load 1 0 8) := by decide +kernel

public theorem exit_b34 : exec b34 (laneS l34) = some (after b34 (laneS l34),
    .cond (.cmp .eq .W64 (.bin .add .W64 (.reg .rdx) (.lit 1)) (.lit 17)) label_23) :=
  run_b34.trans (by rw [after_eq run_b34])
public theorem ok_b34 : KeepOk (laneS l34) (after b34 (laneS l34)) [.rcx, .rdx] ∧
    (after b34 (laneS l34)).reg .rcx = some (.bin .add .W64 (.lit 8) (.reg .rcx)) ∧
    (after b34 (laneS l34)).reg .rdx = some (.bin .add .W64 (.reg .rdx) (.lit 1)) ∧
    (after b34 (laneS l34)).mem = [⟨0, 0, 8, .bin .xor .W64 (.load 0 0 8) (.reg .rsi)⟩] := by
  decide +kernel

/-! ## The whole blocks' loop -/

public theorem exit_b16 : exec b16 bodyS =
    some (after b16 bodyS, .call NativeRustcVmX64.Vm.KeccakF.entryLabel) :=
  run_b16.trans (by rw [after_eq run_b16])
public theorem ok_b16 : MidOk 336 0 slots (after b16 bodyS) = true ∧
    (∀ w ∈ (after b16 bodyS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    KeepOk bodyS (after b16 bodyS) [.rdi, .rsp, .r12] ∧
    (after b16 bodyS).reg .rdi = some (.ptr 0 88) ∧
    (after b16 bodyS).reg .r12 = some (.bin .add .W64 (.reg .r12) (.lit 1)) := by decide +kernel

public theorem exit_b17 : exec b17 bodyS = some (after b17 bodyS,
    .cond (.cmp .eq .W64 (.reg .r12) (.load 0 16 8)) label_19) :=
  run_b17.trans (by rw [after_eq run_b17])
public theorem ok_b17 : RegsOk bodyS (after b17 bodyS) [.rbp, .r8, .r13, .r14] ∧
    (after b17 bodyS).reg .rbp = some (.bin .add .W64 (.lit 136) (.reg .rbp)) ∧
    (after b17 bodyS).reg .r8 = some (.load 0 64 8) ∧
    (after b17 bodyS).reg .r13 = some (.bin .add .W64 (.lit 136) (.reg .r13)) ∧
    (after b17 bodyS).reg .r14 = some (.bin .add .W64 (.lit 17) (.reg .r14)) := by decide +kernel

public theorem exit_b18 : exec b18 bodyS = some (after b18 bodyS, .jump label_15) :=
  run_b18.trans (by rw [after_eq run_b18])
public theorem ok_b18 : RegsOk bodyS (after b18 bodyS) [.rax, .rcx] ∧
    (after b18 bodyS).reg .rax = some (.reg .r13) ∧ (after b18 bodyS).reg .rcx = some (.lit 0) := by
  decide +kernel

/-! ## The last block -/

public theorem exit_b28 : exec b28 bodyS = some (after b28 bodyS,
    .cond (.not (.cmp .ult .W64 (.reg .rdx) (.reg .r8))) label_24) :=
  run_b28.trans (by rw [after_eq run_b28])
public theorem ok_b28 : RegsOk bodyS (after b28 bodyS) [] := by decide +kernel

public theorem exit_b31 : exec b31 bodyS = some (after b31 bodyS, .jump label_27) :=
  run_b31.trans (by rw [after_eq run_b31])
public theorem ok_b31 : RegsOk bodyS (after b31 bodyS) [.rax, .rcx, .rdx, .r9] ∧
    (after b31 bodyS).reg .rax =
      some (.bin .add .W64 nbS (.bin .shl .W32 (.un .trunc .W32 nbS) (.lit 4))) ∧
    (after b31 bodyS).reg .rcx = some (.bin .sub .W64 (.bin .add .W64
      (.bin .shl .W32 (.un .trunc .W32 nbS) (.lit 7)) (.bin .mul .W64 nbS (.lit 8)))
      (.bin .mul .W64 (.reg .rbx) (.lit 8))) ∧
    (after b31 bodyS).reg .rdx = some (.lit 0) ∧
    (after b31 bodyS).reg .r9 = some (.bin .add .W64 (.reg .rdi) (.reg .r9)) := by decide +kernel

public theorem exit_b29a : exec b29a bodyS = some (after b29a bodyS, .fall) :=
  run_b29a.trans (by rw [after_eq run_b29a])
public theorem ok_b29a : RegsOk bodyS (after b29a bodyS) [.rax, .rcx, .r14] ∧
    (after b29a bodyS).reg .rax = some raxP ∧ (after b29a bodyS).reg .r14 = some r14P := by
  decide +kernel

public theorem exit_b29b : exec b29b (laneS l29) = some (after b29b (laneS l29), .fall) :=
  run_b29b.trans (by rw [after_eq run_b29b])
public theorem ok_b29b : KeepOk (laneS l29) (after b29b (laneS l29)) [] ∧
    (after b29b (laneS l29)).mem = [⟨0, 0, 8, .bin .xor .W64 (.load 0 0 8) (.reg .rax)⟩] := by
  decide +kernel

public theorem exit_b29c : exec b29c bodyS =
    some (after b29c bodyS, .call NativeRustcVmX64.Vm.KeccakF.entryLabel) :=
  run_b29c.trans (by rw [after_eq run_b29c])
public theorem ok_b29c : MidOk 336 0 slots (after b29c bodyS) = true ∧
    (after b29c bodyS).mem = [⟨0, 0, 8, .retAddr⟩,
      ⟨0, 223, 1, .bin .xor .W8 (.load 0 223 1) (.lit 18446744073709551488)⟩] ∧
    KeepOk bodyS (after b29c bodyS) [.rdi, .rsp] ∧ (after b29c bodyS).reg .rdi = some (.ptr 0 88) := by
  decide +kernel

public theorem exit_b30 : exec b30 outS = some (after b30 outS, .ret (.load 0 336 8)) :=
  run_b30.trans (by rw [after_eq run_b30])
public theorem ok_b30 : EpiOk 336 slots (after b30 outS) = true ∧
    (after b30 outS).mem = [⟨1, 24, 8, .load 0 112 8⟩, ⟨1, 16, 8, .load 0 104 8⟩,
      ⟨1, 8, 8, .load 0 96 8⟩, ⟨1, 0, 8, .load 0 88 8⟩] := by
  decide +kernel

/-! ## The entry and the whole blocks' path -/

public theorem exit_b0 : exec b0 entryS =
    some (after b0 entryS, .call NativeRustcVmX64.Vm.Memset.entryLabel) :=
  run_b0.trans (by rw [after_eq run_b0])
public theorem ok_b0 : ProOk 336 0 slots (after b0 entryS) = true ∧
    KeepOk entryS (after b0 entryS) [.rdx, .rsi, .rdi, .rsp, .rbp, .r12, .r13, .r14, .r15] ∧
    (after b0 entryS).reg .rdi = some (.ptr 0 88) ∧ (after b0 entryS).reg .rdx = some (.lit 200) ∧
    (after b0 entryS).reg .rsi = some (.lit 0) ∧ (after b0 entryS).reg .rbp = some (.reg .rcx) ∧
    (after b0 entryS).reg .r12 = some (.reg .rdi) ∧ (after b0 entryS).reg .r13 = some (.reg .r8) ∧
    (after b0 entryS).reg .r14 = some (.reg .rdx) ∧ (after b0 entryS).reg .r15 = some (.reg .rsi) ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ 288 ≤ w.off)) := by
  decide +kernel

public theorem exit_b1 : exec b1 rowsS = some (after b1 rowsS,
    .cond (.and (.not (.cmp .ult .W64 (.reg .r14) (.lit 135)))
      (.not (.cmp .eq .W64 (.reg .r14) (.lit 135)))) label_2) :=
  run_b1.trans (by rw [after_eq run_b1])
public theorem ok_b1 : MidOk 336 8 slots (after b1 rowsS) = true ∧
    (after b1 rowsS).mem = [⟨0, 16, 8, nbP⟩] ∧
    KeepOk rowsS (after b1 rowsS) [.rax, .rbx, .rcx, .rsi] ∧
    (after b1 rowsS).reg .rbx = some (.load 1 40 8) ∧ (after b1 rowsS).reg .rcx = some (.load 1 32 8) ∧
    (after b1 rowsS).reg .rsi = some (.load 1 8 8) := by
  decide +kernel

public theorem exit_b2 : exec b2 rowsS = some (after b2 rowsS, .cond flag2 label_23) :=
  run_b2.trans (by rw [after_eq run_b2]; rfl)
public theorem ok_b2 : MidOk 336 8 slots (after b2 rowsS) = true ∧ (after b2 rowsS).mem = [] ∧
    KeepOk rowsS (after b2 rowsS) [.rax, .rcx, .rdx, .rdi, .r8, .r9, .r10] ∧
    (after b2 rowsS).reg .rdx = some (.bin .sub .W64 (.reg .rsi) kr2) ∧
    (after b2 rowsS).reg .rdi = some (.bin .sub .W64 (.bin .sub .W64 (.reg .rsi) kr2) row2) ∧
    (after b2 rowsS).reg .r8 = some row2 ∧ (after b2 rowsS).reg .r9 = some (.load 1 0 8) := by
  decide +kernel

public theorem exit_b3 : exec b3 bodyS = some (after b3 bodyS, .jump label_22) :=
  run_b3.trans (by rw [after_eq run_b3])
public theorem ok_b3 : RegsOk bodyS (after b3 bodyS) [] := by decide +kernel

public theorem exit_b4 : exec b4 rowsS =
    some (after b4 rowsS, .cond (.not (.cmp .eq .W8 al4 (.lit 1))) label_6) :=
  run_b4.trans (by rw [after_eq run_b4]; rfl)
public theorem ok_b4 : MidOk 336 8 slots (after b4 rowsS) = true ∧
    (after b4 rowsS).mem = [⟨0, 15, 1, .un .trunc .W8 ovf4⟩, ⟨0, 32, 8, stop4⟩, ⟨0, 40, 8, start4⟩,
      ⟨0, 56, 8, .reg .rsi⟩, ⟨0, 64, 8, row4⟩, ⟨0, 48, 8, kr4⟩] ∧
    KeepOk rowsS (after b4 rowsS) [.rax, .rdx, .rdi, .r8, .r9, .r10] ∧
    (after b4 rowsS).reg .rdx = some (.load 1 0 8) ∧ (after b4 rowsS).reg .rdi = some start4 ∧
    (after b4 rowsS).reg .r8 = some row4 ∧ (after b4 rowsS).reg .r9 = some stop4 := by
  decide +kernel

public theorem exit_b9 : exec b9 bodyS =
    some (after b9 bodyS, .cond (.not (.cmp .ult .W64 (.reg .r9) (.reg .r8))) label_10) :=
  run_b9.trans (by rw [after_eq run_b9])
public theorem ok_b9 : MidOk 336 8 slots (after b9 bodyS) = true ∧
    (after b9 bodyS).mem = [⟨0, 72, 8, .reg .r14⟩] ∧ KeepOk bodyS (after b9 bodyS) [] := by
  decide +kernel

public theorem exit_b14 : exec b14 bodyS = some (after b14 bodyS, .jump label_12) :=
  run_b14.trans (by rw [after_eq run_b14])
public theorem ok_b14 : MidOk 336 8 slots (after b14 bodyS) = true ∧
    (after b14 bodyS).mem = [⟨0, 24, 8, .reg .rdx⟩, ⟨0, 80, 8, .reg .r12⟩] ∧
    KeepOk bodyS (after b14 bodyS) [.rbp, .r12, .r13, .r14] ∧
    (after b14 bodyS).reg .rbp = some rbp14 ∧ (after b14 bodyS).reg .r12 = some (.lit 0) ∧
    (after b14 bodyS).reg .r13 = some (.un .neg .W64 (.bin .mul .W64 (.reg .rbx) (.lit 8))) ∧
    (after b14 bodyS).reg .r14 = some (.lit 0) := by
  decide +kernel

public theorem exit_b25 : exec b25 bodyS = some (after b25 bodyS, .fall) :=
  run_b25.trans (by rw [after_eq run_b25])
public theorem ok_b25 : RegsOk bodyS (after b25 bodyS) [.r12, .r14] ∧
    (after b25 bodyS).reg .r12 = some (.load 0 80 8) ∧
    (after b25 bodyS).reg .r14 = some (.load 0 72 8) := by decide +kernel

public theorem exit_b26 : exec b26 bodyS = some (after b26 bodyS, .fall) :=
  run_b26.trans (by rw [after_eq run_b26])
public theorem ok_b26 : RegsOk bodyS (after b26 bodyS) [.r9] ∧
    (after b26 bodyS).reg .r9 = some (.load 0 24 8) := by decide +kernel

public theorem exit_b27 : exec b27 bodyS = some (after b27 bodyS, .cond flag27 label_23) :=
  run_b27.trans (by rw [after_eq run_b27]; rfl)
public theorem ok_b27 : RegsOk bodyS (after b27 bodyS) [.rax, .rdx, .rsi, .rdi, .r10] ∧
    (after b27 bodyS).reg .rdx = some (.load 0 32 8) ∧
    (after b27 bodyS).reg .rdi = some (.load 0 40 8) := by decide +kernel

end NativeRustcVmX64.Sumcheck.Leaf
