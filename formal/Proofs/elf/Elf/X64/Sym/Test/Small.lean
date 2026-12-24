module

public import Elf.X64.Sym
public import Elf.X64.RepMovs
public import Elf.X64.Frame

open Kraken.X64 (Operation)

/-!
# Small checks of the x86-64 symbolic executor

The soundness theorem's axioms; `push`/`pop`, 8-bit and 32-bit register writes, `bswap`,
`cmp`/`setb`/`cmovb`, shifts and `shrd` by `%cl`, a rotation, a store read back by `movzbl`, and
`ret` to the address popped; the carry of a shift by a literal, a load at a `cmov`-chosen
address; a 32-bit shift of a carry bit as an index of 16-byte elements.
-/

namespace NativeRustcX64.Sym.Test.Small

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

/-- info: 'NativeRustcX64.Sym.exec_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exec_sound

/-- info: 'NativeRustcX64.Sym.match_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms match_init

/-- An instruction of 64-bit addresses. -/
abbrev ins {w : Width} (op : Operation w) : Directive := .instr (.regular .W64 w op)

/-- A register of width `w`. -/
abbrev R (r : Reg64) (w : Width) : RegOrMem w := .reg (.low r w)

/-- `off(%rsp)`. -/
abbrev stk (off : Int64) {w : Width} : RegOrMem w := .mem ⟨some (.reg .rsp), none, .int64 off⟩

def blk : List Directive := [
  .label "L",
  ins (.push (.regOrMem (R .rbx .W64))),
  ins (.mov (R .rax .W64) (.imm (.int64 0x1122334455667788))),
  ins (.mov (R .rax .W8) (.imm (.int64 0x99))),
  ins (.bswap (.low .rax .W64)),
  ins (.mov (R .rcx .W32) (.regOrMem (R .rax .W32))),
  ins (.cmp (R .rdi .W64) (.imm (.int64 5))),
  ins (.setcc .c (R .rdx .W8)),
  ins (.cmovcc .c (.low .r8 .W64) (R .rsi .W64)),
  ins (.shr (R .r9 .W64) .cl),
  ins (.rol (R .r10 .W64) (.imm8 (.int64 1))),
  ins (.shrd (R .r12 .W64) (.low .r11 .W64) .cl),
  ins (.mov (stk 8) (.regOrMem (R .rax .W64))),
  ins (.movzx (R .r13 .W32) (stk 9 (w := .W8))),
  ins (.pop (R .rbx .W64)),
  ins (.ret : Operation .W64)]

/-- RSP 32 bytes into the 64-byte region 0. -/
def start : SState := init [64] [(.rsp, .ptr 0 32)]

sym_block blk_exec := exec blk start

/-- `movb` merges into RAX, `bswap` folds, `movl` zero-extends. -/
example : (exec blk start).map (fun r => (r.1.reg .rax, r.1.reg .rcx)) =
    some (some (.lit 0x9977665544332211), some (.lit 0x44332211)) := by
  rw [blk_exec]
  rfl

/-- The byte `movzbl` reads back from the stored RAX, `pop` restores RBX, `ret` pops what was at
the entry RSP. -/
example : (exec blk start).map (fun r => (r.1.reg .r13, r.1.reg .rbx, r.2)) =
    some (some (.lit 0x22), some (.reg .rbx), .ret (.lit 0x9977665544332211)) := by
  rw [blk_exec]
  rfl

/-- `setb` merges the carry of `cmp` into DL. -/
example : (exec blk start).map (fun r => r.1.reg .rdx) =
    some (some (.bin .merge .W8 (.reg .rdx)
      (.ite (.cmp .ult .W64 (.reg .rdi) (.lit 5)) (.lit 1) (.lit 0)))) := by
  rw [blk_exec]
  rfl

/-- A shift by a literal, its carry read by `setb`; a load at a `cmov`-chosen address. -/
def blk2 : List Directive := [
  .label "M",
  ins (.shr (R .rdi .W64) (.imm8 (.int64 3))),
  ins (.setcc .c (R .rdx .W8)),
  ins (.cmp (R .rsi .W64) (.imm (.int64 0))),
  ins (.cmovcc .z (.low .rax .W64) (R .rcx .W64)),
  ins (.mov (R .rbx .W64) (.regOrMem (.mem ⟨some (.reg .rax), none, .int64 8⟩))),
  ins (.ret : Operation .W64)]

/-- RSP 32 bytes into region 0; RAX and RCX the regions' starts. -/
def start2 : SState := init [64, 16] [(.rsp, .ptr 0 32), (.rax, .ptr 0 0), (.rcx, .ptr 1 0)]

sym_block blk2_exec := exec blk2 start2

/-- `setb` reads the carry of `shrq $3`, bit 2 of RDI; the load at the `cmove`-chosen address is
the conditional of the loads. -/
example : (exec blk2 start2).map (fun r => (r.1.reg .rdx, r.1.reg .rbx)) =
    some (some (.bin .merge .W8 (.reg .rdx)
      (.ite (.msb .W64 (.bin .shl .W64 (.reg .rdi) (.lit 61))) (.lit 1) (.lit 0))),
      some (.ite (.cmp .eq .W64 (.reg .rsi) (.lit 0)) (.load 1 8 8) (.load 0 8 8))) := by
  rw [blk2_exec]
  rfl

/-- `off(%rbx,%rax)`, the index unscaled. -/
abbrev idxd (off : Int64) {w : Width} : RegOrMem w :=
  .mem ⟨some (.reg .rbx), some ⟨.rax, .W8⟩, .int64 off⟩

/-- The inlined `sort4`'s pick of a 16-byte element: a carry bit zero-extended (`movzbl`) and
shifted at 32 bits (`shll $4`) indexes the elements as `(%rbx,%rax)`; a load, a store and the load
back. -/
def blk3 : List Directive := [
  .label "N",
  ins (.xor (R .rcx .W32) (.regOrMem (R .rcx .W32))),
  ins (.cmp (R .rdi .W64) (.imm (.int64 5))),
  ins (.setcc .c (R .rcx .W8)),
  ins (.movzx (R .rax .W32) (R .rcx .W8)),
  ins (.shl (R .rax .W32) (.imm8 (.int64 4))),
  ins (.mov (R .rdx .W64) (.regOrMem (idxd 8))),
  ins (.mov (idxd 0) (.regOrMem (R .rsi .W64))),
  ins (.mov (R .r8 .W64) (.regOrMem (idxd 0))),
  ins (.ret : Operation .W64)]

/-- RSP 32 bytes into region 0; RBX region 1's start, two 16-byte elements. -/
def start3 : SState := init [64, 32] [(.rsp, .ptr 0 32), (.rbx, .ptr 1 0)]

/-- The carry bit as `movzbl` leaves it: at most 1 by its form (`symMax`). -/
def bit : Sym := .un (.zext .W8) .W32
  (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.reg .rdi) (.lit 5)) (.lit 1) (.lit 0)))

sym_block blk3_exec := exec blk3 start3

/-- The index is `bit << 4` at 32 bits, which cannot wrap: the load is at offset `8 + 16 bit`, the
store writes the two slots, each the stored value where `bit` is its slot, and the load back is
the stored value. -/
example : (exec blk3 start3).map (fun r => (r.1.reg .rdx, r.1.mem, r.1.reg .r8)) =
    some (some (.loadx 1 8 (.bin .shl .W32 bit (.lit 4)) 8),
      [⟨1, 0, 8, .ite (.cmp .eq .W64 bit (.lit 0)) (.reg .rsi) (.load 1 0 8)⟩,
        ⟨1, 16, 8, .ite (.cmp .eq .W64 bit (.lit 1)) (.reg .rsi) (.load 1 16 8)⟩],
      some (.reg .rsi)) := by
  rw [blk3_exec]
  rfl

/-- A loaded byte so shifted has no bound by its form: the executor stops at the load. -/
example : (exec [.label "O", ins (.movzx (R .rax .W32) (stk 0 (w := .W8))),
    ins (.shl (R .rax .W32) (.imm8 (.int64 4))), ins (.mov (R .rdx .W64) (.regOrMem (idxd 0))),
    ins (.ret : Operation .W64)] start3).isNone := by
  decide +kernel

/-- info: 'NativeRustcX64.Sym.step1_rep_movsq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step1_rep_movsq

/-- info: 'NativeRustcX64.dfKept_stripZmmsDf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NativeRustcX64.dfKept_stripZmmsDf

/-- info: 'NativeRustcX64.Eventually.dfKept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NativeRustcX64.Eventually.dfKept

end NativeRustcX64.Sym.Test.Small
