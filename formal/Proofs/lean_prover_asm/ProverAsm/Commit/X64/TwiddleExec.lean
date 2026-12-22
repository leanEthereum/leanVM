module

public import Elf.X64.Sym
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Twiddle
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Twiddle

/-!
# `twiddle`'s blocks below `2^24`, run by the symbolic executor (x86-64)

`AdditiveNttF64::twiddle(&self, layer, block)` below `2^24` (`b0`, `b1`, `b2`, `b3`): it pushes R14,
RBX and RAX, computes the row `r = dim + !layer = dim - layer - 1` from the tables' count at
`40(%rdi)`, branches to the subset sum when `block ≥ 2^24` (`b0`) and to the bounds panic when
`r ≥ dim` (`b1`), then reads the row's three byte tables at `32(%rdi) + 6144 r` at the block's three
bytes and XORs them (`b2`), pops and returns (`b3`).

The executor runs them from `entryS`: region 0 the frame, 32 bytes from 24 below the entry's RSP
(the three pushes and the return address), region 1 the tables' buffer and count, 16 bytes at
`32(%rdi)` (RDI at `-32`), region 2 row `r`'s 6144 bytes of byte tables; regions 1 and 2 are only
read. `b2` splits after its first five
instructions (`rowPart`), where RSI holds the row's address (`rowSym`), RAX and RCX the block's
bytes 1 and 0 (`hiSym`, `loSym`), and its last four (`loadPart`) run from `loadS`, which adds the
alias of RSI to region 2 and the bounds of the three byte indices (`topSym` byte 2).
-/

namespace ProverAsm.Commit.X64.Twiddle

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle

@[expose] public section

/-- `b2`'s first five instructions: the row's address and the block's low two bytes. -/
def rowPart : List Directive := b2.take 5

/-- `b2`'s last four instructions: the three loads and their XOR. -/
def loadPart : List Directive := b2.drop 5

/-- At the entry. -/
def entryS : SState := initRo [1, 2] [32, 16, 6144] [(.rsp, .ptr 0 24), (.rdi, .ptr 1 (-32))]

/-- The state `exec ds S` ends in (`S` where it fails). -/
def after (ds : List Directive) (S : SState) : SState :=
  match exec ds S with
  | some (S', _) => S'
  | none => S

/-- The row `dim + !layer`. -/
def tSym : Sym := .bin .add .W64 (.load 1 8 8) (.un .not .W64 (.reg .rsi))

/-- The row's address: the tables' buffer plus `(3 t) << 11`. -/
def rowSym : Sym :=
  .bin .add .W64 (.load 1 0 8) (.bin .shl .W64 (.bin .add .W64 tSym (.bin .mul .W64 tSym (.lit 2))) (.lit 11))

/-- The block's byte 1 (`movzbl %dh, %eax`). -/
def hiSym : Sym := .un (.zext .W8) .W32 (.un (.bytes 1 1) .W64 (.reg .rdx))

/-- The block's byte 0 (`movzbl %dl, %ecx`). -/
def loSym : Sym := .un (.zext .W8) .W32 (.reg .rdx)

/-- The block from byte 2 (`shrq $16, %rdx`). -/
def topSym : Sym := .bin .shr .W64 (.reg .rdx) (.lit 16)

/-- Where `rowPart` ends. -/
def rowS : SState := after rowPart (after b1 (after b0 entryS))

/-- `rowS` with RSI the base of region 2 and the three byte indices below `256`. -/
def loadS : SState :=
  (((rowS.withAlias rowSym 2 0).withBound hiSym 256).withBound loSym 256).withBound topSym 256

end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_part p0 := exec b0 entryS
sym_part p1 := exec b1 (after b0 entryS)
sym_part p2 := exec rowPart (after b1 (after b0 entryS))
sym_part p3 := exec loadPart loadS
sym_part p4 := exec b3 (after loadPart loadS)

public section

theorem after_b0 : after b0 entryS = p0.out := by rw [after, p0.run]
theorem after_b1 : after b1 (after b0 entryS) = p1.out := by rw [after, p1.run]
theorem rowS_eq : rowS = p2.out := by rw [rowS, after, p2.run]
theorem after_load : after loadPart loadS = p3.out := by rw [after, p3.run]

/-- `b0`'s branch: to the subset sum when `block ≥ 2^24`. -/
theorem p0_exit : p0.exit = .cond (.not (.cmp .ult .W64 (.reg .rdx) (.lit 16777216)))
    ".LAdditiveNttF64Twiddle_1" := by decide +kernel

/-- `b1`'s branch: to the bounds panic when the row is not below the tables' count. -/
theorem p1_exit : p1.exit = .cond (.not (.cmp .ult .W64 tSym (.load 1 8 8)))
    ".LAdditiveNttF64Twiddle_24" := by decide +kernel

theorem p2_exit : p2.exit = .fall := by decide +kernel
theorem p3_exit : p3.exit = .fall := by decide +kernel

/-- `b3` returns to the frame's last word. -/
theorem p4_exit : p4.exit = .ret (.load 0 24 8) := by decide +kernel

theorem p2_rsi : p2.out.reg .rsi = some rowSym := by decide +kernel
theorem p2_rax : p2.out.reg .rax = some hiSym := by decide +kernel
theorem p2_rcx : p2.out.reg .rcx = some loSym := by decide +kernel
theorem p2_rdx : p2.out.reg .rdx = some (.reg .rdx) := by decide +kernel

/-- RAX at the return: the XOR of the three byte tables' words. -/
theorem p4_rax : p4.out.reg .rax = some (.bin .xor .W64
    (.bin .xor .W64 (.loadx 2 2048 (.bin .mul .W64 hiSym (.lit 8)) 8)
      (.loadx 2 0 (.bin .mul .W64 loSym (.lit 8)) 8))
    (.loadx 2 4096 (.bin .mul .W64 topSym (.lit 8)) 8)) := by decide +kernel

theorem p4_rsp : p4.out.reg .rsp = some (.ptr 0 32) := by decide +kernel

/-- The writes are the three pushes, the frame's first 24 bytes. -/
theorem p4_mem : p4.out.mem.all (fun w => w.r == 0 && w.off + w.n ≤ 24) = true := by decide +kernel

/-- `b3` restores RBX and R14, and the other callee-saved registers are kept. -/
theorem p4_keeps : keeps entryS p4.out = true := by decide +kernel

end

end ProverAsm.Commit.X64.Twiddle
