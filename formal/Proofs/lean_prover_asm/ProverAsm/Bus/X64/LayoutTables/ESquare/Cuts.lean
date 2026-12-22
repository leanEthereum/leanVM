module

public import Elf.X64.Sym.Cfg.At2
public meta import Elf.X64.Sym.Cfg.At2
public import Bridge.ProverX64V3Clmul.Code.Verifier.ESquare
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.ESquare

/-!
# `<verifier::field::E>::square`'s cuts

`square(out, x)` of the pinned assembly (`ProverX64V3Clmul.Verifier.ESquare.code`): no branch, no call, its
memory writes the six pushes and the 24 bytes of `out`. It loads all of `x` before it stores to `out`, so the
two may overlap: `x` is a read-only region of the entry only, and `out` a new region of the cut after the last
load (`ld`, directive 89).

The entry's regions: the frame (region 0, the pushes, 48 bytes below the return address), `x` (region 1, RSI,
read-only) and the constant `.LCPI1161_0` (region 2, base ghost 18, read-only) with its words, 16-byte aligned
(`alignW`). `ld`'s: the frame, the constant (region 1) and `out` (region 2, RDI's ghost 5); the registers that
hold the spread limbs so far, ghosts 19 to 27.
-/

namespace ProverAsm.Bus.X64.LayoutTables.ESquare

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- The constant: its label and size. -/
def labs : List (Label × Nat) := [(".LCPI1161_0", 16)]

/-- The constant's words, in region `r`. -/
def labW (r : Nat) : List Write := [⟨r, 0, 8, .lit 0x5555555555555555⟩, ⟨r, 8, 8, .lit 0x5555555555555555⟩]

/-- `vmovdqa` loads the constant (region `r`): it is 16-byte aligned. -/
def alignW (r : Nat) : List (Sym × Nat) := [alignFactAt r 0 16]

/-- The entry: the frame, `x` and the constant. -/
def entry : Cut2 := Cut2.entry 48 [(4, 24)] labs (labW 2) 0 [1, 2] (alignW 2)

/-- The return address and the pushed callee-saved registers, in the frame. -/
def pushW : List Write :=
  [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 7⟩, ⟨0, 32, 8, .var 15⟩, ⟨0, 24, 8, .var 14⟩,
    ⟨0, 16, 8, .var 13⟩, ⟨0, 8, 8, .var 12⟩, ⟨0, 0, 8, .var 1⟩]

/-- The registers' ghosts at `ld`. -/
def ldRegs : List (Reg64 × Nat) :=
  [(.rbx, 19), (.rsi, 20), (.rbp, 21), (.r10, 22), (.r11, 23), (.r12, 24), (.r13, 25), (.r14, 26), (.r15, 27)]

/-- **After the last load** (directive 89): the masks in RAX, RCX, RDX, R8, R9; `out` in RDI, region 2. -/
def ld : Cut2 where
  i := 89
  rs := [(17, 56), (18, 16), (5, 24)]
  regs := [(.rsp, .ptr 0 0), (.rdi, .ptr 2 0), (.rax, .lit 0x3333333333333333), (.rcx, .lit 0xFFFFFFFF),
      (.rdx, .lit 0x0000FFFF0000FFFF), (.r8, .lit 0x00FF00FF00FF00FF), (.r9, .lit 0x0F0F0F0F0F0F0F0F)] ++
    ldRegs.map fun p => (p.1, .var p.2)
  words := pushW ++ labW 1
  dirty := [(0, 0, 48)]
  labels := [(".LCPI1161_0", 1)]
  ro := [1]
  bounds := alignW 1

end

end ProverAsm.Bus.X64.LayoutTables.ESquare
