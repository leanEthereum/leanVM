module

public import ProverAsm.Witness.X64.Lanes.Tpl
public meta import ProverAsm.Witness.X64.Lanes.Tpl
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.Closure1Closure1
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.Closure1Closure1

/-!
# The walks of the `lanes` closure's commit

After the transpose (`commitAt`), `run`'s `commit` (`Column::write`, `Stream::copy_uninit`) copies the
64 transposed rows (frame offset `96`) to the column's words `D = W + 8·(n·slot + 512·g + 64·w)`:
`memcpy` of the `h` bytes up to the next 64-byte boundary `A`, non-temporal stores of 64 bytes at a
time while they fit, `memcpy` of the rest; then the word loop's or the lane loop's next iteration.
The frame region is the frame from 8 bytes below the aligned RSP (the return address a call pushes):
frame offset `o` is the region's `o + 8`.

- `c1T`, `wC1`: from `commitAt` to the first `memcpy` call (ghosts: RAX `w` 18, R13 30, the slot
  word at `72` 42, the column's words' address 50 and `n` 51, the block `g` 52);
- `c2T`, `wC2`: from its return to the loop's head (`loopAt`) (ghosts: RBX `h` 60, R12 the loop's
  bound 61, R13 `g << 12` 62, the frame words at `24`, `16`, `8`, `672`: 43, 44, 45, 30);
- `cLT`, `wCL`: one iteration of the loop, back to its head or out (`loopOut`), on two 64-byte
  regions, the destination's (ghost 70 its base `A`, 71 the offset) and the source's (72);
- `c3T`, `wC3`: from the loop's exit to the second `memcpy` call (the frame words at `640` and `608`:
  63, 64);
- `c4T`, `wC4`: from its return to the word loop's head (`gatherAt`), the lane loop's head
  (`laneAt`) or the closure's return (region 1 the pushed registers and the return address).
-/

namespace ProverAsm.Witness.X64.Lanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure1Closure1

@[expose] public section

/-- The first `memcpy`'s return. -/
def call1Ret : Nat := 534

/-- The loop's head, `.LClosure1Closure1_37`, and its exit. -/
def loopAt : Nat := 550
def loopOut : Nat := 561

/-- The second `memcpy`'s return. -/
def call2Ret : Nat := 570

/-- The lane loop's head, `.LClosure1Closure1_2`. -/
def laneAt : Nat := 40

/-- The frame region's size: the frame and the 8 bytes below. -/
def fSize : Nat := 1256

/-- `memcpy`'s GOT slot's label. -/
def gotMemcpy : Label := "memcpy@GOTPCREL"

def c1T : Tpl where
  sizes := [fSize, 16, 8, 8]
  ro := [1, 2, 3]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18), (.r13, .var 30), (.rcx, .ptr 1 0)]
  bounds := [alignFactAt 0 8 32]
  aliases := [(.label gotMemcpy, 3, 0)]
  known := [⟨0, 64, 8, .ptr 2 0⟩, ⟨0, 80, 8, .var 42⟩, ⟨3, 0, 8, .label "memcpy"⟩,
    ⟨1, 0, 8, .var 50⟩, ⟨1, 8, 8, .var 51⟩, ⟨2, 0, 8, .var 52⟩]

def c2T : Tpl where
  sizes := [fSize]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 60), (.r12, .var 61), (.r13, .var 62), (.r15, .var 51)]
  bounds := [alignFactAt 0 8 32]
  known := [⟨0, 32, 8, .var 43⟩, ⟨0, 88, 8, .var 50⟩, ⟨0, 24, 8, .var 44⟩, ⟨0, 16, 8, .var 45⟩,
    ⟨0, 680, 8, .var 30⟩]

/-- The destination's 64 bytes at `A + c` and the source's at `S + c`. -/
def dstAddr : Sym := .bin .add .W64 (.var 70) (.var 71)

def cLT : Tpl where
  sizes := [64, 64]
  ro := [1]
  regs := [(.rax, .var 70), (.rcx, .var 71), (.r15, .var 72), (.r12, .var 61)]
  bounds := [alignFact 0 32]
  aliases := [(dstAddr, 0, 0), (.bin .add .W64 (.lit 32) dstAddr, 0, 32),
    (.bin .add .W64 (.var 72) (.var 71), 1, 0)]

def c3T : Tpl where
  sizes := [fSize, 8]
  ro := [1]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 60), (.r12, .var 61)]
  bounds := [alignFactAt 0 8 32]
  aliases := [(.label gotMemcpy, 1, 0)]
  known := [⟨0, 648, 8, .var 63⟩, ⟨0, 616, 8, .var 64⟩, ⟨1, 0, 8, .label "memcpy"⟩]

def c4T : Tpl where
  sizes := [fSize, 56, 2]
  ro := [1, 2]
  regs := [(.rsp, .ptr 0 8), (.r13, .var 30), (.rbp, .ptr 1 40)]
  labels := [(".LCPI214_5", 2)]
  bounds := [alignFactAt 0 8 32]
  known := [⟨0, 32, 8, .var 43⟩, ⟨0, 96, 8, .var 46⟩, ⟨0, 24, 8, .var 44⟩, ⟨0, 16, 8, .var 45⟩,
    ⟨0, 48, 8, .var 47⟩, ⟨2, 0, 2, .lit 255⟩]

end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk wC1 := run code (jumpTable code) [] 508 c1T.S

sym_walk wC2 := run code (jumpTable code) [loopAt] call1Ret c2T.S

sym_walk wCL := run code (jumpTable code) [loopAt, loopOut] loopAt cLT.S

sym_walk wC3 := run code (jumpTable code) [] loopOut c3T.S

sym_walk wC4 := run code (jumpTable code) [gatherAt, laneAt] call2Ret c4T.S

end

end ProverAsm.Witness.X64.Lanes
