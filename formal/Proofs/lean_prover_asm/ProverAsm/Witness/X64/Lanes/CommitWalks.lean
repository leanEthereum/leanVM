module

public import ProverAsm.Witness.X64.Lanes.Tpl
public import Elf.X64.Sym.Cfg.Frame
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

- `c1T`, `wC1`: from `commitAt` to the first `memcpy` call (ghosts: RAX `w` 18, R13 30; region 1
  the column's two words, region 2 the block index, at the frame word `56`, region 3 the GOT slot);
- `c2T`, `wC2`: from its return to the loop's head (`loopAt`) (ghosts: RBX `h` 60, R12 the loop's
  bound 61, R13 `g << 12` 62, R15 `n` 51);
- `cLT`, `wCL`: one iteration of the loop, back to its head or out (`loopOut`), on two 64-byte
  regions, the destination's (ghost 70 its base `A`, 71 the offset) and the source's (72);
- `c3T`, `wC3`: from the loop's exit to the second `memcpy` call;
- `c4T`, `wC4`: from its return to the word loop's head (`gatherAt`), the lane loop's head
  (`laneAt`) or the closure's return (region 1 the pushed registers and the return address).

The frame's words are the templates' loads (`fw`), the registers ghosts.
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

/-- The frame word at frame offset `o`, as the commit's templates load it (region 0 from 8 bytes
below RSP). -/
def fw (o : Nat) : Sym := .load 0 (o + 8) 8

def c1T : Tpl where
  sizes := [fSize, 16, 8, 8]
  ro := [1, 2, 3]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18), (.r13, .var 30), (.rcx, .ptr 1 0)]
  aliases := [(.label gotMemcpy, 3, 0), (fw 56, 2, 0)]
  known := [⟨3, 0, 8, .label "memcpy"⟩]

def c2T : Tpl where
  sizes := [fSize]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 60), (.r12, .var 61), (.r13, .var 62), (.r15, .var 51)]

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
  aliases := [(.label gotMemcpy, 1, 0)]
  known := [⟨1, 0, 8, .label "memcpy"⟩]

def c4T : Tpl where
  sizes := [fSize, 56, 2]
  ro := [1, 2]
  regs := [(.rsp, .ptr 0 8), (.r13, .var 30), (.rbp, .ptr 1 40)]
  labels := [(".LCPI214_5", 2)]
  known := [⟨2, 0, 2, .lit 255⟩]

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

/-! ## The leaves

The leaves' registers and writes, as symbolic values, checked here where the walks' states are
defined. -/

@[expose] public section

/-- `-64`, the mask of a 64-byte alignment. -/
def M64 : Nat := 18446744073709551552

def gS' : Sym := .bin .shl .W64 (.load 2 0 8) (.lit 12)
def rowS : Sym :=
  .bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.bin .mul .W64 (.load 1 8 8) (.load 0 80 8)) (.lit 8))
def baseS : Sym := .bin .add .W64 gS' rowS
def wS9 : Sym := .bin .shl .W64 (.var 18) (.lit 9)
/-- The destination. -/
def dS : Sym := .bin .add .W64 baseS wS9
/-- Its distance to the next 64-byte boundary. -/
def hS : Sym := .bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.lit 63) (.bin .add .W64 wS9 baseS)) (.lit M64)) dS
def tS : Sym := .bin .sub .W64 (.lit 512) hS
/-- The loop's bound. -/
def bS : Sym := .bin .and .W32 tS (.lit M64)

/-- The aligned destination, as `wC2` computes it. -/
def aS : Sym :=
  .bin .and .W64 (.bin .add .W64 (.bin .mul .W64 (.load 0 24 8) (.var 51))
    (.bin .add .W64 (.var 62) (.bin .add .W64 (.load 0 88 8) (.load 0 32 8)))) (.lit M64)
/-- The source of the aligned chunks. -/
def svS : Sym :=
  .bin .add .W64 (.load 0 680 8) (.bin .sub .W64 (.bin .sub .W64
    (.bin .add .W64 aS (.bin .mul .W64 (.var 51) (.load 0 16 8))) (.load 0 88 8)) (.var 62))

def orS : Sym := .bin .or .W64 (.var 61) (.var 60)

end

public theorem wC1_regs : wC1.S0.reg .rdi = some dS ∧ wC1.S0.reg .rsi = some (.ptr 0 104) ∧
    wC1.S0.reg .rdx = some hS ∧ wC1.S0.reg .rbx = some hS ∧ wC1.S0.reg .r12 = some bS ∧
    wC1.S0.reg .r13 = some gS' ∧ wC1.S0.reg .r15 = some (.load 1 8 8) ∧
    wC1.S0.reg .rsp = some (.ptr 0 0) ∧ wC1.S0.reg .rbp = some (.reg .rbp) ∧
    wC1.S0.reg .r14 = some (.reg .r14) := by decide +kernel

public theorem wC1_mem : wC1.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 648, 8, dS⟩, ⟨0, 616, 8, tS⟩,
    ⟨0, 680, 8, .var 30⟩, ⟨0, 88, 8, .load 1 0 8⟩] := by decide +kernel

public theorem wC2_regs : wC2.S0.reg .rax = some aS ∧ wC2.S0.reg .r15 = some svS ∧
    wC2.S0.reg .rcx = some (.lit 0) ∧ wC2.S0.reg .r12 = some (.var 61) ∧
    wC2.S0.reg .rbx = some (.var 60) ∧ wC2.S0.reg .r13 = some (.load 0 680 8) ∧
    wC2.S0.reg .rsp = some (.ptr 0 8) ∧ wC2.S0.reg .rbp = some (.reg .rbp) ∧
    wC2.S0.reg .r14 = some (.reg .r14) ∧ wC2.S0.mem = [] := by decide +kernel

public theorem wC3_regs : wC3.S0.reg .rdi = some (.bin .add .W64 orS (.load 0 648 8)) ∧
    wC3.S0.reg .rsi = some (.bin .add .W64 (.lit 96) (.bin .add .W64 (.ptr 0 8) orS)) ∧
    wC3.S0.reg .rdx = some (.bin .and .W32 (.load 0 616 8) (.lit 63)) ∧
    wC3.S0.reg .rsp = some (.ptr 0 0) ∧ wC3.S0.reg .r13 = some (.reg .r13) ∧
    wC3.S0.reg .rbp = some (.reg .rbp) ∧ wC3.S0.reg .r14 = some (.reg .r14) ∧
    wC3.S0.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel

public theorem wC1_lim : writesWithin wC1.S0 [(0, 0, 8), (0, 88, 96), (0, 616, 688)] = true := by
  decide +kernel

public theorem wC1_w88 : ∀ i < 8, findWrite 0 (88 + i) wC1.S0.mem = some (.load 1 0 8, i) := by
  decide +kernel
public theorem wC1_w680 : ∀ i < 8, findWrite 0 (680 + i) wC1.S0.mem = some (.var 30, i) := by
  decide +kernel
public theorem wC1_w648 : ∀ i < 8, findWrite 0 (648 + i) wC1.S0.mem = some (dS, i) := by
  decide +kernel
public theorem wC1_w616 : ∀ i < 8, findWrite 0 (616 + i) wC1.S0.mem = some (tS, i) := by
  decide +kernel

public theorem wCL_bytes : ∀ i < 64, findWrite 0 i wCL.S0.mem = some (.load 1 (8 * (i / 8)) 8, i % 8) := by
  decide +kernel

public theorem wCL_regs : wCL.S0.reg .rcx = some (.bin .add .W64 (.lit 64) (.var 71)) ∧
    ∀ r ∈ allRegs, r ≠ .rcx → r ≠ .rdx → wCL.S0.reg r = cLT.S.reg r := by
  decide +kernel

public theorem wCL_within : writesWithin wCL.S0 [(0, 0, 64)] = true := by decide +kernel

/-- The back edge's leaf to the word loop's head: RAX the frame word `88` (`w + 1`), R13 `512` less,
the frame word `24` `512` more, YMM9 the mask. -/
public theorem wC4_S0 : wC4.S0.reg .rax = some (.load 0 96 8) ∧ wC4.S0.reg .rsp = some (.ptr 0 8) ∧
    wC4.S0.reg .rbp = some (.ptr 1 40) ∧
    wC4.S0.reg .r13 = some (.bin .add .W64 (.lit 18446744073709551104) (.var 30)) ∧
    wC4.S0.reg .r14 = some (.reg .r14) ∧
    wC4.S0.vreg .mm9 = some [.lit mask8, .lit mask8, .lit mask8, .lit mask8] ∧
    writesWithin wC4.S0 [(0, 32, 40)] = true ∧
    (∀ i < 8, findWrite 0 (32 + i) wC4.S0.mem = some (.bin .add .W64 (.lit 512) (.load 0 32 8), i)) := by
  decide +kernel

/-- The back edge's leaf to the lane loop's head: RAX the frame word `40` (`l + 1`), the frame
words `8`, `16` and `24` stepped, YMM9 the mask. -/
public theorem wC4_S1 : wC4.S1.reg .rax = some (.load 0 48 8) ∧ wC4.S1.reg .rsp = some (.ptr 0 8) ∧
    wC4.S1.reg .rbp = some (.ptr 1 40) ∧
    wC4.S1.vreg .mm9 = some [.lit mask8, .lit mask8, .lit mask8, .lit mask8] ∧
    writesWithin wC4.S1 [(0, 16, 40)] = true ∧
    (∀ i < 8, findWrite 0 (16 + i) wC4.S1.mem =
      some (.bin .add .W64 (.lit 18446744073709551608) (.load 0 16 8), i)) ∧
    (∀ i < 8, findWrite 0 (24 + i) wC4.S1.mem = some (.bin .add .W64 (.lit 8) (.load 0 24 8), i)) := by
  decide +kernel

/-- The return's leaf: the pushed registers popped. -/
public theorem wC4_S2 : wC4.S2.reg .rsp = some (.ptr 1 56) ∧ wC4.S2.reg .rbx = some (.load 1 0 8) ∧
    wC4.S2.reg .r12 = some (.load 1 8 8) ∧ wC4.S2.reg .r13 = some (.load 1 16 8) ∧
    wC4.S2.reg .r14 = some (.load 1 24 8) ∧ wC4.S2.reg .r15 = some (.load 1 32 8) ∧
    wC4.S2.reg .rbp = some (.load 1 40 8) ∧ writesWithin wC4.S2 [(0, 16, 40)] = true := by
  decide +kernel

end ProverAsm.Witness.X64.Lanes
