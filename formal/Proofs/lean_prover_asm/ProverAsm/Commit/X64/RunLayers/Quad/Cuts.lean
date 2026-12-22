module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure3
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure3

/-!
# `run_layers`' radix-4 closure: its cuts

The closure `s1` of `AdditiveNttF64::run_layers` (`RunLayersClosure3.code`): one block of a radix-4
sweep, the block's three twiddles, then `butterfly_interleaved_fused_2layer` on its groups of four
rows, from `src` when there is one.

The regions, from `c10` on, as the lone-layer closure's (`Lone/Cuts.lean`), but for the frame:

- `0`, the entry frame (ghost `17`, 56 bytes): the pushes of RBX, R12 to R15, RBP and the return address;
- `1`, the closure's captures (ghost `5`, RDI at the entry, 72 bytes): `&global`, `self`, `&layer`,
  `&block_elems`, the buffer's pointer and length, `&src`, `&quarter`, `&num_ntts`;
- `2`, `3`: `memcpy`'s GOT slot and the shuffle table `.LCPI636_0` (labels, ghosts `18`, `19`);
- `4`, the frame (ghost `20`, 680 bytes): the 672 bytes from the 32-aligned RSP and the 8 below them,
  where a call pushes its return address; frame offset `o` is region offset `o + 8`;
- `5` to `12`, the words the captures point to: `layer` (ghost `21`), `global`'s two pointers (`22`),
  `block_elems` (`25`), `src`'s pointer and length (`26`), `quarter` (`27`), `num_ntts` (`28`), then
  `sub` (`23`) and `num_blocks` (`24`), which `global` points to.

The twiddles: `twiddle(layer, gb)` (ghost `29`), `twiddle(layer + 1, 2 gb)` (`30`),
`twiddle(layer + 1, 2 gb + 1)` (`31`), with `gb = sub · num_blocks + b` (`33`); `self` (`32`), `&layer`
(`34`) across the calls.
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Ntt.RunLayersClosure3

set_option Elab.async false

@[expose] public section

def labs : List (Label × Nat) := [(gotLabel "memcpy", 8), (".LCPI636_0", 32)]
def labR : List (Label × Nat) := [(gotLabel "memcpy", 2), (".LCPI636_0", 3)]
def w0 : Nat := 0x6c77415a362d1b00
def w1 : Nat := 0xc3d8eef59982b4af
def tabW : List Write := [⟨3, 0, 8, .lit w0⟩, ⟨3, 8, 8, .lit w1⟩,
  ⟨3, 16, 8, .lit w0⟩, ⟨3, 24, 8, .lit w1⟩]
def gotW : List Write := [⟨2, 0, 8, .label "memcpy"⟩]

/-- The frame's 32-byte slots the code reads and writes with `vmovdqa`, and the table. -/
def bnds : List (Sym × Nat) :=
  [alignFactAt 4 8 32, alignFactAt 4 40 32, alignFactAt 4 136 32, alignFactAt 4 168 32,
    alignFactAt 4 200 32, alignFactAt 4 264 32, alignFactAt 4 328 32, alignFactAt 4 360 32,
    alignFactAt 4 392 32, alignFactAt 4 424 32, alignFactAt 4 488 32, alignFactAt 4 520 32,
    alignFact 3 32]

def entry : Cut2 := Cut2.entry 48 [(5, 72)] labs (gotW ++ tabW) 0 [1, 2, 3]

def pushW : List Write :=
  [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 7⟩, ⟨0, 32, 8, .var 15⟩, ⟨0, 24, 8, .var 14⟩,
    ⟨0, 16, 8, .var 13⟩, ⟨0, 8, 8, .var 12⟩, ⟨0, 0, 8, .var 1⟩]

def rs11 : List (Nat × Nat) :=
  [(17, 56), (5, 72), (18, 8), (19, 32), (20, 680), (21, 8), (22, 16), (25, 8), (26, 16), (27, 8),
    (28, 8)]

def rs13 : List (Nat × Nat) := rs11 ++ [(23, 8), (24, 8)]

def cellAl11 : List (Sym × Nat × Int) :=
  [(.load 1 16 8, 5, 0), (.load 1 0 8, 6, 0), (.load 1 24 8, 7, 0), (.load 1 48 8, 8, 0),
    (.load 1 56 8, 9, 0), (.load 1 64 8, 10, 0)]

def cellAl : List (Sym × Nat × Int) := cellAl11 ++ [(.load 6 0 8, 11, 0), (.load 6 8 8, 12, 0)]

/-- After the prologue: the frame realigned (region 4), the words the captures point to. -/
def c10 : Cut2 where
  i := 10
  rs := rs11
  regs := [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.rdi, .ptr 1 0), (.rsi, .var 4)]
  words := pushW ++ gotW ++ tabW
  bounds := bnds
  aliases := cellAl11
  dirty := [(0, 0, 48)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10]

/-- One directive on: `sub` and `num_blocks`, which `global` points to. -/
def c11 : Cut2 where
  i := 11
  rs := rs13
  regs := [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.rdi, .ptr 1 0), (.rsi, .var 4), (.r13, .var 4)]
  words := pushW ++ gotW ++ tabW
  bounds := bnds
  aliases := cellAl
  dirty := [(0, 0, 48)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]
  ret := 24

/-- `sub · num_blocks + b`, the block's index in the domain, as the code computes it (R14). -/
def gbS : Sym := .bin .add .W64 (.var 4) (.bin .mul .W64 (.load 12 0 8) (.load 11 0 8))

/-- The registers the code keeps across the three calls to `twiddle`: the captures (RBX), `b` (R13),
`self` (R12, ghost `32`), the block's index (R14, ghost `33`), `&layer` (R15, ghost `34`). -/
def twRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.rbx, .ptr 1 0), (.r13, .var 4), (.r12, .var 32),
    (.r14, .var 33), (.r15, .var 34)]

/-- The aliases across the calls: the captures', and `&layer` in ghost `34` (R15). -/
def twAl : List (Sym × Nat × Int) := cellAl ++ [(.var 34, 5, 0)]

/-- After the first call: `twiddle(layer, gb)` in RAX (ghost `29`). -/
def c24 : Cut2 where
  i := 24
  rs := rs13
  regs := twRegs ++ [(.rax, .var 29)]
  words := pushW ++ gotW ++ tabW
  bounds := bnds
  aliases := twAl
  dirty := [(0, 0, 48), (4, 0, 680)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]
  ret := 30

/-- After the second call: the first twiddle at `112(%rsp)`, `twiddle(layer + 1, 2 gb)` in RAX (ghost
`30`). -/
def c30 : Cut2 where
  i := 30
  rs := rs13
  regs := twRegs ++ [(.rax, .var 30)]
  words := pushW ++ gotW ++ tabW ++ [⟨4, 120, 8, .var 29⟩]
  bounds := bnds
  aliases := twAl
  dirty := [(0, 0, 48), (4, 0, 680)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]
  ret := 36

/-- After the third call: the second twiddle at `(%rsp)`, `twiddle(layer + 1, 2 gb + 1)` in RAX
(ghost `31`). -/
def c36 : Cut2 where
  i := 36
  rs := rs13
  regs := twRegs ++ [(.rax, .var 31)]
  words := pushW ++ gotW ++ tabW ++ [⟨4, 120, 8, .var 29⟩, ⟨4, 8, 8, .var 30⟩]
  bounds := bnds
  aliases := twAl
  dirty := [(0, 0, 48), (4, 0, 680)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]

/-- The panic blocks' labels. -/
def panics : List Nat := []

/-- The cuts the walks stop at. -/
def cuts : List Nat := [10, 11, 24, 30, 36, 78, 79, 97, 98, 102, 103, 116, 117, 193, 1431] ++ panics

end

end ProverAsm.Commit.X64.RunLayers.Quad
