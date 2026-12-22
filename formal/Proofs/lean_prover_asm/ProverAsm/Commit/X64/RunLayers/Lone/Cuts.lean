module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure4
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure4

/-!
# `run_layers`' lone-layer closure: its cuts and walks

The closure `s2` of `AdditiveNttF64::run_layers` (`RunLayersClosure4.code`): one block of a lone layer,
`butterfly_interleaved_block` on the block's rows, after copying the block from `src` when there is one.

The regions, from `c10` on:

- `0`, the entry frame (ghost `17`, 56 bytes): the pushes of RBX, R12 to R15, RBP and the return address;
- `1`, the closure's captures (ghost `5`, RDI at the entry, 72 bytes): `self`, `&layer`, `&global`,
  `&block_elems`, `&src`, the buffer's pointer and length, `&block_size_half`, `&num_ntts`;
- `2`, `3`: `memcpy`'s GOT slot and the shuffle table `.LCPI637_0` (labels, ghosts `18`, `19`);
- `4`, the frame (ghost `20`, 296 bytes): the 288 bytes from the 32-aligned RSP and the 8 below them, where
  a call pushes its return address; frame offset `o` is region offset `o + 8`;
- `5` to `12`, the words the captures point to: `layer` (ghost `21`), `global`'s two pointers (`22`),
  `block_elems` (`25`), `src`'s pointer and length (`26`), `block_size_half` (`27`), `num_ntts` (`28`), then
  `sub` (`23`) and `num_blocks` (`24`), which `global` points to. `c10` has the first eleven, whose bases
  are words of the captures; `c11` adds the last two, whose bases are words of `global`'s region;
- `13`, `14` in a loop: the top and the bottom row's words the iteration reads (ghosts `50`, `51` or `72`,
  `73`).

The mul path (twiddle nonzero): `c109` a row's head, `c125` a vector of four lanes, `c168` to `c211` the
row's tail of `num_ntts mod 4` lanes through a zeroed stack vector and four `memcpy`s. The add path (twiddle
zero, `v' = v + u`): `c239` a row's head, `c265` sixteen lanes, `c294` four lanes, `c311` one lane.
-/

namespace ProverAsm.Commit.X64.RunLayers.Lone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Ntt.RunLayersClosure4

set_option Elab.async false

@[expose] public section

def labs : List (Label × Nat) := [(gotLabel "memcpy", 8), (".LCPI637_0", 32)]
def labR : List (Label × Nat) := [(gotLabel "memcpy", 2), (".LCPI637_0", 3)]
def w0 : Nat := 0x6c77415a362d1b00
def w1 : Nat := 0xc3d8eef59982b4af
def tabW : List Write := [⟨3, 0, 8, .lit w0⟩, ⟨3, 8, 8, .lit w1⟩,
  ⟨3, 16, 8, .lit w0⟩, ⟨3, 24, 8, .lit w1⟩]
def gotW : List Write := [⟨2, 0, 8, .label "memcpy"⟩]

def bnds : List (Sym × Nat) :=
  [alignFactAt 4 8 32, alignFactAt 4 72 32, alignFactAt 4 168 32, alignFactAt 4 200 32,
    alignFactAt 4 232 32, alignFact 3 32]

def entry : Cut2 := Cut2.entry 48 [(5, 72)] labs (gotW ++ tabW) 0 [1, 2, 3]

def pushW : List Write :=
  [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 7⟩, ⟨0, 32, 8, .var 15⟩, ⟨0, 24, 8, .var 14⟩,
    ⟨0, 16, 8, .var 13⟩, ⟨0, 8, 8, .var 12⟩, ⟨0, 0, 8, .var 1⟩]

def rs11 : List (Nat × Nat) :=
  [(17, 56), (5, 72), (18, 8), (19, 32), (20, 296), (21, 8), (22, 16), (25, 8), (26, 16), (27, 8),
    (28, 8)]

def rs13 : List (Nat × Nat) := rs11 ++ [(23, 8), (24, 8)]

def cellAl11 : List (Sym × Nat × Int) :=
  [(.load 1 8 8, 5, 0), (.load 1 16 8, 6, 0), (.load 1 24 8, 7, 0), (.load 1 32 8, 8, 0),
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
  regs := [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.rdi, .ptr 1 0), (.r12, .var 4)]
  words := pushW ++ gotW ++ tabW
  bounds := bnds
  aliases := cellAl
  dirty := [(0, 0, 48)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]
  ret := 22

def c22 : Cut2 where
  i := 22
  rs := rs13
  regs := [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.rbx, .ptr 1 0), (.r12, .var 4), (.rax, .var 29)]
  words := pushW ++ gotW ++ tabW
  bounds := bnds
  aliases := cellAl
  dirty := [(0, 0, 48), (4, 0, 296)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]
  ret := 45

def tabL : List Sym := [.lit w0, .lit w1, .lit w0, .lit w1]

/-- The mul path's frame words (region 4 = frame offset + 8). -/
def mulW : List Write :=
  [⟨4, 24, 8, .var 31⟩, ⟨4, 32, 8, .var 42⟩, ⟨4, 48, 8, .var 39⟩, ⟨4, 64, 8, .var 32⟩,
    ⟨4, 112, 8, .var 43⟩, ⟨4, 144, 8, .var 44⟩, ⟨4, 56, 8, .var 45⟩, ⟨4, 136, 8, .var 46⟩,
    ⟨4, 128, 8, .var 33⟩, ⟨4, 120, 8, .var 47⟩, ⟨4, 200, 8, .var 29⟩, ⟨4, 208, 8, .var 29⟩,
    ⟨4, 216, 8, .var 29⟩, ⟨4, 224, 8, .var 29⟩]

def c109 : Cut2 where
  i := 109
  rs := rs13
  regs := [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.rdx, .var 30), (.r14, .var 37), (.rbx, .var 38),
    (.r11, .var 39), (.r13, .var 40), (.r15, .var 41)]
  vregs := [(.mm5, [.var 29, .var 29, .var 29, .var 29]), (.mm6, tabL)]
  words := pushW ++ gotW ++ tabW ++ mulW
  bounds := bnds
  aliases := cellAl
  dirty := [(0, 0, 48), (4, 0, 296)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]
  ret := 168

def rs15 : List (Nat × Nat) := rs13 ++ [(50, 32), (51, 32)]

def c125 : Cut2 where
  i := 125
  rs := rs15
  regs := [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.rdx, .var 30), (.r14, .var 37), (.rbx, .var 38),
    (.r11, .var 39), (.r13, .var 40), (.r15, .var 41), (.rax, .var 48), (.rcx, .var 49),
    (.rdi, .var 52)]
  vregs := [(.mm5, [.var 29, .var 29, .var 29, .var 29]), (.mm6, tabL)]
  words := pushW ++ gotW ++ tabW ++ mulW
  bounds := bnds
  aliases := cellAl ++ [(.bin .add .W64 (.var 37) (.bin .mul .W64 (.var 48) (.lit 8)), 13, 0),
    (.bin .add .W64 (.var 38) (.bin .mul .W64 (.var 48) (.lit 8)), 14, 0)]
  dirty := [(0, 0, 48), (4, 0, 296), (13, 0, 32), (14, 0, 32)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]
  ret := 168

/-- After the tail's first `memcpy` (168): RDX/152(rsp) the row, 32(rsp) the bottom row, 144(rsp) the top
tail, R12 `n & !3`. -/
def tailW1 : List Write := mulW ++ [⟨4, 40, 8, .var 53⟩, ⟨4, 152, 8, .var 54⟩, ⟨4, 160, 8, .var 30⟩]

def c168 : Cut2 where
  i := 168
  rs := rs13
  regs := [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.r12, .var 43), (.rbx, .var 38), (.r14, .var 37),
    (.r13, .var 40), (.r15, .var 41)]
  words := pushW ++ gotW ++ tabW ++ tailW1
  bounds := bnds
  aliases := cellAl
  dirty := [(0, 0, 48), (4, 0, 296)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]
  ret := 180

def tailW2 : List Write := mulW ++ [⟨4, 40, 8, .var 55⟩, ⟨4, 152, 8, .var 54⟩, ⟨4, 160, 8, .var 30⟩,
  ⟨4, 168, 8, .var 56⟩, ⟨4, 176, 8, .var 57⟩, ⟨4, 184, 8, .var 58⟩, ⟨4, 192, 8, .var 59⟩]

def c180 : Cut2 where
  i := 180
  rs := rs13
  regs := [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.r12, .var 45), (.rbx, .var 38), (.r14, .var 37),
    (.r13, .var 40), (.r15, .var 41)]
  words := pushW ++ gotW ++ tabW ++ tailW2
  bounds := bnds
  aliases := cellAl
  dirty := [(0, 0, 48), (4, 0, 296)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]
  ret := 203

def tailW3 : List Write := mulW ++ [⟨4, 40, 8, .var 55⟩, ⟨4, 160, 8, .var 30⟩,
  ⟨4, 168, 8, .var 60⟩, ⟨4, 176, 8, .var 61⟩, ⟨4, 184, 8, .var 62⟩, ⟨4, 192, 8, .var 63⟩,
  ⟨4, 232, 8, .var 64⟩, ⟨4, 240, 8, .var 65⟩, ⟨4, 248, 8, .var 66⟩, ⟨4, 256, 8, .var 67⟩]

def c203 : Cut2 where
  i := 203
  rs := rs13
  regs := [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.r12, .var 45), (.rbx, .var 38), (.r14, .var 37),
    (.r13, .var 40), (.r15, .var 41)]
  words := pushW ++ gotW ++ tabW ++ tailW3
  bounds := bnds
  aliases := cellAl
  dirty := [(0, 0, 48), (4, 0, 296)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]
  ret := 211

def c211 : Cut2 where
  i := 211
  rs := rs13
  regs := [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.rbx, .var 38), (.r14, .var 37),
    (.r13, .var 40), (.r15, .var 41)]
  words := pushW ++ gotW ++ tabW ++ mulW ++ [⟨4, 160, 8, .var 30⟩]
  bounds := bnds
  aliases := cellAl
  dirty := [(0, 0, 48), (4, 0, 296)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]

def c45 : Cut2 where
  i := 45
  rs := rs13
  regs := [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.rbx, .ptr 1 0), (.r12, .var 34), (.r13, .var 29),
    (.r14, .var 35), (.r15, .ptr 7 0)]
  words := pushW ++ gotW ++ tabW
  bounds := bnds
  aliases := cellAl
  dirty := [(0, 0, 48), (4, 0, 296)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]

def addW : List Write := [⟨4, 24, 8, .var 31⟩, ⟨4, 32, 8, .var 43⟩, ⟨4, 48, 8, .var 42⟩, ⟨4, 64, 8, .var 32⟩]

def addRegs : List (Reg64 × Sym) := [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.r10, .var 30), (.rdx, .var 37),
  (.r15, .var 38), (.r8, .var 46), (.r9, .var 39), (.rax, .var 40), (.rcx, .var 41)]

def c239 : Cut2 where
  i := 239
  rs := rs13
  regs := addRegs ++ [(.r11, .var 42)]
  words := pushW ++ gotW ++ tabW ++ addW
  bounds := bnds
  aliases := cellAl
  dirty := [(0, 0, 48), (4, 0, 296)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]

def c265 : Cut2 where
  i := 265
  rs := rs13 ++ [(72, 128), (73, 128)]
  regs := addRegs ++ [(.r14, .var 31), (.rsi, .var 70), (.rdi, .var 71)]
  words := pushW ++ gotW ++ tabW ++ addW
  bounds := bnds
  aliases := cellAl ++ [(.var 70, 13, 96), (.bin .add .W64 (.var 70) (.var 39), 14, 96)]
  dirty := [(0, 0, 48), (4, 0, 296), (14, 0, 128)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13]

def c294 : Cut2 where
  i := 294
  rs := rs13 ++ [(72, 32), (73, 32)]
  regs := addRegs ++ [(.r14, .var 31), (.rbx, .var 74), (.rsi, .var 75), (.rdi, .var 76), (.r11, .var 77)]
  words := pushW ++ gotW ++ tabW ++ addW
  bounds := bnds
  aliases := cellAl ++ [(.bin .add .W64 (.var 76) (.bin .mul .W64 (.var 74) (.lit 8)), 13, 0),
    (.bin .add .W64 (.var 77) (.bin .mul .W64 (.var 74) (.lit 8)), 14, 0)]
  dirty := [(0, 0, 48), (4, 0, 296), (14, 0, 32)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13]

def c311 : Cut2 where
  i := 311
  rs := rs13 ++ [(72, 8), (73, 8)]
  regs := addRegs ++ [(.rbx, .var 80), (.rsi, .var 78), (.rdi, .var 79), (.r11, .var 81)]
  words := pushW ++ gotW ++ tabW ++ addW
  bounds := bnds
  aliases := cellAl ++ [(.bin .add .W64 (.var 78) (.bin .mul .W64 (.var 81) (.lit 8)), 13, 0),
    (.bin .add .W64 (.var 79) (.bin .mul .W64 (.var 81) (.lit 8)), 14, 0)]
  dirty := [(0, 0, 48), (4, 0, 296), (14, 0, 8)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13]

/-- The panic blocks' labels: `slice_index_fail` (`328`, `335`, `340`, `345`, `350`, `360`) and
`panic_fmt` (`355`). A walk stops before each, so that its calls all return to the cut's `ret`. -/
def panics : List Nat := [328, 335, 340, 345, 350, 355, 360]

/-- The cuts the walks stop at. -/
def cuts : List Nat := [10, 11, 109, 125, 239, 265, 294, 311] ++ panics

end

sym_walk w22 := run code (jumpTable code) cuts c22.i c22.S
sym_walk w45 := run code (jumpTable code) cuts c45.i c45.S
sym_walk w109 := run code (jumpTable code) cuts c109.i c109.S
sym_walk w125 := run code (jumpTable code) cuts c125.i c125.S
sym_walk w168 := run code (jumpTable code) cuts c168.i c168.S
sym_walk w180 := run code (jumpTable code) cuts c180.i c180.S
sym_walk w203 := run code (jumpTable code) cuts c203.i c203.S
sym_walk w211 := run code (jumpTable code) cuts c211.i c211.S
sym_walk w239 := run code (jumpTable code) cuts c239.i c239.S
sym_walk w265 := run code (jumpTable code) cuts c265.i c265.S
sym_walk w294 := run code (jumpTable code) cuts c294.i c294.S
sym_walk w311 := run code (jumpTable code) cuts c311.i c311.S

end ProverAsm.Commit.X64.RunLayers.Lone
