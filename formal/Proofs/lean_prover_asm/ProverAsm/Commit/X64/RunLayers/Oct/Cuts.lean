module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# `run_layers`' radix-8 closure: its cuts

The closure `s0` of `AdditiveNttF64::run_layers` (`RunLayersClosure2.code`): one block of a radix-8
sweep, the block's seven twiddles (`radix8`: three calls to `twiddle` and three words of the table's
evaluations), then `butterfly_interleaved_fused_3layer` on its groups of eight rows, from `src` when
there is one.

The regions, from `c10` on, as the radix-4 closure's, but for the frame and the table of
`standard(N)`, which `radix8` reads:

- `0`, the entry frame (ghost `17`, 56 bytes): the pushes of RBX, R12 to R15, RBP and the return address;
- `1`, the closure's captures (ghost `5`, RDI at the entry, 72 bytes): `self`, `&layer`, `&global`,
  `&block_elems`, the buffer's pointer and length, `&src`, `&eighth`, `&num_ntts`;
- `2`, `3`: `memcpy`'s GOT slot and the shuffle table `.LCPI635_0` (labels, ghosts `18`, `19`);
- `4`, the frame (ghost `20`, 1384 bytes): the 1376 bytes from the 32-aligned RSP and the 8 below them,
  where a call pushes its return address; frame offset `o` is region offset `o + 8`;
- `5` to `10`, the words the captures point to: `layer` (ghost `21`), `global`'s two pointers (`22`),
  `block_elems` (`25`), `src`'s pointer and length (`26`), `eighth` (`27`), `num_ntts` (`28`); from
  `c11` on also `sub` (`11`, ghost `23`) and `num_blocks` (`12`, `24`), which `global` points to, and
  the table of `standard(N)` (`13`, ghost `29`, its 48 bytes: the evaluations' `Vec` and the tables'),
  whose base is a word of the captures.

The twiddles: `twiddle(layer, gb)` (ghost `30`), `twiddle(layer + 1, 2 gb)` (`31`),
`twiddle(layer + 2, 4 gb)` (`32`), with `gb = sub · num_blocks + b` (`33`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

def labs : List (Label × Nat) := [(gotLabel "memcpy", 8), (".LCPI635_0", 32)]
def labR : List (Label × Nat) := [(gotLabel "memcpy", 2), (".LCPI635_0", 3)]
def w0 : Nat := 0x6c77415a362d1b00
def w1 : Nat := 0xc3d8eef59982b4af
def tabW : List Write := [⟨3, 0, 8, .lit w0⟩, ⟨3, 8, 8, .lit w1⟩,
  ⟨3, 16, 8, .lit w0⟩, ⟨3, 24, 8, .lit w1⟩]
def gotW : List Write := [⟨2, 0, 8, .label "memcpy"⟩]

/-- The frame's 32-byte slots the code reads and writes with `vmovdqa`, and the table. -/
def bnds : List (Sym × Nat) :=
  [alignFactAt 4 40 32, alignFactAt 4 72 32, alignFactAt 4 104 32, alignFactAt 4 200 32,
    alignFactAt 4 232 32, alignFactAt 4 264 32, alignFactAt 4 296 32, alignFactAt 4 328 32,
    alignFactAt 4 360 32, alignFactAt 4 392 32, alignFactAt 4 520 32, alignFactAt 4 584 32,
    alignFactAt 4 616 32, alignFactAt 4 680 32, alignFactAt 4 712 32, alignFactAt 4 744 32,
    alignFactAt 4 776 32, alignFactAt 4 936 32, alignFactAt 4 968 32, alignFactAt 4 1000 32,
    alignFactAt 4 1096 32, alignFactAt 4 1128 32, alignFactAt 4 1160 32, alignFactAt 4 1192 32,
    alignFactAt 4 1224 32, alignFactAt 4 1256 32, alignFactAt 4 1288 32, alignFactAt 4 1320 32,
    alignFact 3 32]

def entry : Cut2 := Cut2.entry 48 [(5, 72)] labs (gotW ++ tabW) 0 [1, 2, 3]

def pushW : List Write :=
  [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 7⟩, ⟨0, 32, 8, .var 15⟩, ⟨0, 24, 8, .var 14⟩,
    ⟨0, 16, 8, .var 13⟩, ⟨0, 8, 8, .var 12⟩, ⟨0, 0, 8, .var 1⟩]

def rs11 : List (Nat × Nat) :=
  [(17, 56), (5, 72), (18, 8), (19, 32), (20, 1384), (21, 8), (22, 16), (25, 8), (26, 16), (27, 8),
    (28, 8)]

def rs14 : List (Nat × Nat) := rs11 ++ [(23, 8), (24, 8), (29, 48)]

def cellAl11 : List (Sym × Nat × Int) :=
  [(.load 1 8 8, 5, 0), (.load 1 16 8, 6, 0), (.load 1 24 8, 7, 0), (.load 1 48 8, 8, 0),
    (.load 1 56 8, 9, 0), (.load 1 64 8, 10, 0)]

def cellAl : List (Sym × Nat × Int) :=
  cellAl11 ++ [(.load 6 0 8, 11, 0), (.load 6 8 8, 12, 0), (.load 1 0 8, 13, 0)]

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

/-- One instruction on: `sub` and `num_blocks`, which `global` points to, and the table of
`standard(N)`. -/
def c11 : Cut2 where
  i := 11
  rs := rs14
  regs := [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.rdi, .ptr 1 0), (.rsi, .var 4)]
  words := pushW ++ gotW ++ tabW ++ [⟨4, 328, 8, .var 4⟩]
  bounds := bnds
  aliases := cellAl
  dirty := [(0, 0, 48), (4, 0, 1384)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13]
  ret := 66

/-- `sub · num_blocks + b`, the block's index in the domain, as the code computes it (R14). -/
def gbS : Sym := .bin .add .W64 (.var 4) (.bin .mul .W64 (.load 12 0 8) (.load 11 0 8))

/-- `N`, the table's `log_domain_size`, and `layer`. -/
def nS : Sym := .load 13 40 8
def layS : Sym := .load 5 0 8

/-- `N - layer`. -/
def dS : Sym := .bin .sub .W64 nS layS

/-- The rows `radix8` reads: `i = N - layer - 2` and `i' = N - layer - 3`, as the code computes them. -/
def iS : Sym := .bin .add .W64 dS (.lit 18446744073709551614)
def i'S : Sym := .bin .add .W64 (.lit 18446744073709551613) dS

/-- Row `x`'s first word in the table's evaluations, `x · N - x (x - 1) / 2`, as the code computes
it (`x - 1` saturating at `0`). -/
def rowOffS (x : Sym) : Sym :=
  .bin .sub .W64 (.bin .mul .W64 x nS)
    (.bin .shr .W64 (.bin .mul .W64
      (.ite (SBool.cmp .ult .W64 x (.lit 1)).not (.bin .sub .W64 x (.lit 1)) (.lit 0)) x) (.lit 1))

/-- The ghosts the edge to `c66` sets: the block's index (`33`), `layer` (`34`), row `i`'s and row
`i'`'s first words (`35`, `36`), their lengths `N - i` and `N - i'` (`37`, `38`), the evaluations'
pointer (`39`), `self` (`40`). -/
def σ66 : List (Nat × Sym) :=
  [(33, gbS), (34, layS), (35, rowOffS iS), (36, rowOffS i'S), (37, .bin .sub .W64 nS iS),
    (38, .bin .sub .W64 nS i'S), (39, .load 13 8 8), (40, .load 1 0 8)]

/-- The frame words across the calls: row `i`'s first word (`64(%rsp)`), the evaluations' pointer
(`96`), the captures (`224`), `N - i` (`256`), `b` (`320`). -/
def twW : List Write :=
  [⟨4, 72, 8, .var 35⟩, ⟨4, 104, 8, .var 39⟩, ⟨4, 232, 8, .ptr 1 0⟩, ⟨4, 264, 8, .var 37⟩,
    ⟨4, 328, 8, .var 4⟩]

/-- The aliases across the calls: the captures', and `self` in ghost `40` (R12). -/
def twAl : List (Sym × Nat × Int) := cellAl ++ [(.var 40, 13, 0)]

def twRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.r12, .var 40), (.r13, .var 34), (.r14, .var 33),
    (.rbx, .var 38), (.r15, .var 36)]

/-- After the first call: `twiddle(layer, gb)` in RAX (ghost `30`). -/
def c66 : Cut2 where
  i := 66
  rs := rs14
  regs := twRegs ++ [(.rax, .var 30)]
  words := pushW ++ gotW ++ tabW ++ twW
  bounds := bnds
  aliases := twAl
  dirty := [(0, 0, 48), (4, 0, 1384)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13]
  ret := 71

/-- After the second call: the first twiddle at `440(%rsp)`, `twiddle(layer + 1, 2 gb)` in RAX
(ghost `31`). -/
def c71 : Cut2 where
  i := 71
  rs := rs14
  regs := twRegs ++ [(.rax, .var 31)]
  words := pushW ++ gotW ++ tabW ++ twW ++ [⟨4, 448, 8, .var 30⟩]
  bounds := bnds
  aliases := twAl
  dirty := [(0, 0, 48), (4, 0, 1384)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13]
  ret := 78

/-- After the third call: the second twiddle at `(%rsp)`, `twiddle(layer + 2, 4 gb)` in RAX
(ghost `32`). -/
def c78 : Cut2 where
  i := 78
  rs := rs14
  regs := [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.rbx, .var 38), (.r15, .var 36), (.rax, .var 32)]
  words := pushW ++ gotW ++ tabW ++ twW ++ [⟨4, 448, 8, .var 30⟩, ⟨4, 8, 8, .var 31⟩]
  bounds := bnds
  aliases := twAl
  dirty := [(0, 0, 48), (4, 0, 1384)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13]

/-- `b · block_elems`, the block's first word, and `block_elems`, as the code computes them. -/
def startS : Sym := .bin .mul .W64 (.var 4) (.load 7 0 8)
def endS : Sym := .bin .add .W64 (.load 7 0 8) startS

/-- The edge to `c98`: the new regions' bases (`41`, `42`); the block's first word, its end and
`block_elems` (`43` to `45`). -/
def σ98 : List (Nat × Sym) :=
  [(41, .bin .add .W64 (.bin .add .W64 (.var 39) (.bin .mul .W64 (.var 35) (.lit 8))) (.lit 8)),
    (42, .bin .add .W64 (.bin .add .W64 (.var 39) (.bin .mul .W64 (.var 36) (.lit 8))) (.lit 8)),
    (43, startS), (44, endS), (45, .load 7 0 8)]

/-- After the rows' bounds checks: `radix8`'s three words of the table's evaluations are regions,
new here: row `i`'s entry `1` (`14`, ghost `41`) and row `i'`'s entries `1` and `2` (`15`, ghost
`42`), each `8` past the row's first word. -/
def c98 : Cut2 where
  i := 98
  rs := rs14 ++ [(41, 8), (42, 16)]
  regs := [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.rdi, .var 43), (.rsi, .var 44), (.r10, .var 31),
    (.r11, .var 32), (.r12, .var 45), (.r14, .ptr 1 0), (.r15, .var 36)]
  words := pushW ++ gotW ++ tabW ++ twW ++ [⟨4, 448, 8, .var 30⟩, ⟨4, 8, 8, .var 31⟩]
  bounds := bnds
  aliases := twAl ++ [(.bin .add .W64 (.var 39) (.bin .mul .W64 (.var 35) (.lit 8)), 14, -8),
    (.bin .add .W64 (.var 39) (.bin .mul .W64 (.var 36) (.lit 8)), 15, -8)]
  dirty := [(0, 0, 48), (4, 0, 1384)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

/-- The panic blocks' labels: `slice_index_fail` (`3002`, `3006`, `3010`, `3018`) and
`panic_bounds_check` (`3021`, `3025`, `3030`) of the prologue. -/
def panics : List Nat := [3002, 3006, 3010, 3018, 3021, 3025, 3030]

/-- The cuts the walks stop at. -/
def cuts : List Nat := [10, 11, 66, 71, 78, 98] ++ panics

end

end ProverAsm.Commit.X64.RunLayers.Oct
