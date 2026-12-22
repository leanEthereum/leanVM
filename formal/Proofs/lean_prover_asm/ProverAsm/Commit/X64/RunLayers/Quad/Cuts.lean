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
/-- The shuffle table's lanes. -/
def tabL : List Sym := [.lit w0, .lit w1, .lit w0, .lit w1]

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

/-! ## The setup: `chunks_exact_mut`'s two divisions

From `c36` to the loop head the code keeps the captures (RBX), the buffer (R8, ghost `57`), the
three twiddles (R12, R9, R10, ghosts `29` to `31`), the block's first word `b · block_elems` (R13,
`block_elems` in ghost `54`), `num_ntts` (R14, ghost `56`), the source's block or `0` (RSI, ghost
`35`), and `quarter` (ghost `55`) at `576(%rsp)`. A template holds the words it loads in ghosts: a
load in a template reads the memory at its own cut. It
divides `block_elems` by a slab's words `quarter · num_ntts` (`c78` or `c102`, quotient and remainder
in ghosts `36`, `37`), then a slab's words by `num_ntts` (`c97` or `c116`, ghosts `38`, `39`). The
quotients and remainders only feed `chunks_exact`'s counters, whose checks end in panics. -/

/-- `block_elems`, `quarter`, `num_ntts`, the slab's words `quarter · num_ntts`. -/
def beS : Sym := .var 54
def qS : Sym := .var 55
def nS : Sym := .var 56
def slabS : Sym := .bin .mul .W64 nS qS

/-- The registers the setup keeps. -/
def suRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.rbx, .ptr 1 0), (.r8, .var 57), (.r9, .var 30),
    (.r10, .var 31), (.r12, .var 29), (.r13, .bin .mul .W64 (.var 4) beS), (.r14, nS),
    (.rsi, .var 35), (.rcx, slabS)]

/-- The frame words the setup keeps: the first two twiddles (`112(%rsp)`, `(%rsp)`), `quarter`. -/
def suW : List Write :=
  pushW ++ gotW ++ tabW ++ [⟨4, 120, 8, .var 29⟩, ⟨4, 8, 8, .var 30⟩, ⟨4, 584, 8, qS⟩]

/-- A setup cut at `i`, its own registers `rs`. -/
def suCut (i : Nat) (rs : List (Reg64 × Sym)) : Cut2 where
  i := i
  rs := rs13
  regs := suRegs ++ rs
  words := suW
  bounds := bnds
  aliases := cellAl
  dirty := [(0, 0, 48), (4, 0, 680)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]

/-- At the first division, 64-bit: `block_elems` in RAX and RDI. -/
def c78 : Cut2 := suCut 78 [(.rax, beS), (.rdx, .lit 0), (.rdi, beS)]
/-- At the first division, 32-bit. -/
def c102 : Cut2 := suCut 102 [(.rax, .un .trunc .W32 beS), (.rdx, .lit 0), (.rdi, beS)]
/-- After the first division: quotient and remainder in ghosts `36`, `37`. -/
def c79 : Cut2 := suCut 79 [(.rax, .var 36), (.rdx, .var 37), (.rdi, beS)]
def c103 : Cut2 := suCut 103 [(.rax, .var 36), (.rdx, .var 37), (.rdi, beS)]
/-- At the second division, 64-bit: the slab's words in RAX. -/
def c97 : Cut2 := suCut 97 [(.rax, slabS), (.rdx, .lit 0)]
/-- At the second division, 32-bit. -/
def c116 : Cut2 := suCut 116 [(.rax, .un .trunc .W32 slabS), (.rdx, .lit 0)]
/-- After the second division: quotient and remainder in ghosts `38`, `39`. -/
def c98 : Cut2 := suCut 98 [(.rax, .var 38), (.rdx, .var 39)]
def c117 : Cut2 := suCut 117 [(.rax, .var 38), (.rdx, .var 39)]

/-! ## The loop over the groups of rows

At the loop head `c193`, group `i` (RSI, ghost `41`) next: its four rows in the block (R11, `104(%rsp)`,
R15, `96(%rsp)`; ghosts `42` to `45`), the source's first (`472(%rsp)`, ghost `46`, or `0` without a
source; the others at `584(%rsp)` to `600(%rsp)`, which the code writes only with a source, are not
the template's), `chunks_exact`'s counters (RDI, `568(%rsp)`, `608(%rsp)`,
`624(%rsp)`, `616(%rsp)`; ghosts `40`, `50` to `53`, whose checks end in panics), the twiddles
broadcast in YMM11 to YMM13 and at `192`, `160`, `128(%rsp)`, the shuffle table in YMM14, `8n` at
`632(%rsp)`. -/

/-- The twiddles, each broadcast. -/
def bc (j : Nat) : List Sym := [.var j, .var j, .var j, .var j]

/-- `8n`, a row's bytes. -/
def nS8 : Sym := .bin .mul .W64 nS (.lit 8)

/-- The group's frame words: the third twiddle (`8(%rsp)`), `8n`, the block's rows `1` and `3`,
`chunks_exact`'s counters. -/
def grpW : List Write :=
  [⟨4, 16, 8, .var 31⟩, ⟨4, 640, 8, nS8⟩, ⟨4, 112, 8, .var 43⟩, ⟨4, 104, 8, .var 45⟩,
    ⟨4, 576, 8, .var 50⟩, ⟨4, 616, 8, .var 51⟩, ⟨4, 632, 8, .var 52⟩, ⟨4, 624, 8, .var 53⟩]

/-- The twiddles broadcast in the frame. -/
def bcW : List Write :=
  (List.range 4).flatMap fun t =>
    [⟨4, 200 + 8 * t, 8, .var 29⟩, ⟨4, 168 + 8 * t, 8, .var 30⟩, ⟨4, 136 + 8 * t, 8, .var 31⟩]

/-- The loop's frame words. -/
def loopW : List Write := suW ++ grpW ++ [⟨4, 480, 8, .var 46⟩] ++ bcW

def c193 : Cut2 where
  i := 193
  rs := rs13
  regs := [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.r9, .var 30), (.r10, .var 31), (.r12, .var 29),
    (.r14, nS), (.rdi, .var 40), (.rsi, .var 41), (.r11, .var 42), (.r15, .var 44)]
  vregs := [(.mm11, bc 29), (.mm12, bc 30), (.mm13, bc 31), (.mm14, tabL)]
  words := loopW
  bounds := bnds
  aliases := cellAl
  dirty := [(0, 0, 48), (4, 0, 680)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]

/-! ## Eight lanes at a time

At the inner loop's head `c306`, lane `c` (RDI, ghost `58`) next, with `c + 8 ≤ n`. The group's
frame words, and its index (`312(%rsp)`, ghost `41`), `chunks_exact`'s first counter (`640(%rsp)`,
`40`), the next group's source rows (`472(%rsp)`, `584(%rsp)` to `600(%rsp)`; ghosts `47`, `72` to
`74`) and this group's (`248`, `120`, `240(%rsp)`; ghosts `61` to `63`), and the source's rows `2`
and `3` at lane `c` (RAX, RCX; ghosts `59`, `60`). Without a source the code writes none of the
source's: the templates with a source (`s`) hold the frame's source rows, those without do not.

`c320` (with a source) and `c330` (without) are just before the loads: the block's rows' chunks of
eight words from lane `c` are regions `13` to `16` (ghosts `64` to `67`), the source's regions `17`
to `20` (ghosts `68` to `71`). `c405` (the second stage, twiddle `30`) and `c432` (the third,
twiddle `31`) hold the 32 lanes of YMM0 to YMM7 in ghosts `80` to `111` (`gl`): YMM`2s` and
YMM`2s+1` the chunk of row `s`. -/

/-- The source's rows in the frame: the next group's and this group's. -/
def srcW : List Write :=
  [⟨4, 592, 8, .var 72⟩, ⟨4, 600, 8, .var 73⟩, ⟨4, 608, 8, .var 74⟩, ⟨4, 256, 8, .var 61⟩,
    ⟨4, 128, 8, .var 62⟩, ⟨4, 248, 8, .var 63⟩]

/-- The inner loop's frame words, with a source (`s`) or without. -/
def w306 (s : Bool) : List Write :=
  suW ++ grpW ++ [⟨4, 648, 8, .var 40⟩, ⟨4, 320, 8, .var 41⟩, ⟨4, 480, 8, .var 47⟩] ++
    (if s then srcW else []) ++ bcW

/-- The inner loop's registers. -/
def regs306 : List (Reg64 × Sym) :=
  [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.r9, .var 30), (.r10, .var 31), (.r12, .var 29), (.r14, nS),
    (.r11, .var 42), (.r15, .var 44), (.rbx, .var 46), (.rdi, .var 58), (.rax, .var 59),
    (.rcx, .var 60)]

/-- The twiddles broadcast and the shuffle table. -/
def vr306 : List (RegMm × List Sym) := [(.mm11, bc 29), (.mm12, bc 30), (.mm13, bc 31), (.mm14, tabL)]

def c306 (s : Bool) : Cut2 where
  i := 306
  rs := rs13
  regs := regs306
  vregs := vr306
  words := w306 s
  bounds := bnds
  aliases := cellAl
  dirty := [(0, 0, 48), (4, 0, 680)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]

/-- Row `b`'s chunk at lane `c`. -/
def a8 (b : Nat) : Sym := .bin .add .W64 (.var b) (.bin .mul .W64 (.var 58) (.lit 8))

/-- The block's rows' chunks, regions `13` to `16`. -/
def rsD : List (Nat × Nat) := rs13 ++ [(64, 64), (65, 64), (66, 64), (67, 64)]
def alD : List (Sym × Nat × Int) :=
  cellAl ++ [(a8 42, 13, 0), (a8 43, 14, 0), (a8 44, 15, 0), (a8 45, 16, 0)]

def c320 : Cut2 where
  i := 320
  rs := rsD ++ [(68, 64), (69, 64), (70, 64), (71, 64)]
  regs := regs306
  vregs := vr306
  words := w306 true
  bounds := bnds
  aliases := alD ++ [(a8 46, 17, 0), (a8 61, 18, 0), (a8 62, 19, 0), (.var 59, 19, 0), (a8 63, 20, 0),
    (.var 60, 20, 0)]
  dirty := [(0, 0, 48), (4, 0, 680), (13, 0, 64), (14, 0, 64), (15, 0, 64), (16, 0, 64)]
  labels := labR
  born := [13, 14, 15, 16]
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 17, 18, 19, 20]

def c330 : Cut2 where
  i := 330
  rs := rsD
  regs := regs306
  vregs := vr306
  words := w306 false
  bounds := bnds
  aliases := alD
  dirty := [(0, 0, 48), (4, 0, 680), (13, 0, 64), (14, 0, 64), (15, 0, 64), (16, 0, 64)]
  labels := labR
  born := [13, 14, 15, 16]
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]

/-- Lane `t` of YMM`m`. -/
def gl (m t : Nat) : Sym := .var (80 + 4 * m + t)

def ymmR : List RegMm := [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7]

/-- YMM0 to YMM7 in ghosts. -/
def vrL : List (RegMm × List Sym) :=
  (List.range 8).map fun m => (ymmR.getD m .mm0, (List.range 4).map (gl m))

def c405 (s : Bool) : Cut2 := { c330 with i := 405, vregs := vr306 ++ vrL, words := w306 s }
def c432 (s : Bool) : Cut2 := { c405 s with i := 432 }

/-- The return's block (`.LBB636_183`). -/
def c1431 : Cut2 where
  i := 1431
  rs := rs13
  regs := [(.rbp, .ptr 0 40)]
  words := pushW ++ gotW ++ tabW
  bounds := bnds
  aliases := cellAl
  dirty := [(0, 0, 48), (4, 0, 680)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]

/-- The panic blocks' labels, and the inline `panic_fmt` of `num_ntts = 0` (`109`). -/
def panics : List Nat := [109, 1441, 1447, 1454, 1458, 1464, 1470, 1476, 1482, 1486, 1489, 1496, 1500, 1505]

/-- The cuts the walks stop at. -/
def cuts : List Nat :=
  [10, 11, 24, 30, 36, 78, 79, 97, 98, 102, 103, 116, 117, 193, 229, 306, 320, 330, 405, 432, 1431] ++
    panics

end

end ProverAsm.Commit.X64.RunLayers.Quad
