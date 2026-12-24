module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2
public import ProverAsm.Commit.X64.RunLayers.Cuts
public meta import ProverAsm.Commit.X64.RunLayers.Cuts
public import ProverAsm.Commit.X64.RunLayers.Lanes
public meta import ProverAsm.Commit.X64.RunLayers.Lanes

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

def labR : List (Label × Nat) := labROf ".LCPI635_0"

/-- The frame's 32-byte slots the code reads and writes with `vmovdqa`. -/
def slots : List Nat :=
  [40, 72, 104, 200, 232, 264, 296, 328, 360, 392, 520, 584, 616, 680, 712, 744, 776, 936, 968,
    1000, 1096, 1128, 1160, 1192, 1224, 1256, 1288, 1320]

def bnds : List (Sym × Nat) := bndsOf slots

abbrev entry : Cut2 := entryOf ".LCPI635_0"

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

/-! ## The setup: `chunks_exact_mut`'s two divisions

From `c98` to the loop head the code keeps the buffer (R8, ghost `49`), the source's block or `0`
(RBX, `46`), `num_ntts` (R14, `47`), the block's first word `b · block_elems` (RDI, `43`), the
twiddles: `twiddle(layer, gb)` (R15, `30`), `radix8`'s three words of the table (R9, `24(%rsp)`,
`504(%rsp)`; ghosts `50` to `52`), `twiddle(layer + 1, 2 gb)` (R10, `31`), `twiddle(layer + 2, 4 gb)`
(R11, `32`); and `eighth` (`48`) at `824(%rsp)`. It divides `block_elems` (R12, `45`) by a slab's
words `eighth · num_ntts` (RCX; `c135` or `c167`, quotient and remainder in ghosts `53`, `54`), then a
slab's words by `num_ntts` (`c162` or `c181`, ghosts `55`, `56`). The quotients and remainders only
feed `chunks_exact`'s counters, whose checks end in panics. -/

/-- `num_ntts`, `eighth`, the slab's words `eighth · num_ntts`. -/
def nnS : Sym := .var 47
def eS : Sym := .var 48
def slabS : Sym := .bin .mul .W64 nnS eS

/-- The registers the setup keeps. -/
def suRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.rbx, .var 46), (.rdi, .var 43), (.r8, .var 49),
    (.r9, .var 50), (.r10, .var 31), (.r11, .var 32), (.r14, nnS), (.r15, .var 30), (.rcx, slabS)]

/-- The frame words the setup keeps: the twiddles (`440(%rsp)`, `(%rsp)`), `radix8`'s words of the
table (`24(%rsp)`, `504(%rsp)`), `eighth` (`824(%rsp)`). -/
def suW : List Write :=
  pushW ++ gotW ++ tabW ++ twW ++
    [⟨4, 448, 8, .var 30⟩, ⟨4, 8, 8, .var 31⟩, ⟨4, 32, 8, .var 51⟩, ⟨4, 512, 8, .var 52⟩,
      ⟨4, 832, 8, eS⟩]

/-- A setup cut at `i`, its own registers `rs`. -/
def suCut (i : Nat) (rs : List (Reg64 × Sym)) : Cut2 where
  i := i
  rs := rs14
  regs := suRegs ++ rs
  words := suW
  bounds := bnds
  aliases := cellAl
  dirty := [(0, 0, 48), (4, 0, 1384)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13]

/-- At the first division, 64-bit: `block_elems` in RAX and R12. -/
def c135 : Cut2 := suCut 135 [(.rax, .var 45), (.rdx, .lit 0), (.r12, .var 45)]
/-- At the first division, 32-bit. -/
def c167 : Cut2 := suCut 167 [(.rax, .un .trunc .W32 (.var 45)), (.rdx, .lit 0), (.r12, .var 45)]
/-- After the first division: quotient and remainder in ghosts `53`, `54`. -/
def c136 : Cut2 := suCut 136 [(.rax, .var 53), (.rdx, .var 54), (.r12, .var 45)]
def c168 : Cut2 := suCut 168 [(.rax, .var 53), (.rdx, .var 54), (.r12, .var 45)]
/-- At the second division, 64-bit: the slab's words in RAX. -/
def c162 : Cut2 := suCut 162 [(.rax, slabS), (.rdx, .lit 0)]
/-- At the second division, 32-bit. -/
def c181 : Cut2 := suCut 181 [(.rax, .un .trunc .W32 slabS), (.rdx, .lit 0)]
/-- After the second division: quotient and remainder in ghosts `55`, `56`. -/
def c163 : Cut2 := suCut 163 [(.rax, .var 55), (.rdx, .var 56)]
def c182 : Cut2 := suCut 182 [(.rax, .var 55), (.rdx, .var 56)]

/-! ## The loop over the groups of rows

At the loop head `c302`, group `i` (RCX, ghost `57`) next: its eight rows in the block (ghosts `60`
to `67`: `184(%rsp)` to `152(%rsp)`, R12, `144(%rsp)`, `136(%rsp)`), the source's row `0` or `0`
(RBX, `59`; with a source the others at `832(%rsp)` to `880(%rsp)`, which the code writes only
then, are not the template's), `chunks_exact`'s counters (RDX, `816(%rsp)`, `904(%rsp)` to
`888(%rsp)`, `1064(%rsp)` to `1040(%rsp)`; ghosts `58`, `68` to `75`, whose checks end in panics),
the seven twiddles broadcast at `1312(%rsp)` down to `1120(%rsp)`, `t0`, `a`, `c`, `d` in R15, R10,
R11, R9, `d` and `c` at `8(%rsp)` and `16(%rsp)`, `c + e0` at `920(%rsp)`, `8n` at `1072(%rsp)`. -/

/-- A slab's bytes. -/
def slab8 : Sym := .bin .mul .W64 slabS (.lit 8)

/-- `x` plus `s` slabs. -/
def plusSlabs (x : Sym) : Nat → Sym
  | 0 => x
  | s + 1 => .bin .add .W64 (plusSlabs x s) slab8

/-- The block's first row, as the setup computes it. -/
def blkS : Sym := .bin .add .W64 (.var 49) (.bin .mul .W64 (.var 43) (.lit 8))

/-- `chunks_exact`'s counter, as the setup computes it. -/
def cntS : Sym := .bin .sub .W64 slabS (.var 56)

/-- The derived twiddles: `a + d`, `c + e0`, `c + e1`, `c + e0 + e1`. -/
def adS : Sym := .bin .xor .W64 (.var 50) (.var 31)
def ce0S : Sym := .bin .xor .W64 (.var 51) (.var 32)
def ce1S : Sym := .bin .xor .W64 (.var 52) (.var 32)
def ce01S : Sym := .bin .xor .W64 ce0S (.var 52)

/-- The loop's fixed frame words: `d`, `c`, `8n`, `c + e0`. -/
def fixW : List Write :=
  [⟨4, 16, 8, .var 50⟩, ⟨4, 24, 8, .var 32⟩, ⟨4, 1080, 8, .bin .mul .W64 nnS (.lit 8)⟩,
    ⟨4, 928, 8, ce0S⟩]

/-- The seven twiddles, each broadcast. -/
def bcW : List Write :=
  (List.range 4).flatMap fun t =>
    [⟨4, 1320 + 8 * t, 8, .var 30⟩, ⟨4, 1288 + 8 * t, 8, .var 31⟩, ⟨4, 1224 + 8 * t, 8, adS⟩,
      ⟨4, 1256 + 8 * t, 8, .var 32⟩, ⟨4, 1192 + 8 * t, 8, ce0S⟩, ⟨4, 1160 + 8 * t, 8, ce1S⟩,
      ⟨4, 1128 + 8 * t, 8, ce01S⟩]

/-- The group's rows and the counters. -/
def grpW : List Write :=
  [⟨4, 192, 8, .var 60⟩, ⟨4, 184, 8, .var 61⟩, ⟨4, 176, 8, .var 62⟩, ⟨4, 168, 8, .var 63⟩,
    ⟨4, 160, 8, .var 64⟩, ⟨4, 152, 8, .var 66⟩, ⟨4, 144, 8, .var 67⟩,
    ⟨4, 824, 8, .var 68⟩, ⟨4, 912, 8, .var 69⟩, ⟨4, 904, 8, .var 70⟩, ⟨4, 896, 8, .var 71⟩,
    ⟨4, 1072, 8, .var 72⟩, ⟨4, 1064, 8, .var 73⟩, ⟨4, 1056, 8, .var 74⟩, ⟨4, 1048, 8, .var 75⟩]

/-- The loop's frame words. -/
def loopW : List Write :=
  pushW ++ gotW ++ tabW ++
    [⟨4, 448, 8, .var 30⟩, ⟨4, 8, 8, .var 31⟩, ⟨4, 32, 8, .var 51⟩, ⟨4, 512, 8, .var 52⟩,
      ⟨4, 832, 8, eS⟩] ++ fixW ++ bcW ++ grpW

/-- `x` less `num_ntts`. -/
def subN (x : Nat) : Sym := .bin .sub .W64 (.var x) nnS

/-- `x`, `n` words on. -/
def plusN (x : Sym) : Sym := .bin .add .W64 x (.bin .mul .W64 nnS (.lit 8))

def c302 : Cut2 where
  i := 302
  rs := rs14
  regs := [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.rcx, .var 57), (.rdx, .var 58), (.rbx, .var 59),
    (.r12, .var 65), (.r14, nnS), (.r10, .var 31), (.r11, .var 32), (.r15, .var 30), (.r9, .var 50)]
  words := loopW
  bounds := bnds
  aliases := cellAl
  dirty := [(0, 0, 48), (4, 0, 1384)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13]

/-! ## A group's lanes

From the group's head the code keeps the group's index at `568(%rsp)` (ghost `57`), `chunks_exact`'s
first counter less `n` at `1080(%rsp)` (`58`), and the source's next row `0` at `912(%rsp)` (`93`; `0`
without a source). With a source (`s`) it also keeps the group's source rows `1` to `7` at `496(%rsp)`
down to `448(%rsp)` (ghosts `79` to `85`) and the next group's at `832(%rsp)` to `880(%rsp)` (`86` to
`92`). The inner loop's head `c492` (`.LBB635_54`) has lane `c` (RDI, ghost `76`) next with
`c + 8 ≤ n`, and with a source rows `6` and `7` at lane `c` in RAX and RCX (`77`, `78`); the tail's head
`c367` (`.LBB635_48`) has lane `c` in R13; `c287` (`.LBB635_345`) is the group done. -/

/-- The source's rows in the frame: the group's and the next group's. -/
def srcW : List Write :=
  (List.range 7).map (fun j => ⟨4, 504 - 8 * j, 8, .var (79 + j)⟩) ++
    (List.range 7).map fun j => ⟨4, 840 + 8 * j, 8, .var (86 + j)⟩

/-- A group's frame words, with a source (`s`) or without. -/
def lnW (s : Bool) : List Write :=
  loopW ++ [⟨4, 576, 8, .var 57⟩, ⟨4, 1088, 8, .var 58⟩, ⟨4, 920, 8, .var 93⟩] ++
    (if s then srcW else [])

/-- The registers a group's cuts keep. -/
def lnRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.rbx, .var 59), (.r12, .var 65), (.r14, nnS),
    (.r10, .var 31), (.r11, .var 32), (.r15, .var 30), (.r9, .var 50)]

/-- A group's cut at `i`, its own registers `rs`. -/
def lnCut (i : Nat) (s : Bool) (rs : List (Reg64 × Sym)) : Cut2 where
  i := i
  rs := rs14
  regs := lnRegs ++ rs
  words := lnW s
  bounds := bnds
  aliases := cellAl
  dirty := [(0, 0, 48), (4, 0, 1384)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13]

/-- The registers of lane `c`'s cuts: lane `c`, `e0`; with a source its rows `6` and `7` at lane `c`. -/
def lnR (s : Bool) : List (Reg64 × Sym) :=
  [(.rdi, .var 76), (.r8, .var 51)] ++ if s then [(.rax, .var 77), (.rcx, .var 78)] else []

def c492 (s : Bool) : Cut2 := lnCut 492 s (lnR s)

/-- The tail's head; its walk calls `memcpy` for half-row `0`, which returns at `1009` (`1040`
without a source). -/
def c367 (s : Bool) : Cut2 :=
  { lnCut 367 s [(.r13, .var 76), (.r8, .var 51)] with ret := if s then 1009 else 1040 }

/-- The group done: RBX, which the tail's stores take and the next group reloads, not kept. -/
def c287 (s : Bool) : Cut2 :=
  { lnCut 287 s [(.rcx, .var 57)] with regs := lnRegs.filter (·.1 != .rbx) ++ [(.rcx, .var 57)] }

/-! ## Eight lanes

At `c540` (`.LBB635_349`, without a source) and `c515` (with one) the code loads lane `c`'s eight
words of the group's eight rows: the block's rows' chunks are regions `14` to `21` (ghosts `94` to
`101`), born and written by the stores; the source's, read-only, `22` to `29` (`102` to `109`).
From the loads to the stores the cuts `c569` … `c458` sit where the paths over the seven twiddles'
tests merge; each holds the words its walk reads, each in a YMM register or a frame slot: row `j`'s
lanes `c + 4h …` made by the schedule's `m`-th butterfly in ghosts `gh 200 m j h t`
(`RunLayers/Lanes`). -/

/-- Row `b`'s chunk at lane `c`. -/
def a8 (b : Nat) : Sym := .bin .add .W64 (.var b) (.bin .mul .W64 (.var 76) (.lit 8))

/-- The block's rows' chunks, regions `14` to `21`; the source's, `22` to `29`. -/
def blkC : List (Nat × Nat) := (List.range 8).map fun j => (94 + j, 64)
def srcC : List (Nat × Nat) := (List.range 8).map fun j => (102 + j, 64)
def blkAl : List (Sym × Nat × Int) := (List.range 8).map fun j => (a8 (60 + j), 14 + j, 0)
def srcAl : List (Sym × Nat × Int) :=
  [(a8 59, 22, 0)] ++ (List.range 7).map (fun j => (a8 (79 + j), 23 + j, 0)) ++
    [(.var 77, 28, 0), (.var 78, 29, 0)]
def chunkD : List (Nat × Nat × Nat) := (List.range 8).map fun j => (14 + j, 0, 64)

/-- A cut of lane `c`'s chunks at `i`. -/
def chCut (i : Nat) (s : Bool) : Cut2 :=
  { lnCut i s (lnR s) with
    rs := rs14 ++ blkC
    aliases := cellAl ++ blkAl
    dirty := [(0, 0, 48), (4, 0, 1384)] ++ chunkD
    born := (List.range 8).map (14 + ·) }

/-- The chunks' regions, their aliases, the read-only regions: with a source (`true`) also the
source's. -/
def chX : Bool → List (Nat × Nat)
  | false => blkC
  | true => blkC ++ srcC
def chAl : Bool → List (Sym × Nat × Int)
  | false => blkAl
  | true => blkAl ++ srcAl
def chRo : Bool → List Nat
  | false => [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13]
  | true => [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13] ++ (List.range 8).map (22 + ·)

/-- Before the loads, with a source (`c515`) or without (`c540`). -/
def ldCut (i : Nat) (s : Bool) : Cut2 :=
  { chCut i s with rs := rs14 ++ chX s, aliases := cellAl ++ chAl s, ro := chRo s }

def c540 : Cut2 := ldCut 540 false
def c515 : Cut2 := ldCut 515 true

def ymmR : List RegMm :=
  [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13, .mm14, .mm15]

/-- A lane cut's YMM registers, each `(n, m, j, h)`: YMM`n` holds `gh 200 m j h`. -/
def laneVR (Y : List (Nat × Nat × Nat × Nat)) : List (RegMm × List Sym) :=
  Y.map fun (n, m, j, h) => (ymmR.getD n .mm0, (List.range 4).map fun t => .var (gh 200 m j h t))

/-- A lane cut's frame slots, each `(o, m, j, h)`: `o(%rsp)` holds `gh 200 m j h`. -/
def laneW (F : List (Nat × Nat × Nat × Nat)) : List Write :=
  F.flatMap fun (o, m, j, h) => (List.range 4).map fun t => ⟨4, o + 8 + 8 * t, 8, .var (gh 200 m j h t)⟩

/-- A lane cut's entries. -/
def laneL (Y F : List (Nat × Nat × Nat × Nat)) : List (Nat × Nat × Nat) := (Y ++ F).map (·.2)

/-- A lane cut at `i`: its registers `Y`, its frame slots `F`. -/
def stCut (i : Nat) (s : Bool) (Y F : List (Nat × Nat × Nat × Nat)) : Cut2 :=
  { chCut i s with vregs := laneVR Y, words := lnW s ++ laneW F }

/-- **The edge into a lane cut** with the registers `Y` and the frame slots `F`: their ghosts the
words the walk's leaf `Sy` leaves there, written or kept. -/
def laneσ (Y F : List (Nat × Nat × Nat × Nat)) (Sy : SState) : List (Nat × Sym) :=
  Y.flatMap (fun (n, m, j, h) => (List.range 4).map fun t =>
      (gh 200 m j h t, ((Sy.vregs.lookup (ymmR.getD n .mm0)).getD []).getD t (.lit 0))) ++
    F.flatMap fun (o, m, j, h) => (List.range 4).map fun t =>
      (gh 200 m j h t, match findWrite 4 (o + 8 + 8 * t) (Sy.mem ++ Sy.known) with
        | some (v, 0) => v
        | _ => .lit 0)

/-- The twiddles' words, as the code broadcasts them: `t0`, `a`, `a + d`, `c`, `c + e0`, `c + e1`,
`c + e0 + e1`. -/
def twS (k : Nat) : Sym := [.var 30, .var 31, adS, .var 32, ce0S, ce1S, ce01S].getD k (.lit 0)

/-- Each lane cut's YMM registers `y…` and frame slots `f…`, read off the paths' symbolic runs. -/
def y695 : List (Nat × Nat × Nat × Nat) :=
  [(0, 2, 1, 0), (1, 3, 2, 0), (2, 3, 2, 1), (6, 4, 7, 0), (7, 1, 0, 1), (10, 2, 1, 1),
    (13, 4, 3, 0)]
def f695 : List (Nat × Nat × Nat × Nat) :=
  [(64, 0, 5, 1), (192, 3, 6, 0), (224, 0, 4, 1), (256, 2, 5, 0), (288, 3, 6, 1), (320, 4, 3, 1),
    (352, 4, 7, 1), (384, 1, 0, 0), (608, 0, 4, 0)]
def y770 : List (Nat × Nat × Nat × Nat) :=
  [(0, 2, 1, 0), (1, 3, 2, 0), (2, 3, 2, 1), (6, 4, 7, 0), (7, 1, 0, 1), (10, 2, 1, 1),
    (13, 4, 3, 0)]
def f770 : List (Nat × Nat × Nat × Nat) :=
  [(64, 0, 5, 1), (192, 3, 6, 0), (224, 0, 4, 1), (256, 2, 5, 0), (288, 3, 6, 1), (320, 4, 3, 1),
    (352, 4, 7, 1), (384, 1, 0, 0), (608, 0, 4, 0)]
def y776 : List (Nat × Nat × Nat × Nat) :=
  [(0, 6, 1, 0), (1, 3, 2, 0), (2, 3, 2, 1), (6, 4, 7, 0), (7, 1, 0, 1), (8, 1, 0, 0), (9, 5, 0, 1),
    (10, 2, 1, 1), (13, 6, 3, 0), (15, 6, 1, 1)]
def f776 : List (Nat × Nat × Nat × Nat) :=
  [(64, 0, 5, 1), (96, 5, 0, 0), (192, 3, 6, 0), (224, 0, 4, 1), (256, 2, 5, 0), (288, 3, 6, 1),
    (320, 4, 3, 1), (352, 4, 7, 1), (608, 0, 4, 0)]
def y855 : List (Nat × Nat × Nat × Nat) :=
  [(0, 6, 1, 0), (1, 3, 2, 0), (2, 3, 2, 1), (8, 8, 5, 1), (9, 5, 0, 1), (11, 7, 4, 0),
    (12, 7, 4, 1), (13, 6, 3, 0), (15, 6, 1, 1)]
def f855 : List (Nat × Nat × Nat × Nat) :=
  [(64, 8, 7, 0), (96, 5, 0, 0), (192, 3, 6, 0), (256, 8, 5, 0), (288, 3, 6, 1), (320, 4, 3, 1),
    (352, 4, 7, 1)]
def y900 : List (Nat × Nat × Nat × Nat) :=
  [(0, 6, 1, 0), (1, 3, 2, 0), (2, 3, 2, 1), (8, 8, 5, 1), (9, 5, 0, 1), (10, 9, 0, 0),
    (11, 7, 4, 0), (12, 7, 4, 1), (13, 6, 3, 0), (14, 5, 0, 0), (15, 6, 1, 1)]
def f900 : List (Nat × Nat × Nat × Nat) :=
  [(64, 8, 7, 0), (192, 3, 6, 0), (224, 9, 0, 1), (256, 8, 5, 0), (288, 3, 6, 1), (320, 4, 3, 1),
    (352, 4, 7, 1)]
def y940 : List (Nat × Nat × Nat × Nat) :=
  [(0, 6, 1, 0), (2, 10, 2, 1), (3, 6, 3, 1), (8, 8, 5, 1), (10, 9, 0, 0), (11, 7, 4, 0),
    (12, 7, 4, 1), (13, 6, 3, 0), (15, 6, 1, 1)]
def f940 : List (Nat × Nat × Nat × Nat) :=
  [(64, 8, 7, 0), (192, 3, 6, 0), (224, 9, 0, 1), (256, 8, 5, 0), (288, 3, 6, 1), (320, 10, 2, 0),
    (352, 4, 7, 1)]
def y977 : List (Nat × Nat × Nat × Nat) :=
  [(0, 6, 1, 0), (1, 9, 0, 1), (2, 10, 2, 1), (3, 6, 3, 1), (5, 11, 4, 0), (8, 8, 5, 1),
    (9, 11, 4, 1), (10, 9, 0, 0), (11, 7, 4, 0), (12, 7, 4, 1), (13, 6, 3, 0), (15, 6, 1, 1)]
def f977 : List (Nat × Nat × Nat × Nat) :=
  [(64, 8, 7, 0), (192, 3, 6, 0), (224, 9, 0, 1), (256, 8, 5, 0), (288, 3, 6, 1), (320, 10, 2, 0),
    (352, 4, 7, 1)]
def y458 : List (Nat × Nat × Nat × Nat) :=
  [(0, 8, 7, 0), (1, 9, 0, 1), (2, 10, 2, 1), (3, 10, 3, 1), (4, 11, 5, 0), (5, 11, 4, 0),
    (6, 8, 7, 1), (8, 11, 5, 1), (9, 11, 4, 1), (10, 9, 0, 0), (11, 12, 6, 0), (12, 12, 6, 1),
    (13, 10, 3, 0), (14, 9, 1, 0), (15, 9, 1, 1)]
def f458 : List (Nat × Nat × Nat × Nat) :=
  [(320, 10, 2, 0)]

/-- At the first stage's test (`c569`), both loads merged: every row's two halves, as loaded. -/
def y569 : List (Nat × Nat × Nat × Nat) :=
  [(8, 0, 0, 0), (7, 0, 0, 1), (0, 0, 1, 0), (10, 0, 1, 1), (1, 0, 2, 0), (2, 0, 2, 1), (13, 0, 3, 0),
    (4, 0, 4, 0), (14, 0, 5, 0), (15, 0, 6, 0), (9, 0, 6, 1), (6, 0, 7, 0), (5, 0, 7, 1)]
def f569 : List (Nat × Nat × Nat × Nat) := [(320, 0, 3, 1), (224, 0, 4, 1), (64, 0, 5, 1)]

def c569 (s : Bool) : Cut2 := stCut 569 s y569 f569

/-- Halfway through the first stage multiplied (`c630`): rows `0` and `1` done; `t0` broadcast in
YMM3, the shuffle table in YMM4. -/
def y630 : List (Nat × Nat × Nat × Nat) :=
  [(0, 2, 1, 0), (1, 0, 2, 0), (2, 0, 2, 1), (5, 0, 7, 1), (6, 0, 7, 0), (7, 1, 0, 1), (9, 0, 6, 1),
    (10, 2, 1, 1), (14, 0, 5, 0), (15, 0, 6, 0)]
def f630 : List (Nat × Nat × Nat × Nat) :=
  [(64, 0, 5, 1), (224, 0, 4, 1), (256, 0, 3, 0), (320, 0, 3, 1), (384, 1, 0, 0), (608, 0, 4, 0)]

def c630 (s : Bool) : Cut2 :=
  { stCut 630 s y630 f630 with
    vregs := laneVR y630 ++ [(.mm3, (List.range 4).map fun _ => .var 30), (.mm4, tabL)] }
def c695 (s : Bool) : Cut2 := stCut 695 s y695 f695
def c770 (s : Bool) : Cut2 := stCut 770 s y770 f770
def c776 (s : Bool) : Cut2 := stCut 776 s y776 f776
def c855 (s : Bool) : Cut2 := stCut 855 s y855 f855
def c900 (s : Bool) : Cut2 := stCut 900 s y900 f900
def c940 (s : Bool) : Cut2 := stCut 940 s y940 f940
def c977 (s : Bool) : Cut2 := stCut 977 s y977 f977
def c458 (s : Bool) : Cut2 := stCut 458 s y458 f458

/-- The return's block (`.LBB635_346`). -/
def c2940 : Cut2 where
  i := 2940
  rs := rs14
  regs := [(.rbp, .ptr 0 40)]
  words := pushW ++ gotW ++ tabW
  bounds := bnds
  aliases := cellAl
  dirty := [(0, 0, 48), (4, 0, 1384)]
  labels := labR
  ro := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13]

/-- The panic blocks' labels: `slice_index_fail` (`3002`, `3006`, `3010`, `3018`) and
`panic_bounds_check` (`3021`, `3025`, `3030`) of the prologue; the setup's `unwrap_failed`
(`2988`), `panic_fmt` (`3013`) and the inline `panic_fmt` of `num_ntts = 0` (`174`); the loop's
`slice_index_fail` (`2950`, `2955`, `2991`), `unwrap_failed` (`2960`, `2998`) and `panic` (`2964`, `2970`,
`2976`, `2982`). -/
def panics : List Nat :=
  [3002, 3006, 3010, 3018, 3021, 3025, 3030, 2988, 3013, 174, 2950, 2955, 2960, 2964, 2970, 2976,
    2982, 2991, 2998]

/-- The cuts the walks stop at. -/
def cuts : List Nat :=
  [10, 11, 66, 71, 78, 98, 135, 136, 162, 163, 167, 168, 181, 182, 287, 302, 367, 492, 2940, 515, 540,
    569, 630, 695, 770, 776, 855, 900, 940, 977, 458] ++ panics

end

end ProverAsm.Commit.X64.RunLayers.Oct
