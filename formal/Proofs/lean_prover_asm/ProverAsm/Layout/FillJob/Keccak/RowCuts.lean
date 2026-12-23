module

public import ProverAsm.Layout.FillJob.Keccak.BlockCuts
public import ProverAsm.Layout.FillJob.Block.Edge

/-!
# `KECCAK`'s block closure: the rows' cuts

The rows' loop (`.LClosure0Closure2_48`, directives 1034 to 2481) of `KECCAK`'s trampoline, row `j` a ghost (50,
below 32): its head `cW`; for each of the row's 13 `g_at`s (the row's `pc` and `fp`, its 10 offsets, `bytecode_read`)
the load of `gpow[i]` (`rG`), the loads of both tables' words (`rT`), `clmul`'s return (`rM`), the load of
`TABLES.0[i]` (`rZ`), `OnceLock::initialize`'s return (`rI`); the windows (`rWin`, the input windows' loop `rWi`,
the output windows' loop `rWo`), `memcpy`'s returns (`rC2`, `rC3`); each of the 30 `r[]` `g_at`s, one cut set an
index `q` (`rGq0` to `rGq29`, `rTq0` … with the inlined carry-less product, `rIq0` …); the column stores, four
columns a cut (`rS0` to `rS33`, RCX `1024 k`), each a 32-slot write through row `j` (`Block.storesOk`).

The regions past `Keccak.BlockCuts`' 0 to 20 (the windows 7 and 8, whose walks start with their words, `withWin`,
which the read-only data's bytes give; the product's constants 9 to 20, `clWs`): 21 the trace (`ctx`'s at `24`), 22
the row's chunk header, 23 the row, 24 its instruction, by aliases on their addresses (`keyChunk`, `keyRow`,
`keyOp`); 25 and 26 the words a load cut loads (new at it).

Every frame access is through row `j`, one index: the rows' lanes at `3600 + 200 j`, the permuted states at
`10000 + 200 j`, the buffer at `16400 + 256 c + 8 j`. Each cut keeps the frame words live at it and written on every
path from the head (`fws`, `zws`).

The `rTq` cuts carry the inlined carry-less product's constants' words (`clWs`). One walk through the product runs out
of memory (over 10 GB), as `clmul`'s does (`Bus.X64.LayoutTables.Clmul.Cuts`): the cuts `rRq0` … (directive 2067),
after the operands' reversal, as `clmul`'s cut `rev`, name the reversed operands (XMM0's lanes, ghosts 300 and 301).

The walks: `RowWalksHead`, `RowWalksWin`, `RowWalksStore`, `RowWalksClmulA` to `RowWalksClmulC` (ten indices each).
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- Row `32 t + j` (ghost 50 `j`, the frame word `664(%rsp)` ghost 1083 `32 t`), its chunk and its index there. -/
def rowS : Sym := mkBin .add .W64 (.var 50) (.var 1083)
def hiS : Sym := mkBin .shr .W64 rowS (.lit 14)
def loS : Sym := mkBin .and .W32 rowS (.lit 16383)
/-- `3 x`, as `leaq (x,x,2)` computes it. -/
def triS (x : Sym) : Sym := mkBin .add .W64 x (mkBin .mul .W64 x (.lit 2))
/-- The row's offset in its chunk, `176 lo`. -/
def r15S : Sym := mkBin .mul .W64 loS (.lit 176)
/-- The addresses of the row's chunk header, of the row and of its instruction. -/
def keyChunk : Sym := mkAdd64 (.load 21 168 8) (mkBin .mul .W64 (triS hiS) (.lit 8))
def keyRow : Sym := mkAdd64 (.load 22 8 8) r15S
def keyRow' : Sym := .bin .add .W64 r15S (.load 22 8 8)
/-- The row's address from the chunk's buffer in R13 (ghost 113). -/
def keyRowR : Sym := .bin .add .W64 r15S (.var 113)
def keyRowR' : Sym := mkAdd64 (.var 113) r15S
def keyOp : Sym := mkAdd64 (.var 45) (mkBin .mul .W64 (mkBin .shl .W64 (triS (.load 23 160 4)) (.lit 4)) (.lit 1))
/-- `j + 1`, and the address of row `j`'s column 0 word in the buffer plus `768`. -/
def jS1 : Sym := mkAdd64 (.var 50) (.lit 1)
def rdiS : Sym := mkAdd64 (.ptr 0 17168) (mkBin .mul .W64 (.var 50) (.lit 8))
/-- The rows' regions: 21 the trace, 22 the row's chunk header, 23 the row, 24 its instruction. -/
def rowRs : List (Nat × Nat) := [(24, 184), (25, 24), (26, 176), (27, 48)]
def rowAls : List (Sym × Nat × Int) := [(.var 42, 21, 0), (keyChunk, 22, 0), (keyRow, 23, 0), (keyRow', 23, 0), (keyOp, 24, 0)]
/-- The rows' regions read-only. -/
def roRow : List Nat := roBase ++ [21, 22, 23, 24]
/-- The windows' words. -/
def winWs : List Write := [⟨7, 0, 8, .lit 52⟩, ⟨7, 8, 8, .lit 0⟩, ⟨7, 16, 8, .lit 1⟩, ⟨7, 24, 8, .lit 0⟩, ⟨7, 32, 8, .lit 0⟩, ⟨7, 40, 8, .lit 0⟩, ⟨7, 48, 8, .lit 0⟩, ⟨7, 56, 8, .lit 0⟩, ⟨7, 64, 8, .lit 52⟩, ⟨7, 72, 8, .lit 1⟩, ⟨7, 80, 8, .lit 1⟩, ⟨7, 88, 8, .lit 0⟩, ⟨7, 96, 8, .lit 0⟩, ⟨7, 104, 8, .lit 0⟩, ⟨7, 112, 8, .lit 0⟩, ⟨7, 120, 8, .lit 0⟩, ⟨7, 128, 8, .lit 52⟩, ⟨7, 136, 8, .lit 2⟩, ⟨7, 144, 8, .lit 1⟩, ⟨7, 152, 8, .lit 0⟩, ⟨7, 160, 8, .lit 0⟩, ⟨7, 168, 8, .lit 0⟩, ⟨7, 176, 8, .lit 0⟩, ⟨7, 184, 8, .lit 0⟩, ⟨7, 192, 8, .lit 52⟩, ⟨7, 200, 8, .lit 3⟩, ⟨7, 208, 8, .lit 1⟩, ⟨7, 216, 8, .lit 0⟩, ⟨7, 224, 8, .lit 0⟩, ⟨7, 232, 8, .lit 0⟩, ⟨7, 240, 8, .lit 0⟩, ⟨7, 248, 8, .lit 0⟩, ⟨7, 256, 8, .lit 52⟩, ⟨7, 264, 8, .lit 4⟩, ⟨7, 272, 8, .lit 1⟩, ⟨7, 280, 8, .lit 0⟩, ⟨7, 288, 8, .lit 0⟩, ⟨7, 296, 8, .lit 0⟩, ⟨7, 304, 8, .lit 0⟩, ⟨7, 312, 8, .lit 0⟩, ⟨7, 320, 8, .lit 52⟩, ⟨7, 328, 8, .lit 5⟩, ⟨7, 336, 8, .lit 1⟩, ⟨7, 344, 8, .lit 0⟩, ⟨7, 352, 8, .lit 0⟩, ⟨7, 360, 8, .lit 0⟩, ⟨7, 368, 8, .lit 0⟩, ⟨7, 376, 8, .lit 0⟩, ⟨7, 384, 8, .lit 52⟩, ⟨7, 392, 8, .lit 6⟩, ⟨7, 400, 8, .lit 1⟩, ⟨7, 408, 8, .lit 0⟩, ⟨7, 416, 8, .lit 0⟩, ⟨7, 424, 8, .lit 0⟩, ⟨7, 432, 8, .lit 0⟩, ⟨7, 440, 8, .lit 0⟩, ⟨7, 448, 8, .lit 52⟩, ⟨7, 456, 8, .lit 7⟩, ⟨7, 464, 8, .lit 1⟩, ⟨7, 472, 8, .lit 0⟩, ⟨7, 480, 8, .lit 0⟩, ⟨7, 488, 8, .lit 0⟩, ⟨7, 496, 8, .lit 0⟩, ⟨7, 504, 8, .lit 0⟩, ⟨7, 512, 8, .lit 52⟩, ⟨7, 520, 8, .lit 8⟩, ⟨7, 528, 8, .lit 1⟩, ⟨7, 536, 8, .lit 0⟩, ⟨7, 544, 8, .lit 0⟩, ⟨7, 552, 8, .lit 0⟩, ⟨7, 560, 8, .lit 0⟩, ⟨7, 568, 8, .lit 0⟩, ⟨7, 576, 8, .lit 52⟩, ⟨7, 584, 8, .lit 9⟩, ⟨7, 592, 8, .lit 1⟩, ⟨7, 600, 8, .lit 0⟩, ⟨7, 608, 8, .lit 0⟩, ⟨7, 616, 8, .lit 0⟩, ⟨7, 624, 8, .lit 0⟩, ⟨7, 632, 8, .lit 0⟩, ⟨7, 640, 8, .lit 52⟩, ⟨7, 648, 8, .lit 10⟩, ⟨7, 656, 8, .lit 1⟩, ⟨7, 664, 8, .lit 0⟩, ⟨7, 672, 8, .lit 0⟩, ⟨7, 680, 8, .lit 0⟩, ⟨7, 688, 8, .lit 0⟩, ⟨7, 696, 8, .lit 0⟩, ⟨7, 704, 8, .lit 52⟩, ⟨7, 712, 8, .lit 11⟩, ⟨7, 720, 8, .lit 1⟩, ⟨7, 728, 8, .lit 0⟩, ⟨7, 736, 8, .lit 0⟩, ⟨7, 744, 8, .lit 0⟩, ⟨7, 752, 8, .lit 0⟩, ⟨7, 760, 8, .lit 0⟩, ⟨7, 768, 8, .lit 52⟩, ⟨7, 776, 8, .lit 12⟩, ⟨7, 784, 8, .lit 1⟩, ⟨7, 792, 8, .lit 0⟩, ⟨7, 800, 8, .lit 0⟩, ⟨7, 808, 8, .lit 0⟩, ⟨7, 816, 8, .lit 0⟩, ⟨7, 824, 8, .lit 0⟩, ⟨7, 832, 8, .lit 5⟩, ⟨7, 840, 8, .lit 16⟩, ⟨7, 848, 8, .lit 48⟩, ⟨7, 856, 8, .lit 16⟩, ⟨7, 864, 8, .lit 0⟩, ⟨7, 872, 8, .lit 0⟩, ⟨7, 880, 8, .lit 0⟩, ⟨7, 888, 8, .lit 0⟩, ⟨7, 896, 8, .lit 10⟩, ⟨7, 904, 8, .lit 0⟩, ⟨7, 912, 8, .lit 16⟩, ⟨7, 920, 8, .lit 0⟩, ⟨7, 928, 8, .lit 0⟩, ⟨7, 936, 8, .lit 0⟩, ⟨7, 944, 8, .lit 0⟩, ⟨7, 952, 8, .lit 0⟩, ⟨7, 960, 8, .lit 5⟩, ⟨7, 968, 8, .lit 16⟩, ⟨7, 976, 8, .lit 48⟩, ⟨7, 984, 8, .lit 0⟩, ⟨7, 992, 8, .lit 6⟩, ⟨7, 1000, 8, .lit 0⟩, ⟨7, 1008, 8, .lit 16⟩, ⟨7, 1016, 8, .lit 48⟩, ⟨7, 1024, 8, .lit 6⟩, ⟨7, 1032, 8, .lit 16⟩, ⟨7, 1040, 8, .lit 48⟩, ⟨7, 1048, 8, .lit 0⟩, ⟨7, 1056, 8, .lit 7⟩, ⟨7, 1064, 8, .lit 0⟩, ⟨7, 1072, 8, .lit 16⟩, ⟨7, 1080, 8, .lit 48⟩, ⟨7, 1088, 8, .lit 7⟩, ⟨7, 1096, 8, .lit 16⟩, ⟨7, 1104, 8, .lit 32⟩, ⟨7, 1112, 8, .lit 0⟩, ⟨7, 1120, 8, .lit 0⟩, ⟨7, 1128, 8, .lit 0⟩, ⟨7, 1136, 8, .lit 0⟩, ⟨7, 1144, 8, .lit 0⟩, ⟨7, 1152, 8, .lit 7⟩, ⟨7, 1160, 8, .lit 48⟩, ⟨7, 1168, 8, .lit 16⟩, ⟨7, 1176, 8, .lit 0⟩, ⟨7, 1184, 8, .lit 8⟩, ⟨7, 1192, 8, .lit 0⟩, ⟨7, 1200, 8, .lit 48⟩, ⟨7, 1208, 8, .lit 16⟩, ⟨7, 1216, 8, .lit 8⟩, ⟨7, 1224, 8, .lit 48⟩, ⟨7, 1232, 8, .lit 16⟩, ⟨7, 1240, 8, .lit 0⟩, ⟨7, 1248, 8, .lit 9⟩, ⟨7, 1256, 8, .lit 0⟩, ⟨7, 1264, 8, .lit 48⟩, ⟨7, 1272, 8, .lit 16⟩, ⟨7, 1280, 8, .lit 9⟩, ⟨7, 1288, 8, .lit 48⟩, ⟨7, 1296, 8, .lit 16⟩, ⟨7, 1304, 8, .lit 0⟩, ⟨7, 1312, 8, .lit 10⟩, ⟨7, 1320, 8, .lit 0⟩, ⟨7, 1328, 8, .lit 16⟩, ⟨7, 1336, 8, .lit 16⟩, ⟨7, 1344, 8, .lit 53⟩, ⟨7, 1352, 8, .lit 0⟩, ⟨7, 1360, 8, .lit 16⟩, ⟨7, 1368, 8, .lit 0⟩, ⟨7, 1376, 8, .lit 0⟩, ⟨7, 1384, 8, .lit 0⟩, ⟨7, 1392, 8, .lit 0⟩, ⟨7, 1400, 8, .lit 0⟩, ⟨7, 1408, 8, .lit 53⟩, ⟨7, 1416, 8, .lit 0⟩, ⟨7, 1424, 8, .lit 32⟩, ⟨7, 1432, 8, .lit 0⟩, ⟨7, 1440, 8, .lit 0⟩, ⟨7, 1448, 8, .lit 0⟩, ⟨7, 1456, 8, .lit 0⟩, ⟨7, 1464, 8, .lit 0⟩, ⟨7, 1472, 8, .lit 53⟩, ⟨7, 1480, 8, .lit 0⟩, ⟨7, 1488, 8, .lit 48⟩, ⟨7, 1496, 8, .lit 0⟩, ⟨7, 1504, 8, .lit 0⟩, ⟨7, 1512, 8, .lit 0⟩, ⟨7, 1520, 8, .lit 0⟩, ⟨7, 1528, 8, .lit 0⟩, ⟨7, 1536, 8, .lit 54⟩, ⟨7, 1544, 8, .lit 0⟩, ⟨7, 1552, 8, .lit 16⟩, ⟨7, 1560, 8, .lit 0⟩, ⟨7, 1568, 8, .lit 0⟩, ⟨7, 1576, 8, .lit 0⟩, ⟨7, 1584, 8, .lit 0⟩, ⟨7, 1592, 8, .lit 0⟩, ⟨7, 1600, 8, .lit 54⟩, ⟨7, 1608, 8, .lit 0⟩, ⟨7, 1616, 8, .lit 32⟩, ⟨7, 1624, 8, .lit 0⟩, ⟨7, 1632, 8, .lit 0⟩, ⟨7, 1640, 8, .lit 0⟩, ⟨7, 1648, 8, .lit 0⟩, ⟨7, 1656, 8, .lit 0⟩, ⟨7, 1664, 8, .lit 54⟩, ⟨7, 1672, 8, .lit 0⟩, ⟨7, 1680, 8, .lit 48⟩, ⟨7, 1688, 8, .lit 0⟩, ⟨7, 1696, 8, .lit 0⟩, ⟨7, 1704, 8, .lit 0⟩, ⟨7, 1712, 8, .lit 0⟩, ⟨7, 1720, 8, .lit 0⟩, ⟨7, 1728, 8, .lit 1⟩, ⟨7, 1736, 8, .lit 1⟩, ⟨7, 1744, 8, .lit 1⟩, ⟨7, 1752, 8, .lit 1⟩, ⟨7, 1760, 8, .lit 1⟩, ⟨7, 1768, 8, .lit 1⟩, ⟨7, 1776, 8, .lit 1⟩, ⟨7, 1784, 8, .lit 1⟩, ⟨7, 1792, 8, .lit 1⟩, ⟨7, 1800, 8, .lit 1⟩, ⟨7, 1808, 8, .lit 1⟩, ⟨7, 1816, 8, .lit 1⟩, ⟨7, 1824, 8, .lit 1⟩, ⟨7, 1832, 8, .lit 1⟩, ⟨7, 1840, 8, .lit 1⟩, ⟨7, 1848, 8, .lit 2⟩, ⟨7, 1856, 8, .lit 2⟩, ⟨7, 1864, 8, .lit 1⟩, ⟨7, 1872, 8, .lit 2⟩, ⟨7, 1880, 8, .lit 2⟩, ⟨7, 1888, 8, .lit 2⟩, ⟨7, 1896, 8, .lit 1⟩, ⟨7, 1904, 8, .lit 1⟩, ⟨7, 1912, 8, .lit 1⟩, ⟨7, 1920, 8, .lit 1⟩, ⟨7, 1928, 8, .lit 1⟩, ⟨7, 1936, 8, .lit 1⟩, ⟨8, 0, 8, .lit 0⟩, ⟨8, 8, 8, .lit 0⟩, ⟨8, 16, 8, .lit 64⟩, ⟨8, 24, 8, .lit 0⟩, ⟨8, 32, 8, .lit 0⟩, ⟨8, 40, 8, .lit 0⟩, ⟨8, 48, 8, .lit 0⟩, ⟨8, 56, 8, .lit 0⟩, ⟨8, 64, 8, .lit 1⟩, ⟨8, 72, 8, .lit 0⟩, ⟨8, 80, 8, .lit 64⟩, ⟨8, 88, 8, .lit 0⟩, ⟨8, 96, 8, .lit 0⟩, ⟨8, 104, 8, .lit 0⟩, ⟨8, 112, 8, .lit 0⟩, ⟨8, 120, 8, .lit 0⟩, ⟨8, 128, 8, .lit 2⟩, ⟨8, 136, 8, .lit 0⟩, ⟨8, 144, 8, .lit 64⟩, ⟨8, 152, 8, .lit 0⟩, ⟨8, 160, 8, .lit 0⟩, ⟨8, 168, 8, .lit 0⟩, ⟨8, 176, 8, .lit 0⟩, ⟨8, 184, 8, .lit 0⟩, ⟨8, 192, 8, .lit 3⟩, ⟨8, 200, 8, .lit 0⟩, ⟨8, 208, 8, .lit 64⟩, ⟨8, 216, 8, .lit 0⟩, ⟨8, 224, 8, .lit 0⟩, ⟨8, 232, 8, .lit 0⟩, ⟨8, 240, 8, .lit 0⟩, ⟨8, 248, 8, .lit 0⟩, ⟨8, 256, 8, .lit 4⟩, ⟨8, 264, 8, .lit 0⟩, ⟨8, 272, 8, .lit 64⟩, ⟨8, 280, 8, .lit 0⟩, ⟨8, 288, 8, .lit 0⟩, ⟨8, 296, 8, .lit 0⟩, ⟨8, 304, 8, .lit 0⟩, ⟨8, 312, 8, .lit 0⟩, ⟨8, 320, 8, .lit 5⟩, ⟨8, 328, 8, .lit 0⟩, ⟨8, 336, 8, .lit 64⟩, ⟨8, 344, 8, .lit 0⟩, ⟨8, 352, 8, .lit 0⟩, ⟨8, 360, 8, .lit 0⟩, ⟨8, 368, 8, .lit 0⟩, ⟨8, 376, 8, .lit 0⟩, ⟨8, 384, 8, .lit 6⟩, ⟨8, 392, 8, .lit 0⟩, ⟨8, 400, 8, .lit 64⟩, ⟨8, 408, 8, .lit 0⟩, ⟨8, 416, 8, .lit 0⟩, ⟨8, 424, 8, .lit 0⟩, ⟨8, 432, 8, .lit 0⟩, ⟨8, 440, 8, .lit 0⟩, ⟨8, 448, 8, .lit 7⟩, ⟨8, 456, 8, .lit 0⟩, ⟨8, 464, 8, .lit 64⟩, ⟨8, 472, 8, .lit 0⟩, ⟨8, 480, 8, .lit 0⟩, ⟨8, 488, 8, .lit 0⟩, ⟨8, 496, 8, .lit 0⟩, ⟨8, 504, 8, .lit 0⟩, ⟨8, 512, 8, .lit 8⟩, ⟨8, 520, 8, .lit 0⟩, ⟨8, 528, 8, .lit 64⟩, ⟨8, 536, 8, .lit 0⟩, ⟨8, 544, 8, .lit 0⟩, ⟨8, 552, 8, .lit 0⟩, ⟨8, 560, 8, .lit 0⟩, ⟨8, 568, 8, .lit 0⟩, ⟨8, 576, 8, .lit 9⟩, ⟨8, 584, 8, .lit 0⟩, ⟨8, 592, 8, .lit 64⟩, ⟨8, 600, 8, .lit 0⟩, ⟨8, 608, 8, .lit 0⟩, ⟨8, 616, 8, .lit 0⟩, ⟨8, 624, 8, .lit 0⟩, ⟨8, 632, 8, .lit 0⟩, ⟨8, 640, 8, .lit 10⟩, ⟨8, 648, 8, .lit 0⟩, ⟨8, 656, 8, .lit 64⟩, ⟨8, 664, 8, .lit 0⟩, ⟨8, 672, 8, .lit 0⟩, ⟨8, 680, 8, .lit 0⟩, ⟨8, 688, 8, .lit 0⟩, ⟨8, 696, 8, .lit 0⟩, ⟨8, 704, 8, .lit 11⟩, ⟨8, 712, 8, .lit 0⟩, ⟨8, 720, 8, .lit 64⟩, ⟨8, 728, 8, .lit 0⟩, ⟨8, 736, 8, .lit 0⟩, ⟨8, 744, 8, .lit 0⟩, ⟨8, 752, 8, .lit 0⟩, ⟨8, 760, 8, .lit 0⟩, ⟨8, 768, 8, .lit 12⟩, ⟨8, 776, 8, .lit 0⟩, ⟨8, 784, 8, .lit 64⟩, ⟨8, 792, 8, .lit 0⟩, ⟨8, 800, 8, .lit 0⟩, ⟨8, 808, 8, .lit 0⟩, ⟨8, 816, 8, .lit 0⟩, ⟨8, 824, 8, .lit 0⟩, ⟨8, 832, 8, .lit 13⟩, ⟨8, 840, 8, .lit 0⟩, ⟨8, 848, 8, .lit 64⟩, ⟨8, 856, 8, .lit 0⟩, ⟨8, 864, 8, .lit 0⟩, ⟨8, 872, 8, .lit 0⟩, ⟨8, 880, 8, .lit 0⟩, ⟨8, 888, 8, .lit 0⟩, ⟨8, 896, 8, .lit 14⟩, ⟨8, 904, 8, .lit 0⟩, ⟨8, 912, 8, .lit 64⟩, ⟨8, 920, 8, .lit 0⟩, ⟨8, 928, 8, .lit 0⟩, ⟨8, 936, 8, .lit 0⟩, ⟨8, 944, 8, .lit 0⟩, ⟨8, 952, 8, .lit 0⟩, ⟨8, 960, 8, .lit 15⟩, ⟨8, 968, 8, .lit 0⟩, ⟨8, 976, 8, .lit 64⟩, ⟨8, 984, 8, .lit 0⟩, ⟨8, 992, 8, .lit 0⟩, ⟨8, 1000, 8, .lit 0⟩, ⟨8, 1008, 8, .lit 0⟩, ⟨8, 1016, 8, .lit 0⟩, ⟨8, 1024, 8, .lit 16⟩, ⟨8, 1032, 8, .lit 0⟩, ⟨8, 1040, 8, .lit 64⟩, ⟨8, 1048, 8, .lit 0⟩, ⟨8, 1056, 8, .lit 0⟩, ⟨8, 1064, 8, .lit 0⟩, ⟨8, 1072, 8, .lit 0⟩, ⟨8, 1080, 8, .lit 0⟩, ⟨8, 1088, 8, .lit 17⟩, ⟨8, 1096, 8, .lit 0⟩, ⟨8, 1104, 8, .lit 64⟩, ⟨8, 1112, 8, .lit 0⟩, ⟨8, 1120, 8, .lit 0⟩, ⟨8, 1128, 8, .lit 0⟩, ⟨8, 1136, 8, .lit 0⟩, ⟨8, 1144, 8, .lit 0⟩, ⟨8, 1152, 8, .lit 18⟩, ⟨8, 1160, 8, .lit 0⟩, ⟨8, 1168, 8, .lit 64⟩, ⟨8, 1176, 8, .lit 0⟩, ⟨8, 1184, 8, .lit 0⟩, ⟨8, 1192, 8, .lit 0⟩, ⟨8, 1200, 8, .lit 0⟩, ⟨8, 1208, 8, .lit 0⟩, ⟨8, 1216, 8, .lit 19⟩, ⟨8, 1224, 8, .lit 0⟩, ⟨8, 1232, 8, .lit 64⟩, ⟨8, 1240, 8, .lit 0⟩, ⟨8, 1248, 8, .lit 0⟩, ⟨8, 1256, 8, .lit 0⟩, ⟨8, 1264, 8, .lit 0⟩, ⟨8, 1272, 8, .lit 0⟩, ⟨8, 1280, 8, .lit 20⟩, ⟨8, 1288, 8, .lit 0⟩, ⟨8, 1296, 8, .lit 64⟩, ⟨8, 1304, 8, .lit 0⟩, ⟨8, 1312, 8, .lit 0⟩, ⟨8, 1320, 8, .lit 0⟩, ⟨8, 1328, 8, .lit 0⟩, ⟨8, 1336, 8, .lit 0⟩, ⟨8, 1344, 8, .lit 21⟩, ⟨8, 1352, 8, .lit 0⟩, ⟨8, 1360, 8, .lit 64⟩, ⟨8, 1368, 8, .lit 0⟩, ⟨8, 1376, 8, .lit 0⟩, ⟨8, 1384, 8, .lit 0⟩, ⟨8, 1392, 8, .lit 0⟩, ⟨8, 1400, 8, .lit 0⟩, ⟨8, 1408, 8, .lit 22⟩, ⟨8, 1416, 8, .lit 0⟩, ⟨8, 1424, 8, .lit 64⟩, ⟨8, 1432, 8, .lit 0⟩, ⟨8, 1440, 8, .lit 0⟩, ⟨8, 1448, 8, .lit 0⟩, ⟨8, 1456, 8, .lit 0⟩, ⟨8, 1464, 8, .lit 0⟩, ⟨8, 1472, 8, .lit 23⟩, ⟨8, 1480, 8, .lit 0⟩, ⟨8, 1488, 8, .lit 64⟩, ⟨8, 1496, 8, .lit 0⟩, ⟨8, 1504, 8, .lit 0⟩, ⟨8, 1512, 8, .lit 0⟩, ⟨8, 1520, 8, .lit 0⟩, ⟨8, 1528, 8, .lit 0⟩, ⟨8, 1536, 8, .lit 24⟩, ⟨8, 1544, 8, .lit 0⟩, ⟨8, 1552, 8, .lit 64⟩, ⟨8, 1560, 8, .lit 0⟩, ⟨8, 1568, 8, .lit 0⟩, ⟨8, 1576, 8, .lit 0⟩, ⟨8, 1584, 8, .lit 0⟩, ⟨8, 1592, 8, .lit 0⟩, ⟨8, 1600, 8, .lit 2⟩, ⟨8, 1608, 8, .lit 0⟩, ⟨8, 1616, 8, .lit 32⟩, ⟨8, 1624, 8, .lit 0⟩, ⟨8, 1632, 8, .lit 0⟩, ⟨8, 1640, 8, .lit 0⟩, ⟨8, 1648, 8, .lit 0⟩, ⟨8, 1656, 8, .lit 0⟩, ⟨8, 1664, 8, .lit 0⟩, ⟨8, 1672, 8, .lit 0⟩, ⟨8, 1680, 8, .lit 16⟩, ⟨8, 1688, 8, .lit 48⟩, ⟨8, 1696, 8, .lit 0⟩, ⟨8, 1704, 8, .lit 0⟩, ⟨8, 1712, 8, .lit 0⟩, ⟨8, 1720, 8, .lit 0⟩, ⟨8, 1728, 8, .lit 0⟩, ⟨8, 1736, 8, .lit 0⟩, ⟨8, 1744, 8, .lit 32⟩, ⟨8, 1752, 8, .lit 32⟩, ⟨8, 1760, 8, .lit 0⟩, ⟨8, 1768, 8, .lit 0⟩, ⟨8, 1776, 8, .lit 0⟩, ⟨8, 1784, 8, .lit 0⟩, ⟨8, 1792, 8, .lit 0⟩, ⟨8, 1800, 8, .lit 0⟩, ⟨8, 1808, 8, .lit 48⟩, ⟨8, 1816, 8, .lit 16⟩, ⟨8, 1824, 8, .lit 0⟩, ⟨8, 1832, 8, .lit 0⟩, ⟨8, 1840, 8, .lit 0⟩, ⟨8, 1848, 8, .lit 0⟩, ⟨8, 1856, 8, .lit 0⟩, ⟨8, 1864, 8, .lit 16⟩, ⟨8, 1872, 8, .lit 48⟩, ⟨8, 1880, 8, .lit 0⟩, ⟨8, 1888, 8, .lit 1⟩, ⟨8, 1896, 8, .lit 0⟩, ⟨8, 1904, 8, .lit 16⟩, ⟨8, 1912, 8, .lit 48⟩, ⟨8, 1920, 8, .lit 0⟩, ⟨8, 1928, 8, .lit 32⟩, ⟨8, 1936, 8, .lit 32⟩, ⟨8, 1944, 8, .lit 0⟩, ⟨8, 1952, 8, .lit 1⟩, ⟨8, 1960, 8, .lit 0⟩, ⟨8, 1968, 8, .lit 32⟩, ⟨8, 1976, 8, .lit 32⟩, ⟨8, 1984, 8, .lit 0⟩, ⟨8, 1992, 8, .lit 48⟩, ⟨8, 2000, 8, .lit 16⟩, ⟨8, 2008, 8, .lit 0⟩, ⟨8, 2016, 8, .lit 1⟩, ⟨8, 2024, 8, .lit 0⟩, ⟨8, 2032, 8, .lit 48⟩, ⟨8, 2040, 8, .lit 16⟩, ⟨8, 2048, 8, .lit 1⟩, ⟨8, 2056, 8, .lit 16⟩, ⟨8, 2064, 8, .lit 48⟩, ⟨8, 2072, 8, .lit 0⟩, ⟨8, 2080, 8, .lit 2⟩, ⟨8, 2088, 8, .lit 0⟩, ⟨8, 2096, 8, .lit 16⟩, ⟨8, 2104, 8, .lit 48⟩, ⟨8, 2112, 8, .lit 1⟩, ⟨8, 2120, 8, .lit 32⟩, ⟨8, 2128, 8, .lit 32⟩, ⟨8, 2136, 8, .lit 0⟩, ⟨8, 2144, 8, .lit 2⟩, ⟨8, 2152, 8, .lit 0⟩, ⟨8, 2160, 8, .lit 32⟩, ⟨8, 2168, 8, .lit 32⟩, ⟨8, 2176, 8, .lit 1⟩, ⟨8, 2184, 8, .lit 48⟩, ⟨8, 2192, 8, .lit 16⟩, ⟨8, 2200, 8, .lit 0⟩, ⟨8, 2208, 8, .lit 2⟩, ⟨8, 2216, 8, .lit 0⟩, ⟨8, 2224, 8, .lit 32⟩, ⟨8, 2232, 8, .lit 16⟩, ⟨8, 2240, 8, .lit 2⟩, ⟨8, 2248, 8, .lit 16⟩, ⟨8, 2256, 8, .lit 16⟩, ⟨8, 2264, 8, .lit 0⟩, ⟨8, 2272, 8, .lit 0⟩, ⟨8, 2280, 8, .lit 0⟩, ⟨8, 2288, 8, .lit 0⟩, ⟨8, 2296, 8, .lit 0⟩, ⟨8, 2304, 8, .lit 1⟩, ⟨8, 2312, 8, .lit 1⟩, ⟨8, 2320, 8, .lit 1⟩, ⟨8, 2328, 8, .lit 1⟩, ⟨8, 2336, 8, .lit 1⟩, ⟨8, 2344, 8, .lit 1⟩, ⟨8, 2352, 8, .lit 1⟩, ⟨8, 2360, 8, .lit 1⟩, ⟨8, 2368, 8, .lit 1⟩, ⟨8, 2376, 8, .lit 1⟩, ⟨8, 2384, 8, .lit 1⟩, ⟨8, 2392, 8, .lit 1⟩, ⟨8, 2400, 8, .lit 1⟩, ⟨8, 2408, 8, .lit 1⟩, ⟨8, 2416, 8, .lit 1⟩, ⟨8, 2424, 8, .lit 1⟩, ⟨8, 2432, 8, .lit 1⟩, ⟨8, 2440, 8, .lit 1⟩, ⟨8, 2448, 8, .lit 1⟩, ⟨8, 2456, 8, .lit 1⟩, ⟨8, 2464, 8, .lit 1⟩, ⟨8, 2472, 8, .lit 1⟩, ⟨8, 2480, 8, .lit 1⟩, ⟨8, 2488, 8, .lit 1⟩, ⟨8, 2496, 8, .lit 1⟩, ⟨8, 2504, 8, .lit 1⟩, ⟨8, 2512, 8, .lit 1⟩, ⟨8, 2520, 8, .lit 1⟩, ⟨8, 2528, 8, .lit 1⟩, ⟨8, 2536, 8, .lit 2⟩, ⟨8, 2544, 8, .lit 2⟩, ⟨8, 2552, 8, .lit 2⟩, ⟨8, 2560, 8, .lit 2⟩, ⟨8, 2568, 8, .lit 2⟩, ⟨8, 2576, 8, .lit 2⟩, ⟨8, 2584, 8, .lit 1⟩]
/-- The inlined carry-less product's constants' words (`.LCPI420_2` to `_14`, regions 9 to 20). -/
def clWs : List Write := [
    ⟨9, 0, 8, .lit 0x1020304050607⟩, ⟨9, 8, 8, .lit 0x8090a0b0c0d0e0f⟩, ⟨10, 0, 8, .lit 0xf0f0f0f0f0f0f0f⟩, ⟨10, 8, 8, .lit 0xf0f0f0f0f0f0f0f⟩,
    ⟨11, 0, 8, .lit 0xe060a020c0408000⟩, ⟨11, 8, 8, .lit 0xf070b030d0509010⟩, ⟨12, 0, 8, .lit 0xe060a020c040800⟩, ⟨12, 8, 8, .lit 0xf070b030d050901⟩,
    ⟨13, 0, 8, .lit 0x2222222222222222⟩, ⟨13, 8, 8, .lit 0x2222222222222222⟩, ⟨13, 16, 8, .lit 0x2222222222222222⟩, ⟨13, 24, 8, .lit 0x1111111111111111⟩,
    ⟨14, 0, 8, .lit 0x1111111111111111⟩, ⟨14, 8, 8, .lit 0x1111111111111111⟩, ⟨14, 16, 8, .lit 0x1111111111111111⟩, ⟨14, 24, 8, .lit 0x4444444444444444⟩,
    ⟨15, 0, 8, .lit 0x2222222222222222⟩, ⟨15, 8, 8, .lit 0x1111111111111111⟩, ⟨15, 16, 8, .lit 0x4444444444444444⟩, ⟨15, 24, 8, .lit 0x2222222222222222⟩,
    ⟨16, 0, 8, .lit 0x4444444444444444⟩, ⟨16, 8, 8, .lit 0x4444444444444444⟩, ⟨16, 16, 8, .lit 0x1111111111111111⟩, ⟨16, 24, 8, .lit 0x4444444444444444⟩,
    ⟨17, 0, 8, .lit 0x4444444444444444⟩, ⟨17, 8, 8, .lit 0x2222222222222222⟩, ⟨17, 16, 8, .lit 0x8888888888888888⟩, ⟨17, 24, 8, .lit 0x1111111111111111⟩,
    ⟨18, 0, 8, .lit 0x1111111111111111⟩, ⟨18, 8, 8, .lit 0x8888888888888888⟩, ⟨18, 16, 8, .lit 0x2222222222222222⟩, ⟨18, 24, 8, .lit 0x8888888888888888⟩,
    ⟨19, 0, 8, .lit 0x8888888888888888⟩, ⟨19, 8, 8, .lit 0x4444444444444444⟩, ⟨19, 16, 8, .lit 0x4444444444444444⟩, ⟨19, 24, 8, .lit 0x2222222222222222⟩,
    ⟨20, 0, 8, .lit 0x2222222222222222⟩, ⟨20, 8, 8, .lit 0x1111111111111111⟩, ⟨20, 16, 8, .lit 0x4444444444444444⟩, ⟨20, 24, 8, .lit 0x8888888888888888⟩]
/-- Row `j`'s input lanes in the frame, `3600 + 200 j` from region 0's base. -/
def laneBase : Sym := .bin .add .W64 (.ptr 0 3600) (.bin .mul .W64 (.var 50) (.lit 200))
/-- Row `j`'s permuted state, `9992 + 200 j` from RSP. -/
def outBase : Sym := .bin .add .W64 (.ptr 0 10000) (.bin .mul .W64 (.var 50) (.lit 200))

/-- Frame word `o(%rsp)` (offset `o + 8` of region 0) at the rows' cuts: the trace (`16`), the closure (`944`), the
row's buffer pointer (`800`), `clmul`'s mask (`2912`), else its ghost `1000 + o / 8`. -/
def wv (o : Nat) : Sym :=
  if o = 16 then .ptr 2 0 else if o = 944 then .ptr 1 0 else if o = 800 then rdiS
  else if 2912 ≤ o ∧ o < 2944 then .lit 0x8888888888888888 else .var (1000 + o / 8)

/-- The frame words at `os`, as `wv` says. -/
def fws (os : List Nat) : List Write := os.map fun o => ⟨0, o + 8, 8, wv o⟩

/-- The frame words at `os`, zero (the row's scratch the code zeroes first). -/
def zws (os : List Nat) : List Write := os.map fun o => ⟨0, o + 8, 8, .lit 0⟩

/-- A state with the windows' words known (`winWs`), as the windows' walks start. -/
def withWin (S : SState) : SState := { S with known := S.known ++ winWs }

/-- A state with the inlined product's constants' words known (`clWs`), as its walks start. -/
def withCl (S : SState) : SState := { S with known := S.known ++ clWs }

/-- The rows' head (`.LClosure0Closure2_48`): row `j` (ghost 50), RDI its column 0's word in the buffer. -/
def cW : Cut2 where
  i := 1034
  ret := 2426
  rs := baseRs ++ rowRs
  regs := [(.rsi, (.var 50)), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `g_at` of the row's `pc`: the load of `gpow[i]`. -/
def rG0 : Cut2 where
  i := 1175
  ret := 2430
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, r15S)]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `g_at` of the row's `pc`: the loads of `TABLES.0[i mod 2^16]` and `TABLES.1[i / 2^16]`. -/
def rT0 : Cut2 where
  i := 1196
  ret := 1200
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, r15S)]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `g_at` of the row's `pc`: after `clmul`. -/
def rM0 : Cut2 where
  i := 1200
  ret := 2430
  rs := baseRs ++ rowRs
  regs := [(.rax, (.var 100)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, r15S)]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `g_at` of the row's `pc`: the load of `TABLES.0[i]`. -/
def rZ0 : Cut2 where
  i := 1221
  ret := 2430
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, r15S)]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs
  born := [25]

/-- `g_at` of the row's `pc`: after `OnceLock::initialize`. -/
def rI0 : Cut2 where
  i := 2426
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, r15S)]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `g_at` of `fp`: the load of `gpow[i]`. -/
def rG1 : Cut2 where
  i := 1234
  ret := 2434
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `g_at` of `fp`: the loads of `TABLES.0[i mod 2^16]` and `TABLES.1[i / 2^16]`. -/
def rT1 : Cut2 where
  i := 1332
  ret := 1336
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `g_at` of `fp`: after `clmul`. -/
def rM1 : Cut2 where
  i := 1336
  ret := 2434
  rs := baseRs ++ rowRs
  regs := [(.rax, (.var 100)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `g_at` of `fp`: the load of `TABLES.0[i]`. -/
def rZ1 : Cut2 where
  i := 1356
  ret := 2434
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs
  born := [25]

/-- `g_at` of `fp`: after `OnceLock::initialize`. -/
def rI1 : Cut2 where
  i := 2430
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `g_at` of offset 0: the load of `gpow[i]`. -/
def rG2 : Cut2 where
  i := 1241
  ret := 2438
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 103) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `g_at` of offset 0: the loads of `TABLES.0[i mod 2^16]` and `TABLES.1[i / 2^16]`. -/
def rT2 : Cut2 where
  i := 1381
  ret := 1385
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `g_at` of offset 0: after `clmul`. -/
def rM2 : Cut2 where
  i := 1385
  ret := 2438
  rs := baseRs ++ rowRs
  regs := [(.rax, (.var 100)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `g_at` of offset 0: the load of `TABLES.0[i]`. -/
def rZ2 : Cut2 where
  i := 1405
  ret := 2438
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs
  born := [25]

/-- `g_at` of offset 0: after `OnceLock::initialize`. -/
def rI2 : Cut2 where
  i := 2434
  rs := baseRs ++ rowRs
  regs := [(.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `g_at` of offset 1: the load of `gpow[i]`. -/
def rG3 : Cut2 where
  i := 1248
  ret := 2442
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 224, 312, 320, 328, 344, 352, 384, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 103) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `g_at` of offset 1: the loads of `TABLES.0[i mod 2^16]` and `TABLES.1[i / 2^16]`. -/
def rT3 : Cut2 where
  i := 1430
  ret := 1434
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 224, 312, 320, 328, 344, 352, 384, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `g_at` of offset 1: after `clmul`. -/
def rM3 : Cut2 where
  i := 1434
  ret := 2442
  rs := baseRs ++ rowRs
  regs := [(.rax, (.var 100)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 224, 312, 320, 328, 344, 352, 384, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `g_at` of offset 1: the load of `TABLES.0[i]`. -/
def rZ3 : Cut2 where
  i := 1455
  ret := 2442
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 224, 312, 320, 328, 344, 352, 384, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs
  born := [25]

/-- `g_at` of offset 1: after `OnceLock::initialize`. -/
def rI3 : Cut2 where
  i := 2438
  rs := baseRs ++ rowRs
  regs := [(.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `g_at` of offset 2: the load of `gpow[i]`. -/
def rG4 : Cut2 where
  i := 1256
  ret := 2446
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 103) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `g_at` of offset 2: the loads of `TABLES.0[i mod 2^16]` and `TABLES.1[i / 2^16]`. -/
def rT4 : Cut2 where
  i := 1481
  ret := 1485
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `g_at` of offset 2: after `clmul`. -/
def rM4 : Cut2 where
  i := 1485
  ret := 2446
  rs := baseRs ++ rowRs
  regs := [(.rax, (.var 100)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `g_at` of offset 2: the load of `TABLES.0[i]`. -/
def rZ4 : Cut2 where
  i := 1506
  ret := 2446
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs
  born := [25]

/-- `g_at` of offset 2: after `OnceLock::initialize`. -/
def rI4 : Cut2 where
  i := 2442
  rs := baseRs ++ rowRs
  regs := [(.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 224, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `g_at` of offset 3: the load of `gpow[i]`. -/
def rG5 : Cut2 where
  i := 1264
  ret := 2450
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 160, 192, 224, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 103) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `g_at` of offset 3: the loads of `TABLES.0[i mod 2^16]` and `TABLES.1[i / 2^16]`. -/
def rT5 : Cut2 where
  i := 1532
  ret := 1536
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 160, 192, 224, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `g_at` of offset 3: after `clmul`. -/
def rM5 : Cut2 where
  i := 1536
  ret := 2450
  rs := baseRs ++ rowRs
  regs := [(.rax, (.var 100)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 160, 192, 224, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `g_at` of offset 3: the load of `TABLES.0[i]`. -/
def rZ5 : Cut2 where
  i := 1557
  ret := 2450
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 160, 192, 224, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs
  born := [25]

/-- `g_at` of offset 3: after `OnceLock::initialize`. -/
def rI5 : Cut2 where
  i := 2446
  rs := baseRs ++ rowRs
  regs := [(.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 224, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `g_at` of offset 4: the load of `gpow[i]`. -/
def rG6 : Cut2 where
  i := 1272
  ret := 2454
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 128, 160, 192, 224, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 103) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `g_at` of offset 4: the loads of `TABLES.0[i mod 2^16]` and `TABLES.1[i / 2^16]`. -/
def rT6 : Cut2 where
  i := 1583
  ret := 1587
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 128, 160, 192, 224, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `g_at` of offset 4: after `clmul`. -/
def rM6 : Cut2 where
  i := 1587
  ret := 2454
  rs := baseRs ++ rowRs
  regs := [(.rax, (.var 100)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 128, 160, 192, 224, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `g_at` of offset 4: the load of `TABLES.0[i]`. -/
def rZ6 : Cut2 where
  i := 1608
  ret := 2454
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 128, 160, 192, 224, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs
  born := [25]

/-- `g_at` of offset 4: after `OnceLock::initialize`. -/
def rI6 : Cut2 where
  i := 2450
  rs := baseRs ++ rowRs
  regs := [(.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 224, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `g_at` of offset 5: the load of `gpow[i]`. -/
def rG7 : Cut2 where
  i := 1280
  ret := 2458
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 224, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 103) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `g_at` of offset 5: the loads of `TABLES.0[i mod 2^16]` and `TABLES.1[i / 2^16]`. -/
def rT7 : Cut2 where
  i := 1634
  ret := 1638
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 224, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `g_at` of offset 5: after `clmul`. -/
def rM7 : Cut2 where
  i := 1638
  ret := 2458
  rs := baseRs ++ rowRs
  regs := [(.rax, (.var 100)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 224, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `g_at` of offset 5: the load of `TABLES.0[i]`. -/
def rZ7 : Cut2 where
  i := 1659
  ret := 2458
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 224, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs
  born := [25]

/-- `g_at` of offset 5: after `OnceLock::initialize`. -/
def rI7 : Cut2 where
  i := 2454
  rs := baseRs ++ rowRs
  regs := [(.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 224, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `g_at` of offset 6: the load of `gpow[i]`. -/
def rG8 : Cut2 where
  i := 1288
  ret := 2462
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 224, 312, 320, 328, 344, 352, 384, 416, 448, 544, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 103) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `g_at` of offset 6: the loads of `TABLES.0[i mod 2^16]` and `TABLES.1[i / 2^16]`. -/
def rT8 : Cut2 where
  i := 1685
  ret := 1689
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 224, 312, 320, 328, 344, 352, 384, 416, 448, 544, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `g_at` of offset 6: after `clmul`. -/
def rM8 : Cut2 where
  i := 1689
  ret := 2462
  rs := baseRs ++ rowRs
  regs := [(.rax, (.var 100)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 224, 312, 320, 328, 344, 352, 384, 416, 448, 544, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `g_at` of offset 6: the load of `TABLES.0[i]`. -/
def rZ8 : Cut2 where
  i := 1710
  ret := 2462
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 224, 312, 320, 328, 344, 352, 384, 416, 448, 544, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs
  born := [25]

/-- `g_at` of offset 6: after `OnceLock::initialize`. -/
def rI8 : Cut2 where
  i := 2458
  rs := baseRs ++ rowRs
  regs := [(.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 224, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `g_at` of offset 7: the load of `gpow[i]`. -/
def rG9 : Cut2 where
  i := 1296
  ret := 2466
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 192, 224, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 103) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `g_at` of offset 7: the loads of `TABLES.0[i mod 2^16]` and `TABLES.1[i / 2^16]`. -/
def rT9 : Cut2 where
  i := 1736
  ret := 1740
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 192, 224, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `g_at` of offset 7: after `clmul`. -/
def rM9 : Cut2 where
  i := 1740
  ret := 2466
  rs := baseRs ++ rowRs
  regs := [(.rax, (.var 100)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 192, 224, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `g_at` of offset 7: the load of `TABLES.0[i]`. -/
def rZ9 : Cut2 where
  i := 1761
  ret := 2466
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 192, 224, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs
  born := [25]

/-- `g_at` of offset 7: after `OnceLock::initialize`. -/
def rI9 : Cut2 where
  i := 2462
  rs := baseRs ++ rowRs
  regs := [(.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 224, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `g_at` of offset 8: the load of `gpow[i]`. -/
def rG10 : Cut2 where
  i := 1304
  ret := 2470
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 224, 312, 320, 328, 344, 352, 384, 416, 448, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 103) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `g_at` of offset 8: the loads of `TABLES.0[i mod 2^16]` and `TABLES.1[i / 2^16]`. -/
def rT10 : Cut2 where
  i := 1787
  ret := 1791
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 224, 312, 320, 328, 344, 352, 384, 416, 448, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `g_at` of offset 8: after `clmul`. -/
def rM10 : Cut2 where
  i := 1791
  ret := 2470
  rs := baseRs ++ rowRs
  regs := [(.rax, (.var 100)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 224, 312, 320, 328, 344, 352, 384, 416, 448, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `g_at` of offset 8: the load of `TABLES.0[i]`. -/
def rZ10 : Cut2 where
  i := 1812
  ret := 2470
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 224, 312, 320, 328, 344, 352, 384, 416, 448, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs
  born := [25]

/-- `g_at` of offset 8: after `OnceLock::initialize`. -/
def rI10 : Cut2 where
  i := 2466
  rs := baseRs ++ rowRs
  regs := [(.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 224, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `g_at` of offset 9: the load of `gpow[i]`. -/
def rG11 : Cut2 where
  i := 1312
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 224, 312, 320, 328, 344, 352, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 102) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `g_at` of offset 9: the loads of `TABLES.0[i mod 2^16]` and `TABLES.1[i / 2^16]`. -/
def rT11 : Cut2 where
  i := 1838
  ret := 1842
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 224, 312, 320, 328, 344, 352, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `g_at` of offset 9: after `clmul`. -/
def rM11 : Cut2 where
  i := 1842
  rs := baseRs ++ rowRs
  regs := [(.rax, (.var 100)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 224, 312, 320, 328, 344, 352, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `g_at` of offset 9: the load of `TABLES.0[i]`. -/
def rZ11 : Cut2 where
  i := 1862
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 224, 312, 320, 328, 344, 352, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs
  born := [25]

/-- `g_at` of offset 9: after `OnceLock::initialize`. -/
def rI11 : Cut2 where
  i := 2470
  rs := baseRs ++ rowRs
  regs := [(.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 224, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `g_at` of `bytecode_read`: the load of `gpow[i]`. -/
def rG12 : Cut2 where
  i := 2266
  ret := 2323
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1280, 1288, 1296, 1304, 1312, 1320, 1328, 1336, 1344, 1352, 1360, 1368, 1376, 1384, 1392, 1400, 1408, 1416, 1424, 1432, 1440, 1448, 1456, 1464, 1472, 1480, 1488, 1496, 1504, 1512, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `g_at` of `bytecode_read`: the loads of `TABLES.0[i mod 2^16]` and `TABLES.1[i / 2^16]`. -/
def rT12 : Cut2 where
  i := 2290
  ret := 2294
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1280, 1288, 1296, 1304, 1312, 1320, 1328, 1336, 1344, 1352, 1360, 1368, 1376, 1384, 1392, 1400, 1408, 1416, 1424, 1432, 1440, 1448, 1456, 1464, 1472, 1480, 1488, 1496, 1504, 1512, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `g_at` of `bytecode_read`: after `clmul`. -/
def rM12 : Cut2 where
  i := 2294
  ret := 2323
  rs := baseRs ++ rowRs
  regs := [(.rax, (.var 100)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1280, 1288, 1296, 1304, 1312, 1320, 1328, 1336, 1344, 1352, 1360, 1368, 1376, 1384, 1392, 1400, 1408, 1416, 1424, 1432, 1440, 1448, 1456, 1464, 1472, 1480, 1488, 1496, 1504, 1512, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `g_at` of `bytecode_read`: the load of `TABLES.0[i]`. -/
def rZ12 : Cut2 where
  i := 2314
  ret := 2323
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1280, 1288, 1296, 1304, 1312, 1320, 1328, 1336, 1344, 1352, 1360, 1368, 1376, 1384, 1392, 1400, 1408, 1416, 1424, 1432, 1440, 1448, 1456, 1464, 1472, 1480, 1488, 1496, 1504, 1512, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs
  born := [25]

/-- `g_at` of `bytecode_read`: after `OnceLock::initialize`. -/
def rI12 : Cut2 where
  i := 2474
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1280, 1288, 1296, 1304, 1312, 1320, 1328, 1336, 1344, 1352, 1360, 1368, 1376, 1384, 1392, 1400, 1408, 1416, 1424, 1432, 1440, 1448, 1456, 1464, 1472, 1480, 1488, 1496, 1504, 1512, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The windows: the row's input words from its state's input lanes, its output words from its permuted lanes. -/
def rWin : Cut2 where
  i := 1864
  rs := baseRs ++ rowRs
  regs := [(.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r11, (.var 111)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 96, 128, 160, 192, 224, 312, 320, 328, 344, 352, 416, 448, 544, 576, 640, 648, 656, 664, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, (.var 50)⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The input windows' loop, its lanes' base in RCX. -/
def rWi : Cut2 where
  i := 1882
  rs := baseRs ++ rowRs
  regs := [(.rax, (mkBin .mul .W64 (.var 50) (.lit 200))), (.rcx, laneBase), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r11, (.var 111)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.label ProverAsm.Statement.Build.X64.inputWindowsLabel)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 736, 768, 800, 936, 944, 952, 960, 968, 976, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The output windows' loop, the row's permuted state's base in RAX. -/
def rWo : Cut2 where
  i := 1961
  ret := 2011
  rs := baseRs ++ rowRs
  regs := [(.rax, outBase), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r11, (.var 111)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 736, 768, 800, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0), (.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- After the `memcpy` of the input words. -/
def rC2 : Cut2 where
  i := 2011
  ret := 2241
  rs := baseRs ++ rowRs
  regs := [(.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `r[0]`'s `g_at`: the load of `gpow[i]` or `TABLES.0[i]`. -/
def rGq0 : Cut2 where
  i := 2026
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 0))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `r[0]`'s `g_at`: the loads of both tables' words. -/
def rTq0 : Cut2 where
  i := 2052
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 0))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[0]`'s `g_at`: the inlined carry-less product after the operands' reversal (XMM0's lanes ghosts 300 and 301, `TABLES.1`'s word reversed and `TABLES.0`'s; RCX and R15 those words). -/
def rRq0 : Cut2 where
  i := 2067
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 0)), (.r15, (.var 115))]
  vregs := [(.mm0, [.var 300, .var 301])]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[0]`'s `g_at`: after `OnceLock::initialize`. -/
def rIq0 : Cut2 where
  i := 2241
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 0))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `r[1]`'s `g_at`: the load of `gpow[i]` or `TABLES.0[i]`. -/
def rGq1 : Cut2 where
  i := 2026
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 1))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `r[1]`'s `g_at`: the loads of both tables' words. -/
def rTq1 : Cut2 where
  i := 2052
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 1))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[1]`'s `g_at`: the inlined carry-less product after the operands' reversal (XMM0's lanes ghosts 300 and 301, `TABLES.1`'s word reversed and `TABLES.0`'s; RCX and R15 those words). -/
def rRq1 : Cut2 where
  i := 2067
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 1)), (.r15, (.var 115))]
  vregs := [(.mm0, [.var 300, .var 301])]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[1]`'s `g_at`: after `OnceLock::initialize`. -/
def rIq1 : Cut2 where
  i := 2241
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 1))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `r[2]`'s `g_at`: the load of `gpow[i]` or `TABLES.0[i]`. -/
def rGq2 : Cut2 where
  i := 2026
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 2))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `r[2]`'s `g_at`: the loads of both tables' words. -/
def rTq2 : Cut2 where
  i := 2052
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 2))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[2]`'s `g_at`: the inlined carry-less product after the operands' reversal (XMM0's lanes ghosts 300 and 301, `TABLES.1`'s word reversed and `TABLES.0`'s; RCX and R15 those words). -/
def rRq2 : Cut2 where
  i := 2067
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 2)), (.r15, (.var 115))]
  vregs := [(.mm0, [.var 300, .var 301])]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[2]`'s `g_at`: after `OnceLock::initialize`. -/
def rIq2 : Cut2 where
  i := 2241
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 2))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `r[3]`'s `g_at`: the load of `gpow[i]` or `TABLES.0[i]`. -/
def rGq3 : Cut2 where
  i := 2026
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 3))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `r[3]`'s `g_at`: the loads of both tables' words. -/
def rTq3 : Cut2 where
  i := 2052
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 3))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[3]`'s `g_at`: the inlined carry-less product after the operands' reversal (XMM0's lanes ghosts 300 and 301, `TABLES.1`'s word reversed and `TABLES.0`'s; RCX and R15 those words). -/
def rRq3 : Cut2 where
  i := 2067
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 3)), (.r15, (.var 115))]
  vregs := [(.mm0, [.var 300, .var 301])]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[3]`'s `g_at`: after `OnceLock::initialize`. -/
def rIq3 : Cut2 where
  i := 2241
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 3))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `r[4]`'s `g_at`: the load of `gpow[i]` or `TABLES.0[i]`. -/
def rGq4 : Cut2 where
  i := 2026
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 4))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `r[4]`'s `g_at`: the loads of both tables' words. -/
def rTq4 : Cut2 where
  i := 2052
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 4))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[4]`'s `g_at`: the inlined carry-less product after the operands' reversal (XMM0's lanes ghosts 300 and 301, `TABLES.1`'s word reversed and `TABLES.0`'s; RCX and R15 those words). -/
def rRq4 : Cut2 where
  i := 2067
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 4)), (.r15, (.var 115))]
  vregs := [(.mm0, [.var 300, .var 301])]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[4]`'s `g_at`: after `OnceLock::initialize`. -/
def rIq4 : Cut2 where
  i := 2241
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 4))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `r[5]`'s `g_at`: the load of `gpow[i]` or `TABLES.0[i]`. -/
def rGq5 : Cut2 where
  i := 2026
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 5))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `r[5]`'s `g_at`: the loads of both tables' words. -/
def rTq5 : Cut2 where
  i := 2052
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 5))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[5]`'s `g_at`: the inlined carry-less product after the operands' reversal (XMM0's lanes ghosts 300 and 301, `TABLES.1`'s word reversed and `TABLES.0`'s; RCX and R15 those words). -/
def rRq5 : Cut2 where
  i := 2067
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 5)), (.r15, (.var 115))]
  vregs := [(.mm0, [.var 300, .var 301])]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[5]`'s `g_at`: after `OnceLock::initialize`. -/
def rIq5 : Cut2 where
  i := 2241
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 5))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `r[6]`'s `g_at`: the load of `gpow[i]` or `TABLES.0[i]`. -/
def rGq6 : Cut2 where
  i := 2026
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 6))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `r[6]`'s `g_at`: the loads of both tables' words. -/
def rTq6 : Cut2 where
  i := 2052
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 6))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[6]`'s `g_at`: the inlined carry-less product after the operands' reversal (XMM0's lanes ghosts 300 and 301, `TABLES.1`'s word reversed and `TABLES.0`'s; RCX and R15 those words). -/
def rRq6 : Cut2 where
  i := 2067
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 6)), (.r15, (.var 115))]
  vregs := [(.mm0, [.var 300, .var 301])]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[6]`'s `g_at`: after `OnceLock::initialize`. -/
def rIq6 : Cut2 where
  i := 2241
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 6))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `r[7]`'s `g_at`: the load of `gpow[i]` or `TABLES.0[i]`. -/
def rGq7 : Cut2 where
  i := 2026
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 7))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `r[7]`'s `g_at`: the loads of both tables' words. -/
def rTq7 : Cut2 where
  i := 2052
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 7))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[7]`'s `g_at`: the inlined carry-less product after the operands' reversal (XMM0's lanes ghosts 300 and 301, `TABLES.1`'s word reversed and `TABLES.0`'s; RCX and R15 those words). -/
def rRq7 : Cut2 where
  i := 2067
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 7)), (.r15, (.var 115))]
  vregs := [(.mm0, [.var 300, .var 301])]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[7]`'s `g_at`: after `OnceLock::initialize`. -/
def rIq7 : Cut2 where
  i := 2241
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 7))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `r[8]`'s `g_at`: the load of `gpow[i]` or `TABLES.0[i]`. -/
def rGq8 : Cut2 where
  i := 2026
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 8))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `r[8]`'s `g_at`: the loads of both tables' words. -/
def rTq8 : Cut2 where
  i := 2052
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 8))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[8]`'s `g_at`: the inlined carry-less product after the operands' reversal (XMM0's lanes ghosts 300 and 301, `TABLES.1`'s word reversed and `TABLES.0`'s; RCX and R15 those words). -/
def rRq8 : Cut2 where
  i := 2067
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 8)), (.r15, (.var 115))]
  vregs := [(.mm0, [.var 300, .var 301])]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[8]`'s `g_at`: after `OnceLock::initialize`. -/
def rIq8 : Cut2 where
  i := 2241
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 8))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `r[9]`'s `g_at`: the load of `gpow[i]` or `TABLES.0[i]`. -/
def rGq9 : Cut2 where
  i := 2026
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 9))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `r[9]`'s `g_at`: the loads of both tables' words. -/
def rTq9 : Cut2 where
  i := 2052
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 9))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[9]`'s `g_at`: the inlined carry-less product after the operands' reversal (XMM0's lanes ghosts 300 and 301, `TABLES.1`'s word reversed and `TABLES.0`'s; RCX and R15 those words). -/
def rRq9 : Cut2 where
  i := 2067
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 9)), (.r15, (.var 115))]
  vregs := [(.mm0, [.var 300, .var 301])]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[9]`'s `g_at`: after `OnceLock::initialize`. -/
def rIq9 : Cut2 where
  i := 2241
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 9))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `r[10]`'s `g_at`: the load of `gpow[i]` or `TABLES.0[i]`. -/
def rGq10 : Cut2 where
  i := 2026
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 10))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `r[10]`'s `g_at`: the loads of both tables' words. -/
def rTq10 : Cut2 where
  i := 2052
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 10))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[10]`'s `g_at`: the inlined carry-less product after the operands' reversal (XMM0's lanes ghosts 300 and 301, `TABLES.1`'s word reversed and `TABLES.0`'s; RCX and R15 those words). -/
def rRq10 : Cut2 where
  i := 2067
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 10)), (.r15, (.var 115))]
  vregs := [(.mm0, [.var 300, .var 301])]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[10]`'s `g_at`: after `OnceLock::initialize`. -/
def rIq10 : Cut2 where
  i := 2241
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 10))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `r[11]`'s `g_at`: the load of `gpow[i]` or `TABLES.0[i]`. -/
def rGq11 : Cut2 where
  i := 2026
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 11))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `r[11]`'s `g_at`: the loads of both tables' words. -/
def rTq11 : Cut2 where
  i := 2052
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 11))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[11]`'s `g_at`: the inlined carry-less product after the operands' reversal (XMM0's lanes ghosts 300 and 301, `TABLES.1`'s word reversed and `TABLES.0`'s; RCX and R15 those words). -/
def rRq11 : Cut2 where
  i := 2067
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 11)), (.r15, (.var 115))]
  vregs := [(.mm0, [.var 300, .var 301])]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[11]`'s `g_at`: after `OnceLock::initialize`. -/
def rIq11 : Cut2 where
  i := 2241
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 11))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `r[12]`'s `g_at`: the load of `gpow[i]` or `TABLES.0[i]`. -/
def rGq12 : Cut2 where
  i := 2026
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 12))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `r[12]`'s `g_at`: the loads of both tables' words. -/
def rTq12 : Cut2 where
  i := 2052
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 12))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[12]`'s `g_at`: the inlined carry-less product after the operands' reversal (XMM0's lanes ghosts 300 and 301, `TABLES.1`'s word reversed and `TABLES.0`'s; RCX and R15 those words). -/
def rRq12 : Cut2 where
  i := 2067
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 12)), (.r15, (.var 115))]
  vregs := [(.mm0, [.var 300, .var 301])]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[12]`'s `g_at`: after `OnceLock::initialize`. -/
def rIq12 : Cut2 where
  i := 2241
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 12))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `r[13]`'s `g_at`: the load of `gpow[i]` or `TABLES.0[i]`. -/
def rGq13 : Cut2 where
  i := 2026
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 13))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `r[13]`'s `g_at`: the loads of both tables' words. -/
def rTq13 : Cut2 where
  i := 2052
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 13))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[13]`'s `g_at`: the inlined carry-less product after the operands' reversal (XMM0's lanes ghosts 300 and 301, `TABLES.1`'s word reversed and `TABLES.0`'s; RCX and R15 those words). -/
def rRq13 : Cut2 where
  i := 2067
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 13)), (.r15, (.var 115))]
  vregs := [(.mm0, [.var 300, .var 301])]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[13]`'s `g_at`: after `OnceLock::initialize`. -/
def rIq13 : Cut2 where
  i := 2241
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 13))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `r[14]`'s `g_at`: the load of `gpow[i]` or `TABLES.0[i]`. -/
def rGq14 : Cut2 where
  i := 2026
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 14))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `r[14]`'s `g_at`: the loads of both tables' words. -/
def rTq14 : Cut2 where
  i := 2052
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 14))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[14]`'s `g_at`: the inlined carry-less product after the operands' reversal (XMM0's lanes ghosts 300 and 301, `TABLES.1`'s word reversed and `TABLES.0`'s; RCX and R15 those words). -/
def rRq14 : Cut2 where
  i := 2067
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 14)), (.r15, (.var 115))]
  vregs := [(.mm0, [.var 300, .var 301])]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[14]`'s `g_at`: after `OnceLock::initialize`. -/
def rIq14 : Cut2 where
  i := 2241
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 14))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `r[15]`'s `g_at`: the load of `gpow[i]` or `TABLES.0[i]`. -/
def rGq15 : Cut2 where
  i := 2026
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 15))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `r[15]`'s `g_at`: the loads of both tables' words. -/
def rTq15 : Cut2 where
  i := 2052
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 15))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[15]`'s `g_at`: the inlined carry-less product after the operands' reversal (XMM0's lanes ghosts 300 and 301, `TABLES.1`'s word reversed and `TABLES.0`'s; RCX and R15 those words). -/
def rRq15 : Cut2 where
  i := 2067
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 15)), (.r15, (.var 115))]
  vregs := [(.mm0, [.var 300, .var 301])]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[15]`'s `g_at`: after `OnceLock::initialize`. -/
def rIq15 : Cut2 where
  i := 2241
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 15))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `r[16]`'s `g_at`: the load of `gpow[i]` or `TABLES.0[i]`. -/
def rGq16 : Cut2 where
  i := 2026
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 16))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `r[16]`'s `g_at`: the loads of both tables' words. -/
def rTq16 : Cut2 where
  i := 2052
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 16))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[16]`'s `g_at`: the inlined carry-less product after the operands' reversal (XMM0's lanes ghosts 300 and 301, `TABLES.1`'s word reversed and `TABLES.0`'s; RCX and R15 those words). -/
def rRq16 : Cut2 where
  i := 2067
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 16)), (.r15, (.var 115))]
  vregs := [(.mm0, [.var 300, .var 301])]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[16]`'s `g_at`: after `OnceLock::initialize`. -/
def rIq16 : Cut2 where
  i := 2241
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 16))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `r[17]`'s `g_at`: the load of `gpow[i]` or `TABLES.0[i]`. -/
def rGq17 : Cut2 where
  i := 2026
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 17))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `r[17]`'s `g_at`: the loads of both tables' words. -/
def rTq17 : Cut2 where
  i := 2052
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 17))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[17]`'s `g_at`: the inlined carry-less product after the operands' reversal (XMM0's lanes ghosts 300 and 301, `TABLES.1`'s word reversed and `TABLES.0`'s; RCX and R15 those words). -/
def rRq17 : Cut2 where
  i := 2067
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 17)), (.r15, (.var 115))]
  vregs := [(.mm0, [.var 300, .var 301])]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[17]`'s `g_at`: after `OnceLock::initialize`. -/
def rIq17 : Cut2 where
  i := 2241
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 17))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `r[18]`'s `g_at`: the load of `gpow[i]` or `TABLES.0[i]`. -/
def rGq18 : Cut2 where
  i := 2026
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 18))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `r[18]`'s `g_at`: the loads of both tables' words. -/
def rTq18 : Cut2 where
  i := 2052
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 18))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[18]`'s `g_at`: the inlined carry-less product after the operands' reversal (XMM0's lanes ghosts 300 and 301, `TABLES.1`'s word reversed and `TABLES.0`'s; RCX and R15 those words). -/
def rRq18 : Cut2 where
  i := 2067
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 18)), (.r15, (.var 115))]
  vregs := [(.mm0, [.var 300, .var 301])]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[18]`'s `g_at`: after `OnceLock::initialize`. -/
def rIq18 : Cut2 where
  i := 2241
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 18))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `r[19]`'s `g_at`: the load of `gpow[i]` or `TABLES.0[i]`. -/
def rGq19 : Cut2 where
  i := 2026
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 19))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `r[19]`'s `g_at`: the loads of both tables' words. -/
def rTq19 : Cut2 where
  i := 2052
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 19))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[19]`'s `g_at`: the inlined carry-less product after the operands' reversal (XMM0's lanes ghosts 300 and 301, `TABLES.1`'s word reversed and `TABLES.0`'s; RCX and R15 those words). -/
def rRq19 : Cut2 where
  i := 2067
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 19)), (.r15, (.var 115))]
  vregs := [(.mm0, [.var 300, .var 301])]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[19]`'s `g_at`: after `OnceLock::initialize`. -/
def rIq19 : Cut2 where
  i := 2241
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 19))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `r[20]`'s `g_at`: the load of `gpow[i]` or `TABLES.0[i]`. -/
def rGq20 : Cut2 where
  i := 2026
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 20))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `r[20]`'s `g_at`: the loads of both tables' words. -/
def rTq20 : Cut2 where
  i := 2052
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 20))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[20]`'s `g_at`: the inlined carry-less product after the operands' reversal (XMM0's lanes ghosts 300 and 301, `TABLES.1`'s word reversed and `TABLES.0`'s; RCX and R15 those words). -/
def rRq20 : Cut2 where
  i := 2067
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 20)), (.r15, (.var 115))]
  vregs := [(.mm0, [.var 300, .var 301])]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[20]`'s `g_at`: after `OnceLock::initialize`. -/
def rIq20 : Cut2 where
  i := 2241
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 20))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `r[21]`'s `g_at`: the load of `gpow[i]` or `TABLES.0[i]`. -/
def rGq21 : Cut2 where
  i := 2026
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 21))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `r[21]`'s `g_at`: the loads of both tables' words. -/
def rTq21 : Cut2 where
  i := 2052
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 21))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[21]`'s `g_at`: the inlined carry-less product after the operands' reversal (XMM0's lanes ghosts 300 and 301, `TABLES.1`'s word reversed and `TABLES.0`'s; RCX and R15 those words). -/
def rRq21 : Cut2 where
  i := 2067
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 21)), (.r15, (.var 115))]
  vregs := [(.mm0, [.var 300, .var 301])]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[21]`'s `g_at`: after `OnceLock::initialize`. -/
def rIq21 : Cut2 where
  i := 2241
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 21))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `r[22]`'s `g_at`: the load of `gpow[i]` or `TABLES.0[i]`. -/
def rGq22 : Cut2 where
  i := 2026
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 22))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `r[22]`'s `g_at`: the loads of both tables' words. -/
def rTq22 : Cut2 where
  i := 2052
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 22))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[22]`'s `g_at`: the inlined carry-less product after the operands' reversal (XMM0's lanes ghosts 300 and 301, `TABLES.1`'s word reversed and `TABLES.0`'s; RCX and R15 those words). -/
def rRq22 : Cut2 where
  i := 2067
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 22)), (.r15, (.var 115))]
  vregs := [(.mm0, [.var 300, .var 301])]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[22]`'s `g_at`: after `OnceLock::initialize`. -/
def rIq22 : Cut2 where
  i := 2241
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 22))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `r[23]`'s `g_at`: the load of `gpow[i]` or `TABLES.0[i]`. -/
def rGq23 : Cut2 where
  i := 2026
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 23))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `r[23]`'s `g_at`: the loads of both tables' words. -/
def rTq23 : Cut2 where
  i := 2052
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 23))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[23]`'s `g_at`: the inlined carry-less product after the operands' reversal (XMM0's lanes ghosts 300 and 301, `TABLES.1`'s word reversed and `TABLES.0`'s; RCX and R15 those words). -/
def rRq23 : Cut2 where
  i := 2067
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 23)), (.r15, (.var 115))]
  vregs := [(.mm0, [.var 300, .var 301])]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[23]`'s `g_at`: after `OnceLock::initialize`. -/
def rIq23 : Cut2 where
  i := 2241
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 23))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `r[24]`'s `g_at`: the load of `gpow[i]` or `TABLES.0[i]`. -/
def rGq24 : Cut2 where
  i := 2026
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 24))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `r[24]`'s `g_at`: the loads of both tables' words. -/
def rTq24 : Cut2 where
  i := 2052
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 24))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[24]`'s `g_at`: the inlined carry-less product after the operands' reversal (XMM0's lanes ghosts 300 and 301, `TABLES.1`'s word reversed and `TABLES.0`'s; RCX and R15 those words). -/
def rRq24 : Cut2 where
  i := 2067
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 24)), (.r15, (.var 115))]
  vregs := [(.mm0, [.var 300, .var 301])]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[24]`'s `g_at`: after `OnceLock::initialize`. -/
def rIq24 : Cut2 where
  i := 2241
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 24))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `r[25]`'s `g_at`: the load of `gpow[i]` or `TABLES.0[i]`. -/
def rGq25 : Cut2 where
  i := 2026
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 25))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `r[25]`'s `g_at`: the loads of both tables' words. -/
def rTq25 : Cut2 where
  i := 2052
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 25))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[25]`'s `g_at`: the inlined carry-less product after the operands' reversal (XMM0's lanes ghosts 300 and 301, `TABLES.1`'s word reversed and `TABLES.0`'s; RCX and R15 those words). -/
def rRq25 : Cut2 where
  i := 2067
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 25)), (.r15, (.var 115))]
  vregs := [(.mm0, [.var 300, .var 301])]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[25]`'s `g_at`: after `OnceLock::initialize`. -/
def rIq25 : Cut2 where
  i := 2241
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 25))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `r[26]`'s `g_at`: the load of `gpow[i]` or `TABLES.0[i]`. -/
def rGq26 : Cut2 where
  i := 2026
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 26))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `r[26]`'s `g_at`: the loads of both tables' words. -/
def rTq26 : Cut2 where
  i := 2052
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 26))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[26]`'s `g_at`: the inlined carry-less product after the operands' reversal (XMM0's lanes ghosts 300 and 301, `TABLES.1`'s word reversed and `TABLES.0`'s; RCX and R15 those words). -/
def rRq26 : Cut2 where
  i := 2067
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 26)), (.r15, (.var 115))]
  vregs := [(.mm0, [.var 300, .var 301])]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[26]`'s `g_at`: after `OnceLock::initialize`. -/
def rIq26 : Cut2 where
  i := 2241
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 26))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `r[27]`'s `g_at`: the load of `gpow[i]` or `TABLES.0[i]`. -/
def rGq27 : Cut2 where
  i := 2026
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 27))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `r[27]`'s `g_at`: the loads of both tables' words. -/
def rTq27 : Cut2 where
  i := 2052
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 27))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[27]`'s `g_at`: the inlined carry-less product after the operands' reversal (XMM0's lanes ghosts 300 and 301, `TABLES.1`'s word reversed and `TABLES.0`'s; RCX and R15 those words). -/
def rRq27 : Cut2 where
  i := 2067
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 27)), (.r15, (.var 115))]
  vregs := [(.mm0, [.var 300, .var 301])]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[27]`'s `g_at`: after `OnceLock::initialize`. -/
def rIq27 : Cut2 where
  i := 2241
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 27))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `r[28]`'s `g_at`: the load of `gpow[i]` or `TABLES.0[i]`. -/
def rGq28 : Cut2 where
  i := 2026
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 28))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `r[28]`'s `g_at`: the loads of both tables' words. -/
def rTq28 : Cut2 where
  i := 2052
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 28))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[28]`'s `g_at`: the inlined carry-less product after the operands' reversal (XMM0's lanes ghosts 300 and 301, `TABLES.1`'s word reversed and `TABLES.0`'s; RCX and R15 those words). -/
def rRq28 : Cut2 where
  i := 2067
  ret := 2241
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 28)), (.r15, (.var 115))]
  vregs := [(.mm0, [.var 300, .var 301])]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[28]`'s `g_at`: after `OnceLock::initialize`. -/
def rIq28 : Cut2 where
  i := 2241
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 28))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- `r[29]`'s `g_at`: the load of `gpow[i]` or `TABLES.0[i]`. -/
def rGq29 : Cut2 where
  i := 2026
  ret := 2474
  rs := baseRs ++ rowRs ++ [(28, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 29))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0)]
  ro := roRow ++ [25]
  dirty := dirtyAll
  labels := labs

/-- `r[29]`'s `g_at`: the loads of both tables' words. -/
def rTq29 : Cut2 where
  i := 2052
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rax, (.var 100)), (.rbx, (.var 101)), (.rcx, (.var 102)), (.rdx, (.var 103)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 29))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 101) (.lit 8))), 25, 0), ((mkAdd64 (.var 103) (mkBin .mul .W64 (.var 100) (.lit 8))), 26, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[29]`'s `g_at`: the inlined carry-less product after the operands' reversal (XMM0's lanes ghosts 300 and 301, `TABLES.1`'s word reversed and `TABLES.0`'s; RCX and R15 those words). -/
def rRq29 : Cut2 where
  i := 2067
  ret := 2474
  rs := baseRs ++ rowRs ++ [(28, 8), (29, 8)]
  regs := [(.rcx, (.var 102)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r13, (.lit 29)), (.r15, (.var 115))]
  vregs := [(.mm0, [.var 300, .var 301])]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll ++ (List.range 12).map fun k => alignFact (9 + k) 16
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow ++ [25, 26]
  dirty := dirtyAll
  labels := labs
  born := [25, 26]

/-- `r[29]`'s `g_at`: after `OnceLock::initialize`. -/
def rIq29 : Cut2 where
  i := 2241
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.lit 29))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 672, 704, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 2912, 2920, 2928, 2936, 3144, 3152, 3160, 3168, 3176, 3184, 3192, 3200, 3208, 3216, 3224, 3232, 3240, 3248, 3256, 3264, 3272, 3280, 3288, 3296, 3304, 3312, 3320, 3328, 3336, 3344, 3352, 3360, 3368, 3376, 3384, 3392, 3400, 3408, 3416, 3424] ++ zws [2944, 2952, 2960, 2968, 2976, 2984, 2992, 3000, 3008, 3016, 3024, 3032, 3040, 3048, 3056, 3064, 3072, 3080, 3088, 3096, 3104, 3112, 3120, 3128, 3136] ++ [⟨0, 488, 8, (.var 1060)⟩, ⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(.var 1060, 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- After the `memcpy` of the row's words. -/
def rC3 : Cut2 where
  i := 2323
  rs := baseRs ++ rowRs
  regs := [(.rbx, (.var 101)), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel)), (.r13, (.var 113)), (.r14, (.ptr 0 1944)), (.r15, (.var 115))]
  words := fws [16, 24, 48, 56, 64, 96, 128, 160, 192, 224, 256, 312, 320, 328, 344, 352, 384, 416, 448, 544, 576, 640, 648, 656, 664, 736, 768, 800, 832, 936, 944, 952, 960, 968, 976, 1280, 1288, 1296, 1304, 1312, 1320, 1328, 1336, 1344, 1352, 1360, 1368, 1376, 1384, 1392, 1400, 1408, 1416, 1424, 1432, 1440, 1448, 1456, 1464, 1472, 1480, 1488, 1496, 1504, 1512, 1536, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656, 1664, 1672, 1680, 1688, 1696, 1704, 1712, 1720, 1728, 1736, 1744, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2048, 2056, 2064, 2072, 2080, 2088, 2096, 2104, 2112, 2120, 2128, 2136, 2144, 2152, 2160, 2168, 2176, 2184, 2192, 2200, 2208, 2216, 2224, 2232, 2240, 2248, 2256, 2264, 2272, 2280, 2288, 2296, 2304, 2312, 2320, 2328, 2336, 2344, 2352, 2360, 2368, 2376, 2384, 2392, 2400, 2408, 2416, 2912, 2920, 2928, 2936] ++ [⟨0, 520, 8, jS1⟩] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls ++ [(keyRowR, 23, 0), (keyRowR', 23, 0)]
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 0 + 1` to `4 0 + 4`. -/
def rS0 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 1824)), (.rcx, (.lit 0)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 1 + 1` to `4 1 + 4`. -/
def rS1 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 1856)), (.rcx, (.lit 1024)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 2 + 1` to `4 2 + 4`. -/
def rS2 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 1888)), (.rcx, (.lit 2048)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 3 + 1` to `4 3 + 4`. -/
def rS3 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 1920)), (.rcx, (.lit 3072)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 4 + 1` to `4 4 + 4`. -/
def rS4 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 1952)), (.rcx, (.lit 4096)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 5 + 1` to `4 5 + 4`. -/
def rS5 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 1984)), (.rcx, (.lit 5120)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 6 + 1` to `4 6 + 4`. -/
def rS6 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 2016)), (.rcx, (.lit 6144)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 7 + 1` to `4 7 + 4`. -/
def rS7 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 2048)), (.rcx, (.lit 7168)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 8 + 1` to `4 8 + 4`. -/
def rS8 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 2080)), (.rcx, (.lit 8192)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 9 + 1` to `4 9 + 4`. -/
def rS9 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 2112)), (.rcx, (.lit 9216)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 10 + 1` to `4 10 + 4`. -/
def rS10 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 2144)), (.rcx, (.lit 10240)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 11 + 1` to `4 11 + 4`. -/
def rS11 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 2176)), (.rcx, (.lit 11264)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 12 + 1` to `4 12 + 4`. -/
def rS12 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 2208)), (.rcx, (.lit 12288)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 13 + 1` to `4 13 + 4`. -/
def rS13 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 2240)), (.rcx, (.lit 13312)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 14 + 1` to `4 14 + 4`. -/
def rS14 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 2272)), (.rcx, (.lit 14336)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 15 + 1` to `4 15 + 4`. -/
def rS15 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 2304)), (.rcx, (.lit 15360)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 16 + 1` to `4 16 + 4`. -/
def rS16 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 2336)), (.rcx, (.lit 16384)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 17 + 1` to `4 17 + 4`. -/
def rS17 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 2368)), (.rcx, (.lit 17408)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 18 + 1` to `4 18 + 4`. -/
def rS18 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 2400)), (.rcx, (.lit 18432)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 19 + 1` to `4 19 + 4`. -/
def rS19 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 2432)), (.rcx, (.lit 19456)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 20 + 1` to `4 20 + 4`. -/
def rS20 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 2464)), (.rcx, (.lit 20480)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 21 + 1` to `4 21 + 4`. -/
def rS21 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 2496)), (.rcx, (.lit 21504)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 22 + 1` to `4 22 + 4`. -/
def rS22 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 2528)), (.rcx, (.lit 22528)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 23 + 1` to `4 23 + 4`. -/
def rS23 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 2560)), (.rcx, (.lit 23552)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 24 + 1` to `4 24 + 4`. -/
def rS24 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 2592)), (.rcx, (.lit 24576)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 25 + 1` to `4 25 + 4`. -/
def rS25 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 2624)), (.rcx, (.lit 25600)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 26 + 1` to `4 26 + 4`. -/
def rS26 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 2656)), (.rcx, (.lit 26624)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 27 + 1` to `4 27 + 4`. -/
def rS27 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 2688)), (.rcx, (.lit 27648)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 28 + 1` to `4 28 + 4`. -/
def rS28 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 2720)), (.rcx, (.lit 28672)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 29 + 1` to `4 29 + 4`. -/
def rS29 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 2752)), (.rcx, (.lit 29696)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 30 + 1` to `4 30 + 4`. -/
def rS30 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 2784)), (.rcx, (.lit 30720)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 31 + 1` to `4 31 + 4`. -/
def rS31 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 2816)), (.rcx, (.lit 31744)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 32 + 1` to `4 32 + 4`. -/
def rS32 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 2848)), (.rcx, (.lit 32768)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-- The column stores, columns `4 33 + 1` to `4 33 + 4`. -/
def rS33 : Cut2 where
  i := 2405
  rs := baseRs ++ rowRs
  regs := [(.rax, (.ptr 0 2880)), (.rcx, (.lit 33792)), (.rsi, jS1), (.rdi, rdiS), (.rsp, (.ptr 0 8)), (.rbp, (.var 107)), (.r12, (.label ProverAsm.Statement.Build.X64.outputWindowsLabel))]
  words := fws [16, 24, 48, 56, 312, 320, 328, 344, 640, 648, 656, 664, 936, 944, 952, 960, 968, 976, 1760, 1768, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2912, 2920, 2928, 2936] ++ ctxWs
  bounds := (.var 50, 32) :: alignAll
  aliases := rowAls
  ro := roRow
  dirty := dirtyAll
  labels := labs

/-! ## An edge's ghosts -/

/-- The regions an edge into `B` takes from its source (`Block.pOf`) at most: every region into the product's cuts
`rRq` (the operands' words born at `rTq`); 22 into the rows' head `cW` (the chunk header, the row and its instruction
are each row's); 21 into the gather's loads `cL` (the lanes are each row's); else 25 (a load cut's 25 and 26 new at
each edge). -/
def edgeCap (B : Cut2) : Nat :=
  if B.i = rRq0.i then B.rs.length else if B.i = cW.i then 22 else if B.i = (cL 0).i then 21 else 25

/-- The ghosts of `B`'s vector lanes: the leaf's lanes there. -/
def vσ (B : Cut2) (S : SState) : List (Nat × Sym) :=
  B.vregs.foldl (fun σ q => match S.vreg q.1 with
    | some ls => σ ++ (q.2.zipIdx.filterMap fun (e, j) => match e with
        | .var x => some (x, vlaneAt ls j)
        | _ => none)
    | none => σ) []

/-- **The ghosts of an edge from `A` to `B`** at the leaf state `S`: `Block.mkσ`'s, with `edgeCap`, and the vector
lanes' (`vσ`). -/
def kσ (A B : Cut2) (S : SState) : List (Nat × Sym) := ProverAsm.Layout.FillJob.Block.mkσ edgeCap [] A B S ++ vσ B S

end

end ProverAsm.Layout.FillJob.Keccak
