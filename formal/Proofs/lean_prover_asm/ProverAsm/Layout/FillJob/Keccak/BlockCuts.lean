module

public import Elf.X64.Sym.Cfg.Cut2
public import ProverAsm.Layout.FillJob.Keccak.PermLayout

/-!
# `KECCAK`'s block closure: the cuts

The piece of `KECCAK`'s trampoline (`Contract.Layout.FillJobKeccak.code`) from `FillPieces.keccakHd` (82) to
`FillPieces.keccakTl` (2481, `.LClosure0Closure2_229`), as a fragment entered with `fsz = 8` (`Layout.FillJob.Block.Base`):
region 0 is the trampoline's frame from RSP − 8, `51488 + 8` bytes, so the frame slot `o(%rsp)` is offset `o + 8` of
region 0.

The closure (`KeccakTable::fill`'s, `FillClosureAt .keccak`): the block's input lanes zeroed (`memset`) and gathered,
row `j` of the block's lanes `ctx.keccak_inputs[l · h + 32 t + j]` (`h` the height) at `3592 + 200 j`; copied to the
outputs at `9992` (`memcpy`); the outputs permuted four at a time (`keccak_f_many`'s AVX2 loop, `Keccak.Perm`: the
four states interleaved at `1760`, permuted, scattered back), the rest one at a time (`keccak_f`); then each row
written (`.LClosure0Closure2_48`, its cuts `Keccak.RowCuts`).

The regions, every cut: 0 the frame; 1 the closure (16 bytes: `ctx`, the height's word); 2 `ctx`'s 96 bytes; 3 the
height's word; 4 `TABLES`' 56 bytes (a label region); 5 and 6 the GOT's `memset` and `memcpy` words; 7 and 8
`INPUT_WINDOWS` and `OUTPUT_WINDOWS`; 9 to 20 the rows' inlined carry-less product's constants (`.LCPI420_2` to `_14`),
all label regions. The gather's and the groups' cuts are one per row `j` or group `g` (`cG j`, `cGr g`, …), so every
access to the frame is at a constant offset; `keccak_f`'s loop has two generic cuts (`cK`, `cKr`), RBX `200` times the
states left. `cL j` adds the 25 lanes it loads (regions 21 to 45, by aliases on their addresses). Read-only but the
frame and, past the start, `TABLES`.

Ghosts: 40 to 47 `ctx`'s words (the lanes' buffer and length, the trace, `gpow`'s buffer and length, the
instructions' buffer and length) and the height; register `r` is ghost `100 + r.idx`, the frame word at `o(%rsp)`
ghost `1000 + o / 8`, lane `j` of vector register `mm i` ghost `300 + 4 i + j`.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The piece's jumps (`jumpTable code` from the piece on, a literal). -/
def jt : List (Nat × Nat) := [(83,2481),(101,2476),(191,2671),(195,2699),(199,2699),(203,2647),(207,2699),(211,2666),(215,2699),(219,2699),(223,2699),(227,2642),(231,2699),(235,2662),(239,2699),(243,2637),(247,2657),(251,2632),(255,2652),(259,2680),(263,2699),(267,2690),(271,2699),(275,2675),(279,2684),(283,2699),(287,2699),(400,189),(408,1003),(433,421),(940,502),(999,989),(1002,412),(1005,1029),(1028,1022),(1044,2721),(1051,2717),(1060,2714),(1067,2585),(1094,1104),(1097,2600),(1102,1106),(1129,2600),(1133,2600),(1135,2600),(1137,2600),(1173,1179),(1177,1226),(1182,2423),(1186,1216),(1190,2625),(1193,2628),(1215,1223),(1219,2706),(1231,1315),(1237,1363),(1244,1412),(1252,1463),(1260,1514),(1268,1565),(1276,1616),(1284,1667),(1292,1718),(1300,1769),(1308,1820),(1313,1864),(1318,2427),(1322,1351),(1326,2625),(1329,2628),(1350,1357),(1354,2706),(1362,1238),(1366,2431),(1371,1400),(1375,2625),(1378,2628),(1399,1406),(1403,2706),(1411,1245),(1415,2435),(1420,1450),(1424,2625),(1427,2628),(1449,1457),(1453,2706),(1462,1253),(1466,2439),(1471,1501),(1475,2625),(1478,2628),(1500,1508),(1504,2706),(1513,1261),(1517,2443),(1522,1552),(1526,2625),(1529,2628),(1551,1559),(1555,2706),(1564,1269),(1568,2447),(1573,1603),(1577,2625),(1580,2628),(1602,1610),(1606,2706),(1615,1277),(1619,2451),(1624,1654),(1628,2625),(1631,2628),(1653,1661),(1657,2706),(1666,1285),(1670,2455),(1675,1705),(1679,2625),(1682,2628),(1704,1712),(1708,2706),(1717,1293),(1721,2459),(1726,1756),(1730,2625),(1733,2628),(1755,1763),(1759,2706),(1768,1301),(1772,2463),(1777,1807),(1781,2625),(1784,2628),(1806,1814),(1810,2706),(1819,1309),(1823,2467),(1828,1857),(1832,2625),(1835,2628),(1856,1864),(1860,2706),(1884,1894),(1893,1944),(1897,2578),(1899,1886),(1903,1914),(1906,1914),(1909,1914),(1912,2621),(1922,1888),(1926,1934),(1929,1934),(1932,1934),(1942,1888),(1963,1972),(1971,2002),(1975,2578),(1977,1965),(1991,1967),(2000,1967),(2021,2031),(2030,2243),(2035,2023),(2038,2238),(2042,2232),(2046,2607),(2049,2610),(2230,2031),(2231,2243),(2235,2614),(2237,2025),(2241,2039),(2264,2271),(2269,2316),(2276,2471),(2280,2309),(2284,2625),(2287,2628),(2308,2316),(2312,2706),(2403,2418),(2417,2405),(2421,1034),(2422,2476),(2426,1183),(2430,1319),(2434,1367),(2438,1416),(2442,1467),(2446,1518),(2450,1569),(2454,1620),(2458,1671),(2462,1722),(2466,1773),(2470,1824),(2474,2277),(2495,2514),(2513,52),(2518,2509),(2541,2497),(2565,2555),(2566,2497),(2584,2712),(2599,2712),(2606,2712),(2609,2616),(2613,2616),(2620,2712),(2624,2708),(2627,2708),(2631,2708),(2636,2699),(2641,2695),(2646,2699),(2651,2699),(2656,2699),(2661,2699),(2665,2693),(2670,2699),(2674,2699),(2679,2695),(2683,2695),(2689,2695),(2705,2712),(2716,2701),(2720,2701),(2723,2701)]

/-- `g_pow`'s `TABLES`. -/
def tLabel : Label := ProverAsm.Statement.Build.X64.gPowTablesLabel

/-- The label regions: `TABLES`, the GOT's `memset` and `memcpy` words. -/
def labs : List (Label × Nat) :=
  [(tLabel, 4), (gotLabel "memset", 5), (gotLabel "memcpy", 6),
    (ProverAsm.Statement.Build.X64.inputWindowsLabel, 7), (ProverAsm.Statement.Build.X64.outputWindowsLabel, 8),
    (".LCPI420_2", 9), (".LCPI420_3", 10), (".LCPI420_4", 11), (".LCPI420_5", 12), (".LCPI420_6", 13),
    (".LCPI420_7", 14), (".LCPI420_8", 15), (".LCPI420_9", 16), (".LCPI420_10", 17), (".LCPI420_11", 18),
    (".LCPI420_12", 19), (".LCPI420_14", 20)]

/-- The frame and `TABLES`, the ranges a cut's walks may write. -/
def dirtyAll : List (Nat × Nat × Nat) := [(0, 0, 51496), (4, 0, 56)]

/-- An address `b + s i + d` as the executor computes it (`SState.addr`). -/
def ea (b i : Sym) (s : Nat) (d : Int) : Sym := mkAdd64 (mkAdd64 b (mkBin .mul .W64 i (.lit s))) (.lit d.toNat)

/-- The frame's aligned offsets: `o(%rsp)` for `o` a multiple of `32` up to `3520`, and of `16` in the 4-way lanes'
buffer (`1760` to `2560`), which the piece's aligned vector accesses use. RSP is `0` modulo `32` (`FrameAt`). -/
def alignAll : List (Sym × Nat) :=
  ((List.range 111).map fun k => alignFactAt 0 (32 * k + 8) 32) ++
    ((List.range 51).map fun k => alignFactAt 0 (1760 + 16 * k + 8) 16)

/-- The regions of every cut. -/
def baseRs : List (Nat × Nat) :=
  [(17, 51496), (18, 16), (19, 96), (20, 8), (21, 56), (22, 8), (23, 8), (30, 1944), (31, 2592), (200, 16), (201, 16),
    (202, 16), (203, 16), (204, 32), (205, 32), (206, 32), (207, 32), (208, 32), (209, 32), (210, 32), (211, 32)]

/-- The read-only regions of every cut: all but the frame. -/
def roBase : List Nat := (List.range 20).map (1 + ·)

/-- The frame's live slots (`FillJobKeccak.keep`): the task's words, the closure, `clmul`'s mask. -/
def keepWs : List Write := [⟨0, 32, 8, .var 1003⟩, ⟨0, 320, 8, .var 1039⟩, ⟨0, 336, 8, .var 1041⟩, ⟨0, 648, 8, .var 1080⟩, ⟨0, 656, 8, .var 1081⟩, ⟨0, 664, 8, .var 1082⟩, ⟨0, 672, 8, .var 1083⟩, ⟨0, 952, 8, .ptr 1 0⟩, ⟨0, 960, 8, .var 1119⟩, ⟨0, 968, 8, .var 1120⟩, ⟨0, 976, 8, .var 1121⟩, ⟨0, 984, 8, .var 1122⟩, ⟨0, 2920, 8, .lit 0x8888888888888888⟩, ⟨0, 2928, 8, .lit 0x8888888888888888⟩, ⟨0, 2936, 8, .lit 0x8888888888888888⟩, ⟨0, 2944, 8, .lit 0x8888888888888888⟩]

/-- The closure's words and `ctx`'s. -/
def ctxWs : List Write := [⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨2, 72, 8, .var 40⟩, ⟨2, 80, 8, .var 41⟩, ⟨2, 24, 8, .var 42⟩, ⟨2, 40, 8, .var 43⟩, ⟨2, 48, 8, .var 44⟩, ⟨2, 56, 8, .var 45⟩, ⟨2, 64, 8, .var 46⟩, ⟨3, 0, 8, .var 47⟩]

/-- The frame words the gather reads that the piece does not write before it: the start's. -/
def startWs : List Write := [⟨0, 1136, 8, .var 1141⟩, ⟨0, 1144, 8, .var 1142⟩, ⟨0, 1152, 8, .var 1143⟩, ⟨0, 1168, 8, .var 1145⟩, ⟨0, 1176, 8, .var 1146⟩, ⟨0, 1184, 8, .var 1147⟩, ⟨0, 1200, 8, .var 1149⟩, ⟨0, 1208, 8, .var 1150⟩, ⟨0, 1216, 8, .var 1151⟩, ⟨0, 1232, 8, .var 1153⟩, ⟨0, 1240, 8, .var 1154⟩, ⟨0, 1248, 8, .var 1155⟩]

/-- The frame words the gather reads: `ctx` (`16(%rsp)`, stored from R15 before the loop), the lanes' addresses'
offsets it computes before its loop. -/
def gatherWs : List Write := [⟨0, 24, 8, .ptr 2 0⟩, ⟨0, 40, 8, .var 1004⟩, ⟨0, 48, 8, .var 1005⟩, ⟨0, 56, 8, .var 1006⟩, ⟨0, 64, 8, .var 1007⟩, ⟨0, 328, 8, .var 1040⟩, ⟨0, 344, 8, .var 1042⟩, ⟨0, 352, 8, .var 1043⟩, ⟨0, 632, 8, .var 1078⟩, ⟨0, 640, 8, .var 1079⟩, ⟨0, 680, 8, .var 1084⟩, ⟨0, 712, 8, .var 1088⟩, ⟨0, 744, 8, .var 1092⟩, ⟨0, 776, 8, .var 1096⟩, ⟨0, 840, 8, .var 1104⟩, ⟨0, 872, 8, .var 1108⟩, ⟨0, 928, 8, .var 1115⟩, ⟨0, 936, 8, .var 1116⟩, ⟨0, 944, 8, .var 1117⟩, ⟨0, 992, 8, .var 1123⟩, ⟨0, 1000, 8, .var 1124⟩, ⟨0, 1008, 8, .var 1125⟩, ⟨0, 1016, 8, .var 1126⟩, ⟨0, 1024, 8, .var 1127⟩, ⟨0, 1032, 8, .var 1128⟩, ⟨0, 1040, 8, .var 1129⟩, ⟨0, 1048, 8, .var 1130⟩, ⟨0, 1056, 8, .var 1131⟩, ⟨0, 1064, 8, .var 1132⟩, ⟨0, 1072, 8, .var 1133⟩, ⟨0, 1080, 8, .var 1134⟩, ⟨0, 1088, 8, .var 1135⟩, ⟨0, 1096, 8, .var 1136⟩, ⟨0, 1104, 8, .var 1137⟩, ⟨0, 1112, 8, .var 1138⟩, ⟨0, 1120, 8, .var 1139⟩, ⟨0, 1128, 8, .var 1140⟩, ⟨0, 1136, 8, .var 1141⟩, ⟨0, 1144, 8, .var 1142⟩, ⟨0, 1152, 8, .var 1143⟩, ⟨0, 1160, 8, .var 1144⟩, ⟨0, 1168, 8, .var 1145⟩, ⟨0, 1176, 8, .var 1146⟩, ⟨0, 1184, 8, .var 1147⟩, ⟨0, 1192, 8, .var 1148⟩, ⟨0, 1200, 8, .var 1149⟩, ⟨0, 1208, 8, .var 1150⟩, ⟨0, 1216, 8, .var 1151⟩, ⟨0, 1224, 8, .var 1152⟩, ⟨0, 1232, 8, .var 1153⟩, ⟨0, 1240, 8, .var 1154⟩, ⟨0, 1248, 8, .var 1155⟩, ⟨0, 1256, 8, .var 1156⟩]

/-- The frame words past the gather: the block's row count, the height, `t`, the trace rows' count, `ctx`. -/
def postWs : List Write := [⟨0, 56, 8, .var 1006⟩, ⟨0, 64, 8, .var 1007⟩, ⟨0, 328, 8, .var 1040⟩, ⟨0, 352, 8, .var 1043⟩, ⟨0, 944, 8, .var 1117⟩, ⟨0, 24, 8, .ptr 2 0⟩]

/-- Every register its ghost, but RSP the frame's base and those `ov` sets. -/
def regsOv (ov : List (Reg64 × Sym)) : List (Reg64 × Sym) :=
  (.rsp, .ptr 0 8) :: [Reg64.rax, .rcx, .rdx, .rbx, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15].map
    fun r => (r, (ov.lookup r).getD (.var (100 + r.idx)))

/-- A cut at `i` of the frame and the regions of every cut. -/
def frameCut (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 where
  i := i
  rs := baseRs
  regs := regs
  words := words
  bounds := alignAll
  ro := roBase
  dirty := dirtyAll
  labels := labs

/-- The piece's start (`FillPieces.keccakHd`): the guard `32 t < nRows`. -/
def c0 : Cut2 :=
  { frameCut 82 [(.rsp, .ptr 0 8), (.rbx, .var 103), (.rbp, .var 105), (.r12, .var 112), (.r13, .var 113),
      (.r14, .var 114), (.r15, .var 115), (.rcx, .var 101), (.rdx, .var 101)] (keepWs ++ startWs ++ ctxWs) with
    dirty := [], ret := 99 }

/-- After the `memset` of the block's input lanes (`3592(%rsp)`, `32 · 200` bytes). -/
def cM0 : Cut2 :=
  frameCut 99 [(.rsp, .ptr 0 8), (.rbx, .ptr 3 0), (.rbp, .var 105), (.r12, .var 112), (.r13, .var 113),
    (.r14, .ptr 0 3600), (.r15, .ptr 2 0)] (keepWs ++ [⟨0, 56, 8, .var 1006⟩, ⟨0, 64, 8, .var 1007⟩, ⟨0, 328, 8, .var 1040⟩, ⟨0, 352, 8, .var 1043⟩, ⟨0, 944, 8, .var 1117⟩] ++ startWs ++ ctxWs)

/-- The gather loop's head (`.LClosure0Closure2_8`) at row `j`, R9 its 200 bytes of lanes. -/
def cG (j : Nat) : Cut2 :=
  frameCut 189 (regsOv [(.r13, .lit j), (.r9, .ptr 0 (3600 + 200 * j))]) (keepWs ++ gatherWs ++ ctxWs)

/-- The gather's lane offsets (ghost, `c`): the frame word holding `c · height + 32 t`, lane `c`'s first index. -/
def laneIxG : List (Nat × Nat) :=
  [(1092, 1), (1088, 2), (1084, 3), (1104, 4), (1108, 5), (1156, 6), (1140, 7), (1152, 8), (1148, 9), (1144, 10),
    (1139, 11), (1138, 12), (1137, 13), (1136, 14), (1135, 15), (1134, 16), (1133, 17), (1132, 18), (1131, 19),
    (1130, 20), (1129, 21), (1128, 22), (1127, 23), (1126, 24)]

/-- The address of lane `l < 25` of row `32 t + j` the gather loads: `ib + 8 (32 t + j) + 8 l h`, `ib` and `8 h` the
frame words at `992` and `336` (ghosts 1124 and 1042), as the code sums them (`8 h` in R15, ghost 115). -/
def laneKey (j : Nat) : Nat → Sym
  | 0 => ea (.var 1124) (.lit j) 8 0
  | 1 => ea (.var 1123) (.lit j) 8 0
  | 2 => ea (ea (.var 1124) (.lit j) 8 0) (.var 1042) 1 0
  | l + 3 => if l + 3 = 24 then ea (.var 115) (laneSum j l) 1 0 else ea (laneSum j l) (.var 115) 1 0
where
  /-- The running sum the code keeps in RCX before lane `l + 3`. -/
  laneSum (j : Nat) : Nat → Sym
    | 0 => mkBin .add .W64 (.var 1042) (ea (.var 1124) (.lit j) 8 0)
    | l + 1 => mkBin .add .W64 (.var 115) (laneSum j l)

/-- Row `j`'s 25 loads, after their bounds checks: lane `l` of row `32 t + j`, region `21 + l` (`laneKey`). -/
def cL (j : Nat) : Cut2 :=
  { frameCut 288 (regsOv [(.r13, .lit j), (.r9, .ptr 0 (3600 + 200 * j))]) (keepWs ++ gatherWs ++ ctxWs) with
    rs := baseRs ++ (List.range 25).map fun l => (60 + l, 8)
    aliases := (List.range 25).map fun l => (laneKey j l, 21 + l, 0)
    ro := roBase ++ (List.range 25).map (21 + ·)
    ret := 405 }

/-- After the `memcpy` of the inputs to the outputs (`9992(%rsp)`). -/
def cC1 : Cut2 := frameCut 405 (regsOv []) (keepWs ++ postWs ++ ctxWs)

/-- The group loop's head (`.LClosure0Closure2_36`) at group `g`: four states from `9992 + 800 g`. -/
def cGr (g : Nat) : Cut2 :=
  { frameCut 412 (regsOv [(.r12, .ptr 0 (10000 + 800 * g))]) (keepWs ++ postWs ++ ctxWs) with ret := 418 }

/-- After the `memset` of the 4-way lanes (`1760(%rsp)`, 800 bytes), group `g`. -/
def cM1 (g : Nat) : Cut2 := { cGr g with i := 418, ret := 0 }

/-- The 4-way Keccak-f loop's head (`Keccak.PermLayout`'s `permOff`), group `g`: no walk, `Keccak.loop_ok.permute_spec` runs
it. -/
def cP (g : Nat) : Cut2 := { cGr g with i := 502, ret := 0 }

/-- After the 4-way Keccak-f loop, group `g`: the lanes in the frame and five vector registers, stored back, then
scattered to the four states. -/
def cA (g : Nat) : Cut2 :=
  { cGr g with
    i := 941
    ret := 0
    vregs := [(RegMm.mm12, 12), (.mm6, 6), (.mm5, 5), (.mm7, 7), (.mm8, 8)].map fun (r, i) =>
      (r, (List.range 4).map fun j => .var (300 + 4 * i + j)) }

/-- After the groups (`.LClosure0Closure2_43`): the remaining `len mod 4` states. -/
def cR : Cut2 := frameCut 1003 (regsOv []) (keepWs ++ postWs ++ ctxWs)

/-- The `keccak_f` loop's head (`.LClosure0Closure2_45`): RDI the next state's 200 bytes (ghost 105), RBX `200` times
the states left. -/
def cK : Cut2 := { frameCut 1022 (regsOv []) (keepWs ++ postWs ++ ctxWs) with ret := 1026 }

/-- After `keccak_f`'s return: R14 the next state's address. -/
def cKr : Cut2 := frameCut 1026 (regsOv []) (keepWs ++ postWs ++ ctxWs)

/-- **The piece's end** (`FillPieces.keccakTl`, `.LClosure0Closure2_229`): RBX, RBP, R12, R13 and R14 the start's. -/
def cE : Cut2 :=
  frameCut 2481 [(.rsp, .ptr 0 8), (.rbx, .var 103), (.rbp, .var 105), (.r12, .var 112), (.r13, .var 113),
    (.r14, .var 114)] (keepWs ++ ctxWs)

/-- The cuts' directives, the rows' (`Keccak.RowCuts`) and `FillPieces.keccakTl` among them, and the calls of the
panics (`panic_fmt` at 2598, `Option::expect_failed` at 2605, `panic_bounds_check` at 2619, 2704 and 2711), where the
walks stop so that a cut's every call leaf returns where its `ret` says. -/
def cuts : List Nat := [82, 99, 189, 288, 405, 412, 418, 502, 941, 1003, 1022, 1026, 1034, 1175, 1196, 1200, 1221, 1234, 1241, 1248, 1256, 1264, 1272, 1280, 1288, 1296, 1304, 1312, 1332, 1336, 1356, 1381, 1385, 1405, 1430, 1434, 1455, 1481, 1485, 1506, 1532, 1536, 1557, 1583, 1587, 1608, 1634, 1638, 1659, 1685, 1689, 1710, 1736, 1740, 1761, 1787, 1791, 1812, 1838, 1842, 1862, 1864, 1882, 1961, 2011, 2026, 2052, 2067, 2241, 2266, 2290, 2294, 2314, 2323, 2405, 2426, 2430, 2434, 2438, 2442, 2446, 2450, 2454, 2458, 2462, 2466, 2470, 2474, 2481, 2598, 2605, 2619, 2704, 2711]

end

end ProverAsm.Layout.FillJob.Keccak
