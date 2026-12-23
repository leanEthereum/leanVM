module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverAsm.Statement.Runtime
public import Bridge.ProverAsm.Statement.Build.X64
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `layout::build` inlined into `cpu::prove_execution`: the fragment's cuts

The fragment of `ProverAsm.Contract.Layout.proveBuildLoc`, from directive 118 of
`ProverX64V3Clmul.Prove.CpuProveExecution.code` (`.LBB325_19`, pinned assembly line 100361) to directive 2656
(`leaq 536(%rsp), %rdi`, line 102975, before the call of `drop_glue::<Trace>`).

The fragment runs about 3300 directives: most of `118 … 2656`, and the out-of-line blocks it reaches (the
dispatches' slow paths and the panics from 6775 on, two wake loops at 2678 and 3437, `ipnsort`'s call at 7872).
Its segments, each with its own walks:

| segment | directives | what it runs |
| --- | --- | --- |
| S1 | 118 to 209 | the arguments' moves, `g_powers`' length `n` and buffer (`malloc` 186), `IN_TASK` |
| D1 | 209 to 339 | `g_powers`' dispatch (wake loop 551, `drain` 271, the join), or inline (377 to 525) |
| S2 | 339 to 1050 | `split_stack`: 35 `malloc`s (533 to 823), the placements (882, `ipnsort`, 915), `free` |
| D2 | 1050 to 1552 | the pad tail's dispatch (`drain` 1107, wake loop 1237), or `memset`s (1186 to 1226) |
| S3 | 1552 to 1856 | the pool's lanes, `block_lanes_into` (1828) |
| D3 | 1856 to 2009 | `write_committed`'s `run` dispatch (`drain` 1933), or its serial call (2008) |
| S4 | 2009 to 2174 | three `free`s, the tables' loop (head 2060, vtable calls 2067, 2075, 2112, `free` 2124) |
| D4 | 2174 to 2336 | the memory image's dispatch (`drain` 2231, wake loop 3447), or its serial call (2335) |
| S5 | 2336 to 2455 | the bytecode counters' set-up |
| D5 | 2455 to 2581 | the bytecode counters' dispatch (`drain` 2507, wake loop 2693 to 2789) |
| S6 | 2581 to 2656 | `IN_TASK` cleared, the `Witness`, `free`s, `memcpy` (2631), the pages freed (2639) |

A segment's start cut is its own; the segment before it ends at that cut. The stop calls (`stopSites`) end every
segment's walks (`Build.Stops`). This module holds what every segment shares and S1's cuts, `cT` (D1's start)
among them.

Every cut's region 0 is the enclosing frame, from the callees' return slot 8 bytes below RSP to `2888` above it, so
that frame slot `o(%rsp)` is offset `o + 8` of region 0 (`fsz = 8`: ghost 17 is RSP − 8). RSP is `0` modulo `16`
at the start, so the frame's slots that the code moves with an aligned move are aligned at `o + 8`
(`frameAligned`).

S1's cuts: `c0` the start (118); `cM` after `malloc` (187); `cZ` the buffer's join (`.LBB325_26`, 193); `cT`
after `__tls_get_addr` (209), where D1 begins. S1's regions: 1 the execution's 296 bytes (ghost 18, the frame word
`192(%rsp)`); 2 the steps' `Blocks` (ghost 19, RBX); 3 `malloc`'s GOT slot (ghost 20); 4 `IN_TASK`'s byte (ghost
56, `tb + dtpoff`, written by D1); 5 to 8 the GOT slots of `free`, `syscall`, `memset`, `memcpy` (ghosts 57, 58, 59,
70); 9 to 17 the read-only data at their labels that later segments read (`labR`): `TOPOLOGY` (80), `POOL` (81),
`GLOBAL_PANIC_COUNT` (82), `GLOBAL_COLUMN_BASES` (76), the five `dyn Table` vtables (71 to 75). Ghosts from 21: the
program's length (21, the frame word `112(%rsp)`, `proveBuildLoc.liveIn`), the buffer (22, `malloc`'s block or the
dangling `8`), `__tls_get_addr`'s result (23), the memory's length (24, the execution's word `24`), `cycles` (25, its
word `280`), `g_powers`' length `n` (26), the `Blocks`' three words (27 to 29), the `Layout`'s 26 words (30 to 55);
D1's from 83.
A cut's template holds no load (`tsub` rewrites none), so a word S1 loads and later code reads is a ghost, its value
over `c0`'s environment given by the edge (`σ0`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime (topologyLabel poolLabel globalPanicCountLabel)

@[expose] public section

/-- The fragment's jumps and those of the out-of-line blocks it reaches (`jumpTable code` restricted, so that the
kernel never searches the whole function). -/
def jt : List (Nat × Nat) :=
  [(152, 1284), (175, 179), (183, 191), (188, 7568), (190, 193), (211, 1291), (217, 1298), (225, 363),
   (229, 363), (232, 1309), (240, 1313), (244, 1321), (249, 1329), (263, 1341), (267, 540), (280, 276),
   (285, 292), (291, 287), (297, 1349), (301, 1356), (306, 1362), (312, 317), (316, 1396), (321, 1372),
   (323, 329), (328, 1402), (335, 1382), (338, 1391), (348, 1302), (357, 526), (371, 377), (376, 339),
   (381, 7240), (386, 450), (393, 458), (404, 464), (409, 436), (435, 466), (438, 411), (448, 411),
   (457, 394), (463, 405), (468, 373), (475, 493), (487, 479), (490, 373), (491, 498), (497, 373),
   (524, 501), (525, 373), (529, 571), (536, 574), (539, 359), (545, 551), (550, 268), (554, 547),
   (557, 547), (562, 547), (570, 547), (579, 7596), (590, 597), (611, 7462), (618, 607), (624, 7601),
   (629, 637), (642, 7632), (649, 7635), (656, 7639), (663, 7643), (670, 7647), (677, 7651), (684, 7655),
   (691, 7659), (699, 7663), (706, 7667), (713, 7671), (720, 7675), (727, 7679), (734, 7683), (741, 7687),
   (748, 7691), (755, 7695), (762, 7699), (769, 7703), (776, 7707), (783, 7711), (790, 7715), (797, 7719),
   (804, 7723), (811, 7727), (818, 7731), (825, 7735), (841, 894), (848, 839), (854, 7841), (867, 899),
   (873, 865), (877, 885), (893, 863), (898, 905), (904, 1408), (910, 924), (918, 7836), (920, 928),
   (923, 978), (927, 989), (930, 933), (932, 959), (953, 942), (956, 989), (958, 978), (975, 970),
   (977, 989), (988, 983), (992, 1028), (1010, 1268), (1013, 1277), (1015, 7523), (1026, 1004), (1027, 1032),
   (1034, 1038), (1052, 1457), (1056, 1464), (1061, 1175), (1065, 1175), (1068, 1468), (1075, 1472), (1079, 1480),
   (1084, 1487), (1099, 1498), (1103, 1227), (1114, 1110), (1120, 1126), (1125, 1121), (1132, 1506), (1136, 1513),
   (1141, 1519), (1147, 1152), (1151, 7245), (1156, 1529), (1158, 1164), (1163, 7253), (1168, 1541), (1170, 1552),
   (1177, 1552), (1181, 1186), (1185, 1552), (1190, 7528), (1195, 1204), (1202, 1182), (1203, 1212), (1211, 1182),
   (1216, 1182), (1226, 1182), (1232, 1237), (1236, 1104), (1240, 1233), (1243, 1233), (1248, 1233), (1256, 1233),
   (1301, 218), (1312, 233), (1320, 245), (1328, 250), (1355, 302), (1361, 307), (1380, 324), (1381, 329),
   (1390, 339), (1399, 317), (1401, 317), (1405, 329), (1407, 329), (1411, 7867), (1417, 1430), (1429, 1453),
   (1434, 1425), (1446, 1418), (1449, 1439), (1452, 1421), (1456, 907), (1467, 1057), (1471, 1069), (1479, 1080),
   (1486, 1085), (1512, 1137), (1518, 1142), (1539, 1159), (1540, 1164), (1551, 1171), (1568, 1611), (1578, 1587),
   (1583, 1587), (1586, 1611), (1610, 1598), (1631, 7820), (1638, 1628), (1644, 7740), (1649, 7743), (1653, 7746),
   (1657, 7749), (1661, 7752), (1665, 7755), (1669, 7758), (1673, 7761), (1677, 7764), (1681, 7767), (1685, 7770),
   (1689, 7773), (1693, 7776), (1697, 7779), (1701, 7782), (1705, 7785), (1709, 7788), (1713, 7791), (1717, 7794),
   (1721, 7797), (1725, 7800), (1729, 7803), (1733, 7806), (1737, 7809), (1741, 7812), (1745, 7815), (1749, 7818),
   (1762, 6875), (1767, 1790), (1780, 7820), (1789, 1774), (1797, 6882), (1811, 6888), (1821, 1835), (1834, 1837),
   (1847, 6900), (1854, 6905), (1878, 6913), (1884, 6920), (1887, 2003), (1891, 2003), (1894, 7040), (1901, 7044),
   (1905, 7052), (1910, 7059), (1925, 7070), (1929, 2301), (1940, 1936), (1945, 1951), (1950, 1946), (1958, 7078),
   (1962, 7085), (1967, 7091), (1973, 1978), (1977, 7261), (1982, 7101), (1984, 1990), (1989, 7269), (1994, 7113),
   (1998, 2009), (2013, 2016), (2019, 2022), (2024, 2027), (2053, 2060), (2059, 2126), (2103, 6775), (2105, 6775),
   (2119, 6783), (2122, 2055), (2125, 2055), (2133, 6822), (2138, 6822), (2143, 6822), (2148, 6822), (2161, 2167),
   (2163, 2339), (2166, 2341), (2175, 6857), (2180, 7127), (2186, 2331), (2190, 2331), (2193, 7277), (2201, 7280),
   (2205, 7287), (2210, 7294), (2224, 7305), (2228, 3437), (2238, 2234), (2243, 2249), (2248, 2244), (2257, 7312),
   (2261, 7319), (2266, 7325), (2272, 2277), (2276, 7465), (2281, 7335), (2283, 2289), (2288, 7475), (2294, 7349),
   (2296, 2336), (2306, 2311), (2310, 1930), (2314, 2307), (2317, 2307), (2322, 2307), (2330, 2307), (2338, 2382),
   (2343, 2382), (2352, 2361), (2358, 7561), (2365, 7533), (2381, 2348), (2392, 6924), (2397, 7825), (2401, 2406),
   (2405, 2410), (2436, 2442), (2441, 2447), (2456, 6857), (2460, 6927), (2463, 2577), (2467, 2577), (2470, 7130),
   (2477, 7133), (2481, 7140), (2486, 7146), (2500, 7156), (2504, 2761), (2514, 2510), (2520, 2526), (2525, 2521),
   (2532, 7163), (2536, 7170), (2541, 7176), (2547, 2552), (2551, 7362), (2556, 7186), (2558, 2564), (2563, 7368),
   (2568, 7196), (2571, 2581), (2580, 2678), (2620, 2624), (2636, 2645), (2644, 2639), (2647, 2650), (2652, 2655),
   (2684, 2693), (2692, 2581), (2697, 7542), (2703, 2712), (2710, 2685), (2711, 2720), (2719, 2685), (2724, 2685),
   (2747, 7489), (2752, 7485), (2759, 2745), (2760, 2685), (2766, 2771), (2770, 2505), (2774, 2767), (2777, 2767),
   (2782, 2767), (2789, 2767), (3442, 3447), (3446, 2229), (3450, 3443), (3453, 3443), (3458, 3443), (3465, 3443),
   (6887, 6895), (6904, 6909), (6923, 1885), (6926, 2393), (6929, 2461), (7043, 1895), (7051, 1906), (7058, 1911),
   (7084, 1963), (7090, 1968), (7111, 1985), (7112, 1990), (7125, 2009), (7126, 1999), (7129, 2181), (7132, 2471),
   (7139, 2482), (7145, 2487), (7169, 2537), (7175, 2542), (7194, 2559), (7195, 2564), (7205, 2581), (7206, 2572),
   (7250, 1152), (7252, 1152), (7258, 1164), (7260, 1164), (7266, 1978), (7268, 1978), (7274, 1990), (7276, 1990),
   (7279, 2194), (7286, 2206), (7293, 2211), (7318, 2262), (7324, 2267), (7347, 2284), (7348, 2289), (7360, 2336),
   (7361, 2297), (7365, 2552), (7367, 2552), (7371, 2564), (7373, 2564), (7464, 593), (7472, 2277), (7474, 2277),
   (7482, 2289), (7484, 2289), (7536, 7563), (7634, 632), (7638, 632), (7642, 632), (7646, 632), (7650, 632),
   (7654, 632), (7658, 632), (7662, 632), (7666, 632), (7670, 632), (7674, 632), (7678, 632), (7682, 632),
   (7686, 632), (7690, 632), (7694, 632), (7698, 632), (7702, 632), (7706, 632), (7710, 632), (7714, 632),
   (7718, 632), (7722, 632), (7726, 632), (7730, 632), (7734, 632), (7739, 632), (7742, 7820), (7745, 7820),
   (7748, 7820), (7751, 7820), (7754, 7820), (7757, 7820), (7760, 7820), (7763, 7820), (7766, 7820), (7769, 7820),
   (7772, 7820), (7775, 7820), (7778, 7820), (7781, 7820), (7784, 7820), (7787, 7820), (7790, 7820), (7793, 7820),
   (7796, 7820), (7799, 7820), (7802, 7820), (7805, 7820), (7808, 7820), (7811, 7820), (7814, 7820), (7817, 7820),
   (7873, 907)]

/-- The calls of stop entries the fragment reaches: `capacity_overflow` (177), `handle_error` (361, 595, 635, 7571,
7599, 7604, 7839, 7844), `resume_unwind` (1173, 1394, 2001, 2299, 2575), `assert_failed` (1275, 6790, 6828, 6898),
`panic_fmt` (1282, 1296, 1307, 1462, 6862, 6880, 6918), `panic` (1289, 6911), `unwrap_failed` (1339, 1370, 1496, 1527,
7068, 7099, 7154, 7184, 7303, 7333), `slice_index_fail` (1347, 1504, 6781, 7076, 7161, 7310),
`panic_const_div_by_zero` (7243, 7531, 7545, 7827), `panic_bounds_check` (7494, 7526, 7566, 7823). -/
def stopSites : List Nat :=
  [177, 361, 595, 635, 1173, 1275, 1282, 1289, 1296, 1307, 1339, 1347, 1370, 1394, 1462, 1496,
   1504, 1527, 2001, 2299, 2575, 6781, 6790, 6828, 6862, 6880, 6898, 6911, 6918, 7068, 7076, 7099,
   7154, 7161, 7184, 7243, 7303, 7310, 7333, 7494, 7526, 7531, 7545, 7566, 7571, 7599, 7604, 7823,
   7827, 7839, 7844]

/-- The frame's 16-aligned slots the fragment moves with an aligned move: `160`, `688`, `1344` (each `+ 8`). -/
def frameAligned : List (Sym × Nat) := [alignFactAt 0 168 16, alignFactAt 0 696 16, alignFactAt 0 1352 16]

/-- The frame's ranges `(0, lo, hi)` the fragment may change: the callees' return slot and `proveBuildLoc`'s
`frame`, all of it but `472(%rsp)` (each `+ 8`). -/
def dirtyB : List (Nat × Nat × Nat) := [(0, 0, 480), (0, 488, 2896)]

/-! ## S1 -/

/-- The read-only data at their labels that the fragment reads past S1, regions 9 to 17 of every cut, each
`(label, base ghost, bytes)`: `TOPOLOGY`'s 20 bytes, `POOL`'s 12, `GLOBAL_PANIC_COUNT`'s 8 (the dispatches),
`GLOBAL_COLUMN_BASES` (`.Lanon.fa7bb112913a791c48da4d7d7df50f96.222`, six words), the five `dyn Table` vtables'
56 (S4). -/
def labR : List (Label × Nat × Nat) :=
  [(topologyLabel, 80, 20), (poolLabel, 81, 12), (globalPanicCountLabel, 82, 8),
    (ProverAsm.Statement.Build.X64.globalColumnBasesLabel, 76, 48),
    (ProverAsm.Statement.Build.X64.arithVtableLabel, 71, 56), (ProverAsm.Statement.Build.X64.setVtableLabel, 72, 56),
    (ProverAsm.Statement.Build.X64.derefVtableLabel, 73, 56), (ProverAsm.Statement.Build.X64.jumpVtableLabel, 74, 56),
    (ProverAsm.Statement.Build.X64.keccakVtableLabel, 75, 56)]

/-- S1's regions: the frame, the execution, the steps' `Blocks`, `malloc`'s GOT slot, `IN_TASK`'s byte, the GOT
slots of `free`, `syscall`, `memset` and `memcpy` (`gotS1`), the read-only data of `labR`, the program's `Vec` header (18,
R12's start value). -/
def rs1 : List (Nat × Nat) :=
  [(17, 2896), (18, 296), (19, 24), (20, 8), (56, 1), (57, 8), (58, 8), (59, 8), (70, 8)] ++ labR.map (·.2) ++
    [(Reg64.r12.idx, 24)]

/-- S1's label regions: the GOT slots, `labR`'s (region `9 + j` for its `j`th). -/
def labs1 : List (Label × Nat) :=
  [(gotLabel "malloc", 3), (gotLabel "free", 5), (gotLabel "syscall", 6), (gotLabel "memset", 7),
    (gotLabel "memcpy", 8), (topologyLabel, 9), (poolLabel, 10), (globalPanicCountLabel, 11),
    (ProverAsm.Statement.Build.X64.globalColumnBasesLabel, 12), (ProverAsm.Statement.Build.X64.arithVtableLabel, 13),
    (ProverAsm.Statement.Build.X64.setVtableLabel, 14), (ProverAsm.Statement.Build.X64.derefVtableLabel, 15),
    (ProverAsm.Statement.Build.X64.jumpVtableLabel, 16), (ProverAsm.Statement.Build.X64.keccakVtableLabel, 17)]

/-- S1's read-only regions: all but the frame and `IN_TASK`'s byte. -/
def ro1 : List Nat := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]

/-- The GOT slots the fragment reads past S1, regions 5 to 8 of every cut (a label region is inherited, never
born): `free`, `syscall` (the wake loops), `memset` (D2), `memcpy`. -/
def gotS1 : List Label := ["free", "syscall", "memset", "memcpy"]

/-- The words of `labR`'s regions the fragment reads: `GLOBAL_COLUMN_BASES`' (region 12), each `dyn Table` vtable's
`n_committed_columns`, `padding` and `fill` slots (regions 13 to 17, `tableVtables`' functions). -/
def labW : List Write :=
  [⟨12, 0, 8, .lit 6⟩, ⟨12, 8, 8, .lit 21⟩, ⟨12, 16, 8, .lit 36⟩, ⟨12, 24, 8, .lit 44⟩, ⟨12, 32, 8, .lit 59⟩,
    ⟨12, 40, 8, .lit 73⟩, ⟨13, 24, 8, .label ProverAsm.Statement.Build.X64.arithVtable.nCommitted⟩,
    ⟨13, 40, 8, .label ProverAsm.Statement.Build.X64.arithVtable.padding⟩,
    ⟨13, 48, 8, .label ProverAsm.Statement.Build.X64.arithVtable.fill⟩,
    ⟨14, 24, 8, .label ProverAsm.Statement.Build.X64.setVtable.nCommitted⟩,
    ⟨14, 40, 8, .label ProverAsm.Statement.Build.X64.setVtable.padding⟩,
    ⟨14, 48, 8, .label ProverAsm.Statement.Build.X64.setVtable.fill⟩,
    ⟨15, 24, 8, .label ProverAsm.Statement.Build.X64.derefVtable.nCommitted⟩,
    ⟨15, 40, 8, .label ProverAsm.Statement.Build.X64.derefVtable.padding⟩,
    ⟨15, 48, 8, .label ProverAsm.Statement.Build.X64.derefVtable.fill⟩,
    ⟨16, 24, 8, .label ProverAsm.Statement.Build.X64.jumpVtable.nCommitted⟩,
    ⟨16, 40, 8, .label ProverAsm.Statement.Build.X64.jumpVtable.padding⟩,
    ⟨16, 48, 8, .label ProverAsm.Statement.Build.X64.jumpVtable.fill⟩,
    ⟨17, 24, 8, .label ProverAsm.Statement.Build.X64.keccakVtable.nCommitted⟩,
    ⟨17, 40, 8, .label ProverAsm.Statement.Build.X64.keccakVtable.padding⟩,
    ⟨17, 48, 8, .label ProverAsm.Statement.Build.X64.keccakVtable.fill⟩]

/-- The words every cut of S1 knows: the GOT slots, the execution (`192(%rsp)`), the program's length
(`112(%rsp)`), `labW`. -/
def inW : List Write :=
  [⟨3, 0, 8, .label "malloc"⟩, ⟨5, 0, 8, .label "free"⟩, ⟨6, 0, 8, .label "syscall"⟩, ⟨7, 0, 8, .label "memset"⟩,
    ⟨8, 0, 8, .label "memcpy"⟩, ⟨0, 200, 8, .ptr 1 0⟩, ⟨0, 120, 8, .var 21⟩] ++ labW

/-- **The start**: RSP 8 into the frame, RBX the steps' `Blocks`, RBP `log2` of the program's length, R12 the
program, R13 `log_inv_rate`, R14 the result, R15 the start's; `malloc` returns to 187. -/
def c0 : Cut2 where
  i := 118
  rs := rs1
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 2 0), (.rbp, .var Reg64.rbp.idx), (.r12, .var Reg64.r12.idx),
    (.r13, .var Reg64.r13.idx), (.r14, .var Reg64.r14.idx), (.r15, .var Reg64.r15.idx)]
  words := inW
  bounds := frameAligned
  labels := labs1
  ro := ro1
  ret := 187

/-- The larger of the program's length and `mem_used` (the execution's word `288`), `cmova`'s. -/
def maxPS : Sym :=
  .ite (.and (.not (.cmp .ult .W64 (.var 21) (.load 1 288 8))) (.not (.cmp .eq .W64 (.var 21) (.load 1 288 8))))
    (.var 21) (.load 1 288 8)

/-- **`g_powers`' length** `n`: the larger of `maxPS` and the execution's word `272`, `160(%rsp)`. -/
def nS : Sym :=
  .ite (.and (.not (.cmp .ult .W64 (.load 1 272 8) maxPS)) (.not (.cmp .eq .W64 (.load 1 272 8) maxPS)))
    (.load 1 272 8) maxPS

/-- The words S1 writes before `g_powers`' buffer: the `Layout` copied from `2432(%rsp)` to `480(%rsp)` (ghosts 30
to 55), the `Blocks` (ghosts 27 to 29) copied to `688(%rsp)` and its words to `1256(%rsp)`, `912(%rsp)` and
`1336(%rsp)`, the program at `224` and `712`, the execution at `720`, `log_inv_rate` at `136`, `log2` of the
program's length at `1696`, the memory's length (ghost 24) at `456` and `2160`, `n` (ghost 26) at `160`,
`2^63 - 8` at `920`, `104(%rsp)` the `Layout`'s word `152` (ghost 49) (each `+ 8`). -/
def w1 : List Write :=
  [⟨0, 112, 8, .var 49⟩, ⟨0, 144, 8, .var 13⟩, ⟨0, 168, 8, .var 26⟩, ⟨0, 232, 8, .var 12⟩, ⟨0, 464, 8, .var 24⟩,
    ⟨0, 488, 8, .var 30⟩, ⟨0, 496, 8, .var 31⟩, ⟨0, 504, 8, .var 32⟩, ⟨0, 512, 8, .var 33⟩, ⟨0, 520, 8, .var 34⟩,
    ⟨0, 528, 8, .var 35⟩, ⟨0, 536, 8, .var 36⟩, ⟨0, 544, 8, .var 37⟩, ⟨0, 552, 8, .var 38⟩, ⟨0, 560, 8, .var 39⟩,
    ⟨0, 568, 8, .var 40⟩, ⟨0, 576, 8, .var 41⟩, ⟨0, 584, 8, .var 42⟩, ⟨0, 592, 8, .var 43⟩, ⟨0, 600, 8, .var 44⟩,
    ⟨0, 608, 8, .var 45⟩, ⟨0, 616, 8, .var 46⟩, ⟨0, 624, 8, .var 47⟩, ⟨0, 632, 8, .var 48⟩, ⟨0, 640, 8, .var 49⟩,
    ⟨0, 648, 8, .var 50⟩, ⟨0, 656, 8, .var 51⟩, ⟨0, 664, 8, .var 52⟩, ⟨0, 672, 8, .var 53⟩, ⟨0, 680, 8, .var 54⟩,
    ⟨0, 688, 8, .var 55⟩, ⟨0, 696, 8, .var 27⟩, ⟨0, 704, 8, .var 28⟩, ⟨0, 712, 8, .var 29⟩, ⟨0, 720, 8, .var 12⟩,
    ⟨0, 728, 8, .ptr 1 0⟩, ⟨0, 920, 8, .var 28⟩, ⟨0, 928, 8, .lit 9223372036854775800⟩, ⟨0, 1264, 8, .var 27⟩,
    ⟨0, 1344, 8, .var 29⟩, ⟨0, 1704, 8, .var 7⟩, ⟨0, 2168, 8, .var 24⟩]

/-- S1's callee-saved registers from `malloc` on: RSP, RBP `2^61 - 1`, R12 `cycles` (ghost 25), R14 the result,
R15 the start's. -/
def saved1 : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbp, .lit 2305843009213693951), (.r12, .var 25), (.r14, .var Reg64.r14.idx),
    (.r15, .var Reg64.r15.idx)]

/-- The ghosts of the edges from `c0`: the memory's length (24), `cycles` (25), `n` (26), the `Blocks`' words (27
to 29), the `Layout`'s 26 words (30 to 55), over `c0`'s environment. -/
def σ0 : List (Nat × Sym) :=
  [(24, .load 1 24 8), (25, .load 1 280 8), (26, nS), (27, .load 2 0 8), (28, .load 2 8 8), (29, .load 2 16 8)] ++
    (List.range 26).map fun i => (30 + i, .load 0 (2440 + 8 * i) 8)

/-- **After `malloc`** of `g_powers`' buffer (187): RAX the block (ghost 22), RBX its bytes, `8 n`. -/
def cM : Cut2 where
  i := 187
  rs := rs1
  regs := saved1 ++ [(.rax, .var 22), (.rbx, .bin .mul .W64 (.var 26) (.lit 8))]
  words := inW ++ w1
  bounds := frameAligned
  dirty := dirtyB
  labels := labs1
  ro := ro1

/-- **The buffer's join** (`.LBB325_26`, 193): R13 the buffer (ghost 22); `__tls_get_addr` returns to 209. -/
def cZ : Cut2 where
  i := 193
  rs := rs1
  regs := saved1 ++ [(.r13, .var 22)]
  words := inW ++ w1
  bounds := frameAligned
  dirty := dirtyB
  labels := labs1
  ro := ro1
  ret := 209

/-- The words of `g_powers`' job before `__tls_get_addr`: the closure's (zero-sized) environment `191(%rsp)` at
`1712`, the chunk view (the buffer, `4096`, `n`) at `1344`, the pair of their addresses at `2192`, its address at
`96` and `320` (each `+ 8`). -/
def wJ : List Write :=
  [⟨0, 104, 8, .ptr 0 1352⟩, ⟨0, 328, 8, .ptr 0 2200⟩, ⟨0, 1352, 8, .var 22⟩, ⟨0, 1360, 8, .lit 4096⟩,
    ⟨0, 1368, 8, .var 26⟩, ⟨0, 1720, 8, .ptr 0 199⟩, ⟨0, 2200, 8, .ptr 0 1720⟩, ⟨0, 2208, 8, .ptr 0 1352⟩]

/-- `IN_TASK`'s `tls_index` (`…@TLSLD`), `__tls_get_addr`'s argument. -/
def inTaskTlsIndex : Label :=
  "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@TLSLD"

/-- `IN_TASK`'s offset in its module's block of thread-local storage (`…@DTPOFF`). -/
def inTaskDtpoff : Label :=
  "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"

/-- **After `__tls_get_addr`** (209), where `g_powers`' dispatch (D1) begins: RAX the thread's block of
thread-local storage (ghost 23), `IN_TASK` (region 4) at its `@DTPOFF`, R13 the buffer. -/
def cT : Cut2 where
  i := 209
  rs := rs1
  regs := saved1 ++ [(.rax, .var 23), (.r13, .var 22)]
  words := inW ++ w1 ++ wJ
  bounds := frameAligned
  aliases := [(.bin .add .W64 (.var 23) (.label inTaskDtpoff), 4, 0)]
  dirty := dirtyB
  labels := labs1
  ro := ro1

/-- S1's cuts' directives. -/
def cuts1 : List Nat := [187, 193, 209] ++ stopSites

end

end ProverAsm.Layout.X64.Build
