module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `Witness::prove`'s cuts (x86-64)

The cuts of `WitnessProve.code` before its first dispatch. The regions: `0` the frame (ghost `17`,
`2016` bytes: `16` below RSP, where a call pushes its return address, the `1992` bytes of the
frame, the return address), so that a code offset `o` of RSP is region `0`'s `o + 16` and the
region's base is `16`-aligned; `1` the opening
(RDI, `48` bytes); `2` the witness (RSI, `88`); `3` the transcript (RDX, `288`); `4` the output
claim (R9, `96`); `5`, `6`, `7` the GOT slots of `malloc`, `memcpy` and `free`.

The ghosts: `0` to `17` the entry's; `30` `depth`, `31` `n_log`; `32`, `34` AX after the first two
divisions, `33` the block's length; `35` to `37` the segment's `Vec`; `38` the point's buffer, `39`
its capacity, `40` its length; `41` `output.instance`'s pointer; `43` the weights' clone, `44`,
`45` the weights' length and pointer.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

def gotS : List Label := ["malloc", "memcpy", "free"]

/-- The jumps' targets, `jumpTable code` written out: the kernel computes `jumpTable` with a
search of the whole code per jump, which for a jump late in this code's 3066 directives takes more
memory than a build has. A walk only takes it as a hint (it checks each target). -/
def jt : List (Nat × Nat) :=
  [(17, 2088), (21, 2557), (26, 29), (28, 40), (46, 2094), (48, 51), (50, 60), (65, 2101),
    (76, 81), (80, 2634), (90, 101), (97, 104), (100, 78), (111, 2137), (114, 125), (132, 2147),
    (134, 144), (149, 167), (157, 2565), (166, 170), (175, 178), (177, 187), (192, 2157),
    (195, 2162), (200, 2560), (249, 254), (253, 256), (282, 419), (291, 2170), (297, 308),
    (301, 314), (306, 295), (307, 314), (312, 289), (313, 421), (318, 2570), (321, 438),
    (331, 341), (340, 443), (352, 2108), (354, 2112), (360, 371), (364, 378), (369, 358),
    (370, 378), (375, 347), (376, 648), (381, 333), (389, 590), (394, 401), (399, 406),
    (400, 2582), (405, 2582), (417, 341), (418, 443), (428, 448), (436, 600), (437, 665),
    (447, 429), (459, 2173), (465, 476), (469, 486), (474, 463), (475, 486), (480, 457),
    (484, 600), (485, 665), (490, 2573), (493, 593), (514, 2116), (516, 2123), (522, 533),
    (526, 540), (531, 520), (532, 540), (537, 507), (538, 658), (543, 568), (554, 633), (560, 572),
    (566, 578), (567, 2584), (571, 584), (577, 2584), (588, 502), (589, 433), (592, 637),
    (599, 665), (603, 616), (615, 665), (622, 624), (626, 2079), (629, 605), (632, 605),
    (647, 2634), (656, 448), (657, 429), (664, 600), (668, 700), (671, 684), (683, 702),
    (689, 691), (693, 2079), (696, 673), (699, 673), (710, 718), (717, 2634), (720, 728),
    (725, 2594), (727, 731), (747, 2187), (752, 2193), (756, 874), (760, 874), (763, 2196),
    (771, 2199), (775, 2206), (780, 2213), (794, 2224), (798, 928), (809, 805), (814, 821),
    (820, 816), (827, 2231), (831, 2238), (836, 2244), (842, 847), (846, 2306), (851, 2259),
    (853, 859), (858, 2314), (865, 2271), (868, 881), (873, 2634), (876, 881), (892, 898),
    (897, 2634), (900, 957), (906, 2603), (909, 964), (927, 970), (932, 938), (937, 799),
    (941, 934), (944, 934), (949, 934), (956, 934), (963, 910), (969, 1342), (986, 2254),
    (997, 1003), (1002, 1008), (1019, 2283), (1023, 2291), (1026, 1143), (1030, 1143),
    (1033, 2322), (1041, 2326), (1045, 2334), (1050, 2342), (1063, 2354), (1067, 1313),
    (1079, 1075), (1084, 1091), (1090, 1086), (1097, 2362), (1101, 2369), (1106, 2375),
    (1112, 1117), (1116, 2434), (1121, 2392), (1123, 1129), (1128, 2442), (1135, 2404),
    (1137, 1151), (1142, 2634), (1145, 1151), (1156, 1178), (1159, 1165), (1164, 1178),
    (1167, 1171), (1173, 1161), (1177, 1161), (1180, 1184), (1188, 1191), (1193, 1197),
    (1199, 1203), (1209, 1224), (1216, 2606), (1223, 1226), (1246, 2598), (1248, 1252),
    (1251, 1255), (1274, 2295), (1290, 1298), (1297, 2634), (1301, 1345), (1310, 1349),
    (1312, 1351), (1317, 1322), (1321, 1068), (1325, 1318), (1328, 1318), (1333, 1318),
    (1341, 1318), (1344, 974), (1348, 1355), (1354, 1292), (1357, 1394), (1364, 1367),
    (1366, 1383), (1380, 1372), (1382, 1394), (1393, 1389), (1407, 2385), (1411, 2415),
    (1415, 1558), (1419, 1558), (1422, 2450), (1429, 2454), (1433, 2462), (1438, 2470),
    (1453, 2481), (1457, 1912), (1469, 1465), (1474, 1481), (1480, 1476), (1486, 2489),
    (1490, 2496), (1495, 2502), (1501, 1506), (1505, 2545), (1510, 2512), (1512, 1518),
    (1517, 2551), (1523, 2522), (1525, 2530), (1530, 1582), (1545, 1551), (1550, 1590),
    (1553, 1547), (1557, 1547), (1569, 2624), (1576, 1822), (1581, 1830), (1593, 1598),
    (1600, 2419), (1603, 1610), (1613, 2299), (1649, 2426), (1666, 2611), (1725, 1727),
    (1730, 1743), (1736, 2621), (1742, 1745), (1749, 2616), (1774, 1777), (1776, 1786),
    (1803, 1810), (1809, 2634), (1812, 1943), (1818, 1805), (1821, 1945), (1841, 1847),
    (1846, 1526), (1854, 1843), (1865, 2539), (1868, 2535), (1910, 1863), (1911, 1843),
    (1917, 1923), (1922, 1458), (1926, 1919), (1929, 1919), (1934, 1919), (1942, 1919),
    (1947, 1950), (1949, 1959), (1966, 2630), (1982, 1992), (1991, 2012), (2003, 2006),
    (2008, 1984), (2011, 1984), (2014, 2017), (2050, 2053), (2055, 2058), (2060, 2063),
    (2067, 2070), (2087, 2634), (2107, 2634), (2111, 2130), (2115, 2128), (2122, 2130),
    (2136, 2634), (2146, 115), (2156, 135), (2161, 2166), (2169, 2634), (2172, 2177), (2186, 2634),
    (2192, 2634), (2195, 753), (2198, 764), (2205, 776), (2212, 781), (2223, 2634), (2230, 2634),
    (2237, 832), (2243, 837), (2253, 2634), (2258, 2287), (2269, 854), (2270, 859), (2281, 881),
    (2282, 869), (2290, 2634), (2294, 1024), (2298, 1275), (2305, 2634), (2311, 847), (2313, 847),
    (2319, 859), (2321, 859), (2325, 1034), (2333, 1046), (2341, 1051), (2353, 2634), (2361, 2634),
    (2368, 1102), (2374, 1107), (2384, 2634), (2391, 2634), (2402, 1124), (2403, 1129),
    (2413, 1151), (2414, 1138), (2418, 1412), (2425, 2634), (2433, 1651), (2439, 1117),
    (2441, 1117), (2447, 1129), (2449, 1129), (2453, 1423), (2461, 1434), (2469, 1439),
    (2480, 2634), (2488, 2634), (2495, 1491), (2501, 1496), (2511, 2634), (2520, 1513),
    (2521, 1518), (2529, 1526), (2534, 2634), (2544, 2634), (2548, 1506), (2550, 1506),
    (2554, 1518), (2556, 1518), (2564, 2634), (2569, 2634), (2572, 2575), (2581, 2634),
    (2583, 2587), (2593, 639), (2597, 712), (2602, 2634), (2605, 894), (2610, 2634), (2615, 2634),
    (2620, 2634), (2623, 1292), (2629, 2539), (2639, 3052), (2641, 3050), (2645, 2648),
    (2650, 2934), (2655, 3043), (2663, 3043), (2666, 2789), (2670, 2893), (2674, 2802),
    (2676, 2807), (2680, 2802), (2682, 2807), (2685, 2845), (2689, 2692), (2694, 2697),
    (2696, 3038), (2701, 3038), (2705, 2905), (2710, 2887), (2714, 3052), (2716, 3050),
    (2719, 3038), (2722, 3043), (2726, 2922), (2732, 2922), (2740, 2934), (2745, 2749),
    (2754, 3005), (2755, 3008), (2760, 2785), (2765, 2789), (2774, 2770), (2779, 2785),
    (2784, 2780), (2792, 2799), (2796, 2799), (2801, 2805), (2804, 2940), (2810, 2940),
    (2815, 2841), (2821, 2893), (2830, 2826), (2835, 2841), (2840, 2836), (2848, 2893),
    (2853, 2879), (2859, 2885), (2868, 2864), (2873, 2879), (2878, 2874), (2890, 2907),
    (2895, 2898), (2897, 2964), (2902, 2964), (2912, 3005), (2913, 3008), (2917, 3019),
    (2921, 2925), (2927, 3052), (2929, 3050), (2931, 3013), (2937, 2940), (2942, 2949),
    (2944, 2954), (2947, 2959), (2948, 3038), (2953, 2945), (2958, 3038), (2961, 3036),
    (2968, 2981), (2971, 2974), (2979, 3005), (2980, 3008), (2984, 2990), (2989, 2969),
    (2992, 2995), (2997, 2986), (3000, 2986), (3004, 3008), (3010, 3024), (3011, 3027),
    (3016, 3019), (3021, 3027), (3023, 3027), (3029, 3032), (3034, 3038), (3040, 3043),
    (3045, 3048), (3054, 3058), (3064, 3055), (3065, 3058)]

/-- The calls of stop entries in `prove`'s code, and the two blocks (`2157`, `2162`: the point's
length and the weights' length differ from the claim's) that load `assert_failed`'s arguments
before its call at `2168`. A walk stops there, so that it does not carry its whole state to the
call. -/
def stopSites : List Nat :=
  [79, 646, 716, 872, 896, 1141, 1296, 1808, 2086, 2093, 2100, 2106, 2135, 2157, 2162, 2168, 2185,
    2191, 2222, 2229, 2252, 2289, 2304, 2352, 2360, 2383, 2390, 2424, 2479, 2487, 2510, 2533, 2543,
    2559, 2563, 2568, 2580, 2601, 2609, 2614, 2619, 2633, 2742]

/-- The entry's regions but the frame: the opening (RDI, 48), the witness (RSI, 88), the
transcript (RDX, 288), the output claim (R9, 96). -/
def entryRest : List (Nat × Nat) :=
  [(Reg64.rdi.idx, 48), (Reg64.rsi.idx, 88), (Reg64.rdx.idx, 288), (Reg64.r9.idx, 96)]

/-- The entry: the frame (the `1992` bytes, the `16` below RSP, the return address),
`entryRest`, the GOT slots; the witness, the output claim and the slots read-only. -/
def entryC : Cut2 :=
  Cut2.entry 2008 entryRest (gotLabs gotS) (gotWords 4 gotS) 64 ([2, 4] ++ gotRo 4 3)

/-- The regions from the entry on. -/
def rs0 : List (Nat × Nat) := entryC.rs

/-- The pushed registers and the return address. -/
def savedWords : List Write :=
  [⟨0, 2008, 8, .var 16⟩, ⟨0, 1960, 8, .var 1⟩, ⟨0, 1968, 8, .var 12⟩, ⟨0, 1976, 8, .var 13⟩,
    ⟨0, 1984, 8, .var 14⟩, ⟨0, 1992, 8, .var 15⟩, ⟨0, 2000, 8, .var 7⟩]

def gotWords0 : List Write := gotWords 4 gotS

/-- The frame's words from the entry's checks on: `committed`'s length (code offset `1032`), `&output` (`416`),
`depth` (`568`, ghost `30`), `n_log` (`560`, ghost `31`), `&self` (`544`); a code offset `o` of RSP is
region `0`'s `o + 16`. -/
def argWords : List Write :=
  [⟨0, 1048, 8, .var 8⟩, ⟨0, 432, 8, .ptr 4 0⟩, ⟨0, 584, 8, .var 30⟩, ⟨0, 576, 8, .var 31⟩,
    ⟨0, 560, 8, .ptr 2 0⟩]

/-- The cuts' common fields. -/
def base (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0) : Cut2 where
  i := i
  rs := rs0
  regs := (.rsp, .ptr 0 16) :: regs
  words := savedWords ++ gotWords0 ++ words
  bounds := [alignFact 0 16]
  dirty := [(0, 0, 2008), (3, 0, 288)]
  labels := entryC.labels
  ro := entryC.ro
  ret := ret

/-- The registers through the shape's checks: `committed`'s length and address, `ps`, `out`,
`n_log`, `depth`. -/
def shapeRegs : List (Reg64 × Sym) :=
  [(.rbx, .var 8), (.r15, .var 2), (.rbp, .ptr 3 0), (.r12, .ptr 1 0), (.r13, .var 31),
    (.r14, .var 30)]

/-- **Before the first division** (`24 / depth`, directive `32`): RAX `24` zero-extended from AL
(ghost `57`). -/
def c32 : Cut2 := base 32 ((.rax, .var 57) :: shapeRegs) argWords

/-- After it: AX the remainder and the quotient (ghost `32`). -/
def c33 : Cut2 := base 33 ((.rax, .var 32) :: shapeRegs) argWords 64

/-- **Before the second division** (directive `54`): RAX as before the first (ghost `58`). -/
def c54 : Cut2 := base 54 ((.rax, .var 58) :: shapeRegs) argWords

/-- After it: AX (ghost `34`). -/
def c55 : Cut2 := base 55 ((.rax, .var 34) :: shapeRegs) argWords 64

/-- The segment's `Vec` (code offset `472`: ghosts `35`, `36`, `37`). -/
def segWords : List Write := [⟨0, 488, 8, .var 35⟩, ⟨0, 496, 8, .var 36⟩, ⟨0, 504, 8, .var 37⟩]

/-- **After `sample_vec`** (directive `64`): the segment's `Vec` at code offset `472` (ghosts
`35`, `36`, `37`: capacity, pointer, length). -/
def c64 : Cut2 :=
  base 64 [(.rbx, .var 8), (.rbp, .ptr 3 0), (.r12, .ptr 1 0), (.r13, .var 31), (.r14, .var 30),
    (.r15, .var 2)] (argWords ++ segWords) 94

/-- `24 x`, as the code computes it: `8 x + 2 (8 x)`. -/
def times24 (x : Sym) : Sym :=
  .bin .add .W64 (.bin .mul .W64 x (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 x (.lit 8)) (.lit 2))

/-- The concatenated point's length, `n_log - 4 + seg_len` (ghost `40`). -/
def lenS : Sym := .bin .add .W64 (.lit 18446744073709551612) (.bin .add .W64 (.var 37) (.var 31))

/-- The words from the concatenation on: `output.instance`'s pointer (code `0`, ghost `41`), `ps`
(`232`), `committed`'s pointer (`464`) and length (`312`), `depth` (`160`), `out` (`536`). -/
def catWords : List Write :=
  argWords ++ segWords ++ [⟨0, 16, 8, .var 41⟩, ⟨0, 248, 8, .ptr 3 0⟩, ⟨0, 480, 8, .var 2⟩,
    ⟨0, 328, 8, .var 8⟩, ⟨0, 176, 8, .var 30⟩, ⟨0, 552, 8, .ptr 1 0⟩]

/-- The registers of the concatenation. -/
def catRegs : List (Reg64 × Sym) :=
  [(.rbx, .var 8), (.rbp, .var 36), (.r13, .var 31), (.r14, .var 37)]

/-- **After the point's `malloc`** (directive `94`): RAX the buffer (ghost `38`), R12 and R15 the
length and the bytes. -/
def c94 : Cut2 :=
  base 94 ([(.rax, .var 38), (.r12, .var 40), (.r15, times24 (.var 40))] ++ catRegs) catWords

/-- **The point's buffer** (directive `104`): R12 the buffer (ghost `38`), RCX its capacity
(`39`). -/
def c104 : Cut2 := base 104 ([(.r12, .var 38), (.rcx, .var 39)] ++ catRegs) catWords 124

/-- `n_log - 4`. -/
def nl4 : Sym := .bin .add .W64 (.var 31) (.lit 18446744073709551612)

/-- The point's `Vec` (code offset `576`) and its capacity (`64`). -/
def pointWords : List Write := [⟨0, 80, 8, .var 39⟩, ⟨0, 592, 8, .var 39⟩, ⟨0, 600, 8, .var 38⟩]

/-- The registers while the point is written: its buffer, `n_log - 4`. -/
def ptRegs : List (Reg64 × Sym) :=
  [(.rbp, .var 36), (.r12, .var 38), (.r13, .var 31), (.r14, .var 37), (.r15, nl4)]

/-- **After the instance's part's `memcpy`** (directive `124`). -/
def c124 : Cut2 := base 124 ((.rbx, .lit 0) :: ptRegs) (catWords ++ pointWords)

/-- **The instance's part written** (directive `125`): RDI the elements so far, `0`. -/
def c125 : Cut2 := base 125 ((.rdi, .lit 0) :: ptRegs) (catWords ++ pointWords) 143

/-- The point's words once the instance's part is written: its length (code `592`), `n_log`
(`216`). -/
def pt2Words : List Write :=
  catWords ++ pointWords ++ [⟨0, 608, 8, nl4⟩, ⟨0, 232, 8, .var 31⟩]

/-- **After the segment's `memcpy`** (directive `143`): RBX the elements before it. -/
def c143 : Cut2 := base 143 ((.rbx, nl4) :: ptRegs) pt2Words

/-- **The point written** (directive `144`): RDI the elements before the segment. -/
def c144 : Cut2 := base 144 ((.rdi, nl4) :: ptRegs) pt2Words 156

/-- The weights' clone's registers: RBX the point's elements before the segment, RBP its bytes,
R12 the weights' pointer (ghost `45`), R13 their length (`44`). -/
def wtRegs : List (Reg64 × Sym) :=
  [(.rbx, nl4), (.rbp, times24 (.var 44)), (.r12, .var 45), (.r13, .var 44),
    (.r14, .var 37), (.r15, nl4)]

/-- The point's words and its pointer at code `8`. -/
def pt3Words : List Write := pt2Words ++ [⟨0, 24, 8, .var 38⟩]

/-- **After the weights' `malloc`** (directive `156`): RAX the clone (ghost `43`). -/
def c156 : Cut2 := base 156 ((.rax, .var 43) :: wtRegs) pt3Words 163

/-- **After the weights' `memcpy`** (directive `163`). -/
def c163 : Cut2 := base 163 wtRegs (pt3Words ++ [⟨0, 168, 8, .var 43⟩])

/-- **The weights cloned** (directive `170`): RDI the point's elements before the segment, the
clone at code `152` (ghost `43`). -/
def c170 : Cut2 :=
  base 170 [(.rdi, nl4), (.rbp, .ptr 4 0), (.r12, .var 38), (.r13, .var 44), (.r14, .var 37),
    (.r15, nl4)] (pt3Words ++ [⟨0, 168, 8, .var 43⟩]) 199

/-- The point's length `L` (ghost `40`, the segment's length plus `n_log - 4`), at code `1032`. -/
def ptLenS : Sym := .bin .add .W64 (.var 37) nl4

/-- The words but those at region `0`'s offsets `offs`, which the code reuses. -/
def dropW (offs : List Nat) (ws : List Write) : List Write :=
  ws.filter fun w ↦ !(w.r == 0 && offs.contains w.off)

/-- The words from the weights' clone on: the point's temporary `Vec` (code `576` to `592`) dead,
`L` at code `1032`. -/
def wcWords : List Write :=
  dropW [592, 600, 608, 1048] pt3Words ++ [⟨0, 168, 8, .var 43⟩, ⟨0, 1048, 8, ptLenS⟩]

/-- The registers around the third division (`24 / depth`). -/
def d3Regs : List (Reg64 × Sym) :=
  [(.rcx, .var 30), (.rdi, ptLenS), (.rbp, .ptr 4 0), (.r12, .var 38), (.r13, .var 44),
    (.r14, .var 37), (.r15, nl4)]

/-- **Before the third division** (directive `181`): RAX as before the first (ghost `59`). -/
def c181 : Cut2 := base 181 ((.rax, .var 59) :: d3Regs) wcWords

/-- After it: AX (ghost `46`). -/
def c182 : Cut2 := base 182 ((.rax, .var 46) :: d3Regs) wcWords 199

/-- The words from the first claim's checks on: `L` at code `224`. -/
def fcWords : List Write := wcWords ++ [⟨0, 240, 8, ptLenS⟩]

/-- A cut while the `mu` table (region `8`, ghost `47`, `384` bytes: sixteen `F192`s) is
live. -/
def muCut (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0) : Cut2 :=
  let c := base i regs words ret
  { c with rs := rs0 ++ [(47, 384)], born := [8], dirty := c.dirty ++ [(8, 0, 384)] }

/-- **After the `mu` table's `malloc`** (directive `199`): RAX the table (ghost `47`, null on a
failure, so not yet a region), RBX `output.instance`'s pointer. -/
def c199 : Cut2 :=
  base 199 [(.rax, .var 47), (.rbx, .var 41), (.rbp, .ptr 4 0), (.r12, .var 38)] fcWords 207

/-- **After `fill_eq_doubling`** (directive `207`): R15 the table. -/
def c207 : Cut2 := muCut 207 [(.rbp, .ptr 4 0), (.r15, .ptr 8 0)] fcWords 218

/-- `mu[0]`'s limbs (ghosts `49`, `50` at code `128`, `136`; `48` in R14). -/
def mu0Words : List Write := fcWords ++ [⟨0, 144, 8, .var 49⟩, ⟨0, 152, 8, .var 50⟩]

/-- The registers after the first `memcpy` of `mu[1..]`: RBX `memcpy`, R12 its copy at code
`576`. -/
def muRegs : List (Reg64 × Sym) :=
  [(.rbx, .label "memcpy"), (.rbp, .ptr 4 0), (.r12, .ptr 0 592), (.r13, .var 31), (.r14, .var 48)]

/-- **After the copy of `mu[1..]`** (directive `218`). -/
def c218 : Cut2 := muCut 218 ((.r15, .ptr 8 0) :: muRegs) mu0Words 220

/-- `c218` for `free`, which takes the table: no region for the table, R15 its address, the ghost `47`. -/
def c218F : Cut2 := base 218 ((.r15, .var 47) :: muRegs) mu0Words 220

/-- From `c218` to `c218F`. -/
def σ218F : List (Nat × Sym) := [(47, .ptr 8 0)]

/-- **After the `mu` table's `free`** (directive `220`). -/
def c220 : Cut2 := base 220 muRegs mu0Words 227

/-- The first claim (code `1488`): the point's `Vec` (`L`, the buffer, `L`), the weights' (`1600`,
the clone, `1600`), `mu[0]` at `1560`. -/
def claimWords : List Write :=
  dropW [144, 152] mu0Words ++ [⟨0, 1576, 8, .var 49⟩, ⟨0, 1584, 8, .var 50⟩, ⟨0, 1592, 8, .var 48⟩]

/-- **After the second copy of `mu[1..]`** (directive `227`), into the first claim. -/
def c227 : Cut2 := base 227 [(.rbp, .ptr 4 0), (.r13, .var 31)] claimWords 244

/-- The first claim's words once it is whole, and `eq`'s `Vec` (code `496`: ghosts `51` to
`53`). -/
def claim2Words : List Write :=
  claimWords ++ [⟨0, 1504, 8, .var 39⟩, ⟨0, 1512, 8, .var 38⟩, ⟨0, 1520, 8, ptLenS⟩,
    ⟨0, 1528, 8, .lit 1600⟩, ⟨0, 1536, 8, .var 43⟩, ⟨0, 1544, 8, .lit 1600⟩,
    ⟨0, 1552, 8, .lit 0⟩, ⟨0, 1560, 8, .lit 0⟩, ⟨0, 1568, 8, .lit 0⟩,
    ⟨0, 512, 8, .var 51⟩, ⟨0, 520, 8, .var 52⟩, ⟨0, 528, 8, .var 53⟩]

/-- **After `eq_table`** (directive `244`). -/
def c244 : Cut2 := base 244 [(.rbp, .ptr 4 0), (.r13, .var 31)] claim2Words 267

/-- The words from the output's `block_weights` on (code `128`: its pointer, ghost `54`; RBP its
length, `55`). -/
def bwWords : List Write := claim2Words ++ [⟨0, 144, 8, .var 54⟩]

/-- **Before the fourth division** (`24 / depth`, `divl`, directive `252`). -/
def c252 : Cut2 :=
  base 252 [(.rax, .lit 24), (.rdx, .lit 0), (.r9, .var 30), (.rbp, .var 55), (.r13, .var 31)]
    bwWords

/-- After it: RAX the quotient (ghost `56`), RDX the remainder (`63`, zero). -/
def c253 : Cut2 :=
  base 253 [(.rax, .var 56), (.r9, .var 30), (.rbp, .var 55), (.r13, .var 31)] bwWords 267

/-- **After `slot_weights`** (directive `267`): the committed outputs' weights' `Vec` at code
`192` (ghosts `60` to `62`), `segments - 1` at code `456` (ghost `56` the quotient); RBX `1` (callee-saved across the call), which `1 << n_log` shifts. -/
def c267 : Cut2 :=
  base 267 [(.rbx, .lit 1), (.rbp, .var 55), (.r13, .var 31)]
    (bwWords ++ [⟨0, 208, 8, .var 60⟩, ⟨0, 216, 8, .var 61⟩, ⟨0, 224, 8, .var 62⟩,
      ⟨0, 472, 8, .bin .sub .W64 (.var 56) (.lit 1)⟩])
/-- A register of a leaf, `0` if unknown. -/
def regOf (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- `24 / x` for `x` a divisor of `24`, the quotient each of the code's divisions `24 / depth`
computes: the executor has no division, so an edge that reaches a division gives its quotient a
ghost by this. -/
def quotS (x : Sym) : Sym :=
  .ite (.cmp .eq .W64 x (.lit 1)) (.lit 24) <| .ite (.cmp .eq .W64 x (.lit 2)) (.lit 12) <|
  .ite (.cmp .eq .W64 x (.lit 3)) (.lit 8) <| .ite (.cmp .eq .W64 x (.lit 4)) (.lit 6) <|
  .ite (.cmp .eq .W64 x (.lit 6)) (.lit 4) <| .ite (.cmp .eq .W64 x (.lit 8)) (.lit 3) <|
  .ite (.cmp .eq .W64 x (.lit 12)) (.lit 2) (.lit 1)

/-- A value whose low byte the code set to `24` and then zero-extended (`movb $24, %al;
movzbl %al, %eax`): `24`. -/
def isZ24 : Sym → Bool
  | .un (.zext .W8) .W32 (.bin .merge .W8 _ (.lit 24)) => true
  | _ => false

/-- `sample_vec`'s count after the second division, `seg_log`: the bit length of `q - 1` for the
quotient `q` (ghost `34`). -/
def segS : Sym :=
  .bin .sub .W64 (.lit 64)
    (.un .clz .W64 (.bin .sub .W64 (.un (.zext .W8) .W32 (.var 34)) (.lit 1)))

/-- The state after `divb`: RAX the ghost `j`, which the edge into the division made its value
(`step_divb` leaves RAX unknown), the flags unknown. -/
def afterDivb (S : SState) (j : Nat) : SState :=
  ((S.setReg .rax none).setFlags unknownFlags).setReg .rax (some (.var j))

/-- The frame's range the walks may write: its `2000` bytes below the entry's RSP (region `0`'s
first `8` bytes are a callee's, below the return address a call pushes). -/
def lim0 : List (Nat × Nat × Nat) := [(0, 8, 2008)]

/-- A callee's stack in the frame's region: its first `8` bytes, which a callee may write. -/
def cstk : Nat × Nat × Nat := (0, 0, 8)

/-- The segment's `Vec`, written by `sample_vec`. -/
def segRes : List (Nat × Nat × Nat) := [(0, 488, 35), (0, 496, 36), (0, 504, 37)]

/-- `sample_vec`'s ranges: its `Vec` and the transcript. -/
def segClim : List (Nat × Nat × Nat) := [cstk, (0, 488, 512), (3, 0, 288)]

/-- The point's length and `output.instance`'s pointer. -/
def σ94 : List (Nat × Sym) := [(40, lenS), (41, .load 4 8 8)]

/-- The weights' length and pointer. -/
def σ156 : List (Nat × Sym) := [(44, .load 4 40 8), (45, .load 4 32 8)]

/-- `mu[0]`. -/
def σ218 : List (Nat × Sym) := [(48, .load 8 16 8), (49, .load 8 0 8), (50, .load 8 8 8)]

/-- The edge to the third division: RAX as the walk leaves it, the quotient's ghost. -/
def σ181 (rax : Sym) : List (Nat × Sym) := [(59, rax), (46, quotS (.var 30))]

/-- The edge to the fourth division: the output's `block_weights`, the quotient and the remainder's
ghosts. -/
def σ252 : List (Nat × Sym) :=
  [(54, .load 4 56 8), (55, .load 4 64 8), (56, quotS (.var 30)), (63, .lit 0)]

/-- The state after the fourth division (`divl %r9d`): RAX and RDX the quotient's and the
remainder's ghosts, the flags unknown. -/
def afterDivl (S : SState) : SState :=
  ((S.setReg .rax (some (.var 56))).setReg .rdx (some (.var 63))).setFlags unknownFlags

/-- `eq`'s `Vec`, written by `eq_table`. -/
def eqRes : List (Nat × Nat × Nat) := [(0, 512, 51), (0, 520, 52), (0, 528, 53)]

/-- `slot_weights`' `Vec`. -/
def swRes : List (Nat × Nat × Nat) := [(0, 208, 60), (0, 216, 61), (0, 224, 62)]

end

end ProverX64V3Clmul.KeccakGkr.Prove
