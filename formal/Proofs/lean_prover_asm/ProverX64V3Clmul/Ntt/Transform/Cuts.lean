module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverAsm.Statement.Runtime
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform

/-!
# `AdditiveNttF64::transform`: its cuts

The cut proof of `transform` (`AdditiveNttF64Transform.code`, pinned assembly lines 244801 to 247029) runs
on these cuts (`Cut2`), each a template at a directive. The frame is region `0` (ghost `17`, 632 bytes):
a callee's return address, the 568 bytes `subq` reserves, the six pushes and the return address; in the body
RSP is its offset `8`, so the code's `o(%rsp)` is the region's offset `o + 8`. The regions of the entry, each with its base ghost: `1` the
window at RDX (ghost `3`, 33 bytes: its four words and the `stream` flag, the bytes `WindowAt` maps), `2` the
table at RSI (ghost `4`, 48 bytes: its evaluations'
`Vec` and its tables' `Vec`, `log_domain_size` the length at `40`), `3` the source at R8 (ghost `8`,
32 bytes: the tag `3`, `Lanes`, the message's address and length, the lane count; `transform` writes it,
the source being its own by-value copy), `4` the result at RDI (ghost `5`, 48 bytes), `5` `TOPOLOGY`'s 20
bytes (its two counts and its `Once` word, `0`: `TopologyAt`). From the first cut on, region `6` is the
stack argument, the sink's vtable (ghost `19`, 8 bytes above the return address, read-only): the frame's
offset `632` is its alias, as `Bus.X64.LayoutOf.StackOffsets.Quicksort`'s stack argument, since directive
843 reads it as `624(%rsp)`.

The calls of stop entries (`stopSites`, every panic `transform` calls; `SpecOrStop` admits them) are cuts
of their own.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `transform`'s code, named in this namespace: modules that import `Mathlib` see Lean's docstring role
`_root_.code` too, which makes the bare name ambiguous with `AdditiveNttF64Transform.code`. -/
abbrev code : List Directive := AdditiveNttF64Transform.code

/-- The code's jumps (`jumpTable code`, written out: the function has 2113 directives). -/
def jt : List (Nat × Nat) :=
  [(15, 31), (18, 1912), (23, 46), (29, 53), (30, 1530), (33, 1915), (38, 57), (44, 64), (45, 1530),
   (52, 1530), (56, 66), (63, 1530), (72, 1539), (75, 1545), (77, 1909), (79, 84), (83, 86), (92, 106),
   (94, 99), (98, 101), (113, 138), (116, 1560), (132, 1530), (137, 140), (153, 157), (164, 430), (166, 180),
   (168, 180), (179, 430), (187, 192), (191, 196), (203, 1573), (209, 1550), (220, 1580), (223, 1585),
   (228, 1590), (230, 1597), (244, 1602), (269, 275), (274, 280), (292, 1497), (297, 1609), (300, 418),
   (304, 418), (307, 1696), (316, 1699), (320, 1706), (325, 1713), (339, 1724), (343, 977), (354, 350),
   (359, 366), (365, 361), (372, 1731), (376, 1738), (381, 1744), (387, 392), (391, 1866), (396, 1754),
   (398, 404), (403, 1872), (409, 1764), (412, 425), (417, 1907), (420, 425), (433, 820), (443, 461),
   (449, 790), (451, 1897), (460, 816), (473, 1894), (483, 488), (486, 491), (502, 513), (511, 533),
   (516, 530), (528, 535), (540, 547), (542, 547), (604, 1497), (608, 758), (614, 722), (618, 722),
   (621, 761), (628, 764), (635, 768), (639, 1502), (652, 1513), (656, 730), (666, 662), (671, 678),
   (677, 673), (684, 776), (688, 783), (693, 1520), (699, 704), (703, 810), (708, 800), (710, 445),
   (715, 445), (718, 445), (720, 445), (724, 452), (729, 452), (734, 739), (738, 657), (742, 735),
   (745, 735), (750, 735), (757, 735), (760, 609), (763, 622), (767, 629), (774, 640), (775, 1502),
   (782, 689), (788, 694), (789, 1520), (798, 452), (799, 1897), (808, 711), (809, 445), (813, 704),
   (815, 704), (825, 835), (830, 842), (833, 837), (834, 842), (861, 1160), (863, 889), (866, 1612),
   (882, 1530), (888, 892), (920, 928), (927, 1158), (965, 1555), (972, 1007), (976, 1011), (982, 988),
   (987, 344), (991, 984), (994, 984), (999, 984), (1006, 984), (1023, 1497), (1028, 1617), (1031, 1149),
   (1035, 1149), (1038, 1774), (1046, 1777), (1050, 1784), (1055, 1790), (1070, 1800), (1074, 1468),
   (1085, 1081), (1090, 1097), (1096, 1092), (1103, 1807), (1107, 1814), (1112, 1820), (1118, 1123),
   (1122, 1878), (1127, 1830), (1129, 1135), (1134, 1886), (1140, 1842), (1143, 1156), (1148, 1907),
   (1151, 1156), (1162, 1165), (1164, 1418), (1168, 1564), (1181, 1567), (1204, 1555), (1211, 1216),
   (1215, 1220), (1232, 1497), (1237, 1570), (1241, 1356), (1245, 1356), (1248, 1620), (1255, 1623),
   (1259, 1630), (1264, 1636), (1279, 1646), (1283, 1438), (1294, 1290), (1299, 1306), (1305, 1301),
   (1312, 1653), (1316, 1660), (1321, 1666), (1327, 1332), (1331, 1854), (1336, 1676), (1338, 1344),
   (1343, 1860), (1348, 1686), (1350, 1414), (1355, 1907), (1358, 1414), (1366, 1903), (1372, 1390),
   (1379, 1398), (1388, 1401), (1397, 1380), (1413, 1362), (1443, 1449), (1448, 1284), (1452, 1445),
   (1455, 1445), (1460, 1445), (1467, 1445), (1472, 1478), (1477, 1075), (1481, 1474), (1484, 1474),
   (1489, 1474), (1496, 1474), (1512, 1907), (1519, 1907), (1529, 1907), (1563, 117), (1566, 1169),
   (1572, 1238), (1611, 298), (1616, 867), (1619, 1029), (1622, 1249), (1629, 1260), (1635, 1265),
   (1645, 1907), (1652, 1907), (1659, 1317), (1665, 1322), (1675, 1907), (1684, 1339), (1685, 1344),
   (1694, 1414), (1695, 1351), (1698, 308), (1705, 321), (1712, 326), (1723, 1907), (1730, 1907),
   (1737, 377), (1743, 382), (1753, 1907), (1762, 399), (1763, 404), (1772, 425), (1773, 413), (1776, 1039),
   (1783, 1051), (1789, 1056), (1799, 1907), (1806, 1907), (1813, 1108), (1819, 1113), (1829, 1907),
   (1840, 1130), (1841, 1135), (1852, 1156), (1853, 1144), (1857, 1332), (1859, 1332), (1863, 1344),
   (1865, 1344), (1869, 392), (1871, 392), (1875, 404), (1877, 404), (1883, 1123), (1885, 1123),
   (1891, 1135), (1893, 1135), (1902, 1907), (1929, 1937), (1931, 1937), (1933, 1937), (1935, 1937),
   (1957, 2078), (1962, 1986), (1966, 2040), (1975, 1971), (1980, 1986), (1985, 1981), (1998, 2020),
   (2000, 2037), (2009, 2005), (2014, 2020), (2019, 2015), (2035, 2099), (2054, 2050), (2059, 2065),
   (2064, 2060), (2069, 2099), (2075, 2097), (2085, 2081), (2090, 2097), (2096, 2092)]

/-- The calls of stop entries. -/
def stopSites : List Nat :=
  [416, 1147, 1354, 1501, 1511, 1518, 1528, 1538, 1544, 1549, 1554, 1559, 1569, 1579, 1584, 1589, 1596, 1601, 1608, 1644, 1651, 1674, 1722, 1729, 1752, 1798, 1805, 1828, 1896, 1901, 1906, 1911, 1914, 1917]

/-- The cuts the walks stop at. -/
def cuts : List Nat := [66, 106, 140, 157, 180, 196, 430, 820, 842, 926, 1160] ++ stopSites

/-- The frame's bytes below the return address: the six pushes, `subq $568` and a callee's return address. -/
def fsz : Nat := 624

/-- The entry's regions but the frame: the window, the table, the source, the result. -/
def rest0 : List (Nat × Nat) :=
  [(Reg64.rdx.idx, 33), (Reg64.rsi.idx, 48), (Reg64.r8.idx, 32), (Reg64.rdi.idx, 48)]

/-- The entry's label regions: `TOPOLOGY`'s 20 bytes. -/
def labs0 : List (Label × Nat) := [(ProverAsm.Runtime.topologyLabel, 20)]

/-- The source's tag `t` (region `3`'s word `0`) and `TOPOLOGY`'s `Once` word, `0` (region `5`). -/
def entryWT (t : Sym) : List Write := [⟨3, 0, 8, t⟩, ⟨5, 16, 4, .lit 0⟩]

/-- The source's tag, `3` (`Lanes`), and `TOPOLOGY`'s `Once` word. -/
def entryW : List Write := entryWT (.lit 3)

/-- **The entry.** -/
def entry : Cut2 := Cut2.entry fsz rest0 labs0 entryW 0 [1, 2, 5]

/-- The registers the prologue saved and the return address, in the frame. -/
def savedW : List Write :=
  [⟨0, 576, 8, .var 1⟩, ⟨0, 584, 8, .var 12⟩, ⟨0, 592, 8, .var 13⟩, ⟨0, 600, 8, .var 14⟩,
    ⟨0, 608, 8, .var 15⟩, ⟨0, 616, 8, .var 7⟩, ⟨0, 624, 8, .var 16⟩]

/-- The table's address (`152(%rsp)`) and the sink's environment (`304(%rsp)`). -/
def argW : List Write := [⟨0, 160, 8, .ptr 2 0⟩, ⟨0, 312, 8, .var 9⟩]

/-- `num_ntts`, the window's word at `16` (ghost `29`, from `c66` on, the entry edge's load). -/
def numS : Sym := .var 29

/-- The stack argument's region (`6`, ghost `19`) and its alias, the frame's offset `632`. -/
def stkR : Nat × Nat := (19, 8)

/-- The stack argument's alias. -/
def stkA : List (Sym × Nat × Int) := [(.ptr 0 632, 6, 0)]

/-- The fields of a template from the entry's regions and the stack argument, the source's tag `t`: the
frame dirty below the return address (the pushes' words are `savedW`). -/
def baseT (t : Sym) (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 where
  i := i
  rs := entry.rs ++ [stkR]
  regs := (.rsp, .ptr 0 8) :: regs
  words := entryWT t ++ savedW ++ argW ++ words
  dirty := [(0, 0, 624)]
  labels := entry.labels
  ro := [1, 2, 5, 6]
  aliases := stkA

/-- `baseT` with the source's tag `3` (`Lanes`), as at the entry. -/
def base (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 := baseT (.lit 3) i regs words

/-- **`.L…_11`** (directive `66`): the message's rows a lane block (ghost `20`, the quotient of its
length by `n_lanes`, also at `208(%rsp)`), `log_d` in R13 (ghost `21`), the arguments in their registers. -/
def c66 : Cut2 :=
  base 66 [(.rdi, .ptr 4 0), (.rsi, numS), (.r8, .ptr 3 0), (.r9, .ptr 1 0), (.r12, .var 2), (.r13, .var 21),
    (.r14, .lit 3), (.r15, .var 15)] [⟨0, 216, 8, .var 20⟩]

/-- `log_d` at `528(%rsp)`. -/
def logW : List Write := [⟨0, 536, 8, .var 21⟩]

/-- **`.L…_22`** (directive `106`): RBX `log_d - start`, R15 the plan's first bound on a group's layers
(ghost `22`). -/
def c106 : Cut2 :=
  base 106 [(.rbx, .bin .sub .W64 (.var 21) (.var 2)), (.rdi, .ptr 4 0), (.rsi, numS), (.r8, .ptr 3 0),
    (.r9, .ptr 1 0), (.r12, .var 2), (.r13, .var 21), (.r14, .lit 3), (.r15, .var 22)] logW

/-- The arguments the plan stores: the window (`16(%rsp)`), `num_ntts` (`64`), the source (`72`), `start`
(`128`), the result (`520`). -/
def storedW : List Write :=
  [⟨0, 24, 8, .ptr 1 0⟩, ⟨0, 72, 8, numS⟩, ⟨0, 80, 8, .ptr 3 0⟩, ⟨0, 136, 8, .var 2⟩, ⟨0, 528, 8, .ptr 4 0⟩]

/-- **`.L…_27`** (directive `140`): RCX the thread count's bound on the deep pass (ghost `23`). -/
def c140 : Cut2 :=
  base 140 [(.rbx, .bin .sub .W64 (.var 21) (.var 2)), (.rcx, .var 23), (.r12, .var 2), (.r13, .var 21),
    (.r14, .lit 3), (.r15, .var 22)] (logW ++ storedW)

/-- **`.L…_29`** (directive `157`): RAX `L2 / num_ntts` or not computed (ghost `24`), RBP the plan's
`deep_start` (ghost `25`), its start at `56(%rsp)` (ghost `26`), `log_d` at `24(%rsp)`. -/
def c157 : Cut2 :=
  base 157 [(.rax, .var 24), (.rbx, .bin .sub .W64 (.var 21) (.var 2)), (.rbp, .var 25), (.r12, .var 2),
    (.r14, .lit 3)] (logW ++ storedW ++ [⟨0, 32, 8, .var 21⟩, ⟨0, 64, 8, .var 26⟩])

/-- `max_g`'s bound at `160(%rsp)` (ghost `27`). -/
def gW : List Write := [⟨0, 168, 8, .var 27⟩]

/-- The plan's words from `c157` on and `max_g`'s bound: `log_d` (`24(%rsp)`), the plan's start (`56`). -/
def planW : List Write := logW ++ storedW ++ [⟨0, 32, 8, .var 21⟩, ⟨0, 64, 8, .var 26⟩] ++ gW

/-- **`.L…_33`** (directive `180`): the transpose into block 0. -/
def c180 : Cut2 :=
  base 180 [(.rbx, .bin .sub .W64 (.var 21) (.var 2)), (.rbp, .var 25), (.r12, .var 2), (.r14, .lit 3)] planW

/-- **`.L…_36`** (directive `196`): RAX the window's rows (ghost `28`, its length by `num_ntts`, the
division at 190 or 195), R8 the window's length (ghost `39`, 182; the transpose's slice of the window checks it, 1554). -/
def c196 : Cut2 :=
  { base 196 [(.rax, .var 28), (.rbx, .bin .sub .W64 (.var 21) (.var 2)), (.rbp, .var 25), (.r8, .var 39),
    (.r12, .var 2), (.r14, .lit 3)] planW with ret := 291 }

/-- The transpose's closure in the frame (`transpose_lane_major`'s job, 196 to 279), region `0`'s offsets: the
job's environment at `176` (`168(%rsp)`) the closure at `88`, whose two words are the captures' word (`296`)
and the output's view (`216`); the captures at `328`: the addresses of `tile_rows` (`152`), `row_words`
(`200`), `pad` (`128`), the message's address and length, the addresses of `rows` (`208`) and `stream`
(`192`); the values: `pad` (ghost `62`), `tile_rows` (`63`), `stream` (`64`, one byte), `rows` (`65`), the
view's output (`66`), chunk (`67`) and length (`68`), the message's address (`69`) and length (`78`),
`row_words` (`79`). -/
def tlmWords : List Write :=
  [⟨0, 88, 8, .ptr 0 296⟩, ⟨0, 96, 8, .ptr 0 216⟩, ⟨0, 176, 8, .ptr 0 88⟩, ⟨0, 296, 8, .ptr 0 328⟩,
    ⟨0, 328, 8, .ptr 0 152⟩, ⟨0, 336, 8, .ptr 0 200⟩, ⟨0, 344, 8, .ptr 0 128⟩, ⟨0, 352, 8, .var 69⟩,
    ⟨0, 360, 8, .var 78⟩, ⟨0, 368, 8, .ptr 0 208⟩, ⟨0, 376, 8, .ptr 0 192⟩,
    ⟨0, 128, 8, .var 62⟩, ⟨0, 152, 8, .var 63⟩, ⟨0, 192, 1, .var 64⟩, ⟨0, 200, 8, .var 79⟩,
    ⟨0, 208, 8, .var 65⟩, ⟨0, 216, 8, .var 66⟩, ⟨0, 224, 8, .var 67⟩, ⟨0, 232, 8, .var 68⟩]

/-- **After the transpose's `__tls_get_addr`** (directive `291`, its dispatch's head): RAX the thread's
block of thread-local storage (ghost `30`), R14 the task count (ghost `31`), the closure in the frame
(`tlmWords`). -/
def c291 : Cut2 :=
  base 291 [(.rax, .var 30), (.rbp, .var 25), (.r12, .var 2), (.r14, .var 31)] (planW ++ tlmWords)

/-- **The transpose's dispatch's end** (directive `427`, `IN_TASK` cleared). -/
def c427 : Cut2 :=
  base 427 [(.rbp, .var 25), (.r12, .var 2)] planW

/-- **`.L…_75`** (directive `430`): the gathered passes; R14 and the source's tag the ghost `32` (`3`,
`Lanes`, or `1`, `InPlace`, after the transpose). -/
def c430 : Cut2 :=
  { baseT (.var 32) 430 [(.rbp, .var 25), (.r12, .var 2), (.r14, .var 32)] planW with ret := 439 }

/-- The source's words from `16` (the message's address and length), their address at `312(%rsp)`
(436), which the gathered passes read (525, 558). -/
def msgW : List Write := [⟨0, 320, 8, .ptr 3 16⟩]

/-- **After the gathered passes' `__tls_get_addr`** (directive `439`, the passes' dispatch): RAX the
thread's block of thread-local storage (ghost `30`). -/
def c439 : Cut2 :=
  baseT (.var 32) 439 [(.rax, .var 30), (.rbp, .var 21), (.r12, .var 2), (.r14, .var 32)] (planW ++ msgW)

/-- **`.L…_80`** (directive `461`), a gathered pass's head: RBP `log_d`, R9 the pass's first layer
(ghost `80`), R12 the passes' end (`56(%rsp)`), `IN_TASK`'s address at `(%rsp)` (ghost `81`), the
source's tag the ghost `82` (`0` once the first pass took it, 469); `208(%rsp)` 16-aligned (the
passes' aligned stores and loads there, 526 and 564). -/
def c461 : Cut2 :=
  { baseT (.var 82) 461 [(.rbp, .var 21), (.r9, .var 80), (.r12, .var 26)]
      (planW ++ msgW ++ [⟨0, 8, 8, .var 81⟩]) with
    bounds := [alignFactAt 0 216 16] }

/-- The frame words a gathered pass writes before its dispatch (555 to 601), region `0`'s offsets: the
window's words' address (`80(%rsp)`), the passes' `136(%rsp)`, the job's environment (`208(%rsp)` to
`232(%rsp)`), the pass (`GatheredPass::new`'s fields, `320(%rsp)` to `504(%rsp)`). -/
def passOffs : List Nat := [88, 144, 216, 224, 232, 240] ++ (List.range 24).map (328 + 8 * ·)

/-- `passOffs`'s words, the ghosts `100` on; the word at `8(%rsp)` (ghost `130`, the dispatch's panic
flag's slot after) and the pass's stream byte at `512(%rsp)` (ghost `131`). -/
def passW : List Write :=
  (passOffs.mapIdx fun i o ↦ ⟨0, o, 8, .var (100 + i)⟩) ++ [⟨0, 16, 8, .var 130⟩, ⟨0, 520, 1, .var 131⟩]

/-- **A gathered pass's dispatch's head** (directive `602`): R12 the pass's layers (ghost `83`), R13
`0`, R14 the tasks before the batch's shift (ghost `84`), RBX (its low byte the batch's test, 593,
ghost `85`), R15 the batch (`8` for a `Lanes` pass, its tag at `320(%rsp)` `3`, else `1`, ghost
`86`); the source's tag `0` (469). -/
def c602 : Cut2 :=
  baseT (.lit 0) 602 [(.r12, .var 83), (.r13, .lit 0), (.r14, .var 84), (.rbx, .var 85), (.r15, .var 86)]
    (planW ++ msgW ++ [⟨0, 8, 8, .var 81⟩, ⟨0, 104, 8, .var 80⟩] ++ passW)

/-- **A gathered pass's dispatch's end** (directive `457`, `IN_TASK` cleared): R9 the next pass's first
layer, the pass's first layer (`96(%rsp)`, ghost `80`) plus its layers (ghost `83`). -/
def c457 : Cut2 :=
  baseT (.lit 0) 457 [(.r9, .bin .add .W64 (.var 80) (.var 83))] (planW ++ msgW ++ [⟨0, 8, 8, .var 81⟩])

/-- **The gathered passes' end** (`.L…_136`, directive `816`): the source's tag the ghost `33`. -/
def c816 : Cut2 :=
  baseT (.var 33) 816 [(.rbp, .var 21)] planW

/-- **`.L…_137`** (directive `820`): R14 the source's tag (ghost `33`), R12 `start`. -/
def c820 : Cut2 :=
  { baseT (.var 33) 820 [(.rbp, .var 21), (.r12, .var 2), (.r14, .var 33)] planW with ret := 841 }

/-- **After `replicate`** (directive `841`): RBX the source's word `8` (ghost `35`). -/
def c841 : Cut2 :=
  baseT (.var 36) 841 [(.rbp, .var 21), (.rbx, .var 35)] planW

/-- **`.L…_142`** (directive `842`): R14 the source's new tag (ghost `34`), RBX and XMM0 its words `8`
and `16`, `24` (ghosts `35`, `37`, `38`), the source's tag in memory the ghost `36`. XMM0's upper six lanes
are the ghosts `87` to `92`: `0` after the source's load from `c820` (a VEX load clears them), the values
`replicate`'s call left on the way from `c841`. -/
def c842 : Cut2 :=
  { baseT (.var 36) 842 [(.rbp, .var 21), (.r14, .var 34), (.rbx, .var 35)] planW with
    vregs := [(.mm0, [.var 37, .var 38, .var 87, .var 88, .var 89, .var 90, .var 91, .var 92])], ret := 1022 }

/-- **`DeepPass::with_message`'s call** (directive `926`): RBP's low byte the defer flag (ghost `40`),
R13 the sink's vtable (ghost `41`). -/
def c926 : Cut2 :=
  baseT (.var 36) 926 [(.rbp, .var 40), (.r13, .var 41)] planW

/-- **The deep pass's job in the frame** (`DeepPass::in_place`'s `chunks_mut` job, built at directives 903 to 1019,
before `__tls_get_addr`'s call), region `0`'s offsets: the job's environment word at `128`, the closure at `176`,
whose two words are the captures' word (`152`) and the view (`40`); the captures at `216`, ten words: the addresses
of the first task (`208`), the plan's copy (`328`), the task's words (`568`), the table (region `2`), `log_d`
(`544`), `num_ntts` (`552`), `deep_start` (`560`), `outer` (`192`), the sink's two words (`296`), `log_task`
(`200`); the values: the view's words (ghost `150`), chunk (`151`) and length (`152`), the first task (`153`),
the task's words (`154`), `outer` (`155`), `log_task` (`156`), the sink's environment (`157`) and vtable (`158`),
the defer byte at the plan's copy's `80` (`159`); `log_d`, `num_ntts`, `deep_start` the plan's ghosts. -/
def dpEnvW : List Write :=
  [⟨0, 128, 8, .ptr 0 176⟩, ⟨0, 176, 8, .ptr 0 152⟩, ⟨0, 184, 8, .ptr 0 40⟩, ⟨0, 152, 8, .ptr 0 216⟩,
    ⟨0, 216, 8, .ptr 0 208⟩, ⟨0, 224, 8, .ptr 0 328⟩, ⟨0, 232, 8, .ptr 0 568⟩, ⟨0, 240, 8, .ptr 2 0⟩,
    ⟨0, 248, 8, .ptr 0 544⟩, ⟨0, 256, 8, .ptr 0 552⟩, ⟨0, 264, 8, .ptr 0 560⟩, ⟨0, 272, 8, .ptr 0 192⟩,
    ⟨0, 280, 8, .ptr 0 296⟩, ⟨0, 288, 8, .ptr 0 200⟩,
    ⟨0, 40, 8, .var 150⟩, ⟨0, 48, 8, .var 151⟩, ⟨0, 56, 8, .var 152⟩, ⟨0, 208, 8, .var 153⟩,
    ⟨0, 568, 8, .var 154⟩, ⟨0, 544, 8, .var 21⟩, ⟨0, 552, 8, .var 29⟩, ⟨0, 560, 8, .var 26⟩,
    ⟨0, 192, 8, .var 155⟩, ⟨0, 200, 8, .var 156⟩, ⟨0, 296, 8, .var 157⟩, ⟨0, 304, 8, .var 158⟩,
    ⟨0, 408, 1, .var 159⟩]

/-- **After the deep pass's `__tls_get_addr`** (directive `1022`, its dispatch's head), the deep pass's job in the
frame (`dpEnvW`). -/
def c1022 : Cut2 :=
  baseT (.var 36) 1022 [(.rax, .var 30), (.rbp, .var 40), (.r13, .var 41), (.r14, .var 31)] (planW ++ dpEnvW)

/-- **The deep pass's end** (`.L…_189`, directive `1158`). -/
def c1158 : Cut2 :=
  baseT (.var 36) 1158 [(.rbp, .var 40), (.r13, .var 41)] planW

/-- **`.L…_190`** (directive `1160`): RDX the plan's start (ghost `26`). -/
def c1160 : Cut2 :=
  { baseT (.var 36) 1160 [(.rdx, .var 26), (.rbp, .var 40), (.r13, .var 41)] planW with ret := 1231 }

/-- **The hand-over's job in the frame** (`hand_over`'s `chunks_mut` job, built at directives 1187 to 1228, before
`__tls_get_addr`'s call), region `0`'s offsets: the job's environment word at `176` (`168(%rsp)`), the address of
the closure at `88`, whose two words are the captures' word (`296`) and the view (`216`); the captures at `328`: the
sink's environment (ghost `143`) and vtable (`144`), the addresses of `first_row` (`128`) and `log_rows` (`152`); the
values: the view's words (`140`), chunk (`141`) and length (`142`), `first_row` (`145`), `log_rows` (`146`). -/
def hoEnvW : List Write :=
  [⟨0, 88, 8, .ptr 0 296⟩, ⟨0, 96, 8, .ptr 0 216⟩, ⟨0, 176, 8, .ptr 0 88⟩, ⟨0, 296, 8, .ptr 0 328⟩,
    ⟨0, 328, 8, .var 143⟩, ⟨0, 336, 8, .var 144⟩, ⟨0, 344, 8, .ptr 0 128⟩, ⟨0, 352, 8, .ptr 0 152⟩,
    ⟨0, 128, 8, .var 145⟩, ⟨0, 152, 8, .var 146⟩, ⟨0, 216, 8, .var 140⟩, ⟨0, 224, 8, .var 141⟩,
    ⟨0, 232, 8, .var 142⟩]

/-- **After the hand-over's `__tls_get_addr`** (directive `1231`, its dispatch's head), the hand-over's job in the
frame (`hoEnvW`). -/
def c1231 : Cut2 :=
  baseT (.var 36) 1231 [(.rax, .var 30), (.rbp, .var 40), (.r13, .var 41), (.r14, .var 31)] (planW ++ hoEnvW)

/-- The plan's words but the window's address at `16(%rsp)`, where the hand-over's dispatch keeps its
panic flag (`hoK`'s slot). -/
def planWho : List Write := planW.filter fun w ↦ !(w.r == 0 && w.off == 24)

/-- **The hand-over's end** (directive `1417`). -/
def c1417 : Cut2 :=
  baseT (.var 36) 1417 [(.rbp, .var 40)] planWho

end

end ProverX64V3Clmul.Ntt.Transform
