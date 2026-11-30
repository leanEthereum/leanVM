module

public import X86.Pilot.NewCall0WBase
public import X86.Pilot.NewCall0SCopy
public import X86.Pilot.NewCall0SKit19
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`'s walks through a frame index, with a bound

The generated walks alias a frame slot at a symbolic index as a region of its own, which overlaps the frame. These
start states give the index a bound instead (`withBound`), so the executor reads the slot as a `loadx` of the frame
and writes it as one conditional store per slot (`storeSlots`, `NewCall0SKit19.slotOk`): `w654b` (tree `c`'s leaf at
`584 + 8 c`), `w740b` (back from a FORS node, the root stored at its tree's slot), `w895b` (a chain's head, its start
read from the signature at the chain's index, `slotLoad`, and stored at its slot when its digit is 3), `w938b` (back
from a chain step, the chain's end stored at its slot). `w974d`: `sp_counter`'s walk with the word it tests known, in
place of its refuted `Drop` arm, whose return address differs.
-/

namespace X86.Pilot.NewCall0SW654

open X86.Sym X86.Code.F.New_call X86.Pilot.NewCall0WBase X86.Pilot.NewCall0SCopy X86.Pilot.NewCall0SKit19

@[expose] public section

/-- Tree `c`'s leaf, the index `c` in RDX below 24. -/
def S654b : SState := ((init [3392] [(.r13, .ptr 0 912), (.r15, .ptr 0 272), (.rbx, .ptr 0 2256),
    (.rsp, .ptr 0 16)]).withAlign 0 4).withBound (.reg .rdx) 24

sym_walk w654b := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714] 654 S654b

/-- The leaf `c` as the walk reads it. -/
def lv654 : Sym := .loadx 0 600 (.bin .mul .W64 (.reg .rdx) (.lit 8)) 8

theorem w654b_ok : (keeps w654b.S0 [.rbp, .r9, .r10, .r11, .r12, .r14] &&
    w654b.S0.reg .rax == some (.bin .add .W32 lv654 (.bin .shl .W32 (.un .trunc .W32 (.reg .rdx)) (.lit 10))) &&
    w654b.S0.reg .rbx == some (.ptr 0 2256) &&
    w654b.S0.reg .rcx == some (.bin .add .W64 (.lit 160) (.bin .add .W64 (.bin .mul .W64 (.reg .rdx) (.lit 176))
      (.load 0 96 8))) && w654b.S0.reg .rdx == some (.ptr 0 2256) && w654b.S0.reg .rsi == some (.reg .rbp) &&
    w654b.S0.reg .rdi == some (.ptr 0 912) && w654b.S0.reg .rsp == some (.ptr 0 8) &&
    w654b.S0.reg .r8 == some (.lit 16) && w654b.S0.reg .r13 == some (.ptr 0 912) &&
    w654b.S0.reg .r15 == some (.ptr 0 272) && loadSym w654b.S0.mem 0 8 8 == .retAddr &&
    loadSym w654b.S0.mem 0 2284 4 == .un .byteSwap .W32 (.bin .add .W32 lv654 (.bin .shl .W32 (.un .trunc .W32
      (.reg .rdx)) (.lit 10))) && loadSym w654b.S0.mem 0 2280 4 == .lit 0 &&
    loadSym w654b.S0.mem 0 2276 4 == .un .trunc .W32 (.load 0 48 8) &&
    loadSym w654b.S0.mem 0 2272 4 == .lit 50331648 && loadSym w654b.S0.mem 0 2264 8 == .load 0 56 8 &&
    loadSym w654b.S0.mem 0 2256 8 == .lit 0 && loadSym w654b.S0.mem 0 40 8 == lv654 &&
    loadSym w654b.S0.mem 0 64 8 == .reg .rdx &&
    writesWithin w654b.S0 [(0, 8, 16), (0, 40, 48), (0, 64, 72), (0, 2256, 2288)] &&
    w654b.S0.regions == [3392]) = true := by
  decide +kernel

/-- `sp_counter`'s walk with the codeword's sum (the word at 64) known to be 128: the `Drop` arm gone. -/
def S974d : SState := ((init [3392] [(.r12, .ptr 0 1232), (.r14, .ptr 0 2256), (.r15, .ptr 0 192),
    (.rbx, .ptr 0 2256), (.rsp, .ptr 0 16)]).withAlign 0 4).withKnownBytes 0 80 8 (.lit 128)

sym_walk w974d := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714] 974 S974d

theorem w974d_ok : (keeps w974d.S0 [.r8, .r9, .r10, .r11] && w974d.S0.reg .rax == some (.load 0 152 4) &&
    w974d.S0.reg .rbx == some (.ptr 0 2256) && w974d.S0.reg .rcx == some (.ptr 0 945) &&
    w974d.S0.reg .rdx == some (.ptr 0 340) && w974d.S0.reg .rsi == some (.ptr 0 336) &&
    w974d.S0.reg .rdi == some (.ptr 0 2256) && w974d.S0.reg .rbp == some (.lit 1) &&
    w974d.S0.reg .rsp == some (.ptr 0 8) && w974d.S0.reg .r12 == some (.ptr 0 1232) &&
    w974d.S0.reg .r13 == some (.ptr 0 1247) && w974d.S0.reg .r14 == some (.ptr 0 2256) &&
    w974d.S0.reg .r15 == some (.ptr 0 192) && loadSym w974d.S0.mem 0 8 8 == .retAddr &&
    writesWithin w974d.S0 [(0, 8, 16), (0, 160, 176), (0, 272, 321), (0, 336, 340), (0, 448, 455), (0, 912, 961),
      (0, 1024, 1040), (0, 1232, 1296)] && w974d.S0.regions == [3392]) = true := by
  decide +kernel

/-- Back from a chain step: the chain's offset `16 c` at 40 known as `var 0 << 4`, `var 0` (the chain) below 64. -/
def S938b : SState := (((init [3392] [(.r12, .ptr 0 224), (.r14, .ptr 0 2256), (.r15, .ptr 0 192),
    (.rsp, .ptr 0 16)]).withAlign 0 4).withKnownBytes 0 56 8 (.bin .shl .W64 (.var 0) (.lit 4))).withBound (.var 0) 64

sym_walk w938b := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714] 938 S938b

theorem w938b_ok : (keeps w938b.S0 [.rbx, .rdx, .rsi, .rbp, .r9, .r10, .r11, .r13] &&
    w938b.S0.reg .rax == some (.load 0 40 8) && w938b.S0.reg .rcx == some (.load 0 40 8) &&
    w938b.S0.reg .rdi == some (.lit 0) && w938b.S0.reg .rsp == some (.ptr 0 16) &&
    w938b.S0.reg .r8 == some (.load 0 32 8) && w938b.S0.reg .r12 == some (.ptr 0 224) &&
    w938b.S0.reg .r14 == some (.ptr 0 2256) && w938b.S0.reg .r15 == some (.ptr 0 192) &&
    w938b.S0.mem == [] && w938b.S0.regions == [3392] &&
    keeps w938b.S1 [.rbx, .rdx, .rsi, .rbp, .r9, .r10, .r11, .r13] &&
    w938b.S1.reg .rcx == some (.bin .add .W64 (.load 0 48 8) (.lit 1)) && w938b.S1.reg .rsp == some (.ptr 0 16) &&
    slotOk w938b.S1 (.var 0) 64 1232 (.load 0 192 8) (.load 0 200 8) && writesWithin w938b.S1 [(0, 1232, 2256)] &&
    w938b.S1.regions == [3392] && keeps w938b.S2 [.rbp, .r9, .r10, .r11, .r13] &&
    w938b.S2.reg .rbx == some (.ptr 0 2256) && w938b.S2.reg .rdx == some (.lit 1024) &&
    w938b.S2.reg .rsi == some (.ptr 0 1232) && w938b.S2.reg .rdi == some (.ptr 0 2256) &&
    w938b.S2.reg .rsp == some (.ptr 0 8) && w938b.S2.reg .r12 == some (.ptr 0 1232) &&
    w938b.S2.reg .r14 == some (.ptr 0 2256) && w938b.S2.reg .r15 == some (.ptr 0 192) &&
    loadSym w938b.S2.mem 0 8 8 == .retAddr && slotOk w938b.S2 (.var 0) 64 1232 (.load 0 192 8) (.load 0 200 8) &&
    writesWithin w938b.S2 [(0, 8, 16), (0, 1232, 2256)] && w938b.S2.regions == [3392]) = true := by
  decide +kernel

/-- A chain's head: the layer's signature (the word at 96) region 1, the chain `c` in RCX below 64. -/
def S895b : SState := (((init [3392, 1024] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.load 0 96 8) 1 0).withBound
    (.reg .rcx) 64

sym_walk w895b := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714] 895 S895b

/-- The chain's start, read at index `c` of the signature, its two words. -/
def va895 : Sym := slotLoad [] 1 0 16 8 (.reg .rcx) 0 63
def vb895 : Sym := slotLoad [] 1 8 16 8 (.reg .rcx) 0 63

/-- The digit `c` as the walk reads it. -/
def dg895 : Sym := .un (.zext .W8) .W32 (.loadx 0 336 (.reg .rcx) 1)

theorem w895b_ok : (keeps w895b.S0 [.rsi, .r9, .r10, .r11] &&
    w895b.S0.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) && w895b.S0.reg .rsp == some (.ptr 0 16) &&
    loadSym w895b.S0.mem 0 192 8 == va895 && loadSym w895b.S0.mem 0 200 8 == vb895 &&
    slotOk w895b.S0 (.reg .rcx) 64 1232 va895 vb895 && writesWithin w895b.S0 [(0, 48, 64), (0, 192, 208),
      (0, 1232, 2256)] && w895b.S0.regions == [3392, 1024] &&
    keeps w895b.S1 [.r9, .r10, .r11] && w895b.S1.reg .rbx == some (.ptr 0 2256) &&
    w895b.S1.reg .rdx == some (.lit 1024) && w895b.S1.reg .rsi == some (.ptr 0 1232) &&
    w895b.S1.reg .rdi == some (.ptr 0 2256) && w895b.S1.reg .rsp == some (.ptr 0 8) &&
    w895b.S1.reg .r12 == some (.ptr 0 1232) && w895b.S1.reg .r14 == some (.ptr 0 2256) &&
    w895b.S1.reg .r15 == some (.ptr 0 192) && loadSym w895b.S1.mem 0 8 8 == .retAddr &&
    slotOk w895b.S1 (.reg .rcx) 64 1232 va895 vb895 && writesWithin w895b.S1 [(0, 8, 16), (0, 48, 64),
      (0, 192, 208), (0, 1232, 2256)] && w895b.S1.regions == [3392, 1024] &&
    keeps w895b.S2 [.rsi, .r9, .r10, .r11] && w895b.S2.reg .rax == some dg895 &&
    w895b.S2.reg .rbx == some (.load 0 88 4) && w895b.S2.reg .rdi == some (.lit 0) &&
    w895b.S2.reg .rbp == some (.load 0 72 8) && w895b.S2.reg .rsp == some (.ptr 0 16) &&
    w895b.S2.reg .r8 == some (.load 0 32 8) && w895b.S2.reg .r12 == some (.ptr 0 224) &&
    w895b.S2.reg .r13 == some (.load 0 104 4) && w895b.S2.reg .r14 == some (.ptr 0 2256) &&
    w895b.S2.reg .r15 == some (.ptr 0 192) && loadSym w895b.S2.mem 0 88 4 == .load 0 88 4 &&
    loadSym w895b.S2.mem 0 104 4 == .load 0 104 4 &&
    loadSym w895b.S2.mem 0 64 4 == .bin .shl .W32 (.reg .rcx) (.lit 24) &&
    loadSym w895b.S2.mem 0 56 8 == .bin .shl .W64 (.reg .rcx) (.lit 4) &&
    loadSym w895b.S2.mem 0 48 8 == .reg .rcx &&
    loadSym w895b.S2.mem 0 192 8 == va895 && loadSym w895b.S2.mem 0 200 8 == vb895 &&
    writesWithin w895b.S2 [(0, 48, 68), (0, 192, 208)] && w895b.S2.regions == [3392, 1024]) = true := by
  decide +kernel

/-- Back from a FORS node: the tree `c` (the word at 64) below 24. -/
def S740b : SState := ((init [3392] [(.r13, .ptr 0 912), (.rbx, .ptr 0 2256), (.rsp, .ptr 0 16)]).withAlign 0
    4).withBound (.load 0 64 8) 24

sym_walk w740b := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714] 740 S740b

theorem w740b_ok : (keeps w740b.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11] &&
    w740b.S0.reg .rbx == some (.ptr 0 2256) && w740b.S0.reg .rsp == some (.ptr 0 16) &&
    w740b.S0.reg .r12 == some (.bin .add .W64 (.lit 16) (.reg .r12)) && w740b.S0.reg .r13 == some (.ptr 0 912) &&
    w740b.S0.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && w740b.S0.reg .r15 == some (.ptr 0 272) &&
    loadSym w740b.S0.mem 0 32 8 == .bin .add .W64 (.lit 18446744073709551615) (.reg .r15) &&
    writesWithin w740b.S0 [(0, 32, 40)] && w740b.S0.regions == [3392] &&
    keeps w740b.S1 [.rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11] && w740b.S1.reg .rbx == some (.ptr 0 2256) &&
    w740b.S1.reg .rdx == some (.bin .add .W64 (.load 0 64 8) (.lit 1)) && w740b.S1.reg .rsp == some (.ptr 0 16) &&
    w740b.S1.reg .r12 == some (.bin .add .W64 (.lit 176) (.load 0 88 8)) &&
    w740b.S1.reg .r13 == some (.ptr 0 912) && w740b.S1.reg .r15 == some (.ptr 0 272) &&
    slotOk w740b.S1 (.load 0 64 8) 24 1232 (.load 0 912 8) (.load 0 920 8) &&
    writesWithin w740b.S1 [(0, 32, 40), (0, 1232, 1616)] && w740b.S1.regions == [3392] &&
    keeps w740b.S2 [.rcx, .rbp, .r8, .r9, .r10, .r11] && w740b.S2.reg .rbx == some (.ptr 0 2256) &&
    w740b.S2.reg .rdx == some (.lit 384) && w740b.S2.reg .rsi == some (.ptr 0 1232) &&
    w740b.S2.reg .rdi == some (.ptr 0 2256) && w740b.S2.reg .rsp == some (.ptr 0 8) &&
    w740b.S2.reg .r12 == some (.ptr 0 1232) && w740b.S2.reg .r13 == some (.ptr 0 912) &&
    w740b.S2.reg .r15 == some (.ptr 0 272) && loadSym w740b.S2.mem 0 8 8 == .retAddr &&
    slotOk w740b.S2 (.load 0 64 8) 24 1232 (.load 0 912 8) (.load 0 920 8) &&
    writesWithin w740b.S2 [(0, 8, 16), (0, 32, 40), (0, 1232, 1616)] && w740b.S2.regions == [3392]) = true := by
  decide +kernel

/-- `w974d`'s copies: the digits, the leaf, the counter's bytes. -/
theorem w974_cp : (copyY w974d.S0.mem 0 1232 0 336 64 && copyY w974d.S0.mem 0 160 0 1296 16 &&
    copyY w974d.S0.mem 0 336 0 152 4) = true := by
  decide +kernel

end

end X86.Pilot.NewCall0SW654
