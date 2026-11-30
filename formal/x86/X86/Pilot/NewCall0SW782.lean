module

public import X86.Pilot.NewCall0WBase
public meta import X86.Code.F.New_call
public meta import X86.Sym
public meta import X86.Sym.Facts

/-!
# `New_call`'s walks over the layers' heights (782, 790) and to `Enc`'s `memset` (801)

The heights' table (`path_range`'s, at its label) is region 1 with its words known; the layer (RDI), the loop's
index (RDX) and its sum (RCX) are literals: `w782a`..`c` (layers 0 to 2) and `w790a`..`c` (layer 1 index 0, layer 2
indices 0 and 1) run to the sum's end (801, a cut) or the loop's head (790). `w801` runs from 801 to `memset`, the
layer's signature (`load 0 96 8`) region 1 for its counter.
-/

namespace X86.Pilot.NewCall0SW782

open X86.Sym X86.Code.F.New_call X86.Pilot.NewCall0WBase

@[expose] public section

/-- The heights' label. -/
def hLab : Label := ".Lanon.2a5b96b8005186808ee6a69cd09d91e1.1"

/-- The heights' words. -/
def hKn : List Write := [⟨1, 0, 8, .lit 8⟩, ⟨1, 8, 8, .lit 8⟩, ⟨1, 16, 8, .lit 10⟩]

/-- At the layers' head, layer `v`. -/
def S782k (v : Nat) : SState := ((init [3392, 24] [(.r12, .ptr 0 1232), (.rbx, .ptr 0 2256), (.rsp, .ptr 0 16),
  (.rdi, .lit v)] [(hLab, 1)]).withAlign 0 4).withKnownList hKn

/-- At the heights' sum, layer `v`, index `q`. -/
def S790k (v q : Nat) : SState := ((init [3392, 24] [(.r12, .ptr 0 1232), (.r14, .ptr 0 224), (.rbx, .ptr 0 2256),
  (.rsp, .ptr 0 16), (.rdi, .lit v), (.rdx, .lit q), (.rcx, .lit (8 * q))] [(hLab, 1)]).withAlign 0 4).withKnownList hKn

sym_walk w782a := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714, 801] 782 (S782k 0)

sym_walk w782b := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714, 801] 782 (S782k 1)

sym_walk w782c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714, 801] 782 (S782k 2)

sym_walk w790a := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714, 801] 790 (S790k 1 0)

sym_walk w790b := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714, 801] 790 (S790k 2 0)

sym_walk w790c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714, 801] 790 (S790k 2 1)

theorem w782a_ok : (keeps w782a.S0 [.rbp, .r15] && w782a.S0.reg .rax == some (.lit 8) &&
    w782a.S0.reg .rcx == some (.lit 0) && w782a.S0.reg .rsi == some (.load 0 264 8) &&
    w782a.S0.reg .rdi == some (.lit 0) && w782a.S0.reg .rbx == some (.ptr 0 2256) &&
    w782a.S0.reg .rsp == some (.ptr 0 16) && w782a.S0.reg .r12 == some (.ptr 0 1232) &&
    w782a.S0.reg .r14 == some (.ptr 0 224) &&
    w782a.S0.mem == []) = true := by
  decide +kernel

theorem w782b_ok : (keeps w782b.S0 [.rbp, .r15] && w782b.S0.reg .rax == some (.lit 8) &&
    w782b.S0.reg .rcx == some (.lit 0) && w782b.S0.reg .rdx == some (.lit 0) &&
    w782b.S0.reg .rsi == some (.load 0 264 8) && w782b.S0.reg .rdi == some (.lit 1) &&
    w782b.S0.reg .rbx == some (.ptr 0 2256) && w782b.S0.reg .rsp == some (.ptr 0 16) &&
    w782b.S0.reg .r12 == some (.ptr 0 1232) && w782b.S0.reg .r14 == some (.ptr 0 224) &&
    w782b.S0.mem == []) = true := by
  decide +kernel

theorem w782c_ok : (keeps w782c.S0 [.rbp, .r15] && w782c.S0.reg .rax == some (.lit 10) &&
    w782c.S0.reg .rcx == some (.lit 0) && w782c.S0.reg .rdx == some (.lit 0) &&
    w782c.S0.reg .rsi == some (.load 0 264 8) && w782c.S0.reg .rdi == some (.lit 2) &&
    w782c.S0.reg .rbx == some (.ptr 0 2256) && w782c.S0.reg .rsp == some (.ptr 0 16) &&
    w782c.S0.reg .r12 == some (.ptr 0 1232) && w782c.S0.reg .r14 == some (.ptr 0 224) &&
    w782c.S0.mem == []) = true := by
  decide +kernel

theorem w790a_ok : (keeps w790a.S0 [.rbp, .r15, .rax, .rsi] && w790a.S0.reg .rcx == some (.lit 8) &&
    w790a.S0.reg .rdi == some (.lit 1) && w790a.S0.reg .rbx == some (.ptr 0 2256) &&
    w790a.S0.reg .rsp == some (.ptr 0 16) && w790a.S0.reg .r12 == some (.ptr 0 1232) &&
    w790a.S0.reg .r14 == some (.ptr 0 224) &&
    w790a.S0.mem == []) = true := by
  decide +kernel

theorem w790b_ok : (keeps w790b.S0 [.rbp, .r15, .rax, .rsi] && w790b.S0.reg .rcx == some (.lit 8) &&
    w790b.S0.reg .rdx == some (.lit 1) && w790b.S0.reg .rdi == some (.lit 2) &&
    w790b.S0.reg .rbx == some (.ptr 0 2256) && w790b.S0.reg .rsp == some (.ptr 0 16) &&
    w790b.S0.reg .r12 == some (.ptr 0 1232) && w790b.S0.reg .r14 == some (.ptr 0 224) &&
    w790b.S0.mem == []) = true := by
  decide +kernel

theorem w790c_ok : (keeps w790c.S0 [.rbp, .r15, .rax, .rsi] && w790c.S0.reg .rcx == some (.lit 16) &&
    w790c.S0.reg .rdi == some (.lit 2) && w790c.S0.reg .rbx == some (.ptr 0 2256) &&
    w790c.S0.reg .rsp == some (.ptr 0 16) && w790c.S0.reg .r12 == some (.ptr 0 1232) &&
    w790c.S0.reg .r14 == some (.ptr 0 224) &&
    w790c.S0.mem == []) = true := by
  decide +kernel

/-- The layer's leaf at 801: the index shifted by the heights below, cut to the layer's height. -/
def lf801 : Sym := .bin .bzhi .W32 (.bin .shr .W64 (.reg .rsi) (.reg .rcx)) (.bin .and .W32 (.reg .rax) (.lit 63))

/-- The layer's tree at 801. -/
def tr801 : Sym := .bin .shr .W64 (.bin .shr .W64 (.reg .rsi) (.reg .rcx)) (.reg .rax)

/-- From 801: the layer's signature region 1. -/
def S801 : SState := ((init [3392, 1028] [(.r12, .ptr 0 1232), (.r14, .ptr 0 224), (.rbx, .ptr 0 2256),
  (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.load 0 96 8) 1 0

sym_walk w801 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714, 801] 801 S801

theorem w801_ok : (keeps w801.S0 [.rbp] && w801.S0.reg .rbx == some (.ptr 0 2256) &&
    w801.S0.reg .rdx == some (.lit 344) && w801.S0.reg .rsi == some (.lit 0) &&
    w801.S0.reg .rdi == some (.ptr 0 1232) && w801.S0.reg .rsp == some (.ptr 0 8) &&
    w801.S0.reg .r12 == some (.ptr 0 1232) && w801.S0.reg .r13 == some (.load 1 1024 4) &&
    w801.S0.reg .r14 == some (.ptr 0 224) && w801.S0.reg .r15 == some (.bin .add .W64 (.lit 1028) (.reg .r15)) &&
    loadSym w801.S0.mem 0 8 8 == .retAddr && loadSym w801.S0.mem 0 248 8 == .lit 0 &&
    loadSym w801.S0.mem 0 104 4 == .un .trunc .W32 (.un .bswap .W32 lf801) &&
    loadSym w801.S0.mem 0 472 8 == lf801 && loadSym w801.S0.mem 0 32 8 == .un .bswap .W64 tr801 &&
    loadSym w801.S0.mem 0 244 4 == .un .byteSwap .W32 lf801 && loadSym w801.S0.mem 0 240 4 == .lit 117440512 &&
    loadSym w801.S0.mem 0 232 8 == .un .byteSwap .W64 tr801 && loadSym w801.S0.mem 0 228 4 == .lit 0 &&
    loadSym w801.S0.mem 0 88 4 == .un .trunc .W32 (.un .bswap .W32 (.un .trunc .W32 (.reg .rdi))) &&
    loadSym w801.S0.mem 0 144 8 == .reg .rdi && loadSym w801.S0.mem 0 224 4 == .un .byteSwap .W32 (.reg .rdi) &&
    loadSym w801.S0.mem 0 464 8 == .bin .add .W64 (.reg .rdi) (.lit 1) &&
    writesWithin w801.S0 [(0, 8, 16), (0, 32, 40), (0, 88, 92), (0, 104, 108), (0, 144, 152), (0, 224, 256),
      (0, 464, 480)] && w801.S0.regions == [3392, 1028]) = true := by
  decide +kernel

end

end X86.Pilot.NewCall0SW782
