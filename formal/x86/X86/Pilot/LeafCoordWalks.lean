module

public import X86.Spec.CallStep
public import X86.Pilot.XmulXAt
public import X86.Code.F.Leaf_coord_at_a248cf66
public meta import X86.Code.F.Leaf_coord_at_a248cf66
public meta import X86.Sym

/-!
# `leaf::coord_at`, the walks

Region 0 is the frame: 72 bytes from 64 below the return address (a callee's return address at 0, the pushes at 8 to
56). The entry dispatches through `.LJTI162_0` on the tag: one walk per tag (`wE*`), the tag known bytes of the
`Coord` (region 1) and the table's entry a known word, the label it holds (region 2). `Col` reads the row's element
(region 3). `GCol` and `Prod` call `g_pow` (back at 78 and 38) and join at 82 for the last product (`wM`); `Sum`'s
loop head is 22, its turn calls `coord_at` itself (back at 28).
-/

namespace X86.Pilot.LeafCoord

open X86.Sym X86.Code.F.Leaf_coord_at_a248cf66 X86.Pilot.XmulXAt

@[expose] public section

def jtL : Label := ".LJTI.Leaf_coord_at_a248cf66.0"
def selfL : Label := "_RNvNtCs6aX68PUoJQI_19stable_lean_vm_core4leaf8coord_at"
def gpowL : Label := "_RNvNtCsfbRHrTo4UN0_17stable_primitives5field5g_pow"

/-- `p + 8 i`. -/
def ix (p i : Sym) : Sym := .bin .add .W64 p (.bin .mul .W64 i (.lit 8))
/-- `Col`'s index into the row, `i - base`. -/
def colS : Sym := .bin .sub .W64 (.load 1 8 8) (.reg .rcx)

/-- The entry at tag `t`, the table's entry `l`. -/
def SE (t : Nat) (l : Label) : SState :=
  ((init [72, 32, 56] [(.rsp, .ptr 0 64), (.rdi, .ptr 1 0)] [(jtL, 2)]).withKnownBytes 1 0 4 (.lit t)).withKnownBytes
    2 (8 * t) 8 (.label l)
/-- `Col`'s entry: the element too (region 3). -/
def SE1 : SState :=
  (((init [72, 32, 56, 8] [(.rsp, .ptr 0 64), (.rdi, .ptr 1 0)] [(jtL, 2)]).withKnownBytes 1 0 4
    (.lit 1)).withKnownBytes 2 8 8 (.label ".LLeaf_coord_at_a248cf66_2")).withAlias (ix (.reg .rsi) colS) 3 0
def SL : SState := init [72] [(.rsp, .ptr 0 8)]
/-- Back from `Prod`'s `g_pow`: the element at `i` (region 1). -/
def SP : SState :=
  (init [72, 8] [(.rsp, .ptr 0 8)]).withAlias (ix (.reg .rbx) (.bin .sub .W64 (.reg .r13) (.reg .r15))) 1 0
/-- The last product: the element at R12 (region 1), XMM0 the first factor (variable 0). -/
def SM : SState := ((init [72, 8] [(.rsp, .ptr 0 8)]).withAlias (ix (.reg .rbx) (.reg .r12)) 1 0).setVReg .mm0
  (some (.lanes4 (.var 0) (.lit 0) (.lit 0) (.lit 0)))

sym_walk wE0 := run code ((12, 13) :: jumps) [] 0 (SE 0 ".LLeaf_coord_at_a248cf66_1")
sym_walk wE1 := run code ((12, 67) :: jumps) [] 0 SE1
sym_walk wE2 := run code ((12, 74) :: jumps) [] 0 (SE 2 ".LLeaf_coord_at_a248cf66_4")
sym_walk wE3 := run code ((12, 33) :: jumps) [] 0 (SE 3 ".LLeaf_coord_at_a248cf66_7")
sym_walk wE6 := run code ((12, 16) :: jumps) [22] 0 (SE 6 ".LLeaf_coord_at_a248cf66_10")
sym_walk wL := run code jumps [22] 22 SL
sym_walk wC := run code jumps [22] 28 SL
sym_walk wP := run code jumps [82] 38 SP
sym_walk wG := run code jumps [82] 78 SL
sym_walk wM := run code jumps [] 82 SM

/-- The fold of the high word with the shifts by 61 and 63 swapped, as `Prod`'s first product forms it. -/
def vS2 (hi : Sym) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 hi (.lit 60)) hi)
    (.bin .xor .W64 (.bin .shr .W64 hi (.lit 63)) (.bin .shr .W64 hi (.lit 61)))
def redX2 (lo hi : Sym) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shl .W64 (vS2 hi) (.lit 4)) (.bin .mul .W64 (vS2 hi) (.lit 8)))
    (.bin .xor .W64 (.bin .add .W64 (vS2 hi) (vS2 hi)) lo)) (vS2 hi)
def redT2 (a b : Sym) : Sym := redX2 (.vlane (pS a b) 0) (.vlane (pS a b) 1)

/-- The pushes. -/
def pushes : List (Reg64 × Nat) := [(.rbx, 16), (.r12, 24), (.r13, 32), (.r14, 40), (.r15, 48), (.rbp, 56)]

def pushOk (S : SState) : Bool :=
  (pushes.all fun q => loadSym S.mem 0 q.2 8 == .reg q.1) && loadSym S.mem 0 64 8 == .load 0 64 8

theorem wE0_ok : (wE0.S0.reg .rax == some (.load 1 8 8) && wE0.S0.reg .rsp == some (.ptr 0 72) && csOk wE0.S0 &&
    writesWithin wE0.S0 [(0, 8, 64)] && wE0.S0.regions == [72, 32, 56]) = true := by decide +kernel

theorem wE1_ok : (wE1.S1.reg .rax == some (.load 3 0 8) && wE1.S1.reg .rsp == some (.ptr 0 72) && csOk wE1.S1 &&
    writesWithin wE1.S1 [(0, 8, 64)] && wE1.S1.regions == [72, 32, 56, 8]) = true := by decide +kernel

theorem wE2_ok : (wE2.S0.reg .rdi == some (.load 1 4 4) && wE2.S0.reg .r12 == some (.load 1 8 8) &&
    wE2.S0.reg .rbx == some (.reg .rsi) && wE2.S0.reg .r14 == some (.reg .rdx) && wE2.S0.reg .r15 == some (.reg .rcx) &&
    wE2.S0.reg .rsp == some (.ptr 0 0) && pushOk wE2.S0 && writesWithin wE2.S0 [(0, 0, 64)] &&
    wE2.S0.regions == [72, 32, 56]) = true := by decide +kernel

theorem wE3_ok : (wE3.S0.reg .rdi == some (.load 1 4 4) && wE3.S0.reg .r12 == some (.load 1 16 8) &&
    wE3.S0.reg .r13 == some (.load 1 8 8) && wE3.S0.reg .rbx == some (.reg .rsi) &&
    wE3.S0.reg .r14 == some (.reg .rdx) && wE3.S0.reg .r15 == some (.reg .rcx) && wE3.S0.reg .rsp == some (.ptr 0 0) &&
    pushOk wE3.S0 && writesWithin wE3.S0 [(0, 0, 64)] && wE3.S0.regions == [72, 32, 56]) = true := by decide +kernel

theorem wE6_ok : (wE6.S0.reg .rax == some (.lit 0) && wE6.S0.reg .rsp == some (.ptr 0 72) && csOk wE6.S0 &&
    writesWithin wE6.S0 [(0, 8, 64)] && wE6.S0.regions == [72, 32, 56] &&
    wE6.S1.reg .rbp == some (.load 1 24 8) && wE6.S1.reg .r12 == some (.lit 0) &&
    wE6.S1.reg .r13 == some (.load 1 16 8) && wE6.S1.reg .rbx == some (.reg .rsi) &&
    wE6.S1.reg .r14 == some (.reg .rdx) && wE6.S1.reg .r15 == some (.reg .rcx) && wE6.S1.reg .rsp == some (.ptr 0 8) &&
    pushOk wE6.S1 && writesWithin wE6.S1 [(0, 8, 64)] && wE6.S1.regions == [72, 32, 56]) = true := by decide +kernel

def keepL (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

theorem wL_ok : (wL.S0.reg .rcx == some (.reg .r15) && wL.S0.reg .rdx == some (.reg .r14) &&
    wL.S0.reg .rsi == some (.reg .rbx) && wL.S0.reg .rdi == some (.reg .r13) && wL.S0.reg .rsp == some (.ptr 0 0) &&
    csOk wL.S0 && writesWithin wL.S0 [(0, 0, 8)] && wL.S0.regions == [72]) = true := by decide +kernel

theorem wC_ok : (wC.S0.reg .rbp == some (.bin .sub .W64 (.reg .rbp) (.lit 1)) &&
    wC.S0.reg .r12 == some (.bin .xor .W64 (.reg .r12) (.reg .rax)) &&
    wC.S0.reg .r13 == some (.bin .add .W64 (.lit 32) (.reg .r13)) && wC.S0.reg .rsp == some (.ptr 0 8) &&
    keepL wC.S0 [.rbx, .r14, .r15] && wC.S0.mem == [] && wC.S0.regions == [72] &&
    wC.S1.reg .rax == some (.bin .xor .W64 (.reg .r12) (.reg .rax)) && wC.S1.reg .rsp == some (.ptr 0 72) &&
    popsOk wC.S1 0 pushes && wC.S1.mem == [] && wC.S1.regions == [72]) = true := by decide +kernel

theorem wP_ok : (wP.S2.reg .r12 == some (.bin .sub .W64 (.reg .r12) (.reg .r15)) &&
    wP.S2.vreg .mm0 == some (.lanes4 (redT2 (.reg .rax) (.load 1 0 8)) (.lit 0) (.lit 0) (.lit 0)) &&
    wP.S2.reg .rsp == some (.ptr 0 8) && keepL wP.S2 [.rbx, .rbp, .r14, .r15] && wP.S2.mem == [] &&
    wP.S2.regions == [72, 8]) = true := by decide +kernel

theorem wG_ok : (wG.S1.reg .r12 == some (.bin .sub .W64 (.reg .r12) (.reg .r15)) &&
    wG.S1.vreg .mm0 == some (.lanes4 (.reg .rax) (.lit 0) (.lit 0) (.lit 0)) &&
    wG.S1.reg .rsp == some (.ptr 0 8) && keepL wG.S1 [.rbx, .rbp, .r13, .r14, .r15] && wG.S1.mem == [] &&
    wG.S1.regions == [72]) = true := by decide +kernel

theorem wM_ok : (wM.S0.reg .rax == some (redT (.var 0) (.load 1 0 8)) &&
    wM.S0.reg .rsp == some (.ptr 0 72) && popsOk wM.S0 0 pushes && wM.S0.mem == [] &&
    wM.S0.regions == [72, 8]) = true := by decide +kernel

end

end X86.Pilot.LeafCoord
