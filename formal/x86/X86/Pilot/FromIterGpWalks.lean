module

public import X86.Pilot.RustAllocKit
public import X86.Code.F.From_iter_8f0289cc
public meta import X86.Code.F.From_iter_8f0289cc
public meta import X86.Sym

/-!
# Walks of `Vec<F128>::from_iter` over bytes by `g_pow`

Region 0 is the frame from the callees' return address up (88 bytes: the vector at 8, pushes at 32 to 80, the return
address at 80). `wA` runs to `__rust_alloc`, to the join at 37 for an empty slice, or to the overflow trap; `wB` from
`__rust_alloc`'s return to the null trap or the join; `wC` from the join to `reserve`; `wD` from its return to the
empty slice's return or the loop's head; `wL` from the head to `g_pow` (the byte region 1); `wM` from its return to the
head or the return (the element region 1, `out` region 2).
-/

namespace X86.Pilot.FromIterGp

open X86.Sym X86.Code.F.From_iter_8f0289cc

@[expose] public section

def raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"
def resL : Label :=
  "_RNvMs_NtCsaWpKMZoDXGk_5alloc3vecINtB4_3VecNtNtNtCsfbRHrTo4UN0_17stable_primitives5field8gf2_64x24F128E7reserve\
Cs7AEUeLLfiuW_10stable_pcs"
def gpL : Label := "_RNvNtCsfbRHrTo4UN0_17stable_primitives5field5g_pow"

def SA : SState := init [88] [(.rsp, .ptr 0 80)]
def SB : SState := init [88] [(.rsp, .ptr 0 8)]
def SC : SState := init [88] [(.rsp, .ptr 0 8)]
def SD : SState := (init [88, 24] [(.r13, .ptr 0 8), (.rsp, .ptr 0 8)]).withAlias (.reg .rbx) 1 0
def SL : SState := (init [88, 1] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .r14) (.reg .r12)) 1 0
def SM : SState := ((init [88, 16, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .rbp) 1 8).withAlias (.reg .rbx) 2 0

sym_walk wA := run code jumps [37, 54] 0 SA
sym_walk wB := run code jumps [37, 54] 30 SB
sym_walk wC := run code jumps [37, 54] 37 SC
sym_walk wD := run code jumps [37, 54] 45 SD
sym_walk wL := run code jumps [37, 54] 54 SL
sym_walk wM := run code jumps [37, 54] 57 SM

/-- The slice's byte length, the count. -/
def lenS : Sym := .bin .sub .W64 (.reg .rdx) (.reg .rsi)
/-- `16 n` as the binary computes it. -/
def s16 : Sym := .bin .shl .W64 lenS (.lit 4)

/-- The pushes and the return address as the entry walk leaves them. -/
def pushOk (S : SState) : Bool :=
  loadSym S.mem 0 32 8 == .reg .rbx && loadSym S.mem 0 40 8 == .reg .r12 && loadSym S.mem 0 48 8 == .reg .r13 &&
    loadSym S.mem 0 56 8 == .reg .r14 && loadSym S.mem 0 64 8 == .reg .r15 && loadSym S.mem 0 72 8 == .reg .rbp &&
    loadSym S.mem 0 80 8 == .load 0 80 8

theorem wA0_ok : (wA.S0.reg .rax == some (.lit 8) && wA.S0.reg .rcx == some (.lit 0) &&
    wA.S0.reg .rbx == some (.reg .rdi) && wA.S0.reg .r12 == some (.reg .rdx) && wA.S0.reg .r14 == some (.reg .rsi) &&
    wA.S0.reg .r15 == some lenS && wA.S0.reg .rsp == some (.ptr 0 8) && wA.S0.reg .rbp == some (.reg .rbp) &&
    pushOk wA.S0 && writesWithin wA.S0 [(0, 32, 80)] && wA.S0.regions == [88]) = true := by
  decide +kernel

theorem wA1_ok : (wA.S1.reg .rdi == some s16 && wA.S1.reg .rsi == some (.lit 8) &&
    wA.S1.reg .rbx == some (.reg .rdi) && wA.S1.reg .r12 == some (.reg .rdx) && wA.S1.reg .r14 == some (.reg .rsi) &&
    wA.S1.reg .r15 == some lenS && wA.S1.reg .rsp == some (.ptr 0 0) && wA.S1.reg .rbp == some (.reg .rbp) &&
    pushOk wA.S1 && writesWithin wA.S1 [(0, 0, 80)] && wA.S1.regions == [88]) = true := by
  decide +kernel

theorem wB_ok : (csOk wB.S0 && wB.S0.reg .rax == some (.reg .rax) && wB.S0.reg .rcx == some (.reg .r15) &&
    wB.S0.reg .rsp == some (.ptr 0 8) && wB.S0.mem == [] && wB.S0.regions == [88]) = true := by
  decide +kernel

theorem wC_ok : (wC.S0.reg .rbx == some (.reg .rbx) && wC.S0.reg .rbp == some (.reg .rbp) &&
    wC.S0.reg .r12 == some (.reg .r12) && wC.S0.reg .r14 == some (.reg .r14) && wC.S0.reg .r15 == some (.reg .r15) &&
    wC.S0.reg .rsi == some (.reg .r15) && wC.S0.reg .rdi == some (.ptr 0 8) && wC.S0.reg .rsp == some (.ptr 0 0) &&
    wC.S0.reg .r13 == some (.ptr 0 8) && loadSym wC.S0.mem 0 8 8 == .reg .rcx &&
    loadSym wC.S0.mem 0 16 8 == .reg .rax && loadSym wC.S0.mem 0 24 8 == .lit 0 &&
    writesWithin wC.S0 [(0, 0, 32)] && wC.S0.regions == [88]) = true := by
  decide +kernel

theorem wD0_ok : (wD.S0.reg .rsp == some (.ptr 0 88) &&
    popsOk wD.S0 0 [(.rbx, 32), (.r12, 40), (.r13, 48), (.r14, 56), (.r15, 64), (.rbp, 72)] &&
    loadSym wD.S0.mem 1 0 8 == .load 0 8 8 && loadSym wD.S0.mem 1 8 8 == .load 0 16 8 &&
    loadSym wD.S0.mem 1 16 8 == .load 0 24 8 && writesWithin wD.S0 [(0, 24, 32), (1, 0, 24)] &&
    wD.S0.regions == [88, 24]) = true := by
  decide +kernel

theorem wD1_ok : (wD.S1.reg .rbp ==
    some (.bin .add .W64 (.lit 8) (.bin .add .W64 (.bin .shl .W64 (.load 0 24 8) (.lit 4)) (.load 0 16 8))) &&
    wD.S1.reg .r12 == some (.lit 0) && wD.S1.reg .r13 == some (.load 0 24 8) && wD.S1.reg .rsp == some (.ptr 0 8) &&
    wD.S1.reg .rbx == some (.reg .rbx) && wD.S1.reg .r14 == some (.reg .r14) && wD.S1.reg .r15 == some (.reg .r15) &&
    wD.S1.mem == [] && wD.S1.regions == [88, 24]) = true := by
  decide +kernel

theorem wL_ok : (csOk wL.S0 && wL.S0.reg .rdi == some (.un (.zext .W8) .W32 (.load 1 0 1)) &&
    wL.S0.reg .rsp == some (.ptr 0 0) && writesWithin wL.S0 [(0, 0, 8)] && wL.S0.regions == [88, 1]) = true := by
  decide +kernel

theorem wM0_ok : (wM.S0.reg .rbx == some (.reg .rbx) && wM.S0.reg .r13 == some (.reg .r13) &&
    wM.S0.reg .r14 == some (.reg .r14) && wM.S0.reg .r15 == some (.reg .r15) &&
    wM.S0.reg .rbp == some (.bin .add .W64 (.lit 16) (.reg .rbp)) && wM.S0.reg .rsp == some (.ptr 0 8) &&
    wM.S0.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) && loadSym wM.S0.mem 1 8 8 == .lit 0 &&
    loadSym wM.S0.mem 1 0 8 == .reg .rax && writesWithin wM.S0 [(1, 0, 16)] && wM.S0.regions == [88, 16, 24]) =
    true := by
  decide +kernel

theorem wM1_ok : (wM.S1.reg .rsp == some (.ptr 0 88) &&
    popsOk wM.S1 0 [(.rbx, 32), (.r12, 40), (.r13, 48), (.r14, 56), (.r15, 64), (.rbp, 72)] &&
    loadSym wM.S1.mem 2 0 8 == .load 0 8 8 && loadSym wM.S1.mem 2 8 8 == .load 0 16 8 &&
    loadSym wM.S1.mem 2 16 8 == .bin .add .W64 (.bin .add .W64 (.reg .r12) (.lit 1)) (.reg .r13) &&
    loadSym wM.S1.mem 1 8 8 == .lit 0 && loadSym wM.S1.mem 1 0 8 == .reg .rax &&
    writesWithin wM.S1 [(0, 24, 32), (1, 0, 16), (2, 0, 24)] && wM.S1.regions == [88, 16, 24]) = true := by
  decide +kernel

end

end X86.Pilot.FromIterGp
