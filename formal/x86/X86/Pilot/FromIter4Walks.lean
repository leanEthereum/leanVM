module

public import X86.Pilot.RustAllocKit
public import X86.Code.F.From_iter_d085f9ef
public meta import X86.Code.F.From_iter_d085f9ef
public meta import X86.Sym

/-!
# Walks of `Vec<E>::from_iter` over a slice of `F128` (`to_scalar`)

Region 0 is the frame from the callees' return address up (88 bytes: the vector at 16, pushes at 40 to 80, the return
address at 80). `wA` runs to `__rust_alloc`, to the join at 31 for an empty slice, or to the length trap; `wB` from
`__rust_alloc`'s return to the null trap or the join; `wC` from the join to `reserve`; `wD` from its return to the
empty slice's return or the copy loop's head; `wL` one turn: the source element region 1, the destination element
region 2, `out` region 3.
-/

namespace X86.Pilot.FromIter4

open X86.Sym X86.Code.F.From_iter_d085f9ef

@[expose] public section

def raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"
def resL : Label := "_RNvMs_NtCsaWpKMZoDXGk_5alloc3vecINtB4_3VecNtNtCsfS5akGJsFWA_8verifier5field1EE7reserveBI_"

def SA : SState := init [88] [(.rsp, .ptr 0 80)]
def SB : SState := init [88] [(.rsp, .ptr 0 8)]
def SC : SState := init [88] [(.rsp, .ptr 0 8)]
def SD : SState := (init [88, 24] [(.r13, .ptr 0 16), (.rsp, .ptr 0 8)]).withAlias (.reg .rbx) 1 0
def SL : SState := (((init [88, 16, 16, 24] [(.r13, .ptr 0 16), (.rsp, .ptr 0 8)]).withAlias
  (.bin .add .W64 (.reg .r14) (.reg .rsi)) 1 8).withAlias (.bin .add .W64 (.reg .rcx) (.reg .rsi)) 2 8).withAlias
  (.reg .rbx) 3 0

sym_walk wA := run code jumps [31, 48] 0 SA
sym_walk wB := run code jumps [31, 48] 24 SB
sym_walk wC := run code jumps [31, 48] 31 SC
sym_walk wD := run code jumps [31, 48] 39 SD
sym_walk wL := run code jumps [31, 48] 48 SL

/-- The slice's byte length. -/
def lenS : Sym := .bin .sub .W64 (.reg .rdx) (.reg .rsi)
/-- The element count. -/
def cntS : Sym := .bin .shr .W64 lenS (.lit 4)

/-- The pushes and the return address as the entry walk leaves them. -/
def pushOk (S : SState) : Bool :=
  loadSym S.mem 0 40 8 == .reg .rbx && loadSym S.mem 0 48 8 == .reg .r12 && loadSym S.mem 0 56 8 == .reg .r13 &&
    loadSym S.mem 0 64 8 == .reg .r14 && loadSym S.mem 0 72 8 == .reg .r15 && loadSym S.mem 0 80 8 == .load 0 80 8

theorem wA0_ok : (wA.S0.reg .rax == some (.lit 8) && wA.S0.reg .rcx == some (.lit 0) &&
    wA.S0.reg .rbx == some (.reg .rdi) && wA.S0.reg .r12 == some (.reg .rdx) && wA.S0.reg .r14 == some (.reg .rsi) &&
    wA.S0.reg .r15 == some cntS && wA.S0.reg .rsp == some (.ptr 0 8) && wA.S0.reg .rbp == some (.reg .rbp) &&
    pushOk wA.S0 && writesWithin wA.S0 [(0, 40, 80)] && wA.S0.regions == [88]) = true := by
  decide +kernel

theorem wA1_ok : (wA.S1.reg .rdi == some lenS && wA.S1.reg .rsi == some (.lit 8) &&
    wA.S1.reg .rbx == some (.reg .rdi) && wA.S1.reg .r12 == some (.reg .rdx) && wA.S1.reg .r14 == some (.reg .rsi) &&
    wA.S1.reg .r15 == some cntS && wA.S1.reg .rsp == some (.ptr 0 0) && wA.S1.reg .rbp == some (.reg .rbp) &&
    pushOk wA.S1 && writesWithin wA.S1 [(0, 0, 80)] && wA.S1.regions == [88]) = true := by
  decide +kernel

theorem wB_ok : (csOk wB.S0 && wB.S0.reg .rax == some (.reg .rax) && wB.S0.reg .rcx == some (.reg .r15) &&
    wB.S0.reg .rsp == some (.ptr 0 8) && wB.S0.mem == [] && wB.S0.regions == [88]) = true := by
  decide +kernel

theorem wC_ok : (wC.S0.reg .rbx == some (.reg .rbx) && wC.S0.reg .rbp == some (.reg .rbp) &&
    wC.S0.reg .r12 == some (.reg .r12) && wC.S0.reg .r14 == some (.reg .r14) && wC.S0.reg .r15 == some (.reg .r15) &&
    wC.S0.reg .rsi == some (.reg .r15) && wC.S0.reg .rdi == some (.ptr 0 16) && wC.S0.reg .rsp == some (.ptr 0 0) &&
    wC.S0.reg .r13 == some (.ptr 0 16) && loadSym wC.S0.mem 0 16 8 == .reg .rcx &&
    loadSym wC.S0.mem 0 24 8 == .reg .rax && loadSym wC.S0.mem 0 32 8 == .lit 0 &&
    writesWithin wC.S0 [(0, 0, 8), (0, 16, 40)] && wC.S0.regions == [88]) = true := by
  decide +kernel

theorem wD0_ok : (wD.S0.reg .rsp == some (.ptr 0 88) &&
    popsOk wD.S0 0 [(.rbx, 40), (.r12, 48), (.r13, 56), (.r14, 64), (.r15, 72)] &&
    loadSym wD.S0.mem 1 0 8 == .load 0 16 8 && loadSym wD.S0.mem 1 8 8 == .load 0 24 8 &&
    loadSym wD.S0.mem 1 16 8 == .load 0 32 8 && writesWithin wD.S0 [(0, 32, 40), (1, 0, 24)] &&
    wD.S0.regions == [88, 24]) = true := by
  decide +kernel

theorem wD1_ok : (wD.S1.reg .rax == some (.load 0 32 8) &&
    wD.S1.reg .rcx == some (.bin .add .W64 (.load 0 24 8) (.bin .shl .W64 (.load 0 32 8) (.lit 4))) &&
    wD.S1.reg .rdx == some (.lit 0) && wD.S1.reg .rsi == some (.lit 8) && wD.S1.reg .rsp == some (.ptr 0 8) &&
    wD.S1.reg .r13 == some (.ptr 0 16) && wD.S1.reg .r15 == some (.un .neg .W64 (.reg .r15)) &&
    wD.S1.reg .rbx == some (.reg .rbx) && wD.S1.reg .rbp == some (.reg .rbp) && wD.S1.reg .r14 == some (.reg .r14) &&
    wD.S1.mem == [] && wD.S1.regions == [88, 24]) = true := by
  decide +kernel

/-- The element moved. -/
def movedOk (S : SState) : Bool := loadSym S.mem 2 0 8 == .load 1 0 8 && loadSym S.mem 2 8 8 == .load 1 8 8

theorem wL0_ok : (wL.S0.reg .rax == some (.reg .rax) && wL.S0.reg .rbx == some (.reg .rbx) &&
    wL.S0.reg .rcx == some (.reg .rcx) && wL.S0.reg .rbp == some (.reg .rbp) && wL.S0.reg .r14 == some (.reg .r14) &&
    wL.S0.reg .r15 == some (.reg .r15) && wL.S0.reg .rdx == some (.bin .sub .W64 (.reg .rdx) (.lit 1)) &&
    wL.S0.reg .rsi == some (.bin .add .W64 (.lit 16) (.reg .rsi)) && wL.S0.reg .rsp == some (.ptr 0 8) &&
    wL.S0.reg .r13 == some (.ptr 0 16) && movedOk wL.S0 && writesWithin wL.S0 [(2, 0, 16)] &&
    wL.S0.regions == [88, 16, 16, 24]) = true := by
  decide +kernel

theorem wL1_ok : (wL.S1.reg .rsp == some (.ptr 0 88) &&
    popsOk wL.S1 0 [(.rbx, 40), (.r12, 48), (.r13, 56), (.r14, 64), (.r15, 72)] &&
    loadSym wL.S1.mem 3 0 8 == .load 0 16 8 && loadSym wL.S1.mem 3 8 8 == .load 0 24 8 &&
    loadSym wL.S1.mem 3 16 8 == .bin .sub .W64 (.reg .rax) (.bin .sub .W64 (.reg .rdx) (.lit 1)) && movedOk wL.S1 &&
    writesWithin wL.S1 [(0, 32, 40), (2, 0, 16), (3, 0, 24)] && wL.S1.regions == [88, 16, 16, 24]) = true := by
  decide +kernel

end

end X86.Pilot.FromIter4
