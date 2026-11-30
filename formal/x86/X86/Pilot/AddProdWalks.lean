module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Add_product_c8be44e2
public meta import X86.Code.F.Add_product_c8be44e2
public meta import X86.Sym

/-!
# The walks of `constraints::Form::add_product`

Region 0 is the frame: 88 bytes from `grow_one`'s return slot up to the return address's end. The entry (`wA`: the
groups empty, to the push's test at 29, or the scan's head at 22, the groups' header region 1); one comparison (`wT`,
group `j`'s key region 1: the match to 52, the next head, or the scan done); the push's capacity test (`wP`: the
store's point 39, or the call to `grow_one`, the header region 1); back from `grow_one` (`wR`); the store (`wS`, the
new slot region 1, the header region 2: to 52, or a trap on the length's overflow); the tail (`wJ`: the jump to
`add_term`).
-/

namespace X86.Pilot.AddProdWalks

open X86 X86.Sym X86.Code.F.Add_product_c8be44e2

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def SA : SState := (init [88, 24] [(.rsp, .ptr 0 80)]).withAlias (.reg .rdi) 1 (-24)
def ST : SState := (init [88, 8] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .rax) (.reg .rdx)) 1 0
def SP : SState := (init [88, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .r13) 1 (-24)
def SS : SState := ((init [88, 32, 24] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .rax) (.reg .rbp)) 1
    0).withAlias (.reg .r13) 2 (-24)
def SJ : SState := init [88] [(.rsp, .ptr 0 8)]

sym_walk wA := run code jumps [22, 29, 39, 52] 0 SA
sym_walk wT := run code jumps [22, 29, 39, 52] 22 ST
sym_walk wP := run code jumps [22, 29, 39, 52] 29 SP
sym_walk wR := run code jumps [22, 29, 39, 52] 36 SP
sym_walk wS := run code jumps [22, 29, 39, 52] 39 SS
sym_walk wJ := run code jumps [22, 29, 39, 52] 52 SJ

def mnS : Sym := .ite (.cmp .ult .W64 (.reg .rsi) (.reg .rdx)) (.reg .rsi) (.reg .rdx)
def mxS : Sym := .ite (.and (.not (.cmp .ult .W64 (.reg .r12) (.reg .r14))) (.not (.cmp .eq .W64 (.reg .r12)
  (.reg .r14)))) (.reg .r12) (.reg .r14)
def lenS : Sym := .load 1 16 8
def pops : List (Reg64 × Nat) := [(.rbx, 32), (.r12, 40), (.r13, 48), (.r14, 56), (.r15, 64), (.rbp, 72)]
def all13 : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r12, .r13, .r14, .r15]

/-- What both entry leaves share. -/
def okA (S : SState) : Bool :=
  keeps S [.rcx, .r8] && S.reg .rax == some (.load 1 8 8) && S.reg .rbx == some lenS &&
    S.reg .rbp == some (.bin .shl .W64 lenS (.lit 5)) && S.reg .rsp == some (.ptr 0 8) &&
    S.reg .r12 == some (.reg .rsi) && S.reg .r13 == some (.reg .rdi) && S.reg .r14 == some (.reg .rdx) &&
    S.reg .r15 == some mnS &&
    loadSym S.mem 0 32 8 == .reg .rbx && loadSym S.mem 0 40 8 == .reg .r12 &&
    loadSym S.mem 0 48 8 == .reg .r13 && loadSym S.mem 0 56 8 == .reg .r14 &&
    loadSym S.mem 0 64 8 == .reg .r15 && loadSym S.mem 0 72 8 == .reg .rbp &&
    loadSym S.mem 0 80 8 == .load 0 80 8 && writesWithin S [(0, 32, 80)] && S.regions == [88, 24]

theorem wA_ok : (okA wA.S0 && okA wA.S1 && wA.S1.reg .rdx == some (.lit 0) && wA.S1.reg .rsi == some (.lit 0)) =
    true := by
  decide +kernel

theorem wT_ok : (keeps wT.S0 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r12, .r13, .r14, .r15] &&
    wT.S0.reg .rbx == some (.reg .rsi) && wT.S0.reg .rsp == some (.ptr 0 8) && wT.S0.mem == [] &&
    wT.S0.regions == [88, 8] && keeps wT.S1 [.rax, .rbx, .rcx, .rbp, .r8, .r12, .r13, .r14, .r15] &&
    wT.S1.reg .rdx == some (.bin .add .W64 (.lit 32) (.reg .rdx)) &&
    wT.S1.reg .rsi == some (.bin .add .W64 (.reg .rsi) (.lit 1)) && wT.S1.reg .rsp == some (.ptr 0 8) &&
    wT.S1.mem == [] && wT.S1.regions == [88, 8]) = true := by
  decide +kernel

theorem wP_ok : (keeps wP.S0 all13 && wP.S0.reg .rsp == some (.ptr 0 8) && wP.S0.mem == [] &&
    wP.S0.regions == [88, 24] && csOk wP.S1 && keeps wP.S1 [.rax, .rcx, .r8] &&
    wP.S1.reg .rdi == some (.bin .add .W64 (.reg .r13) (.lit 24)) && wP.S1.reg .rsp == some (.ptr 0 0) &&
    loadSym wP.S1.mem 0 0 8 == .retAddr && loadSym wP.S1.mem 0 16 8 == .reg .rcx &&
    loadSym wP.S1.mem 0 24 8 == .reg .r8 && writesWithin wP.S1 [(0, 0, 8), (0, 16, 32)] &&
    wP.S1.regions == [88, 24]) = true := by
  decide +kernel

theorem wR_ok : (keeps wR.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] && wR.S0.reg .rax == some (.load 1 8 8) &&
    wR.S0.reg .rcx == some (.load 0 16 8) && wR.S0.reg .r8 == some (.load 0 24 8) &&
    wR.S0.reg .rsp == some (.ptr 0 8) && wR.S0.mem == [] && wR.S0.regions == [88, 24]) = true := by
  decide +kernel

theorem wS_ok : (keeps wS.S0 [.rax, .rbx, .rcx, .r8, .r12, .r13, .r14, .r15] && wS.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym wS.S0.mem 2 16 8 == .bin .add .W64 (.reg .rbx) (.lit 1) && loadSym wS.S0.mem 1 24 8 == .lit 0 &&
    loadSym wS.S0.mem 1 16 8 == .lit 8 && loadSym wS.S0.mem 1 8 8 == .lit 0 &&
    loadSym wS.S0.mem 1 0 8 == .reg .r15 && writesWithin wS.S0 [(1, 0, 32), (2, 16, 24)] &&
    wS.S0.regions == [88, 32, 24]) = true := by
  decide +kernel

theorem wJ_ok : (wJ.S0.reg .rcx == some (.reg .r8) && wJ.S0.reg .rdx == some (.reg .rcx) &&
    wJ.S0.reg .rsi == some mxS &&
    wJ.S0.reg .rdi == some (.bin .add .W64 (.lit 8) (.bin .add .W64 (.reg .rax) (.bin .shl .W64 (.reg .rbx) (.lit 5))))
    && wJ.S0.reg .rsp == some (.ptr 0 80) && popsOk wJ.S0 0 pops && wJ.S0.mem == [] &&
    wJ.S0.regions == [88]) = true := by
  decide +kernel

end

end X86.Pilot.AddProdWalks
