module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Hints_digit_hints_05ea7afd
public meta import X86.Code.F.Hints_digit_hints_05ea7afd
public meta import X86.Sym

/-!
# The walks of `hints::digit_hints`

Region 0 is the frame: 104 bytes up to the return address's end (the call slot at 0, the vector's header at 8, `out`
at 32, `size` at 40, the pushes at 48..96). `wE`: the entry, to the groups' head (18); `wO`: a group's length and
end, to the digits' head (26); `wI`: one digit (region 1 its byte), to the head or the call to `g_pow`; `wG`: the
capacity's test, to the store (38) or `grow_one`; `wR`: back from it; `wS`: the store (region 1 the slot, region 2
`out`), to the groups' head or the header moved to `out` and the return.
-/

namespace X86.Pilot.DigHWalks

open X86 X86.Sym X86.Code.F.Hints_digit_hints_05ea7afd

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- A group's length: `min(len, size)`. -/
def glS : Sym := .ite (.cmp .ult .W64 (.reg .r15) (.load 0 40 8)) (.reg .r15) (.load 0 40 8)
/-- The digit read: `-1(%rax,%rcx)`. -/
def dgS : Sym := .bin .add .W64 (.reg .rax) (.reg .rcx)
/-- The slot of the element pushed: `ptr + 16 len`. -/
def slotS : Sym := .bin .add .W64 (.reg .r12) (.bin .shl .W64 (.reg .rbx) (.lit 4))

def SE : SState := init [104] [(.rsp, .ptr 0 96)]
def SL : SState := init [104] [(.rsp, .ptr 0 8)]
def SI : SState := (init [104, 1] [(.rsp, .ptr 0 8)]).withAlias dgS 1 1
def SS : SState := ((init [104, 16, 24] [(.rsp, .ptr 0 8)]).withAlias slotS 1 0).withAlias (.load 0 32 8) 2 0

sym_walk wE := run code jumps [18] 0 SE
sym_walk wO := run code jumps [26] 18 SL
sym_walk wI := run code jumps [26] 26 SI
sym_walk wG := run code jumps [38] 32 SL
sym_walk wR := run code jumps [38] 37 SL
sym_walk wS := run code jumps [18] 38 SS

def pushes : List (Reg64 × Nat) := [(.rbx, 48), (.r12, 56), (.r13, 64), (.r14, 72), (.r15, 80), (.rbp, 88)]

theorem wE_ok : (wE.S0.reg .rbx == some (.lit 0) && wE.S0.reg .rsp == some (.ptr 0 8) &&
    wE.S0.reg .r12 == some (.lit 8) && wE.S0.reg .r13 == some (.reg .rsi) && wE.S0.reg .r15 == some (.reg .rdx) &&
    loadSym wE.S0.mem 0 24 8 == .lit 0 && loadSym wE.S0.mem 0 16 8 == .lit 8 && loadSym wE.S0.mem 0 8 8 == .lit 0 &&
    loadSym wE.S0.mem 0 32 8 == .reg .rdi && loadSym wE.S0.mem 0 40 8 == .reg .rcx &&
    pushes.all (fun p => loadSym wE.S0.mem 0 p.2 8 == .reg p.1) &&
    writesWithin wE.S0 [(0, 8, 96)] && wE.S0.regions == [104]) = true := by
  decide +kernel

theorem wO_ok : (keeps wO.S0 [.rbx, .r12, .r15] && wO.S0.reg .rax == some (.reg .r13) &&
    wO.S0.reg .rcx == some glS && wO.S0.reg .rdi == some (.lit 0) && wO.S0.reg .rsp == some (.ptr 0 8) &&
    wO.S0.reg .r13 == some (.bin .add .W64 glS (.reg .r13)) && wO.S0.reg .r14 == some glS &&
    wO.S0.mem == []) = true := by
  decide +kernel

/-- A digit's step. -/
def iOk (S : SState) : Bool :=
  keeps S [.rax, .rbx, .r12, .r13, .r14, .r15] && S.reg .rcx == some (.bin .sub .W64 (.reg .rcx) (.lit 1)) &&
    S.reg .rdi == some (.bin .add .W64 (.un (.zext .W8) .W32 (.load 1 0 1)) (.bin .mul .W64 (.reg .rdi) (.lit 4)))

theorem wI_ok : (iOk wI.S0 && wI.S0.reg .rsp == some (.ptr 0 8) && wI.S0.mem == [] &&
    iOk wI.S1 && wI.S1.reg .rsp == some (.ptr 0 0) && loadSym wI.S1.mem 0 0 8 == .retAddr &&
    writesWithin wI.S1 [(0, 0, 8)] && wI.S1.regions == [104, 1]) = true := by
  decide +kernel

theorem wG_ok : (keeps wG.S0 [.rbx, .r12, .r13, .r14, .r15] && wG.S0.reg .rbp == some (.reg .rax) &&
    wG.S0.reg .rsp == some (.ptr 0 8) && wG.S0.mem == [] &&
    keeps wG.S1 [.rbx, .r12, .r13, .r14, .r15] && wG.S1.reg .rdi == some (.ptr 0 8) &&
    wG.S1.reg .rbp == some (.reg .rax) && wG.S1.reg .rsp == some (.ptr 0 0) && loadSym wG.S1.mem 0 0 8 == .retAddr &&
    writesWithin wG.S1 [(0, 0, 8)] && wG.S1.regions == [104]) = true := by
  decide +kernel

theorem wR_ok : (keeps wR.S0 [.rbx, .rbp, .r13, .r14, .r15] && wR.S0.reg .rsp == some (.ptr 0 8) &&
    wR.S0.reg .r12 == some (.load 0 16 8) && wR.S0.mem == []) = true := by
  decide +kernel

/-- The store's writes: the length, the element. -/
def stOk (S : SState) : Bool :=
  loadSym S.mem 0 24 8 == .bin .add .W64 (.reg .rbx) (.lit 1) && loadSym S.mem 1 0 8 == .reg .rbp &&
    loadSym S.mem 1 8 8 == .lit 0 && S.regions == [104, 16, 24]

theorem wS_ok : (stOk wS.S0 && writesWithin wS.S0 [(0, 24, 32), (1, 0, 16)] &&
    keeps wS.S0 [.r12, .r13, .r14] && wS.S0.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    wS.S0.reg .rsp == some (.ptr 0 8) && wS.S0.reg .r15 == some (.bin .sub .W64 (.reg .r15) (.reg .r14)) &&
    stOk wS.S1 && writesWithin wS.S1 [(0, 24, 32), (1, 0, 16), (2, 0, 24)] && popsOk wS.S1 0 pushes &&
    wS.S1.reg .rsp == some (.ptr 0 104) && loadSym wS.S1.mem 2 0 8 == .load 0 8 8 &&
    loadSym wS.S1.mem 2 8 8 == .load 0 16 8 && loadSym wS.S1.mem 2 16 8 == .bin .add .W64 (.reg .rbx) (.lit 1)) =
    true := by
  decide +kernel

end

end X86.Pilot.DigHWalks
