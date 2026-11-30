module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.New_call_24
public meta import X86.Code.F.New_call_24
public meta import X86.Sym

/-!
# The walks of `New_call_24`, the pool task of `MerkleTree::from_leaves`

Cut at the loop's head (29). Region 0 is the stack: 88 bytes up to the return address's end, RSP at its offset in
each walk; region 1 the closure at the entry, the children's header at the head.
-/

namespace X86.Pilot.NC24Walks

open X86.Sym X86.Code.F.New_call_24

@[expose] public section

def cuts : List Nat := [29]

def SE : SState := init [88, 32] [(.rsp, .ptr 0 80), (.rdi, .ptr 1 0)]
def SH : SState := init [88, 24] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)]
def SB : SState := init [88] [(.rsp, .ptr 0 8)]

sym_walk wE := run code jumps cuts 0 SE
sym_walk wH := run code jumps cuts 29 SH
sym_walk wB := run code jumps cuts 57 SB

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def zL : Label := ".Lanon.d12256a0162cfca439d7922472b72cd2.1"
def pops : List (Reg64 × Nat) := [(.rbx, 32), (.r12, 40), (.r13, 48), (.r14, 56), (.r15, 64), (.rbp, 72)]
/-- The chunk's parents, `min(w, plen - w i)`. -/
def cntS : Sym := .ite (.cmp .ult .W64 (.reg .r12) (.reg .r13)) (.reg .r12) (.reg .r13)

theorem wE_ok : (csOk wE.S0 && wE.S0.reg .rsp == some (.ptr 0 88) && writesWithin wE.S0 [(0, 32, 80)] &&
    wE.S0.regions == [88, 32] &&
    wE.S1.reg .rbx == some (.bin .sub .W64 (.reg .rdx) (.reg .rsi)) &&
    wE.S1.reg .rdi == some (.bin .shl .W64 (.reg .rsi) (.lit 16)) &&
    wE.S1.reg .rbp == some (.bin .sub .W64 (.lit 2048) (.bin .shl .W64 (.reg .rsi) (.lit 11))) &&
    wE.S1.reg .rsp == some (.ptr 0 8) &&
    wE.S1.reg .r8 == some (.bin .add .W64 (.load 1 8 8)
      (.bin .shl .W64 (.bin .mul .W64 (.load 1 16 8) (.reg .rsi)) (.lit 5))) &&
    wE.S1.reg .r12 == some (.load 1 16 8) &&
    wE.S1.reg .r13 == some (.bin .sub .W64 (.load 1 24 8) (.bin .mul .W64 (.load 1 16 8) (.reg .rsi))) &&
    wE.S1.reg .r14 == some (.bin .shl .W64 (.reg .rsi) (.lit 11)) && wE.S1.reg .r15 == some (.load 1 0 8) &&
    loadSym wE.S1.mem 0 8 8 == .bin .shl .W64 (.load 1 16 8) (.lit 5) && loadSym wE.S1.mem 0 32 8 == .reg .rbx &&
    loadSym wE.S1.mem 0 40 8 == .reg .r12 && loadSym wE.S1.mem 0 48 8 == .reg .r13 &&
    loadSym wE.S1.mem 0 56 8 == .reg .r14 && loadSym wE.S1.mem 0 64 8 == .reg .r15 &&
    loadSym wE.S1.mem 0 72 8 == .reg .rbp && writesWithin wE.S1 [(0, 8, 16), (0, 32, 80)] &&
    wE.S1.regions == [88, 32]) = true := by
  decide +kernel

theorem wH_ok : (keeps wH.S2 [.r8, .r12] && wH.S2.reg .r15 == some (.ptr 1 0) &&
    wH.S2.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) &&
    wH.S2.reg .rcx == some (.un .trunc .W32 (.label zL)) && wH.S2.reg .rdx == some (.lit 64) &&
    wH.S2.reg .rsi == some (.bin .shl .W64 cntS (.lit 6)) &&
    wH.S2.reg .rdi == some (.bin .add .W64 (.load 1 8 8) (.reg .rdi)) &&
    wH.S2.reg .rbp == some (.bin .add .W64 (.lit 18446744073709549568) (.reg .rbp)) &&
    wH.S2.reg .rsp == some (.ptr 0 0) && wH.S2.reg .r9 == some (.bin .shl .W64 cntS (.lit 5)) &&
    wH.S2.reg .r13 == some (.bin .sub .W64 (.reg .r13) (.reg .r12)) &&
    wH.S2.reg .r14 == some (.bin .add .W64 (.lit 2048) (.reg .r14)) &&
    loadSym wH.S2.mem 0 0 8 == .retAddr && loadSym wH.S2.mem 0 8 8 == .load 0 8 8 &&
    loadSym wH.S2.mem 0 16 8 == .bin .add .W64 (.reg .r8) (.load 0 8 8) &&
    loadSym wH.S2.mem 0 24 8 == .bin .add .W64 (.reg .rdi) (.lit 65536) &&
    writesWithin wH.S2 [(0, 0, 8), (0, 16, 32)] && wH.S2.regions == [88, 24]) = true := by
  decide +kernel

theorem wB_ok : (keeps wB.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] && wB.S0.reg .rdi == some (.load 0 24 8) &&
    wB.S0.reg .r8 == some (.load 0 16 8) && wB.S0.reg .rsp == some (.ptr 0 8) && wB.S0.mem == [] &&
    popsOk wB.S1 0 pops && wB.S1.reg .rsp == some (.ptr 0 88) && wB.S1.mem == []) = true := by
  decide +kernel

end

end X86.Pilot.NC24Walks
