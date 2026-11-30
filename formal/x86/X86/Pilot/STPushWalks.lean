module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Push_e369d0fd
public meta import X86.Code.F.Push_e369d0fd
public meta import X86.Sym

/-!
# The walks of `Hints::push`

Region 0 is the frame: 56 bytes up to the return address's end (the call slot at 0, the pushes at 8..48). `wE`: the
pushes, the entry's header read (region 1), the call of `Hints::stream`. `wG`: the stream's capacity test (region 1
its header), to 16 or `grow_one`. `wS`: the store (region 2 the slot), the length, the return.
-/

namespace X86.Pilot.STPushWalks

open X86 X86.Sym X86.Code.F.Push_e369d0fd

@[expose] public section

def SE : SState := init [56, 24] [(.rsp, .ptr 0 48), (.rcx, .ptr 1 0)]
def SG : SState := init [56, 24] [(.rsp, .ptr 0 8), (.rax, .ptr 1 0)]
/-- The slot of the element pushed: `ptr + 8 (3 len)`. -/
def slotS : Sym :=
  .bin .add .W64 (.load 1 8 8)
    (.bin .mul .W64 (.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .r13) (.lit 2))) (.lit 8))
def SS : SState := (init [56, 24, 24] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]).withAlias slotS 2 0

sym_walk wE := run code jumps [] 0 SE
sym_walk wG := run code jumps [16] 10 SG
sym_walk wS := run code jumps [] 16 SS

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def pushes : List (Reg64 × Nat) := [(.rbx, 8), (.r12, 16), (.r13, 24), (.r14, 32), (.r15, 40)]

theorem wE_ok : (pushes.all (fun p => loadSym wE.S0.mem 0 p.2 8 == .reg p.1) && loadSym wE.S0.mem 0 0 8 == .retAddr &&
    wE.S0.reg .rsp == some (.ptr 0 0) && wE.S0.reg .r14 == some (.load 1 0 8) &&
    wE.S0.reg .r15 == some (.load 1 8 8) && wE.S0.reg .r12 == some (.load 1 16 8) &&
    keeps wE.S0 [.rdi, .rsi, .rdx, .rbp] && writesWithin wE.S0 [(0, 0, 48)] && wE.S0.regions == [56, 24]) = true := by
  decide +kernel

theorem wG_ok : (wG.S0.reg .rbx == some (.ptr 1 0) && wG.S0.reg .r13 == some (.load 1 16 8) &&
    wG.S0.reg .rsp == some (.ptr 0 8) && keeps wG.S0 [.r12, .r14, .r15, .rbp] && wG.S0.mem == [] &&
    wG.S1.reg .rbx == some (.ptr 1 0) && wG.S1.reg .r13 == some (.load 1 16 8) && wG.S1.reg .rdi == some (.ptr 1 0) &&
    wG.S1.reg .rsp == some (.ptr 0 0) && keeps wG.S1 [.r12, .r14, .r15, .rbp] && loadSym wG.S1.mem 0 0 8 == .retAddr &&
    writesWithin wG.S1 [(0, 0, 8)] && wG.S1.regions == [56, 24]) = true := by
  decide +kernel

theorem wS_ok : (popsOk wS.S0 0 pushes && wS.S0.reg .rsp == some (.ptr 0 56) &&
    loadSym wS.S0.mem 1 16 8 == .bin .add .W64 (.reg .r13) (.lit 1) && loadSym wS.S0.mem 2 0 8 == .reg .r14 &&
    loadSym wS.S0.mem 2 8 8 == .reg .r15 && loadSym wS.S0.mem 2 16 8 == .reg .r12 &&
    writesWithin wS.S0 [(1, 16, 24), (2, 0, 24)] && wS.S0.regions == [56, 24, 24]) = true := by
  decide +kernel

end

end X86.Pilot.STPushWalks
