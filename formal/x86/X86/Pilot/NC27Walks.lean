module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.New_call_5cc2dc65
public meta import X86.Code.F.New_call_5cc2dc65
public meta import X86.Sym

/-!
# The walks of `New_call_27`, the pool task of `transform`

Cut at the loop's head (32). Region 0 is the stack: 136 bytes from `transform_block`'s return address up to the end
of the task's, RSP at its offset in each walk; region 1 the closure at the entry, the task's `(block, out)` element at
the head (R13 its last word); region 2 `num_ntts`, region 3 `split` at the head.
-/

namespace X86.Pilot.NC27Walks

open X86.Sym X86.Code.F.New_call_5cc2dc65

@[expose] public section

def cuts : List Nat := [32]

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def SE : SState := init [136, 64] [(.rsp, .ptr 0 128), (.rdi, .ptr 1 0)]
def SH : SState := (((init [136, 32, 8, 8] [(.rsp, .ptr 0 40)]).withAlias (.reg .r13) 1 24).withAlias (.load 0 56 8)
    2 0).withAlias (.load 0 48 8) 3 0
def SB : SState := init [136] [(.rsp, .ptr 0 8)]

sym_walk wE := run code jumps cuts 0 SE
sym_walk wH := run code jumps cuts 32 SH
sym_walk wB := run code jumps cuts 52 SB

def pops : List (Reg64 × Nat) := [(.rbx, 80), (.r12, 88), (.r13, 96), (.r14, 104), (.r15, 112), (.rbp, 120)]

/-- The chunk's elements, `min(width, rem)`. -/
def minS : Sym := .ite (.cmp .ult .W64 (.reg .r15) (.reg .r12)) (.reg .r15) (.reg .r12)

theorem wE_ok : (csOk wE.S0 && wE.S0.reg .rsp == some (.ptr 0 136) && writesWithin wE.S0 [(0, 72, 128)] &&
    wE.S0.regions == [136, 64] && wE.S1.reg .rax == some (.reg .rsi) &&
    wE.S1.reg .rbp == some (.bin .shl .W64 (.load 1 48 8) (.lit 5)) && wE.S1.reg .rsp == some (.ptr 0 40) &&
    wE.S1.reg .r12 == some (.bin .sub .W64 (.load 1 56 8) (.bin .mul .W64 (.load 1 48 8) (.reg .rsi))) &&
    wE.S1.reg .r13 == some (.bin .add .W64 (.lit 24) (.bin .add .W64 (.bin .shl .W64 (.bin .mul .W64
      (.load 1 48 8) (.reg .rsi)) (.lit 5)) (.load 1 40 8))) && wE.S1.reg .r14 == some (.load 1 32 8) &&
    wE.S1.reg .r15 == some (.load 1 48 8) && loadSym wE.S1.mem 0 40 8 == .load 1 24 8 &&
    loadSym wE.S1.mem 0 48 8 == .load 1 16 8 && loadSym wE.S1.mem 0 56 8 == .load 1 8 8 &&
    loadSym wE.S1.mem 0 64 8 == .load 1 0 8 && loadSym wE.S1.mem 0 72 8 == .reg .rdx &&
    loadSym wE.S1.mem 0 80 8 == .reg .rbx && loadSym wE.S1.mem 0 88 8 == .reg .r12 &&
    loadSym wE.S1.mem 0 96 8 == .reg .r13 && loadSym wE.S1.mem 0 104 8 == .reg .r14 &&
    loadSym wE.S1.mem 0 112 8 == .reg .r15 && loadSym wE.S1.mem 0 120 8 == .reg .rbp &&
    writesWithin wE.S1 [(0, 40, 128)] && wE.S1.regions == [136, 64]) = true := by
  decide +kernel

theorem wH_ok : (wH.S0.reg .rcx == some minS &&
    keeps wH.S1 [.rbp, .r12, .r13, .r14, .r15] && wH.S1.reg .rax == some (.load 0 48 8) &&
    wH.S1.reg .rbx == some (.bin .add .W64 (.reg .rax) (.lit 1)) && wH.S1.reg .rcx == some (.load 1 16 8) &&
    wH.S1.reg .rdx == some (.load 1 8 8) && wH.S1.reg .rsi == some (.load 1 0 8) &&
    wH.S1.reg .rdi == some (.load 0 64 8) && wH.S1.reg .rsp == some (.ptr 0 0) &&
    wH.S1.reg .r8 == some (.load 1 24 8) && wH.S1.reg .r9 == some (.load 2 0 8) &&
    loadSym wH.S1.mem 0 0 8 == .retAddr && loadSym wH.S1.mem 0 8 8 == .load 3 0 8 &&
    loadSym wH.S1.mem 0 16 8 == .reg .rax && loadSym wH.S1.mem 0 24 8 == .load 0 40 8 &&
    loadSym wH.S1.mem 0 32 8 == .reg .r14 && loadSym wH.S1.mem 0 40 8 == .load 0 40 8 &&
    loadSym wH.S1.mem 0 48 8 == .load 0 48 8 && loadSym wH.S1.mem 0 56 8 == .load 0 56 8 &&
    loadSym wH.S1.mem 0 64 8 == .load 0 64 8 && loadSym wH.S1.mem 0 72 8 == .load 0 72 8 &&
    writesWithin wH.S1 [(0, 0, 40)] && wH.S1.regions == [136, 32, 8, 8]) = true := by
  decide +kernel

theorem wB_ok : (keeps wB.S0 [.rbp, .r14, .r15] && wB.S0.reg .rax == some (.reg .rbx) &&
    wB.S0.reg .rsp == some (.ptr 0 40) &&
    wB.S0.reg .r12 == some (.bin .sub .W64 (.reg .r12) (.reg .r15)) &&
    wB.S0.reg .r13 == some (.bin .add .W64 (.reg .rbp) (.reg .r13)) && wB.S0.mem == [] &&
    popsOk wB.S1 0 pops && wB.S1.reg .rsp == some (.ptr 0 136) && wB.S1.mem == []) = true := by
  decide +kernel

end

end X86.Pilot.NC27Walks
