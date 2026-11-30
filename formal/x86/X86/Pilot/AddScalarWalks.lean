module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Add_scalar_364b598d
public meta import X86.Code.F.Add_scalar_364b598d
public meta import X86.Sym

/-!
# The walks of `ProverState::add_scalar`

Region 0 is the frame: 56 bytes up to the return address's end; region 1 the stream's header (24 bytes, `self + 232`,
so `self` is `.ptr 1 (-232)`); region 2 the slot written. The entry to the call to `absorb` (`wA`); the capacity test
(`wB`: the store, or the call to `grow_one`); the store and the return (`wS`).
-/

namespace X86.Pilot.AddScalarWalks

open X86 X86.Sym X86.Code.F.Add_scalar_364b598d

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def slotS : Sym := .bin .add .W64 (.load 1 8 8) (.bin .shl .W64 (.reg .r12) (.lit 4))

def SA : SState := init [56] [(.rsp, .ptr 0 48)]
def SB : SState := init [56, 24] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 (-232))]
def SS : SState := (init [56, 24, 16] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 (-232))]).withAlias slotS 2 0

sym_walk wA := run code jumps [] 0 SA
sym_walk wB := run code jumps [16] 11 SB
sym_walk wS := run code jumps [] 16 SS

def pops : List (Reg64 × Nat) := [(.rbx, 16), (.r12, 24), (.r14, 32), (.r15, 40)]

theorem wA_ok : (keeps wA.S0 [.rbp, .rdi, .rsi, .rdx, .r12, .r13] && wA.S0.reg .rbx == some (.reg .rdi) &&
    wA.S0.reg .rcx == some (.lit 1) && wA.S0.reg .r14 == some (.reg .rdx) && wA.S0.reg .r15 == some (.reg .rsi) &&
    wA.S0.reg .rsp == some (.ptr 0 0) && loadSym wA.S0.mem 0 0 8 == .retAddr &&
    loadSym wA.S0.mem 0 16 8 == .reg .rbx && loadSym wA.S0.mem 0 24 8 == .reg .r12 &&
    loadSym wA.S0.mem 0 32 8 == .reg .r14 && loadSym wA.S0.mem 0 40 8 == .reg .r15 &&
    loadSym wA.S0.mem 0 48 8 == .load 0 48 8 && writesWithin wA.S0 [(0, 0, 48)] && wA.S0.regions == [56]) = true := by
  decide +kernel

theorem wB_ok : (keeps wB.S0 [.r13, .r14, .r15, .rbp] && wB.S0.reg .rbx == some (.ptr 1 (-232)) &&
    wB.S0.reg .r12 == some (.load 1 16 8) && wB.S0.reg .rsp == some (.ptr 0 8) && wB.S0.mem == [] &&
    wB.S0.regions == [56, 24] && keeps wB.S1 [.r13, .r14, .r15, .rbp] &&
    wB.S1.reg .rbx == some (.ptr 1 (-232)) && wB.S1.reg .r12 == some (.load 1 16 8) &&
    wB.S1.reg .rdi == some (.ptr 1 0) && wB.S1.reg .rsp == some (.ptr 0 0) && loadSym wB.S1.mem 0 0 8 == .retAddr &&
    writesWithin wB.S1 [(0, 0, 8)] && wB.S1.regions == [56, 24]) = true := by
  decide +kernel

theorem wS_ok : (keeps wS.S0 [.rbp, .r13] && wS.S0.reg .rsp == some (.ptr 0 56) && popsOk wS.S0 0 pops &&
    loadSym wS.S0.mem 1 16 8 == .bin .add .W64 (.reg .r12) (.lit 1) && loadSym wS.S0.mem 2 0 8 == .reg .r15 &&
    loadSym wS.S0.mem 2 8 8 == .reg .r14 && writesWithin wS.S0 [(1, 16, 24), (2, 0, 16)] &&
    wS.S0.regions == [56, 24, 16]) = true := by
  decide +kernel

end

end X86.Pilot.AddScalarWalks
