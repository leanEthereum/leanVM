module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Transcript_replay_sumcheck_d20929a6
public meta import X86.Code.F.Transcript_replay_sumcheck_d20929a6
public meta import X86.Sym

/-!
# The walks of `transcript::replay_sumcheck`

Region 0 is the frame: 72 bytes up to the return address's end (the call slot at 0, the transcript's spill at 8, the
pushes at 16..64). `wE`: the entry, to the return (no rounds) or the loop's head (17); `wH`: the call to
`skip_scalars`; `wS`: its result tested, the return or the call to `Sponge::sample`; `wA`: the challenges' option
tested, to the head or the return (none) or to 27; `wP`: the capacity test (region 1 the vector's header), to the
store (35) or the call to `grow_one`; `wT`: the store (region 2 the slot), to the head or the return.
-/

namespace X86.Pilot.ReplayScWalks

open X86 X86.Sym X86.Code.F.Transcript_replay_sumcheck_d20929a6

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The slot of the challenge pushed: `ptr + 16 len`. -/
def slotS : Sym := .bin .add .W64 (.load 1 8 8) (.bin .shl .W64 (.reg .r12) (.lit 4))

def SE : SState := init [72] [(.rsp, .ptr 0 64)]
def SL : SState := init [72] [(.rsp, .ptr 0 8)]
def SP : SState := (init [72, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .r14) 1 0
def ST : SState := ((init [72, 24, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .r14) 1 0).withAlias slotS 2 0

sym_walk wE := run code jumps [17] 0 SE
sym_walk wH := run code jumps [17] 17 SL
sym_walk wS := run code jumps [17] 21 SL
sym_walk wA := run code jumps [17, 27] 25 SL
sym_walk wP := run code jumps [35] 27 SP
sym_walk wT := run code jumps [17] 35 ST

def pushes : List (Reg64 × Nat) := [(.rbx, 16), (.r12, 24), (.r13, 32), (.r14, 40), (.r15, 48), (.rbp, 56)]

/-- The loop's registers: the count less one, the transcript, the option, the rounds left. -/
def loopRegs : List Reg64 := [.r12, .r13, .r14, .r15]

theorem wE_ok : (wE.S0.reg .rax == some (.lit 18446744073709551615) && wE.S0.reg .rsp == some (.ptr 0 72) &&
    csOk wE.S0 && wE.S0.mem == [] &&
    pushes.all (fun p => loadSym wE.S1.mem 0 p.2 8 == .reg p.1) && loadSym wE.S1.mem 0 8 8 == .reg .rdi &&
    wE.S1.reg .rsp == some (.ptr 0 8) && wE.S1.reg .r12 == some (.bin .sub .W64 (.reg .rsi) (.lit 1)) &&
    wE.S1.reg .r13 == some (.reg .rdi) && wE.S1.reg .r14 == some (.reg .rcx) && wE.S1.reg .r15 == some (.reg .rdx) &&
    writesWithin wE.S1 [(0, 8, 64)] && wE.S1.regions == [72]) = true := by
  decide +kernel

theorem wH_ok : (wH.S0.reg .rdi == some (.reg .r13) && wH.S0.reg .rsi == some (.reg .r12) &&
    wH.S0.reg .rsp == some (.ptr 0 0) && csOk wH.S0 && loadSym wH.S0.mem 0 0 8 == .retAddr &&
    writesWithin wH.S0 [(0, 0, 8)] && wH.S0.regions == [72]) = true := by
  decide +kernel

theorem wS_ok : (popsOk wS.S0 0 pushes && wS.S0.reg .rsp == some (.ptr 0 72) && keeps wS.S0 [.rax] &&
    wS.S0.mem == [] &&
    wS.S1.reg .rdi == some (.reg .r13) && wS.S1.reg .rsp == some (.ptr 0 0) && csOk wS.S1 &&
    loadSym wS.S1.mem 0 0 8 == .retAddr && writesWithin wS.S1 [(0, 0, 8)] && wS.S1.regions == [72]) = true := by
  decide +kernel

theorem wA_ok : (wA.S0.reg .rsp == some (.ptr 0 8) && wA.S0.reg .r15 == some (.bin .sub .W64 (.reg .r15) (.lit 1)) &&
    keeps wA.S0 [.r12, .r13, .r14] && wA.S0.mem == [] &&
    wA.S1.reg .rax == some (.lit 18446744073709551615) && popsOk wA.S1 0 pushes &&
    wA.S1.reg .rsp == some (.ptr 0 72) && wA.S1.mem == [] &&
    wA.S2.reg .rsp == some (.ptr 0 8) && keeps wA.S2 [.rax, .rdx, .r12, .r13, .r14, .r15] && wA.S2.mem == []) =
    true := by
  decide +kernel

theorem wP_ok : (wP.S0.reg .rbx == some (.reg .rax) && wP.S0.reg .rbp == some (.reg .rdx) &&
    wP.S0.reg .r12 == some (.load 1 16 8) && wP.S0.reg .r13 == some (.reg .r12) &&
    wP.S0.reg .rsp == some (.ptr 0 8) && keeps wP.S0 [.r14, .r15] && wP.S0.mem == [] &&
    wP.S1.reg .rbx == some (.reg .rax) && wP.S1.reg .rbp == some (.reg .rdx) &&
    wP.S1.reg .r12 == some (.load 1 16 8) && wP.S1.reg .r13 == some (.reg .r12) &&
    wP.S1.reg .rdi == some (.reg .r14) && wP.S1.reg .rsp == some (.ptr 0 0) && keeps wP.S1 [.r14, .r15] &&
    loadSym wP.S1.mem 0 0 8 == .retAddr && writesWithin wP.S1 [(0, 0, 8)] && wP.S1.regions == [72, 24]) =
    true := by
  decide +kernel

/-- The store's writes: the length, the challenge's limbs. -/
def stOk (S : SState) : Bool :=
  loadSym S.mem 1 16 8 == .bin .add .W64 (.reg .r12) (.lit 1) && loadSym S.mem 2 0 8 == .reg .rbx &&
    loadSym S.mem 2 8 8 == .reg .rbp && writesWithin S [(1, 16, 24), (2, 0, 16)] && S.regions == [72, 24, 16]

theorem wT_ok : (stOk wT.S0 && wT.S0.reg .r12 == some (.reg .r13) && wT.S0.reg .r13 == some (.load 0 8 8) &&
    wT.S0.reg .r15 == some (.bin .sub .W64 (.reg .r15) (.lit 1)) && keeps wT.S0 [.r14] &&
    wT.S0.reg .rsp == some (.ptr 0 8) &&
    stOk wT.S1 && wT.S1.reg .rax == some (.lit 18446744073709551615) && popsOk wT.S1 0 pushes &&
    wT.S1.reg .rsp == some (.ptr 0 72)) = true := by
  decide +kernel

end

end X86.Pilot.ReplayScWalks
