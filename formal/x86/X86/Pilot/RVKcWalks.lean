module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Sym.Div
public import X86.Pilot.RVKcModel
public import X86.Code.F.Keccak_replay_keccak_72c08093
public meta import X86.Code.F.Keccak_replay_keccak_72c08093
public meta import X86.Sym
public meta import X86.Sym.Div

/-!
# The walks of `keccak::replay_keccak`

Region 0 is the frame: 88 bytes from 80 below the return address (the callees' return slot at 0, `next_scalar`'s
result at 8, the pushes at 32..80, the return address at 80). `wE`: the entry, to the shape's error, the `ud2` of a zero
depth, or the `DIV` (21); `wD` past it to `grind_check`. Then one walk from each return address (`w43`, ..., `w157`)
to the next call or return, the loop's head (76) and the tail's start (132) cuts. The registers' values the walks
compute are functions of the segments `24 / depth` (`segV`), decided against the model for every segment count.
-/

namespace X86.Pilot.RVKcWalks

open X86 X86.Sym X86.Code.F.Keccak_replay_keccak_72c08093

@[expose] public section

/-- The registers a state leaves as they were. -/
def kp (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def segS : Sym := .bin .udiv .W64 (.lit 24) (.reg .rdx)
def satS (x : Sym) : Sym := .ite (.cmp .ult .W64 x (.lit 1)) (.lit 0) (.bin .sub .W64 x (.lit 1))
def rbpS : Sym := .un .lzcnt .W64 (satS segS)
def r13S : Sym := .bin .sub .W64 (.lit 69) rbpS
def hiS : Sym := .bin .add .W64 (.lit 18446744073709551615)
  (.ite (.cmp .addC .W64 (.lit 18446744073709551615) r13S) (.lit 1) (.lit 0))
def bitsS : Sym := .bin .sub .W32 (.lit 125) (.ite (.not (.cmp .eq .W64 (.bin .and .W64 hiS hiS) (.lit 0)))
  (.un .trunc .W32 (.un .lzcnt .W64 hiS))
  (.bin .add .W32 (.lit 64) (.un .lzcnt .W64 (.bin .add .W64 (.lit 18446744073709551615) r13S))))
/-- `pack_bits + segment_bits` as the binary computes it. -/
def r1S : Sym := .bin .add .W64 (.lit 60) (.bin .sub .W64 (.reg .r12) (.reg .rbp))
/-- `25 * segments`. -/
def x25S : Sym := .bin .add .W64 (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r14) (.lit 4)))
  (.bin .mul .W64 (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r14) (.lit 4))) (.lit 4))
/-- `slot_bits()` with more than one segment, and in general. -/
def slotS1 : Sym := .bin .sub .W64 (.lit 64) (.un .lzcnt .W64 (.bin .sub .W64 x25S (.lit 1)))
def slotS : Sym := .bin .sub .W64 (.lit 64) (.un .lzcnt .W64 (satS x25S))

def SE : SState := init [88] [(.rsp, .ptr 0 80)]
def SL : SState := init [88] [(.rsp, .ptr 0 8)]
def S54 : SState := init [88] [(.rsp, .ptr 0 8), (.r13, .ptr 0 8)]
def S130 : SState := init [88] [(.rsp, .ptr 0 8), (.r15, .ptr 0 8)]

sym_walk wE := run code jumps [21] 0 SE
sym_walk wD := run code jumps [] 22 ((divState .W64 .r15 (leafState (run code jumps [21] 0 SE) 2 SE)).getD SE)
sym_walk w43 := run code jumps [76, 132] 43 SL
sym_walk w48 := run code jumps [76, 132] 48 SL
sym_walk w54 := run code jumps [76, 132] 54 S54
sym_walk w76 := run code jumps [76, 132] 76 SL
sym_walk w80 := run code jumps [76, 132] 80 SL
sym_walk w85 := run code jumps [76, 132] 85 SL
sym_walk w89 := run code jumps [76, 132] 89 SL
sym_walk w94 := run code jumps [76, 132] 94 SL
sym_walk w101 := run code jumps [76, 132] 101 SL
sym_walk w106 := run code jumps [76, 132] 106 SL
sym_walk w110 := run code jumps [76, 132] 110 SL
sym_walk w124 := run code jumps [76, 132] 124 SL
sym_walk w130 := run code jumps [76, 132] 130 S130
sym_walk w132 := run code jumps [76, 132] 132 SL
sym_walk w138 := run code jumps [76, 132] 138 SL
sym_walk w152 := run code jumps [76, 132] 152 SL
sym_walk w157 := run code jumps [76, 132] 157 SL

def pushes : List (Reg64 × Nat) := [(.rbx, 32), (.r12, 40), (.r13, 48), (.r14, 56), (.r15, 64), (.rbp, 72)]
def allCs : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- A return: the pops, RSP past the return address, memory untouched. -/
def retOk (S : SState) : Bool := popsOk S 0 pushes && S.reg .rsp == some (.ptr 0 88) && S.mem == []
/-- A call with the transcript in RDI: the return address at the frame's base, nothing else written. -/
def callOk (S : SState) : Bool :=
  S.reg .rdi == some (.reg .rbx) && S.reg .rsp == some (.ptr 0 0) && loadSym S.mem 0 0 8 == .retAddr &&
    writesWithin S [(0, 0, 8)] && S.regions == [88]
/-- A walk from a return address: the error returned, or a call with `qs` kept. -/
def errCall (w0 w1 : SState) (qs : List Reg64) : Bool :=
  retOk w0 && kp w0 [.rax] && callOk w1 && kp w1 qs

/-- The pushes' words. -/
def pushOk (S : SState) : Bool := pushes.all fun p => loadSym S.mem 0 p.2 8 == .reg p.1

theorem wE_ok : (wE.S0.reg .rax == some (.lit 15) && wE.S0.reg .rsp == some (.ptr 0 88) &&
    csOk wE.S0 && writesWithin wE.S0 [(0, 32, 80)] && wE.S0.regions == [88] &&
    wE.S2.getR (.low .rax .W64) == some (.lit 24) && wE.S2.getR (.low .rdx .W64) == some (.lit 0) &&
    wE.S2.reg .r15 == some (.reg .rdx) && (divState .W64 .r15 wE.S2).isSome) = true := by
  decide +kernel

theorem lE2 : leafState (run code jumps [21] 0 SE) 2 SE = wE.S2 := by rw [wE]; rfl

theorem wD_ok : (wD.S0.reg .rdi == some (.reg .rdi) && wD.S0.reg .rsi == some bitsS &&
    wD.S0.reg .rsp == some (.ptr 0 0) && wD.S0.reg .rbx == some (.reg .rdi) && wD.S0.reg .rbp == some rbpS &&
    wD.S0.reg .r12 == some (.reg .rcx) && wD.S0.reg .r13 == some r13S && wD.S0.reg .r14 == some segS &&
    wD.S0.reg .r15 == some (.reg .rdx) && loadSym wD.S0.mem 0 0 8 == .retAddr && pushOk wD.S0 &&
    writesWithin wD.S0 [(0, 0, 8), (0, 32, 80)] && wD.S0.regions == [88]) = true := by
  decide +kernel

theorem w43_ok : (errCall w43.S0 w43.S1 allCs && w43.S1.reg .rsi == some (.reg .r13)) = true := by decide +kernel

theorem w48_ok : (w48.S0.reg .rsp == some (.ptr 0 8) && w48.S0.reg .r12 == some r1S &&
    w48.S0.reg .r13 == some (.reg .r15) && kp w48.S0 [.rbx, .rbp, .r14, .r15] && w48.S0.mem == [] &&
    w48.S1.reg .rsi == some (.reg .rbx) && w48.S1.reg .rdi == some (.ptr 0 8) && w48.S1.reg .rsp == some (.ptr 0 0) &&
    w48.S1.reg .r13 == some (.ptr 0 8) && kp w48.S1 [.rbx, .rbp, .r12, .r14, .r15] &&
    loadSym w48.S1.mem 0 0 8 == .retAddr && writesWithin w48.S1 [(0, 0, 8)] && w48.S1.regions == [88]) = true := by
  decide +kernel

theorem w54_ok : (w54.S0.reg .rsp == some (.ptr 0 8) && w54.S0.reg .r12 == some r1S &&
    w54.S0.reg .r13 == some (.reg .r15) && kp w54.S0 [.rbx, .rbp, .r14, .r15] && w54.S0.mem == [] &&
    retOk w54.S1 && w54.S1.reg .rax == some (.load 0 16 8)) = true := by
  decide +kernel

theorem w76_ok : (callOk w76.S0 && kp w76.S0 allCs && w76.S0.reg .rsi == some (.lit 47)) = true := by decide +kernel

theorem w80_ok : (errCall w80.S0 w80.S1 allCs && w80.S1.reg .rsi == some (.lit 3)) = true := by decide +kernel

theorem w85_ok : errCall w85.S0 w85.S1 allCs = true := by decide +kernel

theorem w89_ok : (callOk w89.S0 && kp w89.S0 allCs && w89.S0.reg .rsi == some (.lit 3) &&
    w89.S0.reg .rdx == some (.reg .r12) && w89.S0.reg .rcx == some (.lit 0)) = true := by decide +kernel

theorem w94_ok : (errCall w94.S0 w94.S1 allCs && w94.S1.reg .rsi == some (.lit 4) &&
    w94.S1.reg .rdx == some (.lit 11) && w94.S1.reg .rcx == some (.lit 0)) = true := by decide +kernel

theorem w101_ok : (errCall w101.S0 w101.S1 allCs && w101.S1.reg .rsi == some (.lit 3)) = true := by decide +kernel

theorem w106_ok : errCall w106.S0 w106.S1 allCs = true := by decide +kernel

theorem w110_ok : (w110.S0.reg .rsp == some (.ptr 0 8) && w110.S0.reg .r13 == some (.bin .sub .W64 (.reg .r13)
    (.lit 1)) &&
    kp w110.S0 [.rbx, .rbp, .r12, .r14, .r15] && w110.S0.mem == [] &&
    w110.S1.reg .rsp == some (.ptr 0 8) && kp w110.S1 [.rbx, .r14] && w110.S1.mem == [] &&
    callOk w110.S2 && kp w110.S2 [.rbx, .r14] && w110.S2.reg .rsi == some (.lit 3) &&
    w110.S2.reg .rdx == some slotS1 && w110.S2.reg .rcx == some (.lit 0)) = true := by decide +kernel

theorem w124_ok : (retOk w124.S0 && kp w124.S0 [.rax] && w124.S1.reg .rsi == some (.reg .rbx) &&
    w124.S1.reg .rdi == some (.ptr 0 8) && w124.S1.reg .rsp == some (.ptr 0 0) && w124.S1.reg .r15 == some (.ptr 0 8) &&
    kp w124.S1 [.rbx, .r14] && loadSym w124.S1.mem 0 0 8 == .retAddr && writesWithin w124.S1 [(0, 0, 8)] &&
    w124.S1.regions == [88]) = true := by decide +kernel

theorem w130_ok : (retOk w130.S0 && w130.S0.reg .rax == some (.load 0 16 8) &&
    w130.S1.reg .rsp == some (.ptr 0 8) && kp w130.S1 [.rbx, .r14] && w130.S1.mem == []) = true := by decide +kernel

theorem w132_ok : (callOk w132.S0 && kp w132.S0 [.rbx, .r14] && w132.S0.reg .rsi == some (.lit 3) &&
    w132.S0.reg .rdx == some (.lit 4) && w132.S0.reg .rcx == some (.lit 0)) = true := by decide +kernel

theorem w138_ok : (errCall w138.S0 w138.S1 [.rbx, .r14] && w138.S1.reg .rsi == some (.lit 3) &&
    w138.S1.reg .rdx == some slotS && w138.S1.reg .rcx == some (.lit 0)) = true := by decide +kernel

theorem w152_ok : (errCall w152.S0 w152.S1 [.rbx] && w152.S1.reg .rsi == some (.lit 64)) = true := by decide +kernel

theorem w157_ok : (retOk w157.S0 && kp w157.S0 [.rax]) = true := by decide +kernel

end

end X86.Pilot.RVKcWalks
