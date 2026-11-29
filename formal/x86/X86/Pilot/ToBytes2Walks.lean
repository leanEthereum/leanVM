module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.To_bytes_2
public import X86.Code.F.Spec_extend
public import X86.Code.F.Grow_one_4
public meta import X86.Code.F.To_bytes_2
public meta import X86.Sym

/-!
# Walks of `AggregateClaims::to_bytes`

Region 0 is the stack: 192 bytes from 8 below the callees' return slot up to the end of the return address (the
vector at 24, the scratch at 48 to 80, `out` at 80, `self` at 88, the key's copy at 96 to 128, pushes at 136 to 184).
The cuts: the loops' heads (29, 66), the second count (49), the tail (86), the two pushes (96, 112). The loops' walks
are the same from either head (`wL66`, `wM66`, `wE66`, `wC58`): one turn lemma serves both.
-/

namespace X86.Pilot.ToBytes2

open X86.Sym X86.Code.F.To_bytes_2

@[expose] public section

/-- `<Vec<u8> as SpecExtend<&u8, slice::Iter<u8>>>::spec_extend`. -/
def seL : Label := X86.Code.F.Spec_extend.sym
/-- `RawVec<u8>::grow_one`. -/
def goL : Label := X86.Code.F.Grow_one_4.sym

def cuts : List Nat := [29, 49, 66, 86, 96, 112, 130, 135]

def S0 : SState := ((init [192, 24] [(.rsp, .ptr 0 184)]).withAlign 0 4).withAlias (.reg .rsi) 1 0
def SF : SState := (init [192] [(.rsp, .ptr 0 16)]).withAlign 0 4
def SL : SState := ((init [192, 32] [(.r12, .ptr 0 128), (.r13, .ptr 0 24), (.r14, .ptr 0 64), (.rsp, .ptr 0 16),
  (.rbp, .ptr 0 96)]).withAlign 0 4).withAlias (.reg .r15) 1 0
def SM : SState := (init [192] [(.r12, .ptr 0 128), (.r13, .ptr 0 24), (.r14, .ptr 0 64), (.rsp, .ptr 0 16),
  (.rbp, .ptr 0 96)]).withAlign 0 4
def S49 : SState := ((init [192, 48] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.load 0 88 8) 1 0
def S86 : SState := ((init [192, 81] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.load 0 88 8) 1 0
def S96 : SState := ((init [192, 1] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.load 0 32 8) (.reg .rbx)) 1 0
def S106 : SState := ((init [192, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r14) 1 0
def S112 : SState := (((init [192, 1, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.load 0 32 8) (.reg .rbx)) 1 0).withAlias (.reg .r14) 2 0

sym_walk w0 := run code jumps cuts 0 S0
sym_walk wC21 := run code jumps cuts 21 SF
sym_walk wL29 := run code jumps cuts 29 SL
sym_walk wM42 := run code jumps cuts 42 SM
sym_walk wE47 := run code jumps cuts 47 SM
sym_walk w49 := run code jumps cuts 49 S49
sym_walk w86 := run code jumps cuts 86 S86
sym_walk w96 := run code jumps cuts 96 S96
sym_walk w106 := run code jumps cuts 106 S106
sym_walk w112 := run code jumps cuts 112 S112
sym_walk w134 := run code jumps cuts 134 SF
sym_walk w138 := run code jumps cuts 138 SF
sym_walk w130 := run code jumps cuts 130 SF
sym_walk w135 := run code jumps cuts 135 SF

/-- The count is zero. -/
def zC : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0)
/-- The cursor is not the end. -/
def eC : SBool := (SBool.cmp .eq .W64 (.reg .r15) (.reg .rbx)).not
/-- The vector is full. -/
def fC : SBool := .cmp .eq .W64 (.load 0 40 8) (.load 0 24 8)
/-- The DA tag is not `1`. -/
def tC : SBool := (SBool.cmp .eq .W8 (.load 1 48 1) (.lit 1)).not

/-! The second loop's walks are the first's. -/

theorem wC21' : run code jumps cuts 21 SF =
    some [⟨[(zC, true)], wC21.S0, .at 49⟩, ⟨[(zC, false)], wC21.S1, .at 29⟩] :=
  wC21
theorem wC58 : run code jumps cuts 58 SF =
    some [⟨[(zC, true)], wC21.S0, .at 86⟩, ⟨[(zC, false)], wC21.S1, .at 66⟩] := by
  decide +kernel
theorem wL66 : run code jumps cuts 66 SL = some [⟨[], wL29.S0, .call seL 79⟩] := by decide +kernel
theorem wM79 : run code jumps cuts 79 SM = some [⟨[], wM42.S0, .call seL 84⟩] := by decide +kernel
theorem wE47' : run code jumps cuts 47 SM =
    some [⟨[(eC, true)], wE47.S0, .at 29⟩, ⟨[(eC, false)], wE47.S0, .at 49⟩] :=
  wE47
theorem wE84 : run code jumps cuts 84 SM =
    some [⟨[(eC, true)], wE47.S0, .at 66⟩, ⟨[(eC, false)], wE47.S0, .at 86⟩] := by
  decide +kernel

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The pops of the exit. -/
def pops : List (Reg64 × Nat) := [(.rbx, 136), (.r12, 144), (.r13, 152), (.r14, 160), (.r15, 168), (.rbp, 176)]

theorem w0_ok : (w0.S0.reg .rbx == some (.load 1 16 8) && w0.S0.reg .rdx == some (.ptr 0 56) &&
    w0.S0.reg .rsi == some (.ptr 0 48) && w0.S0.reg .rdi == some (.ptr 0 24) && w0.S0.reg .rsp == some (.ptr 0 8) &&
    w0.S0.reg .r15 == some (.load 1 8 8) && loadSym w0.S0.mem 0 48 8 == .load 1 16 8 &&
    loadSym w0.S0.mem 0 24 8 == .lit 0 && loadSym w0.S0.mem 0 32 8 == .lit 1 && loadSym w0.S0.mem 0 40 8 == .lit 0 &&
    loadSym w0.S0.mem 0 80 8 == .reg .rdi && loadSym w0.S0.mem 0 88 8 == .reg .rsi &&
    loadSym w0.S0.mem 0 136 8 == .reg .rbx && loadSym w0.S0.mem 0 144 8 == .reg .r12 &&
    loadSym w0.S0.mem 0 152 8 == .reg .r13 && loadSym w0.S0.mem 0 160 8 == .reg .r14 &&
    loadSym w0.S0.mem 0 168 8 == .reg .r15 && loadSym w0.S0.mem 0 176 8 == .reg .rbp &&
    loadSym w0.S0.mem 0 184 8 == .load 0 184 8 &&
    writesWithin w0.S0 [(0, 8, 16), (0, 24, 56), (0, 80, 96), (0, 136, 184)] && w0.S0.regions == [192, 24]) = true := by
  decide +kernel

theorem wC_ok : (wC21.S0.reg .rsp == some (.ptr 0 16) && keeps wC21.S0 [.rbx] && wC21.S0.mem == [] &&
    wC21.S0.regions == [192] && keeps wC21.S1 [.r15] &&
    wC21.S1.reg .rbx == some (.bin .add .W64 (.reg .r15) (.bin .shl .W64 (.reg .rbx) (.lit 6))) &&
    wC21.S1.reg .r12 == some (.ptr 0 128) && wC21.S1.reg .r13 == some (.ptr 0 24) &&
    wC21.S1.reg .r14 == some (.ptr 0 64) && wC21.S1.reg .rbp == some (.ptr 0 96) &&
    wC21.S1.reg .rsp == some (.ptr 0 16) && wC21.S1.mem == [] && wC21.S1.regions == [192]) = true := by
  decide +kernel

theorem wL_ok : (keeps wL29.S0 [.rbx, .r15] && wL29.S0.reg .r12 == some (.ptr 0 128) &&
    wL29.S0.reg .r13 == some (.ptr 0 24) && wL29.S0.reg .r14 == some (.ptr 0 64) &&
    wL29.S0.reg .rbp == some (.ptr 0 96) && wL29.S0.reg .rdx == some (.ptr 0 128) &&
    wL29.S0.reg .rsi == some (.ptr 0 96) && wL29.S0.reg .rdi == some (.ptr 0 24) &&
    wL29.S0.reg .rsp == some (.ptr 0 8) && loadSym wL29.S0.mem 0 96 8 == .load 1 0 8 &&
    loadSym wL29.S0.mem 0 104 8 == .load 1 8 8 && loadSym wL29.S0.mem 0 112 8 == .load 1 16 8 &&
    loadSym wL29.S0.mem 0 120 8 == .load 1 24 8 && writesWithin wL29.S0 [(0, 8, 16), (0, 48, 80), (0, 96, 128)] &&
    wL29.S0.regions == [192, 32]) = true := by
  decide +kernel

theorem wM_ok : (keeps wM42.S0 [.rbx] && wM42.S0.reg .r12 == some (.ptr 0 128) &&
    wM42.S0.reg .r13 == some (.ptr 0 24) && wM42.S0.reg .r14 == some (.ptr 0 64) &&
    wM42.S0.reg .rbp == some (.ptr 0 96) && wM42.S0.reg .rdx == some (.bin .add .W64 (.lit 64) (.reg .r15)) &&
    wM42.S0.reg .rsi == some (.bin .add .W64 (.reg .r15) (.lit 32)) && wM42.S0.reg .rdi == some (.ptr 0 24) &&
    wM42.S0.reg .rsp == some (.ptr 0 8) && wM42.S0.reg .r15 == some (.bin .add .W64 (.lit 64) (.reg .r15)) &&
    writesWithin wM42.S0 [(0, 8, 16)] && wM42.S0.regions == [192]) = true := by
  decide +kernel

theorem wE_ok : (keeps wE47.S0 [.rbx, .r15] && wE47.S0.reg .r12 == some (.ptr 0 128) &&
    wE47.S0.reg .r13 == some (.ptr 0 24) && wE47.S0.reg .r14 == some (.ptr 0 64) &&
    wE47.S0.reg .rbp == some (.ptr 0 96) && wE47.S0.reg .rsp == some (.ptr 0 16) && wE47.S0.mem == [] &&
    wE47.S0.regions == [192]) = true := by
  decide +kernel

theorem w49_ok : (w49.S0.reg .rbx == some (.load 1 40 8) && w49.S0.reg .rdx == some (.ptr 0 56) &&
    w49.S0.reg .rsi == some (.ptr 0 48) && w49.S0.reg .rdi == some (.ptr 0 24) &&
    w49.S0.reg .rsp == some (.ptr 0 8) && w49.S0.reg .r15 == some (.load 1 32 8) &&
    loadSym w49.S0.mem 0 48 8 == .load 1 40 8 && writesWithin w49.S0 [(0, 8, 16), (0, 48, 56)] &&
    w49.S0.regions == [192, 48]) = true := by
  decide +kernel

theorem w86_ok : (w86.S0.reg .rbx == some (.load 0 40 8) && w86.S0.reg .r14 == some (.load 0 80 8) &&
    w86.S0.reg .rsp == some (.ptr 0 16) && writesWithin w86.S0 [] && w86.S0.regions == [192, 81] &&
    w86.S1.reg .rbx == some (.load 0 40 8) && w86.S1.reg .r14 == some (.load 0 80 8) &&
    w86.S1.reg .rsp == some (.ptr 0 16) && loadSym w86.S1.mem 0 48 8 == .load 1 49 8 &&
    loadSym w86.S1.mem 0 56 8 == .load 1 57 8 && loadSym w86.S1.mem 0 64 8 == .load 1 65 8 &&
    loadSym w86.S1.mem 0 72 8 == .load 1 73 8 && writesWithin w86.S1 [(0, 48, 80)] &&
    w86.S1.regions == [192, 81]) = true := by
  decide +kernel

theorem w138' : run code jumps cuts 138 SF = some [⟨[], w134.S0, .at 112⟩] := by decide +kernel

/-- At a call to `grow_one`: `self` the vector, RBX and R14 kept, the return address the only write. -/
def growOk (S : SState) : Bool :=
  keeps S [.rbx, .r14] && S.reg .rdi == some (.ptr 0 24) && S.reg .rsp == some (.ptr 0 8) &&
    writesWithin S [(0, 8, 16)] && S.regions == [192]

theorem wG130_ok : growOk w130.S0 = true := by decide +kernel
theorem wG135_ok : growOk w135.S0 = true := by decide +kernel

theorem wG_ok : (keeps w134.S0 [.rbx, .r14] && w134.S0.reg .rsp == some (.ptr 0 16) && w134.S0.mem == [] &&
    w134.S0.regions == [192] && keeps w138.S0 [.rbx, .r14] && w138.S0.reg .rsp == some (.ptr 0 16) &&
    w138.S0.mem == [] && w138.S0.regions == [192]) = true := by
  decide +kernel

theorem w96_ok : (keeps w96.S0 [.r14] && w96.S0.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    w96.S0.reg .rdx == some (.ptr 0 80) && w96.S0.reg .rsi == some (.ptr 0 48) &&
    w96.S0.reg .rdi == some (.ptr 0 24) && w96.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym w96.S0.mem 0 40 8 == .bin .add .W64 (.reg .rbx) (.lit 1) && loadSym w96.S0.mem 1 0 1 == .lit 1 &&
    writesWithin w96.S0 [(0, 8, 16), (0, 40, 48), (1, 0, 1)] && w96.S0.regions == [192, 1]) = true := by
  decide +kernel

theorem w106_ok : (w106.S0.reg .rsp == some (.ptr 0 192) && popsOk w106.S0 0 pops &&
    loadSym w106.S0.mem 1 0 8 == .load 0 24 8 && loadSym w106.S0.mem 1 8 8 == .load 0 32 8 &&
    loadSym w106.S0.mem 1 16 8 == .load 0 40 8 && writesWithin w106.S0 [(1, 0, 24)] &&
    w106.S0.regions == [192, 24]) = true := by
  decide +kernel

theorem w112_ok : (w112.S0.reg .rsp == some (.ptr 0 192) && popsOk w112.S0 0 pops &&
    loadSym w112.S0.mem 2 0 8 == .load 0 24 8 && loadSym w112.S0.mem 2 8 8 == .load 0 32 8 &&
    loadSym w112.S0.mem 2 16 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    loadSym w112.S0.mem 0 40 8 == .bin .add .W64 (.reg .rbx) (.lit 1) && loadSym w112.S0.mem 1 0 1 == .lit 0 &&
    writesWithin w112.S0 [(0, 40, 48), (1, 0, 1), (2, 0, 24)] && w112.S0.regions == [192, 1, 24]) = true := by
  decide +kernel

end

end X86.Pilot.ToBytes2
