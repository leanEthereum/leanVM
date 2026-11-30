module

public import X86.Pilot.NC39Walks
public meta import X86.Code.F.New_call_08289a04
public meta import X86.Pilot.NC39Walks
public meta import X86.Sym

/-!
# `eq_sums`' fold block task: a column's turn, the walk

`w135` from slot `t`'s turn (135): the column ending at or before `z0`, back to the test (132); none of `lo`'s terms
(`cnt = 0`), the zero row reduced (the executor folds it), `hi[h]`'s bounds check, the call of `field::mul`; else the
first term's head (160). Its leaves in order: 132, the bounds check's `ud2`, the call, 160.
-/

namespace X86.Pilot.NC39DWalks

open X86.Sym X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks

@[expose] public section

sym_walk w135 := run code jumps cuts 135 S135

def kps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)
def regsAre (S : SState) (l : List (Reg64 × Sym)) : Bool := l.all fun p => S.reg p.1 == some p.2
def memIs (S : SState) (r : Nat) (l : List (Nat × Sym)) : Bool := l.all fun p => loadSym S.mem r p.1 8 == p.2

/-- The column's length past `z0`, and `cnt`: `min(lo.len(), len - z0)`. -/
def dS : Sym := .bin .sub .W64 (.load 1 8 8) (.reg .r9)
def cntS : Sym := .ite (.cmp .ult .W64 (.load 2 16 8) dS) (.load 2 16 8) dS

/-- The slots saved for the call. -/
def svL : List (Nat × Sym) := [(224, .reg .r11), (232, .reg .r10), (240, .reg .r9), (248, .reg .rbp)]

theorem w135_0 : (kps w135.S0 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] && regsAre w135.S0 ptrs &&
    regsAre w135.S0 [(.rbx, .bin .add .W64 (.reg .rbx) (.lit 1)), (.rax, .bin .add .W64 (.lit 16) (.reg .rax))] &&
    w135.S0.mem == [] && w135.S0.regions == [336, 16, 24, 24, 16]) = true := by decide +kernel

theorem w135_2 : (kps w135.S2 [.rbp] && regsAre w135.S2 [(.r12, .ptr 0 264), (.r13, .ptr 0 80), (.rsp, .ptr 0 8)] &&
    regsAre w135.S2 [(.rbx, .bin .add .W64 (.reg .rbx) (.lit 1)), (.rdx, .lit 0), (.rcx, .lit 0),
      (.rdi, .load 4 0 8), (.rsi, .load 4 8 8), (.r14, .load 0 176 8),
      (.r15, .bin .add .W64 (.load 0 16 8) (.bin .shl .W64 (.reg .rbx) (.lit 4)))] &&
    memIs w135.S2 0 svL && loadSym w135.S2.mem 0 8 8 == .retAddr &&
    writesWithin w135.S2 [(0, 8, 16), (0, 48, 88), (0, 224, 272)] &&
    w135.S2.regions == [336, 16, 24, 24, 16]) = true := by decide +kernel

theorem w135_3 : (regsAre w135.S3 ptrs && regsAre w135.S3 [(.rbx, .bin .add .W64 (.reg .rbx) (.lit 1)),
      (.rax, .lit 0), (.rdx, .lit 0), (.r8, .lit 0), (.r9, .lit 0), (.r10, .lit 0), (.rcx, cntS),
      (.rdi, .bin .add .W64 (.load 0 216 8) (.load 1 0 8)), (.r15, .reg .rbx)] &&
    memIs w135.S3 0 (svL ++ [(256, .load 2 8 8)]) && writesWithin w135.S3 [(0, 224, 264)] &&
    w135.S3.regions == [336, 16, 24, 24, 16]) = true := by decide +kernel

end

end X86.Pilot.NC39DWalks
