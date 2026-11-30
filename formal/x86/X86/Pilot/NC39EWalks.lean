module

public import X86.Pilot.NC39Walks
public import X86.Pilot.F128Inv
public import X86.Pilot.ReduceMap
public meta import X86.Code.F.New_call_08289a04
public meta import X86.Sym
public meta import X86.Pilot.NC39Walks

/-!
# `eq_sums`' fold block task: the term loop's walks

Two walks, with one cut more than `NC39Walks.cuts`: at the reduction's head (196). `e160`: term `j` of the
unreduced sum, the two products of `lo[j]`'s limbs by the column word (the two-turn loop L22 unrolled), back to 160 or
on to 196; its one-turn leaves are spurious (the loop's flag is set). `e196`: `hi[h]`'s bounds check, the reduction
of both limbs (the two-turn loop L26 unrolled, its one-turn leaf spurious) and the call of `field::mul`.
-/

namespace X86.Pilot.NC39EWalks

open X86.Sym X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks
open X86.Pilot.F128Inv (redK)

@[expose] public section

def cutsE : List Nat := [22, 60, 79, 83, 109, 132, 135, 160, 196, 254]

/-- The reduction's head: `hi` (1), `hi[h]` (2). -/
def S196 : SState := ((SB [24, 16]).withAlias (.load 0 176 8) 1 0).withAlias (hiES 1 (.load 0 248 8)) 2 0

/-- A term's turn: `lo[j]` (1), the column's word (2). -/
def S160E : SState := ((SB [16, 8]).withAlias (.bin .add .W64 (.load 0 256 8) (.bin .shl .W64 (.reg .r10)
  (.lit 4))) 1 0).withAlias (.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.reg .r10) (.lit 8))) 2 0

sym_walk e160 := run code jumps cutsE 160 S160E
sym_walk e196 := run code jumps cutsE 196 S196

def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- A product of `lo[j]`'s limb at `o` by the column word, staged as the turn does. -/
def clS (o : Nat) : VSym := .un .low .W128 (.bin (.clmul 0) .W128 (.lanes4 (.load 1 o 8) (.lit 0) (.lit 0) (.lit 0))
  (.lanes4 (.load 2 0 8) (.lit 0) (.lit 0) (.lit 0)))

/-- L22's flag test. -/
def flagB : SBool :=
  (SBool.cmp .eq .W8 (.bin .and .W8 (.un .trunc .W32 (.bin .merge .W8 (.reg .rbp) (.lit 1))) (.lit 1)) (.lit 0)).not

/-- The term loop's exit test. -/
def exitC : SBool := (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .r10) (.lit 1)) (.reg .rcx)).not

theorem e160_reg : (e160.S0.reg .rax == some (.bin .xor .W64 (.reg .rax) (.vlane (clS 8) 0)) &&
    e160.S0.reg .rdx == some (.bin .xor .W64 (.reg .rdx) (.vlane (clS 0) 0)) &&
    e160.S0.reg .r8 == some (.bin .xor .W64 (.reg .r8) (.vlane (clS 8) 1)) &&
    e160.S0.reg .r9 == some (.bin .xor .W64 (.reg .r9) (.vlane (clS 0) 1)) &&
    e160.S0.reg .r10 == some (.bin .add .W64 (.reg .r10) (.lit 1)) && keeps e160.S0 [.rbx, .rcx, .rdi, .r15] &&
    e160.S0.reg .rsp == some (.ptr 0 16) && e160.S0.reg .r12 == some (.ptr 0 264) &&
    e160.S0.reg .r13 == some (.ptr 0 80)) = true := by decide +kernel

theorem e160_mem : (writesWithin e160.S0 [(0, 48, 64), (0, 80, 96), (0, 264, 280)] &&
    e160.S0.regions == [336, 16, 8]) = true := by decide +kernel

theorem e196_reg : (e196.S1.reg .rdi == some (.load 2 0 8) && e196.S1.reg .rsi == some (.load 2 8 8) &&
    e196.S1.reg .rcx == some (redK (.reg .rax) (.reg .r8)) && e196.S1.reg .rdx == some (redK (.reg .rdx) (.reg .r9)) &&
    e196.S1.reg .rbp == some (.load 0 248 8) && e196.S1.reg .r14 == some (.load 0 176 8) &&
    e196.S1.reg .r15 == some (.bin .add .W64 (.load 0 16 8) (.bin .shl .W64 (.reg .r15) (.lit 4))) &&
    keeps e196.S1 [.rbx] && e196.S1.reg .rsp == some (.ptr 0 8) && e196.S1.reg .r12 == some (.ptr 0 264) &&
    e196.S1.reg .r13 == some (.ptr 0 80)) = true := by decide +kernel

theorem e196_mem : (loadSym e196.S1.mem 0 8 8 == .retAddr &&
    writesWithin e196.S1 [(0, 8, 16), (0, 48, 96), (0, 264, 272)] && e196.S1.regions == [336, 24, 16]) = true := by
  decide +kernel

end

end X86.Pilot.NC39EWalks
