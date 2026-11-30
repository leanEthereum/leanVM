module

public import X86.Pilot.NC39Walks
public meta import X86.Code.F.New_call_08289a04
public meta import X86.Sym
public meta import X86.Pilot.NC39Walks

/-!
# `eq_sums`' fold block task: the walks of a row's head, a column's test, the slot update

`w109` (a row's head to the first column's test), `w132` (a column's test: past the last column to 79 or 109, else
to the column's turn), `w244` (back from `field::mul`: the slot updated, to the next column's test). Each leaf's
facts are decided here, where the walks' states unfold.
-/

namespace X86.Pilot.NC39CWalks

open X86.Sym X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks

@[expose] public section

def regsAre (S : SState) (l : List (Reg64 × Sym)) : Bool := l.all fun p => S.reg p.1 == some p.2
def memIs (S : SState) (r : Nat) (l : List (Nat × Sym)) : Bool := l.all fun p => loadSym S.mem r p.1 8 == p.2
def kp (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

sym_walk w109 := run code jumps cuts 109 S109
sym_walk w132 := run code jumps cuts 132 S132
sym_walk w244 := run code jumps cuts 244 S244

/-- `colP - 16`. -/
def c16S : Sym := .bin .add .W64 (.lit 18446744073709551600) (.load 2 0 8)
/-- `min(sums.len(), columns.len())`. -/
def mnS : Sym := .ite (.cmp .ult .W64 (.reg .rsi) (.load 2 8 8)) (.reg .rsi) (.load 2 8 8)
/-- `max(0, mn)`. -/
def mxS : Sym := .ite (.and (.not (.cmp .ult .W64 (.lit 0) mnS)) (.not (.cmp .eq .W64 (.lit 0) mnS))) (.lit 0) mnS
/-- `h << lo_bits`. -/
def z0S : Sym := .bin .shl .W64 (.reg .rdi) (.un (.zext .W8) .W32 (.load 1 0 1))

theorem w109_0 : (kp w109.S0 [.rsi, .r8, .r14] &&
    regsAre w109.S0 (ptrs ++ [(.rax, c16S), (.rbx, .lit 0), (.rdx, mxS), (.rdi, .bin .add .W64 (.reg .rdi) (.lit 1)),
      (.rbp, .reg .rdi), (.r9, z0S), (.r10, mnS), (.r11, c16S)]) &&
    memIs w109.S0 0 [(216, .bin .mul .W64 z0S (.lit 8))] && writesWithin w109.S0 [(0, 216, 224)] &&
    w109.S0.regions == [336, 1, 16]) = true := by decide +kernel

/-- The registers a column's test leaves as they were. -/
def kp132 : List Reg64 := [.rax, .rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14]

theorem w132_0 : (kp w132.S0 kp132 && regsAre w132.S0 ptrs && w132.S0.mem == [] &&
    w132.S0.regions == [336]) = true := by decide +kernel

theorem w132_1 : (kp w132.S1 kp132 && regsAre w132.S1 ptrs && w132.S1.mem == [] &&
    w132.S1.regions == [336]) = true := by decide +kernel

/-- `max(t + 1, nz)`. -/
def mx2S : Sym := .ite (.and (.not (.cmp .ult .W64 (.reg .rbx) (.load 0 232 8)))
  (.not (.cmp .eq .W64 (.reg .rbx) (.load 0 232 8)))) (.reg .rbx) (.load 0 232 8)

theorem w244_0 : (kp w244.S0 [.rbx, .rbp, .r14, .r15] &&
    regsAre w244.S0 (ptrs ++ [(.rax, .bin .add .W64 (.load 0 224 8) (.bin .shl .W64 (.reg .rbx) (.lit 4))),
      (.rdx, mx2S), (.rsi, .load 0 24 8), (.rdi, .bin .add .W64 (.reg .rbp) (.lit 1)), (.r8, .load 0 184 8),
      (.r9, .load 0 240 8), (.r10, .load 0 232 8), (.r11, .load 0 224 8)]) &&
    memIs w244.S0 1 [(0, .bin .xor .W64 (.load 1 0 8) (.reg .rax)), (8, .bin .xor .W64 (.load 1 8 8) (.reg .rdx))] &&
    writesWithin w244.S0 [(1, 0, 16)] && w244.S0.regions == [336, 16]) = true := by decide +kernel

end

end X86.Pilot.NC39CWalks
