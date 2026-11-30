module

public import X86.Pilot.NC39Walks
public meta import X86.Pilot.NC39Walks
public meta import X86.Code.F.New_call_08289a04
public meta import X86.Sym

/-!
# `eq_sums`' fold block task: the block's first walks

The entry (`w0`), the block head to `malloc` (`w22`), back from it to `memset` (`w40`), the vector zeroed to
`block` (`w60`), with their leaves' facts.
-/

namespace X86.Pilot.NC39A

open X86.Sym X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks

@[expose] public section

def regsAre (S : SState) (l : List (Reg64 × Sym)) : Bool := l.all fun p => S.reg p.1 == some p.2
def memIs (S : SState) (r : Nat) (l : List (Nat × Sym)) : Bool := l.all fun p => loadSym S.mem r p.1 8 == p.2
def kp (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

sym_walk w0 := run code jumps cuts 0 S0
/-- The block head's cuts: also at 51, where the empty vector's path joins `malloc`'s, so the walk reaches one
call. -/
def cutsA : List Nat := cuts ++ [51]

sym_walk w22 := run code jumps cutsA 22 S22
sym_walk w51 := run code jumps cuts 51 (SB [])
sym_walk w40 := run code jumps cuts 40 S40
sym_walk w60 := run code jumps cuts 60 S60

/-- The pushes' slots. -/
def pushL : List (Reg64 × Nat) := [(.rbx, 280), (.r12, 288), (.r13, 296), (.r14, 304), (.r15, 312), (.rbp, 320)]

theorem w0_0 : (w0.S0.reg .rsp == some (.ptr 0 336) && csOk w0.S0 &&
    writesWithin w0.S0 [(0, 280, 328)] && w0.S0.regions == [336, 40]) = true := by decide +kernel

theorem w0_1 : (regsAre w0.S1 [(.rcx, .lit 9223372036854775801), (.rsi, .load 1 0 8), (.r14, .reg .rsi),
      (.r15, .load 1 32 8)] && regsAre w0.S1 ptrs && kp w0.S1 [.rdx] &&
    memIs w0.S1 0 [(40, .load 1 24 8), (136, .load 1 16 8), (144, .load 1 8 8)] &&
    pushL.all (fun p => loadSym w0.S1.mem 0 p.2 8 == .reg p.1) &&
    writesWithin w0.S1 [(0, 40, 48), (0, 136, 152), (0, 280, 328)] && w0.S1.regions == [336, 40]) = true := by
  decide +kernel

/-- `16 n`, the vector's bytes. -/
def n16S : Sym := .bin .shl .W64 (.load 1 8 8) (.lit 4)

theorem w22_1 : (regsAre w22.S1 ptrs && kp w22.S1 [.rdx, .rsi, .r14, .r15] && regsAre w22.S1 [(.rdi, .load 1 8 8)] &&
    memIs w22.S1 0 [(16, .lit 8), (24, .load 1 8 8), (32, .lit 0), (128, .reg .rsi)] &&
    writesWithin w22.S1 [(0, 16, 40), (0, 128, 136)] && w22.S1.regions == [336, 16]) = true := by decide +kernel

theorem w22_2 : (regsAre w22.S2 [(.rbx, .reg .rdx), (.rdi, n16S), (.rbp, n16S), (.rsp, .ptr 0 8),
      (.r12, .ptr 0 264), (.r13, .ptr 0 80)] && kp w22.S2 [.r14, .r15] &&
    memIs w22.S2 0 [(24, .load 1 8 8), (128, .reg .rsi)] && writesWithin w22.S2 [(0, 8, 32), (0, 128, 136)] &&
    w22.S2.regions == [336, 16]) = true := by decide +kernel

theorem w51_0 : (regsAre w51.S0 ptrs && kp w51.S0 [.rdx, .rsi, .rdi, .r14, .r15] &&
    memIs w51.S0 0 [(104, .reg .r15), (120, .reg .rdx)] && writesWithin w51.S0 [(0, 104, 128)] &&
    w51.S0.regions == [336]) = true := by decide +kernel

theorem w40_2 : (regsAre w40.S2 [(.rdx, .reg .rbp), (.rsi, .lit 0), (.rdi, .reg .rax), (.rsp, .ptr 0 8),
      (.r12, .ptr 0 264), (.r13, .ptr 0 80)] && kp w40.S2 [.rbx, .r14, .r15, .rbp] &&
    memIs w40.S2 0 [(16, .reg .rax), (32, .load 0 24 8), (104, .reg .r15), (120, .reg .rbx)] &&
    writesWithin w40.S2 [(0, 8, 24), (0, 32, 40), (0, 104, 128)] && w40.S2.regions == [336]) = true := by decide +kernel

theorem w60_0 : (regsAre w60.S0 [(.rdx, .load 2 0 8), (.rsi, .load 1 0 8), (.rdi, .reg .r14), (.rsp, .ptr 0 8),
      (.r12, .ptr 0 264), (.r13, .ptr 0 80)] && kp w60.S0 [.rbx, .r14, .r15, .rbp] &&
    memIs w60.S0 0 [(112, .reg .r14)] && writesWithin w60.S0 [(0, 8, 16), (0, 112, 120)] &&
    w60.S0.regions == [336, 8, 8]) = true := by decide +kernel

end

end X86.Pilot.NC39A
