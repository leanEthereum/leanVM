module

public import X86.Pilot.NC39Walks
public meta import X86.Code.F.New_call_08289a04
public meta import X86.Sym
public meta import X86.Pilot.NC39Walks

/-!
# `eq_sums`' fold block task: the walks of the fold-index and store steps

Back from `block` (`w68`), a fold index's head (`w83`) and end (`w79`), the store of `out[b]` (`w254`), each leaf's
facts decided.
-/

namespace X86.Pilot.NC39BW

open X86.Sym X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks

@[expose] public section

def regsAre (S : SState) (l : List (Reg64 × Sym)) : Bool := l.all fun p => S.reg p.1 == some p.2
def memIs (S : SState) (r : Nat) (l : List (Nat × Sym)) : Bool := l.all fun p => loadSym S.mem r p.1 8 == p.2
def kp (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

theorem regs_of {S : SState} {l : List (Reg64 × Sym)} (h : regsAre S l = true) {q : Reg64} {s : Sym}
    (hq : (q, s) ∈ l) : S.reg q = some s := beq_iff_eq.mp (List.all_eq_true.mp h _ hq)

theorem mem_of {S : SState} {r : Nat} {l : List (Nat × Sym)} (h : memIs S r l = true) {o : Nat} {s : Sym}
    (hq : (o, s) ∈ l) : loadSym S.mem r o 8 = s := beq_iff_eq.mp (List.all_eq_true.mp h _ hq)

theorem kp_of {S : SState} {qs : List Reg64} (h : kp S qs = true) {q : Reg64} (hq : q ∈ qs) :
    S.reg q = some (.reg q) := beq_iff_eq.mp (List.all_eq_true.mp h _ hq)

sym_walk w68 := run code jumps cuts 68 S68
sym_walk w79 := run code jumps cuts 79 S79
sym_walk w83 := run code jumps cuts 83 S83
sym_walk w254 := run code jumps cuts 254 S254

theorem w68_0 : (regsAre w68.S0 ptrs && kp w68.S0 [.rax, .rdx] && regsAre w68.S0 [(.rsi, .load 0 24 8)] &&
    memIs w68.S0 0 [(160, .reg .rdx)] && writesWithin w68.S0 [(0, 160, 168)] &&
    w68.S0.regions == [336, 16]) = true := by decide +kernel

theorem w68_1 : (regsAre w68.S1 ptrs && kp w68.S1 [.rax] &&
    regsAre w68.S1 [(.rsi, .load 0 24 8), (.r14, .load 1 8 8)] &&
    memIs w68.S1 0 [(152, .load 1 0 8), (160, .reg .rdx), (176, .load 1 8 8)] &&
    writesWithin w68.S1 [(0, 152, 168), (0, 176, 184)] && w68.S1.regions == [336, 16]) = true := by decide +kernel

/-- Both leaves of `w79` end in `S0`. -/
theorem w79_0 : (regsAre w79.S0 ptrs && kp w79.S0 [.rsi, .r14] && regsAre w79.S0 [(.rax, .load 0 168 8)] &&
    writesWithin w79.S0 [] && w79.S0.regions == [336]) = true := by decide +kernel

/-- `rows (i + 1)`. -/
def r1S : Sym := .bin .mul .W64 (.load 1 0 8) (.bin .add .W64 (.reg .rax) (.lit 1))
/-- `min(hi.len(), rows (i + 1))`. -/
def h1S : Sym := .ite (.cmp .ult .W64 (.load 2 16 8) r1S) (.load 2 16 8) r1S
/-- `rows i`. -/
def h0S : Sym := .bin .mul .W64 (.load 1 0 8) (.reg .rax)
/-- `i + 1`. -/
def i1S : Sym := .bin .add .W64 (.reg .rax) (.lit 1)

theorem w83_0 : (regsAre w83.S0 ptrs && kp w83.S0 [.rsi, .r14] && memIs w83.S0 0 [(168, i1S)] &&
    writesWithin w83.S0 [(0, 168, 176), (0, 208, 216)] && w83.S0.regions == [336, 8, 24, 40]) = true := by
  decide +kernel

theorem w83_1 : (regsAre w83.S1 ptrs && kp w83.S1 [.rsi, .r14] &&
    regsAre w83.S1 [(.rdi, h0S), (.r8, .load 3 32 8)] &&
    memIs w83.S1 0 [(168, i1S), (184, .load 3 32 8), (192, .load 3 24 8), (200, .load 3 16 8), (208, h1S)] &&
    writesWithin w83.S1 [(0, 168, 176), (0, 184, 216)] && w83.S1.regions == [336, 8, 24, 40]) = true := by
  decide +kernel

/-- The pushes' slots. -/
def pushL : List (Reg64 × Nat) := [(.rbx, 280), (.r12, 288), (.r13, 296), (.r14, 304), (.r15, 312), (.rbp, 320)]

/-- The vector stored at `out[b]`. -/
def outW : List (Nat × Sym) := [(0, .load 0 32 8), (8, .load 0 16 8), (16, .reg .rsi)]

theorem w254_0 : (regsAre w254.S0 ptrs &&
    regsAre w254.S0 [(.rcx, .lit 9223372036854775801), (.rdx, .load 0 120 8), (.rsi, .load 0 128 8),
      (.r14, .bin .add .W64 (.load 0 112 8) (.lit 1)), (.r15, .load 0 104 8)] &&
    memIs w254.S0 1 outW && writesWithin w254.S0 [(1, 0, 24)] && w254.S0.regions == [336, 24]) = true := by
  decide +kernel

theorem w254_1 : (w254.S1.reg .rsp == some (.ptr 0 336) && popsOk w254.S1 0 pushL && memIs w254.S1 1 outW &&
    writesWithin w254.S1 [(1, 0, 24)] && w254.S1.regions == [336, 24]) = true := by decide +kernel

end

end X86.Pilot.NC39BW
