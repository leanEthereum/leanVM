module

public import X86.Spec.Kit
public import X86.Code.F.New_call_35
public meta import X86.Code.F.New_call_35
public meta import X86.Sym
public import X86.Pilot.NC35BodyWalks
public meta import X86.Pilot.NC35BodyWalks

/-!
# `Terms::project`'s pool task (`New_call_35`): `sequences.block`'s walks

From the `h` loop's head (134) to the block built (234). Region 0 is the frame from 32 below RSP (5920 bytes), so
RSP-relative `n` is region offset `n + 32`. The walk from 134 stops at the `DIV` (141); the walk from 142 starts from
its state (`S142`). Cuts separate call leaves with different return addresses (150, 192) and the `FoldedXf` loop's
indexed accesses (223, 224); a store at `RSP + 1184 + R13` (`S172`) or `RSP + 1184 + RBX` (`S223`) is a region of its
own, and the `FoldedXf` limb at `RSP + 1696 + 8 R13` is read by slots under `R13 < 2` (`S217`).
-/

namespace X86.Pilot.NC35TurnBlkWalks

open X86.Sym X86.Code.F.New_call_35 X86.Pilot.NC35BodyWalks

@[expose] public section

def bcuts : List Nat := [134, 150, 165, 192, 197, 212, 223, 224, 234]

/-- The head: `s`'s cell (1), `Sequences` (2). -/
def S134 : SState := (((init [5920, 8, 32] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.load 0 392 8) 1 0).withAlias
  (.load 0 80 8) 2 0
def r134 : Option (List Leaf) := run code jumps bcuts 134 S134
/-- Past the `DIV`. -/
def S142 : SState := (divState .W64 .rcx (leafState r134 1 S134)).getD S134
/-- `Sequences` (1). -/
def S150 : SState := ((init [5920, 32] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.load 0 80 8) 1 0
/-- `Sequences` (1), `Folded` (2). -/
def S197 : SState := (((init [5920, 32, 40] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.load 0 80 8) 1 0).withAlias
  (.load 1 8 8) 2 0
/-- `words`' word `R13 / 8`. -/
def S172 : SState := (init [8] []).withAlias (.bin .add .W64 (.bin .add .W64 (.reg .rsp) (.reg .r13)) (.lit 1184)) 0 0
/-- The limb's index below 2. -/
def S217 : SState := SF.withBound (.reg .r13) 2
/-- `words`' word `RBX / 8`. -/
def S223 : SState := (init [8] []).withAlias (.bin .add .W64 (.bin .add .W64 (.reg .rsp) (.reg .rbx)) (.lit 1184)) 0 0

sym_walk w134 := run code jumps bcuts 134 S134
sym_walk w142 := run code jumps bcuts 142 S142
sym_walk w150 := run code jumps bcuts 150 S150
sym_walk w197 := run code jumps bcuts 197 S197
sym_walk w161 := run code jumps bcuts 161 SF
sym_walk w165 := run code jumps bcuts 165 SF
sym_walk w172 := run code jumps bcuts 172 S172
sym_walk w187 := run code jumps bcuts 187 SF
sym_walk w192 := run code jumps bcuts 192 SF
sym_walk w196 := run code jumps bcuts 196 SF
sym_walk w207 := run code jumps bcuts 207 SF
sym_walk w212 := run code jumps bcuts 212 SF
sym_walk w217 := run code jumps bcuts 217 S217
sym_walk w223 := run code jumps bcuts 223 S223
sym_walk w224 := run code jumps bcuts 224 SF

/-- The sequence's quotient and remainder by `s`, the `Lanes` row `2 m + j`, `64 h`. -/
def udS : Sym := .bin .udiv .W64 (.load 0 400 8) (.load 1 0 8)
def umS : Sym := .bin .umod .W64 (.load 0 400 8) (.load 1 0 8)
def lnS : Sym := .bin .add .W64 umS (.bin .mul .W64 udS (.lit 2))
def h64S : Sym := .bin .shl .W64 (.reg .r12) (.lit 6)
/-- R8's low byte, stored at frame 256. -/
def r8b : Sym := .un (.bytes 0 1) .W64 (.reg .r8)

theorem w134_ok : (w134.S1.getR (.low .rdx .W64) == some (.lit 0) && w134.S1.reg .rcx == some (.load 1 0 8) &&
    (divState .W64 .rcx w134.S1).isSome && writesWithin w134.S1 []) = true := by decide +kernel

theorem l134 : leafState r134 1 S134 = w134.S1 := by rw [r134, w134]; rfl

theorem w142_ok : (w142.S0.reg .rdi == some (.load 2 16 8) && w142.S0.reg .rsi == some (.load 2 24 8) &&
    w142.S0.reg .rdx == some (.load 2 8 8) && w142.S0.reg .rcx == some lnS && w142.S0.reg .rbx == some h64S &&
    w142.S0.reg .rsp == some (.ptr 0 24) && kps w142.S0 [.rbp, .r12, .r15] &&
    loadSym w142.S0.mem 0 288 1 == r8b && writesWithin w142.S0 [(0, 24, 32), (0, 288, 296)] &&
    w142.S0.regions == [5920, 8, 32] &&
    w142.S1.reg .rax == some udS && w142.S1.reg .r13 == some umS && w142.S1.reg .rbx == some h64S &&
    w142.S1.reg .rcx == some (.load 2 0 8) && w142.S1.reg .rsp == some (.ptr 0 32) &&
    kps w142.S1 [.rbp, .r12, .r15] && loadSym w142.S1.mem 0 288 1 == r8b &&
    writesWithin w142.S1 [(0, 288, 296)] && w142.S1.regions == [5920, 8, 32]) = true := by
  decide +kernel

theorem w150_ok : (w150.S0.reg .rsp == some (.ptr 0 32) && kps w150.S0 [.rax, .rbx, .rbp, .r12, .r13, .r15] &&
    loadSym w150.S0.mem 0 128 8 == .reg .rbx && writesWithin w150.S0 [(0, 128, 136)] &&
    w150.S0.regions == [5920, 32] &&
    w150.S1.reg .rdi == some (.load 1 16 8) && w150.S1.reg .rsi == some (.load 1 24 8) &&
    w150.S1.reg .rdx == some (.load 1 8 8) && w150.S1.reg .rcx == some (.bin .add .W64 (.reg .rax) (.reg .rax)) &&
    w150.S1.reg .rsp == some (.ptr 0 24) && csOk w150.S1 && loadSym w150.S1.mem 0 128 8 == .reg .rbx &&
    writesWithin w150.S1 [(0, 24, 32), (0, 128, 136)] && w150.S1.regions == [5920, 32]) = true := by
  decide +kernel

theorem w197_ok : (w197.S0.reg .rdi == some (.load 2 8 8) && w197.S0.reg .rsi == some (.load 2 16 8) &&
    w197.S0.reg .rdx == some (.load 2 32 8) && w197.S0.reg .rcx == some (.bin .add .W64 (.reg .rax) (.reg .rax)) &&
    w197.S0.reg .rsp == some (.ptr 0 24) && csOk w197.S0 && writesWithin w197.S0 [(0, 24, 32)] &&
    w197.S0.regions == [5920, 32, 40]) = true := by
  decide +kernel

/-- From 161 and 207: the row's slice at frame 128 and 224. -/
theorem w161_ok : (w161.S0.reg .rdx == some (.lit 0) && w161.S0.reg .r13 == some (.lit 0) &&
    w161.S0.reg .rsp == some (.ptr 0 32) && kps w161.S0 [.rbp, .r12, .r15] &&
    loadSym w161.S0.mem 0 160 8 == .reg .rax &&
    loadSym w161.S0.mem 0 256 8 == .reg .rdx && writesWithin w161.S0 [(0, 160, 168), (0, 256, 264)] &&
    w161.S0.regions == [5920]) = true := by
  decide +kernel

theorem w207_ok : (w207.S0.reg .rax == some (.load 0 128 8) && w207.S0.reg .rbx == some (.lit 0) &&
    w207.S0.reg .r14 == some (.lit 0) && w207.S0.reg .rsp == some (.ptr 0 32) &&
    kps w207.S0 [.rbp, .r12, .r13, .r15] && loadSym w207.S0.mem 0 160 8 == .reg .rax &&
    loadSym w207.S0.mem 0 256 8 == .reg .rdx && writesWithin w207.S0 [(0, 160, 168), (0, 256, 264)] &&
    w207.S0.regions == [5920]) = true := by
  decide +kernel

theorem w165_ok : (w165.S0.reg .rbx == some (.bin .add .W64 (.reg .r13) (.lit 8)) &&
    w165.S0.reg .r14 == some (.bin .add .W64 (.reg .rdx) (.lit 1)) &&
    w165.S0.reg .rdx == some (.bin .add .W64 (.load 0 128 8) (.reg .rdx)) &&
    w165.S0.reg .rdi == some (.load 0 160 8) && w165.S0.reg .rsi == some (.load 0 256 8) &&
    w165.S0.reg .rsp == some (.ptr 0 24) && kps w165.S0 [.rbp, .r12, .r13, .r15] &&
    writesWithin w165.S0 [(0, 24, 32)] && w165.S0.regions == [5920]) = true := by
  decide +kernel

theorem w172_ok : (w172.S0.reg .rdx == some (.reg .r14) && w172.S0.reg .r13 == some (.reg .rbx) &&
    kps w172.S0 [.rsp, .rbx, .rbp, .r12, .r14, .r15] && loadSym w172.S0.mem 0 0 8 == .reg .rax &&
    writesWithin w172.S0 [(0, 0, 8)] && w172.S0.regions == [8]) = true := by
  decide +kernel

theorem w187_ok : (w187.S0.reg .rdi == some (.ptr 0 1216) && w187.S0.reg .rsi == some (.lit 0) &&
    w187.S0.reg .rdx == some (.lit 512) && w187.S0.reg .rsp == some (.ptr 0 24) &&
    kps w187.S0 [.rbx, .rbp, .r12, .r15] && writesWithin w187.S0 [(0, 24, 32)] && w187.S0.regions == [5920] &&
    w187.S1.reg .rsp == some (.ptr 0 32) && kps w187.S1 [.rax, .rbx, .rbp, .r12, .r15] &&
    writesWithin w187.S1 [] && w187.S1.regions == [5920]) = true := by
  decide +kernel

theorem w192_ok : (w192.S0.reg .rdi == some (.ptr 0 1216) &&
    w192.S0.reg .rsi == some (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rbx) (.lit 8))) &&
    w192.S0.reg .rdx == some (.lit 512) && w192.S0.reg .rsp == some (.ptr 0 24) &&
    kps w192.S0 [.rbp, .r12, .r15] && writesWithin w192.S0 [(0, 24, 32)] && w192.S0.regions == [5920]) = true := by
  decide +kernel

theorem w196_ok : (w196.S0.reg .rsp == some (.ptr 0 32) && kps w196.S0 [.rbp, .r12, .r15] &&
    writesWithin w196.S0 [] && w196.S0.regions == [5920]) = true := by
  decide +kernel

theorem w212_ok : (w212.S0.reg .rdx == some (.bin .add .W64 (.reg .r14) (.reg .rax)) &&
    w212.S0.reg .rdi == some (.load 0 160 8) && w212.S0.reg .rsi == some (.load 0 256 8) &&
    w212.S0.reg .rsp == some (.ptr 0 24) && csOk w212.S0 && writesWithin w212.S0 [(0, 24, 32)] &&
    w212.S0.regions == [5920]) = true := by
  decide +kernel

/-- The limb `R13` of `x_at`'s result. -/
def limbS : Sym := .ite (.cmp .eq .W64 (.reg .r13) (.lit 0)) (.reg .rax) (.reg .rdx)

theorem w217_ok : (w217.S1.reg .rax == some limbS && w217.S1.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) &&
    w217.S1.reg .rsp == some (.ptr 0 32) && kps w217.S1 [.rbx, .rbp, .r12, .r13, .r15] &&
    writesWithin w217.S1 [(0, 1728, 1744)] && w217.S1.regions == [5920]) = true := by
  decide +kernel

theorem w223_ok : (kps w223.S0 [.rax, .rsp, .rbx, .rbp, .r12, .r13, .r14, .r15] &&
    loadSym w223.S0.mem 0 0 8 == .reg .rax && writesWithin w223.S0 [(0, 0, 8)] && w223.S0.regions == [8]) = true := by
  decide +kernel

theorem w224_ok : (w224.S0.reg .rax == some (.load 0 128 8) &&
    w224.S0.reg .rbx == some (.bin .add .W64 (.lit 8) (.reg .rbx)) && w224.S0.reg .rsp == some (.ptr 0 32) &&
    kps w224.S0 [.rbp, .r12, .r13, .r14, .r15] && writesWithin w224.S0 [] && w224.S0.regions == [5920]) = true := by
  decide +kernel

end

end X86.Pilot.NC35TurnBlkWalks
