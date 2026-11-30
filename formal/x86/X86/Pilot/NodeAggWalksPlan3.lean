module

public import X86.Pilot.NodeAggWalksPlan2
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node_aggregate_with`: the walks of the children's vectors (474 to 564 or 691)

Cut at 544 (the second no-child test), so that each walk reaches at most one call. `wQ474`: no child (byte 6 zero) to
544 with the vectors at 256 and 280 `{0, 8, 0}`, or `__rust_alloc(80 n, 8)` (back at 487). `wQ487`: null (322), or
the deferred claims' vector `{2 n, block, 0}` at 256, `{0, 8, 0}` at 280, to 544. `wQ544`: no child to 691 (the
statements' vector `{0, 8, 0}` at 192), or `__rust_alloc(32 n, 8)` (back at 551); both write the deferred claims'
block to 72. `wQ551`: null (322), or the statements' vector at 192 and the cursors, to 564.
-/

namespace X86.Pilot.NodeAggWalks

open X86.Sym X86.Code.F.Node_aggregate_with

@[expose] public section

/-- `cutsQ` and 544 (a walk's cuts must be defined in its module). -/
def cutsB : List Nat := [28, 398, 432, 474, 492, 496, 544, 564, 691, 724]

def B474 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4

sym_walk wQ474 := run code jumps cutsB 474 B474
sym_walk wQ487 := run code jumps cutsB 487 B474
sym_walk wQ544 := run code jumps cutsB 544 B474
sym_walk wQ551 := run code jumps cutsB 551 B474

theorem wQ474_ok : (keeps wQ474.S0 [.rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    wQ474.S0.reg .rax == some (.lit 8) && wQ474.S0.reg .rbx == some (.load 0 64 8) &&
    wQ474.S0.reg .rcx == some (.load 0 120 8) && wQ474.S0.reg .rdx == some (.lit 0) &&
    wQ474.S0.reg .rsp == some (.ptr 0 32) && wQ474.S0.reg .r14 == some (.load 0 80 8) &&
    loadSym wQ474.S0.mem 0 288 8 == .lit 0 && loadSym wQ474.S0.mem 0 296 8 == .lit 8 &&
    loadSym wQ474.S0.mem 0 304 8 == .lit 0 && loadSym wQ474.S0.mem 0 312 8 == .lit 0 &&
    loadSym wQ474.S0.mem 0 320 8 == .lit 8 && loadSym wQ474.S0.mem 0 328 8 == .lit 0 &&
    writesWithin wQ474.S0 [(0, 288, 336)] && wQ474.S0.regions == [1424] &&
    keeps wQ474.S1 [.rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    wQ474.S1.reg .rbx == some (.load 0 64 8) && wQ474.S1.reg .rcx == some (.load 0 120 8) &&
    wQ474.S1.reg .rsi == some (.lit 8) &&
    wQ474.S1.reg .rdi == some (.bin .add .W64 (.bin .shl .W64 (.load 0 120 8) (.lit 4))
      (.bin .mul .W64 (.bin .shl .W64 (.load 0 120 8) (.lit 4)) (.lit 4))) &&
    wQ474.S1.reg .rsp == some (.ptr 0 24) && wQ474.S1.reg .r14 == some (.load 0 80 8) &&
    wQ474.S1.reg .r15 == some (.load 0 120 8) && loadSym wQ474.S1.mem 0 24 8 == .retAddr &&
    writesWithin wQ474.S1 [(0, 24, 32)] && wQ474.S1.regions == [1424]) = true := by
  decide +kernel

theorem wQ487_ok : (keeps wQ487.S1 [.rax, .rbx, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    wQ487.S1.reg .rcx == some (.reg .r15) && wQ487.S1.reg .rdx == some (.lit 0) &&
    wQ487.S1.reg .rsp == some (.ptr 0 32) &&
    loadSym wQ487.S1.mem 0 288 8 == .bin .add .W64 (.reg .r15) (.reg .r15) &&
    loadSym wQ487.S1.mem 0 296 8 == .reg .rax && loadSym wQ487.S1.mem 0 304 8 == .lit 0 &&
    loadSym wQ487.S1.mem 0 312 8 == .lit 0 && loadSym wQ487.S1.mem 0 320 8 == .lit 8 &&
    loadSym wQ487.S1.mem 0 328 8 == .lit 0 &&
    writesWithin wQ487.S1 [(0, 288, 336)] && wQ487.S1.regions == [1424]) = true := by
  decide +kernel

theorem wQ544_ok : (keeps wQ544.S0 [.rbx, .rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    wQ544.S0.reg .rax == some (.lit 0) && wQ544.S0.reg .rsi == some (.load 0 128 8) &&
    wQ544.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym wQ544.S0.mem 0 96 8 == .lit 0 && loadSym wQ544.S0.mem 0 104 8 == .reg .rax &&
    loadSym wQ544.S0.mem 0 200 8 == .lit 0 && loadSym wQ544.S0.mem 0 224 8 == .lit 0 &&
    loadSym wQ544.S0.mem 0 232 8 == .lit 8 && loadSym wQ544.S0.mem 0 240 8 == .lit 0 &&
    writesWithin wQ544.S0 [(0, 96, 112), (0, 200, 208), (0, 224, 248)] && wQ544.S0.regions == [1424] &&
    keeps wQ544.S1 [.rax, .rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    wQ544.S1.reg .rsi == some (.lit 8) && wQ544.S1.reg .rdi == some (.load 0 56 8) &&
    wQ544.S1.reg .rsp == some (.ptr 0 24) && loadSym wQ544.S1.mem 0 24 8 == .retAddr &&
    loadSym wQ544.S1.mem 0 104 8 == .reg .rax &&
    writesWithin wQ544.S1 [(0, 24, 32), (0, 104, 112)] && wQ544.S1.regions == [1424]) = true := by
  decide +kernel

theorem wQ551_ok : (keeps wQ551.S1 [.rbx, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    wQ551.S1.reg .rax == some (.bin .add .W64 (.load 0 128 8) (.lit 48)) &&
    wQ551.S1.reg .rcx == some (.load 0 120 8) && wQ551.S1.reg .rdx == some (.ptr 0 224) &&
    wQ551.S1.reg .rsi == some (.load 0 128 8) && wQ551.S1.reg .rbp == some (.lit 0) &&
    wQ551.S1.reg .rsp == some (.ptr 0 32) && wQ551.S1.reg .r14 == some (.lit 0) &&
    loadSym wQ551.S1.mem 0 48 8 == .bin .add .W64 (.load 0 48 8) (.lit 1) &&
    loadSym wQ551.S1.mem 0 72 8 == .bin .add .W64 (.load 0 128 8) (.lit 48) &&
    loadSym wQ551.S1.mem 0 224 8 == .load 0 120 8 && loadSym wQ551.S1.mem 0 232 8 == .reg .rax &&
    loadSym wQ551.S1.mem 0 240 8 == .lit 0 &&
    writesWithin wQ551.S1 [(0, 48, 56), (0, 72, 80), (0, 224, 248)] && wQ551.S1.regions == [1424]) = true := by
  decide +kernel

end

end X86.Pilot.NodeAggWalks
