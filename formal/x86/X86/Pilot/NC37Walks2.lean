module

public import X86.Pilot.NC37Walks
public meta import X86.Pilot.NC37Walks
public meta import X86.Code.F.New_call_ccde8afd
public meta import X86.Sym

/-!
# The walks of `New_call_37`'s query tail, one call each

Cut by hand from `w152`, `w180`, `w209` and `w228` so that each walk reaches one call: `w152b` up to `high`'s
`__rust_alloc` (cut at `217`, the empty tensor's arm), `w180b` the products loop's turn up to `try_map` (the inner
two-turn loop at `191` unrolled, so `try_map`'s operands are frame offsets), `w209b` the store of `high[j]` up to the
loop's head or `free` of the second tensor (cut at `228`), `w228b` up to `free` of `what` (cut at `245`).
-/

namespace X86.Pilot.NC37Walks

open X86.Sym X86.Code.F.New_call_ccde8afd

@[expose] public section

/-- `w209b`'s start: region 1 is `high[j]`. -/
def S209b : SState := ((init [384, 16] [(.r12, .ptr 0 288), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin
    .add .W64 (.reg .rbx) (.bin .shl .W64 (.reg .r15) (.lit 4))) 1 0

sym_walk w152b := run code jumps [28, 52, 180, 217] 152 S167
sym_walk w180b := run code jumps [28, 52, 180] 180 S180
sym_walk w209b := run code jumps [28, 52, 180, 228] 209 S209b
sym_walk w228b := run code jumps [28, 52, 180, 245] 228 S167

/-- The product of `weights[i]`'s word at `a` (region 1) and `t[j]` (region 2), as `vpclmulqdq $0` leaves it. -/
def prS (a : Nat) : VSym := .un .low .W128 (.bin (.clmul 0) .W128 (.lanes4 (.load 1 a 8) (.lit 0) (.lit 0) (.lit 0))
  (.lanes4 (.load 2 0 8) (.lit 0) (.lit 0) (.lit 0)))

theorem w152b_ok : (keeps w152b.S2 [.rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r15] &&
    w152b.S2.reg .rsi == some (.lit 8) && w152b.S2.reg .rdi == some (.bin .shl .W64 (.load 0 64 8) (.lit 4)) &&
    w152b.S2.reg .rsp == some (.ptr 0 8) && w152b.S2.reg .r12 == some (.ptr 0 288) &&
    w152b.S2.reg .r13 == some (.load 0 56 8) && w152b.S2.reg .r14 == some (.load 0 64 8) &&
    loadSym w152b.S2.mem 0 8 8 == .retAddr && loadSym w152b.S2.mem 0 128 8 == .load 0 56 8 &&
    loadSym w152b.S2.mem 0 152 8 == .reg .r15 && loadSym w152b.S2.mem 0 144 8 == .load 0 48 8 &&
    writesWithin w152b.S2 [(0, 8, 16), (0, 128, 136), (0, 144, 160)] && w152b.S2.regions == [384]) = true := by
  decide +kernel

theorem w180b_ok : (keeps w180b.S1 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w180b.S1.reg .rsi == some (.ptr 0 48) && w180b.S1.reg .rdi == some (.ptr 0 112) &&
    w180b.S1.reg .rsp == some (.ptr 0 8) && w180b.S1.reg .r12 == some (.ptr 0 288) &&
    w180b.S1.reg .r13 == some (.bin .add .W64 (.lit 8) (.reg .r13)) && loadSym w180b.S1.mem 0 8 8 == .retAddr &&
    loadSym w180b.S1.mem 0 48 8 == .vlane (prS 0) 0 && loadSym w180b.S1.mem 0 56 8 == .vlane (prS 0) 1 &&
    loadSym w180b.S1.mem 0 64 8 == .vlane (prS 8) 0 && loadSym w180b.S1.mem 0 72 8 == .vlane (prS 8) 1 &&
    writesWithin w180b.S1 [(0, 8, 16), (0, 48, 80), (0, 112, 128), (0, 288, 328)] &&
    w180b.S1.regions == [384, 16, 8]) = true := by
  decide +kernel

theorem w209b_ok : (keeps w209b.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w209b.S0.reg .rsp == some (.ptr 0 16) && w209b.S0.reg .r12 == some (.ptr 0 288) &&
    w209b.S0.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) &&
    loadSym w209b.S0.mem 1 0 8 == .load 0 112 8 && loadSym w209b.S0.mem 1 8 8 == .load 0 120 8 &&
    writesWithin w209b.S0 [(1, 0, 16)] && w209b.S0.regions == [384, 16] &&
    keeps w209b.S2 [.rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w209b.S2.reg .rdi == some (.load 0 128 8) && w209b.S2.reg .rsp == some (.ptr 0 8) &&
    w209b.S2.reg .r12 == some (.ptr 0 288) && w209b.S2.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) &&
    loadSym w209b.S2.mem 0 8 8 == .retAddr && loadSym w209b.S2.mem 1 0 8 == .load 0 112 8 &&
    loadSym w209b.S2.mem 1 8 8 == .load 0 120 8 && writesWithin w209b.S2 [(0, 8, 16), (1, 0, 16)] &&
    w209b.S2.regions == [384, 16]) = true := by
  decide +kernel

theorem w209b_ww : writesWithin w209b.S0 [(0, 8, 16), (1, 0, 16)] = true := by
  decide +kernel

theorem w228b_ok : (keeps w228b.S1 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r15] &&
    w228b.S1.reg .rbx == some (.load 0 168 8) && w228b.S1.reg .rdi == some (.reg .rbp) &&
    w228b.S1.reg .rsp == some (.ptr 0 8) && w228b.S1.reg .r12 == some (.ptr 0 288) &&
    w228b.S1.reg .r13 == some (.load 0 184 8) && w228b.S1.reg .r14 == some (.load 0 24 8) &&
    loadSym w228b.S1.mem 0 8 8 == .retAddr && loadSym w228b.S1.mem 0 240 8 == .load 0 216 8 &&
    loadSym w228b.S1.mem 0 248 8 == .load 0 224 8 && loadSym w228b.S1.mem 0 256 8 == .load 0 232 8 &&
    loadSym w228b.S1.mem 0 264 8 == .load 0 88 8 && loadSym w228b.S1.mem 0 272 8 == .load 0 96 8 &&
    loadSym w228b.S1.mem 0 280 8 == .reg .r15 && loadSym w228b.S1.mem 0 104 8 == .reg .r15 &&
    writesWithin w228b.S1 [(0, 8, 16), (0, 104, 112), (0, 240, 288)] && w228b.S1.regions == [384]) = true := by
  decide +kernel

end

end X86.Pilot.NC37Walks
