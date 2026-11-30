module

public import X86.Spec.Kit
public import X86.Code.F.Execute_execute_scalars
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Spec.Kit

/-!
# `cpu::execute::execute_scalars`: the end's walks, the bytecode counts' maximum

Region 0 is the frame (RSP at its base, 1744 bytes); region 1 one bytecode count (`u32`). `wM0` (1058, `_168`): with
`B = 0` (refuted) and `B = 1` to 1080 (`_173`, EAX the count of `pc` 0), else to the loop (1069, `_171`: RSI 0, RDX
`bzhi(B - 1, 62)`, RCX the counts' pointer). `wM1` (1069): count `RSI + 1` (at `RCX + 4 RSI + 4`) into the running
maximum, back to 1069 or, with `RSI + 1 = RDX`, to 1080 (both leaves one state). No walk writes memory.
-/

namespace X86.Pilot.ExecScalarsFin

open X86 X86.Sym X86.Code.F.Execute_execute_scalars

@[expose] public section

/-- Registers a leaf keeps. -/
def keepR (S : SState) (rs : List Reg64) : Bool := rs.all fun q => S.reg q == some (.reg q)

/-- At the end, region 1 the first count. -/
def SM0 : SState := (init [1744, 4] [(.rsp, .ptr 0 0)]).withAlias (.load 0 888 8) 1 0

sym_walk wM0 := run code jumps [1069, 1080] 1058 SM0

/-- `bzhi(B - 1, 62)`. -/
def bzS : Sym := .bin .bzhi .W64 (.bin .sub .W64 (.reg .rbx) (.lit 1)) (.bin .merge .W8 (.reg .rdx) (.lit 62))

/-- A leaf of the maximum: RSP, the regions, no write, RBP and R12 kept. -/
def okM (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && S.regions == [1744, 4] && writesWithin S [] && keepR S [.rbp, .r12]

theorem wM0_f1 : (okM wM0.S1 && wM0.S1.reg .rax == some (.load 1 0 4)) = true := by decide +kernel

theorem wM0_f2 : (okM wM0.S2 && wM0.S2.reg .rax == some (.load 1 0 4) && wM0.S2.reg .rcx == some (.load 0 888 8) &&
    wM0.S2.reg .rdx == some bzS && wM0.S2.reg .rsi == some (.lit 0)) = true := by decide +kernel

/-- Count `RSI + 1`'s address. -/
def eS : Sym := .bin .add .W64 (.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rsi) (.lit 4))) (.lit 4)

/-- In the loop, region 1 count `RSI + 1`. -/
def SM1 : SState := (init [1744, 4] [(.rsp, .ptr 0 0)]).withAlias eS 1 0

sym_walk wM1 := run code jumps [1069, 1080] 1069 SM1

/-- The running maximum after `cmova`. -/
def mxS : Sym :=
  .ite (.and (.not (.cmp .ult .W32 (.un .trunc .W32 (.reg .rax)) (.load 1 0 4)))
      (.not (.cmp .eq .W32 (.un .trunc .W32 (.reg .rax)) (.load 1 0 4))))
    (.un .trunc .W32 (.reg .rax)) (.load 1 0 4)

/-- A turn's leaf: the maximum, RSI one more, RCX and RDX kept. -/
def okT (S : SState) : Bool :=
  okM S && S.reg .rax == some mxS && S.reg .rsi == some (.bin .add .W64 (.reg .rsi) (.lit 1)) &&
    keepR S [.rcx, .rdx]

theorem wM1_f : okT wM1.S0 = true := by decide +kernel

/-- `used - 1`, saturated at 0 (frame word 400 from `F8`). -/
def xS : Sym := .ite (.cmp .ult .W64 (.load 0 408 8) (.lit 1)) (.lit 0) (.bin .sub .W64 (.load 0 408 8) (.lit 1))

/-- `used.next_power_of_two()` as the binary computes it: `1 << (-lzcnt(x) mod 64)`, zero past `2^63`. -/
def npotS : Sym :=
  .ite (.msb .W64 (.bin .and .W64 xS xS)) (.lit 0)
    (.bin .shl .W64 (.lit 1) (.bin .merge .W8 (.un .lzcnt .W64 xS) (.un .neg .W8 (.un .lzcnt .W64 xS))))

/-- `max(eax, Mem.counts) + 1` (frame word 408 from `F8`). -/
def cS : Sym :=
  .ite (.and (.not (.cmp .ult .W32 (.reg .rax) (.load 0 416 4))) (.not (.cmp .eq .W32 (.reg .rax) (.load 0 416 4))))
    (.bin .add .W64 (.un .trunc .W32 (.reg .rax)) (.lit 1)) (.bin .add .W64 (.load 0 416 4) (.lit 1))

/-- At 1080: the frame from its return slot, region 1 the result's 248 bytes (frame word 32). -/
def SC : SState := (init [1752, 248] [(.rsp, .ptr 0 8)]).withAlias (.load 0 40 8) 1 0

sym_walk wC := run code jumps [] 1080 SC

/-- `memcpy(out + 56, Fr + 736, 176)`'s call: the trace's counts at frame word 904, the pages' and
`unwritten_reads`' headers copied to the result's words 0 to 24 and 32 to 56, R14 `npotS`, RBX `used`, R15 `out`. -/
theorem wC_f : (wC.S0.reg .rsp == some (.ptr 0 0) && wC.S0.regions == [1752, 248] &&
    writesWithin wC.S0 [(0, 0, 8), (0, 912, 920), (1, 0, 24), (1, 32, 56)] && loadSym wC.S0.mem 0 912 8 == cS &&
    loadSym wC.S0.mem 1 0 8 == .load 0 280 8 && loadSym wC.S0.mem 1 8 8 == .load 0 288 8 &&
    loadSym wC.S0.mem 1 16 8 == .load 0 296 8 && loadSym wC.S0.mem 1 32 8 == .load 0 384 8 &&
    loadSym wC.S0.mem 1 40 8 == .load 0 392 8 && loadSym wC.S0.mem 1 48 8 == .load 0 400 8 &&
    wC.S0.reg .rdi == some (.bin .add .W64 (.load 0 40 8) (.lit 56)) && wC.S0.reg .rsi == some (.ptr 0 744) &&
    wC.S0.reg .rdx == some (.lit 176) && wC.S0.reg .r14 == some npotS && wC.S0.reg .rbx == some (.load 0 408 8) &&
    wC.S0.reg .r15 == some (.load 0 40 8) && keepR wC.S0 [.rbp, .r12]) = true := by
  decide +kernel

end

end X86.Pilot.ExecScalarsFin
