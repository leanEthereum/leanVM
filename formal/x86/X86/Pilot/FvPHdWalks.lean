module

public import X86.Spec.Kit
public import X86.Pilot.FvPOutWalks
public import X86.Code.F.Leanvm_fv_prove
public meta import X86.Code.F.Leanvm_fv_prove
public meta import X86.Sym

/-!
# `leanvm_fv_prove`: the walks of the guest's last checks

Region 0 the stack from 16 below the frame (19680 bytes), RSP at 16 at each start. `w512` from 512 (region 0 16-byte
aligned): the reader's bytes left (to 1062), the count's check (to 1062), the compiled program built at 1920, the
call of `Program::from`. `w545` (RBX the result's slot): its niche (to 1100), the `memcpy` of its tail to 6161.
`w554` (RBX 6161): its first word and byte to 6152, the cut at 556. The error from 1062: the result's slot set
(`w1062`, cut at 1068), the instructions' buffer freed (`w1068`), the hints dropped (`w1071`), their buffer freed
(`w1075`), the index 0 to RAX (`w1100`).
-/

namespace X86.Pilot.FvPHdWalks

open X86.Sym X86.Code.F.Leanvm_fv_prove
open X86.Pilot.FvPOutWalks (csK)

@[expose] public section

/-- A start: RSP at 16. -/
def S0 : SState := init [19680] [(.rsp, .ptr 0 16)]
/-- At 512: region 0 16-byte aligned. -/
def S512 : SState := S0.withAlign 0 4
/-- At 545: RBX the result's slot. -/
def S545 : SState := init [19680] [(.rsp, .ptr 0 16), (.rbx, .ptr 0 11808)]
/-- At 554: RBX the copy's destination. -/
def S554 : SState := init [19680] [(.rsp, .ptr 0 16), (.rbx, .ptr 0 6177)]

/-- The count's check. -/
def cntS : SBool :=
  .cmp .eq .W8 (.bin .and .W8
    (.bin .merge .W8 (.load 0 48 8) (.ite (.cmp .ult .W32 (.load 0 48 8) (.lit 1073741825)) (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.un .popcnt .W32 (.load 0 48 8))
      (.ite (.cmp .eq .W32 (.un .popcnt .W32 (.load 0 48 8)) (.lit 1)) (.lit 1) (.lit 0)))) (.lit 0)

/-- The reader's bytes left. -/
def leftS : SBool := .not (.cmp .eq .W64 (.load 0 10632 8) (.lit 0))

/-- The niche's test. -/
def nicheS : SBool := .cmp .eq .W64 (.load 0 11808 8) (.lit 18446744073709551615)

end

end X86.Pilot.FvPHdWalks