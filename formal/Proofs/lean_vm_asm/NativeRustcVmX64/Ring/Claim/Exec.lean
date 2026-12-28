module

public import NativeRustcVmX64.Transcript.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.RingClaimWeight
public import Bridge.NativeRustcVmX64.Code.Vm.RingClaimWeight.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.RingClaimWeight
public meta import NativeRustcVmX64.Transcript.Frame

/-!
# `ring_claim_weight`'s blocks, run by the symbolic executor (x86-64)

Region 0 contains the 144-byte frame and caller return address. The equality result
is at offset 72, the optional ring weight at 40, and its payload is copied to 16
for multiplication into the output payload. Region 1 contains the two stack
arguments, region 2 the 32-byte optional output.
-/

namespace NativeRustcVmX64.Ring.Claim

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.RingClaimWeight NativeRustcVmX64.Transcript

@[expose] public section

/-- The frame's slots. -/
def slots : Slots :=
  [(136, .rbp), (128, .r15), (120, .r14), (112, .r13), (104, .r12), (96, .rbx)]

/-- The two stack arguments lie above the caller return address. -/
def xAliases : List (Sym × Nat × Int) := [(.ptr 0 152, 1, 0), (.ptr 0 160, 1, 8)]

/-- At the entry. -/
def entryS : SState :=
  init [152, 16, 32] [(.rsp, .ptr 0 144), (.rdi, .ptr 2 0)] [] [] xAliases

/-- After a call: RSP at offset `8`, the output in RBX. -/
def midS : SState := init [152, 16, 32] [(.rsp, .ptr 0 8), (.rbx, .ptr 2 0)] [] [] xAliases

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 midS
sym_block run_b2 := exec b2 midS
sym_block run_b3 := exec b3 (after b2 midS)
sym_block run_b4 := exec b4 midS
sym_block run_b6 := exec b6 (after b4 midS)

/-! ## What the blocks do -/

/-- `eq_above`'s length: `|x| - vc`, saturating. -/
@[expose] public def satS : Sym :=
  .ite (.cmp .ult .W64 (.load 1 8 8) (.reg .rsi)) (.lit 0) (.bin .sub .W64 (.load 1 8 8) (.reg .rsi))

/-- `eq_above`'s selector: `index >> vc`, `0` when `vc ≥ 64`. -/
@[expose] public def shrS : Sym :=
  .ite (.not (.cmp .ult .W64 (.reg .rsi) (.lit 64))) (.lit 0) (.bin .shr .W64 (.reg .rdx) (.reg .rsi))

/-- `x`'s rest from `vc`: its address, `8` (dangling) when `vc > |x|`. -/
@[expose] public def aboveS : Sym :=
  .ite ((SBool.cmp .ult .W64 (.reg .rsi) (.load 1 8 8)).or (.cmp .eq .W64 (.reg .rsi) (.load 1 8 8)))
    (.bin .add .W64 (.load 1 0 8)
      (.bin .mul .W64 (.bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.reg .rsi) (.lit 2))) (.lit 8))) (.lit 8)

/-- `min(vc, |x|)`. -/
@[expose] public def minS : Sym :=
  .ite (.cmp .ult .W64 (.reg .rsi) (.load 1 8 8)) (.reg .rsi) (.load 1 8 8)

public theorem ok_b0 : ProOk 144 0 slots (after b0 entryS) = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 144) ∧
    (after b0 entryS).reg .rdi = some (.ptr 0 72) ∧
    (after b0 entryS).reg .rsi = some satS ∧ (after b0 entryS).reg .r8 = some satS ∧
    (after b0 entryS).reg .rdx = some shrS ∧ (after b0 entryS).reg .rcx = some aboveS ∧
    (after b0 entryS).reg .rbx = some (.ptr 2 0) ∧ (after b0 entryS).reg .rbp = some minS ∧
    (after b0 entryS).reg .r12 = some (.reg .rcx) ∧ (after b0 entryS).reg .r15 = some (.reg .r8) ∧
    (after b0 entryS).reg .r13 = some (.load 1 0 8) ∧
    (after b0 entryS).reg .r14 = some (.reg .r9) := by
  decide +kernel

public theorem ok_b1 : MidOk 144 0 slots (after b1 midS) = true ∧
    (∀ w ∈ (after b1 midS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (after b1 midS).reg .rdi = some (.ptr 0 40) ∧ (after b1 midS).reg .rsi = some (.reg .r12) ∧
    (after b1 midS).reg .rdx = some (.reg .r15) ∧ (after b1 midS).reg .rcx = some (.reg .r13) ∧
    (after b1 midS).reg .r8 = some (.reg .rbp) ∧ (after b1 midS).reg .r9 = some (.reg .r14) ∧
    (after b1 midS).reg .rbx = some (.ptr 2 0) := by
  decide +kernel

public theorem exit_b2 : exec b2 midS = some (after b2 midS,
    .cond (SBool.cmp .eq .W32 (.load 0 40 4) (.lit 1)).not NativeRustcVmX64.Vm.RingClaimWeight.label_2) :=
  run_b2.trans (by rw [after_eq run_b2])

public theorem ok_b3 : MidOk 144 0 slots (after b3 (after b2 midS)) = true ∧
    (∀ w ∈ (after b3 (after b2 midS)).mem, w.r = 0 ∧
      (w.off + w.n ≤ 8 ∨ 16 ≤ w.off ∧ w.off + w.n ≤ 40)) ∧
    (after b3 (after b2 midS)).reg .rdi = some (.ptr 2 8) ∧
    (after b3 (after b2 midS)).reg .rsi = some (.ptr 0 72) ∧
    (after b3 (after b2 midS)).reg .rdx = some (.ptr 0 16) ∧
    (after b3 (after b2 midS)).reg .rbx = some (.ptr 2 0) ∧
    (∀ t < 8, findWrite 0 (16 + t) (after b3 (after b2 midS)).mem = some (.load 0 48 8, t)) ∧
    (∀ t < 8, findWrite 0 (24 + t) (after b3 (after b2 midS)).mem = some (.load 0 56 8, t)) ∧
    (∀ t < 8, findWrite 0 (32 + t) (after b3 (after b2 midS)).mem = some (.load 0 64 8, t)) := by
  decide +kernel

/-- Store the success tag without touching the result already written by multiplication. -/
public theorem ok_s : EpiOk 144 slots (after b6 (after b4 midS)) = true ∧
    (∀ t < 8, findWrite 2 t (after b6 (after b4 midS)).mem = some (.lit 1, t)) ∧
    (∀ w ∈ (after b6 (after b4 midS)).mem, w.r = 2 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 8) := by
  decide +kernel

end NativeRustcVmX64.Ring.Claim
