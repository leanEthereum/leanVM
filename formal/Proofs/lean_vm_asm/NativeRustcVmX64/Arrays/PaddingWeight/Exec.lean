module

public import NativeRustcVmX64.Arrays.Common
public import Bridge.NativeRustcVmX64.Code.Vm.PaddingWeight
public meta import Bridge.NativeRustcVmX64.Code.Vm.PaddingWeight
public meta import NativeRustcVmX64.Arrays.Common

namespace NativeRustcVmX64.Arrays.PaddingWeight

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.PaddingWeight NativeRustcVmX64.Field

@[expose] public section

abbrev entryS : SState := frameS 192
abbrev mid : SState := midS 192
abbrev coordS : SState := elemS 192 (.reg .r12) 0

/-- Offsets from the pending return-address slot, eight bytes below the body RSP. -/
def slots : List (Nat × Reg64) :=
  [(184, .rbp), (176, .r15), (168, .r14), (160, .r13), (152, .r12), (144, .rbx)]

abbrev bitS (n i : Sym) : Sym := .bin .and .W32 (.un .not .W32 (.bin .shr .W64 n i)) (.lit 1)

abbrev Writes (S : SState) (o : Nat) (v : Sym) : Prop :=
  ∀ i < 8, findWrite 0 (o + i) S.mem = some (v, i)

abbrev Misses (S : SState) (o n : Nat) : Prop := firstOverlap 0 o n S.mem = none

abbrev LocalWrites (S : SState) : Prop := ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 144

abbrev EntryFacts (S : SState) : Prop :=
  (∀ p ∈ slots, p.1 + 8 ≤ 192 ∧ Writes S p.1 (.reg p.2)) ∧
  (∀ r ∈ freeRegs slots, S.reg r = some (.reg r)) ∧
  (∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 192) ∧
  S.reg .rsp = some (.ptr 0 8) ∧
  Writes S 40 (.reg .rdx) ∧ Writes S 96 (.reg .rdi) ∧
  Writes S 48 (.lit 1) ∧ Writes S 56 (.lit 0) ∧ Writes S 64 (.lit 0)

abbrev CallFacts (A S : SState) : Prop :=
  keepsRegs A S (freeRegs slots) = true ∧ S.reg .rsp = some (.ptr 0 0) ∧ LocalWrites S

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (after b0 entryS)
sym_block run_b2 := exec b2 coordS
sym_block run_b3 := exec b3 mid
sym_block run_b4 := exec b4 mid
sym_block run_b5 := exec b5 mid
sym_block run_b6 := exec b6 mid

public theorem b0_entry : EntryFacts (after b0 entryS) := by native_decide
public theorem b1_entry : EntryFacts (after b1 (after b0 entryS)) := by native_decide

public theorem b2_call : CallFacts coordS (after b2 coordS) := by native_decide
public theorem b3_call : CallFacts mid (after b3 mid) := by native_decide
public theorem b5_call : CallFacts mid (after b5 mid) := by native_decide

public theorem b4_frame : keepsRegs mid (after b4 mid) (.rsp :: freeRegs slots) = true ∧
    LocalWrites (after b4 mid) := by native_decide

public theorem b6_exit : restores slots 192 (after b6 mid) = true ∧ (after b6 mid).mem = [] := by
  native_decide

public theorem slots_ok : ∀ p ∈ slots, 144 ≤ p.1 ∧ p.1 + 8 ≤ 192 := by native_decide

end NativeRustcVmX64.Arrays.PaddingWeight
