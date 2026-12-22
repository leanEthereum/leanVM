module

public import NativeRustcVmArm.Ring.Switch.Basic

/-!
# `ring_switch`: memory preserved between calls

Memory changes outside the two sampling calls are in the stack or the `RingW`. They keep the
`TState` (`ts_keep`); round constants and the callee's transcript footprint are available for both
sampling calls.
-/

namespace NativeRustcVmArm.Ring.Switch

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Ring
open NativeRustcVm.Transcript NativeRustcVmArm.Vm.RingSwitch

@[expose] public section

/-- The bytes the code changes outside the sampling calls. -/
def Within (m0 : MachineData) (q : BitVec 64) : Prop :=
  InRange (base m0 ringSwitchStack) ringSwitchStack q ∨ InRange (oA m0) ringWBytes q

end

public section

variable {m0 : MachineData} {a : NativeRustcVm.Region} {s : TState}

section
variable [Kraken.Labels]

theorem nw_stack (h : RingSwitchPre a s m0) :
    NoWrap (base m0 ringSwitchStack) ringSwitchStack := base_noWrap (hN h)

/-- **The `TState`** is kept. -/
theorem ts_keep (h : RingSwitchPre a s m0) {d d' : Mem 64} {R : BitVec 64 → Prop} {s' : TState}
    (hts : TStateAt d (tA m0) a s') (hk : Keeps d d') (hs : SameOutside d d' R)
    (hR : ∀ q, R q → Within m0 q) : TStateAt d' (tA m0) a s' := by
  have hwt := hts.footprint.1.2
  have hww := hts.footprint.2.1.2
  refine hts.frame hk (fun q hq ↦ ?_) hs
  have o1 := h.2.2.2.2.1.2.2.1
  have o2 := h.2.2.2.2.1.2.2.2.1
  rcases hR q hq with hq | hq
  · exact ⟨fun ht ↦ NativeRustcVm.Apart.not_inRange h.2.2.2.1.1 hwt (nw_stack h) ht hq,
      fun ht ↦ NativeRustcVm.Apart.not_inRange h.2.2.2.1.2.1 hww (nw_stack h) ht hq⟩
  · exact ⟨fun ht ↦ NativeRustcVm.Apart.not_inRange o1 (o_noWrap h) hwt hq ht,
      fun ht ↦ NativeRustcVm.Apart.not_inRange o2 (o_noWrap h) hww hq ht⟩

/-- **The round constants** in every state of the frame, for a callee of `N'` bytes of stack. -/
theorem rc_of (h : RingSwitchPre a s m0) {m : MachineData} (hfr : SFr m0 m) {N' : Nat}
    (hle : 464 + N' ≤ ringSwitchStack) : RcAt m N' := by
  obtain ⟨hw, hnw, hap⟩ := h.2.1
  refine ⟨NativeRustcVm.BytesAt.of_sameOutside hw hfr.same fun i hi hq ↦ ?_, hnw,
    hfr.apart (hN h) hap hle⟩
  have hl : (LeanVM.Parameters.keccakRC.flatMap NativeRustcVm.wordBytes).length = 192 := by
    rw [NativeRustcVm.length_flatMap_const NativeRustcVm.length_wordBytes]
    rfl
  rw [hl] at hi
  rcases hq with hq | hq | hq
  · exact NativeRustcVm.Apart.not_inRange_add hap hnw (nw_stack h) hi hq
  · exact NativeRustcVm.Apart.not_inRange_add h.2.2.2.2.1.2.2.2.2.2.symm hnw (o_noWrap h) hi hq
  · exact NativeRustcVm.Apart.not_inRange_add h.2.2.2.1.2.2.symm hnw (t_noWrap h) hi hq

/-- **The `TState`'s footprint** apart from a callee's stack. -/
theorem tok_of (h : RingSwitchPre a s m0) {m : MachineData} (hfr : SFr m0 m) {N' : Nat}
    (hle : 464 + N' ≤ ringSwitchStack) : TStateOk m (tA m0) a N' :=
  ⟨hfr.apart (hN h) h.2.2.2.1.1 hle, hfr.apart (hN h) h.2.2.2.1.2.1 hle, h.2.2.2.1.2.2⟩

end

theorem keep_ok {S S' : SState} (hS : keep.all (fun r ↦ S'.reg r == S.reg r) = true)
    (h0 : keep.all (fun r ↦ (S.reg r).isSome) = true) :
    ∀ r ∈ keep, ∃ v, S.reg r = some v ∧ S'.reg r = some v := by
  intro r hr
  simp only [List.all_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hS h0
  obtain ⟨v, hv⟩ := h0 r hr
  exact ⟨v, hv, (hS r hr).trans hv⟩

end

end NativeRustcVmArm.Ring.Switch
