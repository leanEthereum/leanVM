module

public import X86.Pilot.EndMTGateHost
public import X86.Pilot.T0End

/-!
# `endMT_of`'s hypotheses hold together

`endMT_gate`: for every `D` of at least 152 bytes and every entry condition `X`, one allocator model and one view host
meet every hypothesis of `T0End.endMT_of` but the program side (`hx`) and the call sites' facts (`hXc`), with
`EndStatementMT`'s assumptions (`AssumptionsMT`): the program, `Alloc.Libc`, `RegEnc`, the registry above user space,
`dispatch`'s stack, `dispC D X` at `dispatch` and nothing but libc's contracts elsewhere. The model is
`EndMTGateModel.slots`, the host `EndMTGateHost.vh (fixC D X)` (the fixed point that puts `dispC` at `dispatch`). The
target's hypotheses (`T.statics`, `Fits`) concern the target alone; `gateT` meets them. A hypothesis of `endMT_of`
false of every instance (as `RegEnc` once was, or `dispC`'s post leaving the `%fs` base free against `Libc.fsKept`)
fails here.
-/

namespace X86.Pilot.EndMTGate

open X86 X86.Alloc X86.NonVacuity X86.Pilot.DispatchKit X86.Pilot.T0Disp X86.Pilot.EndMTGateModel
  X86.Pilot.EndMTGateHost X86.Code

@[expose] public section

/-- A target with the program's data and statics that writes nothing. -/
noncomputable def gateT : End.Target where
  Err := Unit
  code _ := 1
  proveErr := ()
  fvProve _ _ := .error ()
  guestBytes := []
  image := X86.Code.image
  statics := X86.Code.statics

theorem gateT_fits : T0Goal.Fits gateT := fun _ _ h ↦ nomatch h

/-- **libc's allocator** in the gate's host. -/
theorem gate_libc (D : Nat) (X : Family → MachineData → Prop) : @Alloc.Libc slots (hostOf (fixC D X)) := by
  letI := hostOf (fixC D X)
  letI := slots
  obtain ⟨cm, pm, pc, rm, rc, rp, fm, fc, fp, fr⟩ := labels_ne
  have nd : ∀ {l : Label} {b : ByteArray} {o : Nat}, Placed [.label l, .byteArray b] o →
      F.Stable_parallel_dispatch_b14088d6.offset + 1 < o →
      extOf (fixC D X) (Labels.label l) = libcExt (Labels.label l) := fun ht ho ↦
    ite_eq_right (trap_ne_dispatch ht ho)
  refine ⟨?_, ?_, ?_, ?_, ?_, slots_freeOk, fun a c hc m m' hq ↦ ?_⟩
  · show extOf _ _ = _
    rw [nd (Trap.malloc.placed rfl) (by decide)]
    unfold libcExt
    rw [ite_eq_left rfl]
  · show extOf _ _ = _
    rw [nd (Trap.calloc.placed rfl) (by decide)]
    unfold libcExt
    rw [ite_eq_right cm, ite_eq_left rfl]
  · show extOf _ _ = _
    rw [nd (Trap.posix_memalign.placed rfl) (by decide)]
    unfold libcExt
    rw [ite_eq_right pm, ite_eq_right pc, ite_eq_left rfl]
  · show extOf _ _ = _
    rw [nd (Trap.realloc.placed rfl) (by decide)]
    unfold libcExt
    rw [ite_eq_right rm, ite_eq_right rc, ite_eq_right rp, ite_eq_left rfl]
  · show extOf _ _ = _
    rw [nd (Trap.free.placed rfl) (by decide)]
    unfold libcExt
    rw [ite_eq_right fm, ite_eq_right fc, ite_eq_right fp, ite_eq_right fr, ite_eq_left rfl]
  · change extOf (fixC D X) a = some c at hc
    unfold extOf at hc
    by_cases hd : a = Labels.label End.dispatchLabel
    · rw [ite_eq_left hd] at hc
      cases hc
      rw [← fixC_eq D X] at hq
      exact hq.2
    · rw [ite_eq_right hd] at hc
      exact (libcExt_some hc).2 m m' hq

/-- `dispC D X` at `dispatch` in the gate's host. -/
theorem gate_hc (D : Nat) (X : Family → MachineData → Prop) : letI := hostOf (fixC D X);
    XHost0.ext (Labels.label End.dispatchLabel) = some (@dispC (vh (fixC D X)) D X) := by
  show extOf (fixC D X) _ = some (phi D X (fixC D X))
  rw [fixC_eq]
  exact ite_eq_left rfl

/-- Nothing but libc's contracts elsewhere. -/
theorem gate_hdom (D : Nat) (X : Family → MachineData → Prop) : letI := hostOf (fixC D X);
    ∀ a c, XHost0.ext a = some c → a = Labels.label End.dispatchLabel ∨ (X86.Conc.binAllocExt a).isSome := by
  letI := codeHost
  intro a c hc
  change extOf (fixC D X) a = some c at hc
  unfold extOf at hc
  by_cases hd : a = Labels.label End.dispatchLabel
  · exact .inl hd
  · rw [ite_eq_right hd] at hc
    exact .inr (binAllocExt_of (libcExt_some hc).1)

/-- **`endMT_of`'s hypotheses but `hx` and `hXc` hold together**: an allocator model and a view host of the program
with libc's allocator, the registry facts, `EndStatementMT`'s assumptions, `dispatch`'s stack, `dispC D X` at
`dispatch` and only libc's contracts elsewhere, for every `D` of at least 152 bytes and every `X`; a target meets the
target's two. -/
theorem endMT_gate (D : Nat) (hD : 152 ≤ D) (X : Family → MachineData → Prop) :
    ∃ (_ : AllocModel) (_ : XHostV), Host.prog = X86.Code.prog ∧ Alloc.Libc ∧ T0AllocViews.RegEnc ∧
      2 ^ 47 ≤ AllocModel.base.toNat ∧ EndMT.AssumptionsMT ∧ AllocModel.stack + 152 ≤ D ∧
      XHost0.ext (Labels.label End.dispatchLabel) = some (dispC D X) ∧
      (∀ a c, XHost0.ext a = some c → a = Labels.label End.dispatchLabel ∨ (X86.Conc.binAllocExt a).isSome) ∧
      gateT.statics = X86.Code.statics ∧ T0Goal.Fits gateT :=
  ⟨slots, vh (fixC D X), rfl, gate_libc D X, slots_regEnc, slots_base, slots_assumptionsMT,
    by show 0 + 152 ≤ D; omega, gate_hc D X, gate_hdom D X, rfl, gateT_fits⟩

/-- `endMT_of` applies in the gate: its conclusion from `hXc` and `hx` alone. -/
theorem endMT_at_gate (D : Nat) (hD : 152 ≤ D) (X : Family → MachineData → Prop) (entry : Int64) : True := by
  letI := slots
  letI := vh (fixC D X)
  have _h := fun hXc hx ↦ T0End.endMT_of (T := gateT) (entry := entry) (X := X) rfl rfl (gate_libc D X)
    slots_regEnc slots_base gateT_fits (show 0 + 152 ≤ D by omega) hXc (gate_hc D X) (gate_hdom D X) hx
  trivial

end

end X86.Pilot.EndMTGate
