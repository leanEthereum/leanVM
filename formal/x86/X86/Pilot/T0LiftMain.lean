module

public import X86.Pilot.T0DispRel

/-!
# Thread 0's lift, assembled

`t0_lift`: a run of the view host from thread 0's view (`Eventually (stepG RegFree)`: Kraken's steps guarded by
`RegFree`, gap G2) lifts to the disciplined machine over the oracle `O` (`DEventually3`), keeping `Rel0` for some bytes
`V` (`V` changes at allocator calls). The view host's contracts are `dispC D X` at `dispatch` and the allocator's at
its labels (`hdom`). `lift_stepG`'s four obligations: `hen` (`rel0_enabled`), `h0` (`rel0_step`), `hext` at `dispatch`
(`ext_dispRel0`), and two hypotheses: `hw` (the idle workers' steps keep the relation, gap G3) and `halloc` (an
allocator call lifts, gap G4).
-/

namespace X86.Pilot.T0LiftMain

open Std X86 X86.End X86.Conc X86.Conc.Rel X86.Pilot.DispatchKit X86.Pilot.PoolEnd X86.Pilot.T0Lift
  X86.Pilot.T0Rel X86.Pilot.T0Bridge X86.Pilot.T0Disp X86.Pilot.T0DispRel

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **Thread 0's relation, some bytes `V`.** -/
def RelV (e : Env) (fs : BitVec 64) (s : MachineState) (x : CState × Ghost) : Prop := ∃ V, Rel0 e fs V s x

/-- **Thread 0's lift**: a guarded run of the view host from thread 0's view reaching `G` lifts to a disciplined run
reaching a related state of `G`, or Abort. -/
theorem t0_lift (hok : ProgStoresOk) {O : Oracle} (hX : ExtTraps O) {e : Env} {fs : BitVec 64} {D : Nat}
    {X : Family → MachineData → Prop} (hS : DispatchSpecMTU O e D) (hXc : ∀ F m, X F m → CallOkR e D F m)
    (hc : XHost0.ext (Labels.label dispatchLabel) = some (dispC D X))
    (hdom : ∀ a c, XHost0.ext a = some c → a = Labels.label dispatchLabel ∨ (binAllocExt a).isSome)
    {μ : CState × Ghost → Nat}
    (hw : ∀ s x, RelV e fs s x → ∀ i, i ≠ 0 → Enabled x.1 i →
      dexec3 O x.1 x.2 i fun y ↦ RelV e fs s y ∧ μ y < μ x)
    (halloc : ∀ s x mid c, RelV e fs s x → (binAllocExt s.pc).isSome → XHost0.ext s.pc = some c →
      extCall c s mid → DEventually3 O (fun y ↦ (∃ s', mid s' ∧ RelV e fs s' y) ∨ Aborted y.1) x)
    {G : MachineState → Prop} {s : MachineState} (h : Eventually (stepG RegFree) G s) (x : CState × Ghost)
    (hR : RelV e fs s x) : DEventually3 O (fun y ↦ (∃ s', G s' ∧ RelV e fs s' y) ∨ Aborted y.1) x := by
  refine lift0G (lift_stepG (fun s x ⟨V, h⟩ ↦ rel0_enabled h) hw
    (fun s x mid ⟨V, h⟩ _ hg hs ↦ dexec3_imp (fun _ ⟨s', hm, h'⟩ ↦ ⟨s', hm, V, h'⟩) (rel0_step hok hX h hg hs))
    fun s x mid c hR' hcs hcall ↦ ?_) h x hR
  by_cases hp : s.pc = Labels.label dispatchLabel
  · rw [hp, hc] at hcs
    obtain rfl := (Option.some.inj hcs).symm
    obtain ⟨V, hR0⟩ := hR'
    exact eventually_weaken _ _ _ _ (fun _ h ↦ h.imp_left fun ⟨s', hm, h'⟩ ↦ ⟨s', hm, V, h'⟩)
      (ext_dispRel0 hS hXc s x mid hR0 hp hcall)
  · exact halloc s x mid c hR' ((hdom _ c hcs).resolve_left hp) hcs hcall

end

end

end X86.Pilot.T0LiftMain
