module

public import X86.Pilot.T0IdleHw
public import X86.Pilot.T0Alloc

/-!
# Thread 0's lift, unconditional

`t0_full`: a guarded run of the view host from thread 0's view (`Eventually (stepG RegFree)`) lifts to the
disciplined machine over the pool's oracle `poolOE e O2`, keeping `RelV` (some bytes `V`, which grow at allocator
calls), or Abort. `T0Around.lift_stepGR` with the idle workers measured (`IdleW`, `idle_hw`), thread 0's instruction
step (`rel0_step`), and the external calls: `dispatch` (`ext_dispRel0`), the allocator (`alloc_dexec`, the workers
around it by `aroundR`). Left as hypotheses: the oracle's and the program's facts (`EnvOk`, `ExtTraps`, `KeepsRunning`,
`WDepthFun`, `SegImg`, `AllocInA`, all with discharges for the binary at `endOracle`), the dispatch contract
(`DispatchSpecMTU`, `dispatchSpecMTU_end`), the per-call facts (`CallOkR`), the host's shape, and the registry's
named facts (`RegEnc`, the registry above user space).
-/

namespace X86.Pilot.T0Full

open Std X86 X86.End X86.Conc X86.Conc.Rel X86.Conc.Pool X86.Conc.SitesW X86.Pilot.PoolEnd X86.Pilot.T0Lift
  X86.Pilot.T0Rel X86.Pilot.T0Around X86.Pilot.T0Idle X86.Pilot.T0LiftMain X86.Pilot.T0Alloc X86.Pilot.T0DispRel
  X86.Pilot.T0Disp X86.Pilot.T0AllocViews X86.Pilot.DispatchKit

@[expose] public section

/-- `Lower` for a weaker relation. -/
theorem lower_imp {α : Type} {Lq : α → Prop} {S S' : CState × Ghost → Nat → (Nat → Option α) → Prop}
    (h : ∀ y c f, S y c f → S' y c f) {c : Nat} {f : Nat → Option α} {M : Nat → α → Prop} {y : CState × Ghost}
    (hl : Lower Lq S c f M y) : Lower Lq S' c f M y := by
  obtain ⟨c', f', hS, hlt⟩ := hl
  exact ⟨c', f', h y c' f' hS, hlt⟩

section
variable [XHostV] [AllocModel]

/-- **`idle_hw` for `RelV`.** -/
theorem idle_hwV {O2 : Oracle} {e : Env} (he : EnvOk e (poolOE e O2)) (hX : ExtTraps (poolOE e O2))
    (hKR : KeepsRunning (poolOE e O2)) (hok : ProgStoresOk) (hf : WDepthFun e) (hstk : 80 ≤ e.stk)
    (hostk : e.ostack + 88 ≤ e.stk) (hi : SegImg) {fs : BitVec 64} {N : DataMem} (s : MachineState) (x : CState × Ghost)
    (c : Nat) (f : Nat → Option Run) (hR : RelV e fs N s x) (hW : IdleW e x c f) (M : Nat → Run → Prop)
    (hM : ∀ k a, f k = some a → ¬ Run.at a → lstep e a (M k) ∧ ∀ b, M k b → Eventually (lstep e) Run.at b)
    (i : Nat) (hi0 : i ≠ 0) (hen : Enabled x.1 i) :
    dexec3 (poolOE e O2) x.1 x.2 i (Lower Run.at (fun y c f ↦ RelV e fs N s y ∧ IdleW e y c f) c f M) := by
  obtain ⟨V, hR⟩ := hR
  exact dexec3_imp (fun _ h ↦ lower_imp (fun _ _ _ h ↦ ⟨⟨V, h.1⟩, h.2⟩) h)
    (idle_hw he hX hKR hok hf hstk hostk hi s x c f hR hW M hM i hi0 hen)

/-- **Thread 0's lift**: a guarded run of the view host lifts to the disciplined machine over the pool's oracle,
keeping `RelV`, or Abort. -/
theorem t0_full (hok : ProgStoresOk) (hlibc : Alloc.Libc) (hRE : RegEnc) (hreg : 2 ^ 47 ≤ AllocModel.base.toNat)
    {O2 : Oracle} {e : Env} (he : EnvOk e (poolOE e O2)) (hX : ExtTraps (poolOE e O2))
    (hKR : KeepsRunning (poolOE e O2)) (hf : WDepthFun e) (hstk : 80 ≤ e.stk) (hostk : e.ostack + 88 ≤ e.stk)
    (hi : SegImg) {errno : BitVec 64 → BitVec 64 → Prop}
    (hAI : AllocInA (poolOE e O2) AllocModel.stack binAllocExt errno) (hee : e.errno = errno) {fs : BitVec 64}
        {N : DataMem}
    (herrReg : ∀ p, errno fs p → ¬ Alloc.Reg p) (herrIT : ∀ p, errno fs p → p ≠ inTaskOf fs)
    {D : Nat} {X : Family → MachineData → Prop} (hS : DispatchSpecMTU (poolOE e O2) e D)
    (hXc : ∀ F m, X F m → CallOkR e D F m)
    (hc : XHost0.ext (Labels.label dispatchLabel) = some (dispC D X))
    (hdom : ∀ a c, XHost0.ext a = some c → a = Labels.label dispatchLabel ∨ (binAllocExt a).isSome)
    {G : MachineState → Prop} {s : MachineState} (h : Eventually (stepG RegFree) G s) (x : CState × Ghost)
    (hR : RelV e fs N s x) :
    DEventually3 (poolOE e O2) (fun y ↦ (∃ s', G s' ∧ RelV e fs N s' y) ∨ Aborted y.1) x := by
  have hw := fun s x c f (hR : RelV e fs N s x) hW M hM i hi0 hen ↦
    idle_hwV he hX hKR hok hf hstk hostk hi s x c f hR hW M hM i hi0 hen
  refine lift0G (lift_stepGR (W := IdleW e) (lst := lstep e) (Lq := Run.at) (fun _ _ ⟨_, h⟩ ↦ rel0_enabled h)
    (fun _ _ ⟨_, h⟩ ↦ rel0_idleW h) (fun _ _ _ h ↦ idleW_fin h) hw
    (fun s x mid ⟨V, h⟩ _ hg hs ↦ dexec3_imp (fun _ ⟨s', hm, h'⟩ ↦ ⟨s', hm, V, h'⟩) (rel0_step hok hX h hg hs))
    fun s x mid c hR' hcs hcall ↦ ?_) h x hR
  by_cases hp : s.pc = Labels.label dispatchLabel
  · rw [hp, hc] at hcs
    obtain rfl := (Option.some.inj hcs).symm
    obtain ⟨V, hR0⟩ := hR'
    exact eventually_weaken _ _ _ _ (fun _ h ↦ h.imp_left fun ⟨s', hm, h'⟩ ↦ ⟨s', hm, V, h'⟩)
      (ext_dispRel0 hf hS hXc s x mid hR0 hp hcall)
  · have ha := (hdom _ c hcs).resolve_left hp
    obtain ⟨c0, f0, hW0⟩ := rel0_idleW hR'.choose_spec
    exact aroundR (S := fun y c f ↦ RelV e fs N s y ∧ IdleW e y c f) (fun y c f h ↦ idleW_fin h.2)
      (fun y c f ⟨⟨_, h⟩, _⟩ ↦ rel0_enabled h) (fun y c f h ↦ hw s y c f h.1 h.2)
      (fun y c f ⟨⟨_, hy⟩, _⟩ ↦ alloc_dexec hlibc hRE hreg hAI hee hf herrReg herrIT hy ha hcs hcall) x c0 f0
      ⟨hR', hW0⟩

end

end

end X86.Pilot.T0Full
