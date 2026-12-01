module

public import X86.Cfg.UntilKit
public import X86.Cfg.TsoKrakenRed2
public import X86.Cfg.TsoRed3

/-!
# The first exit from an invariant, ghost-free

`PStep O σ σ'`: a plain move of the SC machine (`cstep`'s outcomes): a running thread's oracle call, or Kraken's
instruction step on the whole memory. `Exit O J σ σ'`: plain moves from `σ` through states of `J` reach `σ'`, the first
outside `J`. No ghost: the same exit for every disciplined derivation.

* `until_exit` (safety): along an exit, a derivation in Until form reaches its goal or a step state, when its goal
  leaves `J`: each plain move is an outcome of the disciplined step (`dexec_pstep`, by `krakenFrame`).
* `live_exit` (liveness): such a derivation inevitably reaches the end of an exit: each disciplined outcome is a plain
  move (`dstep3_pstep`, by `krakenFrameConv`).
-/

namespace X86.Conc

open Std

@[expose] public section

variable [Host]

/-- **A plain move of the SC machine**: a running thread's oracle call, or its instruction step on the whole memory. -/
def PStep (O : Oracle) (σ σ' : CState) : Prop :=
  ∃ i t, σ.threads i = some t ∧ t.status = .run ∧
    ((O.isExt t.pc ∧ O.call t.pc i σ σ') ∨
      (¬ O.isExt t.pc ∧ ∃ s', (∀ P, step1 Host.exe (t.view σ.mem) P → P s') ∧ σ' = σ.after i t s'))

/-- **The first exit from `J`**: plain moves from `σ` through states of `J` reach `σ'`, outside `J`. -/
inductive Exit (O : Oracle) (J : CState → Prop) : CState → CState → Prop
  | stop (σ : CState) : ¬ J σ → Exit O J σ σ
  | move (σ σ1 σ' : CState) : J σ → PStep O σ σ1 → Exit O J σ1 σ' → Exit O J σ σ'

theorem Exit.last {O : Oracle} {J : CState → Prop} {σ σ' : CState} (h : Exit O J σ σ') : ¬ J σ' := by
  induction h with
  | stop _ h => exact h
  | move _ _ _ _ _ _ ih => exact ih

omit [Host] in
theorem lift_get {m d : DataMem} {A : BitVec 64 → Prop} (p : BitVec 64) :
    (liftView m A d).get? p = (d.get? p).or ((restrictTo m fun q ↦ ¬ A q).get? p) := by
  unfold liftView
  rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.getElem?_union, ExtHashMap.get?_eq_getElem?,
    ExtHashMap.get?_eq_getElem?]

omit [Host] in
theorem combines_view (σ : CState) (A : BitVec 64 → Prop) :
    Combines (restrictTo σ.mem A) (restrictTo σ.mem fun q ↦ ¬ A q) σ.mem :=
  combines_restrict fun _ _ ↦ rfl

omit [Host] in
/-- An outcome on the whole memory is the view's outcome lifted. -/
theorem state_of_combines {σ : CState} {A : BitVec 64 → Prop} {s0 s' : MachineState} (hpc : s0.pc = s'.pc)
    (hd : { s'.data with dmem := s0.data.dmem } = s0.data)
    (hc : Combines s0.data.dmem (restrictTo σ.mem fun q ↦ ¬ A q) s'.data.dmem) :
    s' = ⟨{ s0.data with dmem := liftView σ.mem A s0.data.dmem }, s0.pc⟩ := by
  have hL : liftView σ.mem A s0.data.dmem = s'.data.dmem := mem_ext fun p ↦ by rw [lift_get, hc.2 p]
  rw [hL, ← hd, hpc]

/-- **A plain move is a disciplined outcome.** -/
theorem dexec_pstep {O : Oracle} {σ : CState} {g : Ghost} {i : Nat} {P : CState × Ghost → Prop}
    (h : dexec O σ g i P) {t : Thread} (ht : σ.threads i = some t) (hrun : t.status = .run) {σ1 : CState}
    (hm : (O.isExt t.pc ∧ O.call t.pc i σ σ1) ∨
      (¬ O.isExt t.pc ∧ ∃ s', (∀ P, step1 Host.exe (t.view σ.mem) P → P s') ∧ σ1 = σ.after i t s')) :
    ∃ g1, P (σ1, g1) := by
  obtain ⟨h1, h2, h3⟩ := h t ht hrun
  rcases hm with ⟨he, hc⟩ | ⟨hne, s', hs', rfl⟩
  · obtain ⟨-, g', -, hp⟩ := (h1 he).2 σ1 hc
    exact ⟨g', hp⟩
  · cases hl : lockedAt t.pc
    · obtain ⟨s0, ⟨-, hp⟩, hpc, hd, hc⟩ :=
        hs' _ (krakenFrame _ _ _ _ (combines_view σ (accOf g i t)) (h3 hne hl))
      rw [state_of_combines hpc hd hc]
      exact ⟨_, hp⟩
    · obtain ⟨s0, ⟨-, g', -, hp⟩, hpc, hd, hc⟩ :=
        hs' _ (krakenFrame _ _ _ _ (combines_view σ (accOf g i t)) (h2 hne hl))
      rw [state_of_combines hpc hd hc]
      exact ⟨g', hp⟩

/-- **A view step's outcomes, lifted, are plain outcomes.** -/
theorem view_plain {σ : CState} {t : Thread} {A : BitVec 64 → Prop} {P : MachineState → Prop}
    (h : step1 Host.exe (t.view (restrictTo σ.mem A)) P) :
    step1 Host.exe (t.view (restrictTo σ.mem A)) fun s0 ↦ P s0 ∧
      ∀ P', step1 Host.exe (t.view σ.mem) P' →
        P' ⟨{ s0.data with dmem := liftView σ.mem A s0.data.dmem }, s0.pc⟩ := by
  have hd := krakenSameDom _ _ h
  refine step1_imp (step1_forced hd) fun s0 hf ↦ ?_
  obtain ⟨hdom, hp⟩ := hf _ hd
  refine ⟨hp, fun P' hP' ↦ ?_⟩
  have hc := krakenFrameConv _ _ _ P' (combines_view σ A) (step1_imp h fun _ _ ↦ trivial) hP'
  refine hf _ hc _ rfl rfl ⟨fun p hp0 ↦ ?_, fun p ↦ lift_get p⟩
  have hm : p ∈ restrictTo σ.mem A := (hdom p).mp (isSome_iff_mem.mp hp0)
  have hA : A p := Classical.byContradiction fun hA ↦ by
    have := isSome_iff_mem.mpr hm
    rw [rget_not hA] at this
    cases this
  exact rget_not (A := fun q ↦ ¬ A q) fun h' ↦ h' hA

/-- **A disciplined outcome is a plain move.** -/
theorem dstep3_pstep {O : Oracle} {x : CState × Ghost} {mid : CState × Ghost → Prop} (h : dstep3 O x mid) :
    dstep3 O x fun y ↦ mid y ∧ PStep O x.1 y.1 := by
  refine ⟨h.1, fun i hi ↦ ⟨fun t ht hrun ↦ ?_, (h.2 i hi).2⟩⟩
  obtain ⟨h1, h2, h3⟩ := (h.2 i hi).1 t ht hrun
  refine ⟨fun he ↦ ⟨(h1 he).1, fun σ' hc ↦ ?_⟩, fun hne hl ↦ ?_, fun hne hl ↦ ?_⟩
  · obtain ⟨hch, g', hof, hp⟩ := (h1 he).2 σ' hc
    exact ⟨hch, g', hof, hp, i, t, ht, hrun, .inl ⟨he, hc⟩⟩
  · exact step1_imp (view_plain (h2 hne hl)) fun _ ⟨⟨hw, g', hlg, hp⟩, hpl⟩ ↦
      ⟨hw, g', hlg, hp, i, t, ht, hrun, .inr ⟨hne, _, hpl, rfl⟩⟩
  · exact step1_imp (view_plain (h3 hne hl)) fun _ ⟨⟨hok, hp⟩, hpl⟩ ↦
      ⟨hok, hp, i, t, ht, hrun, .inr ⟨hne, _, hpl, rfl⟩⟩

/-- **Safety**: along an exit from `J`, a derivation in Until form whose goal leaves `J` reaches, at the exit, its goal
or a state it steps from. -/
theorem until_exit {O : Oracle} {Iu Q : CState × Ghost → Prop} {J : CState → Prop}
    (hQJ : ∀ y, Q y → ¬ J y.1) {x : CState × Ghost} (h : EventuallyU (dstep3 O) Iu Q x) :
    ∀ σ', Exit O J x.1 σ' → ∃ g', Q (σ', g') ∨ Iu (σ', g') := by
  induction h with
  | done x hq =>
    intro σ' he
    generalize hx : x.1 = σ0 at he
    cases he with
    | stop _ _ => exact ⟨x.2, .inl (by rw [← hx]; exact hq)⟩
    | move _ _ _ hJ _ _ => exact absurd (hx ▸ hJ) (hQJ x hq)
  | step x mid hi hs _ ih =>
    intro σ' he
    generalize hx : x.1 = σ0 at he
    cases he with
    | stop _ _ => exact ⟨x.2, .inr (by rw [← hx]; exact hi)⟩
    | move _ σ1 _ hJ hp he' =>
      subst hx
      obtain ⟨i, t, ht, hrun, hm⟩ := hp
      obtain ⟨g1, hg1⟩ := dexec_pstep (hs.2 i ⟨t, ht, hrun⟩).1 ht hrun hm
      exact ih (σ1, g1) hg1 σ' he'

/-- **Liveness**: a derivation in Until form whose goal leaves `J` inevitably reaches the end of an exit from `J`
(`K` holding of every end of an exit from the current state), at its goal or a state it steps from. -/
theorem live_exit {O : Oracle} {Iu Q : CState × Ghost → Prop} {J : CState → Prop}
    (hQJ : ∀ y, Q y → ¬ J y.1) {x : CState × Ghost} (h : EventuallyU (dstep3 O) Iu Q x) :
    ∀ K : CState → Prop, (∀ σ', Exit O J x.1 σ' → K σ') → DEventually3 O (fun y ↦ K y.1 ∧ (Q y ∨ Iu y)) x := by
  induction h with
  | done x hq => exact fun K hK ↦ .done x ⟨hK _ (.stop _ (hQJ x hq)), .inl hq⟩
  | step x mid hi hs _ ih =>
    intro K hK
    by_cases hJ : J x.1
    · exact .step x _ (dstep3_pstep hs) fun y ⟨hm, hp⟩ ↦ ih y hm K fun σ' he ↦ hK σ' (.move _ _ _ hJ hp he)
    · exact .done x ⟨hK _ (.stop _ hJ), .inr hi⟩

end

end X86.Conc
