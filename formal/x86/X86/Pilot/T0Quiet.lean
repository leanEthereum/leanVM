module

public import X86.Pilot.T0Frozen
public import X86.Pilot.T0Post

/-!
# `Quiet` at a parked coupling (the other threads done)

`parked_keep_own`: at a parked state, every byte of data memory at the entry outside `POOL` is thread 0's or
read-only: `V`'s (`own_of_V`), `IN_TASK`'s and `errno`'s (the main thread's, apart from the workers' regions), the
registry's (no pool byte: `Inv0.reg`) and `NUM_THREADS`' (`ro`). A move of another thread changes only its own bytes
and shared ones, so the TSO memory keeps these bytes.

`move_and`: two goals of one move, together.
-/

namespace X86.Pilot.T0Quiet

open Std X86 X86.End X86.EndMT X86.Conc X86.Conc.Rel X86.Pilot.PoolEnd X86.Pilot.T0Rel X86.Pilot.T0Entry
  X86.Pilot.T0Goal X86.Pilot.T0Park X86.Pilot.T0Tso X86.Pilot.T0Frozen

@[expose] public section

/-- Every outcome of an effect in two sets is in both. -/
theorem _root_.X86.Conc.Effects.All_and {e : Effects} {P Q : MachineState → Prop} (h1 : e.All P) (h2 : e.All Q) :
    e.All fun s ↦ P s ∧ Q s := by
  induction e with
  | done a => exact ⟨h1, h2⟩
  | undefined ret ih => exact fun v ↦ ih v (h1 v) (h2 v)
  | require_read_access _ ok ih => exact ih () h1 h2
  | require_write_access _ ok ih => exact ih () h1 h2
  | require_exec_access _ ok ih => exact ih () h1 h2
  | _ => exact h1

section
variable [Host]

theorem step1_and {s : MachineState} {P Q : MachineState → Prop} (h1 : step1 Host.exe s P)
    (h2 : step1 Host.exe s Q) : step1 Host.exe s fun s' ↦ P s' ∧ Q s' :=
  Effects.All_and h1 h2

/-- **Two goals of one move, together.** -/
theorem move_and {O : Oracle} {τ : TState} {mv : Move} {P Q : TState → Prop} (h1 : move O τ mv P)
    (h2 : move O τ mv Q) : move O τ mv fun τ' ↦ P τ' ∧ Q τ' := by
  cases mv with
  | exec i =>
    intro t ht hs
    obtain ⟨a1, b1, c1⟩ := h1 t ht hs
    obtain ⟨a2, b2, c2⟩ := h2 t ht hs
    exact ⟨fun hx ↦ ⟨(a1 hx).1, fun σ' hc ↦ ⟨(a1 hx).2 σ' hc, (a2 hx).2 σ' hc⟩⟩,
      fun hx hl ↦ step1_and (b1 hx hl) (b2 hx hl),
      fun hx hl ↦ step1_imp (step1_and (c1 hx hl) (c2 hx hl)) fun _ h ↦ ⟨h.1.1, h.1.2, h.2.2⟩⟩
  | flush i =>
    change tflush τ i P at h1
    change tflush τ i Q at h2
    change tflush τ i (fun τ' ↦ P τ' ∧ Q τ')
    unfold tflush at h1 h2 ⊢
    split
    · trivial
    · rename_i e es hb
      rw [hb] at h1 h2
      exact ⟨fun ha ↦ ⟨(h1.1 ha).1, (h1.1 ha).2, (h2.1 ha).2⟩, fun ha ↦ ⟨fun he ↦ ⟨(h1.2 ha).1 he, (h2.2 ha).1 he⟩,
        fun p b hp ↦ ⟨((h1.2 ha).2 p b hp).1, ((h1.2 ha).2 p b hp).2, ((h2.2 ha).2 p b hp).2⟩⟩⟩

end

section
variable [Host] [AllocModel]

/-- **The kept bytes at a parked state**: data memory at the entry outside `POOL` is data memory there, thread 0's or
read-only. -/
theorem parked_keep_own {T : Target} {e : Env} {errno : BitVec 64 → BitVec 64 → Prop} {σ0 : CState}
    {t0 : Thread} (hpre : PreMT T errno σ0 t0) (hs : Single σ0 t0) (h0 : e.i0 = 0)
    {y : CState × Ghost} (hy : Parked T e σ0 t0 y) {p : BitVec 64} (hp : (σ0.mem.get? p).isSome)
    (hpool : ¬ InRange poolAddr 72 p) : (y.1.mem.get? p).isSome ∧ (y.2.own p = .thread 0 ∨ y.2.own p = .ro) := by
  obtain ⟨s, V, hG, t, d, ht, -, rfl, hvw, hI⟩ := hy
  obtain ⟨ws, wk, pub, qw, hIP, hEO⟩ := hI.own
  have hown0 : ∀ q, (y.1.mem.get? q).isSome → ¬ poolB q → ¬ InRange numThreadsAddr 8 q →
      (∀ dw ∈ ws, ¬ wRegion e dw q) → y.2.own q = .thread 0 := fun q hm hb hn hw ↦
    h0 ▸ (hEO.1 q hm).2.2.2 hb hn hw
  obtain ⟨u, hu, -, hz, hwr⟩ := hIP.main
  have hfs : u.fs = t0.fs := hI.mt.fsEq u hu
  rw [hfs] at hz hwr
  by_cases hv : V0 e σ0 p
  · obtain ⟨-, -, -, ⟨-, hkV, -⟩, -⟩ := hG
    have h2 : (d.get? p).isSome := hkV p (by show ((d0 e σ0).get? p).isSome; rw [d0_get hv]; exact hv.1)
    have hV : V p := Classical.byContradiction fun hn ↦ by
      rw [hvw.mem p hv.2.2.2, rget_not hn] at h2
      cases h2
    exact ⟨(hI.v p hV).1, .inl (h0 ▸ own_of_V hI.own hI.v hV)⟩
  rcases v0_or hs h0 hp hv with hb | rfl | her | hn | hr
  · exact absurd (pool72 hb) hpool
  · obtain ⟨hpb, hpn⟩ := hI.mt.statics _ (.inl rfl)
    have hm : (y.1.mem.get? (inTaskOf t0.fs)).isSome := by rw [hz]; rfl
    exact ⟨hm, .inl (hown0 _ hm hpb hpn fun dw hd ↦ (hwr dw hd).1)⟩
  · obtain ⟨hpb, hpn⟩ := hI.mt.statics p (.inr her)
    have hm := hI.mt.errMapped p her
    exact ⟨hm, .inl (hown0 p hm hpb hpn fun dw hd ↦ (hwr dw hd).2 p (hfs ▸ her))⟩
  · have hm : (y.1.mem.get? p).isSome := by rw [(hI.fix.1 p hn).1]; exact (hI.fix.1 p hn).2
    exact ⟨hm, .inr ((hEO.1 p hm).2.1 hn)⟩
  · have hnu := hI.reg p hr hp
    have hns := hpre.pre.1.statics numThreadsAddr 8 (by simp [staticsOf])
    exact ⟨hI.fix.2 p hr hp, .inl (hown0 p (hI.fix.2 p hr hp) (fun h ↦ hnu (.inl h))
      (fun h ↦ notReg hns.2.2.2.1 hns.2.1 h hr) fun dw hd hw ↦ hnu (usesFn_of_idle hIP hd hw))⟩

end

end

end X86.Pilot.T0Quiet
