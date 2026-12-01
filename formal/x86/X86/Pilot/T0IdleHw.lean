module

public import X86.Pilot.T0IdleFutex

/-!
# The idle workers around thread 0 (`lift_step`'s `hw`)

`idle_hw`: from thread 0's relation (`Rel0`) with the measured idle workers (`IdleW`), any step of a thread other than
thread 0 is a disciplined step keeping `Rel0` with the same view state and the measured idle workers, the measure
lower or one pending run moved along its chosen step (`T0Around.Lower`): a worker on a run takes the run's step
(`idle_lstep`); at a site it takes its idle loop's action (`idle_boot`, `idle_spin`, `idle_check`, `idle_inc`,
`idle_wait`, `idle_dec`, `idle_wake`); a blocked worker cannot run; no other thread exists.

`lift_rel0`: `T0Rel.lift_stepG` for `Rel0` under `RegFree` with every obligation discharged but the external calls
(`hext`).
-/

namespace X86.Pilot.T0Idle

open Std X86 X86.End X86.Conc X86.Conc.Rel X86.Conc.Pool X86.Conc.SitesW X86.Pilot.PoolEnd X86.Pilot.T0Rel
  X86.Pilot.T0Around X86.Pilot.T0Lift

@[expose] public section

section
variable [Host] [AllocModel]

/-- **`start`'s first step** (`boot` to `spin`), on its run to the first spin load. -/
theorem idle_boot {O : Oracle} {e : Env} (he : EnvOk e O) (hX : ExtTraps O) (hok : ProgStoresOk)
    (hstk : 80 ≤ e.stk) (hf : WDepthFun e) {fs : BitVec 64} {N : DataMem} {V : BitVec 64 → Prop} {s : MachineState}
    {σ : CState} {g : Ghost} (hR : Rel0 e fs N V s (σ, g)) {ws : List WkD} {wk : List Wk} {pub : Nat}
    {qw : Nat → Nat} {f : Nat → Option Run} (hI : IdleP e σ ws wk pub qw) (hO : EntryOwn e σ g ws)
    (hRu : Runs e σ ws wk pub qw f) {k : Nat} {d : WkD} {w : Wk} (hd : ws[k]? = some d) (hw : wk[k]? = some w)
    (hph : w.ph = .boot) {r : Run} (hir : IRun e σ pub (qw k) d w r) (hat : r.at) (M : Nat → Run → Prop) :
    dexec3 O σ g d.tid (Goal0 e fs N V s (measOf σ ws wk) f M) := by
  have hdm : d ∈ ws := List.mem_of_getElem? hd
  obtain ⟨t, c, ht, hc, hg⟩ := site_of hI hO hdm hir hat
  rw [hph] at hg
  obtain ⟨hcur, -, -, u, hu, hus, -⟩ := hI.wks k d w hd hw
  rw [ht] at hu
  cases hu
  subst hc
  obtain ⟨-, hsp, hsp8, -⟩ := hI.wstk d hdm
  have hs0 : seenOf pub w = 0 := hg.2.2.2.2
  have hmap : Mapped (locOf σ g d.tid t).data.dmem (d.sp - 72#64) 72 := fun i hi ↦ by
    have hp : wRegion c.toEnv d (d.sp - 72#64 + BitVec.ofNat 64 i) :=
      .inl ((inWin2' hsp (by omega : 72 ≤ c.stk) hi).mono (Nat.le_add_right _ _))
    show (restrictTo σ.mem (ownOf g d.tid)).get? _ |>.isSome
    rw [rget_of ((own_iff hI hO hdm _).mpr hp)]
    exact hI.wmap d hdm _ hp
  have hnw : NoWrap (d.sp - 72#64) 72 := by
    unfold NoWrap
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  have hIT : wRegion c.toEnv d (inTaskOf d.fs) := .inr (he.itIn d.fs)
  have hit : ((locOf σ g d.tid t).data.dmem.get? (inTaskOf d.fs)).isSome := by
    show (restrictTo σ.mem (ownOf g d.tid)).get? _ |>.isSome
    rw [rget_of ((own_iff hI hO hdm _).mpr hIT)]
    exact hI.wmap d hdm _ hIT
  letI : XHost := xhOf ‹_›
  have hl := seg_wBoot hstk he.pw he.ps d (qw k) _ (by rw [← hs0]; exact hg) hmap hnw hit hIT
  rw [← loc_eq hI hO hdm, ← hs0] at hl
  refine dexec3_imp (fun y ⟨b, _, h1, h2, hlt, _⟩ ↦ ⟨_, _, ⟨h1, h2⟩, .inl (hlt (by rw [hph]; simp [phRank]))⟩)
    (idle_lstep hX hok hf hR hI hO hRu hd hw ht (by rw [hus, hph]; rfl) (w' := ⟨.spin spinLimit, w.cur⟩) hl
      (fun _ h ↦ h) ⟨c, rfl, rfl⟩ hcur rfl (fun b hb ↦ by cases hb; decide) rfl (by rw [hph]; rfl))

/-- **A pending run's step.** -/
theorem idle_run {O : Oracle} {e : Env} (hX : ExtTraps O) (hok : ProgStoresOk) (hf : WDepthFun e)
    {fs : BitVec 64} {N : DataMem} {V : BitVec 64 → Prop} {s : MachineState} {σ : CState} {g : Ghost}
    (hR : Rel0 e fs N V s (σ, g)) {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat}
    {f : Nat → Option Run} (hI : IdleP e σ ws wk pub qw) (hO : EntryOwn e σ g ws) (hRu : Runs e σ ws wk pub qw f)
    {k : Nat} {d : WkD} {w : Wk} (hd : ws[k]? = some d) (hw : wk[k]? = some w) (hen : Enabled σ d.tid)
    {r : Run} (hr : f d.tid = some r) (hir : IRun e σ pub (qw k) d w r) (hat : ¬ r.at) {M : Nat → Run → Prop}
    (hl : lstep e r (M d.tid)) (hMe : ∀ b, M d.tid b → Eventually (lstep e) Run.at b) :
    dexec3 O σ g d.tid (Goal0 e fs N V s (measOf σ ws wk) f M) := by
  obtain ⟨t, ht, hrs, hG, hrW, hrf, -, -⟩ := hir
  obtain ⟨hcur, hidle, hspin, u, hu, hus, -⟩ := hI.wks k d w hd hw
  rw [ht] at hu
  cases hu
  obtain ⟨u, hu, hrun⟩ := hen
  rw [ht] at hu
  cases hu
  obtain ⟨rs, rg, rW, rfr⟩ := r
  simp only at hrs hG hrW hrf
  subst hrs hrW hrf
  exact dexec3_imp (fun y ⟨b, hb, h1, h2, _, heq⟩ ↦ ⟨measOf σ ws wk, upd f d.tid (some b), ⟨h1, heq rfl ▸ h2⟩,
      .inr ⟨rfl, d.tid, _, b, hr, hat, hb, rfl⟩⟩)
    (idle_lstep hX hok hf hR hI hO hRu hd hw ht hrun (w' := w) hl hMe hG hcur hidle hspin (hus ▸ hrun) rfl)

/-- **`lift_step`'s `hw` for `Rel0`**: any step of a thread other than thread 0, from thread 0's relation with the
measured idle workers, keeps both with the same view state, the measure lower or one run moved along its chosen
step. -/
theorem idle_hw {O2 : Oracle} {e : Env} (he : EnvOk e (poolOE e O2)) (hX : ExtTraps (poolOE e O2))
    (hKR : KeepsRunning (poolOE e O2)) (hok : ProgStoresOk) (hf : WDepthFun e) (hstk : 80 ≤ e.stk)
    (hostk : e.ostack + 88 ≤ e.stk) (hi : SegImg) {fs : BitVec 64} {N : DataMem} {V : BitVec 64 → Prop}
        (s : MachineState)
    (x : CState × Ghost) (c : Nat) (f : Nat → Option Run) (hR : Rel0 e fs N V s x) (hW : IdleW e x c f)
    (M : Nat → Run → Prop)
    (hM : ∀ k a, f k = some a → ¬ Run.at a → lstep e a (M k) ∧ ∀ b, M k b → Eventually (lstep e) Run.at b)
    (i : Nat) (hi0 : i ≠ 0) (hen : Enabled x.1 i) :
    dexec3 (poolOE e O2) x.1 x.2 i (Goal0 e fs N V s c f M) := by
  obtain ⟨σ, g⟩ := x
  obtain ⟨ws, wk, pub, qw, hI, hO, hRu, rfl⟩ := hW
  have he0 : e.i0 = 0 := by
    obtain ⟨-, -, -, -, -, -, hI0⟩ := hR
    exact hI0.i0
  have hx : ∃ d ∈ ws, d.tid = i := by
    refine Classical.byContradiction fun hx ↦ ?_
    obtain ⟨u, hu, -⟩ := hen
    rw [hI.none i (by rw [he0]; exact hi0) fun d hd he ↦ hx ⟨d, hd, he⟩] at hu
    cases hu
  obtain ⟨d, hdm, rfl⟩ := hx
  obtain ⟨k, hk, hdk⟩ := List.getElem_of_mem hdm
  have hd : ws[k]? = some d := by rw [List.getElem?_eq_getElem hk, hdk]
  obtain ⟨w, hw⟩ : ∃ w, wk[k]? = some w := ⟨wk[k]'(hI.len ▸ hk), List.getElem?_eq_getElem _⟩
  obtain ⟨r, hr, hir⟩ := hRu.1 k d w hd hw
  by_cases hat : r.at
  · obtain ⟨-, hidle, -, u, hu, hus, -⟩ := hI.wks k d w hd hw
    cases hph : w.ph with
    | boot => exact idle_boot he hX hok hstk hf hR hI hO hRu hd hw hph hir hat M
    | spin b => exact idle_spin he hstk hf hR hI hO hRu hd hw hph hir hat M
    | check => exact idle_check he hstk hf hR hI hO hRu hd hw hph hir hat M
    | inc => exact idle_inc he hstk hi hf hR hI hO hRu hd hw hph hir hat M
    | wait => exact idle_wait he hKR hostk hf hR hI hO hRu hd hw hph hir hat M
    | blocked =>
      obtain ⟨u', hu', hrun⟩ := hen
      rw [hu] at hu'
      cases hu'
      rw [hus, hph] at hrun
      simp [wStatus] at hrun
    | dec => exact idle_dec he hstk hf hR hI hO hRu hd hw hph hir hat M
    | wakeR => exact idle_wake he hKR hstk hostk hf hR hI hO hRu hd hw hph hir hat M
    | _ =>
      rw [hph] at hidle
      simp [WPh.idle] at hidle
  · obtain ⟨hl, hMe⟩ := hM d.tid r hr hat
    exact idle_run hX hok hf hR hI hO hRu hd hw hen hr hir hat hl hMe

/-- The measured idle workers exist at every related state. -/
theorem rel0_idleW {e : Env} {fs : BitVec 64} {N : DataMem} {V : BitVec 64 → Prop} {s : MachineState}
    {x : CState × Ghost}
    (h : Rel0 e fs N V s x) : ∃ c f, IdleW e x c f := by
  obtain ⟨-, -, -, -, -, -, hI0⟩ := h
  exact idleW_of hI0.own

end

section
variable [XHostV] [AllocModel]

/-- **Thread 0's step between dispatches, lifted** (`T0Rel.lift_stepG` for `Rel0` under `RegFree`): every obligation
discharged (`rel0_enabled`, `idle_hw` with `idleW_fin`, `rel0_step`) but the external calls (`hext`). -/
theorem lift_rel0 {O2 : Oracle} {e : Env} (he : EnvOk e (poolOE e O2)) (hX : ExtTraps (poolOE e O2))
    (hKR : KeepsRunning (poolOE e O2)) (hok : ProgStoresOk) (hf : WDepthFun e) (hstk : 80 ≤ e.stk)
    (hostk : e.ostack + 88 ≤ e.stk) (hi : SegImg) {fs : BitVec 64} {N : DataMem} {V : BitVec 64 → Prop}
    (hext : ∀ s x mid c, Rel0 e fs N V s x → XHost0.ext s.pc = some c → extCall c s mid →
      DEventually3 (poolOE e O2) (fun y ↦ (∃ s', mid s' ∧ Rel0 e fs N V s' y) ∨ Aborted y.1) x) :
    ∀ s x mid, Rel0 e fs N V s x → stepG RegFree s mid →
      DEventually3 (poolOE e O2) (fun y ↦ (∃ s', mid s' ∧ Rel0 e fs N V s' y) ∨ Aborted y.1) x :=
  lift_stepGR (W := IdleW e) (lst := lstep e) (Lq := Run.at) (fun _ _ h ↦ rel0_enabled h) (fun _ _ h ↦ rel0_idleW h)
    (fun _ _ _ h ↦ idleW_fin h)
    (fun s x c f hR hW M hM i hi0 hen ↦ idle_hw he hX hKR hok hf hstk hostk hi s x c f hR hW M hM i hi0 hen)
    (fun _ _ _ hR _ hreg hs ↦ rel0_step hok hX hR hreg hs) hext

end

end

end X86.Pilot.T0Idle
