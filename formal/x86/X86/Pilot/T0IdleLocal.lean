module

public import X86.Pilot.T0IdleMove

/-!
# An idle worker's local step

`idle_lstep`: a step of an idle worker's run over its own bytes (`lstep`, from its view of its bytes, to the site of
the control point `w'`) is a disciplined step of its thread keeping thread 0's relation and the measured idle
workers, the worker at `w'` on the step's run. Two uses: a step of a pending run (`w' = w`, the measure kept, the run
moved), and `start`'s first step (`boot` to `spin`, the measure lower).
-/

namespace X86.Pilot.T0Idle

open Std X86 X86.End X86.Conc X86.Conc.Rel X86.Conc.Pool X86.Conc.SitesW X86.Pilot.PoolEnd X86.Pilot.T0Rel

@[expose] public section

section
variable [Host] [AllocModel]

/-- **An idle worker's local step.** -/
theorem idle_lstep {O : Oracle} {e : Env} (hX : ExtTraps O) (hok : ProgStoresOk)
    (hf : WDepthFun e) {fs : BitVec 64} {N : DataMem} {V : BitVec 64 → Prop} {s : MachineState} {σ : CState} {g : Ghost}
    (hR : Rel0 e fs N V s (σ, g)) {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat}
    {f : Nat → Option Run} (hI : IdleP e σ ws wk pub qw) (hO : EntryOwn e σ g ws) (hRu : Runs e σ ws wk pub qw f)
    {k : Nat} {d : WkD} {w w' : Wk} (hd : ws[k]? = some d) (hw : wk[k]? = some w) {t : Thread}
    (ht : σ.threads d.tid = some t) (hst : t.status = .run) {G : MachineState → Prop} {Nr : Run → Prop}
    (hl : lstep e ⟨t.view (restrictTo σ.mem (wRegion e d)), G, wW e d, wFr e d⟩ Nr)
    (hN : ∀ b, Nr b → Eventually (lstep e) Run.at b) {q' : Nat}
    (hG : ∃ c : Ctx, c.toEnv = e ∧ G = wGoal c d (seenOf pub w') w'.ph q')
    (hcur : w'.cur = true) (hidle : w'.ph.idle = true) (hspin : ∀ b, w'.ph = .spin b → 1 ≤ b)
    (hst' : wStatus w'.ph = .run) (hsl : w'.ph.sleep = w.ph.sleep) :
    dexec3 O σ g d.tid fun y ↦ ∃ b, Nr b ∧ Rel0 e fs N V s y ∧
      IdleW e y (measOf y.1 ws (wk.set k w')) (upd f d.tid (some b)) ∧
      (phRank w'.ph < phRank w.ph → measOf y.1 ws (wk.set k w') < measOf σ ws wk) ∧
      (w' = w → measOf y.1 ws (wk.set k w') = measOf σ ws wk) := by
  have hdm : d ∈ ws := List.mem_of_getElem? hd
  have hreg : ownOf g d.tid = wRegion e d := funext fun p ↦ propext (own_iff hI hO hdm p)
  have hloc : t.view (restrictTo σ.mem (wRegion e d)) = locOf σ g d.tid t := loc_eq hI hO hdm t
  obtain ⟨hpc, hlk, hstep⟩ := hl
  rw [hloc] at hstep hpc hlk
  have hx : ¬ O.isExt t.pc := fun hx' ↦ hX _ _ hx' hstep
  refine ⟨dexec_local krakenFrame krakenSameDom (krakenStores hok) ht hx hlk hstep ?_,
    fun t1 ht1 _ hx' ↦ by rw [ht] at ht1; cases ht1; exact absurd hx' hx⟩
  rintro s0 ⟨hso, hfr0, hm⟩ hdom
  let M' := liftView σ.mem (ownOf g d.tid) s0.data.dmem
  let t' : Thread := { t with cpu := { s0.data with dmem := M' }, pc := s0.pc }
  have hs0n : ∀ p, ¬ ownOf g d.tid p → s0.data.dmem.get? p = none := fun p ho ↦ by
    have := hdom p
    rw [rget_not ho] at this
    cases h0 : s0.data.dmem.get? p with
    | none => rfl
    | some v => rw [h0] at this; exact absurd (this.mp rfl) (by decide)
  have hval : ∀ p, M'.get? p ≠ σ.mem.get? p → wRegion e d p := by
    intro p hne
    by_cases ho : ownOf g d.tid p
    · refine Classical.byContradiction fun hw ↦ hne ?_
      show (liftView σ.mem (ownOf g d.tid) s0.data.dmem).get? p = _
      rw [liftView_of ho, hso p hw]
      exact rget_of ho
    · exact absurd (liftView_not ho (hs0n p ho)) hne
  have hdom' : ∀ p, (M'.get? p).isSome = (σ.mem.get? p).isSome := by
    intro p
    by_cases ho : ownOf g d.tid p
    · show ((liftView σ.mem (ownOf g d.tid) s0.data.dmem).get? p).isSome = _
      rw [liftView_of ho, ← rget_of (m := σ.mem) ho]
      exact Bool.eq_iff_iff.mpr (hdom p)
    · show ((liftView σ.mem (ownOf g d.tid) s0.data.dmem).get? p).isSome = _
      rw [liftView_not ho (hs0n p ho)]
  have hσ' : (σ.after d.tid t ⟨{ s0.data with dmem := M' }, s0.pc⟩).threads = setThread σ.threads d.tid t' := rfl
  have hloc' : locOf (σ.after d.tid t ⟨{ s0.data with dmem := M' }, s0.pc⟩) g d.tid t' = s0 := locOf_after hdom
  have hsl' : (wk.set k w').countP (fun w ↦ w.ph.sleep) = wk.countP fun w ↦ w.ph.sleep := countP_set hw hsl
  have hslw : wordIs (σ.after d.tid t ⟨{ s0.data with dmem := M' }, s0.pc⟩).mem 56 4
      ((wk.set k w').countP fun w ↦ w.ph.sleep) := by
    rw [hsl']
    refine wordIs_congr (by decide) (fun q hq ↦ ?_) hI.sleeping
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]
    exact Classical.byContradiction fun hne ↦
      (hI.wapart d hdm q (hval q hne)).1 (poolB_of hq (by decide))
  obtain ⟨c, hc, rfl⟩ := hG
  have hb : IRun e (σ.after d.tid t ⟨{ s0.data with dmem := M' }, s0.pc⟩) pub q' d w'
      ⟨s0, wGoal c d (seenOf pub w') w'.ph q', wW e d, wFr e d⟩ :=
    ⟨t', by simp [CState.after, setThread, t'], by rw [← hreg]; exact hloc'.symm, ⟨c, hc, rfl⟩, rfl, rfl, hfr0,
      hN _ hm⟩
  obtain ⟨h1, h2⟩ := idle_move hf hR hI hO hRu hd hw hσ' rfl (fun p hp ↦ .inl (hval p hp)) hdom' (fun _ ↦ rfl)
    hO.2.2 hslw hcur hidle hspin (by show t.status = _; rw [hst, hst']) hb
  refine ⟨_, hm, h1, h2, fun hlt ↦ meas_lt (idle_tids hI) hd hw ht hσ' (by simp only [t']; omega),
    fun hww ↦ meas_eq (idle_tids hI) hd hw ht hσ' (by rw [hww])⟩

end

end

end X86.Pilot.T0Idle
