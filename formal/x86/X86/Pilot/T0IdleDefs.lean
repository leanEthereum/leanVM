module

public import X86.Pilot.T0Around
public import X86.Cfg.PoolEndA
public import X86.Cfg.PoolRunW

/-!
# The idle workers between dispatches, measured

Between two dispatches no job is published: each worker is idle (`IdleP`), at a site of its idle loop or on a run
over its own bytes to one. `IdleW e x c f`: the idle pool with the owners between dispatches (`IdleP`, `EntryOwn`),
`f` the workers' pending runs by thread (`Runs`, each with its derivation), `c` the measure (`measOf`): per worker
five times its spurious-wake-up budget plus the rank of its control point (`phRank`), which every action of the idle
loop lowers (`dec` to `check` to `inc` to `wait` to `blocked`, the spin counting down, a spurious wake-up spending
one unit of the budget).

`idleW_of`: such runs and measure exist wherever `IdleOwn` holds. `idleW_fin`: finitely many runs, each reaching its
site (`T0Around.lift_stepR`'s `hfin`). `loc_eq`: a worker's view of its bytes is its local state (`locOf`).
-/

namespace X86.Pilot.T0Idle

open Std X86 X86.End X86.Conc X86.Conc.Rel X86.Conc.Pool X86.Conc.SitesW X86.Pilot.PoolEnd X86.Pilot.T0Rel

@[expose] public section

/-- **The rank of an idle control point**: each action of the idle loop lowers it, except a spurious wake-up. -/
def phRank : WPh → Nat
  | .blocked => 0
  | .wait => 1
  | .inc => 2
  | .check => 3
  | .dec => 4
  | .spin b => 4 + b
  | _ => 5 + spinLimit

/-- A thread's spurious-wake-up budget (0 if none). -/
def spurOf (σ : CState) (j : Nat) : Nat := ((σ.threads j).map Thread.spur).getD 0

/-- Worker `k`'s rank. -/
def rankAt (σ : CState) (ws : List WkD) (wk : List Wk) (k : Nat) : Nat :=
  match ws[k]?, wk[k]? with
  | some d, some w => 5 * spurOf σ d.tid + phRank w.ph
  | _, _ => 0

/-- **The idle workers' measure.** -/
def measOf (σ : CState) (ws : List WkD) (wk : List Wk) : Nat := ((List.range wk.length).map (rankAt σ ws wk)).sum

section
variable [Host]

/-- **An idle worker's pending run**: from its view of its bytes to the site of its control point, with a
derivation. -/
def IRun (e : Env) (σ : CState) (pub q : Nat) (d : WkD) (w : Wk) (r : Run) : Prop :=
  ∃ t, σ.threads d.tid = some t ∧ r.s = t.view (restrictTo σ.mem (wRegion e d)) ∧
    (∃ c : Ctx, c.toEnv = e ∧ r.goal = wGoal c d (seenOf pub w) w.ph q) ∧ r.W = wW e d ∧ r.fr = wFr e d ∧
    wFr e d r.s ∧ Eventually (lstep e) Run.at r

/-- **The workers' pending runs**, by thread. -/
def Runs (e : Env) (σ : CState) (ws : List WkD) (wk : List Wk) (pub : Nat) (qw : Nat → Nat)
    (f : Nat → Option Run) : Prop :=
  (∀ k d w, ws[k]? = some d → wk[k]? = some w → ∃ r, f d.tid = some r ∧ IRun e σ pub (qw k) d w r) ∧
    ∀ j, (∀ d ∈ ws, d.tid ≠ j) → f j = none

/-- **The idle workers, measured**: the idle pool with the owners between dispatches, the workers' runs `f`, the
measure `c`. -/
def IdleW (e : Env) (x : CState × Ghost) (c : Nat) (f : Nat → Option Run) : Prop :=
  ∃ ws wk pub qw, IdleP e x.1 ws wk pub qw ∧ EntryOwn e x.1 x.2 ws ∧ Runs e x.1 ws wk pub qw f ∧
    c = measOf x.1 ws wk

omit [Host] in
/-- A worker's thread has one index. -/
theorem idx_eq {ws : List WkD} (hn : (ws.map WkD.tid).Nodup) {k k' : Nat} {d d' : WkD} (hd : ws[k]? = some d)
    (hd' : ws[k']? = some d') (he : d'.tid = d.tid) : k' = k := by
  have h1 : (ws.map WkD.tid)[k]? = some d.tid := by rw [List.getElem?_map, hd]; rfl
  have h2 : (ws.map WkD.tid)[k']? = some d.tid := by rw [List.getElem?_map, hd']; simp [he]
  have hk : k' < (ws.map WkD.tid).length := (List.getElem?_eq_some_iff.mp h2).1
  exact (hn.getElem?_inj hk).mp (h2.trans h1.symm)

theorem idle_tids {e : Env} {σ : CState} {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat}
    (h : IdleP e σ ws wk pub qw) : (ws.map WkD.tid).Nodup := (List.nodup_cons.mp h.nodup).2

theorem idle_ne0 {e : Env} {σ : CState} {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat}
    (h : IdleP e σ ws wk pub qw) {d : WkD} (hd : d ∈ ws) : d.tid ≠ e.i0 := fun he ↦
  (List.nodup_cons.mp h.nodup).1 (he ▸ List.mem_map.mpr ⟨d, hd, rfl⟩)

/-- Two workers with one thread are one. -/
theorem idle_same {e : Env} {σ : CState} {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat}
    (h : IdleP e σ ws wk pub qw) {d d' : WkD} (hd : d ∈ ws) (hd' : d' ∈ ws) (he : d'.tid = d.tid) : d' = d := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
  obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hd'
  have := idx_eq (idle_tids h) (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem hk') he
  subst this
  rfl

/-- **A worker's own bytes** between dispatches: its mapped bytes. -/
theorem own_iff {e : Env} {σ : CState} {g : Ghost} {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat}
    (hI : IdleP e σ ws wk pub qw) (hO : EntryOwn e σ g ws) {d : WkD} (hd : d ∈ ws) (p : BitVec 64) :
    g.own p = .thread d.tid ↔ wRegion e d p := by
  constructor
  · intro ho
    cases hm : σ.mem.get? p with
    | none => rw [hO.2.1 p hm] at ho; cases ho
    | some v =>
      obtain ⟨hb, hn, hw, hr⟩ := hO.1 p (by rw [hm]; rfl)
      by_cases hpb : poolB p
      · rw [hb hpb] at ho; cases ho
      by_cases hpn : InRange numThreadsAddr 8 p
      · rw [hn hpn] at ho; cases ho
      by_cases hx : ∃ d' ∈ ws, wRegion e d' p
      · obtain ⟨d', hd', hp'⟩ := hx
        rw [hw d' hd' hp'] at ho
        obtain rfl := idle_same hI hd hd' (Owner.thread.inj ho)
        exact hp'
      · rw [hr hpb hpn fun d' hd' hp' ↦ hx ⟨d', hd', hp'⟩] at ho
        exact absurd (Owner.thread.inj ho).symm (idle_ne0 hI hd)
  · intro hp
    exact (hO.1 p (hI.wmap d hd p hp)).2.2.1 d hd hp

/-- **A worker's view of its bytes is its local state.** -/
theorem loc_eq {e : Env} {σ : CState} {g : Ghost} {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat}
    (hI : IdleP e σ ws wk pub qw) (hO : EntryOwn e σ g ws) {d : WkD} (hd : d ∈ ws) (t : Thread) :
    t.view (restrictTo σ.mem (wRegion e d)) = locOf σ g d.tid t := by
  unfold locOf
  congr 1
  refine mem_ext fun p ↦ ?_
  by_cases hp : wRegion e d p
  · rw [rget_of hp, rget_of (show ownOf g d.tid p from (own_iff hI hO hd p).mpr hp)]
  · rw [rget_not hp, rget_not (show ¬ ownOf g d.tid p from fun h ↦ hp ((own_iff hI hO hd p).mp h))]

/-- **The runs exist** for an idle shape. -/
theorem runs_exist {e : Env} {σ : CState} {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat}
    (h : IdleP e σ ws wk pub qw) : ∃ f, Runs e σ ws wk pub qw f := by
  have H : ∀ j, ∃ o : Option Run, (∀ (k : Nat) (d : WkD) (w : Wk), ws[k]? = some d → wk[k]? = some w → d.tid = j →
      ∃ r, o = some r ∧ IRun e σ pub (qw k) d w r) ∧ ((∀ d ∈ ws, d.tid ≠ j) → o = none) := by
    intro j
    by_cases hj : ∃ (k : Nat) (d : WkD) (w : Wk), ws[k]? = some d ∧ wk[k]? = some w ∧ d.tid = j
    · obtain ⟨k, d, w, hd, hw, rfl⟩ := hj
      obtain ⟨-, -, -, t, ht, -, c, hc, r, hrs, hrg, hrW, hrf, hfr, hev⟩ := h.wks k d w hd hw
      refine ⟨some r, fun k' d' w' hd' hw' he ↦ ?_, fun hn ↦ absurd rfl (hn d (List.mem_of_getElem? hd))⟩
      obtain rfl := idx_eq (idle_tids h) hd hd' he
      rw [hd] at hd'
      cases hd'
      rw [hw] at hw'
      cases hw'
      exact ⟨r, rfl, t, ht, hrs, ⟨c, hc, hrg⟩, hrW, hrf, hfr, hev⟩
    · exact ⟨none, fun k d w hd hw he ↦ absurd ⟨k, d, w, hd, hw, he⟩ hj, fun _ ↦ rfl⟩
  exact ⟨fun j ↦ Classical.choose (H j),
    fun k (d : WkD) w hd hw ↦ (Classical.choose_spec (H d.tid)).1 k d w hd hw rfl,
    fun j hj ↦ (Classical.choose_spec (H j)).2 hj⟩

/-- **The measured idle workers exist** where the pool is idle with its owners. -/
theorem idleW_of {e : Env} {σ : CState} {g : Ghost} (h : IdleOwn e σ g) : ∃ c f, IdleW e (σ, g) c f := by
  obtain ⟨ws, wk, pub, qw, hI, hO⟩ := h
  obtain ⟨f, hf⟩ := runs_exist hI
  exact ⟨_, f, ws, wk, pub, qw, hI, hO, hf, rfl⟩

/-- **Finitely many runs, each reaching its site.** -/
theorem idleW_fin {e : Env} {x : CState × Ghost} {c : Nat} {f : Nat → Option Run} (h : IdleW e x c f) :
    (∃ N, ∀ k, N ≤ k → f k = none) ∧ ∀ k a, f k = some a → Eventually (lstep e) Run.at a := by
  obtain ⟨ws, wk, pub, qw, hI, -, hR, -⟩ := h
  refine ⟨⟨(ws.map WkD.tid).sum + 1, fun k hk ↦ hR.2 k fun d hd he ↦ ?_⟩, fun k a hk ↦ ?_⟩
  · have := le_sum_of_mem (List.mem_map.mpr ⟨d, hd, rfl⟩ : d.tid ∈ ws.map WkD.tid)
    omega
  · by_cases hx : ∃ d ∈ ws, d.tid = k
    · obtain ⟨d, hd, rfl⟩ := hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
      obtain ⟨r, hr, -, -, -, -, -, -, -, hev⟩ :=
        hR.1 i _ (wk[i]'(hI.len ▸ hi)) (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem _)
      rw [hr] at hk
      cases hk
      exact hev
    · rw [hR.2 k fun d hd he ↦ hx ⟨d, hd, he⟩] at hk
      cases hk

end

end

end X86.Pilot.T0Idle
