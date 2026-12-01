module

public import X86.Cfg.PoolRel
public import X86.Cfg.PoolLocalCall

/-!
# The relation's pending runs: finitely many, each reaching its site

`RelP.runs`: the runs of a related state are the pool threads' (finitely many), each with its derivation; with it,
`I_runs` is `eventually_runs`'s first hypothesis for the invariant `I`.

`eventually_runsE`: `eventually_runs` with each chosen next step's states known to reach the site (`M k b` carries a
derivation), so that the invariant can keep a derivation per run. `locOf_after`: a local step's outcome is the
thread's local state after the step.
-/

namespace X86.Conc.Rel

open X86.Conc.Pool

@[expose] public section

/-- **`eventually_runs`, the chosen next steps reaching the sites**: as `PoolCompose.eventually_runs`, the step
obligation given that every state of a run's chosen next step `M k` has a derivation to `Lq`. -/
theorem eventually_runsE {β γ α : Type} {step : β → (β → Prop) → Prop} {Q : β → Prop} {r : γ → γ → Prop}
    (hwf : WellFounded r) {lstep : α → (α → Prop) → Prop} {Lq : α → Prop} (I : β → γ → (Nat → Option α) → Prop)
    (hI : ∀ x c f, I x c f → (∃ N, ∀ k, N ≤ k → f k = none) ∧ ∀ k a, f k = some a → Eventually lstep Lq a)
    (hstep : ∀ x c f, I x c f → ¬ Q x → ∀ M : Nat → α → Prop,
      (∀ k a, f k = some a → ¬ Lq a → lstep a (M k) ∧ ∀ b, M k b → Eventually lstep Lq b) →
      step x fun y ↦ ∃ c' f', I y c' f' ∧
        (r c' c ∨ c' = c ∧ ∃ k a b, f k = some a ∧ ¬ Lq a ∧ M k b ∧ f' = upd f k (some b))) :
    ∀ x c f, I x c f → Eventually step Q x := by
  intro x c
  induction c using hwf.induction generalizing x with
  | _ c ihc =>
    intro f hx
    obtain ⟨⟨N, hb⟩, hev⟩ := hI x c f hx
    refine funEv (fun f ↦ ∀ x, I x c f → Eventually step Q x) (fun f hevf hst x hx ↦ ?_) N f hb hev x hx
    by_cases hq : Q x
    · exact .done x hq
    have hM : ∀ k, ∃ M : α → Prop, ∀ a, f k = some a → ¬ Lq a →
        (lstep a M ∧ ∀ y, M y → Eventually lstep Lq y) ∧
        ∀ y, M y → ∀ x', I x' c (upd f k (some y)) → Eventually step Q x' := by
      intro k
      cases hk : f k with
      | none => exact ⟨fun _ ↦ True, fun a h ↦ by cases h⟩
      | some a =>
        rcases hst k a hk with hl | ⟨mid, hs, hm⟩
        · exact ⟨fun _ ↦ True, fun a' h hn ↦ by cases h; exact absurd hl hn⟩
        · exact ⟨mid, fun a' h _ ↦ by
            cases h; exact ⟨⟨hs, fun y hy ↦ (hm y hy).1⟩, fun y hy ↦ (hm y hy).2⟩⟩
    let M : Nat → α → Prop := fun k ↦ Classical.choose (hM k)
    have hMs : ∀ k a, f k = some a → ¬ Lq a → (lstep a (M k) ∧ ∀ y, M k y → Eventually lstep Lq y) ∧
        ∀ y, M k y → ∀ x', I x' c (upd f k (some y)) → Eventually step Q x' :=
      fun k ↦ Classical.choose_spec (hM k)
    refine .step x _ (hstep x c f hx hq M fun k a hk hn ↦ (hMs k a hk hn).1) ?_
    rintro y ⟨c', f', hy, hc | ⟨rfl, k, a, b, hk, hn, hb', rfl⟩⟩
    · exact ihc c' hc y f' hy
    · exact (hMs k a hk hn).2 b hb' y hy

/-- **The local state after a local step**: the step's outcome `s0`, whose memory is the thread's own bytes. -/
theorem locOf_after {σ : CState} {g : Ghost} {j : Nat} {t : Thread} {s0 : MachineState}
    (hdom : ∀ p, (s0.data.dmem.get? p).isSome ↔ ((restrictTo σ.mem (ownOf g j)).get? p).isSome) :
    locOf (σ.after j t ⟨{ s0.data with dmem := liftView σ.mem (ownOf g j) s0.data.dmem }, s0.pc⟩) g j
      { t with cpu := { s0.data with dmem := liftView σ.mem (ownOf g j) s0.data.dmem }, pc := s0.pc } = s0 := by
  have hm : restrictTo (liftView σ.mem (ownOf g j) s0.data.dmem) (ownOf g j) = s0.data.dmem := by
    refine mem_ext fun p ↦ ?_
    by_cases ho : ownOf g j p
    · rw [rget_of ho, liftView_of ho]
    · rw [rget_not ho]
      have := hdom p
      rw [rget_not ho] at this
      cases h0 : s0.data.dmem.get? p with
      | none => rfl
      | some v => rw [h0] at this; exact absurd (this.mp rfl) (by decide)
  obtain ⟨d, pc⟩ := s0
  simp only [locOf, Thread.view, CState.after] at hm ⊢
  rw [hm]

theorem le_sum_of_mem {l : List Nat} {j : Nat} (h : j ∈ l) : j ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with e | h'
    · omega
    · have := ih h'
      omega

variable [Host]

/-- A worker of the relation, by its index. -/
theorem RelP.wkAt {c : Ctx} {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (h : RelP c x ps a f)
    {d : WkD} (hd : d ∈ a.ws) : ∃ (k : Nat) (w : Wk), a.ws[k]? = some d ∧ ps.ws[k]? = some w := by
  obtain ⟨k, hk, hdk⟩ := List.getElem_of_mem hd
  have hk' : k < ps.ws.length := h.len ▸ hk
  exact ⟨k, ps.ws[k], by rw [List.getElem?_eq_getElem hk, hdk], List.getElem?_eq_getElem hk'⟩

/-- **The runs**: none past the pool's threads, each a derivation to its site. -/
theorem RelP.runs {c : Ctx} {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (h : RelP c x ps a f) :
    (∃ N, ∀ k, N ≤ k → f k = Option.none) ∧ ∀ k r, f k = some r → Eventually (lstep c.toEnv) Run.at r := by
  refine ⟨⟨(c.i0 :: a.ws.map WkD.tid).sum + 1, fun k hk ↦ ?_⟩, fun k r hk ↦ ?_⟩
  · refine (h.none k (fun e ↦ ?_) (fun d hd e ↦ ?_)).2.1
    · have := le_sum_of_mem (l := c.i0 :: a.ws.map WkD.tid) (List.mem_cons_self ..)
      omega
    · have := le_sum_of_mem (l := c.i0 :: a.ws.map WkD.tid)
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨d, hd, rfl⟩))
      omega
  · by_cases hk0 : k = c.i0
    · subst hk0
      obtain ⟨t, -, -, h1, h2⟩ := h.disp
      cases hb : x.2 c.i0
      · obtain ⟨r', hr', -, -, -, -, -, hev⟩ := h1 hb
        rw [hk] at hr'
        cases hr'
        exact hev
      · rw [(h2 hb).1] at hk
        cases hk
    · by_cases hw : ∃ d ∈ a.ws, d.tid = k
      · obtain ⟨d, hd, rfl⟩ := hw
        obtain ⟨i, w, hdi, hwi⟩ := h.wkAt hd
        obtain ⟨t, -, -, h1, h2⟩ := h.wk i d w hdi hwi
        cases hb : x.2 d.tid
        · obtain ⟨r', hr', -, -, -, -, -, hev⟩ := h1 hb
          rw [hk] at hr'
          cases hr'
          exact hev
        · rw [(h2 hb).1] at hk
          cases hk
      · rw [(h.none k hk0 fun d hd e ↦ hw ⟨d, hd, e⟩).2.1] at hk
        cases hk

/-- **`eventually_runs`' first hypothesis** for the invariant `I`. -/
theorem I_runs {c : Ctx} : ∀ x m f, I c x m f →
    (∃ N, ∀ k, N ≤ k → f k = none) ∧ ∀ k r, f k = some r → Eventually (lstep c.toEnv) Run.at r :=
  fun _ _ _ ⟨_, _, _, h, _⟩ ↦ h.runs

end

end X86.Conc.Rel
