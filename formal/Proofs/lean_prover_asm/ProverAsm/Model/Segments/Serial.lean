module

public import ProverAsm.Model.Segments.Model

/-!
# The run with segments as pieces of the serial run

The serial run is `Walk` to `Stop.never` from the state `execute_once` builds. Every walk of
`segments::run` is a piece of it: a walk that stops, a serial piece (`Walk.reaches`, `Reaches`), a
walk that halts or fails, the serial run's own (`Walk.never_of_halt`, `Walk.never_of_error`); and
the tests before a dispatch are such pieces (`prep_serial`). So the run with segments is the
serial run but for its dispatches, whose claim (`segments.rs:1-21`) is a hypothesis
(`DispatchSound`): a merged dispatch leaves a state `R`-related to one the serial run reaches.
`dispatchSound_of_merges` reduces it to one obligation per segment: given the state the merges
reached and the serial state at the segment's first iteration, the segment's merge ends where the
serial run ends its last iteration. The fallback, a serial rerun after a failed check, is the
serial run (`executeAs_fallback`). `ProverAsm.Model.Segments.Bisim` composes these against the
statement's executor.
-/

namespace ProverAsm.Model.Segments

@[expose] public section

variable {S E C A G : Type}

section Walk

variable {I : Interp S E} {stop : Stop}

/-- The serial run passes through the state where a walk stopped. -/
theorem Walk.reaches {s t : S} (h : Walk I stop s (.ok (true, t))) : Reaches I s t := by
  generalize hr : (Except.ok (true, t) : Except E (Bool × S)) = r at h
  induction h with
  | halt => cases hr
  | fault => cases hr
  | stopped => cases hr; exact .refl _
  | fail => cases hr
  | next hh _ hst _ ih => exact .step hh hst (ih hr)

/-- A walk that halts or fails is the serial run's. -/
theorem Walk.never_of {s : S} {r : Except E (Bool × S)} (h : Walk I stop s r)
    (hr : ∀ t, r ≠ .ok (true, t)) : Walk I .never s r := by
  induction h with
  | halt hh => exact .halt hh
  | fault hh => exact .fault hh
  | stopped _ _ => exact (hr _ rfl).elim
  | fail hh _ hst => exact .fail hh rfl hst
  | next hh _ hst _ ih => exact .next hh rfl hst (ih hr)

/-- A walk that halts is the serial run's. -/
theorem Walk.never_of_halt {s t : S} (h : Walk I stop s (.ok (false, t))) :
    Walk I .never s (.ok (false, t)) :=
  h.never_of fun _ h => by cases h

/-- A walk that fails is the serial run's. -/
theorem Walk.never_of_error {s : S} {e : E} (h : Walk I stop s (.error e)) :
    Walk I .never s (.error e) :=
  h.never_of fun _ h => by cases h

/-- The serial run never stops early. -/
theorem Walk.never_not_stopped {s t : S} (h : Walk I .never s (.ok (true, t))) : False := by
  generalize hr : (Except.ok (true, t) : Except E (Bool × S)) = r at h
  induction h with
  | halt => cases hr
  | fault => cases hr
  | stopped _ hst => cases hst
  | fail => cases hr
  | next _ _ _ _ ih => exact ih hr

/-- The serial run from `s` is the serial run from a state it reaches. -/
theorem Reaches.walk {s t : S} {r : Except E (Bool × S)} (h : Reaches I s t)
    (hw : Walk I .never t r) : Walk I .never s r := by
  induction h with
  | refl => exact hw
  | step hh hst _ ih => exact .next hh rfl hst (ih hw)

theorem Reaches.trans {s t u : S} (h : Reaches I s t) (h' : Reaches I t u) : Reaches I s u := by
  induction h with
  | refl => exact h'
  | step hh hst _ ih => exact .step hh hst (ih h')

end Walk

/-- Where the tests before a dispatch lead, as the serial run from `s` sees it: an error or a halt
is the serial run's, and a state they go on from is one the serial run reaches. -/
def PrepSerial (I : Interp S E) (s : S) : Prep S E A → Prop
  | .exit (.err e) => Walk I .never s (.error e)
  | .exit (.brk t) => Walk I .never s (.ok (false, t))
  | .exit (.cont t) => Reaches I s t
  | .exit .abort => False
  | .ready _ _ v => Reaches I s v

section Prep

variable {I : Interp S E}

theorem PrepSerial.prepend {s t : S} {q : Prep S E A} (h : Reaches I s t)
    (hq : PrepSerial I t q) : PrepSerial I s q := by
  rcases q with (e | u | u | _) | ⟨p, n, v⟩
  · exact h.walk hq
  · exact h.walk hq
  · exact h.trans hq
  · exact hq.elim
  · exact h.trans hq

theorem walkThen_serial {stop : Stop} {s : S} {k : S → Prep S E A → Prop} {q : Prep S E A}
    (hk : ∀ t q, k t q → PrepSerial I t q) (h : walkThen I stop s k q) : PrepSerial I s q := by
  obtain ⟨r, hw, hq⟩ := h
  rcases r with e | ⟨_ | _, t⟩
  · subst hq; exact hw.never_of_error
  · subst hq; exact hw.never_of_halt
  · exact PrepSerial.prepend hw.reaches (hk t q hq)

theorem checks_serial {D : Driver S E C A} {p : Prediction A} {k : S → Prep S E A → Prop}
    (hk : ∀ t q, k t q → PrepSerial D.toInterp t q) :
    ∀ (ks : List Nat) (s : S) (q : Prep S E A), checks D p k ks s q →
      PrepSerial D.toInterp s q
  | [], s, q, h => hk s q h
  | i :: ks, s, q, h => walkThen_serial (fun t q ht => by
      split at ht
      · exact checks_serial hk ks t q ht
      · subst ht
        exact .refl t) h

/-- **The tests before a dispatch are pieces of the serial run.** -/
theorem prep_serial {D : Driver S E C A} {threads : Nat} {s : S} {q : Prep S E A}
    (h : prep D threads s q) : PrepSerial D.toInterp s q := by
  unfold prep at h
  split at h
  · exact h.elim
  · refine walkThen_serial (fun t q ht => ?_) h
    dsimp only at ht
    split at ht
    · subst ht; exact .refl t
    refine walkThen_serial (fun u q hu => ?_) ht
    split at hu
    · subst hu; exact .refl u
    · split at hu
      · subst hu; exact .refl u
      · refine checks_serial (fun v q hv => ?_) _ u q hu
        split at hv
        · subst hv; exact .refl v
        · subst hv; exact .refl v

end Prep

/-- **The merge's claim** (`segments.rs:1-21`), as the driver needs it: a dispatch that merged,
from a state `v` the tests before it reached, leaves a state `w` such that `R v w t` for a state
`t` the serial run from `v` reaches. -/
def DispatchSound (D : Driver S E C A) (M : SegMachine S E A G) (threads : Nat)
    (R : S → S → S → Prop) : Prop :=
  ∀ s p n v w, prep D threads s (.ready p n v) →
    Dispatch M p (bounds n (segmentCount n threads)) (D.prepare v (reach p n)) (some w) →
    ∃ t, Reaches D.toInterp v t ∧ R v w t

/-- `execute_as` without segments is the serial run. -/
theorem executeAs_false_iff {D : Driver S E C A} {M : SegMachine S E A G} {threads : Nat}
    {s0 : S} {r : Except E S} :
    ExecuteAs D M threads false s0 r ↔ Walk D.toInterp .never s0 (r.map (false, ·)) := by
  constructor
  · rintro ⟨o, hon, ho⟩
    simp only [ExecuteOnce, Bool.false_eq_true, ↓reduceIte] at hon
    obtain ⟨w, hw, rfl⟩ := hon
    rcases w with e | ⟨_ | _, t⟩
    · subst ho; exact hw
    · subst ho; exact hw
    · exact hw.never_not_stopped.elim
  · intro h
    refine ⟨r.map some, ⟨r.map (false, ·), h, ?_⟩, ?_⟩
    · rcases r with e | t <;> rfl
    · rcases r with e | t <;> rfl

/-- **The fallback is the serial run**: when a segment's check failed, `execute_as` returns the
serial run's result. -/
theorem executeAs_fallback {D : Driver S E C A} {M : SegMachine S E A G} {threads : Nat}
    {s0 : S} {r : Except E S} (hf : ExecuteOnce D M threads true s0 (.ok none))
    (h : Walk D.toInterp .never s0 (r.map (false, ·))) : ExecuteAs D M threads true s0 r := by
  refine ⟨.ok none, hf, ?_⟩
  show ExecuteOnce D M threads false s0 (r.map some)
  exact ⟨r.map (false, ·), h, by rcases r with e | t <;> rfl⟩

/-- The merges of the outs `gs`, from segment `c`, as the serial run sees them, given an
obligation per segment. -/
private theorem mergeAll_serial {D : Driver S E C A} {M : SegMachine S E A G} {p : Prediction A}
    {n segs : Nat} {gs : List G} (Inv : Nat → S → S → Prop)
    (step : ∀ c m t g m', Inv c m t → gs[c]? = some g →
      M.merge m g p (bound n segs (c + 1)) (Nat.beq (c + 1) segs) = some m' →
      ∃ t', Walk D.toInterp (p.stop (bound n segs (c + 1))) t (.ok (true, t')) ∧
        Inv (c + 1) m' t')
    (hlen : gs.length = segs) :
    ∀ (rest : List G) (c : Nat) (m t m'' : S), Inv c m t → gs.drop c = rest →
      mergeAll M p (bounds n segs) segs c m rest = some m'' →
      ∃ t'', Reaches D.toInterp t t'' ∧ Inv (c + rest.length) m'' t''
  | [], c, m, t, m'', hi, _, hm => by
    simp only [mergeAll, Option.some.injEq] at hm
    subst hm
    exact ⟨t, .refl t, hi⟩
  | g :: rest, c, m, t, m'', hi, hd, hm => by
    simp only [mergeAll, Option.bind_eq_some_iff] at hm
    obtain ⟨m', hm', hrest⟩ := hm
    have hc : c < gs.length := by
      have := congrArg List.length hd
      simp only [List.length_drop, List.length_cons] at this
      omega
    have hg : gs[c]? = some g := by
      have := congrArg (·[0]?) hd
      simpa only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] using this
    have hb : (bounds n segs).getD (c + 1) 0 = bound n segs (c + 1) := by
      simp only [bounds, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by omega : c + 1 < segs + 1), Option.map_some, Option.getD_some]
    rw [hb] at hm'
    obtain ⟨t', hw, hi'⟩ := step c m t g m' hi hg hm'
    have hd' : gs.drop (c + 1) = rest := by
      rw [← List.tail_drop, hd, List.tail_cons]
    obtain ⟨t'', hr, hi''⟩ := mergeAll_serial Inv step hlen rest (c + 1) m' t' m'' hi' hd' hrest
    have hl : c + (g :: rest).length = c + 1 + rest.length := by
      simp only [List.length_cons]; omega
    rw [hl]
    exact ⟨t'', hw.reaches.trans hr, hi''⟩

/-- The segments' outs number the bounds' gaps. -/
theorem RunSegs.length {M : SegMachine S E A G} {p : Prediction A} {bs : List Nat}
    {c : Nat} {s s' : S} {gs : List G} (h : RunSegs M p bs c s (some (s', gs))) :
    gs.length = bs.length - (c + 1) := by
  generalize hx : (some (s', gs) : Option (S × List G)) = x at h
  induction h generalizing s' gs with
  | done hle =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨_, rfl⟩ := hx
    simp only [List.length_nil]
    omega
  | failed => cases hx
  | @ran c _ _ g _ rest hlt _ _ _ ih =>
    rcases rest with _ | ⟨s'', gs'⟩
    · cases hx
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      have := ih rfl
      simp only [List.length_cons]
      omega

theorem bounds_length (n segs : Nat) : (bounds n segs).length = segs + 1 := by
  simp only [bounds, List.length_map, List.length_range]

/-- **The merge's claim, segment by segment.** `Inv v p n gs c m t` relates the state `m` that the
merges of the first `c` of the outs `gs` reached to the serial state `t` at segment `c`'s first
iteration, for the dispatch from `v`. If the segments' runs relate their memory to the state they
started from (`start`), a
segment's merge ends where the serial run ends the segment's last iteration (`step`), and the
rows appended after the last merge give a state related to the serial one (`fin`), then every
merged dispatch is sound. -/
theorem dispatchSound_of_merges {D : Driver S E C A} {M : SegMachine S E A G} {threads : Nat}
    {R : S → S → S → Prop} (Inv : S → Prediction A → Nat → List G → Nat → S → S → Prop)
    (start : ∀ s p n v s' gs, prep D threads s (.ready p n v) →
      RunSegs M p (bounds n (segmentCount n threads)) 0 (D.prepare v (reach p n))
        (some (s', gs)) → Inv v p n gs 0 s' v)
    (step : ∀ v p n gs c m t g m', Inv v p n gs c m t → gs[c]? = some g →
      M.merge m g p (bound n (segmentCount n threads) (c + 1))
        (Nat.beq (c + 1) (segmentCount n threads)) = some m' →
      ∃ t', Walk D.toInterp (p.stop (bound n (segmentCount n threads) (c + 1))) t
        (.ok (true, t')) ∧ Inv v p n gs (c + 1) m' t')
    (fin : ∀ v p n gs m t, Inv v p n gs gs.length m t → R v (M.finish m gs) t) :
    DispatchSound D M threads R := by
  intro s p n v w hq hd
  generalize hw : (some w : Option S) = d at hd
  cases hd with
  | failed => cases hw
  | @ran s' gs hrs =>
    have hlen : gs.length = segmentCount n threads := by
      rw [hrs.length, bounds_length]; omega
    rw [bounds_length, Nat.add_sub_cancel] at hw
    cases hm : mergeAll M p (bounds n (segmentCount n threads)) (segmentCount n threads) 0 s' gs
      with
    | none => rw [hm] at hw; cases hw
    | some m'' =>
      rw [hm, Option.map_some, Option.some.injEq] at hw
      subst hw
      obtain ⟨t'', hr, hi⟩ := mergeAll_serial (Inv v p n gs) (step v p n gs) hlen gs 0 s' v m''
        (start s p n v s' gs hq hrs) (List.drop_zero) hm
      rw [Nat.zero_add] at hi
      exact ⟨t'', hr, fin v p n gs m'' t'' hi⟩

/-- **`dispatchSound_of_merges` from good starts**: where the merges follow the serial run from
dispatch starts `v` with `Good v`, a merged dispatch is sound at good starts. -/
theorem dispatchSound_of_merges_of {D : Driver S E C A} {M : SegMachine S E A G} {threads : Nat}
    {R : S → S → S → Prop} (Good : S → Prop)
    (Inv : S → Prediction A → Nat → List G → Nat → S → S → Prop)
    (start : ∀ s p n v s' gs, Good v → prep D threads s (.ready p n v) →
      RunSegs M p (bounds n (segmentCount n threads)) 0 (D.prepare v (reach p n))
        (some (s', gs)) → Inv v p n gs 0 s' v)
    (step : ∀ v p n gs c m t g m', Good v → Inv v p n gs c m t → gs[c]? = some g →
      M.merge m g p (bound n (segmentCount n threads) (c + 1))
        (Nat.beq (c + 1) (segmentCount n threads)) = some m' →
      ∃ t', Walk D.toInterp (p.stop (bound n (segmentCount n threads) (c + 1))) t
        (.ok (true, t')) ∧ Inv v p n gs (c + 1) m' t')
    (fin : ∀ v p n gs m t, Good v → Inv v p n gs gs.length m t → R v (M.finish m gs) t) :
    DispatchSound D M threads fun v w t ↦ Good v → R v w t := by
  intro s p n v w hq hd
  by_cases hg : Good v
  case neg => exact ⟨v, .refl v, fun h ↦ absurd h hg⟩
  generalize hw : (some w : Option S) = d at hd
  cases hd with
  | failed => cases hw
  | @ran s' gs hrs =>
    have hlen : gs.length = segmentCount n threads := by
      rw [hrs.length, bounds_length]; omega
    rw [bounds_length, Nat.add_sub_cancel] at hw
    cases hm : mergeAll M p (bounds n (segmentCount n threads)) (segmentCount n threads) 0 s' gs
      with
    | none => rw [hm] at hw; cases hw
    | some m'' =>
      rw [hm, Option.map_some, Option.some.injEq] at hw
      subst hw
      obtain ⟨t'', hr, hi⟩ := mergeAll_serial (Inv v p n gs) (step v p n gs · · · · · hg) hlen gs
        0 s' v m'' (start s p n v s' gs hg hq hrs) (List.drop_zero) hm
      rw [Nat.zero_add] at hi
      exact ⟨t'', hr, fun _ ↦ fin v p n gs m'' t'' hg hi⟩

end

end ProverAsm.Model.Segments
