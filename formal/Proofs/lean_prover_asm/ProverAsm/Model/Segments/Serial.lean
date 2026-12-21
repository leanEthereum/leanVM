module

public import ProverAsm.Model.Segments.Model

/-!
# The run with segments is the serial run

The serial run is `Walk` to `Stop.never` from the state `execute_once` builds. This module proves
that `execute_as` with segments returns what it returns without them (`executeAs_serial`), states
up to a relation `R` that the serial machine cannot tell apart (`Bisim`: the same head test, pc,
cursors and steps), as the merged memory differs from the serial one in what no later step or the
output reads (the order of the links, the reservations, the g-power table).

The argument is the driver's: every walk of `segments::run` is a piece of the serial run
(`prep_serial`), so the run with segments is the serial run but for its dispatches, and a dispatch
that merged leaves a state `R`-related to one the serial run reaches. That last fact is the merge's
claim (`segments.rs:1-21`), a hypothesis here (`DispatchSound`), which `dispatchSound_of_merges`
reduces to one obligation per segment: given the state the merges reached and the serial state at
the segment's first iteration, the segment's merge ends where the serial run ends its last
iteration. The fallback, a serial rerun after a failed check, is the serial run
(`executeAs_fallback`), and the result does not depend on the thread count
(`executeAs_threads`).
-/

namespace ProverAsm.Model.Segments

@[expose] public section

variable {S E C A G : Type}

/-- Two results agree: the same error, or related values. -/
def ExRel {α β : Type} (R : α → β → Prop) : Except E α → Except E β → Prop
  | .error e, .error e' => e = e'
  | .ok a, .ok b => R a b
  | _, _ => False

/-- `R` relates states that the machine `I` cannot tell apart: the same test at the loop's head,
pc and cursors, and related steps. -/
structure Bisim (I : Interp S E) (R : S → S → Prop) : Prop where
  head : ∀ {s t}, R s t → I.head s = I.head t
  pc : ∀ {s t}, R s t → I.pc s = I.pc t
  cursors : ∀ {s t}, R s t → I.cursors s = I.cursors t
  step : ∀ {s t}, R s t → ExRel R (I.step s) (I.step t)

section Walk

variable {I : Interp S E} {stop : Stop}

theorem reached_eq_of_bisim {R : S → S → Prop} (hB : Bisim I R) {s t : S} (h : R s t) :
    reached I stop s = reached I stop t := by
  cases stop <;> simp only [reached, hB.pc h, hB.cursors h]

/-- A walk from a related state ends in a related result. -/
theorem Walk.bisim {R : S → S → Prop} (hB : Bisim I R) {s : S} {r : Except E (Bool × S)}
    (h : Walk I stop s r) {s' : S} (hs : R s s') :
    ∃ r', Walk I stop s' r' ∧ ExRel (fun a b => a.1 = b.1 ∧ R a.2 b.2) r r' := by
  induction h generalizing s' with
  | halt hh => exact ⟨_, .halt (hB.head hs ▸ hh), rfl, hs⟩
  | fault hh => exact ⟨_, .fault (hB.head hs ▸ hh), rfl⟩
  | stopped hh hr =>
    exact ⟨_, .stopped (hB.head hs ▸ hh) (reached_eq_of_bisim hB hs ▸ hr), rfl, hs⟩
  | @fail s e hh hr hst =>
    have hstep := hB.step hs
    rw [hst] at hstep
    cases hst' : I.step s' with
    | error e' =>
      rw [hst'] at hstep
      exact ⟨_, .fail (hB.head hs ▸ hh) (reached_eq_of_bisim hB hs ▸ hr) hst', hstep⟩
    | ok t' => rw [hst'] at hstep; exact hstep.elim
  | @next s t r hh hr hst _ ih =>
    have hstep := hB.step hs
    rw [hst] at hstep
    cases hst' : I.step s' with
    | error e' => rw [hst'] at hstep; exact hstep.elim
    | ok t' =>
      rw [hst'] at hstep
      obtain ⟨r', hw, hrel⟩ := ih hstep
      exact ⟨r', .next (hB.head hs ▸ hh) (reached_eq_of_bisim hB hs ▸ hr) hst' hw, hrel⟩

/-- `Walk.bisim` for a walk that stops or halts. -/
theorem Walk.bisim_ok {R : S → S → Prop} (hB : Bisim I R) {s t s' : S} {b : Bool}
    (h : Walk I stop s (.ok (b, t))) (hs : R s s') :
    ∃ t', Walk I stop s' (.ok (b, t')) ∧ R t t' := by
  obtain ⟨r', hw, hrel⟩ := h.bisim hB hs
  rcases r' with e | ⟨b', t'⟩
  · exact hrel.elim
  · obtain ⟨rfl, ht⟩ := hrel
    exact ⟨t', hw, ht⟩

/-- `Walk.bisim` for a walk that fails. -/
theorem Walk.bisim_error {R : S → S → Prop} (hB : Bisim I R) {s s' : S} {e : E}
    (h : Walk I stop s (.error e)) (hs : R s s') : Walk I stop s' (.error e) := by
  obtain ⟨r', hw, hrel⟩ := h.bisim hB hs
  rcases r' with e' | ⟨b', t'⟩
  · cases hrel; exact hw
  · exact hrel.elim

/-- A walk has one result. -/
theorem Walk.det {s : S} {r r' : Except E (Bool × S)} (h : Walk I stop s r)
    (h' : Walk I stop s r') : r = r' := by
  induction h generalizing r' with
  | halt hh => cases h' <;> simp_all
  | fault hh => cases h' <;> simp_all
  | stopped hh hr => cases h' <;> simp_all
  | fail hh hr hst => cases h' <;> simp_all
  | next hh hr hst _ ih =>
    cases h' with
    | halt hh' => simp_all
    | fault hh' => simp_all
    | stopped _ hr' => simp_all
    | fail _ _ hst' => simp_all
    | next _ _ hst' hw' => rw [hst] at hst'; cases hst'; exact ih hw'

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

/-- The serial run from a related state reaches a related state. -/
theorem Reaches.bisim {R : S → S → Prop} (hB : Bisim I R) {s u s' : S} (h : Reaches I s u)
    (hs : R s s') : ∃ u', Reaches I s' u' ∧ R u u' := by
  induction h generalizing s' with
  | refl => exact ⟨s', .refl _, hs⟩
  | @step s t u hh hst _ ih =>
    have hstep := hB.step hs
    rw [hst] at hstep
    cases hst' : I.step s' with
    | error e' => rw [hst'] at hstep; exact hstep.elim
    | ok t' =>
      rw [hst'] at hstep
      obtain ⟨u', hr, hu⟩ := ih hstep
      exact ⟨u', .step (hB.head hs ▸ hh) hst' hr, hu⟩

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
from a state `v` the tests before it reached, leaves a state `R`-related to one the serial run
from `v` reaches. -/
def DispatchSound (D : Driver S E C A) (M : SegMachine S E A G) (threads : Nat)
    (R : S → S → Prop) : Prop :=
  ∀ s p n v w, prep D threads s (.ready p n v) →
    Dispatch M p (bounds n (segmentCount n threads)) (D.prepare v (reach p n)) (some w) →
    ∃ t, Reaches D.toInterp v t ∧ R w t

/-- How a pass of the loop ends, as the serial run from `t` sees it. -/
def BodySerial (I : Interp S E) (R : S → S → Prop) (t : S) : Outcome S E → Prop
  | .err e => Walk I .never t (.error e)
  | .brk u => Walk I .never t (.ok (false, u))
  | .cont w => ∃ x, Reaches I t x ∧ R w x
  | .abort => True

/-- A pass of the loop is a piece of the serial run, up to `R` after a dispatch. -/
theorem body_serial {D : Driver S E C A} {M : SegMachine S E A G} {threads : Nat}
    {R : S → S → Prop} (hR : Equivalence R) (hD : DispatchSound D M threads R) {t : S}
    {o : Outcome S E} (h : body D M threads t o) : BodySerial D.toInterp R t o := by
  obtain ⟨q, hq, ho⟩ := h
  have hs := prep_serial hq
  rcases q with o' | ⟨p, n, v⟩
  · subst ho
    rcases o with e | u | u | _
    · exact hs
    · exact hs
    · exact ⟨u, hs, hR.refl u⟩
    · trivial
  · obtain ⟨d, hd, rfl⟩ := ho
    rcases d with _ | w
    · trivial
    · obtain ⟨x, hx, hw⟩ := hD t p n v w hq hd
      exact ⟨x, hs.trans hx, hw⟩

/-- What `segments::run` returns, as the serial run from `s` sees it: its error, a final state
related to the serial run's, or a request for a serial rerun. -/
def LoopsSerial (I : Interp S E) (R : S → S → Prop) (s : S) : Except E (Option S) → Prop
  | .error e => Walk I .never s (.error e)
  | .ok (some w) => ∃ w', Walk I .never s (.ok (false, w')) ∧ R w w'
  | .ok none => True

theorem LoopsSerial.prepend {I : Interp S E} {R : S → S → Prop} {s x : S}
    {r : Except E (Option S)} (h : Reaches I s x) (hr : LoopsSerial I R x r) :
    LoopsSerial I R s r := by
  rcases r with e | _ | w
  · exact h.walk hr
  · trivial
  · obtain ⟨w', hw, hww⟩ := hr
    exact ⟨w', h.walk hw, hww⟩

/-- **`segments::run` is the serial run**, from any related state, but when it asks for a serial
rerun. -/
theorem loops_serial {D : Driver S E C A} {M : SegMachine S E A G} {threads : Nat}
    {R : S → S → Prop} (hR : Equivalence R) (hB : Bisim D.toInterp R)
    (hD : DispatchSound D M threads R) {s : S} {r : Except E (Option S)}
    (h : Loops D M threads s r) : ∀ s', R s s' → LoopsSerial D.toInterp R s' r := by
  induction h with
  | fault hw => exact fun s' hs => (hw.bisim_error hB hs).never_of_error
  | done hw =>
    intro s' hs
    obtain ⟨t', hw', ht⟩ := hw.bisim_ok hB hs
    exact ⟨t', hw'.never_of_halt, ht⟩
  | err hw hb =>
    intro s' hs
    obtain ⟨t', hw', ht⟩ := hw.bisim_ok hB hs
    exact hw'.reaches.walk ((body_serial hR hD hb).bisim_error hB ht)
  | brk hw hb =>
    intro s' hs
    obtain ⟨t', hw', ht⟩ := hw.bisim_ok hB hs
    obtain ⟨u', hu', hu⟩ := (body_serial hR hD hb).bisim_ok hB ht
    exact ⟨u', hw'.reaches.walk hu', hu⟩
  | abort => exact fun _ _ => trivial
  | cont hw hb _ ih =>
    intro s' hs
    obtain ⟨t', hw', ht⟩ := hw.bisim_ok hB hs
    obtain ⟨x, hx, hux⟩ := body_serial hR hD hb
    obtain ⟨x', hx', hxx⟩ := hx.bisim hB ht
    exact LoopsSerial.prepend (hw'.reaches.trans hx') (ih x' (hR.trans hux hxx))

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

/-- **`execute_as` with segments is the serial run**: it returns the serial run's error, or a state
`R`-related to the serial run's final state. -/
theorem executeAs_serial {D : Driver S E C A} {M : SegMachine S E A G} {threads : Nat}
    {R : S → S → Prop} (hR : Equivalence R) (hB : Bisim D.toInterp R)
    (hD : DispatchSound D M threads R) {s0 : S} {r : Except E S}
    (h : ExecuteAs D M threads true s0 r) :
    ∃ r', Walk D.toInterp .never s0 (r'.map (false, ·)) ∧ ExRel R r r' := by
  obtain ⟨o, ho, hr⟩ := h
  have hs := loops_serial hR hB hD ho s0 (hR.refl s0)
  rcases o with e | _ | t
  · subst hr; exact ⟨.error e, hs, rfl⟩
  · refine ⟨r, executeAs_false_iff.mp ⟨_, hr, ?_⟩, ?_⟩
    · rcases r with e | t <;> rfl
    · rcases r with e | t
      · rfl
      · exact hR.refl t
  · subst hr
    obtain ⟨w', hw, hww⟩ := hs
    exact ⟨.ok w', hw, hww⟩

/-- **The thread count does not change the result**, up to `R`. -/
theorem executeAs_threads {D : Driver S E C A} {M : SegMachine S E A G} {t1 t2 : Nat}
    {R : S → S → Prop} (hR : Equivalence R) (hB : Bisim D.toInterp R)
    (hD1 : DispatchSound D M t1 R) (hD2 : DispatchSound D M t2 R) {s0 : S} {r1 r2 : Except E S}
    (h1 : ExecuteAs D M t1 true s0 r1) (h2 : ExecuteAs D M t2 true s0 r2) : ExRel R r1 r2 := by
  obtain ⟨r1', hw1, hr1⟩ := executeAs_serial hR hB hD1 h1
  obtain ⟨r2', hw2, hr2⟩ := executeAs_serial hR hB hD2 h2
  have heq := hw1.det hw2
  rcases r1 with e1 | x1 <;> rcases r1' with e1' | y1 <;> rcases r2 with e2 | x2 <;>
    rcases r2' with e2' | y2 <;>
    simp only [ExRel, Except.map, Except.error.injEq, Except.ok.injEq, Prod.mk.injEq,
      reduceCtorEq, true_and] at hr1 hr2 heq ⊢
  · exact hr1.trans (heq.trans hr2.symm)
  · subst heq; exact hR.trans hr1 (hR.symm hr2)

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
private theorem RunSegs.length {M : SegMachine S E A G} {p : Prediction A} {bs : List Nat}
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

/-- **The merge's claim, segment by segment.** `Inv p n gs c m t` relates the state `m` that the
merges of the first `c` of the outs `gs` reached to the serial state `t` at segment `c`'s first
iteration. If the segments' runs relate their memory to the state they started from (`start`), a
segment's merge ends where the serial run ends the segment's last iteration (`step`), and the
rows appended after the last merge give a state related to the serial one (`fin`), then every
merged dispatch is sound. -/
theorem dispatchSound_of_merges {D : Driver S E C A} {M : SegMachine S E A G} {threads : Nat}
    {R : S → S → Prop} (Inv : Prediction A → Nat → List G → Nat → S → S → Prop)
    (start : ∀ s p n v s' gs, prep D threads s (.ready p n v) →
      RunSegs M p (bounds n (segmentCount n threads)) 0 (D.prepare v (reach p n))
        (some (s', gs)) → Inv p n gs 0 s' v)
    (step : ∀ p n gs c m t g m', Inv p n gs c m t → gs[c]? = some g →
      M.merge m g p (bound n (segmentCount n threads) (c + 1))
        (Nat.beq (c + 1) (segmentCount n threads)) = some m' →
      ∃ t', Walk D.toInterp (p.stop (bound n (segmentCount n threads) (c + 1))) t
        (.ok (true, t')) ∧ Inv p n gs (c + 1) m' t')
    (fin : ∀ p n gs m t, Inv p n gs gs.length m t → R (M.finish m gs) t) :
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
      obtain ⟨t'', hr, hi⟩ := mergeAll_serial (Inv p n gs) (step p n gs) hlen gs 0 s' v m''
        (start s p n v s' gs hq hrs) (List.drop_zero) hm
      rw [Nat.zero_add] at hi
      exact ⟨t'', hr, fin p n gs m'' t'' hi⟩

end

end ProverAsm.Model.Segments
