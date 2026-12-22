module

public import ProverAsm.Model.Segments.Serial
public import ProverAsm.Model.Segments.Bounds
public import ProverAsm.Model.Segments.Exec

/-!
# What a dispatch starts from

The tests before a dispatch (`prep`, `segments.rs:200-245`) leave facts the merge's claim rests
on. `prep_ready`: when they lead to a dispatch of the loop predicted by `p` from `v`, the serial run
went from the pass's start through iteration 2's start, where `p` was predicted (`p.at2`), to `v`;
the dispatch's test held (`qualifies`); `v` is iteration `FIRST`'s predicted start, with its
predicted arguments in memory (`argsHold`); and memory holds nothing about the segments' own cells
that a segment would not see (`unseenIsEmpty`).

Over `walk::<Mem>` (`execDriver`), the serial run never lowering `next_free` (`Arms`), the cells two
segments own are then disjoint (`ready_owns_disjoint`): what the raw `SendPtr` writes of
`cell_ptr` (`segments.rs:273`) need.
-/

namespace ProverAsm.Model.Segments

@[expose] public section

variable {S E C A G : Type}

/-- Where `walkThen` leads: out of the pass on an error or a halt, or to `k` from a state the
serial run reaches. -/
theorem walkThen_cases {I : Interp S E} {stop : Stop} {s : S} {k : S → Prep S E A → Prop}
    {q : Prep S E A} (h : walkThen I stop s k q) :
    (∃ e, q = .exit (.err e)) ∨ (∃ t, q = .exit (.brk t)) ∨
      ∃ t, Walk I stop s (.ok (true, t)) ∧ k t q := by
  obtain ⟨r, hw, hq⟩ := h
  rcases r with e | ⟨_ | _, t⟩
  · exact .inl ⟨e, hq⟩
  · exact .inr (.inl ⟨t, hq⟩)
  · exact .inr (.inr ⟨t, hw, hq⟩)

/-- Where the checked iterations lead: out of the pass, or to `k` from a state the serial run
reaches, which, if some iteration was checked, is the last one's predicted start with its
predicted arguments. -/
theorem checks_cases {D : Driver S E C A} {p : Prediction A} {k : S → Prep S E A → Prop} :
    ∀ (ks : List Nat) (u : S) (q : Prep S E A), checks D p k ks u q →
      (∃ o, q = .exit o) ∨
        ∃ v, Reaches D.toInterp u v ∧ k v q ∧
          ∀ h : ks ≠ [], D.startOf v = p.start (ks.getLast h) ∧
            D.argsHold v p (ks.getLast h) = true
  | [], u, q, h => .inr ⟨u, .refl u, h, fun h ↦ (h rfl).elim⟩
  | i :: is, u, q, h => by
    rcases walkThen_cases h with ⟨e, rfl⟩ | ⟨t, rfl⟩ | ⟨t, hw, ht⟩
    · exact .inl ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩
    · split at ht
      · rename_i hc
        cases is with
        | nil =>
          rw [checks] at ht
          exact .inr ⟨t, hw.reaches, ht, fun _ ↦ by simpa only [List.getLast_singleton] using hc⟩
        | cons j js =>
          rcases checks_cases (j :: js) t q ht with ho | ⟨v, hr, hk, hl⟩
          · exact .inl ho
          · refine .inr ⟨v, hw.reaches.trans hr, hk, fun _ ↦ ?_⟩
            simpa only [List.getLast_cons_cons] using hl (List.cons_ne_nil j js)
      · exact .inl ⟨_, ht⟩

/-- `predict` keeps the start of iteration 2 it is given. -/
theorem predict_at2 {pc stream : Nat} {at1 : Start} {len : Nat} {at2 : Start}
    {args : Option (List A)} {p : Prediction A} (h : predict pc stream at1 len at2 args = some p) :
    p.at2 = at2 := by
  unfold predict at h
  split at h
  · cases h
  · split at h
    · cases h
    · dsimp only at h
      split at h
      · cases h
      · rcases args with _ | args
        · cases h
        · simp only [Option.map_some, Option.some.injEq] at h
          rw [← h]

/-- **What a dispatch starts from.** When the tests of a pass from `s` lead to a dispatch of the
loop predicted by `p`, whose stream has `n` entries, from `v`: the serial run goes from `s` through
`u`, iteration 2's start, which `p` predicts from, to `v`; the dispatch's test held, for the heap's
start `D.nextFree s` when the loop started; `v` is iteration `FIRST`'s predicted start with its
predicted arguments; and `unseenIsEmpty` held. -/
theorem prep_ready {D : Driver S E C A} {threads : Nat} {s : S} {p : Prediction A} {n : Nat}
    {v : S} (h : prep D threads s (.ready p n v)) :
    ∃ u heap0, Reaches D.toInterp s u ∧ Reaches D.toInterp u v ∧ p.at2 = D.startOf u ∧
      qualifies p n (D.nextFree s) heap0 (segmentCount n threads) D.maxCells = true ∧
      D.startOf v = p.start firstIter ∧ D.argsHold v p firstIter = true ∧
      D.unseenIsEmpty v p (bounds n (segmentCount n threads)) = true := by
  unfold prep at h
  split at h
  · exact h.elim
  · rcases walkThen_cases h with ⟨e, he⟩ | ⟨t, ht⟩ | ⟨t, hw, ht⟩
    · cases he
    · cases ht
    simp only [] at ht
    split at ht
    · cases ht
    rcases walkThen_cases ht with ⟨e, he⟩ | ⟨u, hu⟩ | ⟨u, hwu, hu⟩
    · cases he
    · cases hu
    split at hu
    · cases hu
    · rename_i p' hp
      split at hu
      · cases hu
      · rename_i hq
        rcases checks_cases _ u _ hu with ⟨o, ho⟩ | ⟨v', hr, hk, hl⟩
        · cases ho
        · split at hk
          · rename_i hun
            simp only [Prep.ready.injEq] at hk
            obtain ⟨rfl, rfl, rfl⟩ := hk
            have hlast := hl (by decide)
            refine ⟨u, _, hw.reaches.trans hwu.reaches, hr, predict_at2 hp,
              by simpa using hq, hlast.1, hlast.2, hun⟩
          · cases hk

/-! ## Over `walk::<Mem>` -/

open ProverAsm.Model.Execute (WalkState Plan GPowTable LawfulGPowTable Arms)

variable {T : Type} [GPowTable T] [LawfulGPowTable T]

/-- **The segments' own cells are disjoint** over `walk::<Mem>`: for a dispatch the tests lead
to, iterations `a..b` and `c..d`, with `b ≤ c ≤ d ≤ n`, own no common cell. -/
theorem ready_owns_disjoint (Ar : Arms T) {plan : Plan} {threads : Nat} {s v : WalkState T}
    {p : Prediction Arg} {n : Nat} (h : prep (execDriver plan) threads s (.ready p n v))
    {a b c d x : Nat} (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ n) (h1 : p.Owns a b x)
    (h2 : p.Owns c d x) : False := by
  obtain ⟨u, _, hsu, _, hat2, hq, _⟩ := prep_ready h
  obtain ⟨hsegs, hres, _, _⟩ := qualifies_eq_true.mp hq
  have hnf : s.2.1.nextFree ≤ p.at2.nextFree := by
    rw [hat2]
    exact Reaches.nextFree_le Ar hsu
  have hn : 3 ≤ n := by
    have := segmentCount_le n threads
    simp only [firstIter, minIterations] at this
    omega
  exact Prediction.owns_disjoint hres hnf hn hbc hcd hd h1 h2

end

end ProverAsm.Model.Segments
