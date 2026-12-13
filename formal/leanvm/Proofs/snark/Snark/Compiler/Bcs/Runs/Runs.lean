/-
  Snark.Compiler.Bcs.Runs.Runs

  Runs of the compiled verifier and of verifier programs, for the knowledge soundness of the
  Fiat-Shamir transform in the two-oracle model: extracted runs of sequences, their histories and
  roots, programs past a prefix without commitments, and the experiment in two stages.
-/

module

public import Snark.Extraction.Committed
public import Snark.Rom.Replay
public import Snark.Rom.Bridge
public import Theory.Snark.Compiler.Cost
public import Snark.Rom.Potential
public import Snark.Extraction.Merkle

/-!
# Runs of the compiled verifier

* `xrun_bind`, `xrun_after`, `xrun_rootsInv`, `xrun_append_hist`: the extracted run of a
  sequence is the runs of its parts; its history is a history of the program returning its
  value, with well-shaped words; its roots are its history's commitments; and it extends the
  history it starts from by the same events.
* `after_extractedHistory`, `extractedFrom_eq`: an accepted proof's extracted history is an
  accepting history of the program, and from a root it is the root then that history.
* `reachable_drop`, `after_drop`, `esc_drop`, `boundary_drop`: past a prefix without
  commitments, a program's reachable histories, nodes, escape probabilities and boundaries are
  its node's.
* `reachable_of_after_reads`, `boundary_map_read`, `grindBits_map_read`, `commits_map_read`:
  a history of reads is reachable, a boundary without proof of work, and commits nothing.
* `grindBits_le_of_reachable`: a reachable history ends with one of the program's proofs of work.
* `commits_length_le_of_costs`: a history of a program of cost `n` commits at most `n / 2` times.
* `keysCover_lookH`, `committedWord_eq`: the hash inputs of a log cover its answers; the word read
  from the hash answers of a prefix of the log is the word extracted from the whole log, when no
  entry past the prefix answers the root.
* `logged2`: the logged experiment in two stages, the adversary's log then the verifier's.
-/

namespace Snark.Rom

open Common.Parameters Common Common.KeccakHash Iop Common.Transcript
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/- The enumerations of `Digest256` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## Extracted runs -/

section XRun

variable (H : Bytes → Option Digest256) (F : KeccakState → Option KeccakState)

/-- **The extracted run of a sequence** is the extracted run of its first part, then of the
second from where the first stopped. -/
theorem xrun_bind {α β : Type} (f : α → VerifierProgram β) :
    ∀ (p : VerifierProgram α) (s : VerifierProgramState) (h : List Ev),
      xrun H F (p.bind f) s h = (xrun H F p s h).bind fun r ↦ xrun H F (f r.1) r.2.1 r.2.2
  | .ret a, s, h => rfl
  | .fail, s, h => rfl
  | .read k, s, h => by
    simp only [VerifierProgram.bind, xrun]
    split
    · rcases Common.Transcript.absorb (m := Option) F s.sponge _ _ with _ | sp
      · rfl
      · exact xrun_bind f _ _ _
    · rfl
  | .sample k, s, h => by
    simp only [VerifierProgram.bind, xrun]
    rcases squeeze (m := Option) F s.sponge with _ | r
    · rfl
    · exact xrun_bind f _ _ _
  | .grind bits k, s, h => by
    simp only [VerifierProgram.bind, xrun]
    split
    · rcases absorbNonce (m := Option) F s.sponge _ with _ | r
      · rfl
      · simp only [Option.bind_some]
        split
        · exact xrun_bind f _ _ _
        · rfl
    · rfl
  | .commit height width row k, s, h => by
    simp only [VerifierProgram.bind, xrun]
    split
    · split
      · rcases Common.Transcript.absorb (m := Option) F s.sponge _ _ with _ | sp0
        · rfl
        · simp only [Option.bind_some]
          rcases Common.Transcript.absorb (m := Option) F sp0 _ _ with _ | sp1
          · rfl
          · exact xrun_bind f _ _ _
      · rfl
    · rfl
  | .query i ps k, s, h => by
    simp only [VerifierProgram.bind, xrun]
    split
    · split
      · exact xrun_bind f _ _ _
      · rfl
    · rfl

/-- **The roots of an extracted run are its history's commitments**, the words extracted under
the roots, for a program whose commitments' rows fit their leaves. -/
theorem xrun_rootsInv {α : Type} :
    ∀ (p : VerifierProgram α) (s : VerifierProgramState) (h : List Ev) {a : α} {s' :
        VerifierProgramState} {h' : List Ev},
      RowsFit p → RootsInv H s.roots h → xrun H F p s h = some (a, s', h') →
        RootsInv H s'.roots h'
  | .ret a, s, h, _, _, _, _, hR, hr => by
    simp only [xrun, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, rfl, rfl⟩ := hr
    exact hR
  | .fail, s, h, _, _, _, _, _, hr => by simp [xrun] at hr
  | .read k, s, h, _, _, _, hfit, hR, hr => by
    simp only [xrun] at hr
    split at hr
    · rename_i x rest hs _
      simp only [Option.bind_eq_some_iff] at hr
      obtain ⟨sp, -, hr⟩ := hr
      refine xrun_rootsInv (k x) _ _ ?_ ?_ hr
      · exact RowsFit.of_after hfit (h := [Ev.read x]) (by simp [VerifierProgram.after])
      · exact rootsInv_append_read hR x
    · simp at hr
  | .sample k, s, h, _, _, _, hfit, hR, hr => by
    simp only [xrun, Option.bind_eq_some_iff] at hr
    obtain ⟨r, -, hr⟩ := hr
    refine xrun_rootsInv (k r.1) _ _ ?_ ?_ hr
    · exact RowsFit.of_after hfit (h := [Ev.sample r.1]) (by simp [VerifierProgram.after])
    · exact rootsInv_append_sample hR _
  | .grind bits k, s, h, _, _, _, hfit, hR, hr => by
    simp only [xrun] at hr
    split at hr
    · simp only [Option.bind_eq_some_iff] at hr
      obtain ⟨r, -, hr⟩ := hr
      split at hr
      · refine xrun_rootsInv k _ _ ?_ ?_ hr
        · exact RowsFit.of_after hfit (h := [Ev.grind bits]) (by simp [VerifierProgram.after])
        · exact rootsInv_append_grind hR bits
      · simp at hr
    · simp at hr
  | .commit height width row k, s, h, _, _, _, hfit, hR, hr => by
    simp only [xrun] at hr
    split at hr
    · split at hr
      · simp only [Option.bind_eq_some_iff] at hr
        obtain ⟨sp0, -, sp1, -, hr⟩ := hr
        refine xrun_rootsInv k _ _ ?_ ?_ hr
        · exact RowsFit.of_after hfit (h := [Ev.commit height width fun _ ↦ []])
            (by simp [VerifierProgram.after])
        · exact rootsInv_append_commit hR _ height (hfit [] height width row k rfl)
      · simp at hr
    · simp at hr
  | .query i ps k, s, h, _, _, _, hfit, hR, hr => by
    simp only [xrun] at hr
    split at hr
    · split at hr
      · next openings rest ho =>
        refine xrun_rootsInv (k (openings.map (·.leaf))) _ _ ?_ ?_ hr
        · exact RowsFit.of_after hfit (h := [Ev.query (openings.map (·.leaf))])
            (by simp [VerifierProgram.after])
        · exact rootsInv_append_query hR _
      · simp at hr
    · simp at hr

/-- **The extracted history of a compiled run is a run of the program**: it extends the
starting history by a history along which the program returns the run's value, and every
commitment in it holds a well-shaped word. -/
theorem xrun_after {α : Type} :
    ∀ (p : VerifierProgram α) (s : VerifierProgramState) (h : List Ev) {a : α} {s' :
        VerifierProgramState} {hist : List Ev},
      xrun H F p s h = some (a, s', hist) →
        ∃ l, hist = h ++ l ∧ p.after l = some (.ret a) ∧
          ∀ ht w W, Ev.commit ht w W ∈ l → WellShaped w W
  | .ret a, s, h, _, _, _, hr => by
    simp only [xrun, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, -, rfl⟩ := hr
    exact ⟨[], by simp, rfl, by simp⟩
  | .fail, s, h, _, _, _, hr => by simp [xrun] at hr
  | .read k, s, h, _, _, _, hr => by
    simp only [xrun] at hr
    split at hr
    · simp only [Option.bind_eq_some_iff] at hr
      obtain ⟨_, _, hr⟩ := hr
      obtain ⟨l, rfl, hl, hw⟩ := xrun_after _ _ _ hr
      refine ⟨_ :: l, List.append_assoc _ _ _, by simpa [VerifierProgram.after] using hl, ?_⟩
      intro ht w W hm
      simp only [List.mem_cons, reduceCtorEq, false_or] at hm
      exact hw _ _ _ hm
    · simp at hr
  | .sample k, s, h, _, _, _, hr => by
    simp only [xrun, Option.bind_eq_some_iff] at hr
    obtain ⟨_, _, hr⟩ := hr
    obtain ⟨l, rfl, hl, hw⟩ := xrun_after _ _ _ hr
    refine ⟨_ :: l, List.append_assoc _ _ _, by simpa [VerifierProgram.after] using hl, ?_⟩
    intro ht w W hm
    simp only [List.mem_cons, reduceCtorEq, false_or] at hm
    exact hw _ _ _ hm
  | .grind bits k, s, h, _, _, _, hr => by
    simp only [xrun] at hr
    split at hr
    · simp only [Option.bind_eq_some_iff] at hr
      obtain ⟨_, _, hr⟩ := hr
      split at hr
      · obtain ⟨l, rfl, hl, hw⟩ := xrun_after _ _ _ hr
        refine ⟨_ :: l, List.append_assoc _ _ _, by simpa [VerifierProgram.after] using hl, ?_⟩
        intro ht w W hm
        simp only [List.mem_cons, reduceCtorEq, false_or] at hm
        exact hw _ _ _ hm
      · simp at hr
    · simp at hr
  | .commit height width _ k, s, h, _, _, _, hr => by
    simp only [xrun] at hr
    split at hr
    · split at hr
      · simp only [Option.bind_eq_some_iff] at hr
        obtain ⟨_, _, _, _, hr⟩ := hr
        obtain ⟨l, rfl, hl, hw⟩ := xrun_after _ _ _ hr
        refine ⟨_ :: l, List.append_assoc _ _ _, by simpa [VerifierProgram.after] using hl, ?_⟩
        intro ht w W hm
        rcases List.mem_cons.1 hm with he | hm
        · simp only [Ev.commit.injEq] at he
          obtain ⟨-, rfl, rfl⟩ := he
          exact wellShaped_extract _ _ _ _
        · exact hw _ _ _ hm
      · simp at hr
    · simp at hr
  | .query i ps k, s, h, _, _, _, hr => by
    simp only [xrun] at hr
    split at hr
    · split at hr
      · obtain ⟨l, rfl, hl, hw⟩ := xrun_after _ _ _ hr
        refine ⟨_ :: l, List.append_assoc _ _ _, by simpa [VerifierProgram.after] using hl, ?_⟩
        intro ht w W hm
        simp only [List.mem_cons, reduceCtorEq, false_or] at hm
        exact hw _ _ _ hm
      · simp at hr
    · simp at hr

/-- **An accepted proof's extracted history is an accepting history of the program**, whose
commitments hold well-shaped words. -/
theorem after_extractedHistory {σ : Seed} {P : VerifierProgram Bool} {π : Proof}
    (hv : Rom.verify H F σ P π = some true) :
    P.after (extractedHistory H F σ P π) = some (.ret true) ∧
      ∀ ht w W, Ev.commit ht w W ∈ extractedHistory H F σ P π → WellShaped w W := by
  obtain ⟨seed, s, -, hx⟩ := xrun_of_verify hv
  obtain ⟨l, hl, ha, hw⟩ := xrun_after H F P _ [] hx
  simp only [List.nil_append] at hl
  rw [hl]
  exact ⟨ha, hw⟩

/-- A compiled run from a longer history extends the same history. -/
theorem xrun_append_hist {α : Type} :
    ∀ (p : VerifierProgram α) (s : VerifierProgramState) (h₀ h : List Ev),
      xrun H F p s (h₀ ++ h) = (xrun H F p s h).map fun r ↦ (r.1, r.2.1, h₀ ++ r.2.2)
  | .ret a, s, h₀, h => rfl
  | .fail, s, h₀, h => rfl
  | .read k, s, h₀, h => by
    simp only [xrun]
    split
    · rcases absorb (m := Option) F s.sponge _ _ with _ | sp
      · rfl
      · simp only [Option.bind_some, List.append_assoc]
        exact xrun_append_hist _ _ h₀ _
    · rfl
  | .sample k, s, h₀, h => by
    simp only [xrun]
    rcases squeeze (m := Option) F s.sponge with _ | r
    · rfl
    · simp only [Option.bind_some, List.append_assoc]
      exact xrun_append_hist _ _ h₀ _
  | .grind bits k, s, h₀, h => by
    simp only [xrun]
    split
    · rcases absorbNonce (m := Option) F s.sponge _ with _ | r
      · rfl
      · simp only [Option.bind_some]
        split
        · rw [List.append_assoc]; exact xrun_append_hist _ _ h₀ _
        · rfl
    · rfl
  | .commit height width row k, s, h₀, h => by
    simp only [xrun]
    split
    · split
      · rcases absorb (m := Option) F s.sponge _ _ with _ | sp0
        · rfl
        · simp only [Option.bind_some]
          rcases absorb (m := Option) F sp0 _ _ with _ | sp1
          · rfl
          · simp only [Option.bind_some]
            rw [List.append_assoc]; exact xrun_append_hist _ _ h₀ _
      · rfl
    · rfl
  | .query i ps k, s, h₀, h => by
    simp only [xrun]
    split
    · split
      · rw [List.append_assoc]; exact xrun_append_hist _ _ h₀ _
      · rfl
    · rfl

/-- The extracted history of a run from a statement's root is the root followed by the
extracted history from the empty history. -/
theorem extractedFrom_eq (σ : Seed) (p : VerifierProgram Bool) (h₀ : List Ev) (π : Proof)
    (hv : Rom.verify H F σ p π = some true) :
    extractedFrom H F σ p h₀ π = h₀ ++ extractedHistory H F σ p π := by
  obtain ⟨seed, s, hseed, hx⟩ := xrun_of_verify hv
  have hx' := xrun_append_hist H F p ⟨⟨seed, [], none⟩, π, [], {}⟩ h₀ []
  rw [List.append_nil, hx, Option.map_some] at hx'
  simp only [extractedFrom, hseed, hx']

end XRun

/-! ## Histories of reads -/

/-- A history of reads: the program's node at it, if any, is reached through read nodes. -/
theorem reachable_of_after_reads {P : VerifierProgram Bool} :
    ∀ (l : List E) {p : VerifierProgram Bool}, P.after (l.map Ev.read) = some p →
      P.Reachable (l.map Ev.read) := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intros; exact VerifierProgram.Reachable.nil
  | append_singleton l e ih =>
    intro p hp
    rw [List.map_append, List.map_singleton, VerifierProgram.after_append] at hp
    rcases hq : P.after (l.map Ev.read) with _ | q
    · rw [hq] at hp; cases hp
    · rw [hq, Option.bind_some] at hp
      cases q with
      | read k =>
        rw [List.map_append, List.map_singleton]
        exact VerifierProgram.Reachable.read e (ih hq) hq
      | _ => simp [VerifierProgram.after] at hp

/-! ## Transport past a prefix without commitments -/

section Transport

variable {P p : VerifierProgram Bool} {h₀ : List Ev}

theorem answer_append (hc : commits h₀ = []) (h : List Ev) (i : ℕ) (ps : List ℕ) :
    answer (h₀ ++ h) i ps = answer h i ps := by
  simp [answer, Iop.commits_append, hc]

/-- A history one event past a split one splits at the same place. -/
private theorem split_concat {h₀ h h' : List Ev} {a b : Ev} (he : h ++ [a] = h₀ ++ h'.concat b) :
    h = h₀ ++ h' ∧ a = b := by
  rw [List.concat_eq_append, ← List.append_assoc] at he
  obtain ⟨h1, h2⟩ := List.append_inj' he rfl
  exact ⟨h1, List.singleton_inj.mp h2⟩

/-- A reachable history past a prefix without commitments is a reachable history of the node
at the prefix. -/
theorem reachable_drop (ha : P.after h₀ = some p) (hc : commits h₀ = []) :
    ∀ {h : List Ev}, P.Reachable h → ∀ h', h = h₀ ++ h' → p.Reachable h' := by
  intro h hr
  have hk' : ∀ {h''} {q : VerifierProgram Bool}, P.after (h₀ ++ h'') = some q →
      p.after h'' = some q :=
    fun h ↦ by rwa [VerifierProgram.after_append, ha, Option.bind_some] at h
  induction hr with
  | nil =>
    intro h' he
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp he.symm
    exact VerifierProgram.Reachable.nil
  | @read h k x hr hk ih =>
    intro h' he
    rcases List.eq_nil_or_concat h' with rfl | ⟨h'', e, rfl⟩
    · exact VerifierProgram.Reachable.nil
    obtain ⟨rfl, rfl⟩ := split_concat he
    rw [List.concat_eq_append]
    exact VerifierProgram.Reachable.read (k := k) x (ih h'' rfl) (hk' hk)
  | @sample h k c hr hk ih =>
    intro h' he
    rcases List.eq_nil_or_concat h' with rfl | ⟨h'', e, rfl⟩
    · exact VerifierProgram.Reachable.nil
    obtain ⟨rfl, rfl⟩ := split_concat he
    rw [List.concat_eq_append]
    exact VerifierProgram.Reachable.sample (k := k) c (ih h'' rfl) (hk' hk)
  | @grind h b k hr hk ih =>
    intro h' he
    rcases List.eq_nil_or_concat h' with rfl | ⟨h'', e, rfl⟩
    · exact VerifierProgram.Reachable.nil
    obtain ⟨rfl, rfl⟩ := split_concat he
    rw [List.concat_eq_append]
    exact VerifierProgram.Reachable.grind (k := k) (ih h'' rfl) (hk' hk)
  | @commit h ht w r k word hr hk hw ih =>
    intro h' he
    rcases List.eq_nil_or_concat h' with rfl | ⟨h'', e, rfl⟩
    · exact VerifierProgram.Reachable.nil
    obtain ⟨rfl, rfl⟩ := split_concat he
    rw [List.concat_eq_append]
    exact VerifierProgram.Reachable.commit (k := k) word (ih h'' rfl) (hk' hk) hw
  | @query h i ps k rows hr hk hans ih =>
    intro h' he
    rcases List.eq_nil_or_concat h' with rfl | ⟨h'', e, rfl⟩
    · exact VerifierProgram.Reachable.nil
    obtain ⟨rfl, rfl⟩ := split_concat he
    rw [List.concat_eq_append]
    exact VerifierProgram.Reachable.query (i := i) (ps := ps) (k := k) (ih h'' rfl) (hk' hk)
      (by rwa [answer_append hc] at hans)

theorem after_drop (ha : P.after h₀ = some p) (h' : List Ev) :
    P.after (h₀ ++ h') = p.after h' := by
  rw [VerifierProgram.after_append, ha, Option.bind_some]

/-- Escape probabilities past a prefix without commitments, for invalid-state predicates that
agree past it. -/
theorem esc_drop (hc : commits h₀ = []) {D D' : List Ev → Prop}
    (hD : ∀ h', D (h₀ ++ h') ↔ D' h') :
    ∀ (h' : List Ev) (q : VerifierProgram Bool), esc D (h₀ ++ h') q = esc D' h' q
  | h', .sample k => by
    rw [esc_sample, esc_sample]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [List.append_assoc]
    exact esc_drop hc hD _ _
  | h', .query i ps k => by
    rw [esc_query, esc_query, answer_append hc]
    split
    · rw [List.append_assoc]; exact esc_drop hc hD _ _
    · rfl
  | h', .ret true => by
    simp only [esc]
    by_cases hd : D' h'
    · simp [hd, (hD h').mpr hd]
    · simp [hd, mt (hD h').mp hd]
  | h', .ret false => rfl
  | h', .fail => rfl
  | h', .read k => by
    simp only [esc]
    by_cases hd : D' h'
    · simp [hd, (hD h').mpr hd]
    · simp [hd, mt (hD h').mp hd]
  | h', .grind b k => by
    simp only [esc]
    by_cases hd : D' h'
    · simp [hd, (hD h').mpr hd]
    · simp [hd, mt (hD h').mp hd]
  | h', .commit ht w r k => by
    simp only [esc]
    by_cases hd : D' h'
    · simp [hd, (hD h').mpr hd]
    · simp [hd, mt (hD h').mp hd]

/-- A boundary history ending in one more event. -/
theorem boundary_append_of {h h' : List Ev} {e : Ev} (hb : Boundary (h ++ [e])) :
    Boundary (h' ++ [e]) := by
  cases e with
  | read x => exact boundary_append_read _ _
  | grind b => exact boundary_append_grind _ _
  | commit ht w W => exact boundary_append_commit _ _ _ _
  | sample c => exact absurd hb (not_boundary_append_sample _ _)
  | query rows => exact absurd hb (not_boundary_append_query _ _)

/-- A boundary past a prefix is a boundary of the rest. -/
theorem boundary_drop {h' : List Ev} (hb : Boundary (h₀ ++ h')) : Boundary h' := by
  rcases List.eq_nil_or_concat h' with rfl | ⟨h'', e, rfl⟩
  · trivial
  · rw [List.concat_eq_append] at hb ⊢
    rw [← List.append_assoc] at hb
    exact boundary_append_of hb

end Transport

/-- The commitments of reads. -/
theorem commits_map_read (xs : List E) : commits (xs.map Ev.read) = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [commits] using ih

/-- A nonempty history of reads is a boundary. -/
theorem boundary_map_read {l : List E} (hl : l ≠ []) : Boundary (l.map Ev.read) := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l', e, rfl⟩
  · exact absurd rfl hl
  · rw [List.concat_eq_append, List.map_append, List.map_singleton]
    exact boundary_append_read _ _

/-- A history of reads ends with no proof of work. -/
theorem grindBits_map_read (l : List E) : grindBits (l.map Ev.read) = 0 := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l', e, rfl⟩
  · rfl
  · rw [List.concat_eq_append, List.map_append, List.map_singleton]
    exact grindBits_append_read _ _

/-- **A reachable history ends with a proof of work of the program**, so with at most `B` bits
when every proof of work of the program has at most `B` bits. -/
theorem grindBits_le_of_reachable {α : Type} {P : VerifierProgram α} {B : ℕ}
    (hB : ∀ h b k, P.after h = some (.grind b k) → b ≤ B) {h : List Ev} (hr : P.Reachable h) :
    grindBits h ≤ B := by
  cases hr with
  | nil => simp [grindBits]
  | read => simp [grindBits]
  | sample => simp [grindBits]
  | grind _ ha => simpa [grindBits] using hB _ _ _ ha
  | commit => simp [grindBits]
  | query => simp [grindBits]

/-! ## The number of commitments -/

/-- **A run's commitments are at most half its cost.** -/
theorem commits_length_le_of_costs {α : Type} {height : ℕ} :
    ∀ {p : VerifierProgram α} {n : ℕ} {Q : α → Prop} {l : List Ev} {q : VerifierProgram α},
      VerifierProgram.Costs height p n Q → p.after l = some q → 2 * (commits l).length ≤ n
  | _, _, _, [], _, _, _ => by simp [commits]
  | .ret _, _, _, _ :: _, _, _, ha => by simp [VerifierProgram.after] at ha
  | .fail, _, _, _ :: _, _, _, ha => by simp [VerifierProgram.after] at ha
  | .read k, n, _, e :: es, _, hc, ha => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha
    have := commits_length_le_of_costs (hc.2 _) ha
    simp only [commits]
    omega
  | .sample k, n, _, e :: es, _, hc, ha => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha
    have := commits_length_le_of_costs (hc.2 _) ha
    simp only [commits]
    omega
  | .grind b k, n, _, e :: es, _, hc, ha => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha
    split at ha
    · have := commits_length_le_of_costs hc.2 ha
      simp only [commits]
      omega
    · simp at ha
  | .commit ht w r k, n, _, e :: es, _, hc, ha => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha
    split at ha
    · have := commits_length_le_of_costs hc.2.2.2 ha
      have h2 := hc.2.2.1
      simp only [commits, List.length_cons]
      omega
    · simp at ha
  | .query i ps k, n, _, e :: es, _, hc, ha => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha
    have := commits_length_le_of_costs (hc.2 _) ha
    simp only [commits]
    omega

/-! ## The committed word -/

/-- **The hash inputs of a log cover its hash answers.** -/
theorem keysCover_lookH (ℓ : Log) : Extraction.MerkleProofs.KeysCover (lookH ℓ) (hIns ℓ) := by
  intro x d h
  obtain ⟨i, hi, hei, -⟩ := (lookH_eq_some_iff ℓ x d).mp h
  have hmem : (.inl (x, d) : Entry) ∈ ℓ := by
    rw [← hei]
    exact List.getElem_mem hi
  exact List.mem_map.mpr ⟨(x, d), mem_leftOf.mpr hmem, rfl⟩

/-- **The word the specification reads from a prefix of the log is the word extracted from the
whole log**, without failure and when no hash entry past the prefix answers the root. -/
theorem committedWord_eq {X : Type} {σ : Seeds X} {ℓ : Log} {k : ℕ} {r : Digest256}
    (hf : ¬ Fail σ ℓ) (hr : ∀ x, .inl (x, r) ∉ ℓ.drop k) (ht w : ℕ) :
    Extraction.committedWord (lookH (ℓ.take k)) r ht w = extract (lookH ℓ) r ht w := by
  have hbefore : HEntriesBefore ℓ r k := by
    intro i hi x hei
    by_contra hik
    refine hr x ?_
    rw [List.mem_iff_getElem]
    exact ⟨i - k, by simp; omega, by
      simp only [List.getElem_drop, Nat.add_sub_cancel' (by omega : k ≤ i)]; exact hei⟩
  rw [← extract_take_eq hf hbefore ht w]
  rfl

/-! ## The experiment in two stages -/

/-- The logged experiment in two stages: the adversary's run from the empty log, with the log it
leaves, then the verifier's run from that log. -/
noncomputable def logged2 {α : Type} (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls Bool) : ProbComp ((α × Log) × (Bool × Log)) :=
  (simulateQ loggedRO A).run [] >>= fun p ↦
    (fun r ↦ (p, r)) <$> (simulateQ loggedRO (V p.1)).run p.2

/-- The logged experiment forgets the adversary's log. -/
theorem logExperiment_eq_logged2 {α : Type} (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls Bool) :
    logExperiment A V = (fun w ↦ ((w.1.1, w.2.1), w.2.2)) <$> logged2 A V := by
  rw [logExperiment, Snark.Rom.run_simulateQ_bind, logged2, map_bind]
  refine bind_congr fun p ↦ ?_
  rw [simulateQ_map, StateT.run_map, Functor.map_map]

end
end Snark.Rom
