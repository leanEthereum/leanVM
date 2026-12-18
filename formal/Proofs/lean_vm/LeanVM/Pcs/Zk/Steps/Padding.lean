module

public import LeanVM.Pcs.Zk.Hybrids
public import LeanVM.Pcs.Ladder

/-!
# Extending the challenges of a history

`exists_nonzeroBetas_ext`: challenges on which no code switch has received all-zero pad weights
(`zeroBeta`) extend to a stream in which every code switch has a nonzero pad weight
(`NonzeroBetas`), which the shift lemma asks.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

/-- The number of challenges that `queryPositionsAux` reads. -/
def itersAux (depth : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, remaining =>
    if remaining = 0 then 0 else 1 + itersAux depth fuel (remaining - min (192 / depth) remaining)

/-- The number of challenges a level reads: `ε`, the folds, the pad weights, the queries and `λ`. -/
def readLen (level : Level) : Nat :=
  1 + level.fold + (level.logLaneLen + level.padLen +
    itersAux level.logDomain level.queries level.queries) + 1

/-- The number of challenges that all levels but the last read. -/
def readTotal : List Level → Nat
  | level :: next :: rest => readLen level + readTotal (next :: rest)
  | _ => 0

/-- `queryPositionsAux` leaves the challenges after the ones it reads. -/
private theorem queryPositionsAux_rest (depth : Nat) (fuel remaining : Nat) (cs : List E) :
    (queryPositionsAux depth fuel remaining cs).2 = cs.drop (itersAux depth fuel remaining) := by
  induction fuel generalizing remaining cs with
  | zero => simp [queryPositionsAux, itersAux]
  | succ fuel ih =>
    by_cases h : remaining = 0
    · simp [queryPositionsAux, itersAux, h]
    · simp only [queryPositionsAux, itersAux, h, ite_false, ih]
      rw [← List.drop_one, List.drop_drop]

/-- The challenges left by the rounds of a level. -/
private theorem roundChallenges_rest (level : Level) (cs : List E) :
    (roundChallenges level cs).rest = cs.drop (1 + level.fold) := by
  simp only [roundChallenges]
  rw [← List.drop_one, List.drop_drop]

/-- The challenges left by a code switch are those after a level's reads. -/
private theorem switchChallenges_rest (level : Level) (cs : List E) :
    (switchChallenges level (roundChallenges level cs).rest).rest = cs.drop (readLen level) := by
  simp only [switchChallenges, queryPositions, readLen, queryPositionsAux_rest,
    roundChallenges_rest]
  rw [List.drop_drop, List.drop_drop, ← List.drop_one, List.drop_drop]

/-- Dropping from a stream extended by ones is dropping from the stream, extended by ones. -/
private theorem drop_append_replicate (n N : Nat) (cs : List E) :
    ∃ N', N - n ≤ N' ∧ (cs ++ List.replicate N 1).drop n = cs.drop n ++ List.replicate N' 1 := by
  rw [List.drop_append, List.drop_replicate]
  exact ⟨N - (n - cs.length), by omega, rfl⟩

/-- `takeD` is `take` on a list long enough. -/
private theorem takeD_of_le {l : List E} {n : Nat} (h : n ≤ l.length) :
    l.takeD n 0 = l.take n := by
  induction n generalizing l with
  | zero => simp [List.takeD]
  | succ n ih =>
    cases l with
    | nil => simp at h
    | cons a l => simp_all [List.takeD]

/-- An element of the first `n` cells of a list long enough is in its `takeD`. -/
private theorem getElem_mem_takeD {l : List E} {n i : Nat} (h : i < n) (hn : n ≤ l.length) :
    l[i]'(by omega) ∈ l.takeD n 0 := by
  rw [takeD_of_le hn]
  exact List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩

/-- Challenges with no all-zero pad weights, extended by enough ones, have a nonzero pad weight at
every code switch, when every level but the last has a pad. -/
theorem nonzeroBetas_replicate : ∀ (levels : List Level),
    (∀ level ∈ levels.dropLast, 1 ≤ level.padLen) → ∀ cs : List E,
    zeroBeta levels cs = false → ∀ N, readTotal levels ≤ N →
      NonzeroBetas levels (cs ++ List.replicate N 1)
  | [], _, _, _, _, _ => by simp [NonzeroBetas]
  | [_], _, _, _, _, _ => by simp [NonzeroBetas]
  | level :: next :: rest, hpad, cs, hz, N, hN => by
    have hpad1 : 1 ≤ level.padLen := hpad level (by simp)
    have hpad' : ∀ l ∈ (next :: rest).dropLast, 1 ≤ l.padLen := fun l hl =>
      hpad l (by rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hl)
    simp only [readTotal] at hN
    simp only [zeroBeta, Bool.or_eq_false_iff] at hz
    obtain ⟨hz1, hz2⟩ := hz
    rw [switchChallenges_rest] at hz2
    rw [roundChallenges_rest] at hz1
    simp only [NonzeroBetas]
    refine ⟨?_, ?_⟩
    · rw [roundChallenges_rest]
      obtain ⟨N'', hN'', he⟩ := drop_append_replicate (1 + level.fold) N cs
      rw [he]
      generalize cs.drop (1 + level.fold) = A at hz1 he ⊢
      simp only [readLen] at hN
      by_cases hA : level.logLaneLen + level.padLen ≤ A.length
      · have hex : ∃ beta ∈ (switchChallenges level A).betas, beta ≠ 0 := by
          by_contra hne
          push Not at hne
          have hall : (switchChallenges level A).betas.all (· = 0) = true := by simpa using hne
          simp [hA, hall] at hz1
        obtain ⟨b, hb, hb0⟩ := hex
        refine ⟨b, ?_, hb0⟩
        simp only [switchChallenges] at hb ⊢
        have h1 : level.padLen ≤ ((A.drop level.logLaneLen) ++ List.replicate N'' 1).length := by
          simp; omega
        have h2 : level.padLen ≤ (A.drop level.logLaneLen).length := by simp; omega
        rw [List.drop_append_of_le_length (by omega), takeD_of_le h1,
          List.take_append_of_le_length h2]
        rwa [takeD_of_le h2] at hb
      · have hlen : level.padLen ≤
            ((A ++ List.replicate N'' 1).drop level.logLaneLen).length := by
          simp; omega
        refine ⟨_, getElem_mem_takeD (i := level.padLen - 1) (by omega) hlen, ?_⟩
        rw [List.getElem_drop, List.getElem_append_right (by omega)]
        simp
    · rw [switchChallenges_rest]
      obtain ⟨N', hN', he⟩ := drop_append_replicate (readLen level) N cs
      rw [he]
      exact nonzeroBetas_replicate (next :: rest) hpad' _ hz2 N' (by omega)

/-- **Challenges with no all-zero pad weights extend to a stream with a nonzero pad weight at
every code switch**, at a valid shape: a code switch whose pad weights are not all received gets
a nonzero one from the extension, as every level before the last has a pad. -/
theorem exists_nonzeroBetas_ext {shape : Shape} (hvalid : shape.Valid) {levels : List Level}
    (hlevels : ladder shape.n shape.logInvRate = some levels) (challenges : List E)
    (h : zeroBeta levels challenges = false) :
    ∃ ext : List E, NonzeroBetas levels (challenges ++ ext) := by
  obtain ⟨levels', hl', hfacts⟩ := ladder_facts hvalid
  obtain rfl : levels' = levels := Option.some.inj (hl'.symm.trans hlevels)
  exact ⟨List.replicate (readTotal levels') 1,
    nonzeroBetas_replicate levels' (fun l hl ↦ (hfacts.before_last l hl).1) challenges h _ le_rfl⟩

end LeanPcs.Zk

end
