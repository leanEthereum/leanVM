/-
  Pcs.Verifier.Moves

  The prover moves a verifier program allows: a structural predicate on programs of the verifier
  language (the bits of its proofs of work, whether it reads commitments, what it returns, and
  that a challenge follows each proof of work), its rules, and its instances on the sumcheck, ring
  switching and the stacked WHIR opening.
-/

module

public import Pcs.Rom.SpecRules.Grind
import Pcs.Verifier.Phases
import Iop.ToMathlib.List
public import Iop.RoundByRound.Prog
public import Iop.RoundByRound.Returns
public import Theory.Iop.Interface.ClaimReduction
public import Theory.Pcs.Scheme

/-!
# The prover moves of a verifier program

`Moves g c Q G p` says that every proof of work `p` checks has its bits in `g` and is followed at once by a challenge, inside `p` or, where `p` returns right after it a value satisfying `G`, by the follower; that `p` reads a commitment or opens rows only if `c` holds; and that every value `p` returns satisfies `Q`. It is structural, with no arithmetic, and composes through `bind` (`Moves.seq`): the follower of a return right after a proof of work must start with a challenge (`VerifierProgram.StartsSample`). It survives along histories (`Moves.after`). Its uses:

* `Moves.grindThenSample`: a whole program whose returns need no follower (`G := False`) has `GrindThenSample`, the property the random-oracle theorem's grind step reads (`Iop.RoundByRound.Prog`): the challenge after a proof of work is drawn by the grind's own permutation;
* `Moves.reach_commits`, `Moves.scalarOnly`: a sub-program that touches no commitment (`c := False`) adds none to a run, and is a scalar-only program (`Iop.ScalarOnly`);
* `Moves.grindBits_le`: on a program whose proofs of work have at most `B` bits, every reachable history ends with a proof of work of at most `B` bits;
* `Moves.returns`: every value the program may return satisfies `Q`.

The instances here are the sumcheck's, ring switching's and the stacked WHIR opening's: the sumcheck rounds' grinds are followed by the round's challenge, ring switching's by its map, WHIR's fold grinds by `(α, β)`, its query grinds by the first query sample (every deployed level queries, `ladder_queries_pos`; a non-final level's `λ` follows its positions), and a later level's OOD grind by its point (a non-final level leaves it a variable, `ladder_oodVarsPos`). They hold at every bound `B ≥ grindCap` (`moves_*_le`); the `G64` forms are those at `B = 64`.

`Rows Q p` is the like predicate for the rows a proof carries of a commitment's leaves: every commitment of `p` carries at most a leaf's width, so a program with it has `RowsFit` (`Rows.rowsFit`), which the random-oracle theorem's opening step reads. The instances here are the stack's root (its committed lanes, `rows_commitStack`) and the stacked WHIR opening's levels (whole leaves, `rows_verifyStackedOpening`).
-/

namespace Pcs.Whir.Sound

open Common.Parameters Pcs.Parameters Common.Transcript Iop Pcs.Verifier Iop.VerifierProgram
  Common.Grinding

@[expose] public section

variable {α β : Type}

/-! ## The predicate -/

/-- Every prover move of `p` is allowed, every proof of work followed by a challenge, and every
return satisfies `Q`: see the module docstring. -/
def Moves (g : ℕ → Prop) (c : Prop) (Q G : α → Prop) : VerifierProgram α → Prop
  | .ret a => Q a
  | .fail => True
  | .read k => ∀ x, Moves g c Q G (k x)
  | .sample k => ∀ x, Moves g c Q G (k x)
  | .grind b k => g b ∧ k.StartsSample G ∧ Moves g c Q G k
  | .commit _ _ _ k => c ∧ Moves g c Q G k
  | .query _ _ k => c ∧ ∀ rows, Moves g c Q G (k rows)

/-- The moves of a phase that returns anything and may end on a proof of work. -/
abbrev MovesOK (g : ℕ → Prop) (c : Prop) (p : VerifierProgram α) : Prop :=
  Moves g c (fun _ ↦ True) (fun _ ↦ True) p

namespace Moves

variable {g : ℕ → Prop} {c : Prop} {Q G : α → Prop}

/-- Monotonicity. -/
theorem mono {g' : ℕ → Prop} {c' : Prop} {Q' G' : α → Prop} (hg : ∀ b, g b → g' b)
    (hc : c → c') (hQ : ∀ a, Q a → Q' a) (hG : ∀ a, G a → G' a) :
    ∀ {p : VerifierProgram α}, Moves g c Q G p → Moves g' c' Q' G' p
  | .ret a, h => hQ a h
  | .fail, _ => trivial
  | .read _, h => fun x ↦ mono hg hc hQ hG (h x)
  | .sample _, h => fun x ↦ mono hg hc hQ hG (h x)
  | .grind b _, h => ⟨hg b h.1, h.2.1.mono hG, mono hg hc hQ hG h.2.2⟩
  | .commit _ _ _ _, h => ⟨hc h.1, mono hg hc hQ hG h.2⟩
  | .query _ _ _, h => ⟨hc h.1, fun rows ↦ mono hg hc hQ hG (h.2 rows)⟩

/-- **Sequencing**: the follower runs on every value `p` returns, and starts with a challenge
where `p` returns right after a proof of work. -/
theorem bind {Q' G' : β → Prop} {p : VerifierProgram α} {f : α → VerifierProgram β}
    (hp : Moves g c Q G p) (hf : ∀ a, Q a → Moves g c Q' G' (f a))
    (hs : ∀ a, Q a → G a → (f a).StartsSample G') : Moves g c Q' G' (p.bind f) := by
  induction p with
  | ret a => exact hf a hp
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample k ih => exact fun x ↦ ih x (hp x)
  | grind b k ih =>
    refine ⟨hp.1, ?_, ih hp.2.2⟩
    obtain ⟨-, hk, hm⟩ := hp
    cases k with
    | sample k' => trivial
    | ret a => exact hs a hm hk
    | _ => exact hk.elim
  | commit ht w r k ih => exact ⟨hp.1, ih hp.2⟩
  | query i ps k ih => exact ⟨hp.1, fun rows ↦ ih rows (hp.2 rows)⟩

/-- Sequencing in `do` notation. -/
theorem seq {Q' G' : β → Prop} {p : VerifierProgram α} {f : α → VerifierProgram β}
    (hp : Moves g c Q G p) (hf : ∀ a, Q a → Moves g c Q' G' (f a))
    (hs : ∀ a, Q a → G a → (f a).StartsSample G') : Moves g c Q' G' (p >>= f) :=
  bind hp hf hs

/-- Sequencing after a part that never returns right after a proof of work. -/
theorem seq' {Q' G' : β → Prop} {p : VerifierProgram α} {f : α → VerifierProgram β}
    (hp : Moves g c Q (fun _ ↦ False) p) (hf : ∀ a, Q a → Moves g c Q' G' (f a)) :
    Moves g c Q' G' (p >>= f) :=
  bind hp hf fun _ _ h ↦ h.elim

theorem fail : Moves g c Q G (VerifierProgram.fail : VerifierProgram α) := trivial

theorem pure {a : α} (h : Q a) : Moves g c Q G (Pure.pure a : VerifierProgram α) := h

theorem ret {a : α} (h : Q a) : Moves g c Q G (VerifierProgram.ret a) := h

theorem readE {G : E → Prop} : Moves g c (fun _ ↦ True) G readScalar := fun _ ↦ trivial

theorem sampleE {G : E → Prop} : Moves g c (fun _ ↦ True) G sampleChallenge := fun _ ↦ trivial

/-- `n` reads, `n` values. -/
theorem readN : ∀ n, Moves g c (fun xs ↦ xs.length = n) (fun _ ↦ False) (readScalars n)
  | 0 => rfl
  | n + 1 => seq' readE fun _ _ ↦ seq' (readN n) fun xs hxs ↦ by
      change (_ :: xs).length = n + 1
      rw [List.length_cons, hxs]

/-- `n` samples, `n` values. -/
theorem sampleN : ∀ n, Moves g c (fun xs ↦ xs.length = n) (fun _ ↦ False) (sampleChallenges n)
  | 0 => rfl
  | n + 1 => seq' sampleE fun _ _ ↦ seq' (sampleN n) fun xs hxs ↦ by
      change (_ :: xs).length = n + 1
      rw [List.length_cons, hxs]

/-- A check. -/
theorem require (q : Prop) [Decidable q] :
    Moves g c (fun _ ↦ q) (fun _ ↦ False) (VerifierProgram.require q) := by
  unfold VerifierProgram.require
  split
  · exact ‹q›
  · trivial

/-- A pure step that may fail returns the option's value. -/
theorem liftOption (o : Option α) : Moves g c (fun a ↦ o = some a) (fun _ ↦ False)
    (Iop.liftOption o) := by
  cases o
  · trivial
  · rfl

/-- A pure step that may fail, its value unconstrained. -/
theorem liftAny (o : Option α) : Moves g c (fun _ ↦ True) G (Iop.liftOption o) :=
  (liftOption o).mono (fun _ h ↦ h) id (fun _ _ ↦ trivial) (fun _ h ↦ h.elim)

/-- A proof of work. -/
theorem grindP {b : ℕ} (hb : b ≠ 0 → g b) :
    Moves g c (fun _ ↦ True) (fun _ ↦ True) (grindProofOfWork b) := by
  unfold grindProofOfWork
  split_ifs with h
  · trivial
  · exact ⟨hb h, trivial, trivial⟩

/-- A commitment. -/
theorem commitP (hc : c) (ht w r : ℕ) :
    Moves g c (fun _ ↦ True) (fun _ ↦ False) (readCommitment ht w r) := ⟨hc, trivial⟩

/-- An opening. -/
theorem queryP (hc : c) (i : ℕ) (ps : List ℕ) :
    Moves g c (fun _ ↦ True) (fun _ ↦ False) (queryOpenings i ps) := ⟨hc, fun _ ↦ trivial⟩

/-- A conditional. -/
theorem ite {q : Prop} [Decidable q] {p p' : VerifierProgram α} (hp : q → Moves g c Q G p)
    (hp' : ¬ q → Moves g c Q G p') : Moves g c Q G (if q then p else p') := by
  split
  · exact hp ‹_›
  · exact hp' ‹_›

/-! ## Challenges first -/

theorem startsSample_sampleChallenge {R : β → Prop} (k : E → VerifierProgram β) :
    (sampleChallenge >>= k).StartsSample R := trivial

theorem startsSample_sampleChallenges {R : β → Prop} {n : ℕ} (hn : n ≠ 0)
    (k : List E → VerifierProgram β) : (sampleChallenges n >>= k).StartsSample R := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  trivial

/-! ## Along histories -/

/-- The program after a history of an allowed program is allowed. -/
theorem after {p : VerifierProgram α} (hp : Moves g c Q G p) :
    ∀ {l : List Ev} {q : VerifierProgram α}, p.after l = some q → Moves g c Q G q := by
  induction p with
  | ret a | fail =>
    intro l q h
    rcases l with _ | ⟨e, l⟩
    · simp only [VerifierProgram.after, Option.some.injEq] at h
      exact h ▸ hp
    · cases e <;> simp [VerifierProgram.after] at h
  | read k ih | sample k ih =>
    intro l q h
    rcases l with _ | ⟨e, l⟩
    · simp only [VerifierProgram.after, Option.some.injEq] at h
      exact h ▸ hp
    · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      exact ih _ (hp _) h
  | query i ps k ih =>
    intro l q h
    rcases l with _ | ⟨e, l⟩
    · simp only [VerifierProgram.after, Option.some.injEq] at h
      exact h ▸ hp
    · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      exact ih _ (hp.2 _) h
  | grind b k ih =>
    intro l q h
    rcases l with _ | ⟨e, l⟩
    · simp only [VerifierProgram.after, Option.some.injEq] at h
      exact h ▸ hp
    · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      split at h
      · exact ih hp.2.2 h
      · cases h
  | commit ht w r k ih =>
    intro l q h
    rcases l with _ | ⟨e, l⟩
    · simp only [VerifierProgram.after, Option.some.injEq] at h
      exact h ▸ hp
    · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      split at h
      · exact ih hp.2 h
      · cases h

/-- **A challenge follows every proof of work** of a program that never returns right after one. -/
theorem grindThenSample {P : VerifierProgram α} (hP : Moves g c Q (fun _ ↦ False) P) :
    GrindThenSample P := by
  intro l b k h
  have hs := (hP.after h).2.1
  cases k with
  | sample k' => exact ⟨k', rfl⟩
  | ret a => exact hs.elim
  | _ => exact hs.elim

/-- The commitments of a history extended by one event. -/
private theorem commits_snoc (l : List Ev) (e : Ev) :
    commits (l ++ [e]) = commits l ++ commits [e] := by
  induction l with
  | nil => rfl
  | cons e' l ih => cases e' <;> simp [commits, ih]

/-- A program without commitments commits nothing along a run. -/
theorem reach_commits {p : VerifierProgram α} (hp : Moves g False Q G p) {h₀ l : List Ev}
    (hl : p.Reach h₀ l) : commits l = [] := by
  induction hl with
  | nil => rfl
  | read x _ _ ih => simp [commits_snoc, ih, commits]
  | sample c _ _ ih => simp [commits_snoc, ih, commits]
  | grind _ _ ih => simp [commits_snoc, ih, commits]
  | commit word _ ha _ _ => exact ((hp.after ha).1).elim
  | query _ _ _ ih => simp [commits_snoc, ih, commits]

/-- **A program that touches no commitment is scalar-only**: it commits nothing and opens
nothing (`Iop.ScalarOnly`). -/
theorem scalarOnly {p : VerifierProgram α} (hp : Moves g False Q G p) : Iop.ScalarOnly p := by
  induction p with
  | ret a => exact .ret a
  | fail => exact .fail
  | read k ih => exact .read fun x ↦ ih x (hp x)
  | sample k ih => exact .sample fun x ↦ ih x (hp x)
  | grind b k ih => exact .grind b (ih hp.2.2)
  | commit _ _ _ _ => exact hp.1.elim
  | query _ _ _ _ => exact hp.1.elim

/-- Along a reachable history, the last proof of work's bits are at most `B`. -/
theorem grindBits_le {B : ℕ} {P : VerifierProgram α} (hP : Moves (· ≤ B) c Q G P) {h : List Ev}
    (hh : P.Reachable h) : grindBits h ≤ B := by
  cases hh with
  | nil => simp [grindBits]
  | read x _ _ => simp [grindBits]
  | sample x _ _ => simp [grindBits]
  | grind _ ha => simpa [grindBits] using (hP.after ha).1
  | commit word _ _ _ => simp [grindBits]
  | query _ _ _ => simp [grindBits]

/-- Every value the program may return satisfies `Q`. -/
theorem returns {p : VerifierProgram α} {a : α} (hp : Moves g c Q G p) (hr : Returns p a) :
    Q a := by
  induction hr with
  | ret a => exact hp
  | read x _ ih => exact ih (hp x)
  | sample x _ ih => exact ih (hp x)
  | grind _ _ ih => exact ih hp.2.2
  | commit _ _ _ _ ih => exact ih hp.2
  | query _ _ rows _ ih => exact ih (hp.2 rows)

end Moves

/-! ## The grinds' widths -/

/-- A grind of `grindingBits N` bits has at most `64` bits for `N ≤ 2^67`. -/
theorem grindingBits_le_sixtyFour {N : ℕ} (hN : N ≤ 2 ^ 67) : grindingBits N ≤ 64 := by
  unfold grindingBits
  split_ifs with h
  · omega
  · have : Nat.log2 (N - 1) < 67 := (Nat.log2_lt (by omega)).2 (by omega)
    simp only [securityBits]
    omega

/-- The proofs of work the verifier checks: at most `64` bits. -/
abbrev G64 : ℕ → Prop := (· ≤ 64)

/-- A grind of `grindingBits N` bits has at most `B` bits for `N ≤ 2^(B+3)`. -/
theorem grindingBits_le_of {N B : ℕ} (hN : N ≤ 2 ^ (B + 3)) : grindingBits N ≤ B := by
  unfold grindingBits
  split_ifs with h
  · omega
  · have : Nat.log2 (N - 1) < B + 3 := (Nat.log2_lt (by omega)).2 (by omega)
    simp only [securityBits]
    omega

/-- The bound every grind of the protocol's own takes: the derived grinds' `17` (a count up to
`2^20`) and the fixed grinds of WHIR and the batching (`Whir.queryGrindingBits`, …). -/
def grindCap : ℕ :=
  max 17 (max Whir.queryGrindingBits (max Whir.foldGrindingBits (max Whir.batchGrindingBits Whir.oodGrindingBits)))

theorem seventeen_le_grindCap : 17 ≤ grindCap := le_max_left _ _

theorem le_two_pow_of_le {n B : ℕ} (hB : grindCap ≤ B) (hn : n ≤ 2 ^ 20) : n ≤ 2 ^ (B + 3) :=
  hn.trans (Nat.pow_le_pow_right (by norm_num) (by have := seventeen_le_grindCap; omega))

/-- A fixed grind is within the bound (`hb` by `decide`, whatever the constants). -/
theorem le_of_le_grindCap {b B : ℕ} (hB : grindCap ≤ B) (hb : b ≤ grindCap) : b ≤ B := hb.trans hB

/-- The phases that commit nothing, as moves of the whole program. -/
theorem Moves.liftTrue {g : ℕ → Prop} {p : VerifierProgram α} {Q : α → Prop}
    (h : Moves g False Q (fun _ ↦ False) p) : Moves g True Q (fun _ ↦ False) p :=
  h.mono (fun _ h ↦ h) False.elim (fun _ h ↦ h) (fun _ h ↦ h)

section Phases

/- The phases' programs are large closed terms; `Moves` is kept folded so that elaborating a
rule's conclusion does not unfold the program it is about. -/
attribute [local irreducible] Moves

variable {B : ℕ}

/-! ### Sumcheck -/

theorem moves_sumcheckRoundPoly_le {count : ℕ} (hc : count ≤ 2 ^ (B + 3)) (claim : E)
    (eq : Option E) :
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ True) (sumcheckRoundPoly count claim eq) := by
  have h1 : 1 ≤ 2 ^ (B + 3) := Nat.one_le_two_pow
  cases eq with
  | none =>
    exact Moves.seq' Moves.readE fun _ _ ↦ Moves.seq' (Moves.readN _) fun _ _ ↦
      Moves.seq (Moves.grindP fun _ ↦ grindingBits_le_of (by omega)) (fun _ _ ↦
        Moves.pure trivial) fun _ _ _ ↦ trivial
  | some r =>
    exact Moves.seq' (Moves.readN _) fun _ _ ↦
      Moves.seq (Moves.grindP fun _ ↦ grindingBits_le_of (by omega)) (fun _ _ ↦
        Moves.pure trivial) fun _ _ _ ↦ trivial

theorem moves_sumcheck_le {count : ℕ} (hc : count ≤ 2 ^ (B + 3)) :
    ∀ (claim : E) (eqs : List (Option E)),
      Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (sumcheck claim count eqs)
  | _, [] => Moves.pure trivial
  | claim, e :: es =>
    Moves.seq (moves_sumcheckRoundPoly_le hc claim e)
      (fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
        Moves.seq' (moves_sumcheck_le hc _ es) fun r _ ↦ by
          obtain ⟨point, final⟩ := r
          exact Moves.pure trivial)
      fun _ _ _ ↦ Moves.startsSample_sampleChallenge _

/-! ### Ring switching -/

theorem moves_ringSwitch_le (hB : grindCap ≤ B) (point s : List E) :
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (ringSwitch point s) := by
  rw [ringSwitch_eq]
  exact Moves.seq (Moves.grindP fun _ ↦ le_of_le_grindCap hB (by decide))
    (fun _ _ ↦ Moves.seq' (Moves.sampleN _) fun _ _ ↦ Moves.liftAny _)
    fun _ _ _ ↦ Moves.startsSample_sampleChallenges (by decide) _

/-! ### The WHIR opening -/

theorem moves_foldRound_le (hB : grindCap ≤ B) (s : WhirState) :
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (foldRound s) :=
  Moves.seq' Moves.readE fun _ _ ↦ Moves.seq' Moves.readE fun _ _ ↦
    Moves.seq' Moves.readE fun _ _ ↦ Moves.seq' Moves.readE fun _ _ ↦
        Moves.seq (Moves.grindP fun _ ↦ le_of_le_grindCap hB (by decide))
          (fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
            Moves.pure trivial)
          fun _ _ _ ↦ Moves.startsSample_sampleChallenge _

theorem moves_foldRounds_le (hB : grindCap ≤ B) : ∀ (n : ℕ) (s : WhirState),
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (foldRounds n s)
  | 0, _ => Moves.pure trivial
  | n + 1, s => Moves.seq' (moves_foldRound_le hB s) fun r _ ↦ by
      obtain ⟨s, round⟩ := r
      exact Moves.seq' (moves_foldRounds_le hB n s) fun r _ ↦ by
        obtain ⟨s, rounds⟩ := r
        exact Moves.pure trivial

/-- A fold round appends one challenge. -/
theorem moves_foldRound_len_le (hB : grindCap ≤ B) (s : WhirState) :
    Moves (· ≤ B) False (fun r ↦ r.1.alphas.length = s.alphas.length + 1) (fun _ ↦ False)
      (foldRound s) :=
  Moves.seq' Moves.readE fun _ _ ↦ Moves.seq' Moves.readE fun _ _ ↦
    Moves.seq' Moves.readE fun _ _ ↦ Moves.seq' Moves.readE fun _ _ ↦
        Moves.seq (Moves.grindP fun _ ↦ le_of_le_grindCap hB (by decide))
          (fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
            Moves.pure (by simp))
          fun _ _ _ ↦ Moves.startsSample_sampleChallenge _

/-- A level's fold rounds append one challenge each. -/
theorem moves_foldRounds_len_le (hB : grindCap ≤ B) : ∀ (n : ℕ) (s : WhirState),
    Moves (· ≤ B) False (fun r ↦ r.1.alphas.length = s.alphas.length + n) (fun _ ↦ False)
      (foldRounds n s)
  | 0, _ => Moves.pure (by simp)
  | n + 1, s => Moves.seq' (moves_foldRound_len_le hB s) fun r hr ↦ by
      obtain ⟨s', round⟩ := r
      exact Moves.seq' (moves_foldRounds_len_le hB n s') fun r' hr' ↦ by
        obtain ⟨s'', rounds⟩ := r'
        exact Moves.pure (by simp only at hr hr' ⊢; omega)

/-- Every non-final level of a ladder leaves a variable for its out-of-domain point. -/
def oodVarsPos : ℕ → List Whir.Level → Bool
  | _, [] => true
  | _, [_] => true
  | μ, level :: rest => decide (μ - level.fold ≠ 0) && oodVarsPos (μ - level.fold) rest

/-- `oodVarsPos` of a shape's ladder, `true` where there is none. -/
def oodVarsOK (μ R : ℕ) : Bool :=
  match Whir.ladder μ R with
  | some config => oodVarsPos μ config
  | none => true

theorem oodVarsOK_all : ∀ μ < Whir.maxLogStack + 1, ∀ R < 5, oodVarsOK μ R = true := by
  decide +kernel

/-- **Every deployed ladder leaves its out-of-domain point a variable.** -/
theorem ladder_oodVarsPos {μ R : ℕ} {config : List Whir.Level}
    (h : Whir.ladder μ R = some config) : oodVarsPos μ config = true := by
  have hadm : Whir.Admissible μ R := by
    unfold Whir.ladder at h
    split_ifs at h with ha
    · exact ha
  have key := oodVarsOK_all μ (Nat.lt_succ_of_le hadm.2.1) R (Nat.lt_succ_of_le hadm.2.2.2)
  simpa only [oodVarsOK, h] using key

theorem moves_sampleQueriesAux_le (depth : ℕ) : ∀ (fuel remaining : ℕ),
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (sampleQueriesAux depth fuel remaining)
  | 0, _ => Moves.pure trivial
  | fuel + 1, _ =>
    Moves.ite (fun _ ↦ Moves.pure trivial) fun _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
      Moves.seq' (moves_sampleQueriesAux_le depth fuel _) fun _ _ ↦ Moves.pure trivial

/-- The query positions of a level that queries start with a challenge. -/
theorem startsSample_sampleQueries {R : β → Prop} {depth count : ℕ} (hc : count ≠ 0)
    (k : List ℕ → VerifierProgram β) : (sampleQueries depth count >>= k).StartsSample R := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc
  unfold sampleQueries sampleQueriesAux
  simp only [Nat.add_one_ne_zero, ↓reduceIte]
  trivial

theorem moves_whirLevels_le (hB : grindCap ≤ B) (logN laneFolds : ℕ) (evaluateBasis : List E → E) :
    ∀ (index : ℕ) (levels : List Whir.Level), (∀ l ∈ levels, l.queries ≠ 0) → ∀ (μ : ℕ),
      oodVarsPos μ levels = true → ∀ (s : WhirState), logN - s.alphas.length = μ →
      Moves (· ≤ B) True (fun _ ↦ True) (fun _ ↦ False)
        (whirLevels logN laneFolds evaluateBasis index levels s)
  | _, [], _, _, _, _, _ => Moves.fail
  | index, level :: rest, hq, μ, hpos, s, hμ => by
    have hq0 : level.queries ≠ 0 := hq level List.mem_cons_self
    refine Moves.seq' (Moves.liftTrue (moves_foldRounds_len_le hB level.fold s)) fun r hr ↦ ?_
    obtain ⟨s', rounds⟩ := r
    simp only at hr
    cases rest with
    | nil =>
      exact Moves.seq' (Moves.readN _) fun _ _ ↦
        Moves.seq (Moves.grindP fun _ ↦ le_of_le_grindCap hB (by decide))
          (fun _ _ ↦ Moves.seq' (Moves.liftTrue (moves_sampleQueriesAux_le _ _ _)) fun _ _ ↦
            Moves.seq' (Moves.queryP trivial _ _) fun _ _ ↦ Moves.seq' (Moves.require _) fun _ _ ↦
              Moves.seq' (Moves.liftTrue (moves_sumcheck_le (le_two_pow_of_le hB (by norm_num))
                _ _)) fun r _ ↦ by
                obtain ⟨tail, claim⟩ := r
                exact (Moves.require _).mono (fun _ h ↦ h) id (fun _ _ ↦ trivial) (fun _ h ↦ h))
          fun _ _ _ ↦ startsSample_sampleQueries hq0 _
    | cons next rest' =>
      simp only [oodVarsPos, Bool.and_eq_true, decide_eq_true_eq] at hpos
      have hmu : logN - s'.alphas.length ≠ 0 := by omega
      exact Moves.seq' (Moves.commitP trivial _ _ _) fun _ _ ↦
        Moves.seq' (Moves.readN _) fun _ _ ↦
          Moves.seq (Moves.grindP fun _ ↦ le_of_le_grindCap hB (by decide))
            (fun _ _ ↦ Moves.seq' (Moves.sampleN _) fun _ _ ↦ Moves.seq' Moves.readE fun _ _ ↦
              Moves.seq (Moves.grindP fun _ ↦ le_of_le_grindCap hB (by decide))
                (fun _ _ ↦ Moves.seq' (Moves.liftTrue (moves_sampleQueriesAux_le _ _ _))
                  fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
                    Moves.seq' (Moves.queryP trivial _ _) fun _ _ ↦
                      moves_whirLevels_le hB logN laneFolds evaluateBasis (index + 1)
                        (next :: rest')
                        (fun l hl ↦ hq l (List.mem_cons_of_mem _ hl)) _ hpos.2 _
                        (by show logN - s'.alphas.length = μ - level.fold; omega))
                fun _ _ _ ↦ startsSample_sampleQueries hq0 _)
            fun _ _ _ ↦ Moves.startsSample_sampleChallenges hmu _

/-- Every count of the query table is positive. -/
theorem queryTable_pos : ∀ row ∈ Whir.queryTable, ∀ r ∈ row, ∀ q ∈ r, q ≠ 0 := by
  decide

/-- Every count the table gives a shape is positive. -/
theorem queryTable_getD_pos (i j : ℕ) : ∀ q ∈ (Whir.queryTable.getD i []).getD j [], q ≠ 0 := by
  intro q hq
  rcases List.getD_mem_or Whir.queryTable i [] with hrow | hrow
  · rcases List.getD_mem_or (Whir.queryTable.getD i []) j [] with hr | hr
    · exact queryTable_pos _ hrow _ hr q hq
    · rw [hr] at hq; simp at hq
  · rw [hrow] at hq; simp at hq

/-- **Every level of a deployed ladder queries.** -/
theorem ladder_queries_pos {μ R : ℕ} {config : List Whir.Level} (h : Whir.ladder μ R = some config) :
    ∀ l ∈ config, l.queries ≠ 0 := by
  unfold Whir.ladder at h
  dsimp only at h
  split_ifs at h
  simp only [Option.some.injEq] at h
  subst h
  intro l hl
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  simp only [List.getElem_zipWith]
  simp only [List.length_zipWith] at hi
  exact queryTable_getD_pos _ _ _ (List.getElem_mem (by omega))

theorem moves_verifyWhir_le (hB : grindCap ≤ B) (logN logInvRate : ℕ) (target : E)
    (evaluateBasis : List E → E) :
    Moves (· ≤ B) True (fun _ ↦ True) (fun _ ↦ False)
      (verifyWhir logN logInvRate target evaluateBasis) :=
  Moves.seq' (Moves.liftOption _) fun _ h ↦
    moves_whirLevels_le hB _ _ _ _ _ (ladder_queries_pos h) _ (ladder_oodVarsPos h) _ (by simp)

theorem moves_commitStack_le (logN logInvRate lanes : ℕ) :
    Moves (· ≤ B) True (fun _ ↦ True) (fun _ ↦ False) (commitStack logN logInvRate lanes) := by
  rw [commitStack_eq]
  exact Moves.seq' (Moves.liftOption _) fun _ _ ↦ Moves.commitP trivial _ _ _

theorem moves_readOod_le (hB : grindCap ≤ B) {stackLog : ℕ} (h : stackLog ≠ 0) :
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (readOod stackLog) := by
  rw [readOod_eq]
  exact Moves.seq (Moves.grindP fun _ ↦ le_of_le_grindCap hB (by decide))
    (fun _ _ ↦ Moves.seq' (Moves.sampleN _) fun _ _ ↦ Moves.seq' Moves.readE fun _ _ ↦
      Moves.liftAny _)
    fun _ _ _ ↦ Moves.startsSample_sampleChallenges h _

theorem moves_verifyStackedOpening_le (hB : grindCap ≤ B) (stackLog logInvRate : ℕ)
    (claims : List StackClaim) :
    Moves (· ≤ B) True (fun _ ↦ True) (fun _ ↦ False)
      (verifyStackedOpening stackLog logInvRate claims) := by
  rw [verifyStackedOpening_nf]
  exact Moves.seq' ((Moves.require _).mono (fun _ h ↦ h) False.elim (fun _ _ ↦ trivial) (fun _ h ↦ h)) fun _ _ ↦
    Moves.seq' Moves.sampleE fun _ _ ↦ moves_verifyWhir_le hB _ _ _ _

/-! ## At `64` bits -/

theorem moves_sumcheck {count : ℕ} (hc : count ≤ 2 ^ 67) (claim : E) (eqs : List (Option E)) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (sumcheck claim count eqs) :=
  moves_sumcheck_le hc claim eqs

/-- **Ring switching**: its grind followed by the map's sixteen challenges. -/
theorem moves_ringSwitch (point s : List E) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (ringSwitch point s) :=
  moves_ringSwitch_le (by decide) point s

/-- The phases that commit nothing, as moves of the whole program. -/
theorem Moves.lift {p : VerifierProgram α} {Q : α → Prop}
    (h : Moves G64 False Q (fun _ ↦ False) p) : Moves G64 True Q (fun _ ↦ False) p :=
  h.liftTrue

theorem moves_foldRounds (n : ℕ) (s : WhirState) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (foldRounds n s) :=
  moves_foldRounds_le (by decide) n s

theorem moves_sampleQueriesAux (depth fuel remaining : ℕ) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (sampleQueriesAux depth fuel remaining) :=
  moves_sampleQueriesAux_le depth fuel remaining

end Phases

/-! ## The rows of the commitments -/

/-- Every commitment `p` reads carries rows that fit its leaves, and every value it returns
satisfies `Q`: `RowsFit`, by the program's structure. -/
def Rows (Q : α → Prop) : VerifierProgram α → Prop
  | .ret a => Q a
  | .fail => True
  | .read k => ∀ x, Rows Q (k x)
  | .sample k => ∀ x, Rows Q (k x)
  | .grind _ k => Rows Q k
  | .commit _ w r k => r ≤ w ∧ Rows Q k
  | .query _ _ k => ∀ rows, Rows Q (k rows)

namespace Rows

variable {Q : α → Prop}

/-- Sequencing: the follower runs on every value `p` returns. -/
theorem bind {Q' : β → Prop} {p : VerifierProgram α} {f : α → VerifierProgram β}
    (hp : Rows Q p) (hf : ∀ a, Q a → Rows Q' (f a)) : Rows Q' (p >>= f) := by
  show Rows Q' (p.bind f)
  induction p with
  | ret a => exact hf a hp
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample k ih => exact fun x ↦ ih x (hp x)
  | grind b k ih => exact ih hp
  | commit ht w r k ih => exact ⟨hp.1, ih hp.2⟩
  | query i ps k ih => exact fun rows ↦ ih rows (hp rows)

/-- A return. -/
theorem ret {a : α} (h : Q a) : Rows Q (VerifierProgram.ret a) := h

/-- A proof of work. -/
theorem grindP (b : ℕ) : Rows (fun _ ↦ True) (grindProofOfWork b) := by
  unfold grindProofOfWork
  split <;> trivial

/-- An opening. -/
theorem queryP (i : ℕ) (ps : List ℕ) : Rows (fun _ ↦ True) (queryOpenings i ps) :=
  fun _ ↦ trivial

/-- A commitment whose proofs carry at most a leaf. -/
theorem commitP {ht w r : ℕ} (h : r ≤ w) : Rows (fun _ ↦ True) (readCommitment ht w r) :=
  ⟨h, trivial⟩

/-- The program after a history. -/
theorem after {p : VerifierProgram α} (hp : Rows Q p) :
    ∀ {l : List Ev} {q : VerifierProgram α}, p.after l = some q → Rows Q q := by
  induction p with
  | ret a | fail =>
    intro l q h
    rcases l with _ | ⟨e, l⟩
    · simp only [VerifierProgram.after, Option.some.injEq] at h
      exact h ▸ hp
    · cases e <;> simp [VerifierProgram.after] at h
  | read k ih | sample k ih | query i ps k ih =>
    intro l q h
    rcases l with _ | ⟨e, l⟩
    · simp only [VerifierProgram.after, Option.some.injEq] at h
      exact h ▸ hp
    · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      exact ih _ (hp _) h
  | grind b k ih =>
    intro l q h
    rcases l with _ | ⟨e, l⟩
    · simp only [VerifierProgram.after, Option.some.injEq] at h
      exact h ▸ hp
    · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      split at h
      · exact ih hp h
      · cases h
  | commit ht w r k ih =>
    intro l q h
    rcases l with _ | ⟨e, l⟩
    · simp only [VerifierProgram.after, Option.some.injEq] at h
      exact h ▸ hp
    · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      split at h
      · exact ih hp.2 h
      · cases h

/-- **The rows fit along every run.** -/
theorem rowsFit {P : VerifierProgram α} (hP : Rows Q P) : RowsFit P :=
  fun _ _ _ _ _ ha ↦ (hP.after ha).1

end Rows

/-- A program that reads no commitment. -/
theorem Moves.rows {Q : α → Prop} {p : VerifierProgram α}
    (h : Moves G64 False Q (fun _ ↦ False) p) : Rows Q p := by
  induction p with
  | ret a => exact h
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (h x)
  | sample k ih => exact fun x ↦ ih x (h x)
  | grind b k ih => exact ih h.2.2
  | commit ht w r k ih => exact h.1.elim
  | query i ps k ih => exact h.1.elim

/-- The ladder's first level folds the lanes. -/
theorem ladder_head_fold {μ R : ℕ} {level : Whir.Level} {rest : List Whir.Level}
    (h : Whir.ladder μ R = some (level :: rest)) : level.fold = Whir.initialFold := by
  unfold Whir.ladder at h
  dsimp only at h
  split_ifs at h
  simp only [Option.some.injEq, Whir.ladderShape] at h
  rcases hq : (Whir.queryTable.getD (R - 1) []).getD (μ - Whir.minLogStack) [] with _ | ⟨q, qs⟩
  · rw [hq] at h
    simp at h
  · rw [hq, List.zipWith_cons_cons, List.cons.injEq] at h
    rw [← h.1]

/-- **The stack's root** carries its committed lanes, at most a leaf's. -/
theorem rows_commitStack (logN logInvRate : ℕ) {lanes : ℕ} (h : lanes ≤ 2 ^ Whir.initialFold) :
    Rows (fun _ ↦ True) (commitStack logN logInvRate lanes) := by
  rw [commitStack_eq]
  refine Rows.bind (Moves.liftOption _).rows fun shape hs ↦ ?_
  obtain ⟨level, rest, hl, rfl⟩ := commitShapeOf_spec hs
  exact Rows.commitP (by rw [ladder_head_fold hl]; exact h)

/-- **The WHIR levels**: every level's commitment carries whole leaves. -/
theorem rows_whirLevels (logN laneFolds : ℕ) (evaluateBasis : List E → E) :
    ∀ (index : ℕ) (levels : List Whir.Level) (s : WhirState),
      Rows (fun _ ↦ True) (whirLevels logN laneFolds evaluateBasis index levels s)
  | _, [], _ => trivial
  | index, level :: rest, s => by
    refine Rows.bind (moves_foldRounds level.fold s).rows fun r _ ↦ ?_
    obtain ⟨s', rounds⟩ := r
    cases rest with
    | nil =>
      exact Rows.bind (Moves.readN _).rows fun _ _ ↦
        Rows.bind (Rows.grindP _) fun _ _ ↦
          Rows.bind (moves_sampleQueriesAux _ _ _).rows fun _ _ ↦
            Rows.bind (Rows.queryP _ _) fun _ _ ↦
              Rows.bind (Moves.require _).rows fun _ _ ↦
                Rows.bind (moves_sumcheck (by norm_num) _ _).rows fun r _ ↦ by
                  obtain ⟨tail, claim⟩ := r
                  exact ((Moves.require _).mono (fun _ h ↦ h) id (fun _ _ ↦ trivial)
                    (fun _ h ↦ h)).rows
    | cons next rest' =>
      exact Rows.bind (Rows.commitP le_rfl) fun _ _ ↦
        Rows.bind (Moves.readN _).rows fun _ _ ↦
          Rows.bind (Rows.grindP _) fun _ _ ↦
            Rows.bind (Moves.sampleN _).rows fun _ _ ↦
              Rows.bind Moves.readE.rows fun _ _ ↦
                Rows.bind (Rows.grindP _) fun _ _ ↦
                  Rows.bind (moves_sampleQueriesAux _ _ _).rows fun _ _ ↦
                    Rows.bind Moves.sampleE.rows fun _ _ ↦
                      Rows.bind (Rows.queryP _ _) fun _ _ ↦
                        rows_whirLevels logN laneFolds evaluateBasis (index + 1)
                          (next :: rest') _

theorem rows_verifyStackedOpening (stackLog logInvRate : ℕ) (claims : List StackClaim) :
    Rows (fun _ ↦ True) (verifyStackedOpening stackLog logInvRate claims) := by
  rw [verifyStackedOpening_nf]
  exact Rows.bind (Moves.require _).rows fun _ _ ↦ Rows.bind Moves.sampleE.rows fun _ _ ↦
    Rows.bind (Moves.liftOption _).rows fun _ _ ↦ rows_whirLevels _ _ _ _ _ _

end
end Pcs.Whir.Sound
