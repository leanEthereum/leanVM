/-
  Snark.Piop.GkrRounds

  The verifier program's sumcheck rounds specified on doom along a history: the history fixes a
  set of candidate oracles, none of which puts the statement in the relation. The proof-of-work
  bound of the sub-programs the GKR walk is built from.
-/

module

public import Snark.Gadgets.BusSpec
public import Iop.Interface.ClaimReduction.Basic

/-!
# Sumcheck rounds on doom along a history

`HDoom` (`Snark.Gadgets.BusSpec`) reads the candidate oracles off the history's first commitment.
A claim reduction runs after any history, and its candidates are fixed by the oracle it is about.
Both are `CDoom cands R x h`: the history `h` fixes a candidate set `cands h`, none of whose oracles
puts `x` in `R` (`RelDoom`). The candidates once fixed stay fixed along extensions
(`CandsStable`), and every candidate set is finite with at most `L₀` elements (`CandsBounded`).
`HDoom` is `CDoom` at the first word's candidates (`hDoom_iff_cDoom`).

* `roundPolySpecC`, `roundChallengeSpecC`, `sumcheckSpecC`: the verifier program's `sumcheck`
  (`Iop.sumcheck`) round by round, as `wireSumcheckSpec` does on `HDoom`, each challenge charged
  `L₀ · d / |E|` (`roundError`), for any oracle family.
* `GrindsLe B p`: every proof of work `p` reaches has at most `B` bits, with its rules for the
  program's building blocks.
-/

namespace Snark.Piop

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Iop Snark.EndToEnd.Front
open OracleComp OracleSpec
open scoped NNReal ENNReal

@[expose] public section

/-! ## Doom along a history -/

section Doom

variable {S : Type} {ι : Type} {O : ι → Type}

/-- **Doom along a history**: the history fixes a set of candidate oracles, none of which puts the
statement `x` in the relation `R`. -/
def CDoom (cands : List Ev → Option (Set (∀ i, O i))) (R : Set ((S × ∀ i, O i) × Unit)) (x : S)
    (h : List Ev) : Prop :=
  ∃ C, cands h = some C ∧ RelDoom C R x

/-- The candidates, once fixed, stay fixed along extensions of the history. -/
def CandsStable (cands : List Ev → Option (Set (∀ i, O i))) : Prop :=
  ∀ h l C, cands h = some C → cands (h ++ l) = some C

/-- Every candidate set is finite with at most `L₀` elements. -/
def CandsBounded (cands : List Ev → Option (Set (∀ i, O i))) (L₀ : ℕ) : Prop :=
  ∀ h C, cands h = some C → C.Finite ∧ C.ncard ≤ L₀

variable {cands : List Ev → Option (Set (∀ i, O i))}

/-- Doom along a history survives later events. -/
theorem CDoom.append (hs : CandsStable cands) {R : Set ((S × ∀ i, O i) × Unit)} {x : S}
    {h : List Ev} (hD : CDoom cands R x h) (l : List Ev) : CDoom cands R x (h ++ l) := by
  obtain ⟨C, hC, hR⟩ := hD
  exact ⟨C, hs h l C hC, hR⟩

/-- The first word's candidates are stable. -/
theorem candsStable_firstWord (c : Word → Set (∀ i, O i)) :
    CandsStable fun h ↦ (firstWord h).map c := fun h l C hC ↦ by
  obtain ⟨W, hW, rfl⟩ := Option.map_eq_some_iff.1 hC
  simp [firstWord_append hW l]

/-- **`HDoom` is doom along a history** at the first word's candidates. -/
theorem hDoom_iff_cDoom (c : Word → Set (∀ i, O i)) (R : Set ((S × ∀ i, O i) × Unit)) (x : S)
    (h : List Ev) : HDoom c R x h ↔ CDoom (fun h ↦ (firstWord h).map c) R x h := by
  constructor
  · rintro ⟨W, hW, hR⟩
    exact ⟨c W, by simp [hW], hR⟩
  · rintro ⟨C, hC, hR⟩
    obtain ⟨W, hW, rfl⟩ := Option.map_eq_some_iff.1 hC
    exact ⟨W, hW, hR⟩

/-- One fixed candidate set is stable. -/
theorem candsStable_const (C : Set (∀ i, O i)) : CandsStable fun _ ↦ some C :=
  fun _ _ _ h ↦ h

end Doom

/-! ## The wire's sumcheck on doom along a history -/

section Sumcheck

variable {ι : Type} {O : ι → Type} [∀ i, OracleInterface (O i)] {X : Type} {d : ℕ}
  (Φ : SumcheckRound.Family E X O Unit d) (cands : List Ev → Option (Set (∀ i, O i)))

omit [∀ i, OracleInterface (O i)] in
/-- The message's doom from the stage's: any message is recorded. -/
theorem cDoom_relMid {j : ℕ} {s : SumcheckRound.Stmt X E j} {h : List Ev}
    (hD : CDoom cands (SumcheckRound.rel Φ j) s h) (q : SumcheckRound.Message E d) :
    CDoom cands (SumcheckRound.relMid Φ j) (s, q) h := by
  obtain ⟨C, hC, hR⟩ := hD
  exact ⟨C, hC, say_keep (SumcheckRound.sendPolySecurity j Φ) hR q rfl⟩

/-- What a round's wire polynomial gives: `d + 1` coefficients that pass the protocol's check at
the running claim, and doom after the protocol's message. -/
def RoundPolyPostC (j : ℕ) (s : SumcheckRound.Stmt X E j) (eq : Option E) (msg : List E)
    (h : List Ev) : Prop :=
  msg.length = d + 1 ∧ SumcheckRound.weightedSum d (wireDomain eq) (toMessage d msg) = s.2.2 ∧
    CDoom cands (SumcheckRound.relMid Φ j) (s, toMessage d msg) h

variable {εmax T : ENNReal}

/-- **The wire's round polynomial** on doom along a history (`wireRoundPolySpec` on `HDoom`):
reading it keeps doom, and it returns the protocol's message, which passes the check and is
doomed; the grind for the round's degree keeps doom. It starts with a read: its lead is `0`. -/
noncomputable def roundPolySpecC (hs : CandsStable cands) (hd : 1 ≤ d) (j : ℕ)
    (s : SumcheckRound.Stmt X E j) (eq : Option E) (hT : T ≤ εmax) :
    Spec (sumcheckRoundPoly (d + 1) s.2.2 eq) (CDoom cands (SumcheckRound.rel Φ j) s)
      (RoundPolyPostC Φ cands j s eq) εmax 0 T :=
  have hr : ∀ h x, CDoom cands (SumcheckRound.rel Φ j) s h →
      CDoom cands (SumcheckRound.rel Φ j) s (h ++ [Ev.read x]) := fun _ _ hD ↦ hD.append hs _
  match eq with
  | none =>
    (Spec.readE (Post := fun _ h ↦ CDoom cands (SumcheckRound.rel Φ j) s h)
      (fun h₀ x hp ↦ hr h₀ x hp) ((grindLead_le _ T).trans hT)).bind' fun c ↦
      (readNSpec (CDoom cands (SumcheckRound.rel Φ j) s) hr
        ((grindLead_le _ T).trans hT) (d + 1 - 2)).bind' fun tail ↦
        (grindKeepSpec
          (fun h ↦ tail.length = d + 1 - 2 ∧ CDoom cands (SumcheckRound.rel Φ j) s h)
          (fun _ l hp ↦ ⟨hp.1, hp.2.append hs l⟩) (grindingBits (d + 1 - 1)) hT).bind' fun _ ↦
        (Spec.ret (Post := RoundPolyPostC Φ cands j s none)
          (c :: (s.2.2 + sumE tail) :: tail)).mono
          (fun h hp ↦ ⟨by simp [hp.1]; omega, weightedSum_plain _ _ _ (by rw [hp.1]; omega),
            cDoom_relMid Φ cands hp.2 _⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | some r =>
    Spec.congr (show (do
        let tail ← VerifierProgram.readScalars (d - 1 + 1)
        VerifierProgram.grindProofOfWork (grindingBits (d + 1 - 1 + 1))
        return (s.2.2 + r * sumE tail) :: tail : VerifierProgram (List E)) =
          sumcheckRoundPoly (d + 1) s.2.2 (some r) by
        show _ = (do
          let tail ← VerifierProgram.readScalars (d + 1 - 1)
          VerifierProgram.grindProofOfWork (grindingBits (d + 1 - 1 + 1))
          return (s.2.2 + r * sumE tail) :: tail)
        rw [show d - 1 + 1 = d + 1 - 1 by omega])
      ((readNSuccSpec (CDoom cands (SumcheckRound.rel Φ j) s) hr
        ((grindLead_le _ T).trans hT) (d - 1)).bind' fun tail ↦
        (grindKeepSpec
          (fun h ↦ tail.length = d - 1 + 1 ∧ CDoom cands (SumcheckRound.rel Φ j) s h)
          (fun _ l hp ↦ ⟨hp.1, hp.2.append hs l⟩) (grindingBits (d + 1 - 1 + 1)) hT).bind' fun _ ↦
        (Spec.ret (Post := RoundPolyPostC Φ cands j s (some r))
          ((s.2.2 + r * sumE tail) :: tail)).mono
          (fun h hp ↦ ⟨by simp [hp.1]; omega, weightedSum_eq _ _ _ (by rw [hp.1]; omega),
            cDoom_relMid Φ cands hp.2 _⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)

open Classical in
/-- **A round's challenge** on doom along a history: from a doomed message that passes the check,
it escapes doom on the next stage with probability at most `L₀ · d / |E|`. -/
noncomputable def roundChallengeSpecC {m : ℕ} (H : Φ.Consistent m) (S : Φ.Sound m) {L₀ : ℕ}
    (hs : CandsStable cands) (hb : CandsBounded cands L₀) (j : ℕ) (hj : j < m)
    (s : SumcheckRound.Stmt X E j) (eq : Option E) (hw : Φ.weight s.1 j = wireDomain eq)
    (msg : List E) :
    Spec VerifierProgram.sampleChallenge (RoundPolyPostC Φ cands j s eq msg)
      (fun c h ↦ CDoom cands (SumcheckRound.rel Φ (j + 1)) (s.1, (s.2.1.push c, polyEval msg c)) h)
      εmax (roundError L₀ d + T) T :=
  Spec.sampleE (roundError L₀ d) fun h₀ hpre ↦ by
    obtain ⟨hlen, hcheck, C, hC, hR⟩ := hpre
    obtain ⟨hfin, hcard⟩ := hb h₀ C hC
    refine le_trans ?_ (draw_escape_le (SumcheckRound.drawChallengeSecurity j Φ H S hj) hfin hcard
      hR (by rw [SumcheckRound.check, hw, hcheck]; exact decide_eq_true rfl))
    gcongr with c _
    intro hR'
    refine ⟨C, hs _ _ _ hC, ?_⟩
    have he := evaluate_toMessage msg hlen c
    simp only [SumcheckRound.next, he] at hR'
    exact hR'

/-- What the wire's sumcheck gives from stage `j`: doom on its last stage `m`, at the point the
challenges complete and the final claim. -/
def SumcheckPostC (x : X) (m : ℕ) {j : ℕ} (cv : Vector E j) (r : List E × E) (h : List Ev) :
    Prop :=
  j + r.1.length = m ∧
    CDoom cands (SumcheckRound.rel Φ m) (x, (vecOf m (cv.toList ++ r.1), r.2)) h

/-- **The wire's sumcheck** on doom along a history (`wireSumcheckSpec` on `HDoom`) from stage
`j`, the rounds' modes given by `eqs`: to doom on the last stage `m`, each challenge charged
`L₀ · d / |E|`. -/
noncomputable def sumcheckSpecC {m : ℕ} (H : Φ.Consistent m) (S : Φ.Sound m) {L₀ : ℕ}
    (hs : CandsStable cands) (hb : CandsBounded cands L₀) (hd : 1 ≤ d)
    (he : roundError L₀ d + T ≤ εmax) (x : X) :
    (eqs : List (Option E)) → (j : ℕ) → (cv : Vector E j) → (claim : E) →
      j + eqs.length = m → (∀ k (hk : k < eqs.length), Φ.weight x (j + k) = wireDomain eqs[k]) →
      Spec (sumcheck claim (d + 1) eqs) (CDoom cands (SumcheckRound.rel Φ j) (x, (cv, claim)))
        (SumcheckPostC Φ cands x m cv) εmax (sumcheckLead eqs T) T
  | [], j, cv, claim, hj, _ =>
    (Spec.ret (Post := SumcheckPostC Φ cands x m cv) ([], claim)).mono (fun h hp ↦ by
      obtain rfl : m = j := by simpa using hj.symm
      exact ⟨rfl, by simpa [vecOf_toList] using hp⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | eq :: eqs, j, cv, claim, hj, hw =>
    (roundPolySpecC (T := roundError L₀ d + sumcheckLead eqs T) Φ cands hs hd j (x, (cv, claim))
      eq (le_trans (add_le_add_right (sumcheckLead_le eqs T) _) he)).bind' fun msg ↦
      (roundChallengeSpecC Φ cands H S hs hb j (by simp at hj; omega) (x, (cv, claim)) eq
        (hw 0 (by simp)) msg).bind' fun c ↦
        (sumcheckSpecC H S hs hb hd he x eqs (j + 1) (cv.push c) (polyEval msg c)
          (by simp at hj; omega)
          (fun k hk ↦ by
            have h := hw (k + 1) (by simp; omega)
            rwa [show j + (k + 1) = j + 1 + k by omega] at h)).bind'
          fun ⟨pt, fin⟩ ↦ (Spec.ret (Post := SumcheckPostC Φ cands x m cv) (c :: pt, fin)).mono
            (fun h hp ↦ ⟨by have := hp.1; dsimp only at this ⊢; simp only [List.length_cons]; omega,
              by simpa [Vector.toList_push] using hp.2⟩)
            (fun _ _ h ↦ h)
            le_rfl le_rfl le_rfl

end Sumcheck

/-! ## Proofs of work -/

section Grinds

variable {α β : Type}

/-- **Every proof of work `p` reaches has at most `B` bits.** -/
def GrindsLe (B : ℕ) (p : VerifierProgram α) : Prop :=
  ∀ l b k, p.after l = some (.grind b k) → b ≤ B

/-- More numerators, no fewer bits. -/
theorem grindingBits_mono {a b : ℕ} (h : a ≤ b) : grindingBits a ≤ grindingBits b := by
  unfold grindingBits
  split_ifs with ha hb hb
  · exact le_rfl
  · exact Nat.sub_le_sub_right (Nat.zero_le _) _
  · omega
  · have : Nat.log2 (a - 1) ≤ Nat.log2 (b - 1) := by
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
      exact Nat.log_mono_right (by omega)
    omega

namespace GrindsLe

variable {B : ℕ}

theorem ret (a : α) : GrindsLe B (VerifierProgram.ret a) := fun l b k h ↦ by
  cases l <;> simp [VerifierProgram.after] at h

theorem fail : GrindsLe B (VerifierProgram.fail : VerifierProgram α) := fun l b k h ↦ by
  cases l <;> simp [VerifierProgram.after] at h

theorem bind {p : VerifierProgram α} {f : α → VerifierProgram β} (hp : GrindsLe B p)
    (hf : ∀ a, GrindsLe B (f a)) : GrindsLe B (p >>= f) :=
  VerifierProgram.grind_le_bind hp hf

theorem read {k : E → VerifierProgram α} (hk : ∀ x, GrindsLe B (k x)) :
    GrindsLe B (VerifierProgram.read k) := fun l b k' h ↦ by
  rcases l with _ | ⟨e, l⟩
  · simp [VerifierProgram.after] at h
  · cases e <;> simp [VerifierProgram.after] at h
    exact hk _ l b k' h

theorem sample {k : E → VerifierProgram α} (hk : ∀ x, GrindsLe B (k x)) :
    GrindsLe B (VerifierProgram.sample k) := fun l b k' h ↦ by
  rcases l with _ | ⟨e, l⟩
  · simp [VerifierProgram.after] at h
  · cases e <;> simp [VerifierProgram.after] at h
    exact hk _ l b k' h

theorem grind {b₀ : ℕ} {k : VerifierProgram α} (hb : b₀ ≤ B) (hk : GrindsLe B k) :
    GrindsLe B (VerifierProgram.grind b₀ k) := fun l b k' h ↦ by
  rcases l with _ | ⟨e, l⟩
  · simp only [VerifierProgram.after, Option.some.injEq, VerifierProgram.grind.injEq] at h
    exact h.1 ▸ hb
  · cases e <;> simp [VerifierProgram.after] at h
    exact hk l b k' h.2

theorem readScalars : ∀ n, GrindsLe B (VerifierProgram.readScalars n)
  | 0 => ret _
  | n + 1 => bind (read fun _ ↦ ret _) fun _ ↦ bind (readScalars n) fun _ ↦ ret _

theorem sampleChallenges : ∀ n, GrindsLe B (VerifierProgram.sampleChallenges n)
  | 0 => ret _
  | n + 1 => bind (sample fun _ ↦ ret _) fun _ ↦ bind (sampleChallenges n) fun _ ↦ ret _

theorem grindProofOfWork {b : ℕ} (hb : b ≤ B) :
    GrindsLe B (VerifierProgram.grindProofOfWork b) := by
  unfold VerifierProgram.grindProofOfWork
  split_ifs
  · exact ret _
  · exact grind hb (ret _)

theorem require (c : Prop) [Decidable c] : GrindsLe B (VerifierProgram.require c) := by
  unfold VerifierProgram.require
  split_ifs
  · exact ret _
  · exact fail

theorem sumcheckRoundPoly {count : ℕ} (hc : grindingBits count ≤ B) (claim : E) :
    ∀ eq, GrindsLe B (Iop.sumcheckRoundPoly count claim eq)
  | none => bind (read fun _ ↦ ret _) fun _ ↦ bind (readScalars _) fun _ ↦
      bind (grindProofOfWork ((grindingBits_mono (Nat.sub_le _ _)).trans hc)) fun _ ↦ ret _
  | some _ => bind (readScalars _) fun _ ↦
      bind (grindProofOfWork (by
        rcases Nat.eq_zero_or_pos count with h | h
        · subst h
          exact (grindingBits_mono (show 0 - 1 + 1 ≤ 1 by omega)).trans
            (by rw [show grindingBits 1 = 0 by decide]; exact Nat.zero_le _)
        · rw [Nat.sub_add_cancel h]
          exact hc)) fun _ ↦ ret _

theorem sumcheck {count : ℕ} (hc : grindingBits count ≤ B) :
    ∀ eqs (claim : E), GrindsLe B (Iop.sumcheck claim count eqs)
  | [], _ => ret _
  | eq :: eqs, claim => bind (sumcheckRoundPoly hc claim eq) fun _ ↦
      bind (sample fun _ ↦ ret _) fun _ ↦ bind (sumcheck hc eqs _) fun _ ↦ ret _

end GrindsLe

end Grinds

end
end Snark.Piop
