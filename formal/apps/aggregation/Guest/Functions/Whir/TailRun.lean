/-
  Guest.Functions.Whir.TailRun

  The closing sumcheck over the final lane's low part, as `opening_tail_round` runs it round by
  round.
-/

module

public import Guest.Functions.FiatShamir.TailRoundP
public import Guest.Functions.Whir.Folds
import Guest.Functions.Sumcheck.Run
public import Guest.Functions.Common.Sponge
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.List.GetD

/-!
# The closing rounds

`tailRun pairs S claim`: round by round, the two words `c0, c2` absorbed on the state `S`, the
challenge `r` squeezed, the claim `c0 + r (claim + (1 + r) c2)` (`opening_tail_round`'s);
the challenges, the final claim and the state left. `sumcheck_tail_run`: `sumcheck claim 3`
over `n` plain rounds runs it. `tailRun_add`: the claim enters linearly, with the factor the
product of the challenges. `osTailRounds_sound`, `osTail_sound`: the template's closing rounds
(`opening_tail_round` calls) run `tailRun` over their words from the state the pointer names, the challenges stored in `tail_challenges`.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop Common.Transcript
open Common

@[expose] public section

/-- The closing rounds on the words `pairs`, from the state `S` and the claim: the challenges, the
final claim, the state left. -/
def tailRun : List (E × E) → KeccakState → E → List E × E × KeccakState
  | [], S, claim => ([], claim, S)
  | (c0, c2) :: rest, S, claim =>
    let s := (⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve
    let t := tailRun rest s.squeeze.2.state (c0 + s.squeeze.1 * (claim + (1 + s.squeeze.1) * c2))
    (s.squeeze.1 :: t.1, t.2.1, t.2.2)

/-- The words of the closing rounds. -/
def tailWords (pairs : List (E × E)) : List E := pairs.flatMap fun p ↦ [p.1, p.2]

/-- **`sumcheck claim 3` over plain rounds runs the closing rounds.** -/
theorem sumcheck_tail_run : ∀ (pairs : List (E × E)) (S : KeccakState) (claim : E),
    RunsTo (sumcheck claim 3 (List.replicate pairs.length none)) ⟨S, []⟩ (tailWords pairs)
      ((tailRun pairs S claim).1, (tailRun pairs S claim).2.1)
      ⟨(tailRun pairs S claim).2.2, []⟩
  | [], S, claim => runsTo_sumcheck_nil _ _ _
  | (c0, c2) :: rest, S, claim => by
    have ih := sumcheck_tail_run rest
      ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.2.state
      (c0 + ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.1 *
        (claim + (1 + ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.1) * c2))
    have h := runsTo_sumcheck_cons (runsTo_roundPolyNone ⟨S, []⟩ claim c0 [c2] 3 rfl (by decide))
      (s1 := ((⟨S, []⟩ : Fs).absorb c0 dsObserve).absorbAll [c2] dsObserve)
      (by
        rw [← tail_eval]
        exact ih)
    exact h

/-- **The claim enters the closing rounds linearly**, with the factor the product of their
challenges. -/
theorem tailRun_add : ∀ (pairs : List (E × E)) (S : KeccakState) (claim D : E),
    (tailRun pairs S (claim + D)).2.1 = (tailRun pairs S claim).2.1 +
      (tailRun pairs S claim).1.prod * D ∧
      (tailRun pairs S (claim + D)).1 = (tailRun pairs S claim).1 ∧
      (tailRun pairs S (claim + D)).2.2 = (tailRun pairs S claim).2.2
  | [], _, _, _ => by simp [tailRun]
  | (c0, c2) :: rest, S, claim, D => by
    set r := ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.1
    have e : c0 + r * (claim + D + (1 + r) * c2) = c0 + r * (claim + (1 + r) * c2) + r * D := by ring
    obtain ⟨h1, h2, h3⟩ := tailRun_add rest
      ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.2.state
      (c0 + r * (claim + (1 + r) * c2)) (r * D)
    simp only [tailRun, List.prod_cons]
    rw [e, h1, h2, h3]
    refine ⟨by ring, rfl, rfl⟩

theorem tailWords_length : ∀ pairs : List (E × E), (tailWords pairs).length = 2 * pairs.length
  | [] => rfl
  | p :: ps => by
    rw [show tailWords (p :: ps) = [p.1, p.2] ++ tailWords ps from rfl, List.length_append,
      tailWords_length ps]
    simp; ring

/-! ## The template's closing rounds -/

variable {C : CallRel} {rd : Reader} {σ : Val}

/-- **One `opening_tail_round` call**, from the sponge holding `S` (its pointer materialized), its
challenge stored at `tch·g^j`. -/
theorem osTailRound_sound (hT : ∀ a r, C fn_idx% «opening_tail_round» a r → MeaningOpeningTailRound rd a r)
    {tch j : ℕ} {s : OsSt} {S : KeccakState} (ht : SpOf rd σ s S)
    (hco : s.co < u128Bound) (hok : AllOk C rd σ (osTailRound tch j s).1) :
    ∃ c0 c2 : E, ReadsAt rd (s.cur σ) [c0, c2] ∧
      PtrOf rd (σ (.n (osTailRound tch j s).2.sp))
        ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.2.state ∧
      σ (.n (osTailRound tch j s).2.claim) =
        c0 + ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.1 *
          (σ (.n s.claim) + (1 + ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.1) * c2) ∧
      LoadHolds rd (σ (.n tch)) j ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.1 ∧
      (osTailRound tch j s).2.cur σ = s.cur σ * gen ^ 2 ∧ (osTailRound tch j s).2.co = 0 := by
  unfold osTailRound at hok ⊢
  simp only [allOk_append] at hok
  obtain ⟨hpt, hcu, hcall⟩ := hok
  obtain ⟨hptr, -⟩ := osPtr_ptrOf hpt ht
  have ecu := osCurS_val (s := (osPtr s).2) hco hcu
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_call, stmtOk_atom, holds_load, osLd,
    List.map_cons, List.map_nil, osRun, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, Nat.add_zero] at hcall
  obtain ⟨hc, hl⟩ := hcall
  obtain ⟨c0, c2, hrd, t', ht', -, hret⟩ := (hT _ _ hc).sound hptr
  simp only [List.cons.injEq, and_true] at hret
  obtain ⟨e0, e1, e2, e3⟩ := hret
  rw [ecu, show OsSt.cur σ (osPtr s).2 = s.cur σ from rfl] at hrd e1
  refine ⟨c0, c2, hrd, e0 ▸ ht'.ptrOf, e2, e3 ▸ hl, ?_, rfl⟩
  simp only [OsSt.cur, pow_zero, mul_one]
  exact e1

/-- **The closing rounds `j .. j + n - 1`**, run `tailRun` over their words from the
state the sponge holds and the guest's claim, the challenges stored from `tch·g^j`. -/
theorem osTailRounds_sound (hT : ∀ a r, C fn_idx% «opening_tail_round» a r → MeaningOpeningTailRound rd a r)
    (tch : ℕ) : ∀ (n j : ℕ) (s : OsSt) (S : KeccakState), SpOf rd σ s S →
      s.co < u128Bound → AllOk C rd σ (osTailRounds tch j n s).1 →
      ∃ pairs : List (E × E), pairs.length = n ∧ ReadsAt rd (s.cur σ) (tailWords pairs) ∧
        SpOf rd σ (osTailRounds tch j n s).2 (tailRun pairs S (σ (.n s.claim))).2.2 ∧
        σ (.n (osTailRounds tch j n s).2.claim) = (tailRun pairs S (σ (.n s.claim))).2.1 ∧
        (∀ i < n, LoadHolds rd (σ (.n tch)) (j + i)
          ((tailRun pairs S (σ (.n s.claim))).1.getD i 0)) ∧
        (tailRun pairs S (σ (.n s.claim))).1.length = n ∧
        (osTailRounds tch j n s).2.cur σ = s.cur σ * gen ^ (2 * n) ∧
        (osTailRounds tch j n s).2.co < u128Bound
  | 0, j, s, S, ht, hco, _ => by
    refine ⟨[], rfl, readsAt_nil _ _, ht, rfl, fun i h ↦ absurd h (Nat.not_lt_zero _), rfl,
      by simp [osTailRounds], hco⟩
  | n + 1, j, s, S, ht, hco, hok => by
    simp only [osTailRounds] at hok ⊢
    rw [allOk_append] at hok
    obtain ⟨c0, c2, hrd0, ht0, hcl0, hl0, hcur0, hco0⟩ := osTailRound_sound hT ht hco hok.1
    obtain ⟨pairs, hpl, hrd, ht', hcl, hst, hTl, hcur, hco'⟩ :=
      osTailRounds_sound hT tch n (j + 1) (osTailRound tch j s).2 _
        (show SpOf rd σ (osTailRound tch j s).2 _ from ht0)
        (by rw [hco0]; unfold u128Bound; positivity) hok.2
    rw [hcl0] at ht' hcl hst hTl
    refine ⟨(c0, c2) :: pairs, by simp [hpl], ?_, ht', hcl, ?_, ?_, ?_, hco'⟩
    · have e : tailWords ((c0, c2) :: pairs) = [c0, c2] ++ tailWords pairs := rfl
      rw [e]
      exact readsAt_append hrd0 (by rw [show [c0, c2].length = 2 from rfl, ← hcur0]; exact hrd)
    · intro i hi
      rcases i with _ | i
      · simpa [tailRun] using hl0
      · have := hst i (by omega)
        rw [show j + 1 + i = j + (i + 1) by ring] at this
        simpa [tailRun] using this
    · simp [tailRun, hTl]
    · rw [hcur, hcur0, mul_assoc, ← pow_add]; ring_nf

theorem osTailRounds_mats (tch : ℕ) :
    ∀ (j n : ℕ) (s : OsSt), (osTailRounds tch j n s).2.mats = s.mats
  | _, 0, _ => rfl
  | j, n + 1, _ => osTailRounds_mats tch (j + 1) n _

theorem osTail_mats (c : OsCfg) (s : OsSt) : (osTail c s).2.1.mats = s.mats :=
  osTailRounds_mats _ 0 c.yrLog _

theorem osTailRounds_rts (tch : ℕ) : ∀ (j n : ℕ) (s : OsSt), (osTailRounds tch j n s).2.rts = s.rts
  | _, 0, _ => rfl
  | j, n + 1, _ => osTailRounds_rts tch (j + 1) n _

theorem osTail_rts (c : OsCfg) (s : OsSt) : (osTail c s).2.1.rts = s.rts :=
  osTailRounds_rts _ 0 c.yrLog _

/-- **The closing rounds** into `tail_challenges` at `tch`. -/
theorem osTail_sound (hT : ∀ a r, C fn_idx% «opening_tail_round» a r → MeaningOpeningTailRound rd a r)
    {c : OsCfg} {s : OsSt} {S : KeccakState} (ht : SpOf rd σ s S)
    (hco : s.co < u128Bound) (hok : AllOk C rd σ (osTail c s).1) :
    ∃ pairs : List (E × E), pairs.length = c.yrLog ∧ ReadsAt rd (s.cur σ) (tailWords pairs) ∧
      SpOf rd σ (osTail c s).2.1 (tailRun pairs S (σ (.n s.claim))).2.2 ∧
      σ (.n (osTail c s).2.1.claim) = (tailRun pairs S (σ (.n s.claim))).2.1 ∧
      ReadsAt rd (σ (.n (osTail c s).2.2)) (tailRun pairs S (σ (.n s.claim))).1 ∧
      (tailRun pairs S (σ (.n s.claim))).1.length = c.yrLog := by
  unfold osTail at hok ⊢
  simp only [allOk_append] at hok
  obtain ⟨-, hR, -⟩ := hok
  obtain ⟨pairs, hpl, hrd, ht', hcl, hst, hTl, -, -⟩ :=
    osTailRounds_sound hT (s.k + 1) c.yrLog 0 { s with k := s.k + 2 } S ht hco hR
  dsimp only at ht' hcl hst hTl
  refine ⟨pairs, hpl, hrd, ht', hcl, fun i hi ↦ ?_, hTl⟩
  have := hst i (by rw [← hTl]; exact hi)
  rw [Nat.zero_add, List.getD_eq_getElem _ _ hi] at this
  exact this

end
end LeanVM.Guest.Functions.Whir
