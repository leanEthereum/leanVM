/-
  Guest.Functions.Whir.Folds

  The template's fold rounds (`opening_round`, inline) run the Spec's `foldRounds`.
-/

module

public import Guest.Functions.Whir.RoundSound
import Guest.Functions.Common.Run
import VCVio.EvalDist.ProbabilityNotation
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# The fold rounds

The guest's cursor read through a valuation `σ` (`OsSt.cur`, `cb·g^co`); the sponge it carries
is the state it holds (`SpOf`: its run's cells or its pointer's), nothing waiting; the padding run holds its constants once set
(`PadOk`). `osRound_sound`: one round inline (its meaning,
`MeaningOpeningRound`, `osRoundCore_mean`) runs `foldRound` (`opening_round_run`);
`osRounds_sound`: `n` of them run `foldRounds n` from a Spec state whose claim is the guest's plus
a deficit `D`, which the rounds scale by their `α`s (the claim enters a round linearly with the
factor `α`, `roundClaim_add`), reading the words at the cursor, `α` stored in `fold_challenges`
and `α, β` in `round_coefs`.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier
  Pcs.Verifier Common.Parameters
open Common

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {c : OsCfg}

/-! ## The running values through a valuation -/

/-- The cursor: its base value times `g^co`. -/
def OsSt.cur (σ : Val) (st : OsSt) : E := σ (.n st.cb) * gen ^ st.co

/-- Words read from `p`, then from past them. -/
theorem readsAt_append {p : E} {xs ys : List E} (h1 : ReadsAt rd p xs)
    (h2 : ReadsAt rd (p * gen ^ xs.length) ys) : ReadsAt rd p (xs ++ ys) := by
  intro k hk
  by_cases h : k < xs.length
  · rw [List.getElem_append_left h]; exact h1 k h
  · rw [List.getElem_append_right (by omega)]
    have := h2 (k - xs.length) (by simp at hk; omega)
    rwa [loadHolds_mul_gen_pow, Nat.add_sub_cancel' (by omega)] at this

theorem readsAt_getD' {p : E} {xs : List E} (h : ReadsAt rd p xs) {j : ℕ} (hj : j < xs.length) :
    LoadHolds rd p j (xs.getD j 0) := by
  rw [List.getD_eq_getElem _ _ hj]; exact h j hj

/-! ## Materialized pointers in the running state -/

theorem osMatS_val {P : List (ℕ × ℕ × ℕ)} {base off : ℕ} {s : OsSt} (hm : MatsOk σ s.mats)
    (h : off < u128Bound) (hok : AllOk C rd σ (osMatS P base off s).1) :
    σ (.n (osMatS P base off s).2.1) = σ (.n base) * gen ^ off ∧
      MatsOk σ (osMatS P base off s).2.2.mats :=
  ⟨osMatP_val hm h hok, osMatsAfter_ok hm h hok⟩

theorem osCurS_val {s : OsSt} (h : s.co < u128Bound) (hok : AllOk C rd σ (osCurS s).1) :
    σ (.n (osCurS s).2.1) = s.cur σ := osMat_val h hok

/-! ## One round -/

/-- The claim enters a round linearly, with the factor `α`. -/
theorem roundClaim_add (claim D alpha beta u0 w c0 c1 : E) :
    roundClaim (claim + D) alpha beta u0 w c0 c1 =
      roundClaim claim alpha beta u0 w c0 c1 + alpha * D := by
  unfold roundClaim; ring

/-- **One round, inline,** runs `foldRound` from a Spec state whose claim is the guest's plus `D`,
from the sponge holding `S`: the five words at the cursor; the new claim the guest's plus `α·D`;
the round's output run holding the sponge left, the padding run set; `α` stored at
`fold_challenges·g^i`, `α, β` at `round_coefs·g^(2i)`. -/
theorem osRound_sound (hgc : GcOk C rd σ) (hwt : WinTabs rd (σ (.n osTabs))) {i : ℕ} {st : OsSt}
    (hz : PadOk σ st.pad) (ws : WhirState) (D : E)
    {S : KeccakState} (ht : SpOf rd σ st S) (hc : ws.claim = σ (.n st.claim) + D)
    (hok : AllOk C rd σ (osRound c i st).1) :
    ∃ (xs : List E) (alpha : E) (round : FoldRound) (S' : KeccakState), xs.length = 5 ∧
      ReadsAt rd (st.cur σ) xs ∧
      RunsTo (foldRound ws) ⟨S, []⟩ xs
        ({ ws with
            claim := σ (.n (osRound c i st).2.claim) + alpha * D
            alphas := ws.alphas ++ [alpha] }, round) ⟨S', []⟩ ∧
      SpOf rd σ (osRound c i st).2 S' ∧ PadOk σ (osRound c i st).2.pad ∧
      (osRound c i st).2.cur σ = st.cur σ * gen ^ 5 ∧ (osRound c i st).2.mats = st.mats ∧
      (osRound c i st).2.co = st.co + 5 ∧ (osRound c i st).2.cb = st.cb ∧
      LoadHolds rd (σ (.n (osFch c))) i alpha ∧
      LoadHolds rd (σ (.n (osCoefs c))) (2 * i) round.alpha ∧
      LoadHolds rd (σ (.n (osCoefs c))) (2 * i + 1) round.beta := by
  have hM := osRoundCore_mean hgc hwt hz ht hok
  obtain ⟨hpad, hM⟩ := hM
  simp only [MeaningOpeningRound] at hM
  obtain ⟨u0, w, c0, c1, n2, hrd, g2, lg, la, lb, hout, hret⟩ := hM
  rw [loadHolds_mul_gen_pow, Nat.add_zero] at lg la
  rw [loadHolds_mul_gen_pow] at lb
  simp only [List.cons.injEq, and_true] at hret
  obtain ⟨-, ecl⟩ := hret
  have hrun := opening_round_run ws S u0 w c0 c1 n2 g2
  refine ⟨[u0, w, c0, c1, n2], (rdG2 S [u0, w, c0, c1] n2).1,
    ⟨(rdG2 S [u0, w, c0, c1] n2).1, (rdG2 S [u0, w, c0, c1] n2).2.squeeze.1⟩,
    (rdG2 S [u0, w, c0, c1] n2).2.squeeze.2.state, rfl, by simpa [OsSt.cur] using hrd, ?_, ?_,
    fun _ h ↦ by cases Option.some.inj h; exact hpad,
    by simp [osRound, OsSt.cur, mul_assoc, ← pow_add], rfl, rfl, rfl, lg, la, lb⟩
  · refine RunsTo.of_eq hrun rfl rfl ?_ rfl
    have e : σ (.n (osRound c i st).2.claim) =
        σ (.n (osRoundD ((osPad st.pad (st.k + 17)).2.2 + 16) + 9)) := rfl
    rw [e, hc, roundClaim_add, ecl]
  · exact hout

/-! ## The rounds -/

instance : Inhabited FoldRound := ⟨⟨0, 0⟩⟩

/-- **The template's `n` rounds run `foldRounds n`** from a Spec state whose claim is the guest's
plus `D`, from the sponge holding `S`: the `5n` words at the cursor; the Spec's claim after them
the guest's plus `D` times the `α`s; the sponge after them holding the sponge left;
the `α`s stored from `fold_challenges·g^i`, the rounds' `α, β` from `round_coefs·g^(2i)`. -/
theorem osRounds_sound (hgc : GcOk C rd σ) (hwt : WinTabs rd (σ (.n osTabs))) :
    ∀ (n i : ℕ) (st : OsSt) (ws : WhirState) (D : E) (S : KeccakState), PadOk σ st.pad →
      SpOf rd σ st S → ws.claim = σ (.n st.claim) + D →
      AllOk C rd σ (osRounds c i n st).1 →
      ∃ (xs gs : List E) (rounds : List FoldRound) (S' : KeccakState), xs.length = 5 * n ∧
        gs.length = n ∧ rounds.length = n ∧ ReadsAt rd (st.cur σ) xs ∧
        RunsTo (foldRounds n ws) ⟨S, []⟩ xs
          ({ ws with
              claim := σ (.n (osRounds c i n st).2.claim) + gs.prod * D
              alphas := ws.alphas ++ gs }, rounds) ⟨S', []⟩ ∧
        SpOf rd σ (osRounds c i n st).2 S' ∧ PadOk σ (osRounds c i n st).2.pad ∧
        (osRounds c i n st).2.cur σ = st.cur σ * gen ^ (5 * n) ∧
        (osRounds c i n st).2.mats = st.mats ∧
        (osRounds c i n st).2.co = st.co + 5 * n ∧ (osRounds c i n st).2.cb = st.cb ∧
        (∀ j < n, LoadHolds rd (σ (.n (osFch c))) (i + j) gs[j]!) ∧
        (∀ j < n, LoadHolds rd (σ (.n (osCoefs c))) (2 * (i + j)) rounds[j]!.alpha ∧
          LoadHolds rd (σ (.n (osCoefs c))) (2 * (i + j) + 1) rounds[j]!.beta)
  | 0, i, st, ws, D, S, hz, ht, hc, _ => by
    refine ⟨[], [], [], S, rfl, rfl, rfl, readsAt_nil _ _, ?_, ht, hz, by simp [osRounds], rfl, rfl,
      rfl, fun j h ↦ absurd h (Nat.not_lt_zero _), fun j h ↦ absurd h (Nat.not_lt_zero _)⟩
    refine RunsTo.of_eq (runsTo_ret _ _) rfl rfl ?_ rfl
    obtain ⟨c, g, gl⟩ := ws
    simp only at hc
    simp [hc, osRounds]
  | n + 1, i, st, ws, D, S, hz, ht, hc, hok => by
    simp only [osRounds] at hok ⊢
    rw [allOk_append] at hok
    obtain ⟨xs0, g0, r0, S0, hx0, hrd0, hrun0, ht0, hz0, hcur0, hm0, hco0, hcb0, lg0, la0, lb0⟩ :=
      osRound_sound hgc hwt hz ws D ht hc hok.1
    obtain ⟨xs, gs, rounds, S', hxl, hgl, hrl, hrd, hrun, ht', hz', hcur, hm', hco', hcb', lg, lc⟩ :=
      osRounds_sound hgc hwt n (i + 1) (osRound c i st).2
        { ws with
          claim := σ (.n (osRound c i st).2.claim) + g0 * D
          alphas := ws.alphas ++ [g0] } (g0 * D) S0 hz0 ht0 rfl hok.2
    refine ⟨xs0 ++ xs, g0 :: gs, r0 :: rounds, S', by simp [hx0, hxl]; ring, by simp [hgl],
      by simp [hrl], ?_, ?_, ht', hz', ?_, by rw [hm', hm0], by rw [hco', hco0]; ring,
      by rw [hcb', hcb0], ?_, ?_⟩
    · exact readsAt_append hrd0 (by rw [hx0, ← hcur0]; exact hrd)
    · have h := hrun0.bind (f := fun p ↦ do
          let (s, round) := p
          let (s, rounds) ← foldRounds n s
          return (s, round :: rounds))
        (hrun.bind (f := fun p ↦ (pure (p.1, r0 :: p.2) : VerifierProgram _)) (runsTo_ret _ _))
      refine RunsTo.of_eq h rfl (by simp) ?_ rfl
      have e : gs.prod * (g0 * D) = g0 * (gs.prod * D) := by ring
      simp only [List.prod_cons, List.append_assoc, List.singleton_append, mul_assoc, e]
    · rw [hcur, hcur0, mul_assoc, ← pow_add]; ring_nf
    · intro j h
      rcases j with _ | j
      · simpa using lg0
      · have := lg j (by omega)
        rw [show i + 1 + j = i + (j + 1) by ring] at this
        simpa using this
    · intro j h
      rcases j with _ | j
      · simpa using ⟨la0, lb0⟩
      · have := lc j (by omega)
        rw [show i + 1 + j = i + (j + 1) by ring] at this
        simpa using this

/-- A run of rounds changes the state's next value, sponge, cursor offset, claim and padding run
alone. -/
theorem osRounds_snd : ∀ (i n : ℕ) (st : OsSt), ∃ k sp run co claim pad,
    (osRounds c i n st).2 =
      { st with k := k, sp := sp, run := run, co := co, claim := claim, pad := pad }
  | _, 0, st => ⟨st.k, st.sp, st.run, st.co, st.claim, st.pad, rfl⟩
  | i, n + 1, st => by
    obtain ⟨k, sp, r, co, cl, pd, h⟩ := osRounds_snd (i + 1) n (osRound c i st).2
    exact ⟨k, sp, r, co, cl, pd, by simp only [osRounds, h]; rfl⟩

end
end LeanVM.Guest.Functions.Whir
