/-
  LeanVM.Guest.B1.Shift.Sound

  `verify_shift` is the statement's shift sumcheck, on a table's reader.
-/

module

public import LeanVM.Guest.B1.Shift.Weights
public import LeanVM.Guest.B1.Shift.Rounds
public import LeanVM.Guest.B1.Shift.Loop
public import Statement.Verifier.Lib
import LeanVM.Guest.B1.Shift.Round
import LeanVM.Guest.B1.Common.Run
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.Value.FieldBits
import LeanVM.Protocol.Verifier.EqKernel
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# `verify_shift`, soundly

On a table's reader and a token naming `S`, `verify_shift`'s relation is a run of the statement's
`verifyShift` (`Statement/Verifier/Lib.lean`) from `⟨S, []⟩` on the words at its cursor
(`verify_shift_sound`): its squeezes are `sampleChallenges shiftWordBits` (`SqueezesR`), read back
(`vsLd_sound`); its claim on the claims' words is the statement's (`vsClaimE_eq`); the rounds are
its sumcheck (`shift_rounds_run`, through the loop `shift_loop_sound`); it reads `I`, which stays
waiting for `verify_keccak`, and writes the weights the statement returns (`vsCs_eq`, `vsIns_eq`),
the output words' value the last claim plus `eq·I`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **`verify_shift(fs0, cursor, tau_g, chi, words, rho, weights, tabs)`**, on a table's reader
from a token naming `S`, at `tau_g = g^τ`, the table's point `chis` at `chi` and its claims on the
output words `out`, the previous words `prev` and the input words `input` at `words`: the words
`xs` at the cursor are a run of `verifyShift` to the point at `rho`, the output words' claim (the
bit weights of `cs`, its value `X`) and the input words' (the weights `ins`, the value `I`, waiting);
`cs ++ ins` are at `weights`; it returns the token of the sponge's state, the cursor past `xs`, `I`
and `X`. -/
def MeaningVerifyShift (rd : Reader) : List E → List E → Prop
  | [fs0, cur, tg, chi, words, rho, wts, _], rets =>
      rd.free = false → rd.rows ≤ 2 ^ 30 → ∀ S : KeccakState, rd.TokenOf fs0 S →
      ∀ (τ : ℕ) (chis out input prev : List E), 0 < τ → τ ≤ 28 → tg = gen ^ τ → τ ≤ chis.length →
        ReadsAt rd chi chis → out.length = keccakOutputWords → input.length = keccakInputWords →
        prev.length = keccakPrevWords.length → ReadsAt rd words (out ++ prev ++ input) →
        ∃ (xs point cs ins : List E) (X I t' : E) (s' : Fs), ReadsAt rd cur xs ∧
          RunsTo (verifyShift (chis.take τ) out input prev) ⟨S, []⟩ xs
            (point, (keccakOutputWeights cs, X), (ins, I)) s' ∧
          s'.pend = [(I, dsObserve)] ∧ rd.TokenOf t' s'.state ∧ ReadsAt rd rho point ∧
          point.length = τ ∧ ReadsAt rd wts (cs ++ ins) ∧ cs.length = keccakOutputWords ∧
          ins.length = keccakInputWords ∧ rets = [t', cur * gen ^ xs.length, I, X]
  | _, _ => False

/-- `verify_shift` is sound on the reader `rd`. -/
def verify_shift_SpecP (P : Program) (rd : Reader) : Prop :=
  ∀ (args rets : List E),
    P.Rel rd fn_idx% «verify_shift» args rets → MeaningVerifyShift rd args rets

/-! ## The pieces -/

private theorem readsAt_app {rd : Reader} {p : E} {xs ys : List E} (h1 : ReadsAt rd p xs)
    (h2 : ReadsAt rd (p * gen ^ xs.length) ys) : ReadsAt rd p (xs ++ ys) := by
  intro k hk
  rw [List.length_append] at hk
  by_cases hkx : k < xs.length
  · rw [List.getElem_append_left hkx]; exact h1 k hkx
  · rw [List.getElem_append_right (by omega)]
    have := h2 (k - xs.length) (by omega)
    rwa [loadHolds_mul_gen_pow, Nat.add_sub_cancel' (by omega)] at this

private theorem readsAt_cons_pow {rd : Reader} {p x : E} {j : ℕ} {xs : List E} :
    ReadsAt rd (p * gen ^ j) (x :: xs) ↔
      LoadHolds rd p j x ∧ ReadsAt rd (p * gen ^ (j + 1)) xs := by
  simp only [ReadsAt, List.length_cons, Nat.forall_lt_succ_left', List.getElem_cons_zero,
    List.getElem_cons_succ, loadHolds_mul_gen_pow, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

private theorem readsAt_cons_zero {rd : Reader} {p x : E} {xs : List E} :
    ReadsAt rd p (x :: xs) ↔ LoadHolds rd p 0 x ∧ ReadsAt rd (p * gen ^ (0 + 1)) xs := by
  have h := readsAt_cons_pow (rd := rd) (p := p) (x := x) (xs := xs) (j := 0)
  rwa [pow_zero, mul_one] at h

private theorem fs_eq_of_pend {s : Fs} (h : s.pend = []) : s = ⟨s.state, []⟩ := by
  cases s; simp_all

/-- The squeezes: their challenges at `rw` from `i`, `SqueezesR`. -/
theorem vsSq_sound {rd : Reader} {rw : E} {k : E → Prop} :
    ∀ (n i : ℕ) (t : E), VsSq rd rw k i n t →
      ∃ rs t', rs.length = n ∧ ReadsAt rd (rw * gen ^ i) rs ∧ SqueezesR rd n t rs t' ∧ k t'
  | 0, _, t, h => ⟨[], t, rfl, readsAt_nil _ _, ⟨rfl, rfl⟩, h⟩
  | n + 1, i, t, h => by
    obtain ⟨-, c, d, t1, hp, hl, h⟩ := h
    obtain ⟨rs, t', hl', hr, hs, hk⟩ := vsSq_sound n (i + 1) t1 h
    exact ⟨c :: rs, t', by simp [hl'], readsAt_cons_pow.mpr ⟨hl, hr⟩,
      ⟨c, d, t1, rs, (permV_iff rfl _ _ _ _).mp hp, rfl, hs⟩, hk⟩

/-- A run of loads at the offsets `is`: the words loaded. -/
theorem vsLd_sound {rd : Reader} {p : E} {k : List E → Prop} :
    ∀ (is : List ℕ) (acc : List E), VsLd rd p k is acc →
      ∃ xs : List E, xs.length = is.length ∧
        (∀ n < is.length, LoadHolds rd.read p (is.getD n 0) (xs.getD n 0)) ∧ k (acc ++ xs)
  | [], acc, h => ⟨[], rfl, fun n hn ↦ absurd hn (by simp), by rw [List.append_nil]; exact h⟩
  | i :: is, acc, h => by
    obtain ⟨x, hx, h⟩ := h
    obtain ⟨xs, hl, hr, hk⟩ := vsLd_sound is _ h
    refine ⟨x :: xs, by simp [hl], fun n hn ↦ ?_, by simpa using hk⟩
    rcases n with _ | n
    · simpa using hx
    · simpa using hr n (by simp at hn; omega)

/-- A run of stores from offset `i`: the words stored. -/
theorem vsSt_sound {rd : Reader} {p : E} {k : Prop} :
    ∀ (vs : List E) (i : ℕ), VsSt rd p k i vs →
      (∀ n < vs.length, LoadHolds rd.read p (i + n) (vs.getD n 0)) ∧ k
  | [], _, h => ⟨fun n hn ↦ absurd hn (by simp), h⟩
  | v :: vs, i, ⟨hv, h⟩ => by
    obtain ⟨hr, hk⟩ := vsSt_sound vs (i + 1) h
    refine ⟨fun n hn ↦ ?_, hk⟩
    rcases n with _ | n
    · simpa using hv
    · have := hr n (by simp at hn; omega)
      rwa [show i + 1 + n = i + (n + 1) by omega] at this

/-- Words loaded at the offsets `is` of a run `ws` are those of `ws`. -/
theorem vsLd_eq {rd : Reader} {p : E} {ws xs : List E} {is : List ℕ} (hw : ReadsAt rd p ws)
    (hi : ∀ i ∈ is, i < ws.length) (hl : xs.length = is.length)
    (hx : ∀ n < is.length, LoadHolds rd.read p (is.getD n 0) (xs.getD n 0)) :
    xs = is.map (ws.getD · 0) := by
  refine List.ext_getElem (by simp [hl]) fun n h1 h2 ↦ ?_
  have hn : n < is.length := by simpa using h2
  have hk := hi _ (List.getElem_mem hn)
  have h := hx n hn
  rw [List.getD_eq_getElem _ _ hn, List.getD_eq_getElem _ _ h1] at h
  rw [List.getElem_map, List.getD_eq_getElem _ _ hk]
  exact loadHolds_unique h (hw _ hk)

/-- A run of stores from `0` is read at `p`. -/
theorem readsAt_of_vsSt {rd : Reader} {p : E} {vs : List E}
    (h : ∀ n < vs.length, LoadHolds rd.read p (0 + n) (vs.getD n 0)) : ReadsAt rd p vs := fun n hn ↦ by
  have := h n hn
  rwa [Nat.zero_add, List.getD_eq_getElem _ _ hn] at this

theorem vsWordIdx_lt : ∀ i ∈ vsWordIdx, i < keccakOutputWords + keccakPrevWords.length + keccakInputWords := by
  decide +kernel

/-- **The statement's shift sumcheck as a run**: the challenges, the rounds' run from the sponge
after them on the claim, `I` read. -/
theorem runsTo_verifyShift {S : KeccakState} {tau out input prev xs pt : List E} {fin : E} {s1 : Fs}
    (hrun : RunsTo (sumcheck (vshClaimOf (vshRs S) out input prev) 3 (List.replicate tau.length none))
      (vshSw S) xs (pt, fin) s1) (I : E) :
    RunsTo (verifyShift tau out input prev) ⟨S, []⟩ (xs ++ [I])
      (pt, (keccakOutputWeights (vshWordsOf (vshRs S) (eqEval tau pt) (nextEval pt tau)), fin + eqEval tau pt * I),
        (((eqKernel (vshRs S)).drop shiftInputBase).take keccakInputWords, I)) (s1.absorb I dsObserve) := by
  have key : verifyShift tau out input prev = (VerifierProgram.sampleChallenges shiftWordBits >>= fun rs =>
      sumcheck (vshClaimOf rs out input prev) 3 (List.replicate tau.length none) >>= fun pv =>
      VerifierProgram.readScalar >>= fun I =>
      (pure (pv.1, (keccakOutputWeights (vshWordsOf rs (eqEval tau pv.1) (nextEval pv.1 tau)),
        pv.2 + eqEval tau pv.1 * I), (((eqKernel rs).drop shiftInputBase).take keccakInputWords, I)) :
        VerifierProgram (List E × (List E × E) × (List E × E)))) := by
    unfold verifyShift vshClaimOf vshWordsOf
    rfl
  rw [key]
  exact RunsTo.of_eq ((runsTo_sampleN _ _).bind (hrun.bind ((runsTo_readE _ I).bind (runsTo_ret _ _)))) rfl
    (by simp) rfl rfl

/-! ## `verify_shift` -/

/-- **`verify_shift` is sound**, in every program that finds it and its loop and whose
`shift_round` is its own. -/
theorem verify_shift_sound (P : Program) [Finds P fn_idx% «verify_shift» Fn.«verify_shift».core]
    [Finds P fn_idx% «verify_shift_loop0» Fn.«verify_shift_loop0».core]
    (hs : shift_round_SpecP P) (rd : Reader) : verify_shift_SpecP P rd := by
  intro args rets h
  rw [rel_iff_fnSem (Finds.find (P := P) (fn := Fn.«verify_shift».core))] at h
  obtain ⟨fs0, cur, tg, chi, words, rho, ow, tabs, rfl⟩ :
      ∃ a b c d e f g i, args = [a, b, c, d, e, f, g, i] := by
    obtain ⟨σ, hp, -⟩ := h
    exact ⟨_, _, _, _, _, _, _, _, hp.symm⟩
  rw [verify_shift_cond] at h
  rw [MeaningVerifyShift]
  intro hf hrows S hS τ chis out input prev hτ0 hτ hτg hchl hchi hol hil hpl hwords
  -- the squeezes
  obtain ⟨-, c, d, t1, hp0, rw, hl0, hsq⟩ := h
  obtain ⟨rs', t7, hrsl, hrsr, hsqr, hk⟩ := vsSq_sound (shiftWordBits - 1) 1 t1 hsq
  have hsq7 : SqueezesR rd shiftWordBits fs0 (c :: rs') t7 :=
    ⟨c, d, t1, rs', (permV_iff rfl _ _ _ _).mp hp0, rfl, hsqr⟩
  have hrs7 : ReadsAt rd rw (c :: rs') := readsAt_cons_zero.mpr ⟨hl0, by simpa using hrsr⟩
  obtain ⟨hrsE, htok7, hpend7⟩ := SqueezesR.sound hf hrows hsq7 hS
  have hrsE' : c :: rs' = vshRs S := hrsE
  -- the challenges and the claims' words read back
  obtain ⟨rs, hrl, hrr, hk⟩ := vsLd_sound _ _ hk
  have hrs : rs = vshRs S := by
    have := vsLd_eq hrs7 (fun i hi ↦ by simp at hi; simp [hrsl]; unfold shiftWordBits at hi ⊢; omega) hrl hrr
    rw [this, ← hrsE']
    refine List.ext_getElem (by simp [hrsl]; rfl) fun n h1 h2 ↦ ?_
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem]
  obtain ⟨xs, hxl, hxr, hk⟩ := vsLd_sound _ _ hk
  have hxs : xs = vsWordIdx.map ((out ++ prev ++ input).getD · 0) :=
    vsLd_eq hwords (fun i hi ↦ by simp [hol, hpl, hil]; exact vsWordIdx_lt i hi) hxl hxr
  simp only [List.nil_append] at hk
  have hrsl' : (vshRs S).length = shiftWordBits := vshRs_length S
  rw [hrs, hxs, vsClaimE_eq hrsl' hol hil hpl] at hk
  -- the records, the loop and the rounds
  obtain ⟨rc, e0, e1, e2, e3, e4, e5, -, hloop, cu, hcu, I, hI, e, he, nx, hnx, hst⟩ := hk
  obtain ⟨hwt, t0, ht0, cl, hcl, hret⟩ := vsSt_sound _ 0 hst
  have hτo : τ < ordG := by unfold ordG; omega
  have hall := shift_loop_sound P hs hτ0 hτo hτg hloop
  have hrec : ReadsAt rd (rc * gen ^ (6 * 0)) [t7, cur, vshClaimOf (vshRs S) out input prev, (1, 1, (0 : E)).1,
      (1, 1, (0 : E)).2.1, (1, 1, (0 : E)).2.2] := by
    rw [Nat.mul_zero, pow_zero, mul_one, readsAt_six]
    exact ⟨e0, e1, e2, e3, e4, e5⟩
  obtain ⟨xr, cs, pt, fin, t', s1, hxrl, hxr', hcsl, hcs, hptl, hpt, hrun, hp1, ht', hlast⟩ :=
    shift_rounds_run hf hrows τ 0 t7 cur _ (1, 1, 0) (vshSw S).state hrec htok7 hall
  have hL : rc * (tg * tg * tg * (tg * tg * tg)) = rc * gen ^ (6 * (0 + τ)) := by
    rw [hτg, zero_add, show 6 * τ = τ * 6 by ring, pow_mul]; ring
  rw [← hL, readsAt_six] at hlast
  obtain ⟨l0, l1, l2, l3, -, l5⟩ := hlast
  obtain rfl := loadHolds_unique ht0 l0
  obtain rfl := loadHolds_unique hcu l1
  obtain rfl := loadHolds_unique he l3
  obtain rfl := loadHolds_unique hnx l5
  obtain rfl := loadHolds_unique hcl l2
  have hcs' : cs = chis.take τ := by
    refine List.ext_getElem (by simp; omega) fun k h1 h2 ↦ loadHolds_unique (rd := rd) (p := chi) (k := k) ?_ ?_
    · have := hcs k h1
      rwa [pow_zero, mul_one] at this
    · rw [List.getElem_take]; exact hchi k (by simp at h2; omega)
  subst hcs'
  obtain ⟨heq, hnext⟩ := shiftProds_eval pt (chis.take τ) (by rw [hptl, hcsl])
  rw [heq, hnext, vsCs_eq hrsl', vsIns_eq hrsl'] at hwt
  rw [heq] at hret
  -- the run
  have hlen : (chis.take τ).length = τ := by simp; omega
  have hrun' := RunsTo.of_eq hrun (fs_eq_of_pend hpend7).symm rfl rfl rfl
  rw [← hlen] at hrun'
  have hrunV := runsTo_verifyShift (S := S) (tau := chis.take τ) (out := out) (input := input) (prev := prev)
    (by unfold vshSw; exact hrun') I
  have hab : s1.absorb I dsObserve = ⟨s1.state, [(I, dsObserve)]⟩ := by
    rw [fs_eq_of_pend hp1]; simp [Fs.absorb, rateScalars]
  refine ⟨xr ++ [I], pt, _, _, _, I, _, s1.absorb I dsObserve, readsAt_app hxr' ?_, hrunV,
    by rw [hab], by rw [hab]; exact ht', by simpa using hpt, hptl, readsAt_of_vsSt hwt,
    by simp [vshWordsOf], by rw [List.length_take, List.length_drop, LeanVM.Protocol.Verifier.eqKernel_length, hrsl']; rfl,
    ?_⟩
  · rw [hxrl]; exact readsAt_cons_zero.mpr ⟨by simpa using hI, readsAt_nil _ _⟩
  · rw [← hret, B1.word_gen]
    simp [hxrl, pow_add, mul_assoc]

end
end LeanVM.Guest.B1
