/-
  LeanVM.Guest.B1.Shift.Complete

  `shift_round`, `verify_shift_loop0` and `verify_shift` are complete at the free reader.
-/

module

public import LeanVM.Guest.B1.Shift.Layout
public import LeanVM.Guest.B1.Shift.Sound
public import LeanVM.Guest.B1.Shift.Body
public import LeanVM.Guest.B1.Shift.Interface
public import LeanVM.Guest.CoreData
import LeanVM.Guest.B1.Shift.Round
import LeanVM.Guest.B1.Fs.TailRound
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.Vc
import LeanVM.KernelRfl
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import LeanVM.Protocol.Verifier.EqKernel
import LeanVM.Protocol.Keccak.Multilinear
import Mathlib.Data.List.GetD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The shift sumcheck, completely

At the free reader every permutation holds of any words (`PermR`, `PermV` by their first
disjunct): a challenge is the honest run's, a token the word memory holds where the guest stores
it, the returned token any word.

* `shiftLoop_iff`: `verify_shift_loop0`'s relation, one iteration;
* `shift_round_free`: `shift_round` on round record `j` of `vshLay`;
* `shiftLoop_free`: the loop from `1` below `g^τ`;
* `vsh_loop_rel`: the loop on an accepting run's words;
* `verify_shift_condAt`: on an accepting run of `verifyShift`, its words at the cursor, its
  point at `rho`, its weights (`vshWts`) at `weights` and the buffers' honest words (`vshLay`, any
  token words `tr`), `verify_shift`'s condition at its buffers (`VsCondAt`) returns the last
  record's token, the cursor past the words, `I` and the output words' value;
  `verify_shift_complete`: its relation.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Tables LeanVM.Guest.B1.VerifySub
open Finset

@[expose] public section

/-! ## The guest's functions -/

instance finds_shift_round : Finds coreProgram fn_idx% «shift_round» Fn.«shift_round».core :=
  ⟨coreProgram_find?_at (j := idx% «shift_round») rfl⟩

/-- **`shift_round`'s core IR is its meaning.** -/
theorem shift_round_holds : shift_round_SpecP coreProgram :=
  shift_round_holdsP coreProgram opening_tail_round_holds

/-- `verify_shift_loop0`'s relation: one iteration, then the tail behind its guard. -/
theorem shiftLoop_iff (rd : Reader) (x N rounds chi rho tabs : E) :
    coreProgram.Rel rd fn_idx% «verify_shift_loop0» [x, N, rounds, chi, rho, tabs] [] ↔
      ∃ c, LoadHolds rd.read (chi * x) 0 c ∧
        coreProgram.Rel rd fn_idx% «shift_round» [rounds * (x * x * x * (x * x * x)), c, rho, x, tabs]
          [] ∧ IsInK (x * gen + N) ∧
        (x * gen + N ≠ 0 →
          coreProgram.Rel rd fn_idx% «verify_shift_loop0» [x * gen, N, rounds, chi, rho, tabs] []) ∧
        True := by
  rw [rel_iff_fnSem (coreProgram_find?_at (j := idx% «verify_shift_loop0»)
    (f := fn% «verify_shift_loop0») rfl)]
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

/-! ## Words read back -/

private theorem rget {rd : K → Option E} {p : E} {ws : List E} (h : ReadsAt rd p ws) {k : ℕ}
    (hk : k < ws.length) : LoadHolds rd p k (ws.getD k 0) := by
  rw [List.getD_eq_getElem _ _ hk]; exact h k hk

private theorem flat_length : ∀ ms : List (E × E),
    (ms.flatMap fun m ↦ [m.1, m.2]).length = 2 * ms.length
  | [] => rfl
  | m :: ms => by simp [flat_length ms]; ring

private theorem getD_take_lt (l : List E) {n j : ℕ} (h : j < n) : (l.take n).getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem getD_drop' (l : List E) (n j : ℕ) : (l.drop n).getD j 0 = l.getD (n + j) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem plainRun_length' : ∀ (ms : List (E × E)) (v : E) (s : Fs),
    (plainRun ms v s).1.length = ms.length
  | [], _, _ => rfl
  | (_, _) :: ms, v, s => by simp [plainRun, plainRun_length' ms]

/-- Plain rounds after one more pair. -/
theorem plainRun_snoc : ∀ (ms : List (E × E)) (c0 c2 v : E) (s : Fs),
    plainRun (ms ++ [(c0, c2)]) v s =
      let R := plainRun ms v s
      let q := ((R.2.2.absorb c0 dsObserve).absorb c2 dsObserve).squeeze
      (R.1 ++ [q.1], c0 + q.1 * ((R.2.1 + c2) + q.1 * c2), q.2)
  | [], _, _, _, _ => rfl
  | (a, b) :: ms, c0, c2, v, s => by
    rw [List.cons_append]
    simp only [plainRun]
    rw [plainRun_snoc ms]
    rfl

theorem vshMs_succ (xs : List E) (j : ℕ) :
    vshMs xs (j + 1) = vshMs xs j ++ [(xs.getD (2 * j) 0, xs.getD (2 * j + 1) 0)] := by
  simp [vshMs, List.range_succ]

/-- The rounds' run, one round on. -/
theorem vshRun_succ (S : KeccakState) (xs out input prev : List E) (j : ℕ) :
    vshRun S xs out input prev (j + 1) =
      let R := vshRun S xs out input prev j
      let q := ((R.2.2.absorb (xs.getD (2 * j) 0) dsObserve).absorb (xs.getD (2 * j + 1) 0)
        dsObserve).squeeze
      (R.1 ++ [q.1], xs.getD (2 * j) 0 + q.1 * ((R.2.1 + xs.getD (2 * j + 1) 0) +
        q.1 * xs.getD (2 * j + 1) 0), q.2) := by
  unfold vshRun
  rw [vshMs_succ, plainRun_snoc]

theorem vshRun_length (S : KeccakState) (xs out input prev : List E) (j : ℕ) :
    (vshRun S xs out input prev j).1.length = j := by
  unfold vshRun; rw [plainRun_length']; simp [vshMs]

/-- Round `j`'s challenge. -/
def vshR (S : KeccakState) (xs out input prev : List E) (j : ℕ) : E :=
  (((vshRun S xs out input prev j).2.2.absorb (xs.getD (2 * j) 0) dsObserve).absorb
    (xs.getD (2 * j + 1) 0) dsObserve).squeeze.1

theorem vshRun_getD (S : KeccakState) (xs out input prev : List E) {j : ℕ} :
    ∀ k, j < k → (vshRun S xs out input prev k).1.getD j 0 = vshR S xs out input prev j := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rw [vshRun_succ]
    dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · rw [List.getD_append _ _ _ _ (by rw [vshRun_length]; exact hk)]
      exact ih hk
    · rw [List.getD_append_right _ _ _ _ (by rw [vshRun_length]), vshRun_length, Nat.sub_self]
      rfl

/-! ## The squeezes, the table, the claims -/

/-- The squeezes from `i`, every token `t`. -/
theorem vsSq_free {rd : Reader} (hf : rd.free = true) {rw t : E} {k : E → Prop} {rs : List E}
    (hrw : ReadsAt rd rw rs) (hk : k t) :
    ∀ n i, i + n ≤ rs.length → VsSq rd rw k i n t
  | 0, _, _ => hk
  | n + 1, i, h => ⟨le_rfl, rs.getD i 0, 0, t, Or.inl hf, rget hrw (by omega),
      vsSq_free hf hrw hk n (i + 1) (by omega)⟩

/-- A run of loads at the offsets `is` of the words `xs`. -/
theorem vsLd_free {rd : Reader} {p : E} {k : List E → Prop} :
    ∀ (is : List ℕ) (xs acc : List E), xs.length = is.length →
      (∀ n < is.length, LoadHolds rd.read p (is.getD n 0) (xs.getD n 0)) → k (acc ++ xs) → VsLd rd p k is acc
  | [], xs, acc, hl, _, hk => by
    obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero hl
    show k acc
    simpa using hk
  | i :: is, xs, acc, hl, hx, hk => by
    obtain ⟨x, xs, rfl⟩ : ∃ x xs', xs = x :: xs' := List.exists_cons_of_ne_nil (by rintro rfl; simp at hl)
    exact ⟨x, by simpa using hx 0 (by simp), vsLd_free is xs _ (by simpa using hl)
      (fun n hn ↦ by simpa using hx (n + 1) (by simp; omega)) (by simpa using hk)⟩

/-- A run of stores of the words `vs` from offset `i`. -/
theorem vsSt_free {rd : Reader} {p : E} {k : Prop} (hk : k) :
    ∀ (vs : List E) (i : ℕ), (∀ n < vs.length, LoadHolds rd.read p (i + n) (vs.getD n 0)) → VsSt rd p k i vs
  | [], _, _ => hk
  | v :: vs, i, h => ⟨by simpa using h 0 (by simp), vsSt_free hk vs (i + 1) fun n hn ↦ by
      have := h (n + 1) (by simp; omega)
      rwa [show i + (n + 1) = i + 1 + n by omega] at this⟩

/-! ## The rounds -/

section Rounds

variable {rd : Reader} {S : KeccakState} {xs chis out input prev : List E} {τ : ℕ} {cur rho : E}
  {tr : ℕ → E} {eW eR : ℕ}

/-- **`shift_round` on round record `j < τ`**, from the cursor's words, the challenges at `rho` and
the records. -/
theorem shift_round_free (hf : rd.free = true)
    (hm : MemLay rd (vshLay S xs chis out input prev τ cur tr eW eR))
    (hx : ∀ i < 2 * τ, LoadHolds rd cur i (xs.getD i 0)) (hchl : τ ≤ chis.length)
    (hrho : ∀ j < τ, LoadHolds rd rho j (vshR S xs out input prev j)) {j : ℕ} (hj : j < τ) (tabs : E) :
    MeaningShiftRound rd [ofK (addressOfIndex eR) * gen ^ (6 * j), chis.getD j 0, rho, gen ^ j,
      tabs] [] := by
  have h0 := vshLay_rec hm (j := j) (by omega)
  have h1 := vshLay_rec hm (j := j + 1) (by omega)
  unfold vshRecW at h0 h1
  rw [vshRun_succ] at h1
  dsimp only at h1
  have hlen := vshRun_length S xs out input prev j
  have htake : chis.take (j + 1) = chis.take j ++ [chis.getD j 0] := by
    rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp
  rw [htake, shiftProds_snoc (vshRun S xs out input prev j).1 (chis.take j) _ _ _
    (by rw [hlen, List.length_take]; omega)] at h1
  have hot : MeaningOpeningTailRound rd [tr j, cur * gen ^ (2 * j), (vshRun S xs out input prev j).2.1, tabs]
      [tr (j + 1), cur * gen ^ (2 * j) * gen ^ 2, xs.getD (2 * j) 0 + vshR S xs out input prev j *
        (((vshRun S xs out input prev j).2.1 + xs.getD (2 * j + 1) 0) + vshR S xs out input prev j *
          xs.getD (2 * j + 1) 0), vshR S xs out input prev j] := by
    simp only [MeaningOpeningTailRound]
    refine ⟨xs.getD (2 * j) 0, xs.getD (2 * j + 1) 0, ?_, vshR S xs out input prev j, 0, tr (j + 1),
      Or.inl hf, ?_⟩
    · intro k hk
      simp only [List.length_cons, List.length_nil] at hk
      rw [loadHolds_mul_gen_pow]
      rcases k with _ | _ | k
      · exact hx _ (by omega)
      · exact hx _ (by omega)
      · omega
    · simp only [List.cons.injEq, and_true, true_and]
      ring
  simp only [MeaningShiftRound]
  refine ⟨_, _, _, _, _, _, h0, _, _, _, _, hot, ?_, ?_, trivial⟩
  · rw [show ofK (addressOfIndex eR) * gen ^ (6 * j) * gen ^ 6 =
        ofK (addressOfIndex eR) * gen ^ (6 * (j + 1)) by ring,
      show cur * gen ^ (2 * j) * gen ^ 2 = cur * gen ^ (2 * (j + 1)) by ring]
    exact h1
  · rw [loadHolds_mul_gen_pow, Nat.add_zero]
    exact hrho j hj

/-- **The loop from `g^j`, `j < τ`**, each iteration's `shift_round` holding. -/
theorem shiftLoop_free {rounds chi tabs : E}
    (hit : ∀ j < τ, ∃ c, LoadHolds rd.read (chi * gen ^ j) 0 c ∧
      coreProgram.Rel rd fn_idx% «shift_round» [rounds * gen ^ (6 * j), c, rho, gen ^ j, tabs] []) :
    ∀ d j, j + d + 1 = τ →
      coreProgram.Rel rd fn_idx% «verify_shift_loop0» [gen ^ j, gen ^ τ, rounds, chi, rho, tabs] [] := by
  have step : ∀ j < τ, (gen ^ (j + 1) + gen ^ τ ≠ 0 → coreProgram.Rel rd fn_idx% «verify_shift_loop0»
      [gen ^ (j + 1), gen ^ τ, rounds, chi, rho, tabs] []) →
      coreProgram.Rel rd fn_idx% «verify_shift_loop0» [gen ^ j, gen ^ τ, rounds, chi, rho, tabs] [] := by
    intro j hj ht
    obtain ⟨c, hc, hr⟩ := hit j hj
    have h6 : rounds * (gen ^ j * gen ^ j * gen ^ j * (gen ^ j * gen ^ j * gen ^ j)) =
        rounds * gen ^ (6 * j) := by ring
    refine (shiftLoop_iff rd _ _ _ _ _ _).mpr ⟨c, hc, by rw [h6]; exact hr,
      isInK_add (by rw [← pow_succ]; exact gen_pow_isInK _) (gen_pow_isInK _), fun hne ↦ ?_, trivial⟩
    rw [← pow_succ] at hne ⊢
    exact ht hne
  intro d
  induction d with
  | zero =>
    intro j hd
    refine step j (by omega) fun hne ↦ ?_
    rw [show j + 1 = τ by omega, e_add_self] at hne
    exact absurd rfl hne
  | succ d ih =>
    intro j hd
    exact step j (by omega) fun _ ↦ ih (j + 1) (by omega)

end Rounds

/-! ## `verify_shift` -/

section Shift

variable {rd : Reader} {τ : ℕ} {S : KeccakState} {chis out input prev xs point : List E} {oc ic : List E × E}
  {s' : Fs} {cur chi rho tabs : E} {tr : ℕ → E} {eW eR : ℕ}

/-- An accepting run's lengths: `τ` rounds of two words and `I`, a point of `τ` coordinates. -/
theorem vsh_lengths (hrun : RunsTo (verifyShift (chis.take τ) out input prev) ⟨S, []⟩ xs (point, oc, ic) s')
    (hchl : τ ≤ chis.length) : xs.length = 2 * τ + 1 ∧ point.length = τ := by
  obtain ⟨ms, I, hml, rfl, hpt, -, -⟩ := vsh_inv hrun
  have hτl : (chis.take τ).length = τ := by simp; omega
  rw [hτl] at hml
  refine ⟨by rw [List.length_append, flat_length, hml]; rfl, ?_⟩
  rw [hpt, plainRun_length', hml]

/-- **`verify_shift`'s loop is complete** at the free reader, on an accepting run's words at the
cursor, its point at `rho` and the buffers' honest words. -/
theorem vsh_loop_rel (hf : rd.free = true) (h0 : 0 < τ)
    (hrun : RunsTo (verifyShift (chis.take τ) out input prev) ⟨S, []⟩ xs (point, oc, ic) s')
    (hchl : τ ≤ chis.length) (hx : ReadsAt rd cur xs) (hchi : ReadsAt rd chi chis)
    (hrho : ReadsAt rd rho point) (hm : MemLay rd (vshLay S xs chis out input prev τ cur tr eW eR)) :
    coreProgram.Rel rd fn_idx% «verify_shift_loop0» [1, gen ^ τ, ofK (addressOfIndex eR), chi, rho, tabs]
      [] := by
  obtain ⟨ms, I, hml, rfl, hpt, -, -⟩ := vsh_inv hrun
  have hτl : (chis.take τ).length = τ := by simp; omega
  rw [hτl] at hml
  have hfl : (ms.flatMap (fun m ↦ [m.1, m.2])).length = 2 * τ := by rw [flat_length, hml]
  have hMs : vshMs (ms.flatMap (fun m ↦ [m.1, m.2]) ++ [I]) τ = ms := by
    rw [vshMs_flat ms [I] (n := τ) (by omega), List.take_of_length_le (by omega)]
  set xs := ms.flatMap (fun m ↦ [m.1, m.2]) ++ [I] with hxs
  have hpt' : point = (vshRun S xs out input prev τ).1 := by unfold vshRun; rw [hMs]; exact hpt
  have hrhoR : ∀ j < τ, LoadHolds rd rho j (vshR S xs out input prev j) := by
    intro j hj
    have := rget hrho (k := j) (by rw [hpt', vshRun_length]; exact hj)
    rwa [hpt', vshRun_getD S xs out input prev τ hj] at this
  have hxk : ∀ i < 2 * τ, LoadHolds rd cur i (xs.getD i 0) := fun i hi ↦ rget hx (by
    rw [hxs, List.length_append, hfl]; simp; omega)
  have := shiftLoop_free (rd := rd) (τ := τ) (rho := rho) (rounds := ofK (addressOfIndex eR))
    (chi := chi) (tabs := tabs) (fun j hj ↦ ⟨chis.getD j 0, by
      rw [loadHolds_mul_gen_pow, Nat.add_zero]; exact rget hchi (by omega),
      (shift_round_holds rd _ _).mpr (shift_round_free hf hm hxk hchl hrhoR hj tabs)⟩)
    (τ - 1) 0 (by omega)
  rwa [pow_zero] at this

/-- **`verify_shift`'s condition at its buffers holds** at the free reader: at `0 < τ`, an
accepting run of `verifyShift (chis.take τ) out input prev` from `⟨S, []⟩` reading `xs`, the words
`xs` at the cursor, the point `chis` at `chi`, the claims' words `out ++ prev ++ input` at `words`,
the run's point at `rho`, the weights (`vshWts`) at `weights` and the buffers' honest words
(`vshLay`, any token words `tr`), returning the last record's token `tr τ`, the cursor past `xs`,
`I` and the output words' value. -/
theorem verify_shift_condAt (hf : rd.free = true) (h0 : 0 < τ)
    (hrun : RunsTo (verifyShift (chis.take τ) out input prev) ⟨S, []⟩ xs (point, oc, ic) s')
    (hchl : τ ≤ chis.length) (hol : out.length = keccakOutputWords) (hil : input.length = keccakInputWords)
    (hpl : prev.length = keccakPrevWords.length)
    {fs0 words ow : E} (hx : ReadsAt rd cur xs)
    (hchi : ReadsAt rd chi chis) (hwd : ReadsAt rd words (out ++ prev ++ input)) (hrho : ReadsAt rd rho point)
    (how : ReadsAt rd ow (vshWts S (chis.take τ) point))
    (hm : MemLay rd (vshLay S xs chis out input prev τ cur tr eW eR)) :
    VsCondAt (coreProgram.Rel rd) rd fs0 cur (gen ^ τ) chi words rho ow tabs
      [tr τ, cur * gen ^ xs.length, ic.2, oc.2] (ofK (addressOfIndex eW)) (ofK (addressOfIndex eR)) := by
  have hloop := vsh_loop_rel (tabs := tabs) hf h0 hrun hchl hx hchi hrho hm
  obtain ⟨ms, I, hml, rfl, hpt, rfl, rfl, -⟩ := vsh_inv hrun
  have hτl : (chis.take τ).length = τ := by simp; omega
  rw [hτl] at hml
  have hfl : (ms.flatMap (fun m ↦ [m.1, m.2])).length = 2 * τ := by rw [flat_length, hml]
  have hMs : vshMs (ms.flatMap (fun m ↦ [m.1, m.2]) ++ [I]) τ = ms := by
    rw [vshMs_flat ms [I] (n := τ) (by omega), List.take_of_length_le (by omega)]
  set xs := ms.flatMap (fun m ↦ [m.1, m.2]) ++ [I] with hxs
  have hxl : xs.length = 2 * τ + 1 := by rw [hxs, List.length_append, hfl]; rfl
  have hRun : vshRun S xs out input prev τ = plainRun ms (vshClaimOf (vshRs S) out input prev) (vshSw S) := by
    unfold vshRun; rw [hMs]
  have hrsl := vshRs_length S
  have hRW := vshLay_rw hm
  -- the last record
  have hlast := vshLay_rec hm (j := τ) le_rfl
  unfold vshRecW at hlast
  rw [hRun, ← hpt] at hlast
  obtain ⟨heq, hnext⟩ := shiftProds_eval point (chis.take τ)
    (by rw [hpt, plainRun_length', hml, hτl])
  rw [heq, hnext] at hlast
  have hL : ofK (addressOfIndex eR) * (gen ^ τ * gen ^ τ * gen ^ τ * (gen ^ τ * gen ^ τ * gen ^ τ)) =
      ofK (addressOfIndex eR) * gen ^ (6 * τ) := by ring
  have hI : LoadHolds rd (cur * gen ^ (2 * τ)) 0 I := by
    have := rget hx (k := 2 * τ) (by omega)
    rw [loadHolds_mul_gen_pow, Nat.add_zero]
    rwa [hxs, List.getD_append_right _ _ _ _ (by omega), hfl, Nat.sub_self] at this
  have hrec0 := vshLay_rec hm (j := 0) (by omega)
  unfold vshRecW at hrec0
  have hR0 : vshRun S xs out input prev 0 = ([], vshClaimOf (vshRs S) out input prev, vshSw S) := rfl
  rw [hR0] at hrec0
  -- the squeezes
  have hc0 := rget hRW (k := 0) (by rw [hrsl]; decide)
  refine ⟨le_rfl, _, 0, tr 0, Or.inl hf, hc0, ?_⟩
  refine vsSq_free hf hRW ?_ (shiftWordBits - 1) 1 (by rw [hrsl]; decide)
  -- the challenges and the claims' words read back
  refine vsLd_free _ (vshRs S) [] (by simp [hrsl]) (fun n hn ↦ ?_) ?_
  · simp only [List.length_range] at hn
    rw [List.getD_eq_getElem _ _ (by simpa using hn), List.getElem_range]
    exact rget hRW (by rw [hrsl]; exact hn)
  refine vsLd_free _ (vsWordIdx.map ((out ++ prev ++ input).getD · 0)) [] (by simp) (fun n hn ↦ ?_) ?_
  · have hi := vsWordIdx_lt _ (List.getElem_mem hn)
    rw [List.getD_eq_getElem _ _ hn, List.getD_eq_getElem _ _ (by simpa using hn), List.getElem_map]
    exact rget hwd (by simp [hol, hpl, hil]; omega)
  simp only [List.nil_append]
  rw [vsClaimE_eq hrsl hol hil hpl]
  -- the records, the loop and the tail
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    by simpa using isInK_add (gen_pow_isInK 0) (gen_pow_isInK τ), fun _ ↦ hloop, ?_⟩
  · simpa using rget hrec0 (k := 0) (by simp)
  · simpa using rget hrec0 (k := 1) (by simp)
  · simpa using rget hrec0 (k := 2) (by simp)
  · simpa [shiftProds] using rget hrec0 (k := 3) (by simp)
  · simpa [shiftProds] using rget hrec0 (k := 4) (by simp)
  · simpa [shiftProds] using rget hrec0 (k := 5) (by simp)
  rw [hL]
  refine ⟨cur * gen ^ (2 * τ), rget hlast (k := 1) (by simp), I, hI, _, rget hlast (k := 3) (by simp),
    _, rget hlast (k := 5) (by simp), ?_⟩
  rw [vsCs_eq hrsl, vsIns_eq hrsl]
  refine vsSt_free ⟨tr τ, rget hlast (k := 0) (by simp), _, rget hlast (k := 2) (by simp), ?_⟩ _ 0
    fun n hn ↦ by rw [Nat.zero_add]; exact rget how hn
  rw [hxl, B1.word_gen, pow_add, pow_one, mul_assoc]
  rfl

/-- **`verify_shift` is complete** at the free reader (`verify_shift_condAt`). -/
theorem verify_shift_complete (hf : rd.free = true) (h0 : 0 < τ)
    (hrun : RunsTo (verifyShift (chis.take τ) out input prev) ⟨S, []⟩ xs (point, oc, ic) s')
    (hchl : τ ≤ chis.length) (hol : out.length = keccakOutputWords) (hil : input.length = keccakInputWords)
    (hpl : prev.length = keccakPrevWords.length)
    {fs0 words ow : E} (hx : ReadsAt rd cur xs)
    (hchi : ReadsAt rd chi chis) (hwd : ReadsAt rd words (out ++ prev ++ input)) (hrho : ReadsAt rd rho point)
    (how : ReadsAt rd ow (vshWts S (chis.take τ) point))
    (hm : MemLay rd (vshLay S xs chis out input prev τ cur tr eW eR)) :
    coreProgram.Rel rd fn_idx% «verify_shift» [fs0, cur, gen ^ τ, chi, words, rho, ow, tabs]
      [tr τ, cur * gen ^ xs.length, ic.2, oc.2] := by
  obtain ⟨σ, hp, -, -, hh⟩ := vsh_seed_sem (args := [fs0, cur, gen ^ τ, chi, words, rho, ow, tabs]) rfl
    ((vsh_seed_cond ..).mpr (verify_shift_condAt hf h0 hrun hchl hol hil hpl hx hchi hwd hrho how hm))
  exact (rel_iff_fnSem (coreProgram_find?_at (j := idx% «verify_shift») (f := fn% «verify_shift») rfl)
    _ _).mpr ⟨σ, hp, hh⟩

end Shift

end
end LeanVM.Guest.B1
