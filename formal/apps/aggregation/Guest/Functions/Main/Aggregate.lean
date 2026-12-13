/-
  Guest.Functions.Main.Aggregate

  `aggregate_claims`' soundness: its core IR writes the batching (`Batch.batch`) of the children
  whose words the memory holds.
-/

module

public import Guest.Functions.Main.AggBody
public import Guest.Batch.Def
import Guest.Functions.Sumcheck.Batch
public import Guest.Functions.Main.AggSqueeze
import Guest.Functions.Common.MemSize
public import Guest.Data.NameStrings
import Guest.ValRef
import Guest.Data.ValNames.aggregate_claims
public import Guest.Functions.Main.Interface
public import Guest.Functions.Digest.Interface
import Common.KernelRfl
import Guest.KernelLit
import Guest.Value.FieldBits

/-!
# `aggregate_claims`

`aggregate_claims_val`: at a valuation of its body, `aggregate_claims` writes the batching of the
children whose words the memory holds (`MeaningAggregateClaimsW`), from its condition with its
hints' cells named (`agg_iff`), `batch_sumcheck__L23`'s meaning (`batch_sumcheck_holds`,
`MeaningBatchSumcheck.sound`) and the inlined grind's (`grindV_sound`, on the memory image). For `n_children_g = g^m`, the hints are the nonce `bc_sumcheck_msgs[0]`, the rounds after
it and `bc_star_hint` (`aggHints`), and the claim written at `defer_stmt` is the sumcheck's point
and the hint. For `m` children whose words the memory holds (`ChildWordsAt`), `batch_fs` reads
`Batch.batch` on the carried sponge:

* row `0`'s pointer names `Batch.batchSeed` (`seedState_eq`), and the absorbing rows
  (`aggregate_claims_loop0`, `l25_step`) carry the sponge after the count and the first `c`
  children's words (`absorb_rows`);
* the last absorbing row is permuted (`row_perm`), the nonce absorbed with the tag `4` and permuted
  (`aggN`), the inlined grind on that permutation's second cell is its proof of work, `λ` its first
  cell, and the address of its run names the state `batch_sumcheck__L23` starts from (`aggLam`);
* the records of `bc_chain` (`aggregate_claims_loop1`, `l26_step`) hold `λ^(2c)` and the lambdas'
  combination of the first `c` children's values (`chain_rows`); the last one's feeds
  `batch_sumcheck__L23`;
* the weights (`aggregate_claims_loop2`, `l27_step`) are the lambdas' combination of the claims'
  equality weights at the sumcheck's point (`weight_rows`), and the body checks that the final claim
  is the hint times the last.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Guest.Value.Keccak LeanVM.Protocol.Verifier LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
  LeanVM.Guest.Value.Keccak Common Common.Parameters
open LeanVM.Protocol Snark.KeccakHash LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier Iop Common.KeccakHash Common.Parameters Common.Transcript
open LeanVM.Guest.Functions.Digest LeanVM.Node

@[expose] public section

variable {rd : Reader}

/-! ## Bookkeeping -/

/-- The lambdas of `λ`, child `c`'s pair. -/
theorem lambdaPowers_eq (lam : E) (n : ℕ) :
    Batch.lambdaPowers lam n = (List.range n).map fun i ↦ (lam ^ (2 * i), lam ^ (2 * i + 1)) :=
  rfl

/-- A running sum over the first `c + 1` children. -/
theorem zip_prefix {α : Type} (F : α → E × E → E) (cs : List α) (L : ℕ → E × E) {c : ℕ}
    (hc : c < cs.length) :
    sumE (List.zipWith F (cs.take (c + 1)) ((List.range (c + 1)).map L)) =
      sumE (List.zipWith F (cs.take c) ((List.range c).map L)) + F cs[c] (L c) := by
  rw [List.take_succ_eq_append_getElem hc, List.range_succ, List.map_append,
    List.zipWith_append (by simp; omega)]
  simp [sumE, List.foldl_append]

theorem memAt_of_reads {p : E} {xs : List E} (h : ReadsAt rd p xs) {k : ℕ} (hk : k < xs.length) :
    memAt rd p k = xs.getD k 0 := by
  rw [memAt_of_load (h k hk), List.getD_eq_getElem _ _ hk]

theorem list_eq_of_getD {l l' : List E} {n : ℕ} (h1 : l.length = n) (h2 : l'.length = n)
    (h : ∀ i < n, l.getD i 0 = l'.getD i 0) : l = l' :=
  List.ext_getElem (h1.trans h2.symm) fun i hi hi' ↦ by
    have := h i (h1 ▸ hi)
    rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at this

/-! ## A child's words -/

theorem childCells_eq (cc : ChildClaims) (h1 : cc.freshClaim.bytecodePoint.length = 23)
    (h2 : cc.carriedClaim.bytecodePoint.length = 23) :
    Batch.childCells cc = cc.toWords ++ [0, 0] := by
  have hl : cc.toWords.length = 50 := by
    simp [ChildClaims.toWords, digestCells, BytecodeClaim.toWords, h1, h2]
  rw [Batch.childCells, Batch.padToRate, hl]
  rfl

/-- Word `w` of child `c`, its sources' pointers as powers of `g`. -/
theorem l25Word_gen (rd : Reader) (cpi cf cc : E) (c w : ℕ) : l25Word rd cpi cf cc (gen ^ c) w =
    if w < 2 then memAt rd (cpi * gen ^ (2 * c)) w
    else if w < 26 then memAt rd (cf * gen ^ (24 * c)) (w - 2)
    else if w < 50 then memAt rd (cc * gen ^ (24 * c)) (w - 26) else 0 := by
  have e2 : gen ^ c * gen ^ c = gen ^ (2 * c) := by rw [← pow_add, two_mul]
  have e24 : p24 (gen ^ c) = gen ^ (24 * c) := by rw [p24_eq, ← pow_mul, mul_comm]
  unfold l25Word l25Src
  rw [e2, e24]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- **A child's words, as the absorbing loop reads them.** -/
theorem kid_words {cpi cfresh ccarried : E} {c : ℕ} {cc : ChildClaims}
    (h : ChildWordsAt rd cpi cfresh ccarried c cc) :
    memAt rd (cfresh * (gen ^ c) ^ 24) 23 = cc.freshClaim.bytecodeValue ∧
    memAt rd (ccarried * (gen ^ c) ^ 24) 23 = cc.carriedClaim.bytecodeValue ∧
    memRun rd (cfresh * (gen ^ c) ^ 24) 23 = cc.freshClaim.bytecodePoint ∧
    memRun rd (ccarried * (gen ^ c) ^ 24) 23 = cc.carriedClaim.bytecodePoint ∧
    l25Words rd cpi cfresh ccarried (gen ^ c) = Batch.childCells cc := by
  obtain ⟨h1, h2, hp0, hp1, hf, hc⟩ := h
  have e24 : (gen ^ c) ^ 24 = gen ^ (24 * c) := by rw [← pow_mul, mul_comm]
  have e2 : (gen ^ c) ^ 2 = gen ^ (2 * c) := by rw [← pow_mul, mul_comm]
  have b23 : bytecodeVars = 23 := rfl
  rw [b23] at h1 h2
  rw [e24]
  have hfl : (BytecodeClaim.toWords cc.freshClaim).length = 24 := by simp [BytecodeClaim.toWords, h1]
  have hcl : cc.carriedClaim.toWords.length = 24 := by simp [BytecodeClaim.toWords, h2]
  have pf := (readsAt_append.mp (show ReadsAt rd _ (cc.freshClaim.bytecodePoint ++
    [cc.freshClaim.bytecodeValue]) from hf)).1
  have pc := (readsAt_append.mp (show ReadsAt rd _ (cc.carriedClaim.bytecodePoint ++
    [cc.carriedClaim.bytecodeValue]) from hc)).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [memAt_of_reads hf (by omega)]
    simp [BytecodeClaim.toWords, List.getD_eq_getElem?_getD, h1]
  · rw [memAt_of_reads hc (by omega)]
    simp [BytecodeClaim.toWords, List.getD_eq_getElem?_getD, h2]
  · rw [readsAt_memRun pf, h1]
  · rw [readsAt_memRun pc, h2]
  · rw [childCells_eq cc h1 h2]
    have hwl : (cc.toWords ++ [0, 0]).length = 52 := by
      simp [ChildClaims.toWords, digestCells, BytecodeClaim.toWords, h1, h2]
    refine list_eq_of_getD (n := 52) (by simp [l25Words]) hwl fun w hw => ?_
    have lhs : (l25Words rd cpi cfresh ccarried (gen ^ c)).getD w 0 =
        l25Word rd cpi cfresh ccarried (gen ^ c) w := by
      simp [l25Words, List.getD_eq_getElem?_getD, hw]
    rw [lhs, l25Word_gen, ChildClaims.toWords, digestCells]
    generalize hA2 : ([(digestHalves cc.publicInput).1, (digestHalves cc.publicInput).2] :
      List E) = A2
    have hA : A2.length = 2 := by rw [← hA2]; rfl
    have hAF : (A2 ++ BytecodeClaim.toWords cc.freshClaim).length = 26 := by simp [hA, hfl]
    have hAFC : (A2 ++ BytecodeClaim.toWords cc.freshClaim ++ cc.carriedClaim.toWords).length = 50 := by
      simp [hA, hfl, hcl]
    by_cases ha : w < 50
    · rw [List.getD_append (A2 ++ BytecodeClaim.toWords cc.freshClaim ++ cc.carriedClaim.toWords) [0, 0] 0 w
        (by rw [hAFC]; exact ha)]
      by_cases hb : w < 26
      · rw [List.getD_append (A2 ++ BytecodeClaim.toWords cc.freshClaim) cc.carriedClaim.toWords 0 w
          (by rw [hAF]; exact hb)]
        by_cases hc2 : w < 2
        · rw [ite_pos' hc2, List.getD_append A2 (BytecodeClaim.toWords cc.freshClaim) 0 w (by rw [hA]; exact hc2),
            ← hA2]
          rcases (show w = 0 ∨ w = 1 by omega) with rfl | rfl
          · exact memAt_of_load ((loadHolds_mul_gen_pow rd _ _ _ _).mpr hp0)
          · exact memAt_of_load ((loadHolds_mul_gen_pow rd _ _ _ _).mpr hp1)
        · rw [ite_neg' hc2, ite_pos' hb,
            List.getD_append_right A2 (BytecodeClaim.toWords cc.freshClaim) 0 w (by rw [hA]; omega), hA,
            memAt_of_reads hf (by omega)]
      · rw [ite_neg' (show ¬ w < 2 by omega), ite_neg' hb, ite_pos' ha,
          List.getD_append_right (A2 ++ BytecodeClaim.toWords cc.freshClaim) cc.carriedClaim.toWords 0 w
            (by rw [hAF]; omega), hAF, memAt_of_reads hc (by omega)]
    · rw [ite_neg' (show ¬ w < 2 by omega), ite_neg' (show ¬ w < 26 by omega), ite_neg' ha,
        List.getD_append_right (A2 ++ BytecodeClaim.toWords cc.freshClaim ++ cc.carriedClaim.toWords) [0, 0] 0 w
          (by rw [hAFC]; omega), hAFC]
      rcases (show w = 50 ∨ w = 51 by omega) with rfl | rfl <;> rfl

/-! ## The rows -/

/-- **The absorbing rows**: row `c` carries the sponge after the count and the first `c` children's
words. -/
theorem absorb_rows {absorb cpi cfresh lfT ccarried lcT : E} {m : ℕ} {cs : List ChildClaims}
    (hcl : cs.length = m)
    (hcw : ∀ c (hc : c < cs.length), ChildWordsAt rd cpi cfresh ccarried c cs[c])
    (L25 : ∀ c < m, L25Step rd absorb cfresh lfT ccarried lcT cpi (gen ^ c))
    (h0 : RowR rd absorb (aggS0.absorbAll (Batch.childCountCells m) dsObserve)) :
    ∀ c ≤ m, RowR rd (absorb * (gen ^ c) ^ 9)
      (aggS0.absorbAll (Batch.childCountCells m ++ (cs.take c).flatMap Batch.childCells) dsObserve) := by
  intro c
  induction c with
  | zero => intro _; simpa using h0
  | succ c ih =>
    intro hc
    have hr := ih (by omega)
    have hcc : c < cs.length := by omega
    obtain ⟨-, -, -, -, hw⟩ := kid_words (hcw c hcc)
    obtain ⟨-, -, hstep⟩ := L25 c (by omega)
    rw [List.take_succ_eq_append_getElem hcc, List.flatMap_append, List.flatMap_singleton,
      ← List.append_assoc, absorbAll_append, ← hw]
    have := hstep _ hr
    rwa [show absorb * (gen ^ c) ^ 9 * gen ^ 9 = absorb * (gen ^ (c + 1)) ^ 9 by ring] at this

/-- **The records of `bc_chain`**: record `c` holds `λ^(2c)` and the lambdas' combination of the
first `c` children's values. -/
theorem chain_rows {absorb cpi cfresh lfT ccarried lcT chainT lam : E} {m : ℕ}
    {cs : List ChildClaims} (hcl : cs.length = m)
    (hcw : ∀ c (hc : c < cs.length), ChildWordsAt rd cpi cfresh ccarried c cs[c])
    (L25 : ∀ c < m, L25Step rd absorb cfresh lfT ccarried lcT cpi (gen ^ c))
    (L26 : ∀ c < m, L26Step rd chainT lfT lcT (lam * lam) lam (gen ^ c))
    (h0 : memAt rd chainT 0 = 1) (hz : memAt rd chainT 1 = 0) :
    ∀ c ≤ m, memAt rd (chainT * (gen ^ c) ^ 2) 0 = lam ^ (2 * c) ∧
      memAt rd (chainT * (gen ^ c) ^ 2) 1 = sumE (List.zipWith (fun c l ↦
        l.1 * c.freshClaim.bytecodeValue + l.2 * c.carriedClaim.bytecodeValue) (cs.take c)
        (Batch.lambdaPowers lam c)) := by
  intro c
  induction c with
  | zero => intro _; simpa [Batch.lambdaPowers, sumE] using ⟨h0, hz⟩
  | succ c ih =>
    intro hc
    obtain ⟨hpow, hacc⟩ := ih (by omega)
    have hcc : c < cs.length := by omega
    obtain ⟨s2, s3⟩ := L26 c (by omega)
    obtain ⟨hp1, hp2, -⟩ := L25 c (by omega)
    obtain ⟨fv, cv, -, -, -⟩ := kid_words (hcw c hcc)
    have e2 : chainT * (gen ^ (c + 1)) ^ 2 = chainT * (gen ^ c) ^ 2 * gen ^ 2 := by ring
    refine ⟨?_, ?_⟩
    · rw [e2, memAt_of_load ((loadHolds_mul_gen_pow rd _ 2 0 _).mpr s2), hpow]
      ring
    · rw [e2, memAt_of_load ((loadHolds_mul_gen_pow rd _ 2 1 _).mpr s3), lambdaPowers_eq,
        zip_prefix _ _ _ hcc, ← lambdaPowers_eq, ← hacc, hpow, memAt_of_load hp1,
        memAt_of_load hp2, fv, cv]
      ring

/-- **The weights**: `w[c]` is the lambdas' combination of the first `c` children's equality
weights at `r`. -/
theorem weight_rows {absorb cpi cfresh lfT ccarried lcT wT chainT pt1 lam : E} {r : List E} {m : ℕ}
    {cs : List ChildClaims} (hcl : cs.length = m)
    (hcw : ∀ c (hc : c < cs.length), ChildWordsAt rd cpi cfresh ccarried c cs[c])
    (L25 : ∀ c < m, L25Step rd absorb cfresh lfT ccarried lcT cpi (gen ^ c))
    (L27 : ∀ c < m, L27Step rd lfT lcT pt1 chainT wT lam (gen ^ c))
    (hpow : ∀ c < m, memAt rd (chainT * (gen ^ c) ^ 2) 0 = lam ^ (2 * c))
    (hpt : (memRun rd pt1 23).map (1 + ·) = r) (hz : memAt rd wT 0 = 0) :
    ∀ c ≤ m, memAt rd (wT * gen ^ c) 0 = sumE (List.zipWith (fun c l ↦
      l.1 * eqEval c.freshClaim.bytecodePoint r + l.2 * eqEval c.carriedClaim.bytecodePoint r) (cs.take c)
      (Batch.lambdaPowers lam c)) := by
  intro c
  induction c with
  | zero => intro _; simpa [Batch.lambdaPowers, sumE] using hz
  | succ c ih =>
    intro hc
    have hcc : c < cs.length := by omega
    have hst := L27 c (by omega)
    obtain ⟨hp1, hp2, -⟩ := L25 c (by omega)
    obtain ⟨-, -, fp, cp, -⟩ := kid_words (hcw c hcc)
    rw [show wT * gen ^ (c + 1) = wT * gen ^ c * gen ^ 1 by ring,
      memAt_of_load ((loadHolds_mul_gen_pow rd _ 1 0 _).mpr hst), lambdaPowers_eq,
      zip_prefix _ _ _ hcc, ← lambdaPowers_eq, ih (by omega), hpow c (by omega),
      memAt_of_load hp1, memAt_of_load hp2, fp, cp, hpt]
    ring

/-! ## `aggregate_claims` -/

theorem headCells_eq (m : ℕ) : Batch.childCountCells m = [gen ^ m, 0, 0, 0] := rfl

theorem absorb_head (m : ℕ) : aggS0.absorbAll (Batch.childCountCells m) dsObserve =
    ⟨Batch.batchSeed, [gen ^ m, 0, 0, 0].map (·, dsObserve)⟩ := by
  rw [headCells_eq, absorbAll_short aggS0 _ dsObserve (by simp [aggS0])]
  rfl

/-- The sumcheck's rounds `aggregate_claims` hints, read off the memory at `bc_sumcheck_msgs`. -/
noncomputable def aggRounds (rd : Reader) (σ : Val) : List (E × E) :=
  (List.range 23).map fun k => (memAt rd (σ (.n (val% «aggregate_claims» "bc_msgs"))) (1 + 2 * k), memAt rd (σ (.n (val% «aggregate_claims» "bc_msgs"))) (2 + 2 * k))

/-- **`aggregate_claims`' hints**, read off its valuation and the memory: the proof of work's nonce,
`bc_sumcheck_msgs`' first word, the rounds after it, the bytecode's value `bc_star_hint`. -/
noncomputable def aggHints (rd : Reader) (σ : Val) : BatchingHints :=
  ⟨memAt rd (σ (.n (val% «aggregate_claims» "bc_msgs"))) 0, aggRounds rd σ, σ (.n (val% «aggregate_claims» "bytecode_star"))⟩

theorem pairs_getD : ∀ (l : List (E × E)) (i : ℕ),
    (l.flatMap fun g => [g.1, g.2]).getD (2 * i) 0 = (l.getD i 0).1 ∧
      (l.flatMap fun g => [g.1, g.2]).getD (2 * i + 1) 0 = (l.getD i 0).2
  | [], _ => by simp
  | p :: l, 0 => by simp
  | p :: l, i + 1 => by
    have ih := pairs_getD l i
    simp only [List.flatMap_cons, List.cons_append, List.nil_append] at ih ⊢
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, List.getD_cons_succ, List.getD_cons_succ,
      List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
    exact ih

/-- Rounds read from memory one word past `p` are the memory's at `1 + 2k`, `2 + 2k`. -/
theorem rounds_of_reads {rd : Reader} {p : E} {rounds : List (E × E)} {n : ℕ}
    (hl : rounds.length = n) (h : ReadsAt rd (p * gen) (rounds.flatMap fun g => [g.1, g.2])) :
    rounds = (List.range n).map fun k => (memAt rd p (1 + 2 * k), memAt rd p (2 + 2 * k)) := by
  have hlen : (rounds.flatMap fun g => [g.1, g.2]).length = 2 * n := by
    simp [List.length_flatMap, hl, mul_comm]
  refine List.ext_getElem (by simp [hl]) fun k h1 h2 => ?_
  have hk : k < n := by omega
  obtain ⟨e0, e1⟩ := pairs_getD rounds k
  have l0 := h (2 * k) (by omega)
  have l1 := h (2 * k + 1) (by omega)
  rw [← List.getD_eq_getElem _ 0, e0, ← pow_one gen, loadHolds_mul_gen_pow] at l0
  rw [← List.getD_eq_getElem _ 0, e1, ← pow_one gen, loadHolds_mul_gen_pow,
    show 1 + (2 * k + 1) = 2 + 2 * k by omega] at l1
  simp only [List.getElem_map, List.getElem_range]
  rw [memAt_of_load l0, memAt_of_load l1, List.getD_eq_getElem _ _ h1]

/-! ## The callees' meanings this proof takes -/

/-- **`aggregate_claims`, its hints named**: on a valuation of its body (its calls under a
relation below `coreProgram.Rel`), the meaning holds with the hints `aggHints rd σ`. -/
def MeaningAggregateClaimsW (rd : Reader) (h : BatchingHints) : List E → List E → Prop
  | [ncg, cpi, cfresh, ccarried, dst, tabs], rets => WinTabs rd tabs →
      ∀ m, 1 ≤ m → m ≤ 16 → ncg = gen ^ m →
      rets = [] ∧ ∃ out : BytecodeClaim,
        out.bytecodePoint.length = bytecodeVars ∧ ReadsAt rd dst out.toWords ∧
        ∀ cs : List ChildClaims, cs.length = m →
          (∀ c (hc : c < cs.length), ChildWordsAt rd cpi cfresh ccarried c cs[c]) →
          Batch.batchCore cs h = some out
  | _, _ => False


kernel_rfl agg_params : (fn% «aggregate_claims»).params = [.n 0, .n 1, .n 2, .n 3, .n 4, .n 5]

/-- **`aggregate_claims` at a valuation** writes the batching, with the hints `aggHints rd σ`, of
the children whose words the memory holds. -/
theorem aggregate_claims_val {C : CallRel} {rd : Reader} (hm : MemOk rd)
    (hle : CallRel.Le C (coreProgram.Rel rd))
    {σ : Val} {args rets : List E} (hpar : (fn% «aggregate_claims»).params.map σ = args)
    (hbC : Stmt.HoldsList C rd σ (Fn.body fn% «aggregate_claims») False (fun rs => rs = rets)) :
    MeaningAggregateClaimsW rd (aggHints rd σ) args rets := by
  have hb := holdsList_mono hle _ id (fun _ h => h) hbC
  rw [agg_params] at hpar
  subst hpar
  have hsem : aggFn.Sem (coreProgram.Rel rd) rd [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4),
      σ (.n 5), σ (.n (val% «aggregate_claims» "bc_msgs")), σ (.n (val% «aggregate_claims» "bytecode_star"))] rets :=
    ⟨σ, by simp only [aggFn, agg_params, List.map_append, List.map_cons, List.map_nil]; rfl, hb⟩
  rw [agg_iff] at hsem
  obtain ⟨q0, hq0K, hq0s, ab, l0, l1, l2, l3, l4, l5, l6, l7, l8, -, lf, lc, hg0, hrow⟩ := hsem
  obtain ⟨q, hq, r0, q1, r1, q2, r2, q3, r3, q4, r4, q5, r5, q6, r6, q7, r7, q8, w0, g0, w1, g1, w2, g2,
    w3, g3, w4, g4, n, hnl, hG⟩ := hrow
  have hws : CapAt rd q [w0, w1, w2, w3, w4] := capAt_iff.mpr ⟨_, _, _, _, _, rfl, g0, g1, g2, g3, g4⟩
  obtain ⟨κ, -, hκ, L, hL⟩ := hm
  simp only [List.map_cons, List.map_nil, MeaningAggregateClaimsW]
  intro hW m hm1 hm16 hN
  obtain ⟨hpow, ch, c0', c1', -, hg1, run, hrun, p, hpK, hps, pt, t', fin, hbs, a0, ha0, pt1, hpt10, hpt⟩ :=
    grindV_sound hκ L hL hW hG
  obtain ⟨hpts, wT, hw0, -, hg2, x, hx, hchk, hdst⟩ := ptV_sound hpt
  obtain ⟨hdsts, hl23, hr⟩ := dstV_sound hdst
  subst hr
  refine ⟨rfl, ?_⟩
  -- the nonce's permutation, named
  set N := keccakF1600 (stateOfCells (cells13 (tagRate [(n, dsPowNonce)] ++
    capOf (keccakF1600 (stateOfCells (cells13 ([r0, r1, r2, r3, r4, r5, r6, r7] ++
      [w0, w1, w2, w3, w4])) false)))) false) with hNdef
  have hpN : PtrOf rd p N := (stateAt_iff.mpr ⟨hpK, hps⟩).ptrOf
  -- the sumcheck
  obtain ⟨rounds, hrl, hrdm, hrsp, p', -, hret⟩ :=
    MeaningBatchSumcheck.sound (by omega) ((batch_sumcheck_holds rd _ _).1 hbs) hpN
  simp only [List.cons.injEq, and_true] at hret
  obtain ⟨-, rfl⟩ := hret
  obtain ⟨rs, hrs⟩ : ∃ rs, rs = (bsRun rounds run ⟨N, []⟩).1.1 := ⟨_, rfl⟩
  rw [← hrs] at hrsp
  have hrsl : rs.length = 23 := by rw [hrs, bsRun_len, hrl]
  have hrnd : rounds = aggRounds rd σ := rounds_of_reads hrl hrdm
  refine ⟨⟨rs, σ (.n 7)⟩, hrsl, ?_, ?_⟩
  · -- the claim written
    intro k hk
    simp only [BytecodeClaim.toWords, List.length_append, List.length_cons, List.length_nil,
      hrsl] at hk
    by_cases hk23 : k < 23
    · rw [show (BytecodeClaim.toWords ⟨rs, σ (.n 7)⟩)[k] = rs[k] from
        List.getElem_append_left (by rw [hrsl]; exact hk23)]
      obtain ⟨a, h1, h2⟩ := hdsts k hk23
      rw [Nat.zero_add] at h1 h2
      rw [loadHolds_unique (hrsp k (by rw [hrsl]; exact hk23)) h1]
      exact h2
    · obtain rfl : k = 23 := by omega
      rw [show (BytecodeClaim.toWords ⟨rs, σ (.n 7)⟩)[23] = σ (.n 7) by
        simp [BytecodeClaim.toWords, List.getElem_append_right, hrsl]]
      exact hl23
  -- the batching
  intro cs hcl hcw
  have hmo : m < ordG := by unfold ordG; omega
  -- the seed and row 0
  have hrow0 : RowR rd ab (aggS0.absorbAll (Batch.childCountCells m) dsObserve) := by
    rw [absorb_head]
    refine ⟨rfl, ⟨q0, l0, ?_⟩, ?_⟩
    · rw [← seedState_eq]
      exact (stateAt_iff.mpr ⟨hq0K, hq0s⟩).ptrOf
    · rw [rateOf_four _ _ rfl, ← hN]
      exact reads8 l1 l2 l3 l4 l5 l6 l7 l8
  -- the absorbing rows
  have L25 : ∀ c < m, L25Step rd ab (σ (.n 2)) lf (σ (.n 3)) lc (σ (.n 1)) (gen ^ c) :=
    Digest.loop_sound (f := fn_idx% «aggregate_claims_loop0»)
      (ps := [σ (.n 0), ab, σ (.n 2), lf, σ (.n 3), lc, σ (.n 1)]) hmo hN
      (fun _ ⟨k, hk⟩ ↦ match k, hk with
        | j + 1, hk => ⟨(l25_step hk).1, fun hne ↦ ⟨j, (l25_step hk).2 hne⟩⟩) hg0
  have hrowm := absorb_rows hcl hcw L25 hrow0 m le_rfl
  rw [List.take_of_length_le (by omega), show Batch.childCountCells m ++ cs.flatMap Batch.childCells =
    Batch.cellsBeforeChallenge cs by rw [Batch.cellsBeforeChallenge, hcl]] at hrowm
  -- the last row's permutation and the nonce's
  change RowR rd _ (aggAbs cs) at hrowm
  have hp4 := hrowm.1
  rw [← hN, ← p9_eq] at hrowm
  have hperm := row_perm hrowm hq (reads8 q1 q2 q3 q4 q5 q6 q7 q8) hws
  have hn : n = (aggHints rd σ).lambdaGrindNonce := (memAt_of_load hnl).symm
  have hNeq : N = aggN cs (aggHints rd σ).lambdaGrindNonce := by
    have ha : (aggAbs cs).absorb n dsPowNonce = ⟨(aggAbs cs).perm, [(n, dsPowNonce)]⟩ := by
      simp [Fs.absorb, hp4, rateScalars]
    rw [hNdef, hperm, ← hn, aggN, Fs.nonceState, ha, tagRate_eq _ (by simp)]
    exact permOf_carried (aggAbs cs).perm [(n, dsPowNonce)]
  have hlam : cellsOfState N false 0 = challengeOf (aggN cs (aggHints rd σ).lambdaGrindNonce) := by
    rw [hNeq, cellsOfState_zero]
  -- the proof of work
  have hpowOk : powOk Batch.batchLambdaGrindBits
      (Keccak.lane (aggN cs (aggHints rd σ).lambdaGrindNonce) 2) = true :=
    ((grindOk_iff (s := aggAbs cs) (bits := 2) (by omega) (aggHints rd σ).lambdaGrindNonce).2
      (by rw [← aggN, ← cellsOfState_one, ← hNeq]; exact hpow)).resolve_left (by omega)
  set lam := cellsOfState N false 0
  have hagg : (aggLam cs (aggHints rd σ).lambdaGrindNonce).1 = Batch.lambdaPowers lam m := by
    simp only [aggLam, hcl, hlam]
  -- the records
  have L26 : ∀ c < m, L26Step rd ch lf lc (lam * lam) lam (gen ^ c) :=
    Digest.loop_sound (f := fn_idx% «aggregate_claims_loop1») (ps := [σ (.n 0), ch, lf, lc, lam * lam, lam])
      hmo hN (fun _ hy ↦ ⟨(l26_step hy).1 _ _ _ _ _ _ rfl, (l26_step hy).2⟩) hg1
  have CH := chain_rows hcl hcw L25 L26 (memAt_of_load c0') (memAt_of_load c1')
  have hclaim : Batch.batchedClaim cs (aggLam cs (aggHints rd σ).lambdaGrindNonce).1 = run := by
    obtain ⟨-, hacc⟩ := CH m le_rfl
    rw [List.take_of_length_le (by omega)] at hacc
    rw [hagg, ← memAt_of_load hrun, hN, ← pow_two, hacc]
    rfl
  -- the sumcheck's run
  have hrun' : aggRun cs (aggHints rd σ) = bsRun rounds run ⟨N, []⟩ := by
    rw [aggRun, hclaim, hrnd, hNeq]
    rfl
  -- the point plus one
  have hpt1 : ∀ k < 23, memAt rd pt1 k = 1 + memAt rd pt k := by
    intro k hk
    rcases k with _ | k
    · rw [memAt_of_load hpt10, memAt_of_load ha0]
    · obtain ⟨a, h1, h2⟩ := hpts k (by omega)
      rw [Nat.add_comm] at h1 h2
      rw [memAt_of_load h2, memAt_of_load h1]
  have hptr : (memRun rd pt1 23).map (1 + ·) = rs := by
    rw [map_one_add_memRun hpt1, readsAt_memRun hrsp, hrsl]
  -- the weights
  have L27 : ∀ c < m, L27Step rd lf lc pt1 ch wT lam (gen ^ c) :=
    Digest.loop_sound (f := fn_idx% «aggregate_claims_loop2») (ps := [σ (.n 0), lf, lc, pt1, ch, wT, lam])
      hmo hN (fun _ hy ↦ ⟨(l27_step hy).1 _ _ _ _ _ _ _ rfl, (l27_step hy).2⟩) hg2
  have W := weight_rows hcl hcw L25 L27 (fun c hc ↦ (CH c hc.le).1) hptr (memAt_of_load hw0) m le_rfl
  rw [List.take_of_length_le (by omega)] at W
  have hwgt : Batch.batchedBytecodeWeight cs (aggLam cs (aggHints rd σ).lambdaGrindNonce).1 rs = x := by
    rw [hagg, ← memAt_of_load hx, hN, W]
    rfl
  -- the check
  have hfin : (bsRun rounds run ⟨N, []⟩).1.2 = σ (.n 7) * x := e_add_eq_zero_iff.mp hchk
  rw [batch_fs, ite_pos' hpowOk, hrun', ← hrs, hwgt, hfin]
  exact ite_pos' rfl

end
end LeanVM.Guest.Functions.Main
