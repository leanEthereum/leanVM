/-
  LeanVM.Guest.B1.Main.AggLoopK

  `aggregate_claims`' absorbing loop complete by trees whose permutations write the Spec's words.
-/

module

public import LeanVM.Guest.B1.Main.AggKeccak
public import LeanVM.Guest.B1.KeccakGkr.Reout
public import LeanVM.Guest.B1.Tables.KeccakT
public import LeanVM.Guest.B1.Sumcheck.BatchKeccak
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.CoreLemmas
import LeanVM.Guest.Memory.Straight
import LeanVM.KernelRfl
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# The absorbing loop, its words the Spec's

`agg_l25` builds `aggregate_claims_loop0`'s trees from its relation: their permutations' challenge and second cells
hold words nobody chose. Its body reads those cells nowhere (`l0U`, `l0U_outOnly`), so `Tree.reout` re-chooses them
in every iteration as the Spec's (`l0Nu`): iteration `c`, at the counter `g^c`, permutes the batching's sponge
before child `c`'s cells (`aggSc`), whose waiting scalars are the row's rate cells (`aggSc_rate`), then each block of
the child's cells (`l0Fs`).

* `l0Tok cs`: the tokens an iteration's node must name, the sponge's state and each permutation's output.
* `l0_every`: the re-chosen loop's every node exact given them.
* `agg_l25K`: the loop complete by such trees; `aggregate_claims_completeAtTBRK`: `aggregate_claims` complete with,
  besides, every node of the loop in its tree exact given its tokens.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.EndExec
open LeanVM.Guest.B1 (KeccakTokFn CompleteAtDTB CompleteAtDTBR Returns)
open LeanVM.Guest.B1.Digest LeanVM.Node
open LeanVM.Guest.Budget (NodeHonest)

@[expose] public section

/-! ## The Spec's sponges -/

/-- **The batching's sponge before child `c`'s row**: the count's cells and the first `c` children's absorbed. -/
def aggSc (cs : List ChildClaims) (c : ℕ) : Fs :=
  aggS0.absorbAll (Batch.childCountCells cs.length ++ (cs.take c).flatMap Batch.childCells) dsObserve

/-- After every child, the batching's sponge. -/
theorem aggSc_length (cs : List ChildClaims) : aggSc cs cs.length = aggAbs cs := by
  rw [aggSc, List.take_length]
  rfl

/-- **The sponge after the count's and some children's cells waits on the last block**: the count's, or the last
child's last two carried words and two zeros. -/
theorem absCells_rate (m : ℕ) (cs : List ChildClaims)
    (hlen : ∀ c ∈ cs, c.freshClaim.bytecodePoint.length = 23 ∧ c.carriedClaim.bytecodePoint.length = 23) :
    (aggS0.absorbAll (Batch.childCountCells m ++ cs.flatMap Batch.childCells) dsObserve).pend.length = 4 ∧
      rateOf (aggS0.absorbAll (Batch.childCountCells m ++ cs.flatMap Batch.childCells) dsObserve).pend =
        absRate m (cwOf cs) cs.length := by
  have hcells : cs.flatMap Batch.childCells = cs.flatMap fun c => c.toWords ++ [0, 0] :=
    List.flatMap_congr fun c hc => childCells_eq c (hlen c hc).1 (hlen c hc).2
  have hw : ∀ c ∈ cs, (c.toWords ++ [(0 : E), 0]).length = 52 := fun c hc => by
    simp [ChildClaims.toWords, digestCells, BytecodeClaim.toWords, (hlen c hc).1, (hlen c hc).2]
  have hab : aggS0.absorbAll (Batch.childCountCells m ++ cs.flatMap Batch.childCells) dsObserve =
      (aggS0.absorbAll (Batch.childCountCells m) dsObserve).absorbAll (cs.flatMap Batch.childCells) dsObserve := by
    rw [Fs.absorbAll, List.foldl_append, ← Fs.absorbAll, ← Fs.absorbAll]
  rw [hab, absorb_head, hcells]
  obtain rfl | ⟨cs', c, rfl⟩ : cs = [] ∨ ∃ cs' c, cs = cs' ++ [c] := by
    rcases List.eq_nil_or_concat cs with h | ⟨l, b, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨l, b, by rw [h, List.concat_eq_append]⟩
  · refine ⟨rfl, ?_⟩
    show rateOf ([gen ^ m, 0, 0, 0].map (·, dsObserve)) = _
    rw [rateOf_four _ _ rfl]
    simp [absRate, dsObserve]
  obtain ⟨k, hk⟩ : ∃ k, cs'.length = k := ⟨_, rfl⟩
  have hL : ((cs' ++ [c]).flatMap fun c => c.toWords ++ [(0 : E), 0]).length = 4 * (13 * (k + 1) - 1 + 1) := by
    rw [List.length_flatMap, List.map_congr_left hw]
    simp [hk]; omega
  have hp := absorb_blocks dsObserve _ (s := ⟨Batch.batchSeed, [gen ^ m, 0, 0, 0].map (·, dsObserve)⟩) rfl hL
  have hc := hlen c (by simp)
  have hl' : (cs'.flatMap fun c => c.toWords ++ [(0 : E), 0]).length = 52 * k := by
    rw [List.length_flatMap, List.map_congr_left fun c' hc' => hw c' (by simp [hc'])]
    simp [hk, mul_comm]
  have hC : c.carriedClaim.toWords.length = 24 := by simp [BytecodeClaim.toWords, hc.2]
  have hAB : (digestCells c.publicInput ++ c.freshClaim.toWords).length = 26 := by
    simp [digestCells, BytecodeClaim.toWords, hc.1]
  have hd : ((cs' ++ [c]).flatMap fun c => c.toWords ++ [(0 : E), 0]).drop (4 * (13 * (k + 1) - 1)) =
      [c.carriedClaim.toWords.getD 22 0, c.carriedClaim.toWords.getD 23 0, 0, 0] := by
    rw [List.flatMap_append, List.drop_append, List.drop_eq_nil_of_le (by rw [hl']; omega),
      List.nil_append, hl', show 4 * (13 * (k + 1) - 1) - 52 * k = 48 by omega]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ChildClaims.toWords, List.append_assoc]
    rw [← List.append_assoc (digestCells _), List.drop_append, List.drop_eq_nil_of_le (by rw [hAB]; omega),
      List.nil_append, hAB, show 48 - 26 = 22 from rfl, List.drop_append_of_le_length (by omega),
      List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega),
      List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    rfl
  rw [hp, hd]
  refine ⟨rfl, ?_⟩
  rw [rateOf_four _ _ rfl]
  simp [absRate, cwOf, hk, dsObserve]

/-- **The sponge before child `c`'s row waits on its row's rate cells.** -/
theorem aggSc_rate {cs : List ChildClaims}
    (hlen : ∀ c ∈ cs, c.freshClaim.bytecodePoint.length = 23 ∧ c.carriedClaim.bytecodePoint.length = 23)
    {c : ℕ} (hc : c ≤ cs.length) :
    (aggSc cs c).pend.length = 4 ∧ rateOf (aggSc cs c).pend = absRate cs.length (cwOf cs) c := by
  have h := absCells_rate cs.length (cs.take c) fun x hx => hlen x (List.mem_of_mem_take hx)
  rw [List.length_take_of_le hc] at h
  refine ⟨h.1, h.2.trans ?_⟩
  cases c with
  | zero => rfl
  | succ c =>
    have hw : cwOf (cs.take (c + 1)) c = cwOf cs c := by
      simp [cwOf, List.map_take, List.getD_eq_getElem?_getD]
    simp only [absRate, hw]

/-! ## The values re-chosen -/

/-- The challenge and second cells of the loop's permutations (`l0Outs`). -/
def l0Cells : List V := l0Outs.flatMap fun o => [.n o.1, .n o.2.1]

/-- `aggregate_claims_loop0`'s values its body reads only as its permutations' outputs. -/
def l0U (g : FnId) : List V := if g = fn_idx% «aggregate_claims_loop0» then l0Cells else []

theorem l0U_outOnly : ∀ g fn, coreProgram.find? g = some fn → outOnly (l0U g) fn = true := by
  intro g fn hf
  unfold l0U
  split_ifs with hg
  · subst hg
    rw [find_aggregate_claims_loop0, Option.some.injEq] at hf
    subst hf
    decide +kernel
  · exact outOnly_nil fn

/-- The sponge an iteration's node permutes: at the counter `g^c`, before child `c`'s row. -/
noncomputable def l0S (cs : List ChildClaims) (σ : Val) : Fs := aggSc cs (logG (σ (.n 0)))

/-- The words the loop's permutations write from the sponge `S`. -/
def l0Words (σ : Val) (S : Fs) : List (V × E) :=
  (List.range 13).flatMap fun k => [(.n (l0Outs.getD k (0, 0, 0)).1, challengeOf (l0Fs σ S k).perm),
    (.n (l0Outs.getD k (0, 0, 0)).2.1, powCell (l0Fs σ S k).perm)]

/-- **The Spec's words of the loop's permutations**, on a node. -/
noncomputable def l0Nu (cs : List ChildClaims) (_ : FnId) (σ : Val) (v : V) : E := ((l0Words σ (l0S cs σ)).lookup v).getD 0

theorem l0Words_lookup (σ : Val) (S : Fs) : ∀ k < 13,
    (l0Words σ S).lookup (.n (l0Outs.getD k (0, 0, 0)).1) = some (challengeOf (l0Fs σ S k).perm) ∧
      (l0Words σ S).lookup (.n (l0Outs.getD k (0, 0, 0)).2.1) = some (powCell (l0Fs σ S k).perm) := by
  intro k hk
  interval_cases k <;> exact ⟨rfl, rfl⟩

/-- The values of the twelve observed blocks. -/
def l0BlockIdx : List (List ℕ) :=
  [[47, 51, 54, 57], [63, 66, 69, 72], [78, 81, 84, 87], [93, 96, 99, 102], [108, 111, 114, 117],
    [123, 126, 129, 132], [138, 141, 144, 147], [153, 156, 159, 162], [168, 171, 174, 177], [183, 186, 189, 192],
    [198, 201, 204, 207], [213, 216, 219, 222]]

theorem l0Blocks_eq (σ : Val) : l0Blocks σ = l0BlockIdx.map fun b => b.map fun i => σ (.n i) := rfl

theorem l0Blocks_keep : ∀ b ∈ l0BlockIdx, ∀ i ∈ b, V.n i ∉ l0Cells := by decide +kernel

theorem l0Fs_congr {σ σ' : Val} (h : ∀ b ∈ l0BlockIdx, ∀ i ∈ b, σ' (.n i) = σ (.n i)) (S : Fs) :
    ∀ k, l0Fs σ' S k = l0Fs σ S k
  | 0 => rfl
  | k + 1 => by
      have hb : l0Blocks σ' = l0Blocks σ := by
        rw [l0Blocks_eq, l0Blocks_eq]
        exact List.map_congr_left fun b hb => List.map_congr_left fun i hi => h b hb i hi
      simp only [l0Fs, l0Fs_congr h S k, hb]

/-! ## An iteration -/

/-- The atoms giving an iteration's row pointer, its rate cells and its next counter. -/
def l0RowAtoms : List Atom :=
  [.mul (.n 8) (.n 0) (.n 0), .mul (.n 9) (.n 8) (.n 8), .mul (.n 10) (.n 9) (.n 9), .mul (.n 11) (.n 10) (.n 0),
    .mul (.n 12) (.n 2) (.n 11), .load (.n 14) (.n 12) 1, .load (.n 15) (.n 12) 2, .load (.n 16) (.n 12) 3,
    .load (.n 17) (.n 12) 4, .load (.n 18) (.n 12) 5, .load (.n 19) (.n 12) 6, .load (.n 20) (.n 12) 7,
    .load (.n 21) (.n 12) 8, .const (.n 237) (word 2 0), .mul (.n 238) (.n 0) (.n 237),
    .add (.n 239) (.n 238) (.n 1), .const (.n 240) (word 2 0), .mul (.n 241) (.n 0) (.n 240)]

theorem l0Row_lead : l0RowAtoms.all (fun a => (leadAtoms (fn% «aggregate_claims_loop0»).body).any (atomEqb · a)) =
    true := by
  decide +kernel

/-- **What an iteration's path gives**: its rate cells loaded from row `σ 2 · σ 0 ^ 9`, its guard and next
counter. -/
theorem l0_facts {rd : Reader} {σ : Val} {es : List Memory.Ev} {vs : List V}
    (hw : walk σ (fn% «aggregate_claims_loop0»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ) :
    (∀ k < 8, LoadHolds rd (σ (.n 2) * σ (.n 0) ^ 9) (k + 1) (σ (.n (14 + k)))) ∧
      σ (.n 239) = σ (.n 0) * gen + σ (.n 1) ∧ σ (.n 241) = σ (.n 0) * gen := by
  have hat := leadAll_holds hw hes l0Row_lead
  simp only [l0RowAtoms, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Atom.Holds] at hat
  obtain ⟨e8, e9, e10, e11, e12, l14, l15, l16, l17, l18, l19, l20, l21, c237, e238, e239, c240, e241⟩ := hat
  have h12 : σ (.n 12) = σ (.n 2) * σ (.n 0) ^ 9 := by rw [e12, e11, e10, e9, e8]; ring
  refine ⟨fun k hk => ?_, by rw [e239, e238, c237, word_gen], by rw [e241, c240, word_gen]⟩
  rw [← h12]
  interval_cases k
  exacts [l14, l15, l16, l17, l18, l19, l20, l21]

theorem loadHolds_eq {rd : K → Option E} {p : E} {off : ℕ} {a b : E} (ha : LoadHolds rd p off a)
    (hb : LoadHolds rd p off b) : a = b :=
  Option.some.inj (ha.2.symm.trans hb.2)

theorem rate8_eq {x : ℕ → E} {L : List E} (hl : L.length = 8) (h : ∀ k < 8, x k = L.getD k 0) :
    [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7] = L := by
  match L, hl with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ =>
    simp only [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega),
      h 6 (by omega), h 7 (by omega)]
    rfl

/-- **The tokens an iteration's node names**: the sponge before its child's row, each permutation's output. -/
def l0Tok (cs : List ChildClaims) (rd : Reader) (σ : Val) : Prop :=
  rd.TokenOf (σ (.n 13)) (l0S cs σ).state ∧
    ∀ k < 13, rd.TokenOf (σ (.n (l0Outs.getD k (0, 0, 0)).2.2)) (l0Fs σ (l0S cs σ) k).perm

/-- **An iteration exact given its tokens**, once re-chosen: at the counter `g^c`, the row `c` of the absorbing
table read from `ab`. -/
theorem l0_node {cs : List ChildClaims} {m : ℕ} (hcl : cs.length = m) (hm : m < 2 ^ 64 - 1)
    (hlen : ∀ c ∈ cs, c.freshClaim.bytecodePoint.length = 23 ∧ c.carriedClaim.bytecodePoint.length = 23)
    {rd : Reader} {ab : E} {tk : ℕ → E} {c : ℕ} (hc : c < m)
    (hrow : ReadsAt rd (ab * gen ^ (9 * c)) (absRow m (cwOf cs) tk c)) {σ : Val} {es : List Memory.Ev} {vs : List V}
    (hw : walk (reoutVal l0U (l0Nu cs) fn_idx% «aggregate_claims_loop0» σ) (fn% «aggregate_claims_loop0»).body =
      .ret es vs)
    (hes : ∀ e ∈ es, e.Holds rd (reoutVal l0U (l0Nu cs) fn_idx% «aggregate_claims_loop0» σ))
    (h0 : σ (.n 0) = gen ^ c) (h2 : σ (.n 2) = ab) :
    ∀ rd', l0Tok cs rd' (reoutVal l0U (l0Nu cs) fn_idx% «aggregate_claims_loop0» σ) →
      KeccakExactAt coreProgram rd' fn_idx% «aggregate_claims_loop0»
        (reoutVal l0U (l0Nu cs) fn_idx% «aggregate_claims_loop0» σ) := by
  intro rd' ⟨hr, ht⟩
  set σ' := reoutVal l0U (l0Nu cs) fn_idx% «aggregate_claims_loop0» σ with hσ'
  have hkeep : ∀ i, V.n i ∉ l0Cells → σ' (.n i) = σ (.n i) := fun i hi =>
    reoutVal_eq (by rw [l0U, ite_eq_left rfl]; exact hi)
  have k0 : σ' (.n 0) = gen ^ c := by rw [hkeep 0 (by decide), h0]
  have k2 : σ' (.n 2) = ab := by rw [hkeep 2 (by decide), h2]
  have hS : l0S cs σ' = aggSc cs c := by rw [l0S, k0, logG_gen_pow (by omega)]
  have hS0 : l0S cs σ = aggSc cs c := by rw [l0S, h0, logG_gen_pow (by omega)]
  have hfs : ∀ k, l0Fs σ' (aggSc cs c) k = l0Fs σ (aggSc cs c) k :=
    l0Fs_congr (fun b hb i hi => hkeep i (l0Blocks_keep b hb i hi)) _
  obtain ⟨hl4, hrate⟩ := aggSc_rate hlen (c := c) (by omega)
  obtain ⟨hld, -, -⟩ := l0_facts hw hes
  have hx : ∀ k < 8, σ' (.n (14 + k)) = (absRate m (cwOf cs) c).getD k 0 := fun k hk => by
    have h1 := hld k hk
    rw [k0, k2, ← pow_mul, mul_comm c 9] at h1
    have h2 := readsAt_load hrow (k := k + 1) (by rw [absRow_length]; omega)
    exact loadHolds_eq h1 h2
  rw [hS] at hr ht
  refine aggregate_claims_loop0_keccakExact hw hes (S := aggSc cs c) hl4 ?_ hr ht ?_
  · rw [hrate, hcl]
    exact rate8_eq (x := fun k => σ' (.n (14 + k))) (by cases c <;> rfl) hx
  · intro k hk
    obtain ⟨l1, l2⟩ := l0Words_lookup σ (l0S cs σ) k hk
    have m1 : V.n (l0Outs.getD k (0, 0, 0)).1 ∈ l0U fn_idx% «aggregate_claims_loop0» := by
      rw [l0U, ite_eq_left rfl]; interval_cases k <;> decide
    have m2 : V.n (l0Outs.getD k (0, 0, 0)).2.1 ∈ l0U fn_idx% «aggregate_claims_loop0» := by
      rw [l0U, ite_eq_left rfl]; interval_cases k <;> decide
    rw [hfs]
    refine ⟨?_, ?_⟩
    · rw [hσ', reoutVal, ite_eq_left m1, l0Nu, l1, hS0, Option.getD_some]
    · rw [hσ', reoutVal, ite_eq_left m2, l0Nu, l2, hS0, Option.getD_some]

/-- The loop's tail call. -/
def l0Call : Stmt :=
  .callIf (.n 239) fn_idx% «aggregate_claims_loop0» [.n 241, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6, .n 7]

/-- `aggregate_claims_loop0`'s body but its `ret`. -/
noncomputable def l0P : List Stmt := (fn% «aggregate_claims_loop0»).body.dropLast

theorem l0_last : (fn% «aggregate_claims_loop0»).body.getLast? = some (.ret []) := by kernel_rfl

theorem l0_body_eq : (fn% «aggregate_claims_loop0»).body = l0P ++ [.ret []] := by
  have h := l0_last
  rw [List.getLast?_eq_some_iff] at h
  obtain ⟨l, hl⟩ := h
  rw [l0P, hl, List.dropLast_concat]

theorem l0P_straight : l0P.all Stmt.straight = true := by decide +kernel

theorem l0P_calls : l0P.filterMap Stmt.callS =
    [(some (.n 239), fn_idx% «aggregate_claims_loop0», [.n 241, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6, .n 7], [])] := by
  decide +kernel

theorem l0_params : (fn% «aggregate_claims_loop0»).params = (List.range 8).map V.n := by decide +kernel

/-- **Every iteration exact given its tokens**, the loop re-chosen: its tree from iteration `c` on, `d + 1`
iterations left, on rows `absRow` of the absorbing table at `ab`. -/
theorem l0_every {rd : Reader} (hfree : rd.free = true) {cs : List ChildClaims} {m : ℕ} (hcl : cs.length = m)
    (hm : m < 2 ^ 64 - 1)
    (hlen : ∀ c ∈ cs, c.freshClaim.bytecodePoint.length = 23 ∧ c.carriedClaim.bytecodePoint.length = 23)
    {ab cf lf cc lc cpi : E} {tk : ℕ → E}
    (hrows : ∀ c ≤ m, ReadsAt rd (ab * gen ^ (9 * c)) (absRow m (cwOf cs) tk c)) :
    ∀ (d c : ℕ) (t : Tree) {rets : List E}, c + d + 1 = m → t.name = fn_idx% «aggregate_claims_loop0» →
      t.Valid coreProgram rd [gen ^ c, gen ^ m, ab, cf, lf, cc, lc, cpi] rets →
      KeccakTokFn (l0Tok cs) (t.reout l0U (l0Nu cs)) fn_idx% «aggregate_claims_loop0» := by
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro c t rets hcd hn hv
    have hv' := valid_reout (ν := l0Nu cs) l0U_outOnly hfree t hv
    cases t with
    | phantom => exact hv.elim
    | node f σ bufs kids => ?_
    simp only [Tree.name] at hn
    subst hn
    rw [reout_node'] at hv'
    obtain ⟨fn', hf', -, es', vs', hw', -, hes', -⟩ := hv'
    rw [find_aggregate_claims_loop0, Option.some.injEq] at hf'
    subst hf'
    obtain ⟨fn, hf, hp, es, vs, hw, -, hes, hk⟩ := hv
    rw [find_aggregate_claims_loop0, Option.some.injEq] at hf
    subst hf
    rw [l0_params] at hp
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, List.cons.injEq, and_true] at hp
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7⟩ := hp
    have hnode := l0_node hcl hm hlen (c := c) (by omega) (hrows c (by omega)) hw' hes' p0 p2
    obtain ⟨-, e239, e241⟩ := l0_facts hw hes
    have hw0 := hw
    rw [l0_body_eq, walk_straight σ [] _ l0P_straight, Out.ret.injEq] at hw0
    obtain ⟨rfl, -⟩ := hw0
    rw [(straight_parts σ _ l0P_straight).2.2.2, l0P_calls] at hk
    simp only [List.map_cons, List.map_nil, mkCall] at hk
    unfold KeccakTokFn
    rw [reout_node', Tree.every_node]
    refine ⟨fun _ => hnode, ?_⟩
    obtain _ | ⟨k, _ | ⟨k', ks⟩⟩ := kids
    · exact hk.elim
    · obtain ⟨hkn, hkv, -⟩ := hk
      rw [Tree.reoutKids, Tree.reoutKids, Tree.EveryKids, Tree.EveryKids]
      refine ⟨?_, trivial⟩
      by_cases h239 : σ (.n 239) = 0
      · simp only [h239, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hkv
        rw [reout_phantom]
        exact Tree.every_phantom
      · simp only [h239, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv
        rw [e241, p0, ← pow_succ, p1, p2, p3, p4, p5, p6, p7] at hkv
        first
          | exact ih (c + 1) k (by omega) hkn hkv
          | exact absurd (by rw [e239, p0, p1, show c = m - 1 by omega]; exact gen_last_add m (by omega)) h239
    · exact hk.2.2.elim

/-! ## The loop complete -/

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **`aggregate_claims_loop0`, complete**, within `B`, by trees whose every node is exact given its tokens: at
`aggregate_claims`' honest words `Lk`. -/
theorem agg_l25K {m b0 : ℕ} (hm0 : 0 < m) (hm16 : m ≤ 16) {cs : List ChildClaims}
    (hcl : cs.length = m) {h : BatchingHints} {cpi cf cc dst : E} {tk : ℕ → E} {Lk : Layout}
    (hM : ∀ rd, MemL rd Lk → AggMem rd m b0 cpi cf cc dst cs h tk) {B : ℕ}
    (hB : ∀ rd (t : Tree), t.name = fn_idx% «aggregate_claims_loop0» → t.Valid coreProgram rd
      [1, gen ^ m, gen ^ axAbs m b0, cf, gen ^ axLf b0, cc, gen ^ axLc m b0, cpi] [] →
      t.BufsOk coreProgram → t.total fs ≤ B) :
    CompleteAtDTB fs cert 16 fn_idx% «aggregate_claims_loop0» Lk
      [1, gen ^ m, gen ^ axAbs m b0, cf, gen ^ axLf b0, cc, gen ^ axLc m b0, cpi] (Returns [])
      (fun t => KeccakTokFn (l0Tok cs) t fn_idx% «aggregate_claims_loop0») B := by
  refine (((completeAt_of_rel_pureBatF aggPure (by simp [aggPureSet])
    (fun rd hfr hm => agg_l25 hfr hm0 hcl (hM rd hm)) 16 hB).toDTB.toR).reout (U := l0U) (ν := l0Nu cs)
      (T' := fun _ t => KeccakTokFn (l0Tok cs) t fn_idx% «aggregate_claims_loop0») l0U_outOnly fun rd t rets hl hm hn hv _ => ?_).toDTB fun _ _ h => h
  have hmem := hM rd hm
  obtain ⟨-, -, -, hfl, hcl'⟩ := aggMem_kids hcl hmem
  have hlen : ∀ c ∈ cs, c.freshClaim.bytecodePoint.length = 23 ∧ c.carriedClaim.bytecodePoint.length = 23 := by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    exact ⟨hfl j (by omega), hcl' j (by omega)⟩
  exact l0_every hl.free_eq hcl (by omega) hlen hmem.rows (m - 1) 0 t (by omega) hn (by rw [pow_zero]; exact hv)

/-! ## The batched sumcheck -/

/-- A permutation standing for none. -/
def pdflt : PermSpec := ⟨[], [], .n 0, .n 0, .n 0, .n 0⟩

/-- The sumcheck's permutations, in order. -/
noncomputable def bsPs : List PermSpec := bsL23Chains.headD []

/-- Its permutation `i`. -/
noncomputable def bsP (i : ℕ) : PermSpec := bsPs.getD i pdflt

/-- The first scalar permutation `i` absorbs. -/
noncomputable def bsA (i : ℕ) : V := ((bsP i).cells.getD 0 (.n 0, .n 0, 0)).1

/-- The second scalar permutation `i` absorbs. -/
noncomputable def bsB (i : ℕ) : V := ((bsP i).cells.getD 1 (.n 0, .n 0, 0)).1

/-- The atoms giving round `i`'s words: its two scalars copied from the messages' words `2i`, `2i + 1` at `σ 1`,
its challenge loaded from the point's word `i` at `σ 3`. -/
noncomputable def bsAtoms : List Atom := (List.range 23).flatMap fun i =>
  [.copy (bsA i) (.n ((bsA i).idx - 1)), .load (.n ((bsA i).idx - 1)) (.n 1) (2 * i),
    .copy (bsB i) (.n ((bsB i).idx - 1)), .load (.n ((bsB i).idx - 1)) (.n 1) (2 * i + 1),
    .load (bsP i).c (.n 3) i]

theorem bs_shape : bsL23Chains = [bsPs] ∧ bsPs.length = 23 ∧
    (List.range 23).all (fun i => (bsP i).cells.map (fun q => (q.1, q.2.2)) == [(bsA i, 1), (bsB i, 1)]) = true ∧
    bsAtoms.all (fun a => (leadAtoms (fn% «batch_sumcheck__L23»).body).any (atomEqb · a)) = true := by
  decide +kernel

/-- The second cells of the sumcheck's permutations. -/
noncomputable def bsCells : List V := bsPs.map PermSpec.d

/-- `batch_sumcheck__L23`'s values its body reads only as its permutations' outputs. -/
noncomputable def bsU (g : FnId) : List V := if g = fn_idx% «batch_sumcheck__L23» then bsCells else []

theorem find_bs : coreProgram.find? fn_idx% «batch_sumcheck__L23» = some fn% «batch_sumcheck__L23» :=
  coreProgram_find?_at (j := idx% «batch_sumcheck__L23») rfl

theorem bsU_outOnly : ∀ g fn, coreProgram.find? g = some fn → outOnly (bsU g) fn = true := by
  intro g fn hf
  unfold bsU
  split_ifs with hg
  · subst hg
    rw [find_bs, Option.some.injEq] at hf
    subst hf
    decide +kernel
  · exact outOnly_nil fn

theorem bs_dataOk : dataOk bsL23Chains (bsU fn_idx% «batch_sumcheck__L23») = true := by
  rw [bsU, ite_eq_left rfl]
  decide +kernel

theorem bs_params : (fn% «batch_sumcheck__L23»).params = (List.range 5).map V.n := by decide +kernel

theorem bs_callees : Stmt.blockCallees (fn% «batch_sumcheck__L23»).body = [] := by decide +kernel

/-- **The Spec's words of the sumcheck's permutations** from the state `S0`. -/
noncomputable def bsNu (S0 : KeccakState) (_ : FnId) (σ : Val) : V → E := specOut σ (fun _ => S0) bsL23Chains

/-- **The tokens the sumcheck's node names**: its parameter the state `S0`, each permutation's its output. -/
def bsTok (S0 : KeccakState) (rd : Reader) (σ : Val) : Prop := ChainsTok rd σ (fun _ => S0) bsL23Chains

/-- **A chain of rounds' permutations writes `bsRun`'s challenges**: where each absorbs its round's two words and its
challenge cell holds `bsRun`'s challenge, every challenge cell holds its output's. -/
theorem bs_pin (σ : Val) : ∀ (ps : List PermSpec) (rounds : List (E × E)) (claim : E) (S : KeccakState),
    ps.length = rounds.length →
    (∀ i < ps.length, (ps.getD i pdflt).pend σ = [((rounds.getD i 0).1, dsObserve), ((rounds.getD i 0).2, dsObserve)] ∧
      σ (ps.getD i pdflt).c = (bsRun rounds claim ⟨S, []⟩).1.1.getD i 0) →
    ∀ q ∈ chainSpecWords σ S ps, q.1 ∉ ps.map PermSpec.d → σ q.1 = q.2
  | [], _, _, _, _, _, q, hq, _ => absurd hq List.not_mem_nil
  | p :: ps, [], _, _, hl, _, _, _, _ => absurd hl (by simp)
  | p :: ps, (g1, gInf) :: rest, claim, S, hl, h, q, hq, hd => by
    obtain ⟨h0p, h0c⟩ := h 0 (by simp)
    simp only [List.getD_cons_zero] at h0p h0c
    have hab : (((⟨S, []⟩ : Fs).absorb g1 dsObserve).absorb gInf dsObserve) = ⟨S, p.pend σ⟩ := by
      rw [h0p]; simp [Fs.absorb, rateScalars]
    rw [bsRun_cons, hab] at h0c
    rw [chainSpecWords] at hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h0c
    rcases List.mem_cons.mp hq with rfl | hq
    · exact absurd (List.mem_cons_self) hd
    refine bs_pin σ ps rest ((gInf * (⟨S, p.pend σ⟩ : Fs).squeeze.1 + (claim + g1 + g1 + gInf)) *
      (⟨S, p.pend σ⟩ : Fs).squeeze.1 + (claim + g1)) (p.out σ S) (by simpa using hl) (fun i hi => ?_) q hq
      fun hm => hd (List.mem_cons_of_mem _ hm)
    obtain ⟨h1p, h1c⟩ := h (i + 1) (by simpa using hi)
    rw [bsRun_cons, hab] at h1c
    simp only [List.getD_cons_succ] at h1p h1c
    exact ⟨h1p, h1c⟩

/-- **The sumcheck's node exact given its tokens**, once re-chosen: on the rounds' words at `σ 1` and `bsRun`'s
challenges from `S0` at `σ 3`. -/
theorem bs_node {rd : Reader} {rounds : List (E × E)} (hl : rounds.length = 23) {claim : E} {S0 : KeccakState}
    {σ : Val} {es es' : List Memory.Ev} {vs vs' : List V}
    (hm : ReadsAt rd (σ (.n 1)) (rounds.flatMap fun g ↦ [g.1, g.2]))
    (hp : ReadsAt rd (σ (.n 3)) (bsRun rounds claim ⟨S0, []⟩).1.1)
    (hw : walk σ (fn% «batch_sumcheck__L23»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ)
    (hw' : walk (reoutVal bsU (bsNu S0) fn_idx% «batch_sumcheck__L23» σ) (fn% «batch_sumcheck__L23»).body =
      .ret es' vs')
    (hes' : ∀ e ∈ es', e.Holds rd (reoutVal bsU (bsNu S0) fn_idx% «batch_sumcheck__L23» σ)) :
    ∀ rd', bsTok S0 rd' (reoutVal bsU (bsNu S0) fn_idx% «batch_sumcheck__L23» σ) →
      KeccakExactAt coreProgram rd' fn_idx% «batch_sumcheck__L23»
        (reoutVal bsU (bsNu S0) fn_idx% «batch_sumcheck__L23» σ) := by
  intro rd' ht
  obtain ⟨hc, hlen, hcells, hlead⟩ := bs_shape
  have hat := leadAll_holds hw hes hlead
  have hpin : ∀ i < bsPs.length, (bsPs.getD i pdflt).pend σ =
      [((rounds.getD i 0).1, dsObserve), ((rounds.getD i 0).2, dsObserve)] ∧
      σ (bsPs.getD i pdflt).c = (bsRun rounds claim ⟨S0, []⟩).1.1.getD i 0 := by
    intro i hi
    rw [hlen] at hi
    have hmem : ∀ a ∈ [Atom.copy (bsA i) (.n ((bsA i).idx - 1)), .load (.n ((bsA i).idx - 1)) (.n 1) (2 * i),
        .copy (bsB i) (.n ((bsB i).idx - 1)), .load (.n ((bsB i).idx - 1)) (.n 1) (2 * i + 1),
        .load (bsP i).c (.n 3) i], a.Holds rd σ := fun a ha =>
      hat a (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ha⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Atom.Holds] at hmem
    obtain ⟨ea, la, eb, lb, lc⟩ := hmem
    have hci := beq_iff_eq.mp (List.all_eq_true.mp hcells i (List.mem_range.mpr hi))
    obtain ⟨ma, mb⟩ := pairs_getD rounds i
    have hra := readsAt_load hm (k := 2 * i) (by simp [List.length_flatMap, hl]; omega)
    have hrb := readsAt_load hm (k := 2 * i + 1) (by simp [List.length_flatMap, hl]; omega)
    have hrc := readsAt_load hp (k := i) (by rw [bsRun_len, hl]; exact hi)
    rw [ma] at hra
    rw [mb] at hrb
    refine ⟨?_, loadHolds_eq lc hrc⟩
    show (bsP i).cells.map (fun q => (σ q.1, q.2.2)) = _
    have e : (bsP i).cells.map (fun q => (σ q.1, q.2.2)) =
        ((bsP i).cells.map (fun q => (q.1, q.2.2))).map (fun q => (σ q.1, q.2)) := by
      rw [List.map_map]; rfl
    rw [e, hci]
    simp only [List.map_cons, List.map_nil, ea, eb, loadHolds_eq la hra, loadHolds_eq lb hrb, dsObserve]
  have hd : ChainsData (reoutVal bsU (bsNu S0) fn_idx% «batch_sumcheck__L23» σ) (fun _ => S0) bsL23Chains :=
    chainsData_reoutVal bs_dataOk (fun _ _ => rfl) fun q hq hu => by
      rw [hc] at hq
      simp only [specWords, specWordsFrom, List.append_nil] at hq
      exact bs_pin σ bsPs rounds claim S0 (by rw [hlen, hl]) hpin q hq
        (by rw [bsU, ite_eq_left rfl] at hu; exact hu)
  exact batch_sumcheck_keccakExact hw' hes' (chainsOut_of hd ht)

/-- **`batch_sumcheck__L23`, complete**, within `B`, by trees whose node is exact given its tokens, from the
batching's sponge after the nonce (`aggN`): at `aggregate_claims`' honest words `Lk`. -/
theorem agg_bsK {m b0 : ℕ} {cs : List ChildClaims} (hcl : cs.length = m) {h : BatchingHints}
    (hrl : h.sumcheckMessages.length = 23) {cpi cf cc dst tabs : E} {tk : ℕ → E} {Lk : Layout}
    (hM : ∀ rd, MemL rd Lk → AggMem rd m b0 cpi cf cc dst cs h tk) {B : ℕ}
    (hB : ∀ rd (t : Tree), t.name = fn_idx% «batch_sumcheck__L23» → t.Valid coreProgram rd
      [0, gen ^ b0 * gen, bcClaimAt cs h m, gen ^ axPt m b0, tabs] [0, (aggRun cs h).1.2] →
      t.BufsOk coreProgram → t.total fs ≤ B) :
    CompleteAtDTB fs cert 16 fn_idx% «batch_sumcheck__L23» Lk
      [0, gen ^ b0 * gen, bcClaimAt cs h m, gen ^ axPt m b0, tabs] (Returns [0, (aggRun cs h).1.2])
      (fun t => KeccakTokFn (bsTok (aggN cs h.lambdaGrindNonce)) t fn_idx% «batch_sumcheck__L23») B := by
  refine (((completeAt_of_rel_pureBatF aggPure (by simp [aggPureSet])
    (fun rd hfr hm => agg_bs hfr hcl hrl (hM rd hm)) 16 hB).toDTB.toR).reout (U := bsU)
      (ν := bsNu (aggN cs h.lambdaGrindNonce))
      (T' := fun _ t => KeccakTokFn (bsTok (aggN cs h.lambdaGrindNonce)) t fn_idx% «batch_sumcheck__L23»)
      bsU_outOnly fun rd t rets hl hm hn hv _ => ?_).toDTB fun _ _ h => h
  have hmem := hM rd hm
  have hv' := valid_reout (ν := bsNu (aggN cs h.lambdaGrindNonce)) bsU_outOnly hl.free_eq t hv
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs kids => ?_
  simp only [Tree.name] at hn
  subst hn
  rw [reout_node'] at hv'
  have hk := everyKids_ne_of_avoid (f := fn_idx% «batch_sumcheck__L23») (L := []) (M := []) rfl rfl rfl find_bs
    (by rw [bs_callees]; exact fun _ h => absurd h List.not_mem_nil) hv'
  obtain ⟨fn', hf', -, es', vs', hw', -, hes', -⟩ := hv'
  rw [find_bs, Option.some.injEq] at hf'
  subst hf'
  obtain ⟨fn, hf, hp, es, vs, hw, -, hes, -⟩ := hv
  rw [find_bs, Option.some.injEq] at hf
  subst hf
  rw [bs_params] at hp
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, List.cons.injEq, and_true] at hp
  obtain ⟨-, p1, -, p3, -⟩ := hp
  unfold KeccakTokFn
  rw [reout_node', Tree.every_node]
  refine ⟨fun _ => bs_node hrl (claim := Batch.batchedClaim cs (aggLam cs h.lambdaGrindNonce).1)
    (by rw [p1]; exact readsAt_tail hmem.msgs) (by rw [p3]; exact hmem.pt) hw hes hw' hes', ?_⟩
  exact hk.mono fun _ _ hg he => absurd he hg

/-! ## `aggregate_claims` -/

/-- **Callees exact given the tokens**: each entered one of a function of `L` (none of `f`) or satisfying its
predicate, which makes its tree `f`'s `KECCAK`s exact. -/
theorem everyKids_tokT {f : FnId} {Tok : Reader → Val → Prop} {L M : List ℕ} (hM : coverIn M = true)
    (hLM : subIn L M = true) (hL : avoidIn f L = true) {rd : Reader} {σ : Val} :
    ∀ (cs : List Call) (Ts : List (Tree → Prop)) (ks : List Tree), Tree.KidsValid coreProgram rd σ cs ks →
      KidsT cs Ts ks → cs.length ≤ Ts.length →
      (∀ p ∈ cs.zip Ts, InL L p.1.f ∨ ∀ k, p.2 k → KeccakTokFn Tok k f) →
      Tree.EveryKids (fun g σ => g = f → ∀ rd, Tok rd σ → KeccakExactAt coreProgram rd g σ) ks
  | [], _, [], _, _, _, _ => by rw [Tree.EveryKids]; trivial
  | c :: cs, T :: Ts, k :: ks, ⟨hn, hc, hks⟩, ⟨hT, hTs⟩, hl, hp => by
    rw [Tree.EveryKids]
    refine ⟨?_, everyKids_tokT hM hLM hL cs Ts ks hks hTs (by simpa using hl)
      fun p h => hp p (List.mem_cons_of_mem _ h)⟩
    by_cases ht : c.taken = true
    · rw [ite_eq_left ht] at hc
      rcases hp (c, T) List.mem_cons_self with hin | hk
      · exact keccakTokFn_avoid hM hLM hL hc (hn ▸ hin)
      · exact hk k (hT ht)
    · rw [ite_eq_right ht] at hc
      obtain ⟨⟨_, _, rfl⟩, -⟩ := hc
      exact Tree.every_phantom
  | _ :: _, [], _, _, _, hl, _ => absurd hl (by simp)
  | [], _, _ :: _, h, _, _, _ => h.elim
  | _ :: _, _ :: _, [], h, _, _, _ => h.elim

/-- `aggregate_claims`' callees but its absorbing loop, none of it. -/
abbrev aggAvoidL : List ℕ := [idx% «aggregate_claims_loop1», idx% «batch_sumcheck__L23», idx% «aggregate_claims_loop2»]

/-- `aggregate_claims`' callees but its sumcheck, none of it. -/
abbrev aggAvoidB : List ℕ := [idx% «aggregate_claims_loop0», idx% «aggregate_claims_loop1», idx% «aggregate_claims_loop2»]

theorem aggAvoid_ok : coverIn aggAvoidL = true ∧ subIn aggAvoidL aggAvoidL = true ∧
    avoidIn fn_idx% «aggregate_claims_loop0» aggAvoidL = true ∧ coverIn aggAvoidB = true ∧
    subIn aggAvoidB aggAvoidB = true ∧ avoidIn fn_idx% «batch_sumcheck__L23» aggAvoidB = true := by
  decide +kernel

theorem aggAvoid_in : InL aggAvoidL fn_idx% «aggregate_claims_loop1» ∧ InL aggAvoidL fn_idx% «batch_sumcheck__L23» ∧
    InL aggAvoidL fn_idx% «aggregate_claims_loop2» ∧ InL aggAvoidB fn_idx% «aggregate_claims_loop0» ∧
    InL aggAvoidB fn_idx% «aggregate_claims_loop1» ∧ InL aggAvoidB fn_idx% «aggregate_claims_loop2» := by
  have hl : ∀ i ∈ aggAvoidL ++ aggAvoidB, i < coreProgram.length := by
    intro i hi; rw [coreProgram_length]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> decide
  exact ⟨⟨_, List.mem_cons_self, hl _ (by simp), rfl⟩, ⟨_, by simp, hl _ (by simp), rfl⟩,
    ⟨_, by simp, hl _ (by simp), rfl⟩, ⟨_, List.mem_cons_self, hl _ (by simp), rfl⟩,
    ⟨_, by simp, hl _ (by simp), rfl⟩, ⟨_, by simp, hl _ (by simp), rfl⟩⟩

/-- `aggregate_claims`' callees' predicates: its absorbing loop's and its sumcheck's nodes exact given their
tokens. -/
noncomputable abbrev aggTsK (cs : List ChildClaims) (h : BatchingHints) : List (Tree → Prop) :=
  aggTsW (fun t => KeccakTokFn (l0Tok cs) t fn_idx% «aggregate_claims_loop0»)
    (fun t => KeccakTokFn (bsTok (aggN cs h.lambdaGrindNonce)) t fn_idx% «batch_sumcheck__L23»)

set_option linter.constructorNameAsVariable false in
/-- **A valid `aggregate_claims` tree whose absorbing loop and sumcheck are exact given their tokens is**, every node
of both. -/
theorem aggTok_of {m : ℕ} {cs : List ChildClaims} {h : BatchingHints} {t : Tree} {rd : Reader} {args rets : List E}
    (ht : NodeHonest coreProgram fn_idx% «aggregate_claims» (AggQ m cs h)
      (fun σ ↦ calls (retEvs (fn% «aggregate_claims») σ)) (fun _ ↦ aggSizes m) (aggTsK cs h) t)
    (hv : t.Valid coreProgram rd args rets) : KeccakTokFn (l0Tok cs) t fn_idx% «aggregate_claims_loop0» ∧
      KeccakTokFn (bsTok (aggN cs h.lambdaGrindNonce)) t fn_idx% «batch_sumcheck__L23» := by
  obtain ⟨σ, ks, rfl, -, hc, hl, hT⟩ := ht
  obtain ⟨fn, hf, -, es, vs, hw, -, -, hk⟩ := hv
  rw [find_aggregate_claims, Option.some.injEq] at hf
  subst hf
  have hc' := hc _ es vs find_aggregate_claims hw
  beta_reduce at hT hl hc'
  rw [← hc'] at hT hl
  rw [agg_shape, walk_straight σ [] aggP aggP_straight, Out.ret.injEq] at hw
  obtain ⟨rfl, -⟩ := hw
  rw [(straight_parts σ _ aggP_straight).2.2.2, aggP_calls] at hk hT hl
  simp only [List.map_cons, List.map_nil, mkCall] at hk hT hl
  obtain ⟨hM, hLM, hL, hM', hLM', hL'⟩ := aggAvoid_ok
  obtain ⟨i1, i2, i3, j0, j1, j2⟩ := aggAvoid_in
  unfold KeccakTokFn
  rw [Tree.every_node, Tree.every_node]
  refine ⟨⟨fun he => absurd he (by decide), everyKids_tokT hM hLM hL _ _ ks hk hT hl ?_⟩,
    ⟨fun he => absurd he (by decide), everyKids_tokT hM' hLM' hL' _ _ ks hk hT hl ?_⟩⟩ <;>
  simp only [aggTsK, aggTsW, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  · exact ⟨Or.inr fun _ h => h, Or.inl i1, Or.inl i2, Or.inl i3⟩
  · exact ⟨Or.inl j0, Or.inl j1, Or.inr fun _ h => h, Or.inl j2⟩

/-- **`aggregate_claims` complete as `aggregate_claims_completeAtTBR`**, every node of its absorbing loop and of its
sumcheck in the tree, besides, exact given its tokens (`l0Tok`, `bsTok` from the sponge after the nonce). -/
theorem aggregate_claims_completeAtTBRK (fs : FnId → ℕ) (cert : FnId → V → ℕ) (SB SK : FnId → ℕ)
    (h25 : TotalLeOn coreProgram fs fn_idx% «aggregate_claims_loop0» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «aggregate_claims_loop0» + fs
          fn_idx% «aggregate_claims_loop0»))
    (h26 : TotalLeOn coreProgram fs fn_idx% «aggregate_claims_loop1» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «aggregate_claims_loop1» + fs
          fn_idx% «aggregate_claims_loop1»))
    (h27 : TotalLeOn coreProgram fs fn_idx% «aggregate_claims_loop2» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «aggregate_claims_loop2» + fs
          fn_idx% «aggregate_claims_loop2»))
    (hbs : TotalLe coreProgram fs fn_idx% «batch_sumcheck__L23» (fun _ => SB fn_idx% «batch_sumcheck__L23»))
    {m : ℕ} (hm1 : 1 ≤ m) (hm16 : m ≤ 16) {cs : List ChildClaims} (hcl : cs.length = m) {h : BatchingHints}
    {out : BytecodeClaim} (hrl : h.sumcheckMessages.length = 23) (hb : Batch.batchCore cs h = some out)
    {cpi cfresh ccarried tabs : E} {ds : ℕ} {Lin : Layout} (tk : ℕ → E)
    (hcw : ∀ rd, MemL rd Lin → ∀ c (hc : c < cs.length), ChildWordsAt rd cpi cfresh ccarried c cs[c])
    (htabs : ∀ rd, LowDef 16 rd → MemL rd Lin → WinTabs rd tabs)
    (htR : ∀ e < 2 ^ 11, ∃ i, (tabs * gen ^ e).limb 0 * addressOfIndex 0 = addressOfIndex i ∧ RegionL Lin i)
    (hdst : (ds, out.toWords) ∈ Lin) :
    CompleteAtDTBR fs cert 16 fn_idx% «aggregate_claims» Lin [gen ^ m, cpi, cfresh, ccarried, gen ^ ds, tabs]
      (Returns []) (fun rd t => ((aggHonest m cs h t ∧ t.pops coreProgram rd = Hints.batchPushes h) ∧
        t.Every (ExactAt coreProgram rd)) ∧ KeccakTokFn (l0Tok cs) t fn_idx% «aggregate_claims_loop0» ∧
          KeccakTokFn (bsTok (aggN cs h.lambdaGrindNonce)) t fn_idx% «batch_sumcheck__L23»)
      (aggB fs SB SK m) :=
  (aggregate_claims_completeAtTBRW fs cert SB SK h26 h27 hm1 hm16 hcl hrl hb tk hcw htabs htR hdst
    (fun t => KeccakTokFn (l0Tok cs) t fn_idx% «aggregate_claims_loop0») (fun b0 Lk hM =>
      agg_l25K (by omega) hm16 hcl hM fun rd t hn hv hb => by
        have := h25 rd t _ [] hn (loopPre_gen (by omega) (by omega) _) hv hb
        simp only [List.getD_cons_succ, List.getD_cons_zero] at this
        rwa [logG_gen_pow (by omega)] at this)
    (fun t => KeccakTokFn (bsTok (aggN cs h.lambdaGrindNonce)) t fn_idx% «batch_sumcheck__L23»)
    fun b0 Lk hM => agg_bsK hcl hrl hM fun rd t hn hv hb => hbs rd t _ _ hn hv hb).monoV le_rfl
    fun _ _ _ hv h => ⟨h.1, aggTok_of (nodeHonest_mono h.2 fun _ hq => hq.1) hv⟩

end
end LeanVM.Guest.B1.Main
