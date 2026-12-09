/-
  LeanVM.Guest.B1.Main.AggKSpecB

  `aggregate_claims`' batching sumcheck decorated by its chain's states (`Tree.KSpec`), from the state its token
  parameter names, returning the chain's last state; it makes no token access.
-/

module

public import LeanVM.Guest.B1.Main.AggKSpecL
public import LeanVM.Guest.CoreMode.Fam.RefKSpecTok
import LeanVM.Guest.Memory.Straight
import LeanVM.KernelRfl
import Mathlib.Tactic.IntervalCases

/-!
# The batching sumcheck's states

`batch_sumcheck__L23` continues its token parameter through `23` permutations (`bsPs`), one per round, and returns
the last one's token copied. From the state `S0` of its parameter, permutation `i`'s token has the state after the
first `i + 1` (`bsSt S0 σ (i + 1)`); `bsSp` names them by value.

* `bs_knode`: the re-chosen node is `KNode` on `bsSp`.
* `bs_kspec`: decorated whenever its parameter's state is `S0` and its returned token's the last (`bsEnd`); its
  accesses none.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.EndExec
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

/-! ## The chain's states -/

/-- The sumcheck's state after its first `k` permutations, from `S0`. -/
noncomputable def bsSt (S0 : KeccakState) (σ : Val) (k : ℕ) : KeccakState :=
  (bsPs.take k).foldl (fun S p => p.out σ S) S0

/-- The state of the sumcheck's returned token: after its `23` permutations. -/
noncomputable def bsEnd (S0 : KeccakState) (σ : Val) : KeccakState := bsSt S0 σ 23

/-- **The sumcheck's spec states**: its parameter `0` and permutation `i`'s token `16 (i + 1)` the states after
`i + 1` permutations, its returned copy `376` the last. -/
noncomputable def bsSp (S0 : KeccakState) (σ : Val) (v : V) : KeccakState :=
  if v.idx = 376 then bsEnd S0 σ else bsSt S0 σ (v.idx / 16)

theorem bsSt_succ (S0 : KeccakState) (σ : Val) {i : ℕ} (hi : i < bsPs.length) :
    bsSt S0 σ (i + 1) = (bsPs.getD i pdflt).out σ (bsSt S0 σ i) := by
  rw [bsSt, bsSt, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil, List.getD_eq_getElem _ _ hi]

/-- The sumcheck's body but its return. -/
noncomputable def bsBody : List Stmt := (fn% «batch_sumcheck__L23»).body.dropLast

theorem bs_last : (fn% «batch_sumcheck__L23»).body.getLast? = some (.ret [.n 376, .n 377]) := by kernel_rfl

theorem bs_body_eq : (fn% «batch_sumcheck__L23»).body = bsBody ++ [.ret [.n 376, .n 377]] := by
  have h := bs_last
  rw [List.getLast?_eq_some_iff] at h
  obtain ⟨l, hl⟩ := h
  rw [bsBody, hl, List.dropLast_concat]

/-- The values the sumcheck's `KECCAK`s read besides its tokens: each permutation's challenge and second cells and
its messages. -/
noncomputable def bsKeep : List V := bsPs.flatMap fun p => p.c :: p.d :: p.msgs

theorem bs_kstatic : bsBody.all Stmt.straight ∧ bsPs.length = 23 ∧ (bsPs.head?.map PermSpec.tok) = some (.n 0) ∧
    (List.range 23).all (fun i => (bsPs.getD i pdflt).t' == .n (16 * (i + 1))) ∧
    bsKeep.all (fun v => !tkIn bsToks v && !(coreProgram.temps fn_idx% «batch_sumcheck__L23»).contains v) ∧
    tokUsed (chainToks bsPs) bsBody ∧ (chainToks bsPs).all (tkIn bsToks) ∧
    tokAtomsOk (tkIn bsToks) [] [(.n 376, .n 368)] bsBody ∧
    stAccs (fun v => tkIn bsToks v) ((fn% «batch_sumcheck__L23»).params.filter fun v => tkIn bsToks v)
      bsBody = [] := by
  decide +kernel

theorem bsSp_t' (S0 : KeccakState) (σ : Val) {i : ℕ} (hi : i < 23) :
    bsSp S0 σ (bsPs.getD i pdflt).t' = bsSt S0 σ (i + 1) := by
  have h := beq_iff_eq.mp (List.all_eq_true.mp bs_kstatic.2.2.2.1 i (List.mem_range.mpr hi))
  rw [h, bsSp]
  have e : (V.n (16 * (i + 1))).idx = 16 * (i + 1) := rfl
  rw [e, ite_eq_right (by omega), Nat.mul_div_cancel_left _ (by norm_num)]

theorem bsSp_zero (S0 : KeccakState) (σ : Val) : bsSp S0 σ (.n 0) = S0 := rfl

/-- **The chain decorated by `bsSp`**, from permutation `j` on. -/
theorem bs_chainSp (S0 : KeccakState) (σ : Val) : ∀ n j, j + n = 23 →
    ChainSp (bsSp S0 σ) σ (bsSt S0 σ j) (bsPs.drop j)
  | 0, j, h => by rw [List.drop_eq_nil_of_le (by rw [bs_kstatic.2.1]; omega)]; trivial
  | n + 1, j, h => by
    have hl : j < bsPs.length := by rw [bs_kstatic.2.1]; omega
    rw [List.drop_eq_getElem_cons hl, ChainSp, ← List.getD_eq_getElem _ pdflt hl, ← bsSt_succ S0 σ hl,
      bsSp_t' S0 σ (by omega)]
    exact ⟨rfl, bs_chainSp S0 σ n (j + 1) (by omega)⟩

theorem chainData_congr {σ σ' : Val} : ∀ (S : KeccakState) (ps : List PermSpec),
    (∀ p ∈ ps, ∀ v ∈ p.c :: p.d :: p.msgs, σ' v = σ v) → ChainData σ S ps → ChainData σ' S ps
  | _, [], _, _ => trivial
  | S, p :: ps, h, ⟨hc, hd, hr⟩ => by
    have hp := h p List.mem_cons_self
    have ho := PermSpec.out_congr (fun v hv => hp v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))) S
    refine ⟨?_, ?_, ?_⟩
    · rw [hp _ List.mem_cons_self, ho]; exact hc
    · rw [hp _ (List.mem_cons_of_mem _ List.mem_cons_self), ho]; exact hd
    · rw [ho]; exact chainData_congr _ ps (fun q hq => h q (List.mem_cons_of_mem _ hq)) hr

/-! ## The node -/

theorem bs_not_free : fn_idx% «batch_sumcheck__L23» ∉ freeFns := by decide

/-- **The sumcheck's chains write their words**, re-chosen: on the rounds' words at `σ 1` and `bsRun`'s challenges
from `S0` at `σ 3`. -/
theorem bs_data {rd : Reader} {rounds : List (E × E)} (hl : rounds.length = 23) {claim : E} {S0 : KeccakState}
    {σ : Val} {es : List Memory.Ev} {vs : List V}
    (hm : ReadsAt rd (σ (.n 1)) (rounds.flatMap fun g ↦ [g.1, g.2]))
    (hp : ReadsAt rd (σ (.n 3)) (bsRun rounds claim ⟨S0, []⟩).1.1)
    (hw : walk σ (fn% «batch_sumcheck__L23»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ) :
    ChainsData (reoutVal bsU (bsNu S0) fn_idx% «batch_sumcheck__L23» σ) (fun _ => S0) bsL23Chains := by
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
    show (Main.bsP i).cells.map (fun q => (σ q.1, q.2.2)) = _
    have e : (Main.bsP i).cells.map (fun q => (σ q.1, q.2.2)) =
        ((Main.bsP i).cells.map (fun q => (q.1, q.2.2))).map (fun q => (σ q.1, q.2)) := by
      rw [List.map_map]; rfl
    rw [e, hci]
    simp only [List.map_cons, List.map_nil, ea, eb, loadHolds_eq la hra, loadHolds_eq lb hrb, dsObserve]
  exact chainsData_reoutVal bs_dataOk (fun _ _ => rfl) fun q hq hu => by
    rw [hc] at hq
    simp only [specWords, specWordsFrom, List.append_nil] at hq
    exact bs_pin σ bsPs rounds claim S0 (by rw [hlen, hl]) hpin q hq
      (by rw [bsU, ite_eq_left rfl] at hu; exact hu)

/-- **The sumcheck's node is `KNode`** on `bsSp S0` at its valuation, where its chains write their words. -/
theorem bs_knode {tk : FnId → V → Bool} (hK : AggKinds tk) {S0 : KeccakState} {σ : Val}
    (hd : ChainsData σ (fun _ => S0) bsL23Chains) :
    KNode coreProgram tk fn_idx% «batch_sumcheck__L23» σ (bsSp S0 σ) [] := by
  obtain ⟨-, -, hhead, -, hks, hused, htoks, -, -⟩ := bs_kstatic
  have htk : ∀ v, tk fn_idx% «batch_sumcheck__L23» v = tkIn bsToks v := hK.bs
  obtain ⟨hc, -, -, -⟩ := bs_shape
  refine knode_keep bs_not_free bsKeep (fun v hv => ?_) fun σ'' rdm rd' fn es'' vs'' hf hw'' hes'' hkd hnamed => ?_
  · have h := List.all_eq_true.mp hks v hv
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨by rw [htk]; simpa using h.1, by simpa using h.2⟩
  rw [find_bs, Option.some.injEq] at hf
  subst hf
  have hes0 := (walk_straight_eq bs_kstatic.1 (bs_body_eq ▸ hw'')).1
  have hmsg : ∀ p ∈ bsPs, ∀ v ∈ p.c :: p.d :: p.msgs, σ'' v = σ v := fun p hp v hv =>
    hkd v (List.mem_flatMap.mpr ⟨p, hp, hv⟩)
  have hd0 : ChainData σ S0 bsPs := by
    have h := hd 0 (by simp [hc])
    simpa [hc] using h
  have hd'' : ChainsData σ'' (fun _ => S0) bsL23Chains := by
    rw [hc]
    intro k hk
    match k, hk with
    | 0, _ => exact chainData_congr S0 bsPs hmsg hd0
  have hsp0 : (∀ p ∈ bsPs.head?, bsSp S0 σ p.tok = S0) ∧ ChainSp (bsSp S0 σ) σ'' S0 bsPs := by
    refine ⟨fun p hp => ?_, ?_⟩
    · have h1 : bsPs.head? = some p := hp
      rw [h1] at hhead
      have : p.tok = .n 0 := by simpa using hhead
      rw [this, bsSp_zero]
    · have h := bs_chainSp S0 σ 23 0 rfl
      rw [List.drop_zero] at h
      have e : ∀ (ps : List PermSpec) (S : KeccakState), (∀ p ∈ ps, p ∈ bsPs) →
          ChainSp (bsSp S0 σ) σ S ps →
          ChainSp (bsSp S0 σ) σ'' S ps := by
        intro ps
        induction ps with
        | nil => intro _ _ _; trivial
        | cons p ps ih =>
          intro S hps ⟨h1, h2⟩
          have ho := PermSpec.out_congr (fun v hv => hmsg p (hps p List.mem_cons_self) v
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))) S
          refine ⟨by rw [ho]; exact h1, ?_⟩
          rw [ho]
          exact ih _ (fun q hq => hps q (List.mem_cons_of_mem _ hq)) h2
      exact e bsPs S0 (fun _ h => h) (by rw [bsSt] at h; simpa using h)
  have hsp : ChainsSp (bsSp S0 σ) σ'' (fun _ => S0) bsL23Chains := by
    rw [hc]
    intro k hk
    match k, hk with
    | 0, _ => exact hsp0
  have hn : ∀ ps ∈ bsL23Chains, ∀ v ∈ chainToks ps, rd'.TokenOf (σ'' v) (bsSp S0 σ v) := by
    intro ps hps v hv
    rw [hc, List.mem_singleton] at hps
    subst hps
    exact hnamed v (by rw [htk]; exact List.all_eq_true.mp htoks v hv)
      (Or.inr (hes0 ▸ used_of_tokUsed hused hv σ''))
  exact batch_sumcheck_keccakExact hw'' hes'' (chainsOut_of hd'' (chainsTok_of_named hsp hn))

/-- **The re-chosen sumcheck decorated**: at a node whose chains write their words, decorated by `bsSp S0` from
its parameter's state `S0`, returning `bsEnd`; its accesses none. -/
theorem bs_kspec {tk : FnId → V → Bool} (hK : AggKinds tk) {S0 : KeccakState} {σ : Val} {bufs : List ℕ}
    {kids : List Tree} {rd : Reader} {args rets : List E}
    (hv : (Memory.Tree.node fn_idx% «batch_sumcheck__L23» σ bufs kids).Valid coreProgram rd args rets)
    (hd : ChainsData σ (fun _ => S0) bsL23Chains) :
    (Memory.Tree.node fn_idx% «batch_sumcheck__L23» σ bufs kids).accs coreProgram tk = [] ∧
    ∀ H : K → KeccakState, ∀ ins outs, ins 0 = S0 → outs 0 = bsEnd S0 σ →
      (Memory.Tree.node fn_idx% «batch_sumcheck__L23» σ bufs kids).KSpec coreProgram tk H
        (.node (bsSp S0 σ) [] []) ins outs := by
  obtain ⟨hs, -, -, -, -, -, -, hat, hst⟩ := bs_kstatic
  have htk : tk fn_idx% «batch_sumcheck__L23» = fun v => tkIn bsToks v := funext hK.bs
  obtain ⟨fn, hf, -, es, vs, hw, -, -, hk⟩ := hv
  rw [find_bs, Option.some.injEq] at hf
  subst hf
  obtain ⟨hes0, hvs0⟩ := walk_straight_eq hs (bs_body_eq ▸ hw)
  have hcalls : calls es = [] := by
    rw [hes0, (straight_parts σ _ hs).2.2.2, show bsBody.filterMap Stmt.callS = [] by decide +kernel]; rfl
  rw [hcalls] at hk
  obtain rfl : kids = [] := by cases kids with | nil => rfl | cons _ _ => exact hk.elim
  refine ⟨by rw [accs_straight find_bs bs_body_eq hs, htk, hst]; rfl, fun H ins outs hin hout => ?_⟩
  rw [Tree.KSpec]
  refine ⟨bs_knode hK hd, fn% «batch_sumcheck__L23», es, vs, find_bs, hw, fun i p hi ht => ?_, fun i p hi ht => ?_,
    fun x y he ht => ?_, fun x p off he ht => ?_, by rw [hcalls, Tree.KSpecKids]; trivial⟩
  · rw [bs_params] at hi
    rw [htk] at ht
    have hi5 : i < 5 := by
      have := (List.getElem?_eq_some_iff.mp hi).1; simpa using this
    have hp : p = .n i := by
      have := List.getElem?_eq_some_iff.mp hi
      obtain ⟨_, h⟩ := this; simp at h; exact h.symm
    subst hp
    interval_cases i
    · rw [bsSp_zero, hin]
    all_goals exact absurd ht (by decide)
  · rw [hvs0] at hi
    rw [htk] at ht
    match i, hi with
    | 0, hi =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      rw [hout]; rfl
    | 1, hi =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact absurd ht (by decide)
    | _ + 2, hi => simp at hi
  · rw [hes0] at he
    rw [htk] at ht
    have hm := tokCopy_of hat he ht
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    rfl
  · rw [hes0] at he
    rw [htk] at ht
    exact absurd (tokLoad_of hat he ht) List.not_mem_nil

end
end LeanVM.Guest.B1.Main
