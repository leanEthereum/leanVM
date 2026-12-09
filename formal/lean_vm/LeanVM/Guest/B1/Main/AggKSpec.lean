/-
  LeanVM.Guest.B1.Main.AggKSpec

  `aggregate_claims`, the owner of its absorbing table's token cells: its tree decorated by the batching's sponge
  states on its own token cells (`Tree.KSpecOn`), each cell stored once and read after.
-/

module

public import LeanVM.Guest.B1.Main.AggKSpecB
public import LeanVM.Guest.B1.Common.KSpecOn
public import LeanVM.Guest.B1.Common.TokOnce
import LeanVM.Guest.Memory.Straight
import LeanVM.Guest.Value.FieldBits
import LeanVM.KernelRfl
import Mathlib.Tactic.IntervalCases

/-!
# `aggregate_claims`, owner of its token cells

`aggregate_claims` stores the seed's token in row `0` of its absorbing table, each iteration of its loop reads row
`c`'s and stores row `c + 1`'s (`l0_kspec`), and it reads row `m`'s, its last: the tree's token accesses
(`Tree.accs`) are these, one store then one read at each row (`aggAccs_ok`, `aggAccs_at`). Its tree is decorated
(`Tree.KSpecOn`) on every heap holding, at row `c`, the batching's sponge state there (`aggHp`): the seed's state,
each child's absorbed, the sumcheck's parameter the sponge after the nonce (`aggN`), its returned token the chain's
last (`bsEnd`).

* `agg_owner`: a valid `aggregate_claims` tree of honest shape whose loop and sumcheck are decorated is
  `AggOwnerK`.
* `aggregate_claims_completeAtTBRKS`: `aggregate_claims_completeAtTBRK` with, besides, `AggOwnerK` on any token
  kinds of the family (`AggKinds`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.EndExec
open LeanVM.Guest.B1 (KeccakTokFn CompleteAtDTB CompleteAtDTBR Returns InL coverIn calleesIn calleesIn_sound)
open LeanVM.Guest.B1.Digest LeanVM.Node
open LeanVM.Guest.Budget (NodeHonest)

@[expose] public section

/-! ## The statements -/

/-- **An owner's token cells**: its tree decorated on heaps given at the addresses it accesses; at each address its
accesses a store, then reads, here exactly one store and one read. -/
def AggOwnerK (tk : FnId → V → Bool) (t : Tree) : Prop :=
  t.KSpecOn coreProgram tk (fun A => ∃ b, (b, A) ∈ t.accs coreProgram tk) ∧
    (∀ A, AccsOk [] (accsAt A (t.accs coreProgram tk))) ∧
    (∀ A, accsAt A (t.accs coreProgram tk) = [] ∨ accsAt A (t.accs coreProgram tk) = [(true, A), (false, A)]) ∧
    t.TokCover coreProgram tk

/-- **The absorbing loop's tree, decorated**: on the absorbing table at `g^b`, its accesses `l0Accs`, decorated on
every heap holding the batching's sponge state at each row. -/
def L0K (tk : FnId → V → Bool) (cs : List ChildClaims) (m : ℕ) (t : Tree) : Prop :=
  ∃ b, t.val (.n 2) = gen ^ b ∧ t.accs coreProgram tk = l0Accs b 0 m ∧
    ∀ H : K → KeccakState, (∀ c ≤ m, H (rowA b c) = (aggSc cs c).state) →
      ∃ d, ∀ ins outs, t.KSpec coreProgram tk H d ins outs

/-- **The sumcheck's tree, decorated**: no access; decorated from its parameter's state `S0`, returning
`bsEnd`. -/
def BsK (tk : FnId → V → Bool) (S0 : KeccakState) (t : Tree) : Prop :=
  t.accs coreProgram tk = [] ∧ ∀ H : K → KeccakState, ∃ d, ∀ ins outs, ins 0 = S0 →
    outs 0 = bsEnd S0 t.val →
    t.KSpec coreProgram tk H d ins outs

/-! ## Rows: a store, then a read -/

/-- The loop's stores, from iteration `c`. -/
theorem mem_l0Accs {b c n c' : ℕ} (h1 : c ≤ c') (h2 : c' < c + n) : (true, rowA b (c' + 1)) ∈ l0Accs b c n :=
  List.mem_flatMap.mpr ⟨c', List.mem_range'_1.mpr ⟨h1, h2⟩, by simp⟩

theorem l0Accs_succ (b c n : ℕ) :
    l0Accs b c (n + 1) = (false, rowA b c) :: (true, rowA b (c + 1)) :: l0Accs b (c + 1) n := by
  simp [l0Accs, List.range'_succ]

/-- **The rows' accesses agree**: from iteration `c`, rows up to `c` stored before, the loop's accesses and the last
row's read. -/
theorem accsOk_rows {b m : ℕ} (hm : m ≤ 16) : ∀ n c (L0 : List TokAcc), c + n = m →
    (∀ A, (true, A) ∈ L0 ↔ ∃ c' ≤ c, A = rowA b c') → AccsOk L0 (l0Accs b c n ++ [(false, rowA b m)])
  | 0, c, L0, h, hL => by
    subst h
    simp only [l0Accs, List.range'_zero, List.flatMap_nil, List.nil_append, AccsOk, Bool.false_eq_true,
      ↓reduceIte, Nat.add_zero, and_true]
    exact (hL _).mpr ⟨c, le_rfl, rfl⟩
  | n + 1, c, L0, h, hL => by
    rw [l0Accs_succ, List.cons_append, List.cons_append, AccsOk, AccsOk]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨(hL _).mpr ⟨c, le_rfl, rfl⟩, fun hm' => ?_, ?_⟩
    · rcases List.mem_append.mp hm' with hm' | hm'
      · obtain ⟨c', hc', he⟩ := (hL _).mp hm'
        have := rowA_inj (by omega) (by omega) he
        omega
      · simp at hm'
    · refine accsOk_rows hm n (c + 1) _ (by omega) fun A => ?_
      simp only [List.mem_append, hL, List.mem_singleton, Prod.mk.injEq, Bool.true_eq_false, false_and, or_false,
        true_and]
      constructor
      · rintro (⟨c', hc', rfl⟩ | rfl)
        · exact ⟨c', by omega, rfl⟩
        · exact ⟨c + 1, le_rfl, rfl⟩
      · rintro ⟨c', hc', rfl⟩
        rcases Nat.lt_or_ge c' (c + 1) with hl | hl
        · exact Or.inl ⟨c', by omega, rfl⟩
        · exact Or.inr (by rw [show c' = c + 1 by omega])

/-- `aggregate_claims`' token accesses: row `0`'s store, the loop's, row `m`'s read. -/
def aggAccs (b m : ℕ) : List TokAcc := (true, rowA b 0) :: (l0Accs b 0 m ++ [(false, rowA b m)])

theorem aggAccs_ok {b m : ℕ} (hm : m ≤ 16) : AccsOk [] (aggAccs b m) := by
  rw [aggAccs, AccsOk]
  simp only [↓reduceIte, List.not_mem_nil, not_false_eq_true, List.nil_append, true_and]
  refine accsOk_rows hm m 0 _ (by omega) fun A => ?_
  simp only [List.mem_singleton, Prod.mk.injEq, true_and, Nat.le_zero, exists_eq_left]

/-- The loop's accesses at row `j`: the store of iteration `j - 1`, the read of iteration `j`, those in range. -/
theorem l0_at {b j : ℕ} (hj : j ≤ 16) : ∀ n c, c + n ≤ 16 →
    accsAt (rowA b j) (l0Accs b c n) = (if c < j ∧ j ≤ c + n then [(true, rowA b j)] else []) ++
      (if c ≤ j ∧ j < c + n then [(false, rowA b j)] else [])
  | 0, c, _ => by
    rw [l0Accs, List.range'_zero, List.flatMap_nil, accsAt, List.filter_nil]
    split_ifs <;> first | rfl | omega
  | n + 1, c, h => by
    have ih := l0_at (b := b) hj n (c + 1) (by omega)
    have e1 : (rowA b c = rowA b j) ↔ c = j := ⟨rowA_inj (by omega) hj, fun h => h ▸ rfl⟩
    have e2 : (rowA b (c + 1) = rowA b j) ↔ c + 1 = j := ⟨rowA_inj (by omega) hj, fun h => h ▸ rfl⟩
    rw [l0Accs_succ]
    simp only [accsAt] at ih ⊢
    rw [List.filter_cons, List.filter_cons, ih]
    simp only [e1, e2, decide_eq_true_eq]
    by_cases h1 : c = j
    · subst h1; simp only [↓reduceIte]; split_ifs <;> simp_all
    · by_cases h2 : c + 1 = j
      · subst h2; simp only [h1, ↓reduceIte]; split_ifs <;> simp_all
      · simp only [h1, h2, ↓reduceIte]; split_ifs <;> simp_all <;> omega

/-- **`aggregate_claims`' accesses at an address**: none, or one store then one read. -/
theorem aggAccs_at {b m : ℕ} (hm : m ≤ 16) (A : K) :
    accsAt A (aggAccs b m) = [] ∨ accsAt A (aggAccs b m) = [(true, A), (false, A)] := by
  by_cases hA : ∃ j ≤ m, A = rowA b j
  · obtain ⟨j, hj, rfl⟩ := hA
    right
    have e0 : (rowA b 0 = rowA b j) ↔ 0 = j := ⟨rowA_inj (by omega) (by omega), fun h => h ▸ rfl⟩
    have em : (rowA b m = rowA b j) ↔ m = j := ⟨rowA_inj hm (by omega), fun h => h ▸ rfl⟩
    have hl := l0_at (b := b) (j := j) (by omega) m 0 (by omega)
    simp only [accsAt] at hl ⊢
    rw [aggAccs, List.filter_cons, List.filter_append, hl]
    simp only [e0, em, decide_eq_true_eq, List.filter_cons, List.filter_nil]
    split_ifs <;> simp_all <;> omega
  · left
    refine List.filter_eq_nil_iff.mpr fun a ha => ?_
    simp only [decide_eq_true_eq]
    rintro rfl
    apply hA
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨0, Nat.zero_le _, rfl⟩
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨c, hc, ha⟩ := List.mem_flatMap.mp ha
      have hc' := List.mem_range'_1.mp hc
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨c, by omega, rfl⟩
      · rw [List.mem_singleton] at ha; subst ha; exact ⟨c + 1, by omega, rfl⟩
    · rw [List.mem_singleton] at ha; subst ha; exact ⟨m, le_rfl, rfl⟩

theorem mem_aggAccs {b m c : ℕ} (hc : c ≤ m) : (true, rowA b c) ∈ aggAccs b m := by
  rcases c with _ | c
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ (mem_l0Accs (Nat.zero_le c) (by omega)))

/-! ## The heap -/

open Classical in
/-- **The batching's sponge states on the absorbing table at `g^b`**: row `c`'s, `c ≤ m`, the state after `c`
children. -/
noncomputable def aggHp (cs : List ChildClaims) (b m : ℕ) (A : K) : Option KeccakState :=
  if h : ∃ c, c ≤ m ∧ A = rowA b c then some (aggSc cs (Classical.choose h)).state else none

theorem aggHp_row {cs : List ChildClaims} {b m c : ℕ} (hm : m ≤ 16) (hc : c ≤ m) :
    aggHp cs b m (rowA b c) = some (aggSc cs c).state := by
  unfold aggHp
  split
  · rename_i h'
    have hs := Classical.choose_spec h'
    rw [← rowA_inj (by omega) (by omega) hs.2]
  · rename_i h'
    exact absurd ⟨c, hc, rfl⟩ h'

theorem aggHp_some {cs : List ChildClaims} {b m : ℕ} {A : K} (h : (aggHp cs b m A).isSome = true) :
    ∃ c ≤ m, A = rowA b c := by
  unfold aggHp at h
  split at h
  · rename_i h'
    obtain ⟨c, hc, he⟩ := h'
    exact ⟨c, hc, he⟩
  · simp at h

/-! ## Loops without tokens -/

/-- **A loop without tokens and `KECCAK`s**, its function calling only itself: every node of its valid tree
decorated by nothing. -/
theorem every_noTok {tk : FnId → V → Bool} {M : List ℕ} {i : ℕ} (hk : i + 1 ∉ keccakFns)
    (htk : ∀ v, tk (i + 1) v = false) (hM : coverIn M = true) (hiM : i ∈ M) (hc : calleesIn i [i] = true)
    (hlt : i < coreProgram.length) {rd : Reader} {t : Tree} {args rets : List E}
    (hv : t.Valid coreProgram rd args rets) (hn : t.name = i + 1) :
    t.Every fun f σ => (∀ v, tk f v = false) ∧ KNode coreProgram tk f σ (fun _ => zeroState) [] := by
  refine every_of_everyIn (S := InL [i]) (fun f hf fn hfn => ?_) t hv ⟨i, List.mem_singleton_self _, hlt, hn⟩
  obtain ⟨i', hi', -, rfl⟩ := hf
  rw [List.mem_singleton] at hi'
  subst hi'
  refine ⟨fun g hg => ?_, fun σ _ _ _ _ => ⟨htk, KNode.of_free hk⟩⟩
  rw [← coreProgram_getElem_id hlt, coreProgram_find_getElem hlt, Option.some.injEq] at hfn
  subst hfn
  exact calleesIn_sound hM hiM hc g (by rw [List.getElem?_eq_getElem hlt, Option.get!_some]; exact hg)

theorem agg_loops_static : idx% «aggregate_claims_loop1» + 1 ∉ keccakFns ∧
    idx% «aggregate_claims_loop2» + 1 ∉ keccakFns ∧
    calleesIn idx% «aggregate_claims_loop1» [idx% «aggregate_claims_loop1»] = true ∧
    calleesIn idx% «aggregate_claims_loop2» [idx% «aggregate_claims_loop2»] = true ∧
    idx% «aggregate_claims_loop1» < coreProgram.length ∧ idx% «aggregate_claims_loop2» < coreProgram.length := by
  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel, ?_, ?_⟩ <;>
    (rw [coreProgram_length]; decide)

/-- **A taken call of a loop without tokens decorated**, its tree making no access. -/
theorem loop_noTok {tk : FnId → V → Bool} {i : ℕ} (hk : i + 1 ∉ keccakFns) (htk : ∀ v, tk (i + 1) v = false)
    (hiM : i ∈ aggAvoidL) (hc : calleesIn i [i] = true) (hlt : i < coreProgram.length) {rd : Reader} {k : Tree}
    {σ : Val} {c : Call} (hcf : c.f = i + 1) (hn : k.name = c.f)
    (hkv : if c.taken = true then k.Valid coreProgram rd (c.args.map σ) (c.rets.map σ)
      else (∃ f σ', k = .phantom f σ') ∧ Phantom coreProgram k (c.args.map σ)) :
    k.accs coreProgram tk = [] ∧ ∀ H : K → KeccakState, ∀ ins outs,
      c.taken = true → k.KSpec coreProgram tk H (KDec.of k) ins outs := by
  by_cases ht : c.taken = true
  · rw [ite_eq_left ht] at hkv
    have he := every_noTok hk htk aggAvoid_ok.1 hiM hc hlt hkv (hn.trans hcf)
    exact ⟨accs_nil k (he.mono fun _ _ h => h.1), fun H ins outs _ => Tree.KSpec.of_none k hkv he⟩
  · rw [ite_eq_right ht] at hkv
    obtain ⟨⟨g, σk, rfl⟩, -⟩ := hkv
    exact ⟨accs_phantom, fun _ _ _ h => absurd h ht⟩

/-! ## The node -/

/-- An atom of a block, checked. -/
def atomIn (a : Atom) (pre : List Stmt) : Bool := pre.any fun s => match s with
  | .atom b => atomEqb b a
  | _ => false

theorem atomIn_sound {a : Atom} {pre : List Stmt} (h : atomIn a pre = true) : Stmt.atom a ∈ pre := by
  obtain ⟨s, hs, he⟩ := List.any_eq_true.mp h
  cases s with
  | atom b => rw [← atomEqb_sound he]; exact hs
  | _ => simp at he

/-- The values `aggregate_claims`' `KECCAK`s read besides its tokens: the last row's rate cells, its permutation's
words, the nonce, the nonce's permutation's words. -/
def aggKeep : List V := [pv 42, pv 43, pv 44, pv 45, pv 46, pv 47, pv 48, pv 49, pv 50, pv 51, pv 9, pv 10, pv 41]

/-- The atoms giving the absorbing table's last row's pointer, the loop's guard, and the nonce. -/
def aggRowAtoms : List Atom :=
  [.const (.n 33) (word 1 0), .add (.n 34) (.n 33) (.n 0), .mul (.n 36) (.n 0) (.n 0), .mul (.n 37) (.n 36) (.n 36),
    .mul (.n 38) (.n 37) (.n 37), .mul (.n 39) (.n 38) (.n 0), .mul (.n 40) (.n 32) (.n 39), .load (.n 55) (.n 6) 0,
    .copy (.n 56) (.n 55)]

theorem agg_kstatic :
    aggKeep.all (fun v => !tkIn acToks v && !(coreProgram.temps fn_idx% «aggregate_claims»).contains v) ∧
    tokUsed [.n 17, .n 41, .n 54, .n 60] aggP ∧
    tokAtomsOk (tkIn acToks) [(.n 17, .n 32, 0), (.n 41, .n 40, 0)] [] aggP ∧
    (fn% «aggregate_claims»).params.all (fun p => !tkIn acToks p) ∧
    stAccs (fun v => tkIn acToks v) ((fn% «aggregate_claims»).params.filter fun v => tkIn acToks v)
      aggP = [some (true, .n 32, 0), none, some (false, .n 40, 0), none, none, none] ∧
    aggRowAtoms.all (fun a => atomIn a aggP) := by
  decide +kernel

theorem agg_not_free : fn_idx% «aggregate_claims» ∉ freeFns := by decide

/-- **`aggregate_claims`' spec states**: the seed's, the last row's and its permutation's sponge states, the nonce's
`S0`, the sumcheck's returned `e`. -/
noncomputable def aggSp (cs : List ChildClaims) (S0 e : KeccakState) (v : V) : KeccakState :=
  if v = .n 17 then Batch.batchSeed else if v = .n 41 then (aggAbs cs).state else if v = .n 54 then (aggAbs cs).perm
  else if v = .n 60 then S0 else e

theorem pv11 : pv 11 = .n 60 := by decide

theorem pv33 : pv 33 = .n 141 := by decide

theorem aggSp_60 (cs : List ChildClaims) (S0 e : KeccakState) : aggSp cs S0 e (.n 60) = S0 := by
  simp [aggSp]

theorem aggSp_141 (cs : List ChildClaims) (S0 e : KeccakState) : aggSp cs S0 e (.n 141) = e := by
  simp [aggSp]

/-- **`aggregate_claims`' node is `KNode`** on `aggSp`, its valuation holding its permutations' words and the
honest nonce. -/
theorem agg_knode {tk : FnId → V → Bool} (hK : AggKinds tk) {m : ℕ} (hm : 0 < m) {cs : List ChildClaims}
    (hcl : cs.length = m)
    (hlen : ∀ c ∈ cs, c.freshClaim.bytecodePoint.length = 23 ∧ c.carriedClaim.bytecodePoint.length = 23)
    {n : E} {e : KeccakState} {σ : Val} (hQ : AggK cs σ) (hn : σ (pv 41) = n) :
    KNode coreProgram tk fn_idx% «aggregate_claims» σ (aggSp cs (aggN cs n) e) [] := by
  obtain ⟨hks, hused, -, -, -, -⟩ := agg_kstatic
  have htk : ∀ v, tk fn_idx% «aggregate_claims» v = tkIn acToks v := hK.agg
  refine knode_keep agg_not_free aggKeep (fun v hv => ?_) fun σ'' rdm rd' fn es'' vs'' hf hw'' hes'' hd hnamed => ?_
  · have h := List.all_eq_true.mp hks v hv
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨by rw [htk]; simpa using h.1, by simpa using h.2⟩
  rw [find_aggregate_claims, Option.some.injEq] at hf
  subst hf
  have hes0 := (walk_straight_eq aggP_straight (agg_shape ▸ hw'')).1
  have hQ'' : AggK cs σ'' := by
    have k : ∀ i, pv i ∈ aggKeep → σ'' (pv i) = σ (pv i) := fun i hi => hd _ hi
    unfold AggK at hQ ⊢
    rw [k 42 (by decide), k 43 (by decide), k 44 (by decide), k 45 (by decide), k 46 (by decide), k 47 (by decide),
      k 48 (by decide), k 49 (by decide), k 50 (by decide), k 51 (by decide), k 9 (by decide), k 10 (by decide),
      k 41 (by decide)]
    exact hQ
  have hn'' : σ'' (pv 41) = n := by rw [hd _ (by decide), hn]
  have hnm : ∀ v ∈ [V.n 17, .n 41, .n 54, .n 60], rd'.TokenOf (σ'' v) (aggSp cs (aggN cs n) e v) := fun v hv =>
    hnamed v (by
      rw [htk]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> decide) (Or.inr (hes0 ▸ used_of_tokUsed hused hv σ''))
  obtain ⟨hr, hc, hdd, hlam, hpow⟩ := hQ''
  refine aggregate_claims_keccakExact hw'' hes'' (aggAbs_rate hm hcl hlen).1 hr (hnm _ (by decide))
    (hnm _ (by decide)) (hnm _ (by decide)) ?_ hc hdd hlam hpow
  have := hnm (.n 60) (by decide)
  rw [← hn''] at this
  exact this

set_option linter.constructorNameAsVariable false in
/-- Every access of the absorbing table is at a row's token cell. -/
theorem aggAccs_rows {b m : ℕ} {a : TokAcc} (h : a ∈ aggAccs b m) : ∃ c ≤ m, a.2 = rowA b c := by
  simp only [aggAccs, l0Accs, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range'_1,
    List.not_mem_nil, or_false] at h
  rcases h with rfl | ⟨c, ⟨-, hc⟩, rfl | rfl⟩ | rfl
  · exact ⟨0, Nat.zero_le _, rfl⟩
  · exact ⟨c, by omega, rfl⟩
  · exact ⟨c + 1, by omega, rfl⟩
  · exact ⟨m, le_rfl, rfl⟩

/-- `aggregate_claims`' fourth `HeapBuf`, the absorbing table, at `32`. -/
theorem agg_alloc3 : (sAllocsSt aggP)[3]? = some (.n 32) := by decide +kernel

set_option linter.constructorNameAsVariable false in
/-- **A valid `aggregate_claims` tree of honest shape, its loop and sumcheck decorated, owns its token cells**: its
accesses `aggAccs`, decorated on the batching's sponge states (`aggHp`). -/
theorem agg_owner {tk : FnId → V → Bool} (hK : AggKinds tk) {m : ℕ} (hm1 : 1 ≤ m) (hm16 : m ≤ 16)
    {cs : List ChildClaims} (hcl : cs.length = m)
    (hlen : ∀ c ∈ cs, c.freshClaim.bytecodePoint.length = 23 ∧ c.carriedClaim.bytecodePoint.length = 23)
    {h : BatchingHints} {rd : Reader} {t : Tree} {args rets : List E} (hv : t.Valid coreProgram rd args rets)
    (ht : NodeHonest coreProgram fn_idx% «aggregate_claims» (AggQR m cs h rd)
      (fun σ ↦ calls (retEvs (fn% «aggregate_claims») σ)) (fun _ ↦ aggSizes m)
      (aggTsW (fun t => KeccakTokFn (l0Tok cs) t fn_idx% «aggregate_claims_loop0» ∧ L0K tk cs m t)
        (fun t => KeccakTokFn (bsTok (aggN cs h.lambdaGrindNonce)) t fn_idx% «batch_sumcheck__L23» ∧
          BsK tk (aggN cs h.lambdaGrindNonce) t)) t) :
    AggOwnerK tk t := by
  obtain ⟨σ, ks, rfl, ⟨hQ, hR⟩, hc, -, hT⟩ := ht
  obtain ⟨fn, hf, -, es, vs, hw, -, hes, hk⟩ := hv
  rw [find_aggregate_claims, Option.some.injEq] at hf
  subst hf
  have hc' := hc _ es vs find_aggregate_claims hw
  beta_reduce at hT hc'
  rw [← hc'] at hT
  obtain ⟨hes0, hvs0⟩ := walk_straight_eq aggP_straight (agg_shape ▸ hw)
  obtain ⟨-, -, hat, hpar, hst, hrow⟩ := agg_kstatic
  have hcalls := (straight_parts σ _ aggP_straight).2.2.2
  rw [aggP_calls] at hcalls
  simp only [List.map_cons, List.map_nil, mkCall] at hcalls
  rw [hes0, hcalls] at hk hT
  match ks, hk, hT with
  | [], hk, _ => exact hk.elim
  | [_], hk, _ => exact hk.2.2.elim
  | [_, _], hk, _ => exact hk.2.2.2.2.elim
  | [_, _, _], hk, _ => exact hk.2.2.2.2.2.2.elim
  | _ :: _ :: _ :: _ :: _ :: _, hk, _ => exact hk.2.2.2.2.2.2.2.2.elim
  | [k0, k1, k2, k3], hk, hT =>
  obtain ⟨hn0, hv0, hn1, hv1, hn2, hv2, hn3, hv3, -⟩ := hk
  obtain ⟨hT0, -, hT2, -, -⟩ := hT
  -- the path's atoms
  have hat' : ∀ a ∈ aggRowAtoms, a.Holds rd σ := fun a ha => by
    have hm : Ev.atom a ∈ es := hes0 ▸ atom_mem_slEvs (atomIn_sound (List.all_eq_true.mp hrow a ha))
    exact hes _ hm
  simp only [aggRowAtoms, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Atom.Holds] at hat'
  obtain ⟨e33, e34, e36, e37, e38, e39, e40, l55, e56⟩ := hat'
  have h0 : σ (.n 0) = gen ^ m := hQ.1
  have hne : σ (.n 34) ≠ 0 := by
    rw [e34, e33, h0, word_one, Ne, e_add_eq_zero_iff, eq_comm, gen_pow_eq_one_iff (by omega)]; omega
  have hnonce : σ (pv 41) = h.lambdaGrindNonce := by
    have h1 := hR 0 (by simp)
    show σ (.n 56) = _
    rw [e56]
    exact loadHolds_eq l55 h1
  -- the loop
  simp only [show (pv 6) = .n 34 from rfl, hne, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
    forall_const] at hv0 hT0
  obtain ⟨-, b, hb, ha0, hs0⟩ := hT0
  have h32 : σ (.n 32) = gen ^ b := by
    cases k0 with
    | phantom => exact hv0.elim
    | node f0 σ0 bufs0 kids0 =>
      obtain ⟨fn0, hf0, hp0, -⟩ := id hv0
      simp only [Tree.name] at hn0
      rw [hn0, find_aggregate_claims_loop0, Option.some.injEq] at hf0
      subst hf0
      rw [l0_params] at hp0
      simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
        List.cons_append, List.cons.injEq, and_true] at hp0
      obtain ⟨-, -, p2, -⟩ := hp0
      rw [← hb]
      exact p2.symm
  have hr0 : (σ (.n 32)).limb 0 * addressOfIndex 0 = rowA b 0 := by
    rw [h32, gen_pow_eq_ofK, Main.addr_ofK]; rfl
  have hrm : (σ (.n 40)).limb 0 * addressOfIndex 0 = rowA b m := by
    rw [e40, e39, e38, e37, e36, h32, h0,
      show gen ^ b * ((gen ^ m * gen ^ m * (gen ^ m * gen ^ m)) * (gen ^ m * gen ^ m * (gen ^ m * gen ^ m)) * gen ^ m) =
        gen ^ b * (gen ^ m) ^ 9 by ring, row_addr]
    rfl
  -- the other callees
  obtain ⟨hl1, hl1s⟩ := loop_noTok (tk := tk) agg_loops_static.1 hK.l1 (by decide) agg_loops_static.2.2.1
    agg_loops_static.2.2.2.2.1 (c := ⟨_, _, _, _⟩) rfl hn1 hv1
  obtain ⟨hl3, hl3s⟩ := loop_noTok (tk := tk) agg_loops_static.2.1 hK.l2 (by decide) agg_loops_static.2.2.2.1
    agg_loops_static.2.2.2.2.2 (c := ⟨_, _, _, _⟩) rfl hn3 hv3
  simp only [↓reduceIte] at hv2 hT2
  obtain ⟨-, hb2, hs2⟩ := hT2 trivial
  -- the accesses
  have htk : tk fn_idx% «aggregate_claims» = fun v => tkIn acToks v := funext hK.agg
  have hacc : (Memory.Tree.node fn_idx% «aggregate_claims» σ (aggSizes m) [k0, k1, k2, k3]).accs coreProgram tk =
      aggAccs b m := by
    rw [accs_straight find_aggregate_claims agg_shape aggP_straight, htk, hst]
    simp only [Tree.accsKids, expandAccs, ldAddr, hr0, hrm, ha0, hl1, hb2, hl3, List.append_nil, aggAccs]
  refine ⟨⟨aggHp cs b m, fun A hA => ?_, fun H hH => ?_⟩, fun A => ?_, fun A => ?_, ?_⟩
  · obtain ⟨c, hcm, rfl⟩ := aggHp_some hA
    exact ⟨true, by rw [hacc]; exact mem_aggAccs hcm⟩
  · have hrows : ∀ c ≤ m, H (rowA b c) = (aggSc cs c).state := fun c hcm => hH _ _ (aggHp_row hm16 hcm)
    obtain ⟨d0, hd0⟩ := hs0 H hrows
    obtain ⟨d2, hd2⟩ := hs2 H
    refine ⟨.node (aggSp cs (aggN cs h.lambdaGrindNonce) (bsEnd (aggN cs h.lambdaGrindNonce) k2.val)) []
      [d0, KDec.of k1, d2, KDec.of k3], fun ins outs => ?_⟩
    rw [Tree.KSpec]
    refine ⟨agg_knode hK (by omega) hcl hlen hQ.2.2.2 hnonce, fn% «aggregate_claims», es, vs, find_aggregate_claims,
      hw, fun i p hi ht => ?_, fun i p hi _ => ?_, fun x y he ht => ?_, fun x p off he ht => ?_, ?_⟩
    · have := List.all_eq_true.mp hpar p (List.mem_of_getElem? hi)
      rw [htk] at ht
      simp_all
    · rw [hvs0] at hi; simp at hi
    · rw [hes0] at he; rw [htk] at ht
      exact absurd (tokCopy_of hat he ht) List.not_mem_nil
    · rw [hes0] at he; rw [htk] at ht
      have hm := tokLoad_of hat he ht
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [hr0, hrows 0 (Nat.zero_le _), aggSc_zero]; rfl
      · rw [hrm, hrows m le_rfl, ← hcl, aggSc_length]; rfl
    · rw [hes0, hcalls]
      simp only [Tree.KSpecKids]
      refine ⟨fun _ => hd0 _ _, fun hc1 => hl1s H _ _ hc1, fun _ => hd2 _ _ ?_ ?_, fun hc3 => hl3s H _ _ hc3,
        trivial⟩
      · simp only [spAt, List.map_cons, List.getD_cons_zero]
        rw [pv11, aggSp_60]
      · simp only [spAt, List.map_cons, List.getD_cons_zero]
        rw [pv33, aggSp_141]
  · rw [hacc]
    have h := aggAccs_ok (b := b) hm16
    rw [accsOk_iff_at] at h
    simpa [accsAt] using h A
  · rw [hacc]
    exact aggAccs_at hm16 A
  · refine tokCover_node.mpr (Or.inl ⟨fun a ha => ?_, ?_, ?_⟩)
    · rw [hacc] at ha
      obtain ⟨c, hcm, hc⟩ := aggAccs_rows ha
      refine bufAddrs_node.mpr (Or.inl ⟨(.n 32, 9 * (m + 1)), ?_, 9 * c, by omega, ?_⟩)
      · rw [allocDsts_events_straight find_aggregate_claims agg_shape aggP_straight]
        exact mem_zip_of agg_alloc3 (by simp [aggSizes])
      · rw [hc, h32, gen_pow_eq_ofK, Main.addr_ofK]
        rfl
    · rw [hacc]
      exact aggAccs_ok hm16
    · rw [hacc]
      exact readsNodup_of_once (aggAccs_at hm16)

/-! ## Complete -/

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **`aggregate_claims_loop0`, complete as `agg_l25K`**, its tree decorated besides (`L0K`). -/
theorem agg_l25KS {tk : FnId → V → Bool} (hK : AggKinds tk) {m b0 : ℕ} (hm0 : 0 < m) (hm16 : m ≤ 16)
    {cs : List ChildClaims} (hcl : cs.length = m) {h : BatchingHints} {cpi cf cc dst : E} {tw : ℕ → E}
    {Lk : Layout} (hM : ∀ rd, MemL rd Lk → AggMem rd m b0 cpi cf cc dst cs h tw) {B : ℕ}
    (hB : ∀ rd (t : Tree), t.name = fn_idx% «aggregate_claims_loop0» → t.Valid coreProgram rd
      [1, gen ^ m, gen ^ axAbs m b0, cf, gen ^ axLf b0, cc, gen ^ axLc m b0, cpi] [] →
      t.BufsOk coreProgram → t.total fs ≤ B) :
    CompleteAtDTB fs cert 16 fn_idx% «aggregate_claims_loop0» Lk
      [1, gen ^ m, gen ^ axAbs m b0, cf, gen ^ axLf b0, cc, gen ^ axLc m b0, cpi] (Returns [])
      (fun t => KeccakTokFn (l0Tok cs) t fn_idx% «aggregate_claims_loop0» ∧ L0K tk cs m t) B := by
  refine (((completeAt_of_rel_pureBatF aggPure (by simp [aggPureSet])
    (fun rd hfr hm => agg_l25 hfr hm0 hcl (hM rd hm)) 16 hB).toDTB.toR).reout (U := l0U) (ν := l0Nu cs)
      (T' := fun _ t => KeccakTokFn (l0Tok cs) t fn_idx% «aggregate_claims_loop0» ∧ L0K tk cs m t) l0U_outOnly
      fun rd t rets hl hm hn hv _ => ?_).toDTB fun _ _ h => h
  have hmem := hM rd hm
  obtain ⟨-, -, -, hfl, hcl'⟩ := aggMem_kids hcl hmem
  have hlen : ∀ c ∈ cs, c.freshClaim.bytecodePoint.length = 23 ∧ c.carriedClaim.bytecodePoint.length = 23 := by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    exact ⟨hfl j (by omega), hcl' j (by omega)⟩
  have hv0 : t.Valid coreProgram rd [gen ^ 0, gen ^ m, gen ^ axAbs m b0, cf, gen ^ axLf b0, cc, gen ^ axLc m b0, cpi]
      rets := by rw [pow_zero]; exact hv
  obtain ⟨ha, hs⟩ := l0_kspec hK hcl hm16 hlen hl.free_eq hmem.rows hmem.kids (m - 1) 0 t (by omega) hn hv0
  refine ⟨l0_every hl.free_eq hcl (by omega) hlen hmem.rows (m - 1) 0 t (by omega) hn hv0, axAbs m b0, ?_,
    by rw [ha, show m - 1 + 1 = m by omega], fun H hH => hs H fun c' _ h2 => hH c' h2⟩
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs kids =>
    simp only [Tree.name] at hn
    subst hn
    obtain ⟨fn, hf, hp, -⟩ := hv
    rw [find_aggregate_claims_loop0, Option.some.injEq] at hf
    subst hf
    rw [l0_params] at hp
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, List.cons.injEq, and_true] at hp
    obtain ⟨-, -, p2, -⟩ := hp
    rw [reout_node']
    show reoutVal l0U (l0Nu cs) fn_idx% «aggregate_claims_loop0» σ (.n 2) = _
    rw [reoutVal_eq (by rw [l0U, ite_eq_left rfl]; decide), p2]

/-- **`batch_sumcheck__L23`, complete as `agg_bsK`**, its tree decorated besides (`BsK`). -/
theorem agg_bsKS {tk : FnId → V → Bool} (hK : AggKinds tk) {m b0 : ℕ} {cs : List ChildClaims}
    (hcl : cs.length = m) {h : BatchingHints} (hrl : h.sumcheckMessages.length = 23) {cpi cf cc dst tabs : E}
    {tw : ℕ → E} {Lk : Layout} (hM : ∀ rd, MemL rd Lk → AggMem rd m b0 cpi cf cc dst cs h tw) {B : ℕ}
    (hB : ∀ rd (t : Tree), t.name = fn_idx% «batch_sumcheck__L23» → t.Valid coreProgram rd
      [0, gen ^ b0 * gen, bcClaimAt cs h m, gen ^ axPt m b0, tabs] [0, (aggRun cs h).1.2] →
      t.BufsOk coreProgram → t.total fs ≤ B) :
    CompleteAtDTB fs cert 16 fn_idx% «batch_sumcheck__L23» Lk
      [0, gen ^ b0 * gen, bcClaimAt cs h m, gen ^ axPt m b0, tabs] (Returns [0, (aggRun cs h).1.2])
      (fun t => KeccakTokFn (bsTok (aggN cs h.lambdaGrindNonce)) t fn_idx% «batch_sumcheck__L23» ∧
        BsK tk (aggN cs h.lambdaGrindNonce) t) B := by
  refine (((completeAt_of_rel_pureBatF aggPure (by simp [aggPureSet])
    (fun rd hfr hm => agg_bs hfr hcl hrl (hM rd hm)) 16 hB).toDTB.toR).reout (U := bsU)
      (ν := bsNu (aggN cs h.lambdaGrindNonce))
      (T' := fun _ t => KeccakTokFn (bsTok (aggN cs h.lambdaGrindNonce)) t fn_idx% «batch_sumcheck__L23» ∧
        BsK tk (aggN cs h.lambdaGrindNonce) t)
      bsU_outOnly fun rd t rets hl hm hn hv _ => ?_).toDTB fun _ _ h => h
  have hmem := hM rd hm
  have hv' := valid_reout (ν := bsNu (aggN cs h.lambdaGrindNonce)) bsU_outOnly hl.free_eq t hv
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs kids => ?_
  simp only [Tree.name] at hn
  subst hn
  rw [reout_node'] at hv' ⊢
  have hk := everyKids_ne_of_avoid (f := fn_idx% «batch_sumcheck__L23») (L := []) (M := []) rfl rfl rfl find_bs
    (by rw [bs_callees]; exact fun _ h => absurd h List.not_mem_nil) hv'
  obtain ⟨fn', hf', -, es', vs', hw', -, hes', -⟩ := id hv'
  rw [find_bs, Option.some.injEq] at hf'
  subst hf'
  obtain ⟨fn, hf, hp, es, vs, hw, -, hes, -⟩ := hv
  rw [find_bs, Option.some.injEq] at hf
  subst hf
  rw [bs_params] at hp
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, List.cons.injEq, and_true] at hp
  obtain ⟨-, p1, -, p3, -⟩ := hp
  have hm1 : ReadsAt rd (σ (.n 1)) (h.sumcheckMessages.flatMap fun g ↦ [g.1, g.2]) := by
    rw [p1]; exact readsAt_tail hmem.msgs
  have hd := bs_data hrl (claim := Batch.batchedClaim cs (aggLam cs h.lambdaGrindNonce).1) hm1
    (by rw [p3]; exact hmem.pt) hw hes
  obtain ⟨ha, hs⟩ := bs_kspec hK hv' hd
  refine ⟨?_, ha, fun H => ⟨_, fun ins outs h1 h2 => hs H ins outs h1 h2⟩⟩
  unfold KeccakTokFn
  rw [Tree.every_node]
  refine ⟨fun _ => bs_node hrl (claim := Batch.batchedClaim cs (aggLam cs h.lambdaGrindNonce).1) hm1
    (by rw [p3]; exact hmem.pt) hw hes hw' hes', ?_⟩
  exact hk.mono fun _ _ hg he => absurd he hg

private theorem kidsT_monoK : ∀ {cs : List Call} {Ts Ts' : List (Tree → Prop)} {ks : List Tree},
    List.Forall₂ (fun T T' => ∀ t, T t → T' t) Ts Ts' → KidsT cs Ts ks → KidsT cs Ts' ks
  | _ :: _, _ :: _, _ :: _, _ :: _, .cons h hs, ⟨h1, h2⟩ => ⟨fun ht => h _ (h1 ht), kidsT_monoK hs h2⟩
  | [], _, _, _, _, _ => trivial
  | _ :: _, [], [], _, _, _ => trivial
  | _ :: _, _ :: _, _ :: _, [], _, _ => trivial

theorem aggTsW_length (A B : Tree → Prop) : (aggTsW A B).length = 4 := rfl

theorem aggTsW_mono {A B A' B' : Tree → Prop} (hA : ∀ t, A t → A' t) (hB : ∀ t, B t → B' t) :
    List.Forall₂ (fun T T' => ∀ t, T t → T' t) (aggTsW A B) (aggTsW A' B') :=
  .cons hA (.cons (fun _ h => h) (.cons hB (.cons (fun _ h => h) .nil)))

set_option linter.constructorNameAsVariable false in
/-- A node of honest shape whose loop and sumcheck satisfy more is one of `aggTsK`'s. -/
theorem nodeHonest_tsK {m : ℕ} {cs : List ChildClaims} {h : BatchingHints} {Q : Val → Prop} {T0 T2 : Tree → Prop}
    {t : Tree} (ht : NodeHonest coreProgram fn_idx% «aggregate_claims» Q
      (fun σ ↦ calls (retEvs (fn% «aggregate_claims») σ)) (fun _ ↦ aggSizes m)
      (aggTsW (fun t => KeccakTokFn (l0Tok cs) t fn_idx% «aggregate_claims_loop0» ∧ T0 t)
        (fun t => KeccakTokFn (bsTok (aggN cs h.lambdaGrindNonce)) t fn_idx% «batch_sumcheck__L23» ∧ T2 t)) t)
    (hq : ∀ σ, Q σ → AggQ m cs h σ) :
    NodeHonest coreProgram fn_idx% «aggregate_claims» (AggQ m cs h)
      (fun σ ↦ calls (retEvs (fn% «aggregate_claims») σ)) (fun _ ↦ aggSizes m) (aggTsK cs h) t := by
  obtain ⟨σ, ks, e, hQ, hc, hl, hk⟩ := ht
  refine ⟨σ, ks, e, hq σ hQ, hc, ?_, ?_⟩
  · have e1 := aggTsW_length (fun t => KeccakTokFn (l0Tok cs) t fn_idx% «aggregate_claims_loop0» ∧ T0 t)
      (fun t => KeccakTokFn (bsTok (aggN cs h.lambdaGrindNonce)) t fn_idx% «batch_sumcheck__L23» ∧ T2 t)
    have e2 := aggTsW_length (fun t => KeccakTokFn (l0Tok cs) t fn_idx% «aggregate_claims_loop0»)
      (fun t => KeccakTokFn (bsTok (aggN cs h.lambdaGrindNonce)) t fn_idx% «batch_sumcheck__L23»)
    exact hl.trans (e1.trans e2.symm).le
  · generalize (fun σ ↦ calls (retEvs (fn% «aggregate_claims») σ)) σ = cl at hk ⊢
    exact kidsT_monoK (aggTsW_mono (fun _ h => h.1) (fun _ h => h.1)) hk

/-- **Strengthening by a property of every valid tree on the memories holding the caller's words.** -/
theorem completeAtDTBR_and_memIn {k : ℕ} {f : FnId} {Lin : Layout} {args : List E} {Out : List E → Layout → Prop}
    {T Q : Reader → Tree → Prop} {B : ℕ} (h : CompleteAtDTBR fs cert k f Lin args Out T B)
    (hQ : ∀ rd, MemL rd Lin → ∀ (t : Tree) (rets : List E), t.Valid coreProgram rd args rets → T rd t →
      Q rd t) :
    CompleteAtDTBR fs cert k f Lin args Out (fun rd t => T rd t ∧ Q rd t) B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ⟨hn', hv, hrest⟩, hT⟩ := hr rd hl hm
    ⟨t, ⟨hn', hv, hrest⟩, hT, hQ rd (Main.memL_append.mp hm).2 t rets hv hT⟩⟩

/-- **`aggregate_claims_completeAtTBRK`, its tree, besides, owning its token cells** (`AggOwnerK`) for the family's
token kinds `tk` (`AggKinds`). -/
theorem aggregate_claims_completeAtTBRKS (fs : FnId → ℕ) (cert : FnId → V → ℕ) (SB SK : FnId → ℕ)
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
    {cpi cfresh ccarried tabs : E} {ds : ℕ} {Lin : Layout} (tw : ℕ → E)
    (hcw : ∀ rd, MemL rd Lin → ∀ c (hc : c < cs.length), ChildWordsAt rd cpi cfresh ccarried c cs[c])
    (htabs : ∀ rd, LowDef 16 rd → MemL rd Lin → WinTabs rd tabs)
    (htR : ∀ e < 2 ^ 11, ∃ i, (tabs * gen ^ e).limb 0 * addressOfIndex 0 = addressOfIndex i ∧ RegionL Lin i)
    (hdst : (ds, out.toWords) ∈ Lin) {tk : FnId → V → Bool} (hK : AggKinds tk) :
    CompleteAtDTBR fs cert 16 fn_idx% «aggregate_claims» Lin [gen ^ m, cpi, cfresh, ccarried, gen ^ ds, tabs]
      (Returns []) (fun rd t => (((aggHonest m cs h t ∧ t.pops coreProgram rd = Hints.batchPushes h) ∧
        t.Every (ExactAt coreProgram rd)) ∧ KeccakTokFn (l0Tok cs) t fn_idx% «aggregate_claims_loop0» ∧
          KeccakTokFn (bsTok (aggN cs h.lambdaGrindNonce)) t fn_idx% «batch_sumcheck__L23») ∧ AggOwnerK tk t)
      (aggB fs SB SK m) := by
  refine (completeAtDTBR_and_memIn (aggregate_claims_completeAtTBRW fs cert SB SK h26 h27 hm1 hm16 hcl hrl hb tw
    hcw htabs htR hdst
    (fun t => KeccakTokFn (l0Tok cs) t fn_idx% «aggregate_claims_loop0» ∧ L0K tk cs m t) (fun b0 Lk hM =>
      agg_l25KS hK (by omega) hm16 hcl hM fun rd t hn hv hb => by
        have := h25 rd t _ [] hn (loopPre_gen (by omega) (by omega) _) hv hb
        simp only [List.getD_cons_succ, List.getD_cons_zero] at this
        rwa [logG_gen_pow (by omega)] at this)
    (fun t => KeccakTokFn (bsTok (aggN cs h.lambdaGrindNonce)) t fn_idx% «batch_sumcheck__L23» ∧
      BsK tk (aggN cs h.lambdaGrindNonce) t)
    fun b0 Lk hM => agg_bsKS hK hcl hrl hM fun rd t hn hv hb => hbs rd t _ _ hn hv hb)
      fun rd hLin t rets hv hT => ?_).monoV le_rfl fun rd t rets hv hT =>
        ⟨⟨hT.1.1, aggTok_of (nodeHonest_tsK hT.1.2 fun _ hq => hq.1) hv⟩, hT.2⟩
  have hlen : ∀ c ∈ cs, c.freshClaim.bytecodePoint.length = 23 ∧ c.carriedClaim.bytecodePoint.length = 23 := by
      intro c hc
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      exact ⟨(hcw rd hLin j hj).1, (hcw rd hLin j hj).2.1⟩
  exact agg_owner hK hm1 hm16 hcl hlen hv hT.2

end
end LeanVM.Guest.B1.Main
