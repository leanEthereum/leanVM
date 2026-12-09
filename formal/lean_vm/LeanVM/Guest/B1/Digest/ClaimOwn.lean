/-
  LeanVM.Guest.B1.Digest.ClaimOwn

  `claim_list_digest`'s tree owns its chain buffer's token cells: its token accesses agree, and its spec decoration
  holds on every heap extending the sponge states its records hold.
-/

module

public import LeanVM.Guest.B1.Digest.ClaimOwnChNode
public import LeanVM.Guest.B1.Common.KSpecOn
public import LeanVM.Guest.B1.Common.KNodeKeep
public import LeanVM.Guest.Memory.RetokScope
import LeanVM.Guest.ValRef
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Data.ValNames.claim_list_digest
import LeanVM.Guest.Data.ValNames.claim_list_chain
import Mathlib.Tactic.Ring

/-!
# The claim list owns its records

* `recAccs_ok`: a chain's record accesses agree (each record stored once, then read).
* `clHp`: the records' token cells' sponge states; `hExt_clHp`: a heap extending it gives each record its state.
* `cl_own`: a valid `claim_list_digest` tree of honest shape, placed: its accesses agree (`AccsOk []`) and it has
  spec states on the cells it accesses (`Tree.KSpecOn`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.Budget (NodeHonest)

@[expose] public section

/-! ## Records' cells -/

theorem recTok_inj {c0 i j : ℕ} (hi : keccakState * i + fsToken < 2 ^ 64 - 1) (hj : keccakState * j + fsToken < 2 ^ 64 - 1)
    (h : recTok c0 i = recTok c0 j) : i = j := by
  unfold recTok at h
  have h' : gen ^ (c0 + keccakState * i + fsToken) = gen ^ (c0 + keccakState * j + fsToken) := by
    rw [gen_pow_eq_ofK, gen_pow_eq_ofK, h]
  have h2 : gen ^ (keccakState * i + fsToken) = gen ^ (keccakState * j + fsToken) :=
    mul_left_cancel₀ (pow_ne_zero c0 gen_ne_zero) (by rw [← pow_add, ← pow_add, ← Nat.add_assoc, ← Nat.add_assoc]; exact h')
  have := gen_pow_inj hi hj h2
  simp only [keccakState] at this; omega

theorem rt_bound {F i : ℕ} (hF : keccakState * F + fsToken < 2 ^ 64 - 1) (h : i ≤ F) :
    keccakState * i + fsToken < 2 ^ 64 - 1 := by
  simp only [keccakState, fsToken] at hF ⊢; omega

theorem recRun_succ (c0 j m : ℕ) :
    recRun c0 j (m + 1) = (false, recTok c0 j) :: (true, recTok c0 (j + 1)) :: recRun c0 (j + 1) m := by
  simp [recRun, List.range'_succ]

/-- Reads then stores along records `j …`, the last read. -/
theorem recRun_ok {c0 F : ℕ} (hF : keccakState * F + fsToken < 2 ^ 64 - 1) :
    ∀ (m j : ℕ) (L0 : List TokAcc), j + m ≤ F → (true, recTok c0 j) ∈ L0 →
      (∀ i, j < i → i ≤ j + m → (true, recTok c0 i) ∉ L0) →
      AccsOk L0 (recRun c0 j m ++ [(false, recTok c0 (j + m))])
  | 0, j, L0, _, hj, _ => by simp [recRun, AccsOk, hj]
  | m + 1, j, L0, hjm, hj, hn => by
    have hinj : ∀ i i', i ≤ F → i' ≤ F → recTok c0 i = recTok c0 i' → i = i' := fun i i' h1 h2 h =>
      recTok_inj (rt_bound hF h1) (rt_bound hF h2) h
    rw [recRun_succ, List.cons_append, List.cons_append, AccsOk, AccsOk]
    simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceIte]
    refine ⟨hj, ?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, Bool.true_eq_false, false_and, or_false]
      exact hn (j + 1) (by omega) (by omega)
    · have := recRun_ok (c0 := c0) hF m (j + 1) (L0 ++ [(false, recTok c0 j)] ++ [(true, recTok c0 (j + 1))]) (by omega)
        (by simp) (fun i h1 h2 => by
          simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, Bool.true_eq_false, false_and, or_false,
            true_and, not_or]
          exact ⟨hn i (by omega) (by omega), fun h => by have := hinj i (j + 1) (by omega) (by omega) h; omega⟩)
      rw [show j + 1 + m = j + (m + 1) by omega] at this
      exact this

/-- **A chain's record accesses agree.** -/
theorem recAccs_ok {c0 F : ℕ} (hF : keccakState * F + fsToken < 2 ^ 64 - 1) : AccsOk [] (recAccs c0 F) := by
  rcases Nat.eq_zero_or_pos F with rfl | hF0
  · simp [recAccs, AccsOk]
  rw [recAccs_eq hF0, List.cons_append, AccsOk]
  refine ⟨by simp, ?_⟩
  have := recRun_ok (c0 := c0) hF (F - 1) 1 [(true, recTok c0 1)] (by omega) (by simp) fun i h1 h2 => by
    simp only [List.mem_singleton, Prod.mk.injEq, true_and]
    intro h; have := recTok_inj (c0 := c0) (i := i) (j := 1) (rt_bound hF (by omega)) (rt_bound hF (by omega)) h; omega
  rw [show 1 + (F - 1) = F by omega] at this
  simpa using this

/-- Each record's store, then its read, record by record. -/
def recPairs (c0 F : ℕ) : List TokAcc :=
  (List.range' 1 F).flatMap fun i => [(true, recTok c0 i), (false, recTok c0 i)]

theorem recPairs_succ (c0 m : ℕ) :
    recPairs c0 (m + 1) = recPairs c0 m ++ [(true, recTok c0 (m + 1)), (false, recTok c0 (m + 1))] := by
  simp only [recPairs, List.range'_concat, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Nat.one_mul, Nat.add_comm 1 m]

theorem recAccs_head (c0 : ℕ) : ∀ m : ℕ, (true, recTok c0 1) :: (List.range' 1 m).flatMap
    (fun i => [(false, recTok c0 i), (true, recTok c0 (i + 1))]) = recPairs c0 m ++ [(true, recTok c0 (m + 1))]
  | 0 => by simp [recPairs]
  | m + 1 => by
    rw [List.range'_concat, List.flatMap_append, ← List.cons_append, recAccs_head c0 m, recPairs_succ]
    simp [Nat.add_comm 1 m]

/-- **A chain's record accesses, record by record**: each record stored then read. -/
theorem recAccs_pairs (c0 F : ℕ) : recAccs c0 F = recPairs c0 F := by
  rcases F with _ | m
  · simp [recAccs, recPairs]
  · rw [recAccs, ite_eq_right (by omega), Nat.add_sub_cancel, recAccs_head, recPairs_succ]
    simp

/-- At each cell, the records' accesses are none, or its store then its one read. -/
theorem recPairs_at {c0 F : ℕ} (hF : keccakState * F + fsToken < 2 ^ 64 - 1) (A : K) : ∀ m ≤ F,
    accsAt A (recPairs c0 m) = [] ∨
      (accsAt A (recPairs c0 m) = [(true, A), (false, A)] ∧ ∃ i, 1 ≤ i ∧ i ≤ m ∧ A = recTok c0 i)
  | 0, _ => by simp [recPairs, accsAt]
  | m + 1, hm => by
    rw [recPairs_succ, accsAt_append]
    by_cases hA : A = recTok c0 (m + 1)
    · have h0 : accsAt A (recPairs c0 m) = [] := by
        rcases recPairs_at hF A m (by omega) with h | ⟨-, i, hi1, him, hi⟩
        · exact h
        · have := recTok_inj (rt_bound hF (by omega : i ≤ F)) (rt_bound hF hm) (hi.symm.trans hA); omega
      refine Or.inr ⟨?_, m + 1, by omega, le_rfl, hA⟩
      rw [h0, hA]
      simp [accsAt]
    · have h1 : accsAt A [(true, recTok c0 (m + 1)), (false, recTok c0 (m + 1))] = [] := by
        simp only [accsAt, List.filter_cons, List.filter_nil]
        simp [Ne.symm hA]
      rw [h1, List.append_nil]
      rcases recPairs_at hF A m (by omega) with h | ⟨h, i, hi1, him, hi⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, i, hi1, by omega, hi⟩

/-- **Each record's cell is stored once and read once.** -/
theorem recAccs_once {c0 F : ℕ} (hF : keccakState * F + fsToken < 2 ^ 64 - 1) (A : K) :
    accsAt A (recAccs c0 F) = [] ∨ accsAt A (recAccs c0 F) = [(true, A), (false, A)] := by
  rw [recAccs_pairs]
  exact (recPairs_at hF A F le_rfl).imp id And.left

/-- The records' token cells' states: record `r`'s, `1 ≤ r ≤ F`, the sponge after its frames. -/
noncomputable def clHp (cells : List E) (c0 a F : ℕ) (A : K) : Option KeccakState :=
  open Classical in
  if h : ∃ r, 1 ≤ r ∧ r ≤ F ∧ recTok c0 r = A then some (clSt cells (clCnt a (Classical.choose h))) else none

theorem hExt_clHp {cells : List E} {c0 a F : ℕ} (hF : keccakState * F + fsToken < 2 ^ 64 - 1)
    {H : K → KeccakState} (hH : HExt (clHp cells c0 a F) H) :
    ∀ r, 1 ≤ r → r ≤ F → H (recTok c0 r) = clSt cells (clCnt a r) := by
  intro r h1 h2
  have hex : ∃ r', 1 ≤ r' ∧ r' ≤ F ∧ recTok c0 r' = recTok c0 r := ⟨r, h1, h2, rfl⟩
  have hc := Classical.choose_spec hex
  have he : Classical.choose hex = r := recTok_inj (rt_bound hF hc.2.1) (rt_bound hF h2) hc.2.2
  apply hH
  simp only [clHp, hex, ↓reduceDIte, he]

theorem mem_recAccs {c0 F r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ F) : (true, recTok c0 r) ∈ recAccs c0 F := by
  rw [recAccs_eq (by omega)]
  rcases Nat.eq_or_lt_of_le h1 with rfl | h1
  · exact List.mem_cons_self
  · refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨r - 1, ?_, ?_⟩))
    · rw [List.mem_range'_1]; omega
    · rw [show r - 1 + 1 = r by omega]; simp

theorem clHp_support {cells : List E} {c0 a F : ℕ} {A : K} (h : (clHp cells c0 a F A).isSome = true) :
    ∃ b, (b, A) ∈ recAccs c0 F := by
  unfold clHp at h
  split at h
  · rename_i hex
    obtain ⟨r, h1, h2, rfl⟩ := hex
    exact ⟨true, mem_recAccs h1 h2⟩
  · simp at h

/-! ## The list -/

theorem cd_not_free : fn_idx% «claim_list_digest» ∉ freeFns := by decide +kernel

/-- `claim_list_digest`'s count and returned words: data. -/
def cdKeep : List V :=
  [.n (val% «claim_list_digest» "n_g"), .n (val% «claim_list_digest» "s3#0"), .n (val% «claim_list_digest» "s3#0[1]")]

theorem cdKeep_temps : ∀ v ∈ cdKeep, v ∉ Stmt.tmpsList (fn% «claim_list_digest»).body := by decide +kernel

/-- The empty list's digest on `claim_list_digest`'s kept words. -/
def CdD : List E → Prop
  | [x, d0, d1] => x = 1 → [d0, d1] = digestCells (keccak256 [])
  | _ => False

/-- **`claim_list_digest` is `KNode`** with no states, its empty list's digest data. -/
theorem cd_knode {tk : FnId → V → Bool} (hK : ClKinds tk) {σ : Val} (hD : CdD (cdKeep.map σ)) :
    KNode coreProgram tk fn_idx% «claim_list_digest» σ (fun _ => zeroState) [] :=
  KNode.of_keep cd_not_free cdKeep (fun v hv => ⟨hK.1 v, by simp only [Program.temps, cd_find]; exact cdKeep_temps v hv⟩)
    CdD hD fun σ' _ _ fn es vs hf hw hes hd _ => by
      rw [cd_find] at hf
      cases hf
      have hw' := hw
      rw [cd_walk, Out.ret.injEq] at hw'
      obtain ⟨-, rfl⟩ := hw'
      exact claim_list_digest_keccakExact hw hes fun h1 => hd h1

theorem ch_allocs : sAllocs chSel0 = [chChain] ∧ sAllocs chSel1 = [chChain] ∧ sAllocs chSel2 = [chChain] := by
  decide +kernel

/-- **A placed `claim_list_chain` node's buffer** is at its cursor. -/
theorem ch_placed {n : ℕ} {σ : Val} {ks : List Tree} {fs : FnId → ℕ} {cert : FnId → V → ℕ} {p : ℕ × ℕ}
    (hpl : (Memory.Tree.node fn_idx% «claim_list_chain» σ (chBufs n σ) ks).Placed coreProgram fs cert p) :
    σ chChain = gen ^ p.2 := by
  obtain ⟨⟨hal, -⟩, -⟩ := placed_node.mp hpl
  obtain ⟨f0, f1, f2, -⟩ := ch_ownOk.2.2
  obtain ⟨a0, a1, a2⟩ := ch_allocs
  have he : (Memory.Tree.node fn_idx% «claim_list_chain» σ (chBufs n σ) ks).events coreProgram = _ :=
    events_node ch_find (ch_walk σ)
  rw [he] at hal
  have hs : sAllocs (if σ chC = 0 then (if σ chC2 = 0 then chSel0 else chSel1) else chSel2) = [chChain] ∧
      (if σ chC = 0 then (if σ chC2 = 0 then chSel0 else chSel1) else chSel2).all sFlat = true := by
    by_cases h1 : σ chC = 0
    · by_cases h2 : σ chC2 = 0
      · rw [ite_eq_left h1, ite_eq_left h2]; exact ⟨a0, f0⟩
      · rw [ite_eq_left h1, ite_eq_right h2]; exact ⟨a1, f1⟩
    · rw [ite_eq_right h1]; exact ⟨a2, f2⟩
  obtain ⟨hs, hf⟩ := hs
  rw [allocDsts_flat hf, hs] at hal
  simp only [chBufs, bases, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hal
  rw [hal, gen_pow_eq_ofK]

/-- An atoms-only function's node has no callees. -/
theorem kids_nil_of_atoms {f : FnId} {fn : Fn} {as : List Atom} {vs : List V} (hf : coreProgram.find? f = some fn)
    (ha : atomsRet fn.body = some (as, vs)) {rd : Reader} {σ : Val} {b : List ℕ} {ks : List Tree} {args rets : List E}
    (hv : (Memory.Tree.node f σ b ks).Valid coreProgram rd args rets) : ks = [] := by
  obtain ⟨fn', hf', -, es, vs', hw, -, -, hk⟩ := hv
  rw [hf, Option.some.injEq] at hf'
  subst hf'
  rw [atomsRet_eq ha, vp_walk_atoms] at hw
  simp only [walk, walk1, Out.seq, Out.pre, Out.ret.injEq] at hw
  obtain ⟨rfl, -⟩ := hw
  rw [List.append_nil, vp_calls_atoms] at hk
  cases ks with
  | nil => rfl
  | cons _ _ => exact hk.elim

/-! ## The chain owns its records -/

theorem readAddrs_recPairs (c0 : ℕ) : ∀ m, readAddrs (recPairs c0 m) = (List.range' 1 m).map (recTok c0)
  | 0 => by simp [recPairs, readAddrs]
  | m + 1 => by
    rw [recPairs_succ, List.range'_concat, List.map_append, ← readAddrs_recPairs c0 m]
    simp [readAddrs, List.filter_append, Nat.add_comm 1 m]

/-- **Each record's cell is read once.** -/
theorem recAccs_readsNodup {c0 F : ℕ} (hF : keccakState * F + fsToken < 2 ^ 64 - 1) :
    (readAddrs (recAccs c0 F)).Nodup := by
  rw [recAccs_pairs, readAddrs_recPairs]
  refine (List.nodup_range' ..).map_on fun i hi j hj h => ?_
  simp only [List.mem_range'] at hi hj
  exact recTok_inj (rt_bound hF (by omega : i ≤ F)) (rt_bound hF (by omega : j ≤ F)) h

/-- A node of a function without token values has no token load. -/
theorem noTokLoad_of {tkf : V → Bool} (h : ∀ v, tkf v = false) (e : Ev) : NoTokLoad tkf e := by
  cases e with
  | atom a => cases a <;> simp [NoTokLoad, h]
  | _ => simp [NoTokLoad]

/-- **A node without token values over covered callees is covered.** -/
theorem tokCover_noTok {tk : FnId → V → Bool} {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree}
    (htk : ∀ v, tk f v = false) (hk : ∀ k ∈ kids, k.TokCover coreProgram tk) :
    (Memory.Tree.node f σ bufs kids).TokCover coreProgram tk :=
  tokCover_node.mpr (Or.inr ⟨fun e _ => noTokLoad_of htk e, tokCoverKids_iff.mpr hk⟩)

/-- `claim_list_chain`'s one `HeapBuf` is its chain buffer. -/
theorem ch_allocDsts (σ : Val) (bufs : List ℕ) (ks : List Tree) :
    allocDsts ((Memory.Tree.node fn_idx% «claim_list_chain» σ bufs ks).events coreProgram) = [chChain] := by
  obtain ⟨f0, f1, f2, -⟩ := ch_ownOk.2.2
  obtain ⟨a0, a1, a2⟩ := ch_allocs
  have he : (Memory.Tree.node fn_idx% «claim_list_chain» σ bufs ks).events coreProgram = _ :=
    events_node ch_find (ch_walk σ)
  rw [he]
  by_cases h1 : σ chC = 0
  · by_cases h2 : σ chC2 = 0
    · rw [ite_eq_left h1, ite_eq_left h2, allocDsts_flat f0, a0]
    · rw [ite_eq_left h1, ite_eq_right h2, allocDsts_flat f1, a1]
  · rw [ite_eq_right h1, allocDsts_flat f2, a2]

/-- **A `claim_list_chain` node whose accesses are its records' owns them**: each in its chain buffer, agreeing,
each read once. -/
theorem chain_tokOwn {tk : FnId → V → Bool} {n c0 : ℕ} {σ : Val} {ks : List Tree}
    (hF : keccakState * (bigsOf n + groupsOf n) + fsToken < 2 ^ 64 - 1) (hσ : σ chChain = gen ^ c0)
    (hacc : (Memory.Tree.node fn_idx% «claim_list_chain» σ (chBufs n σ) ks).accs coreProgram tk =
      recAccs c0 (bigsOf n + groupsOf n)) :
    (Memory.Tree.node fn_idx% «claim_list_chain» σ (chBufs n σ) ks).TokOwn coreProgram tk := by
  refine ⟨fun a ha => ?_, hacc ▸ recAccs_ok hF, hacc ▸ recAccs_readsNodup hF⟩
  rw [hacc, recAccs_pairs] at ha
  obtain ⟨i, hi, ha⟩ := List.mem_flatMap.mp ha
  simp only [List.mem_range'] at hi
  have ha2 : a.2 = recTok c0 i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> rfl
  refine bufAddrs_node.mpr (Or.inl ⟨(chChain, keccakState * frames n), ?_, keccakState * i + fsToken, ?_, ?_⟩)
  · rw [ch_allocDsts]
    simp [chBufs, keccakState]
  · simp only [frames, keccakState, fsToken] at hi ⊢
    omega
  · rw [ha2, hσ, gen_pow_eq_ofK, addr_gpow, recTok, Nat.add_assoc]

/-- **A valid `claim_list_digest` tree of honest shape, placed, owns its records**: its token accesses agree, and
it has spec states on the cells it accesses; its chain owns its records (`TokCover`). -/
theorem cl_own {tk : FnId → V → Bool} (hK : ClKinds tk) {n eP : ℕ} (hn : n < 2 ^ 23) {rdm : Reader} {t : Tree}
    {cells : List E} (hl : cells.length = claimCells * n) (hrd : ReadsAt rdm (gen ^ eP) cells)
    (hv : t.Valid coreProgram rdm [gen ^ eP, gen ^ n] (digestCells (keccak256 (cellsBytes cells))))
    (hH : NodeHonest coreProgram fn_idx% «claim_list_digest» (clQ n) (clCalls n) (clBufs n) (clTs n) t)
    {fs : FnId → ℕ} {cert : FnId → V → ℕ} {p : ℕ × ℕ} (hpl : t.Placed coreProgram fs cert p) :
    AccsOk [] (t.accs coreProgram tk) ∧
      (∀ A, accsAt A (t.accs coreProgram tk) = [] ∨ accsAt A (t.accs coreProgram tk) = [(true, A), (false, A)]) ∧
      t.KSpecOn coreProgram tk (fun A => ∃ b, (b, A) ∈ t.accs coreProgram tk) ∧ t.TokCover coreProgram tk := by
  obtain ⟨σ, ks, rfl, hQ, hcs, -, hT⟩ := hH
  have hv0 := hv
  obtain ⟨fn', hf', hp0, es, vs, hw, hret, hes, hk⟩ := hv
  rw [cd_find] at hf'
  obtain rfl := Option.some.inj hf'
  rw [hcs _ es vs cd_find hw] at hk
  have hw' := hw
  rw [cd_walk] at hw'
  obtain ⟨rfl, rfl⟩ := Out.ret.inj hw'
  simp only [List.map_cons, List.map_nil] at hret
  have hD : CdD (cdKeep.map σ) := hQ.2.2
  have hkn := cd_knode hK hD
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp only [clCalls, ↓reduceIte] at hk
    obtain rfl : ks = [] := by
      cases ks with
      | nil => rfl
      | cons _ _ => exact hk.elim
    have hacc : (Memory.Tree.node fn_idx% «claim_list_digest» σ (clBufs 0 σ) []).accs coreProgram tk = [] := by
      rw [accs_noTok hv0 hK.1, Tree.accsKids]; rfl
    rw [hacc]
    exact ⟨trivial, fun A => Or.inl (by simp [accsAt]),
      ⟨fun _ => none, fun _ h => by simp at h, fun H _ => kspec_noTok hv0 hK.1 hkn (by simp)⟩,
      tokCover_noTok hK.1 fun k hk => by simp at hk⟩
  · obtain ⟨e0, e1, x0, x0', x1, x1'⟩ := cd_copies
    have hC : σ cdC ≠ 0 := by
      intro h
      rw [ite_eq_left h] at hes
      have hat := atoms_hold_of hes
      have := add_sound e1 hat
      rw [h, const_sound e0 hat, hQ.1] at this
      exact absurd ((one_add_ne rfl (by omega)).mp this.symm) (by omega)
    rw [ite_eq_right hC] at hes
    have h0 : σ (.n (val% «claim_list_digest» "entries_ptr")) = gen ^ eP := by
      rw [cd_params] at hp0
      exact (List.cons.inj hp0).1
    rw [clCalls, ite_eq_right (by omega)] at hk hT
    obtain ⟨k1, k2, rfl⟩ : ∃ k1 k2, ks = [k1, k2] := by
      have := B1.kidsValid_length hk
      simp only [List.length_cons, List.length_nil] at this
      match ks, this with
      | [k1, k2], _ => exact ⟨k1, k2, rfl⟩
    obtain ⟨hn1', hv1, hn2', hv2, -⟩ := hk
    have hv2' : k2.Valid coreProgram rdm (σ (.n (val% «claim_list_digest» "entries_ptr")) ::
        [σ (.n (val% «claim_list_digest» "n_g")), σ (.n (val% «claim_list_digest» "bigs")),
          σ (.n (val% «claim_list_digest» "groups")), σ (.n (val% «claim_list_digest» "rest"))])
        [σ (.n (val% «claim_list_digest» "d0")), σ (.n (val% «claim_list_digest» "d1"))] := hv2
    rw [h0, ← copy2 hes x0 x1, ← copy2 hes x0' x1', hret] at hv2'
    have hch : chHonest n k2 := hT.2.1 rfl
    -- the chain's buffer, by the placement
    obtain ⟨-, hpk⟩ := placed_node.mp hpl
    obtain ⟨q1, q2, hq⟩ : ∃ q1 q2, kidPos fs coreProgram.loop p fn_idx% «claim_list_digest» (clBufs n σ)
        ([k1, k2].map (Tree.sz fs coreProgram.loop)) = [q1, q2] :=
      List.length_eq_two.mp (by rw [length_kidPos_kids]; rfl)
    rw [hq] at hpk
    obtain ⟨-, hp2, -⟩ := hpk
    have hc0 : ∀ σ' bufs ks', k2 = .node fn_idx% «claim_list_chain» σ' bufs ks' → σ' chChain = gen ^ q2.2 := by
      intro σ' bufs ks' he
      obtain ⟨σc, ksc, hkc, -⟩ := hch
      rw [hkc] at he hp2
      cases he
      exact ch_placed hp2
    obtain ⟨hca, hck⟩ := chain_own hK hn0 hn hl hrd hv2' hch hc0
    -- `list_split`
    have hv1' : k1.Valid coreProgram rdm [σ (.n (val% «claim_list_digest» "n_g"))]
        [σ (.n (val% «claim_list_digest» "bigs")), σ (.n (val% «claim_list_digest» "groups")),
          σ (.n (val% «claim_list_digest» "rest"))] := hv1
    obtain ⟨hl1, hl2⟩ : k1.accs coreProgram tk = [] ∧ ∀ H : K → KeccakState, ∃ d, ∀ ins outs,
        k1.KSpec coreProgram tk H d ins outs := by
      cases k1 with
      | phantom => exact hv1'.elim
      | node g σ1 b1 ks1 =>
        obtain rfl : g = fn_idx% «list_split» := hn1'
        have hnil := kids_nil_of_atoms ls_find (atomsRet_of ls_ok.1) hv1'
        subst hnil
        refine ⟨by rw [accs_noTok hv1' hK.2.1, Tree.accsKids]; rfl, fun H =>
          kspec_noTok hv1' hK.2.1 (KNode.of_free tails_not_keccak.2.2) (by simp)⟩
    have hF : keccakState * (bigsOf n + groupsOf n) + fsToken < 2 ^ 64 - 1 := by
      simp only [keccakState, fsToken, bigsOf, groupsOf]; omega
    have hc1 : k1.TokCover coreProgram tk := by
      cases k1 with
      | phantom => rw [Tree.TokCover]; trivial
      | node g σ1 b1 ks1 =>
        obtain rfl : g = fn_idx% «list_split» := hn1'
        have hnil := kids_nil_of_atoms ls_find (atomsRet_of ls_ok.1) hv1'
        subst hnil
        exact tokCover_noTok hK.2.1 fun k hk => by simp at hk
    have hc2 : k2.TokCover coreProgram tk := by
      obtain ⟨σc, ksc, hkc, -⟩ := id hch
      subst hkc
      exact tokCover_node.mpr (Or.inl (chain_tokOwn hF (hc0 σc _ ksc rfl) hca))
    have hacc : (Memory.Tree.node fn_idx% «claim_list_digest» σ (clBufs n σ) [k1, k2]).accs coreProgram tk =
        recAccs q2.2 (bigsOf n + groupsOf n) := by
      rw [accs_noTok hv0 hK.1, Tree.accsKids, Tree.accsKids, Tree.accsKids, hl1, hca]
      simp
    rw [hacc]
    refine ⟨recAccs_ok hF, recAccs_once hF, ⟨clHp cells q2.2 (bigsOf n) (bigsOf n + groupsOf n), fun A hA => clHp_support hA,
      fun H hH => kspec_noTok hv0 hK.1 hkn fun k hk => ?_⟩, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact hl2 H
    · exact hck H (hExt_clHp hF hH)
    · refine tokCover_noTok hK.1 fun k hk => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with h | h <;> rw [h] <;> assumption

end

end LeanVM.Guest.B1.Digest
