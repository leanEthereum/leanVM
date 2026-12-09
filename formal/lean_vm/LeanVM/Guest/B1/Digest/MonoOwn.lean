/-
  LeanVM.Guest.B1.Digest.MonoOwn

  `child_claim_list_mono`'s tree owns its chain buffer's token cells: its accesses are its buffer's cells, agree,
  read each cell at most once, and its spec decoration holds on every heap extending the sponge states its records
  hold.
-/

module

public import LeanVM.Guest.B1.Digest.MonoOwnNode
public import LeanVM.Guest.B1.Common.KSpecOn
public import LeanVM.Guest.Memory.RetokScope
import LeanVM.Guest.B1.Digest.MonoHonest
import LeanVM.Guest.B1.Digest.ClaimOwn
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.child_claim_list_mono
import LeanVM.Guest.B1.Da.AtBase
import Mathlib.Tactic.Ring

/-!
# The gap walk owns its records

* `mrecAccs_ok`, `mrecAccs_at`, `mrecAccs_reads`: a gap walk's record accesses agree, each cell stored once then read
  once, no cell read twice.
* `mclHp`: the records' token cells' sponge states; `hExt_mclHp`.
* `mono_placed`: a placed node's buffer is at its cursor.
* `mono_owner`: a valid placed `child_claim_list_mono` tree of honest shape on a child's claims, popping their gaps and
  returning their digest, owns its records (`Tree.TokOwn`), reads each cell once, has spec states on the cells it
  accesses (`Tree.KSpecOn`), and is covered (`Tree.TokCover`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.Budget (NodeHonest)

@[expose] public section

/-! ## The records' accesses -/

theorem mrecTok_inj {c0 i j : ℕ} (hi : monoRec * i + fsToken < 2 ^ 64 - 1) (hj : monoRec * j + fsToken < 2 ^ 64 - 1)
    (h : mrecTok c0 i = mrecTok c0 j) : i = j := by
  unfold mrecTok at h
  have h' : gen ^ (c0 + monoRec * i + fsToken) = gen ^ (c0 + monoRec * j + fsToken) := by
    rw [gen_pow_eq_ofK, gen_pow_eq_ofK, h]
  have h2 : gen ^ (monoRec * i + fsToken) = gen ^ (monoRec * j + fsToken) :=
    mul_left_cancel₀ (pow_ne_zero c0 gen_ne_zero) (by rw [← pow_add, ← pow_add, ← Nat.add_assoc, ← Nat.add_assoc]; exact h')
  have := gen_pow_inj hi hj h2
  simp only [monoRec] at this; omega

theorem mt_bound {F i : ℕ} (hF : monoRec * F + fsToken < 2 ^ 64 - 1) (h : i ≤ F) :
    monoRec * i + fsToken < 2 ^ 64 - 1 := by
  simp only [monoRec, fsToken] at hF ⊢; omega

theorem mrecAccs_eq {c0 F : ℕ} (hF : 0 < F) :
    mrecAccs c0 F = (true, mrecTok c0 1) :: mrecRun c0 1 (F - 1) ++ [(false, mrecTok c0 F)] := by
  simp [mrecAccs, Nat.pos_iff_ne_zero.mp hF]

/-- Reads then stores along records `j …`, the last read. -/
theorem mrecRun_ok {c0 F : ℕ} (hF : monoRec * F + fsToken < 2 ^ 64 - 1) :
    ∀ (m j : ℕ) (L0 : List TokAcc), j + m ≤ F → (true, mrecTok c0 j) ∈ L0 →
      (∀ i, j < i → i ≤ j + m → (true, mrecTok c0 i) ∉ L0) →
      AccsOk L0 (mrecRun c0 j m ++ [(false, mrecTok c0 (j + m))])
  | 0, j, L0, _, hj, _ => by simp [mrecRun, AccsOk, hj]
  | m + 1, j, L0, hjm, hj, hn => by
    have hinj : ∀ i i', i ≤ F → i' ≤ F → mrecTok c0 i = mrecTok c0 i' → i = i' := fun i i' h1 h2 h =>
      mrecTok_inj (mt_bound hF h1) (mt_bound hF h2) h
    rw [mrecRun_succ, List.cons_append, List.cons_append, AccsOk, AccsOk]
    simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceIte]
    refine ⟨hj, ?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, Bool.true_eq_false, false_and, or_false]
      exact hn (j + 1) (by omega) (by omega)
    · have := mrecRun_ok (c0 := c0) hF m (j + 1) (L0 ++ [(false, mrecTok c0 j)] ++ [(true, mrecTok c0 (j + 1))])
        (by omega) (by simp) (fun i h1 h2 => by
          simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, Bool.true_eq_false, false_and, or_false,
            true_and, not_or]
          exact ⟨hn i (by omega) (by omega), fun h => by have := hinj i (j + 1) (by omega) (by omega) h; omega⟩)
      rw [show j + 1 + m = j + (m + 1) by omega] at this
      exact this

/-- **A gap walk's record accesses agree.** -/
theorem mrecAccs_ok {c0 F : ℕ} (hF : monoRec * F + fsToken < 2 ^ 64 - 1) : AccsOk [] (mrecAccs c0 F) := by
  rcases Nat.eq_zero_or_pos F with rfl | hF0
  · simp [mrecAccs, AccsOk]
  rw [mrecAccs_eq hF0, List.cons_append, AccsOk]
  refine ⟨by simp, ?_⟩
  have := mrecRun_ok (c0 := c0) hF (F - 1) 1 [(true, mrecTok c0 1)] (by omega) (by simp) fun i h1 h2 => by
    simp only [List.mem_singleton, Prod.mk.injEq, true_and]
    intro h
    have := mrecTok_inj (c0 := c0) (i := i) (j := 1) (mt_bound hF (by omega)) (mt_bound hF (by omega)) h
    omega
  rw [show 1 + (F - 1) = F by omega] at this
  simpa using this

/-- The run's accesses at record `r`: the store of iteration `r - 1`, the read of iteration `r`, those in range. -/
theorem mrun_at {c0 F r : ℕ} (hF : monoRec * F + fsToken < 2 ^ 64 - 1) (hr : r ≤ F) :
    ∀ m j, j + m ≤ F → accsAt (mrecTok c0 r) (mrecRun c0 j m) =
      (if j < r ∧ r ≤ j + m then [(true, mrecTok c0 r)] else []) ++
        (if j ≤ r ∧ r < j + m then [(false, mrecTok c0 r)] else [])
  | 0, j, _ => by
    rw [mrecRun, List.range'_zero, List.flatMap_nil, accsAt, List.filter_nil]
    split_ifs <;> first | rfl | omega
  | m + 1, j, h => by
    have ih := mrun_at (c0 := c0) hF hr m (j + 1) (by omega)
    have e1 : (mrecTok c0 j = mrecTok c0 r) ↔ j = r :=
      ⟨mrecTok_inj (mt_bound hF (by omega)) (mt_bound hF hr), fun h => h ▸ rfl⟩
    have e2 : (mrecTok c0 (j + 1) = mrecTok c0 r) ↔ j + 1 = r :=
      ⟨mrecTok_inj (mt_bound hF (by omega)) (mt_bound hF hr), fun h => h ▸ rfl⟩
    rw [mrecRun_succ]
    simp only [accsAt] at ih ⊢
    rw [List.filter_cons, List.filter_cons, ih]
    simp only [e1, e2, decide_eq_true_eq]
    by_cases h1 : j = r
    · subst h1; simp only [↓reduceIte]; split_ifs <;> simp_all
    · by_cases h2 : j + 1 = r
      · subst h2; simp only [h1, ↓reduceIte]; split_ifs <;> simp_all
      · simp only [h1, h2, ↓reduceIte]; split_ifs <;> simp_all <;> omega

theorem mem_mrecAccs {c0 F : ℕ} {b : Bool} {a : K} (h : (b, a) ∈ mrecAccs c0 F) :
    ∃ r, 1 ≤ r ∧ r ≤ F ∧ a = mrecTok c0 r := by
  rcases Nat.eq_zero_or_pos F with rfl | hF0
  · simp [mrecAccs] at h
  rw [mrecAccs_eq hF0] at h
  rcases List.mem_cons.mp h with h | h
  · exact ⟨1, le_rfl, hF0, (Prod.mk.inj h).2⟩
  rcases List.mem_append.mp h with h | h
  · obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
    have hi' := List.mem_range'_1.mp hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨i, by omega, by omega, rfl⟩
    · exact ⟨i + 1, by omega, by omega, rfl⟩
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    exact ⟨F, hF0, le_rfl, h.2⟩

/-- **A gap walk's record accesses at an address**: none, or one store then one read. -/
theorem mrecAccs_at {c0 F : ℕ} (hF : monoRec * F + fsToken < 2 ^ 64 - 1) (A : K) :
    accsAt A (mrecAccs c0 F) = [] ∨ accsAt A (mrecAccs c0 F) = [(true, A), (false, A)] := by
  by_cases hA : ∃ r, 1 ≤ r ∧ r ≤ F ∧ A = mrecTok c0 r
  · obtain ⟨r, h1, h2, rfl⟩ := hA
    right
    have e0 : (mrecTok c0 1 = mrecTok c0 r) ↔ 1 = r :=
      ⟨mrecTok_inj (mt_bound hF (by omega)) (mt_bound hF h2), fun h => h ▸ rfl⟩
    have em : (mrecTok c0 F = mrecTok c0 r) ↔ F = r :=
      ⟨mrecTok_inj (mt_bound hF le_rfl) (mt_bound hF h2), fun h => h ▸ rfl⟩
    have hl := mrun_at (c0 := c0) hF h2 (F - 1) 1 (by omega)
    rw [mrecAccs_eq (by omega)]
    simp only [accsAt] at hl ⊢
    rw [List.cons_append, List.filter_cons, List.filter_append, hl]
    simp only [e0, em, decide_eq_true_eq, List.filter_cons, List.filter_nil]
    split_ifs <;> simp_all <;> omega
  · left
    refine List.filter_eq_nil_iff.mpr fun a ha => ?_
    simp only [decide_eq_true_eq]
    rintro rfl
    exact hA (mem_mrecAccs (b := a.1) ha)

theorem readAddrs_mrecRun (c0 j : ℕ) : ∀ m, readAddrs (mrecRun c0 j m) = (List.range' j m).map (mrecTok c0)
  | 0 => by simp [mrecRun, readAddrs]
  | m + 1 => by
    rw [mrecRun_succ, List.range'_succ, List.map_cons, ← readAddrs_mrecRun c0 (j + 1) m]
    simp [readAddrs]

/-- **A gap walk reads each record once.** -/
theorem mrecAccs_reads {c0 F : ℕ} (hF : monoRec * F + fsToken < 2 ^ 64 - 1) : (readAddrs (mrecAccs c0 F)).Nodup := by
  rcases Nat.eq_zero_or_pos F with rfl | hF0
  · simp [mrecAccs, readAddrs]
  have e : readAddrs (mrecAccs c0 F) = (List.range' 1 F).map (mrecTok c0) := by
    rw [mrecAccs_eq hF0, List.cons_append]
    have := readAddrs_mrecRun c0 1 (F - 1)
    simp only [readAddrs] at this ⊢
    simp only [List.filter_cons, Bool.true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.filter_append, List.map_append, this]
    rw [show F = (F - 1) + 1 by omega, List.range'_concat]
    simp [show 1 + (F - 1) = F - 1 + 1 by omega]
  rw [e]
  refine List.Nodup.map_on (fun i hi j hj h => ?_) List.nodup_range'
  exact mrecTok_inj (mt_bound hF (by have := List.mem_range'_1.mp hi; omega))
    (mt_bound hF (by have := List.mem_range'_1.mp hj; omega)) h

/-! ## The records' states -/

/-- The records' token cells' states: record `r`'s, `1 ≤ r ≤ F`, the sponge after its frames. -/
noncomputable def mclHp (cells : List E) (c0 a F : ℕ) (A : K) : Option KeccakState :=
  open Classical in
  if h : ∃ r, 1 ≤ r ∧ r ≤ F ∧ mrecTok c0 r = A then some (clSt cells (clCnt a (Classical.choose h))) else none

theorem hExt_mclHp {cells : List E} {c0 a F : ℕ} (hF : monoRec * F + fsToken < 2 ^ 64 - 1)
    {H : K → KeccakState} (hH : HExt (mclHp cells c0 a F) H) :
    ∀ r, 1 ≤ r → r ≤ F → H (mrecTok c0 r) = clSt cells (clCnt a r) := by
  intro r h1 h2
  have hex : ∃ r', 1 ≤ r' ∧ r' ≤ F ∧ mrecTok c0 r' = mrecTok c0 r := ⟨r, h1, h2, rfl⟩
  have hc := Classical.choose_spec hex
  have he : Classical.choose hex = r := mrecTok_inj (mt_bound hF hc.2.1) (mt_bound hF h2) hc.2.2
  apply hH
  simp only [mclHp, hex, ↓reduceDIte, he]

theorem mem_mrecAccs_store {c0 F r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ F) : (true, mrecTok c0 r) ∈ mrecAccs c0 F := by
  rw [mrecAccs_eq (by omega)]
  rcases Nat.eq_or_lt_of_le h1 with rfl | h1
  · exact List.mem_cons_self
  · refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨r - 1, ?_, ?_⟩))
    · rw [List.mem_range'_1]; omega
    · rw [show r - 1 + 1 = r by omega]; simp

theorem mclHp_support {cells : List E} {c0 a F : ℕ} {A : K} (h : (mclHp cells c0 a F A).isSome = true) :
    ∃ b, (b, A) ∈ mrecAccs c0 F := by
  unfold mclHp at h
  split at h
  · rename_i hex
    obtain ⟨r, h1, h2, rfl⟩ := hex
    exact ⟨true, mem_mrecAccs_store h1 h2⟩
  · simp at h

/-! ## The buffer -/

theorem mb_allocs : sAllocs mbSel0 = [mbCh] ∧ sAllocs mbSel1 = [mbCh] ∧ sAllocs mbSel2 = [mbCh] := by
  decide +kernel

/-- The run `σ` selects, flat, allocating the chain buffer. -/
theorem mb_selAllocs (σ : Val) :
    sAllocs (if σ mbC = 0 then (if σ mbC2 = 0 then mbSel0 else mbSel1) else mbSel2) = [mbCh] ∧
      (if σ mbC = 0 then (if σ mbC2 = 0 then mbSel0 else mbSel1) else mbSel2).all sFlat = true := by
  obtain ⟨a0, a1, a2⟩ := mb_allocs
  have f : ∀ (l : List Stmt) (d0 d1 : V), runOk l d0 d1 = true → l.all sFlat = true := fun l d0 d1 h => by
    simp only [runOk, Bool.and_eq_true, and_assoc] at h; exact h.1
  by_cases h1 : σ mbC = 0
  · by_cases h2 : σ mbC2 = 0
    · rw [ite_eq_left h1, ite_eq_left h2]; exact ⟨a0, f _ _ _ mbo_sel0.1⟩
    · rw [ite_eq_left h1, ite_eq_right h2]; exact ⟨a1, f _ _ _ mbo_sel1.1⟩
  · rw [ite_eq_right h1]; exact ⟨a2, f _ _ _ mbo_sel2.1⟩

/-- **A placed `child_claim_list_mono` node's buffer** is at its cursor. -/
theorem mono_placed {n : ℕ} {σ : Val} {ks : List Tree} {fs : FnId → ℕ} {cert : FnId → V → ℕ} {p : ℕ × ℕ}
    {vs : List V} (hw : walk σ (fn% «child_claim_list_mono»).body =
      .ret ((if σ mbC = 0 then (if σ mbC2 = 0 then mbSel0 else mbSel1) else mbSel2).flatMap (flEvs σ)) vs)
    (hpl : (Memory.Tree.node fn_idx% «child_claim_list_mono» σ (monoBufs n σ) ks).Placed coreProgram fs cert p) :
    σ mbCh = gen ^ p.2 := by
  obtain ⟨⟨hal, -⟩, -⟩ := placed_node.mp hpl
  rw [Memory.events_node (P := coreProgram) mb_find hw, allocDsts_flat (mb_selAllocs σ).2, (mb_selAllocs σ).1] at hal
  have h : σ mbCh = ofK (addressOfIndex p.2) := by simpa [monoBufs, bases] using hal
  rw [h, gen_pow_eq_ofK]

/-! ## The owner -/

/-- **A valid placed `child_claim_list_mono` tree of honest shape owns its records**: on a child's `n` claims
`cells` (`ChildMem`), popping their gaps (`ws`), returning their digest (`rets`), its accesses are its buffer's
cells, agree and read each cell once (`Tree.TokOwn`), each cell is stored then read once, it has spec states on
the cells it accesses (`Tree.KSpecOn`), and it is covered (`Tree.TokCover`). -/
theorem mono_owner {tk : FnId → V → Bool} (hK : MonoKinds tk) {n eP rg L : ℕ} {o : ℕ → ℕ} {cells : List E}
    {base : E} (hn0 : 0 < n) (hn : n < 2 ^ 23) {rd : Reader} (hl : cells.length = claimCells * n)
    (hmem : ChildMem rd rg eP L n o cells (fun _ => base)) (hinc : ∀ j < n, mStart o j ≤ o j) {rets : List E}
    (hd : rets = digestCells (keccak256 (cellsBytes cells))) {ws : List Pop} (hws : ws = gapPops o 0 n)
    {fs : FnId → ℕ} {cert : FnId → V → ℕ} (k : Tree) (q : ℕ × ℕ)
    (hv : k.Valid coreProgram rd [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n,
      gen ^ (n % claimGroup)] rets)
    (hH : monoHonest n k) (hp : k.pops coreProgram rd = ws) (hpl : k.Placed coreProgram fs cert q) :
    k.TokOwn coreProgram tk ∧
      (∀ A, accsAt A (k.accs coreProgram tk) = [] ∨ accsAt A (k.accs coreProgram tk) = [(true, A), (false, A)]) ∧
      k.KSpecOn coreProgram tk (fun A => ∃ b, (b, A) ∈ k.accs coreProgram tk) ∧ k.TokCover coreProgram tk := by
  obtain ⟨d0, d1, hdd⟩ : ∃ d0 d1, digestCells (keccak256 (cellsBytes cells)) = [d0, d1] := ⟨_, _, rfl⟩
  rw [hdd] at hd
  subst hd hws
  have hH0 := hH
  obtain ⟨σ, ks, rfl, hQ, -, -, -⟩ := hH
  have hr := hQ.2.2.1
  have hwk := mb_walk (Nat.mod_lt n (by decide : 0 < claimGroup)) hr
  have hc0 := mono_placed hwk hpl
  obtain ⟨hacc, hks⟩ := mono_own hK hn0 hn hl hmem hinc hdd.symm hv hH0 hp
    (fun σ' bufs ks' he => by cases he; exact hc0)
  have hF : monoRec * (bigsOf n + groupsOf n) + fsToken < 2 ^ 64 - 1 := by
    simp only [monoRec, fsToken, bigsOf, groupsOf]; omega
  rw [hacc]
  have hown : (Memory.Tree.node fn_idx% «child_claim_list_mono» σ (monoBufs n σ) ks).TokOwn coreProgram tk := by
    refine ⟨fun a ha => ?_, by rw [hacc]; exact mrecAccs_ok hF, by rw [hacc]; exact mrecAccs_reads hF⟩
    rw [hacc] at ha
    obtain ⟨r, h1, h2, he⟩ := mem_mrecAccs (b := a.1) (by simpa using ha)
    refine bufAddrs_node.mpr (Or.inl ⟨(mbCh, monoRec * frames n), ?_, monoRec * r + fsToken, ?_, ?_⟩)
    · rw [Memory.events_node (P := coreProgram) mb_find hwk, allocDsts_flat (mb_selAllocs σ).2, (mb_selAllocs σ).1]
      simp [monoBufs]
    · simp only [frames, monoRec, fsToken] at h2 ⊢; omega
    · rw [he, hc0, Da.limb0_gen_pow_mul, mrecTok, Nat.add_assoc]
  refine ⟨hown, mrecAccs_at hF, ⟨mclHp cells q.2 (bigsOf n) (bigsOf n + groupsOf n), fun A hA => ?_,
    fun H hH => hks H (hExt_mclHp hF hH)⟩, tokCover_node.mpr (Or.inl hown)⟩
  exact mclHp_support hA

end

end LeanVM.Guest.B1.Digest
