/-
  LeanVM.Guest.B1.Tables.Vt.ZcRun

  `verify_tables`' table sumcheck from its target: the batching challenge's powers, the target
  from the three sides' totals, the first record, the rounds, the last record, the challenges'
  running products and the prefix equality weights.
-/

module

public import LeanVM.Guest.B1.Eq.EqPrefixRev
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
public import LeanVM.Guest.B1.Tables.Vt.Loop10
import LeanVM.Guest.B1.Sumcheck.Run
public import LeanVM.Guest.B1.Tables.Vt.Base
import LeanVM.Guest.B1.Tables.Vt.Fresh
import LeanVM.Guest.B1.Fs.Templates
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.B1.Bits.Grind
import LeanVM.Guest.B1.Common.MemSize
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# The table sumcheck's rounds as a run

* `l10_loop`: `verify_tables_loop0` from `1` below `g^n` gives every iteration's facts, `j < n`;
* `l10_chain`: from record `j` (capacity `cap`, cursor `cur`, claim `claim`), the remaining `k`
  rounds run `sumcheck claim 4 (replicate k none)` on the words at the cursor, to the last record,
  their challenges stored in `rk` from `j`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **`verify_tables_loop0` from `1` below `g^n`.** -/
theorem l10_loop {rd : Reader} {rounds tabs rkb cprod : E} {n : ℕ} (hn0 : 0 < n) (hn : n < 2 ^ 62)
    (h : coreProgram.Rel rd fn_idx% «verify_tables_loop0» [1, gen ^ n, rounds, tabs, rkb, cprod] []) :
    ∀ j < n, L10B rd rounds tabs rkb cprod (gen ^ j) := by
  rw [← pow_zero gen] at h
  obtain ⟨m, -, hN, hall⟩ := tb_loop_sound (B := L10B rd rounds tabs rkb cprod)
    (fun d x hx => l10_step d x hx) 0 h
  have hm : n ≤ m := by
    by_contra hc
    have := gen_pow_inj (by omega) (by omega) hN
    omega
  intro j hj
  exact hall j (by omega) (by omega)

/-- **The rounds as a run.** -/
theorem l10_chain {rd : Reader} {rounds tabs rkb cprod : E} {n : ℕ} (hn : n < 2 ^ 30)
    (hB : ∀ j < n, L10B rd rounds tabs rkb cprod (gen ^ j)) :
    ∀ k ≤ n, ∀ j, j + k = n → ∀ (cap : List E) (cur claim : E),
      CapAt rd (rounds * gen ^ (7 * j)) 0 1 cap →
      LoadHolds rd (rounds * gen ^ (7 * j)) 5 cur → LoadHolds rd (rounds * gen ^ (7 * j)) 6 claim →
      ∃ (xs pts : List E) (claimN : E) (capN : List E),
        RunsTo (sumcheck claim 4 (List.replicate k none)) ⟨cap, []⟩ xs (pts, claimN) ⟨capN, []⟩ ∧
        ReadsAt rd cur xs ∧ xs.length = 3 * k ∧ pts.length = k ∧
        CapAt rd (rounds * gen ^ (7 * n)) 0 1 capN ∧
        LoadHolds rd (rounds * gen ^ (7 * n)) 5 (cur * gen ^ (3 * k)) ∧
        LoadHolds rd (rounds * gen ^ (7 * n)) 6 claimN ∧
        ∀ i < k, LoadHolds rd rkb (j + i) (pts.getD i 0) := by
  intro k
  induction k with
  | zero =>
    intro _ j hj cap cur claim hc hcur hcl
    simp only [Nat.add_zero] at hj
    subst hj
    exact ⟨[], [], claim, cap, runsTo_sumcheck_nil _ _ _, readsAt_nil _ _, rfl, rfl, hc,
      by simpa using hcur, hcl, fun i hi => absurd hi (by omega)⟩
  | succ k ih =>
    intro hk j hj cap cur claim hc hcur hcl
    obtain ⟨cur', claim', ncur, nclaim, rk, lcur, lcl, hrel, lnc, lncl, lch, -⟩ :=
      hB j (by omega)
    rw [← pow_mul, mul_comm j 7] at lcur lcl hrel lnc lncl
    obtain rfl := loadHolds_unique lcur hcur
    obtain rfl := loadHolds_unique lcl hcl
    have hm := hrel
    simp only [MeaningSumcheckRound4] at hm
    obtain ⟨cap', c0, c2, c3, hc', hrd, hcap1, hrets⟩ := hm
    obtain rfl := capAt_eq hc' hc
    simp only [List.cons.injEq, and_true] at hrets
    obtain ⟨rfl, rfl, rfl⟩ := hrets
    -- the next record
    have hrec : rounds * gen ^ (7 * j) * gen ^ 7 = rounds * gen ^ (7 * (j + 1)) := by ring
    rw [hrec] at hcap1
    have lnc' : LoadHolds rd (rounds * gen ^ (7 * (j + 1))) 5 (cur' * gen ^ 3) := by
      rw [← hrec, loadHolds_mul_gen_pow]; exact lnc
    have lncl' : LoadHolds rd (rounds * gen ^ (7 * (j + 1))) 6
        (polyEval [c0, claim' + sumE [c2, c3], c2, c3]
          ((⟨cap', []⟩ : Fs).absorbAll [c0, c2, c3] dsObserve).squeeze.1) := by
      rw [← hrec, loadHolds_mul_gen_pow]; exact lncl
    obtain ⟨xs, pts, claimN, capN, hrun, hxs, hxl, hpl, hcN, hcurN, hclN, hchi⟩ :=
      ih (by omega) (j + 1) (by omega) _ _ _ hcap1 lnc' lncl'
    have hround := sumcheck_round4_run cap' c0 c2 c3 claim'
    refine ⟨[c0, c2, c3] ++ xs, ((⟨cap', []⟩ : Fs).absorbAll [c0, c2, c3] dsObserve).squeeze.1 :: pts,
      claimN, capN, ?_, ?_, by simp [hxl]; ring,
      by simp [hpl], hcN, ?_, hclN, fun i hi => ?_⟩
    · have hr := runsTo_sumcheck_cons (runsTo_roundPolyNone ⟨cap', []⟩ claim' c0 [c2, c3] 4 rfl (by decide))
        (hrun.of_eq rfl rfl rfl rfl)
      rw [List.replicate_succ]
      exact hr.of_eq rfl rfl rfl rfl
    · intro i hi
      rcases Nat.lt_or_ge i 3 with h3 | h3
      · rw [List.getElem_append_left (by simpa using h3)]
        exact hrd i (by simpa using h3)
      · rw [List.getElem_append_right (by simpa using h3)]
        have := hxs (i - 3) (by simp at hi; omega)
        rw [loadHolds_mul_gen_pow] at this
        simp only [List.length_cons, List.length_nil] at this ⊢
        rwa [show 3 + (i - 3) = i by omega] at this
    · rw [show cur' * gen ^ (3 * (k + 1)) = cur' * gen ^ 3 * gen ^ (3 * k) by ring]
      exact hcurN
    · rcases i with _ | i
      · simp only [List.getD_cons_zero, Nat.add_zero]
        rw [loadHolds_mul_gen_pow, Nat.add_zero] at lch
        exact lch
      · simp only [List.getD_cons_succ]
        rw [show j + (i + 1) = j + 1 + i by ring]
        exact hchi i (by omega)

end
end LeanVM.Guest.B1.Tables

/-!
# The table sumcheck

`vt_xi`: `ξ = zc_xi` is drawn after a grind of `XI_GRIND_BITS = 2` bits, the bytecode's value
waiting (`vtXiFs`): the nonce is the word after the bytecode's value, its permutation draws `ξ`,
and `vt_xi_gc` is its `grind_check`. `vt_zc_run`: with the sides' totals `T_s`, the target
`ξ¹⁵·T_0 + ξ¹⁶·T_1 + ξ¹⁷·T_2` runs `n` plain rounds from the sponge after `ξ`, reading `3n` words
after the nonce; the
last record holds the sponge, the cursor and the final claim; the challenges are in `chi` from
its top; `cprod[g^j]` is the product of the first `j`; `peq` holds the prefix equality weights of
`chi` against `1 + ζ`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The sponge `ξ` is squeezed from: the bytecode sumcheck's last capacity, its value waiting. -/
def vtXiFs (σ : Val) : Fs :=
  (⟨(List.range 5).map fun k ↦ σ (.n ((val% «verify_tables» "bfs0@3") + k)), []⟩ : Fs).absorb (σ (.n (val% «verify_tables» "x@8"))) dsObserve

/-- The grind's nonce: the word after the bytecode's value. -/
abbrev vtXiNonce : ℕ := (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.e.s0.e.s0#0")

/-- **The batching challenge `ξ`**, after a grind of `XI_GRIND_BITS = 2` bits with the bytecode's
value waiting: the nonce is the word after the bytecode's value, its permutation draws `ξ` and
leaves the capacity after it, and the grind passes when its `grind_check` does on the
permutation's cell `1` (`vt_xi_gc`). -/
theorem vt_xi {rd : Reader} {σ : Val} (h : VtH rd σ)
    (hgc : ((σ (.n ((val% «verify_tables» "nxt[0]@3") + 1))).limb 0).lane.toNat % 2 ^ 2 = 0) :
    LoadHolds rd (σ (.n (val% «verify_tables» "cursor@4"))) 1 (σ (.n vtXiNonce)) ∧
      (vtXiFs σ).GrindOk 2 (σ (.n vtXiNonce)) ∧
      σ (.n (val% «verify_tables» "nxt[0]@3")) = ((vtXiFs σ).grindSqueeze 2 (σ (.n vtXiNonce))).1 ∧
      ((vtXiFs σ).grindSqueeze 2 (σ (.n vtXiNonce))).2 =
        ⟨(List.range 5).map fun k ↦ σ (.n ((val% «verify_tables» "nxt[8]@3") + k)), []⟩ := by
  have c0 := h.atomAt 1641 (.copy (.n (val% «verify_tables» "sp[0]@2")) (.n (val% «verify_tables» "bfs0@3"))) (by decide +kernel)
  have c1 := h.atomAt 1642 (.copy (.n (val% «verify_tables» "sp[1]@2")) (.n (val% «verify_tables» "bfs1@3"))) (by decide +kernel)
  have c2 := h.atomAt 1643 (.copy (.n (val% «verify_tables» "sp[2]@2")) (.n (val% «verify_tables» "bfs2@3"))) (by decide +kernel)
  have c3 := h.atomAt 1644 (.copy (.n (val% «verify_tables» "sp[3]@2")) (.n (val% «verify_tables» "bfs3@3"))) (by decide +kernel)
  have c4 := h.atomAt 1645 (.copy (.n (val% «verify_tables» "sp[4]@2")) (.n (val% «verify_tables» "bfs4@3"))) (by decide +kernel)
  have c6 := h.atomAt 1647 (.copy (.n (val% «verify_tables» "rate[0]@3")) (.n (val% «verify_tables» "x@8"))) (by decide +kernel)
  have d7 := h.atomAt 1648 (.const (.n (val% «verify_tables» "rate[1]@3")) (word 0 1)) (by decide +kernel)
  have ln := h.atomAt 2321 (.load (.n vtXiNonce) (.n (val% «verify_tables» "cursor@4")) 1) (by decide +kernel)
  have cn := h.atomAt 2322 (.copy (.n (val% «verify_tables» "rate[2]@3")) (.n vtXiNonce)) (by decide +kernel)
  have dn := h.atomAt 2323 (.const (.n (val% «verify_tables» "rate[3]@3")) (word 0 4)) (by decide +kernel)
  have z4 := h.atomAt 2325 (.const (.n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s3.t.s0#0[1]")) (word 0 0)) (by decide +kernel)
  have z5 := h.atomAt 2326 (.const (.n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s3.t.s0#0[2]")) (word 0 0)) (by decide +kernel)
  have z6 := h.atomAt 2327 (.const (.n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s3.t.s0#0[3]")) (word 0 0)) (by decide +kernel)
  have z7 := h.atomAt 2328 (.const (.n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s3.t.s0#0[4]")) (word 0 0)) (by decide +kernel)
  have k := h.atomAt 2329 (.keccak [.n (val% «verify_tables» "rate[0]@3"), .n (val% «verify_tables» "rate[1]@3"), .n (val% «verify_tables» "rate[2]@3"), .n (val% «verify_tables» "rate[3]@3"), .n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s3.t.s0#0[1]"), .n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s3.t.s0#0[2]"), .n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s3.t.s0#0[3]"), .n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s3.t.s0#0[4]"), .n (val% «verify_tables» "sp[0]@2"), .n (val% «verify_tables» "sp[1]@2"), .n (val% «verify_tables» "sp[2]@2"), .n (val% «verify_tables» "sp[3]@2"), .n (val% «verify_tables» "sp[4]@2")]
    (vtOuts (val% «verify_tables» "nxt[0]@3")) false false) (by decide +kernel)
  simp only [Atom.Holds, word_zero] at c0 c1 c2 c3 c4 c6 d7 cn dn z4 z5 z6 z7
  obtain ⟨hP, hC⟩ := vt_keccak k
  have hs : (vtXiFs σ).absorb (σ (.n vtXiNonce)) dsPowNonce =
      ⟨(List.range 5).map fun k ↦ σ (.n ((val% «verify_tables» "bfs0@3") + k)),
        [(σ (.n (val% «verify_tables» "x@8")), dsObserve), (σ (.n vtXiNonce), dsPowNonce)]⟩ := by
    simp [vtXiFs, Fs.absorb, rateScalars]
  have hN : (vtXiFs σ).nonceState (σ (.n vtXiNonce)) =
      permOf (([.n (val% «verify_tables» "rate[0]@3"), .n (val% «verify_tables» "rate[1]@3"), .n (val% «verify_tables» "rate[2]@3"), .n (val% «verify_tables» "rate[3]@3"), .n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s3.t.s0#0[1]"), .n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s3.t.s0#0[2]"), .n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s3.t.s0#0[3]"), .n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s3.t.s0#0[4]"), .n (val% «verify_tables» "sp[0]@2"), .n (val% «verify_tables» "sp[1]@2"), .n (val% «verify_tables» "sp[2]@2"), .n (val% «verify_tables» "sp[3]@2"), .n (val% «verify_tables» "sp[4]@2")] : List V).map σ) := by
    rw [Fs.nonceState, hs, perm_eq_cells _ (by simp)]
    simp only [List.map_cons, List.map_nil, pendCells, List.flatMap_cons, List.flatMap_nil,
      List.length_cons, List.length_nil, List.cons_append, List.nil_append, List.append_nil,
      List.range_succ, List.range_zero, scalarCells_eq, c0, c1, c2, c3, c4, c6, d7, cn, dn, z4, z5,
      z6, z7]
    rfl
  rw [← hN] at hP hC
  obtain ⟨gok, hξ, hs3⟩ := grindSqueeze_cells (s := vtXiFs σ) (by decide : (2 : ℕ) ≠ 0)
    (σ (.n vtXiNonce)) _ _ (hP 0 (by omega)) (hP 1 (by omega)) hgc
  refine ⟨ln, gok, hξ.symm, ?_⟩
  have e : ∀ k, (val% «verify_tables» "nxt[0]@3") + 8 + k = (val% «verify_tables» "nxt[8]@3") + k := fun k => by omega
  simp only [e] at hC
  rw [hs3, hC]

/-- **`ξ`'s grind passes**: its `grind_check` on the permutation's cell `1`, on a memory image whose
`tabs` holds the window tables. -/
theorem vt_xi_gc {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) {σ : Val} (h : VtH L.read σ)
    (ht : WinTabs L.read (σ (.n (val% «verify_tables» "tabs")))) :
    ((σ (.n ((val% «verify_tables» "nxt[0]@3") + 1))).limb 0).lane.toNat % 2 ^ 2 = 0 := by
  obtain ⟨_, hs⟩ := h.sliceAt 2330 (gcInlineT 2 (val% «verify_tables» "wins[0]") (.n ((val% «verify_tables» "nxt[0]@3") + 1))
    (.n (val% «verify_tables» "tabs"))) (by decide +kernel)
  exact (gcInline_sound hκ (le_trans (by decide) (winTabBits_le_of_winTabs hκ L ht)) L
    (by decide) ht hs).1

/-- **The batching challenge's powers**: `zc_xi_pows[k] = ξ^k`, `k < 18`. -/
theorem vt_xi_pows {rd : Reader} {σ : Val} (h : VtH rd σ) :
    ∀ k < 18, σ (.n ((val% «verify_tables» "zc_xi_pows[0]") + k)) = σ (.n (val% «verify_tables» "nxt[0]@3")) ^ k := by
  have a0 := h.atomAt 2379 (.const (.n (val% «verify_tables» "zc_xi_pows[0]")) (word 1 0)) (by decide +kernel)
  have am : ∀ k < 17, (Atom.mul (.n ((val% «verify_tables» "zc_xi_pows[0]") + (k + 1))) (.n ((val% «verify_tables» "zc_xi_pows[0]") + k))
      (.n (val% «verify_tables» "nxt[0]@3"))).Holds rd σ := fun k hk ↦
    h.atomAt (2380 + k) _ (by revert k; decide +kernel)
  simp only [Atom.Holds, word_one] at a0
  intro k hk
  induction k with
  | zero => simpa using a0
  | succ k ih =>
    have := am k (by omega)
    simp only [Atom.Holds] at this
    rw [this, ih (by omega), pow_succ]

/-- **The table sumcheck.** -/
theorem vt_zc_run {rd : Reader} {σ : Val} (h : VtH rd σ) {n : ℕ} (hn : n < 34)
    (hgn : σ (.n (val% «verify_tables» "g_zc_n")) = gen ^ n) :
    σ (.n (val% «verify_tables» "bus_target@3")) = σ (.n (val% «verify_tables» "nxt[0]@3")) ^ 15 * σ (.n (val% «verify_tables» "bus_table_total[0]")) + σ (.n (val% «verify_tables» "nxt[0]@3")) ^ 16 * σ (.n (val% «verify_tables» "bus_table_total[1]")) +
      σ (.n (val% «verify_tables» "nxt[0]@3")) ^ 17 * σ (.n (val% «verify_tables» "bus_table_total[2]")) ∧
    ∃ (xs pts : List E) (claimN : E),
      RunsTo (sumcheck (σ (.n (val% «verify_tables» "bus_target@3"))) 4 (List.replicate n none))
        ⟨(List.range 5).map fun k ↦ σ (.n ((val% «verify_tables» "nxt[8]@3") + k)), []⟩ xs (pts, claimN)
        ⟨(List.range 5).map fun k ↦ σ (.n ((val% «verify_tables» "fs_load.sp[0]") + k)), []⟩ ∧
      ReadsAt rd (σ (.n (val% «verify_tables» "cursor@4")) * gen ^ 2) xs ∧ xs.length = 3 * n ∧ pts.length = n ∧
      σ (.n (val% «verify_tables» "cursor@5")) = σ (.n (val% «verify_tables» "cursor@4")) * gen ^ 2 * gen ^ (3 * n) ∧ σ (.n (val% «verify_tables» "claim")) = claimN ∧
      (∀ i < n, LoadHolds rd (σ (.n (val% «verify_tables» "chi"))) (n - 1 - i) (pts.getD i 0)) ∧
      (∀ j ≤ n, LoadHolds rd (σ (.n (val% «verify_tables» "zc_cprod"))) j ((pts.take j).prod)) ∧
      EqPrefix rd (σ (.n (val% «verify_tables» "zc_peq"))) 1 (σ (.n (val% «verify_tables» "chi"))) (σ (.n (val% «verify_tables» "zeta1"))) n := by
  have hxp := vt_xi_pows h
  have a5212 := h.atomAt 2397 (.mul (.n (val% «verify_tables» "bus_target@1")) (.n (val% «verify_tables» "zc_xi_pows[15]")) (.n (val% «verify_tables» "bus_table_total[0]"))) (by decide +kernel)
  have a5213 := h.atomAt 2398 (.mul (.n (val% «verify_tables» "bus_target@2~0")) (.n (val% «verify_tables» "zc_xi_pows[16]")) (.n (val% «verify_tables» "bus_table_total[1]"))) (by decide +kernel)
  have a5214 := h.atomAt 2399 (.add (.n (val% «verify_tables» "bus_target@2")) (.n (val% «verify_tables» "bus_target@1")) (.n (val% «verify_tables» "bus_target@2~0"))) (by decide +kernel)
  have a5215 := h.atomAt 2400 (.mul (.n (val% «verify_tables» "bus_target@3~0")) (.n (val% «verify_tables» "zc_xi_pows[17]")) (.n (val% «verify_tables» "bus_table_total[2]"))) (by decide +kernel)
  have a5216 := h.atomAt 2401 (.add (.n (val% «verify_tables» "bus_target@3")) (.n (val% «verify_tables» "bus_target@2")) (.n (val% «verify_tables» "bus_target@3~0"))) (by decide +kernel)
  have a5227 := h.atomAt 2404 (.load (.n (val% «verify_tables» "nxt[8]@3")) (.n (val% «verify_tables» "zc_rounds")) 0) (by decide +kernel)
  have a5228 := h.atomAt 2405 (.load (.n (val% «verify_tables» "nxt[9]@3")) (.n (val% «verify_tables» "zc_rounds")) 1) (by decide +kernel)
  have a5229 := h.atomAt 2406 (.load (.n (val% «verify_tables» "nxt[10]@3")) (.n (val% «verify_tables» "zc_rounds")) 2) (by decide +kernel)
  have a5230 := h.atomAt 2407 (.load (.n (val% «verify_tables» "nxt[11]@3")) (.n (val% «verify_tables» "zc_rounds")) 3) (by decide +kernel)
  have a5231 := h.atomAt 2408 (.load (.n (val% «verify_tables» "nxt[12]@3")) (.n (val% «verify_tables» "zc_rounds")) 4) (by decide +kernel)
  have a5232 := h.atomAt 2409 (.const (.n (val% «verify_tables» "s69#0")) (word 4 0)) (by decide +kernel)
  have a5233 := h.atomAt 2410 (.mul (.n (val% «verify_tables» "s69#1")) (.n (val% «verify_tables» "cursor@4")) (.n (val% «verify_tables» "s69#0"))) (by decide +kernel)
  have a5234 := h.atomAt 2411 (.load (.n (val% «verify_tables» "s69#1")) (.n (val% «verify_tables» "zc_rounds")) 5) (by decide +kernel)
  have a5235 := h.atomAt 2412 (.load (.n (val% «verify_tables» "bus_target@3")) (.n (val% «verify_tables» "zc_rounds")) 6) (by decide +kernel)
  have a5236 := h.atomAt 2413 (.const (.n (val% «verify_tables» "s71#0")) (word 1 0)) (by decide +kernel)
  have a5237 := h.atomAt 2414 (.load (.n (val% «verify_tables» "s71#0")) (.n (val% «verify_tables» "zc_cprod")) 0) (by decide +kernel)
  have a5238 := h.atomAt 2416 (.const (.n (val% «verify_tables» "s73#0")) (word 1 0)) (by decide +kernel)
  have a5239 := h.atomAt 2417 (.add (.n (val% «verify_tables» "s73#1")) (.n (val% «verify_tables» "s73#0")) (.n (val% «verify_tables» "g_zc_n"))) (by decide +kernel)
  have a5240 := h.atomAt 2418 (.const (.n (val% «verify_tables» "s73#2")) (word 1 0)) (by decide +kernel)
  have a5242 := h.atomAt 2420 (.mul (.n (val% «verify_tables» "zc_last~0")) (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "g_zc_n"))) (by decide +kernel)
  have a5243 := h.atomAt 2421 (.mul (.n (val% «verify_tables» "zc_last~1")) (.n (val% «verify_tables» "zc_last~0")) (.n (val% «verify_tables» "g_zc_n"))) (by decide +kernel)
  have a5244 := h.atomAt 2422 (.mul (.n (val% «verify_tables» "zc_last~2")) (.n (val% «verify_tables» "zc_last~1")) (.n (val% «verify_tables» "zc_last~1"))) (by decide +kernel)
  have a5245 := h.atomAt 2423 (.mul (.n (val% «verify_tables» "zc_last~3")) (.n (val% «verify_tables» "zc_last~2")) (.n (val% «verify_tables» "g_zc_n"))) (by decide +kernel)
  have a5246 := h.atomAt 2424 (.mul (.n (val% «verify_tables» "zc_last")) (.n (val% «verify_tables» "zc_rounds")) (.n (val% «verify_tables» "zc_last~3"))) (by decide +kernel)
  have a5247 := h.atomAt 2425 (.load (.n (val% «verify_tables» "fs_load.sp[0]")) (.n (val% «verify_tables» "zc_last")) 0) (by decide +kernel)
  have a5248 := h.atomAt 2426 (.load (.n (val% «verify_tables» "fs_load.sp[1]")) (.n (val% «verify_tables» "zc_last")) 1) (by decide +kernel)
  have a5249 := h.atomAt 2427 (.load (.n (val% «verify_tables» "fs_load.sp[2]")) (.n (val% «verify_tables» "zc_last")) 2) (by decide +kernel)
  have a5250 := h.atomAt 2428 (.load (.n (val% «verify_tables» "fs_load.sp[3]")) (.n (val% «verify_tables» "zc_last")) 3) (by decide +kernel)
  have a5251 := h.atomAt 2429 (.load (.n (val% «verify_tables» "fs_load.sp[4]")) (.n (val% «verify_tables» "zc_last")) 4) (by decide +kernel)
  have a5252 := h.atomAt 2430 (.load (.n (val% «verify_tables» "cursor@5")) (.n (val% «verify_tables» "zc_last")) 5) (by decide +kernel)
  have a5253 := h.atomAt 2431 (.load (.n (val% «verify_tables» "claim")) (.n (val% «verify_tables» "zc_last")) 6) (by decide +kernel)
  have hloop := h.callIfAt 2419 (.n (val% «verify_tables» "s73#1")) fn_idx% «verify_tables_loop0» [.n (val% «verify_tables» "s73#2"), .n (val% «verify_tables» "g_zc_n"), .n (val% «verify_tables» "zc_rounds"),
      .n (val% «verify_tables» "tabs"), .n (val% «verify_tables» "zc_rk"), .n (val% «verify_tables» "zc_cprod")] (by decide +kernel)
  have hchain := h.callAt 2433 fn_idx% «eq_prefix_chain_rev» [.n (val% «verify_tables» "zc_peq"), .n (val% «verify_tables» "chi"), .n (val% «verify_tables» "zc_rk"), .n (val% «verify_tables» "zeta1"), .n (val% «verify_tables» "g_zc_n")] []
    (by decide +kernel)
  simp only [Atom.Holds] at a5212 a5213 a5214 a5215 a5216
  simp only [Atom.Holds] at a5227 a5228
  simp only [Atom.Holds] at a5229 a5230 a5231 a5232 a5233 a5234 a5235 a5236 a5237 a5238
  simp only [Atom.Holds] at a5239 a5240 a5242 a5243 a5244 a5245 a5246 a5247 a5248 a5249
  simp only [Atom.Holds] at a5250 a5251 a5252 a5253
  simp only [List.map_cons, List.map_nil] at hloop hchain
  obtain ⟨hC, hep⟩ : EqPrefixRev rd (σ (.n (val% «verify_tables» "zc_peq"))) (σ (.n (val% «verify_tables» "chi"))) (σ (.n (val% «verify_tables» "zc_rk"))) (σ (.n (val% «verify_tables» "zeta1"))) n := by
    have hm := (eq_prefix_chain_rev_holds rd _ _).mp hchain
    simp only [MeaningEqPrefixChainRev] at hm
    obtain ⟨-, -, n', hn', hn'v, hep⟩ := hm
    rw [hgn] at hn'v
    obtain rfl := gen_pow_inj (by omega) (by omega) hn'v
    exact hep
  have x15 : σ (.n (val% «verify_tables» "zc_xi_pows[15]")) = _ := hxp 15 (by norm_num)
  have x16 : σ (.n (val% «verify_tables» "zc_xi_pows[16]")) = _ := hxp 16 (by norm_num)
  have x17 : σ (.n (val% «verify_tables» "zc_xi_pows[17]")) = _ := hxp 17 (by norm_num)
  refine ⟨by rw [a5216, a5214, a5212, a5213, a5215, x15, x16, x17], ?_⟩
  have hne : 0 < n → ∀ a b : E, a = 1 → b = a + gen ^ n → b ≠ 0 := by
    intro hn0 a b ha hb h0
    rw [hb, ha] at h0
    have := gen_pow_inj (by omega) (by omega)
      ((e_add_eq_zero_iff.mp h0).symm.trans (pow_zero gen).symm)
    omega
  have hB : ∀ j < n, L10B rd (σ (.n (val% «verify_tables» "zc_rounds"))) (σ (.n (val% «verify_tables» "tabs"))) (σ (.n (val% «verify_tables» "zc_rk"))) (σ (.n (val% «verify_tables» "zc_cprod"))) (gen ^ j) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · intro j hj; omega
    · have hr := hloop.2 (hne hn0 (σ (.n (val% «verify_tables» "s73#0"))) _ (by rw [a5238, word_one]) (by rw [a5239, hgn]))
      rw [a5240, word_one, hgn] at hr
      exact l10_loop hn0 (by omega) hr
  have hc0 : CapAt rd (σ (.n (val% «verify_tables» "zc_rounds")) * gen ^ (7 * 0)) 0 1
      ((List.range 5).map fun k ↦ σ (.n ((val% «verify_tables» "nxt[8]@3") + k))) := by
    refine ⟨by simp, fun j hj => ?_⟩
    simp only [List.length_map, List.length_range] at hj
    simp only [Nat.mul_zero, pow_zero, mul_one, Nat.zero_add, List.getElem_map,
      List.getElem_range]
    interval_cases j
    · exact a5227
    · exact a5228
    · exact a5229
    · exact a5230
    · exact a5231
  have hcur0 : LoadHolds rd (σ (.n (val% «verify_tables» "zc_rounds")) * gen ^ (7 * 0)) 5 (σ (.n (val% «verify_tables» "cursor@4")) * gen ^ 2) := by
    have w4 : word 4 0 = gen ^ 2 := word_two_pow (a := 2) (by decide)
    rw [Nat.mul_zero, pow_zero, mul_one, ← w4, ← a5232, ← a5233]
    exact a5234
  have hcl0 : LoadHolds rd (σ (.n (val% «verify_tables» "zc_rounds")) * gen ^ (7 * 0)) 6 (σ (.n (val% «verify_tables» "bus_target@3"))) := by
    rw [Nat.mul_zero, pow_zero, mul_one]; exact a5235
  obtain ⟨xs, pts, claimN, capN, hrun, hxs, hxl, hpl, hcN, hcurN, hclN, hchi⟩ :=
    l10_chain (by omega) hB n le_rfl 0 (by omega) _ _ _ hc0 hcur0 hcl0
  have e5926 : σ (.n (val% «verify_tables» "zc_last")) = σ (.n (val% «verify_tables» "zc_rounds")) * gen ^ (7 * n) := by
    rw [a5246, a5245, a5244, a5243, a5242, hgn]; ring
  have hcF : CapAt rd (σ (.n (val% «verify_tables» "zc_rounds")) * gen ^ (7 * n)) 0 1
      ((List.range 5).map fun k ↦ σ (.n ((val% «verify_tables» "fs_load.sp[0]") + k))) := by
    refine ⟨by simp, fun j hj => ?_⟩
    simp only [List.length_map, List.length_range] at hj
    simp only [Nat.zero_add, mul_one, List.getElem_map, List.getElem_range, ← e5926]
    interval_cases j
    · exact a5247
    · exact a5248
    · exact a5249
    · exact a5250
    · exact a5251
  obtain rfl := capAt_eq hcN hcF
  rw [← e5926] at hcurN hclN
  refine ⟨xs, pts, claimN, hrun, by simpa using hxs, hxl, hpl,
    loadHolds_unique a5252 hcurN, loadHolds_unique a5253 hclN, fun i hi => ?_, ?_, ?_⟩
  · obtain ⟨v, hv, hcv⟩ := hC (n - 1 - i) (by omega)
    rw [show n - 1 - (n - 1 - i) = i by omega] at hv
    rw [loadHolds_unique hv (by simpa using hchi i hi)] at hcv
    exact hcv
  · intro j hj
    induction j with
    | zero =>
      rw [a5236, word_one] at a5237
      simpa using a5237
    | succ j ih =>
      obtain ⟨-, -, -, -, rk, -, -, -, -, -, hrk, cp, hcp, hcp1⟩ := hB j (by omega)
      rw [loadHolds_mul_gen_pow, Nat.add_zero] at hrk
      have erk : rk = pts.getD j 0 := loadHolds_unique hrk (by simpa using hchi j (by omega))
      rw [loadHolds_mul_gen_pow, Nat.add_zero] at hcp
      rw [loadHolds_mul_gen_pow] at hcp1
      rw [loadHolds_unique hcp (ih (by omega)), erk] at hcp1
      rw [List.prod_take_succ _ _ (by omega), ← List.getD_eq_getElem _ 0 (by omega)]
      exact hcp1
  · exact hep

end
end LeanVM.Guest.B1.Tables
