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
import LeanVM.Guest.B1.Fs.PlainRoundP
import LeanVM.Guest.Value.Bits
public import LeanVM.Guest.B1.Tables.Vt.SpecPhase
import LeanVM.Guest.Value.FieldBits
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# The table sumcheck's rounds as a run

* `l10_loop`: `verify_tables_loop0` from `1` below `g^n` gives every iteration's facts, `j < n`;
* `l10_chain`: from record `j` (a pointer naming `S`, cursor `cur`, claim `claim`), the
  remaining `k` rounds run `sumcheck claim 4 (replicate k none)` on the words at the cursor, to the
  last record, whose pointer names the state after them; their challenges stored in `rk` from `j`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **`verify_tables_loop0` from `1` below `g^n`.** -/
theorem l10_loop {rd : Reader} {rounds rkb cprod : E} {n : ℕ} (hn0 : 0 < n) (hn : n < 2 ^ 62)
    (h : coreProgram.Rel rd fn_idx% «verify_tables_loop0» [1, gen ^ n, rounds, rkb, cprod] []) :
    ∀ j < n, L10B rd rounds rkb cprod (gen ^ j) := by
  rw [← pow_zero gen] at h
  obtain ⟨m, -, hN, hall⟩ := tb_loop_sound (B := L10B rd rounds rkb cprod)
    (fun d x hx => l10_step d x hx) 0 h
  have hm : n ≤ m := by
    by_contra hc
    have := gen_pow_inj (by omega) (by omega) hN
    omega
  intro j hj
  exact hall j (by omega) (by omega)

/-- **The rounds as a run.** -/
theorem l10_chain {rd : Reader} {rounds rkb cprod : E} {n : ℕ} (hn : n < 2 ^ 30)
    (hB : ∀ j < n, L10B rd rounds rkb cprod (gen ^ j)) :
    ∀ k ≤ n, ∀ j, j + k = n → ∀ (S : KeccakState) (t cur claim : E), PtrOf rd t S →
      LoadHolds rd (rounds * gen ^ (3 * j)) 0 t → LoadHolds rd (rounds * gen ^ (3 * j)) 1 cur →
      LoadHolds rd (rounds * gen ^ (3 * j)) 2 claim →
      ∃ (xs pts : List E) (claimN : E) (SN : KeccakState) (tN : E),
        RunsTo (sumcheck claim 4 (List.replicate k none)) ⟨S, []⟩ xs (pts, claimN) ⟨SN, []⟩ ∧
        ReadsAt rd cur xs ∧ xs.length = 3 * k ∧ pts.length = k ∧ PtrOf rd tN SN ∧
        LoadHolds rd (rounds * gen ^ (3 * n)) 0 tN ∧
        LoadHolds rd (rounds * gen ^ (3 * n)) 1 (cur * gen ^ (3 * k)) ∧
        LoadHolds rd (rounds * gen ^ (3 * n)) 2 claimN ∧
        ∀ i < k, LoadHolds rd rkb (j + i) (pts.getD i 0) := by
  intro k
  induction k with
  | zero =>
    intro _ j hj S t cur claim hS h0 hcur hcl
    simp only [Nat.add_zero] at hj
    subst hj
    exact ⟨[], [], claim, S, t, runsTo_sumcheck_nil _ _ _, readsAt_nil _ _, rfl, rfl, hS, h0,
      by simpa using hcur, hcl, fun i hi => absurd hi (by omega)⟩
  | succ k ih =>
    intro hk j hj S t cur claim hS h0 hcur hcl
    obtain ⟨cur', claim', ncur, nclaim, rk, lcur, lcl, hrel, lnc, lncl, lch, -⟩ :=
      hB j (by omega)
    rw [← pow_mul, mul_comm j 3] at lcur lcl hrel lnc lncl
    obtain rfl := loadHolds_unique lcur hcur
    obtain rfl := loadHolds_unique lcl hcl
    obtain ⟨t0, c0, c2, c3, ht0, hrd, hS'⟩ := hrel.sound
    obtain rfl := loadHolds_unique ht0 h0
    obtain ⟨t', htok, ht', hrets⟩ := hS' S hS
    simp only [List.cons.injEq, and_true] at hrets
    obtain ⟨rfl, rfl, rfl⟩ := hrets
    have hrec : rounds * gen ^ (3 * j) * gen ^ 3 = rounds * gen ^ (3 * (j + 1)) := by ring
    have l0' : LoadHolds rd (rounds * gen ^ (3 * (j + 1))) 0 t' := by
      rw [← hrec, loadHolds_mul_gen_pow]; exact ht'
    have l1' : LoadHolds rd (rounds * gen ^ (3 * (j + 1))) 1 (cur' * gen ^ 3) := by
      rw [← hrec, loadHolds_mul_gen_pow]; exact lnc
    have l2' : LoadHolds rd (rounds * gen ^ (3 * (j + 1))) 2
        (polyEval [c0, claim' + sumE [c2, c3], c2, c3]
          ((⟨S, []⟩ : Fs).absorbAll [c0, c2, c3] dsObserve).squeeze.1) := by
      rw [← hrec, loadHolds_mul_gen_pow]; exact lncl
    obtain ⟨xs, pts, claimN, SN, tN, hrun, hxs, hxl, hpl, htN, hl0, hcurN, hclN, hchi⟩ :=
      ih (by omega) (j + 1) (by omega) _ _ _ _ htok.ptrOf l0' l1' l2'
    refine ⟨[c0, c2, c3] ++ xs, ((⟨S, []⟩ : Fs).absorbAll [c0, c2, c3] dsObserve).squeeze.1 :: pts,
      claimN, SN, tN, ?_, ?_, by simp [hxl]; ring, by simp [hpl], htN, hl0, ?_, hclN, fun i hi => ?_⟩
    · have hr := runsTo_sumcheck_cons (runsTo_roundPolyNone ⟨S, []⟩ claim' c0 [c2, c3] 4 rfl)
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

`vt_xi`: `ξ = zc_xi` is the squeeze after the bytecode's value (`fs_grind_squeeze` at
`XI_GRIND_BITS = 0`, no nonce). `vt_zc_run`: with the sides' totals `T_s`, the target
`ξ^0·T_0 + ξ^1·T_1 + ξ^2·T_2` runs `n` plain rounds from the state after `ξ`, reading `3n` words
after the value; the first record holds the address of `ξ`'s output run, the last the pointer to the
state after the rounds, the cursor and the final claim; the challenges are in `chi` from its top; `cprod[g^j]` is the product of the first
`j`; `peq` holds the prefix equality weights of `chi` against `1 + ζ`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The sponge `ξ` is ground from: the state the bytecode sumcheck's last step leaves, its value
waiting. -/
def vtXiFs (S4 : KeccakState) (σ : Val) : Fs :=
  (⟨S4, []⟩ : Fs).absorb (σ (.n (val% «verify_tables» "x@9"))) dsObserve

/-- **The batching challenge `ξ`**, squeezed from the state at the bytecode sumcheck's last
returned pointer, the bytecode's value waiting: the challenge is the squeeze's, the permutation's
output run a run of the state after it. -/
theorem vt_xi {rd : Reader} {σ : Val} (h : VtH rd σ) {S4 : KeccakState}
    (ht : StateAt rd (σ (.n (val% «verify_tables» "bfs0@3"))) S4)
    (hpv : FsPackOk σ (.n (val% «verify_tables» "x@9")) ((val% «verify_tables» "x@9") + 1) dsObserve) :
    σ (.n (val% «verify_tables» "challenge@2")) = (vtXiFs S4 σ).squeeze.1 ∧
      RunOf σ (vRun (val% «verify_tables» "nxt[0]@3") 13) (vtXiFs S4 σ).squeeze.2.state ∧
      (vtXiFs S4 σ).squeeze.2.pend = [] := by
  have hz := vt_padRun h
  obtain ⟨_, hl⟩ := h.sliceAt (pos% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0")
    (stLoadT (.n (val% «verify_tables» "bfs0@3"))
    (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0")) (by decide +kernel)
  rw [holds_stLoadT] at hl
  have r := vt_rate_words (bs := [val% «verify_tables» "x@9"]) (by simp) (by simp) hz (by decide) fun b hb ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    exact hpv
  have k := perm_ptr (o := val% «verify_tables» "nxt[0]@3") (z := vtZ) (length_rateIns (by simp)
    (by simp [length_vtCells]) _) r ht.ptrOf hl.1
    (h.sliceAt (pos% «verify_tables» "nxt[0]@3") _ (by decide +kernel))
  obtain ⟨_, hc⟩ := h.sliceAt (pos% «verify_tables» "challenge@2~0")
    (challengeT (.n (val% «verify_tables» "nxt[0]@3")) (.n ((val% «verify_tables» "nxt[0]@3") + 1))
      (val% «verify_tables» "challenge@2~0")) (by decide +kernel)
  rw [holds_challengeT] at hc
  have hF : vtXiFs S4 σ = ⟨S4, [val% «verify_tables» "x@9"].map fun b ↦ (σ (.n b), dsObserve)⟩ := by
    simp [vtXiFs, Fs.absorb, rateScalars]
  rw [hF]
  simp only [Fs.squeeze]
  exact ⟨runOf_challenge k hc.1, k, trivial⟩

/-- **The table sumcheck**, from the run of the state after `ξ`, `S`. -/
theorem vt_zc_run {rd : Reader} {σ : Val} (h : VtH rd σ) {n : ℕ} (hn : n < 34)
    (hgn : σ (.n (val% «verify_tables» "g_zc_n")) = gen ^ n) {S : KeccakState}
    (ht : RunOf σ (vRun (val% «verify_tables» "nxt[0]@3") 13) S) :
    σ (.n (val% «verify_tables» "bus_target@3")) = σ (.n (val% «verify_tables» "challenge@2")) ^ 0 * σ (.n (val% «verify_tables» "bus_table_total[0]")) +
      σ (.n (val% «verify_tables» "challenge@2")) ^ 1 * σ (.n (val% «verify_tables» "bus_table_total[1]")) +
      σ (.n (val% «verify_tables» "challenge@2")) ^ 2 * σ (.n (val% «verify_tables» "bus_table_total[2]")) ∧
    ∃ (xs pts : List E) (claimN : E) (SN : KeccakState),
      RunsTo (sumcheck (σ (.n (val% «verify_tables» "bus_target@3"))) 4 (List.replicate n none)) ⟨S, []⟩ xs (pts, claimN) ⟨SN, []⟩ ∧
      PtrOf rd (σ (.n (val% «verify_tables» "sp@2"))) SN ∧
      ReadsAt rd (σ (.n (val% «verify_tables» "cursor@4")) * gen) xs ∧ xs.length = 3 * n ∧ pts.length = n ∧
      σ (.n (val% «verify_tables» "cursor@5")) = σ (.n (val% «verify_tables» "cursor@4")) * gen * gen ^ (3 * n) ∧ σ (.n (val% «verify_tables» "claim")) = claimN ∧
      (∀ i < n, LoadHolds rd (σ (.n (val% «verify_tables» "chi"))) (n - 1 - i) (pts.getD i 0)) ∧
      (∀ j ≤ n, LoadHolds rd (σ (.n (val% «verify_tables» "zc_cprod"))) j ((pts.take j).prod)) ∧
      EqPrefix rd (σ (.n (val% «verify_tables» "zc_peq"))) 1 (σ (.n (val% «verify_tables» "chi"))) (σ (.n (val% «verify_tables» "zeta1"))) n := by
  have a1911 := h.atomAt (pos% «verify_tables» "zc_xi_pows[0]") (.const (.n (val% «verify_tables» "zc_xi_pows[0]")) (word 1 0)) (by decide +kernel)
  have a1912 := h.atomAt (pos% «verify_tables» "zc_xi_pows[1]") (.mul (.n (val% «verify_tables» "zc_xi_pows[1]")) (.n (val% «verify_tables» "zc_xi_pows[0]")) (.n (val% «verify_tables» "challenge@2"))) (by decide +kernel)
  have a1913 := h.atomAt (pos% «verify_tables» "zc_xi_pows[2]") (.mul (.n (val% «verify_tables» "zc_xi_pows[2]")) (.n (val% «verify_tables» "zc_xi_pows[1]")) (.n (val% «verify_tables» "challenge@2"))) (by decide +kernel)
  have a1925 := h.atomAt (pos% «verify_tables» "bus_target@1") (.mul (.n (val% «verify_tables» "bus_target@1")) (.n (val% «verify_tables» "zc_xi_pows[0]")) (.n (val% «verify_tables» "bus_table_total[0]"))) (by decide +kernel)
  have a1926 := h.atomAt (pos% «verify_tables» "bus_target@2~0") (.mul (.n (val% «verify_tables» "bus_target@2~0")) (.n (val% «verify_tables» "zc_xi_pows[1]")) (.n (val% «verify_tables» "bus_table_total[1]"))) (by decide +kernel)
  have a1927 := h.atomAt (pos% «verify_tables» "bus_target@2") (.add (.n (val% «verify_tables» "bus_target@2")) (.n (val% «verify_tables» "bus_target@1")) (.n (val% «verify_tables» "bus_target@2~0"))) (by decide +kernel)
  have a1928 := h.atomAt (pos% «verify_tables» "bus_target@3~0") (.mul (.n (val% «verify_tables» "bus_target@3~0")) (.n (val% «verify_tables» "zc_xi_pows[2]")) (.n (val% «verify_tables» "bus_table_total[2]"))) (by decide +kernel)
  have a1929 := h.atomAt (pos% «verify_tables» "bus_target@3") (.add (.n (val% «verify_tables» "bus_target@3")) (.n (val% «verify_tables» "bus_target@2")) (.n (val% «verify_tables» "bus_target@3~0"))) (by decide +kernel)
  have hadr := h.atomAt (pos% «verify_tables» "s61.i0:fs_store.s1#0") (.frameAddr (.n (val% «verify_tables» "s61.i0:fs_store.s1#0")) (vRun (val% «verify_tables» "nxt[0]@3") 13)) (by decide +kernel)
  have a1932 := h.atomAt (pos% «verify_tables» "s61.i0:fs_store.s1#0" + 1) (.load (.n (val% «verify_tables» "s61.i0:fs_store.s1#0")) (.n (val% «verify_tables» "zc_rounds")) 0) (by decide +kernel)
  have a1933 := h.atomAt (pos% «verify_tables» "s62#0") (.const (.n (val% «verify_tables» "s62#0")) (word 2 0)) (by decide +kernel)
  have a1934 := h.atomAt (pos% «verify_tables» "s62#1") (.mul (.n (val% «verify_tables» "s62#1")) (.n (val% «verify_tables» "cursor@4")) (.n (val% «verify_tables» "s62#0"))) (by decide +kernel)
  have a1935 := h.atomAt (pos% «verify_tables» "s62#1" + 1) (.load (.n (val% «verify_tables» "s62#1")) (.n (val% «verify_tables» "zc_rounds")) 1) (by decide +kernel)
  have a1936 := h.atomAt (pos% «verify_tables» "s62#1" + 2) (.load (.n (val% «verify_tables» "bus_target@3")) (.n (val% «verify_tables» "zc_rounds")) 2) (by decide +kernel)
  have a1937 := h.atomAt (pos% «verify_tables» "s64#0") (.const (.n (val% «verify_tables» "s64#0")) (word 1 0)) (by decide +kernel)
  have a1938 := h.atomAt (pos% «verify_tables» "s64#0" + 1) (.load (.n (val% «verify_tables» "s64#0")) (.n (val% «verify_tables» "zc_cprod")) 0) (by decide +kernel)
  have a1940 := h.atomAt (pos% «verify_tables» "s66#0") (.const (.n (val% «verify_tables» "s66#0")) (word 1 0)) (by decide +kernel)
  have a1941 := h.atomAt (pos% «verify_tables» "s66#1") (.add (.n (val% «verify_tables» "s66#1")) (.n (val% «verify_tables» "s66#0")) (.n (val% «verify_tables» "g_zc_n"))) (by decide +kernel)
  have a1942 := h.atomAt (pos% «verify_tables» "s66#2") (.const (.n (val% «verify_tables» "s66#2")) (word 1 0)) (by decide +kernel)
  have a1944 := h.atomAt (pos% «verify_tables» "zc_last~0") (.mul (.n (val% «verify_tables» "zc_last~0")) (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "g_zc_n"))) (by decide +kernel)
  have a1945 := h.atomAt (pos% «verify_tables» "zc_last~1") (.mul (.n (val% «verify_tables» "zc_last~1")) (.n (val% «verify_tables» "zc_last~0")) (.n (val% «verify_tables» "g_zc_n"))) (by decide +kernel)
  have a1946 := h.atomAt (pos% «verify_tables» "zc_last") (.mul (.n (val% «verify_tables» "zc_last")) (.n (val% «verify_tables» "zc_rounds")) (.n (val% «verify_tables» "zc_last~1"))) (by decide +kernel)
  have a1947 := h.atomAt (pos% «verify_tables» "sp@2") (.load (.n (val% «verify_tables» "sp@2")) (.n (val% «verify_tables» "zc_last")) 0) (by decide +kernel)
  have a1948 := h.atomAt (pos% «verify_tables» "cursor@5") (.load (.n (val% «verify_tables» "cursor@5")) (.n (val% «verify_tables» "zc_last")) 1) (by decide +kernel)
  have a1949 := h.atomAt (pos% «verify_tables» "claim") (.load (.n (val% «verify_tables» "claim")) (.n (val% «verify_tables» "zc_last")) 2) (by decide +kernel)
  have hloop := h.callIfAt (pos% «verify_tables» "s66#2" + 1) (.n (val% «verify_tables» "s66#1")) fn_idx% «verify_tables_loop0» [.n (val% «verify_tables» "s66#2"), .n (val% «verify_tables» "g_zc_n"), .n (val% «verify_tables» "zc_rounds"),
      .n (val% «verify_tables» "zc_rk"), .n (val% «verify_tables» "zc_cprod")] (by decide +kernel)
  have hchain := h.callAt (pos% «verify_tables» "zc_peq" + 1) fn_idx% «eq_prefix_chain_rev» [.n (val% «verify_tables» "zc_peq"), .n (val% «verify_tables» "chi"), .n (val% «verify_tables» "zc_rk"), .n (val% «verify_tables» "zeta1"), .n (val% «verify_tables» "g_zc_n")] []
    (by decide +kernel)
  have hst := addrT_stateAt (by simp) hadr ht
  simp only [Atom.Holds] at a1911 a1912 a1913
  simp only [Atom.Holds] at a1925 a1926 a1927 a1928 a1929 a1932 a1933 a1934 a1935 a1936
  simp only [Atom.Holds] at a1937 a1938 a1940 a1941 a1942 a1944 a1945 a1946 a1947 a1948 a1949
  simp only [List.map_cons, List.map_nil] at hloop hchain
  obtain ⟨hC, hep⟩ : EqPrefixRev rd (σ (.n (val% «verify_tables» "zc_peq"))) (σ (.n (val% «verify_tables» "chi"))) (σ (.n (val% «verify_tables» "zc_rk"))) (σ (.n (val% «verify_tables» "zeta1"))) n := by
    have hm := (eq_prefix_chain_rev_holds rd _ _).mp hchain
    simp only [MeaningEqPrefixChainRev] at hm
    obtain ⟨-, -, n', hn', hn'v, hep⟩ := hm
    rw [hgn] at hn'v
    obtain rfl := gen_pow_inj (by omega) (by omega) hn'v
    exact hep
  refine ⟨by simp only [a1929, a1927, a1925, a1926, a1928, a1913, a1912, a1911, word_one]; ring, ?_⟩
  have hne : 0 < n → ∀ a b : E, a = 1 → b = a + gen ^ n → b ≠ 0 := by
    intro hn0 a b ha hb h0
    rw [hb, ha] at h0
    have := gen_pow_inj (by omega) (by omega)
      ((e_add_eq_zero_iff.mp h0).symm.trans (pow_zero gen).symm)
    omega
  have hB : ∀ j < n, L10B rd (σ (.n (val% «verify_tables» "zc_rounds"))) (σ (.n (val% «verify_tables» "zc_rk"))) (σ (.n (val% «verify_tables» "zc_cprod"))) (gen ^ j) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · intro j hj; omega
    · have hr := hloop.2 (hne hn0 (σ (.n (val% «verify_tables» "s66#0"))) _ (by rw [a1940, word_one]) (by rw [a1941, hgn]))
      rw [a1942, word_one, hgn] at hr
      exact l10_loop hn0 (by omega) hr
  have h00 : LoadHolds rd (σ (.n (val% «verify_tables» "zc_rounds")) * gen ^ (3 * 0)) 0 (σ (.n (val% «verify_tables» "s61.i0:fs_store.s1#0"))) := by
    rw [Nat.mul_zero, pow_zero, mul_one]; exact a1932
  have hcur0 : LoadHolds rd (σ (.n (val% «verify_tables» "zc_rounds")) * gen ^ (3 * 0)) 1 (σ (.n (val% «verify_tables» "cursor@4")) * gen) := by
    rw [Nat.mul_zero, pow_zero, mul_one, ← B1.word_gen, ← a1933, ← a1934]
    exact a1935
  have hcl0 : LoadHolds rd (σ (.n (val% «verify_tables» "zc_rounds")) * gen ^ (3 * 0)) 2 (σ (.n (val% «verify_tables» "bus_target@3"))) := by
    rw [Nat.mul_zero, pow_zero, mul_one]; exact a1936
  obtain ⟨xs, pts, claimN, SN, tN, hrun, hxs, hxl, hpl, htN, hl0, hcurN, hclN, hchi⟩ :=
    l10_chain (by omega) hB n le_rfl 0 (by omega) _ _ _ _ hst.ptrOf h00 hcur0 hcl0
  have elast : σ (.n (val% «verify_tables» "zc_last")) = σ (.n (val% «verify_tables» "zc_rounds")) * gen ^ (3 * n) := by
    rw [a1946, a1945, a1944, hgn]; ring
  rw [← elast] at hl0 hcurN hclN
  obtain rfl := loadHolds_unique a1947 hl0
  refine ⟨xs, pts, claimN, SN, hrun, htN, by simpa using hxs, hxl, hpl,
    loadHolds_unique a1948 hcurN, loadHolds_unique a1949 hclN, fun i hi => ?_, ?_, ?_⟩
  · obtain ⟨v, hv, hcv⟩ := hC (n - 1 - i) (by omega)
    rw [show n - 1 - (n - 1 - i) = i by omega] at hv
    rw [loadHolds_unique hv (by simpa using hchi i hi)] at hcv
    exact hcv
  · intro j hj
    induction j with
    | zero =>
      rw [a1937, word_one] at a1938
      simpa using a1938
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
