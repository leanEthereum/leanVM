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
import LeanVM.Guest.B1.Fs.TailRoundP
import LeanVM.Guest.Value.Bits
public import LeanVM.Guest.B1.Bits.Grind
import LeanVM.Guest.B1.Bits.GrindT
public import LeanVM.Guest.B1.Tables.Vt.SpecPhase
import LeanVM.Guest.Value.FieldBits
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# The table sumcheck's rounds as a run

* `l10_loop`: `verify_tables_loop0` from `1` below `g^n` gives every iteration's facts, `j < n`;
* `l10_chain`: on a table's reader, from record `j` (a token naming `S`, cursor `cur`, claim
  `claim`), the remaining `k` rounds run `sumcheck claim 4 (replicate k none)` on the words at the
  cursor, to the last record, whose token names the state after them; their challenges stored in
  `rk` from `j`.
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

/-- **The rounds as a run**, on a table's reader. -/
theorem l10_chain {rd : Reader} (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30)
    {rounds tabs rkb cprod : E} {n : ℕ} (hn : n < 2 ^ 30)
    (hB : ∀ j < n, L10B rd rounds tabs rkb cprod (gen ^ j)) :
    ∀ k ≤ n, ∀ j, j + k = n → ∀ (S : KeccakState) (t cur claim : E), rd.TokenOf t S →
      LoadHolds rd (rounds * gen ^ (3 * j)) 0 t → LoadHolds rd (rounds * gen ^ (3 * j)) 1 cur →
      LoadHolds rd (rounds * gen ^ (3 * j)) 2 claim →
      ∃ (xs pts : List E) (claimN : E) (SN : KeccakState) (tN : E),
        RunsTo (sumcheck claim 4 (List.replicate k none)) ⟨S, []⟩ xs (pts, claimN) ⟨SN, []⟩ ∧
        ReadsAt rd cur xs ∧ xs.length = 3 * k ∧ pts.length = k ∧ rd.TokenOf tN SN ∧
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
    obtain ⟨t0, c0, c2, c3, ht0, hrd, y, d, t', hp, ht', hrets⟩ := hrel
    obtain rfl := loadHolds_unique ht0 h0
    obtain ⟨hy, htok, -⟩ := hp.absorbSqueeze hf hrows (by simp) hS
    simp only [List.cons.injEq, and_true] at hrets
    obtain ⟨rfl, rfl, rfl⟩ := hrets
    subst hy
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
      ih (by omega) (j + 1) (by omega) _ _ _ _ htok l0' l1' l2'
    refine ⟨[c0, c2, c3] ++ xs, ((⟨S, []⟩ : Fs).absorbAll [c0, c2, c3] dsObserve).squeeze.1 :: pts,
      claimN, SN, tN, ?_, ?_, by simp [hxl]; ring, by simp [hpl], htN, hl0, ?_, hclN, fun i hi => ?_⟩
    · have hr := runsTo_sumcheck_cons (runsTo_roundPolyNone ⟨S, []⟩ claim' c0 [c2, c3] 4 rfl
        (by decide)) (hrun.of_eq rfl rfl rfl rfl)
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

`vt_xi`: `ξ = zc_xi` is the grind's challenge (`fs_grind_squeeze` at `XI_GRIND_BITS`, the bytecode's
value waiting), its nonce the word after the value. `vt_zc_run`: with the sides' totals `T_s`, the
target `ξ^11·T_0 + ξ^12·T_1 + ξ^13·T_2` runs `n` plain rounds from the state after `ξ`, reading `3n`
words after the nonce; the last record holds the token naming the state after them, the cursor and
the final claim; the challenges are in `chi` from its top; `cprod[g^j]` is the product of the first
`j`; `peq` holds the prefix equality weights of `chi` against `1 + ζ`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The sponge `ξ` is ground from: the state the bytecode sumcheck's last token names, its value
waiting. -/
def vtXiFs (S4 : KeccakState) (σ : Val) : Fs :=
  (⟨S4, []⟩ : Fs).absorb (σ (.n (val% «verify_tables» "x@8"))) dsObserve

/-- The grind's nonce. -/
abbrev vtXiNonce (σ : Val) : E := σ (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s0#0"))

/-- **The batching challenge `ξ`**, on a table's reader whose window table passes the grind
(`GcSoundOn`): the nonce is the word after the bytecode's value, the grind passes, `ξ` is its
challenge and the token after it names its state. -/
theorem vt_xi {rd : Reader} (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30)
    (hgc : GcSoundOn rd vtXiBits) {σ : Val} (h : VtH rd σ)
    (htabs : WinTabs rd (σ (.n (val% «verify_tables» "tabs")))) {S4 : KeccakState}
    (ht : rd.TokenOf (σ (.n (val% «verify_tables» "bfs0@3"))) S4)
    (hpv : FsPackOk σ (.n (val% «verify_tables» "x@8")) ((val% «verify_tables» "x@8") + 1) dsObserve) :
    LoadHolds rd (σ (.n (val% «verify_tables» "cursor@4"))) 1 (vtXiNonce σ) ∧
      (vtXiFs S4 σ).GrindOk vtXiBits (vtXiNonce σ) ∧
      σ (.n (val% «verify_tables» "nxt[0]@3")) = ((vtXiFs S4 σ).grindSqueeze vtXiBits (vtXiNonce σ)).1 ∧
      rd.TokenOf (σ (.n (val% «verify_tables» "nxt[2]@3"))) ((vtXiFs S4 σ).grindSqueeze vtXiBits (vtXiNonce σ)).2.state ∧
      ((vtXiFs S4 σ).grindSqueeze vtXiBits (vtXiNonce σ)).2.pend = [] := by
  obtain ⟨_, hn⟩ := h.sliceAt 1858 (fsNonceT (.n (val% «verify_tables» "cursor@4")) 1 (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s0#0")) (by decide +kernel)
  rw [holds_fsNonceT] at hn
  obtain ⟨⟨ln, pn⟩, -⟩ := hn
  obtain ⟨hz, hz1⟩ := vt_zeros h
  obtain ⟨_, hk⟩ := h.sliceAt 1861 [permA (permIns 2 [.n ((val% «verify_tables» "x@8") + 1), .n ((val% «verify_tables» "x@8") + 1 + 1),
    .n ((val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s0#0") + 1), .n ((val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s0#0") + 1 + 1)] vtZ)
    (.n (val% «verify_tables» "bfs0@3")) [.n (val% «verify_tables» "nxt[0]@3"), .n (val% «verify_tables» "nxt[1]@3"),
    .n (val% «verify_tables» "nxt[2]@3")]] (by decide +kernel)
  rw [holds_permA (by rfl)] at hk
  obtain ⟨hp, -⟩ := hk
  obtain ⟨_, hg⟩ := h.sliceAt 1862 (gcInlineT vtXiBits (val% «verify_tables» "wins[0]") (.n (val% «verify_tables» "nxt[1]@3")) (.n (val% «verify_tables» "tabs"))) (by decide +kernel)
  obtain ⟨hpow, -⟩ := hgc htabs hg
  set s : Fs := ⟨S4, [(σ (.n (val% «verify_tables» "x@8")), dsObserve), (vtXiNonce σ, dsPowNonce)]⟩ with hs
  have hmsg : (permIns 2 [.n ((val% «verify_tables» "x@8") + 1), .n ((val% «verify_tables» "x@8") + 1 + 1),
      .n ((val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s0#0") + 1), .n ((val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s0#0") + 1 + 1)] vtZ).map σ =
      permMsgs s.pend := by
    have e0 := fsPackT_cells hpv
    have e1 := fsPackT_cells pn
    rw [hs, permMsgs_eq _ (by simp)]
    simp only [permIns, List.take_succ_cons, List.take_zero, List.map_cons,
      List.map_nil, pendCells, List.flatMap_cons, List.flatMap_nil, List.length_cons,
      List.length_nil, hz, hz1, ← e0, ← e1, List.cons_append, List.nil_append, List.append_nil]
    rfl
  rw [hmsg] at hp
  obtain ⟨c0, c1, t'⟩ := hp.sound (s := s) hf hrows (by simp [hs]) ht
  have hns : (vtXiFs S4 σ).nonceState (vtXiNonce σ) = s.perm := by
    simp [vtXiFs, Fs.nonceState, Fs.absorb, rateScalars, hs]
  have hb : vtXiBits ≠ 0 := by decide
  obtain ⟨hok, h1, h2⟩ := grindSqueeze_cells (s := vtXiFs S4 σ) hb (vtXiNonce σ)
    (σ (.n (val% «verify_tables» "nxt[0]@3"))) (σ (.n (val% «verify_tables» "nxt[1]@3")))
    (by rw [hns]; exact c0) (by rw [hns]; exact c1) hpow
  refine ⟨ln, hok, h1.symm, by rw [h2, hns]; exact t', by rw [h2]⟩

/-- **The table sumcheck**, on a table's reader, from the token after `ξ`, naming `S`. -/
theorem vt_zc_run {rd : Reader} (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {σ : Val}
    (h : VtH rd σ) {n : ℕ} (hn : n < 34) (hgn : σ (.n (val% «verify_tables» "g_zc_n")) = gen ^ n) {S : KeccakState}
    (ht : rd.TokenOf (σ (.n (val% «verify_tables» "nxt[2]@3"))) S) :
    σ (.n (val% «verify_tables» "bus_target@3")) = σ (.n (val% «verify_tables» "nxt[0]@3")) ^ 11 * σ (.n (val% «verify_tables» "bus_table_total[0]")) + σ (.n (val% «verify_tables» "nxt[0]@3")) ^ 12 * σ (.n (val% «verify_tables» "bus_table_total[1]")) +
      σ (.n (val% «verify_tables» "nxt[0]@3")) ^ 13 * σ (.n (val% «verify_tables» "bus_table_total[2]")) ∧
    ∃ (xs pts : List E) (claimN : E) (SN : KeccakState),
      RunsTo (sumcheck (σ (.n (val% «verify_tables» "bus_target@3"))) 4 (List.replicate n none)) ⟨S, []⟩ xs (pts, claimN) ⟨SN, []⟩ ∧
      rd.TokenOf (σ (.n (val% «verify_tables» "sp"))) SN ∧
      ReadsAt rd (σ (.n (val% «verify_tables» "cursor@4")) * gen ^ 2) xs ∧ xs.length = 3 * n ∧ pts.length = n ∧
      σ (.n (val% «verify_tables» "cursor@5")) = σ (.n (val% «verify_tables» "cursor@4")) * gen ^ 2 * gen ^ (3 * n) ∧ σ (.n (val% «verify_tables» "claim")) = claimN ∧
      (∀ i < n, LoadHolds rd (σ (.n (val% «verify_tables» "chi"))) (n - 1 - i) (pts.getD i 0)) ∧
      (∀ j ≤ n, LoadHolds rd (σ (.n (val% «verify_tables» "zc_cprod"))) j ((pts.take j).prod)) ∧
      EqPrefix rd (σ (.n (val% «verify_tables» "zc_peq"))) 1 (σ (.n (val% «verify_tables» "chi"))) (σ (.n (val% «verify_tables» "zeta1"))) n := by
  have a1911 := h.atomAt 1911 (.const (.n (val% «verify_tables» "zc_xi_pows[0]")) (word 1 0)) (by decide +kernel)
  have a1912 := h.atomAt 1912 (.mul (.n (val% «verify_tables» "zc_xi_pows[1]")) (.n (val% «verify_tables» "zc_xi_pows[0]")) (.n (val% «verify_tables» "nxt[0]@3"))) (by decide +kernel)
  have a1913 := h.atomAt 1913 (.mul (.n (val% «verify_tables» "zc_xi_pows[2]")) (.n (val% «verify_tables» "zc_xi_pows[1]")) (.n (val% «verify_tables» "nxt[0]@3"))) (by decide +kernel)
  have a1914 := h.atomAt 1914 (.mul (.n (val% «verify_tables» "zc_xi_pows[3]")) (.n (val% «verify_tables» "zc_xi_pows[2]")) (.n (val% «verify_tables» "nxt[0]@3"))) (by decide +kernel)
  have a1915 := h.atomAt 1915 (.mul (.n (val% «verify_tables» "zc_xi_pows[4]")) (.n (val% «verify_tables» "zc_xi_pows[3]")) (.n (val% «verify_tables» "nxt[0]@3"))) (by decide +kernel)
  have a1916 := h.atomAt 1916 (.mul (.n (val% «verify_tables» "zc_xi_pows[5]")) (.n (val% «verify_tables» "zc_xi_pows[4]")) (.n (val% «verify_tables» "nxt[0]@3"))) (by decide +kernel)
  have a1917 := h.atomAt 1917 (.mul (.n (val% «verify_tables» "zc_xi_pows[6]")) (.n (val% «verify_tables» "zc_xi_pows[5]")) (.n (val% «verify_tables» "nxt[0]@3"))) (by decide +kernel)
  have a1918 := h.atomAt 1918 (.mul (.n (val% «verify_tables» "zc_xi_pows[7]")) (.n (val% «verify_tables» "zc_xi_pows[6]")) (.n (val% «verify_tables» "nxt[0]@3"))) (by decide +kernel)
  have a1919 := h.atomAt 1919 (.mul (.n (val% «verify_tables» "zc_xi_pows[8]")) (.n (val% «verify_tables» "zc_xi_pows[7]")) (.n (val% «verify_tables» "nxt[0]@3"))) (by decide +kernel)
  have a1920 := h.atomAt 1920 (.mul (.n (val% «verify_tables» "zc_xi_pows[9]")) (.n (val% «verify_tables» "zc_xi_pows[8]")) (.n (val% «verify_tables» "nxt[0]@3"))) (by decide +kernel)
  have a1921 := h.atomAt 1921 (.mul (.n (val% «verify_tables» "zc_xi_pows[10]")) (.n (val% «verify_tables» "zc_xi_pows[9]")) (.n (val% «verify_tables» "nxt[0]@3"))) (by decide +kernel)
  have a1922 := h.atomAt 1922 (.mul (.n (val% «verify_tables» "zc_xi_pows[11]")) (.n (val% «verify_tables» "zc_xi_pows[10]")) (.n (val% «verify_tables» "nxt[0]@3"))) (by decide +kernel)
  have a1923 := h.atomAt 1923 (.mul (.n (val% «verify_tables» "zc_xi_pows[12]")) (.n (val% «verify_tables» "zc_xi_pows[11]")) (.n (val% «verify_tables» "nxt[0]@3"))) (by decide +kernel)
  have a1924 := h.atomAt 1924 (.mul (.n (val% «verify_tables» "zc_xi_pows[13]")) (.n (val% «verify_tables» "zc_xi_pows[12]")) (.n (val% «verify_tables» "nxt[0]@3"))) (by decide +kernel)
  have a1925 := h.atomAt 1925 (.mul (.n (val% «verify_tables» "bus_target@1")) (.n (val% «verify_tables» "zc_xi_pows[11]")) (.n (val% «verify_tables» "bus_table_total[0]"))) (by decide +kernel)
  have a1926 := h.atomAt 1926 (.mul (.n (val% «verify_tables» "bus_target@2~0")) (.n (val% «verify_tables» "zc_xi_pows[12]")) (.n (val% «verify_tables» "bus_table_total[1]"))) (by decide +kernel)
  have a1927 := h.atomAt 1927 (.add (.n (val% «verify_tables» "bus_target@2")) (.n (val% «verify_tables» "bus_target@1")) (.n (val% «verify_tables» "bus_target@2~0"))) (by decide +kernel)
  have a1928 := h.atomAt 1928 (.mul (.n (val% «verify_tables» "bus_target@3~0")) (.n (val% «verify_tables» "zc_xi_pows[13]")) (.n (val% «verify_tables» "bus_table_total[2]"))) (by decide +kernel)
  have a1929 := h.atomAt 1929 (.add (.n (val% «verify_tables» "bus_target@3")) (.n (val% «verify_tables» "bus_target@2")) (.n (val% «verify_tables» "bus_target@3~0"))) (by decide +kernel)
  have a1932 := h.atomAt 1932 (.load (.n (val% «verify_tables» "nxt[2]@3")) (.n (val% «verify_tables» "zc_rounds")) 0) (by decide +kernel)
  have a1933 := h.atomAt 1933 (.const (.n (val% «verify_tables» "s63#0")) (word 4 0)) (by decide +kernel)
  have a1934 := h.atomAt 1934 (.mul (.n (val% «verify_tables» "s63#1")) (.n (val% «verify_tables» "cursor@4")) (.n (val% «verify_tables» "s63#0"))) (by decide +kernel)
  have a1935 := h.atomAt 1935 (.load (.n (val% «verify_tables» "s63#1")) (.n (val% «verify_tables» "zc_rounds")) 1) (by decide +kernel)
  have a1936 := h.atomAt 1936 (.load (.n (val% «verify_tables» "bus_target@3")) (.n (val% «verify_tables» "zc_rounds")) 2) (by decide +kernel)
  have a1937 := h.atomAt 1937 (.const (.n (val% «verify_tables» "s65#0")) (word 1 0)) (by decide +kernel)
  have a1938 := h.atomAt 1938 (.load (.n (val% «verify_tables» "s65#0")) (.n (val% «verify_tables» "zc_cprod")) 0) (by decide +kernel)
  have a1940 := h.atomAt 1940 (.const (.n (val% «verify_tables» "s67#0")) (word 1 0)) (by decide +kernel)
  have a1941 := h.atomAt 1941 (.add (.n (val% «verify_tables» "s67#1")) (.n (val% «verify_tables» "s67#0")) (.n (val% «verify_tables» "g_zc_n"))) (by decide +kernel)
  have a1942 := h.atomAt 1942 (.const (.n (val% «verify_tables» "s67#2")) (word 1 0)) (by decide +kernel)
  have a1944 := h.atomAt 1944 (.mul (.n (val% «verify_tables» "zc_last~0")) (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "g_zc_n"))) (by decide +kernel)
  have a1945 := h.atomAt 1945 (.mul (.n (val% «verify_tables» "zc_last~1")) (.n (val% «verify_tables» "zc_last~0")) (.n (val% «verify_tables» "g_zc_n"))) (by decide +kernel)
  have a1946 := h.atomAt 1946 (.mul (.n (val% «verify_tables» "zc_last")) (.n (val% «verify_tables» "zc_rounds")) (.n (val% «verify_tables» "zc_last~1"))) (by decide +kernel)
  have a1947 := h.atomAt 1947 (.load (.n (val% «verify_tables» "sp")) (.n (val% «verify_tables» "zc_last")) 0) (by decide +kernel)
  have a1948 := h.atomAt 1948 (.load (.n (val% «verify_tables» "cursor@5")) (.n (val% «verify_tables» "zc_last")) 1) (by decide +kernel)
  have a1949 := h.atomAt 1949 (.load (.n (val% «verify_tables» "claim")) (.n (val% «verify_tables» "zc_last")) 2) (by decide +kernel)
  have hloop := h.callIfAt 1943 (.n (val% «verify_tables» "s67#1")) fn_idx% «verify_tables_loop0» [.n (val% «verify_tables» "s67#2"), .n (val% «verify_tables» "g_zc_n"), .n (val% «verify_tables» "zc_rounds"),
      .n (val% «verify_tables» "tabs"), .n (val% «verify_tables» "zc_rk"), .n (val% «verify_tables» "zc_cprod")] (by decide +kernel)
  have hchain := h.callAt 1951 fn_idx% «eq_prefix_chain_rev» [.n (val% «verify_tables» "zc_peq"), .n (val% «verify_tables» "chi"), .n (val% «verify_tables» "zc_rk"), .n (val% «verify_tables» "zeta1"), .n (val% «verify_tables» "g_zc_n")] []
    (by decide +kernel)
  simp only [Atom.Holds] at a1911 a1912 a1913 a1914 a1915 a1916 a1917 a1918 a1919 a1920 a1921 a1922
  simp only [Atom.Holds] at a1923 a1924 a1925 a1926 a1927 a1928 a1929 a1932 a1933 a1934 a1935 a1936
  simp only [Atom.Holds] at a1937 a1938 a1940 a1941 a1942 a1944 a1945 a1946 a1947 a1948 a1949
  simp only [List.map_cons, List.map_nil] at hloop hchain
  obtain ⟨hC, hep⟩ : EqPrefixRev rd (σ (.n (val% «verify_tables» "zc_peq"))) (σ (.n (val% «verify_tables» "chi"))) (σ (.n (val% «verify_tables» "zc_rk"))) (σ (.n (val% «verify_tables» "zeta1"))) n := by
    have hm := (eq_prefix_chain_rev_holds rd _ _).mp hchain
    simp only [MeaningEqPrefixChainRev] at hm
    obtain ⟨-, -, n', hn', hn'v, hep⟩ := hm
    rw [hgn] at hn'v
    obtain rfl := gen_pow_inj (by omega) (by omega) hn'v
    exact hep
  refine ⟨by simp only [a1929, a1927, a1925, a1926, a1928, a1924, a1923, a1922, a1921, a1920, a1919, a1918, a1917, a1916, a1915, a1914, a1913, a1912,
    a1911, word_one]; ring, ?_⟩
  have hne : 0 < n → ∀ a b : E, a = 1 → b = a + gen ^ n → b ≠ 0 := by
    intro hn0 a b ha hb h0
    rw [hb, ha] at h0
    have := gen_pow_inj (by omega) (by omega)
      ((e_add_eq_zero_iff.mp h0).symm.trans (pow_zero gen).symm)
    omega
  have hB : ∀ j < n, L10B rd (σ (.n (val% «verify_tables» "zc_rounds"))) (σ (.n (val% «verify_tables» "tabs"))) (σ (.n (val% «verify_tables» "zc_rk"))) (σ (.n (val% «verify_tables» "zc_cprod"))) (gen ^ j) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · intro j hj; omega
    · have hr := hloop.2 (hne hn0 (σ (.n (val% «verify_tables» "s67#0"))) _ (by rw [a1940, word_one]) (by rw [a1941, hgn]))
      rw [a1942, word_one, hgn] at hr
      exact l10_loop hn0 (by omega) hr
  have h00 : LoadHolds rd (σ (.n (val% «verify_tables» "zc_rounds")) * gen ^ (3 * 0)) 0 (σ (.n (val% «verify_tables» "nxt[2]@3"))) := by
    rw [Nat.mul_zero, pow_zero, mul_one]; exact a1932
  have hcur0 : LoadHolds rd (σ (.n (val% «verify_tables» "zc_rounds")) * gen ^ (3 * 0)) 1 (σ (.n (val% «verify_tables» "cursor@4")) * gen ^ 2) := by
    rw [Nat.mul_zero, pow_zero, mul_one, ← word_four, ← a1933, ← a1934]
    exact a1935
  have hcl0 : LoadHolds rd (σ (.n (val% «verify_tables» "zc_rounds")) * gen ^ (3 * 0)) 2 (σ (.n (val% «verify_tables» "bus_target@3"))) := by
    rw [Nat.mul_zero, pow_zero, mul_one]; exact a1936
  obtain ⟨xs, pts, claimN, SN, tN, hrun, hxs, hxl, hpl, htN, hl0, hcurN, hclN, hchi⟩ :=
    l10_chain hf hrows (by omega) hB n le_rfl 0 (by omega) _ _ _ _ ht h00 hcur0 hcl0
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
