/-
  LeanVM.Guest.B1.Pcs.ClaimMem

  The loads `pcs_claim`'s forward condition asks, from a claim's honest memory.
-/

module

public import LeanVM.Guest.B1.Pcs.ClaimSem
public import LeanVM.Guest.B1.Pcs.ClaimRole
public import LeanVM.Guest.B1.Pcs.BytePlaced
import LeanVM.Guest.Memory.LowDef
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.Tower

/-!
# `pcs_claim`'s loads, from the honest memory

For a commitment and a claim of `2^n` words, on a memory defined below `2^16` that holds the
window table, the claim's record at `out`, and in `pcs_claim`'s own buffers the elements its pairs
pop, the tag's cells then the claim's, and the carries (`ClaimRole.lean`), the loads of the forward
condition hold (`ClaimLoads`): the range checks by the memory's low cells, the first cells and the
first carry as the body sums them (`head_cells`), the last cell of an even size and the record's
cells by the claim's layout (`layout_iff`, `claimOutCells_eq`).

* **`claimLoads_of_mem`**.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen kToNat)
open LeanPcs

@[expose] public section

/-- `g^16`, the bound of the range check of the size's selector. -/
theorem word_g16 : word 65536 0 = ofK (addressOfIndex 16) := by decide +kernel

/-- `g^17`, the bound of the range check of the pairs' count. -/
theorem word_g17 : word 131072 0 = ofK (addressOfIndex 17) := by decide +kernel

/-- `g^n` as `pcs_claim` computes it from the size's selector. -/
theorem gen_sel_mul {n : ℕ} (h16 : 16 ≤ n) : gen ^ (n - 16) * word 65536 0 = gen ^ n := by
  rw [word_g16, ← gen_pow_eq_ofK, ← pow_add]
  congr 1
  omega

/-- **The loads of `pcs_claim`'s forward condition, on the honest memory** of a commitment and a
claim of `2^n` words: the root's lanes `r0`, …, `r4`, the first element and the value at `out`,
and the hashes' words. The elements' buffer holds what the pairs pop: all the elements at an even
size, all but the value at an odd one. -/
theorem claimLoads_of_mem {rd : Reader} (hl : LowDef 16 rd) {tabs : E} (ht : WinTabs rd tabs)
    {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (commitment : Commitment) (claim : PcsClaim n)
    {out msg el carry : E} {r0 r1 r2 r3 r4 : ℕ}
    (hrs : rootNats commitment.root = [r0, r1, r2, r3, r4])
    (hout : ReadsAt rd out (claimRecOf n commitment claim).cells)
    (htag : ReadsAt rd msg claimTagCells)
    (hcells : ReadsAt rd (msg * gen ^ 2) (claimCells n commitment claim))
    (hel : ReadsAt rd el ((claimElements commitment claim).take (2 * (n / 2 + 1))))
    (hcar : ReadsAt rd carry (claimCarries n commitment claim)) {s0 s1 s2 k0 k1 k2 : E}
    (hw : claimHashWords (claimBytes ⟨n, 1⟩ commitment claim) = [s0, s1, s2, k0, k1, k2]) :
    ClaimLoads rd n tabs out el msg carry r0 r1 r2 r3 r4 commitment.oodValue claim.value k0 k1 k2
      s0 s1 s2 := by
  have hlt := rootNats_lt commitment.root
  rw [hrs] at hlt
  have h0 : r0 < 2 ^ 64 := hlt r0 (by simp)
  have h1 : r1 < 2 ^ 64 := hlt r1 (by simp)
  have h2 : r2 < 2 ^ 64 := hlt r2 (by simp)
  have h3 : r3 < 2 ^ 64 := hlt r3 (by simp)
  have h4 : r4 < 2 ^ 64 := hlt r4 (by simp)
  have hxs := length_claimElements commitment claim
  have hmean := meaningClaimHashes_words (claimBytes ⟨n, 1⟩ commitment claim)
  have htops : ∀ c ∈ claimHashWords (claimBytes ⟨n, 1⟩ commitment claim), c.limb 2 = 0 := by
    intro c hc
    simp only [claimHashWords, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Digest.limb2_cellN _ _ _
  rw [hw] at hmean htops
  have ts : s2.limb 2 = 0 := htops _ (by simp)
  have t0 : k0.limb 2 = 0 := htops _ (by simp)
  have t1 : k1.limb 2 = 0 := htops _ (by simp)
  have t2 : k2.limb 2 = 0 := htops _ (by simp)
  have hrec := claimOutCells_eq commitment claim hmean
  rw [← hrec, hrs] at hout
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ :=
    readsAt_claimOut.mp hout
  have hD : claimDigitsOf n commitment claim =
      claimDigits n [r0, r1, r2, r3, r4] (claimElements commitment claim) := by
    rw [claimDigitsOf, hrs]
  rw [claimCells, hD] at hcells
  rw [claimCarries, hD] at hcar
  have ev : (claimElements commitment claim)[n + 1]'(by rw [hxs]; omega) = claim.value := by
    simp [claimElements]
  have helk := loadHolds_of_take hel
  obtain ⟨c0, c1, cc, -, -, hev⟩ := (layout_iff h0 h1 h2 h3 h4 n
    (claimElements commitment claim) hxs hel (msg := msg) (carry := carry) (out := out) fun _ ↦ by
      rw [List.getD_eq_getElem _ _ (by rw [hxs]; omega), ev]
      exact g6).mpr ⟨hcells, hcar⟩
  obtain ⟨e0, e1, e2⟩ := head_cells h0 h1 h2 h3 h4 (n := n) (by omega)
    (claimElements commitment claim) (by rw [hxs]; omega)
  rw [← e0] at c0
  rw [← e1] at c1
  rw [← e2] at cc
  obtain ⟨hp0, hp1, hp2⟩ := rowAt_head (i := n - 16) (by omega)
  have hn : 16 + (n - 16) = n := by omega
  rw [hn] at hp0 hp1 hp2
  have hng := gen_sel_mul h16
  obtain ⟨an, bn, cn⟩ := rc_complete_low hl (K := 17) (by norm_num) (show n - 16 < 17 by omega)
  obtain ⟨ap, bp, cp⟩ := rc_complete_low hl (K := 18) (by norm_num) (show n / 2 + 1 < 18 by omega)
  have hone : IsInK (word 1 0) := isInK_word 1
  refine {
    hr0 := h0
    hr1 := h1
    hr2 := h2
    hr3 := h3
    hr4 := h4
    tag0 := (readsAt_claimTag.mp htag).1
    tag1 := (readsAt_claimTag.mp htag).2
    rcn := ⟨_, _, by rw [gen_pow_eq_ofK]; exact an, by rw [word_g16, gen_pow_eq_ofK]; exact bn,
      _, cn⟩
    out0 := g0
    out1 := g1
    out2 := g2
    out3 := g3
    out4 := g4
    nv := ?_
    cell0 := c0
    cell1 := c1
    carry0 := cc
    rcp := ⟨_, _, by rw [hp0, gen_pow_eq_ofK]; exact ap,
      by rw [hp0, word_g17, gen_pow_eq_ofK]; exact bp, _, cp⟩
    inK19 := isInK_add hone (hp0 ▸ gen_pow_isInK _)
    inK22 := isInK_add (hp1 ▸ isInK_word _) hone
    even := ?_
    el0 := helk 0 (by rw [hxs]; omega) (by omega)
    out5 := g5
    tops := ts
    topk0 := t0
    topk1 := t1
    topk2 := t2
    out7 := g7
    out8 := g8
    out9 := g9
    out10 := g10
    out11 := ?_
    out12 := g12
    out13 := ?_
    out14 := g14
    inK28 := isInK_add hone (hng ▸ gen_pow_isInK _) }
  · rw [hng, loadHolds_mul_gen_pow, word_eOfNat]
    exact ht n (lt_of_le_of_lt h32 (by decide))
  · intro hne
    rw [hp1, word_one] at hne
    have hpar : n % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · exact h
      · exact absurd ((parity_word n).mpr h) hne
    obtain ⟨v, hv1, hv2⟩ := hev hpar
    rw [hp0, hp2, hng]
    refine ⟨v, (loadHolds_mul_gen_pow rd carry _ 0 v).mpr hv1,
      (loadHolds_mul_gen_pow rd msg _ 2 v).mpr hv2, ?_, g6⟩
    rw [loadHolds_mul_gen_pow, ← ev]
    exact helk (n + 1) (by rw [hxs]; omega) (by omega)
  · rw [word_y_inv, split_hi t0]
    exact g11
  · rw [word_y_inv, split_hi t1]
    exact g13

end
end LeanVM.Guest.B1.Pcs
