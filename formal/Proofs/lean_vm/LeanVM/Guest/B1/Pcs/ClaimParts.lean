/-
  LeanVM.Guest.B1.Pcs.ClaimParts

  What `pcs_claim`'s placed lemma takes of a claim's honest words: its hints, its hashes' calls,
  the words of its observed values, and the pieces of its buffers its callees read.
-/

module

public import LeanVM.Guest.B1.Pcs.ClaimMem
public import LeanVM.Guest.B1.Pcs.ClaimKids
public import LeanVM.Guest.B1.Pcs.HashPlaced
public import LeanVM.Guest.B1.Pcs.GluedLeaves
public import LeanVM.Guest.B1.VerifySub.H.SubOf
public import LeanVM.Protocol.Pcs.Claim
import LeanVM.Facts.Lanes
import LeanVM.Guest.Value.FieldBits
import LeanVM.Protocol.Pcs.Shake
import LeanVM.Protocol.Pcs.OpenPruned

/-!
# The parts of a claim's honest memory

* `claimHints_eq`: a claim's hints are its root's lanes, then its elements;
* `rowAt_tail`, `claim_keccak_placed`, `claim_shake_placed`: the two hashes of a claim, placed, at
  the words of the size's row;
* `claim_ptrs`, `claim_conds`, `claim_ood_words`, `claim_ood_input`: the words of `pcs_claim`'s
  observed values, as pointers, powers and the cells of the out-of-domain input;
* `claim_pairs`, `claim_odd`: the cells and carries the pairs' loop and `pcs_odd_value` write;
* `claimSizes`, `claimOwnBufs`, `claimLay`, `claimLay_sub`: `pcs_claim`'s three buffers and the
  slices its callees read, of them and of the caller's record;
* `region_subs`, `memL_subs`: a callee's words, slices of the buffers and of the caller's words,
  then the caller's words.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.Memory LeanVM.Guest.B1 LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Bytes)
open LeanVM.Protocol.Verifier (gen kToNat)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr SubOf subOf_self subOf_memL subOf_region subOf_sub subOf_take
  subOf_mid)
open LeanPcs

@[expose] public section

/-! ## The hints -/

/-- Lane `i` of a root, read off a claim's bytes. -/
theorem claim_root_lane (v nb : UInt8) (root : Digest320) (rest : Bytes) {i : ℕ} (hi : i < 5) :
    LeanVM.Guest.Prover.lowBytesWord
        (((v :: nb :: (digestBytes root ++ rest)).drop (2 + 8 * i)).take 8) =
      word ((rootNats root).getD i 0) 0 := by
  have e1 : (v :: nb :: (digestBytes root ++ rest)).drop (2 + 8 * i) =
      (digestBytes root ++ rest).drop (8 * i) := by
    rw [show 2 + 8 * i = 8 * i + 1 + 1 by omega, List.drop_succ_cons, List.drop_succ_cons]
  have hlen : 8 * i ≤ (digestBytes root).length := by
    rw [LeanPcs.digestBytes_length]
    omega
  obtain ⟨w, ws, hw⟩ : ∃ w ws, root.toList.drop i = w :: ws := by
    rcases h : root.toList.drop i with _ | ⟨w, ws⟩
    · have hl := congrArg List.length h
      simp only [List.length_drop, Vector.length_toList, List.length_nil] at hl
      omega
    · exact ⟨w, ws, rfl⟩
  have hwi : root.toList[i]? = some w := by
    rw [← List.head?_drop]
    simp only [hw, List.head?_cons]
  have e2 : (rootNats root).getD i 0 = w.toNat := by
    simp [rootNats, List.getD_eq_getElem?_getD, hwi]
  rw [e1, List.drop_append_of_le_length hlen, LeanPcs.digestBytes, drop_flatMap_wordBytes, hw,
    List.flatMap_cons, List.append_assoc, List.take_left' (wordBytes_length w), e2, word_toNat]
  show ofK (K.ofLane (littleEndianLane (wordBytes w) 0)) = _
  rw [← List.append_nil (wordBytes w), littleEndianLane_wordBytes_append]

/-- Element `k`, read off a claim's bytes. -/
theorem claim_elem_at (v nb : UInt8) (root : Digest320) (xs : List E) {k : ℕ}
    (hk : k < xs.length) :
    elementOfBytes
        (((v :: nb :: (digestBytes root ++ xs.flatMap elementBytes)).drop (42 + 24 * k)).take 24) =
      xs[k] := by
  have e1 : (v :: nb :: (digestBytes root ++ xs.flatMap elementBytes)).drop (42 + 24 * k) =
      (xs.flatMap elementBytes).drop (24 * k) := by
    rw [show 42 + 24 * k = (digestBytes root).length + 24 * k + 1 + 1 by
      rw [LeanPcs.digestBytes_length]; omega, List.drop_succ_cons, List.drop_succ_cons,
      ← List.drop_drop, List.drop_left]
  rw [e1]
  exact elementAt_flatMap xs k hk

/-- **A claim's hints**: its root's five lanes, an entry, then its elements, an entry each. -/
theorem claimHints_eq (n : ℕ) (commitment : Commitment) (claim : PcsClaim n) :
    LeanVM.Guest.Prover.pcsClaimHints n (claimBytes ⟨n, 1⟩ commitment claim) =
      ("pcs_root", (rootNats commitment.root).map (word · 0)) ::
        (claimElements commitment claim).map fun x ↦ ("pcs_elem", [x]) := by
  rw [LeanVM.Guest.Prover.pcsClaimHints, claimBytes_eq]
  refine congrArg₂ List.cons (congrArg (Prod.mk "pcs_root") ?_) ?_
  · refine List.ext_getElem (by simp [length_rootNats]) fun i h1 h2 ↦ ?_
    have hi : i < 5 := by simpa using h1
    simp only [List.getElem_map, List.getElem_range]
    rw [claim_root_lane _ _ _ _ hi,
      List.getD_eq_getElem _ _ (by rw [length_rootNats]; exact hi)]
  · refine List.ext_getElem (by simp [length_claimElements]) fun k h1 h2 ↦ ?_
    have hk : k < (claimElements commitment claim).length := by simpa using h2
    simp only [List.getElem_map, List.getElem_range]
    exact congrArg (fun x ↦ ("pcs_elem", [x])) (claim_elem_at _ _ _ _ hk)

/-! ## The hashes -/

private theorem tag32_len : (tag32 claimTag).length = 32 := by decide +kernel

/-- **The last seven words of a size's row**: the block pairs and tails of the two hashes, and
their pads. -/
theorem rowAt_tail {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {b : Bytes}
    (hb : b.length = 90 + 24 * n) :
    rowAt (n - 16) 3 = gen ^ (claimWhole n / 2) ∧ rowAt (n - 16) 4 = gen ^ claimSel n ∧
      rowAt (n - 16) 5 = gen ^ (claimShakeWhole n / 2) ∧
      rowAt (n - 16) 6 = gen ^ claimShakeSel n ∧
      rowAt (n - 16) 7 = counterPad (tag32 claimTag ++ b).length 0 ∧
      rowAt (n - 16) 8 = counterPad (tag32 claimTag ++ b).length 1 ∧
      rowAt (n - 16) 9 = byteCell b.length 0x1F := by
  obtain ⟨i, rfl⟩ : ∃ i, n = 16 + i := ⟨n - 16, by omega⟩
  have h := claimShape_words h16 h32 hb
  rw [← rowAt_shape (i := i) (by omega)] at h
  rw [Nat.add_sub_cancel_left]
  simpa only [List.drop_succ_cons, List.drop_zero, List.cons.injEq, and_true] using h

theorem length_claimCells {n : ℕ} (commitment : Commitment) (claim : PcsClaim n) :
    (claimCells n commitment claim).length = (11 + 3 * n) / 2 + 1 :=
  length_cellsOfDigits _ _

theorem length_claimMsg {n : ℕ} (commitment : Commitment) (claim : PcsClaim n) :
    (claimTagCells ++ claimCells n commitment claim).length = (11 + 3 * n) / 2 + 3 := by
  rw [List.length_append, length_claimCells]
  show 2 + _ = _
  omega

theorem length_claimCarries {n : ℕ} (commitment : Commitment) (claim : PcsClaim n) :
    (claimCarries n commitment claim).length = n / 2 + 1 + 1 := by
  rw [claimCarries, length_carryCells]

/-- **A claim's Keccak-256 hashes, placed**, at the words of the size's row, the tag's cells then
the claim's an entry of the caller's words. -/
theorem claim_keccak_placed {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (commitment : Commitment)
    (claim : PcsClaim n) {s0 s1 s2 k0 k1 k2 : E}
    (hw : claimHashWords (claimBytes ⟨n, 1⟩ commitment claim) = [s0, s1, s2, k0, k1, k2])
    (msgE : ℕ) (L : Layout) (hmsg : (msgE, claimTagCells ++ claimCells n commitment claim) ∈ L) :
    PlacedAt fn_idx% «pcs_keccak» L
      [ptr msgE, rowAt (n - 16) 3, rowAt (n - 16) 4, rowAt (n - 16) 7, rowAt (n - 16) 8]
      (Returns [k0, k1, k2]) (.leaf fn_idx% «pcs_keccak» [(1, (122 + 24 * n) / 136 / 2)]) [] := by
  have hb : (claimBytes ⟨n, 1⟩ commitment claim).length = 90 + 24 * n :=
    claimBytes_length ⟨n, 1⟩ commitment claim
  obtain ⟨e3, e4, -, -, e7, e8, -⟩ := rowAt_tail h16 h32 hb
  obtain ⟨hK, hKl, -⟩ := claimShape_ok h16 h32
  have hD : (tag32 claimTag ++ claimBytes ⟨n, 1⟩ commitment claim).length = 122 + 24 * n := by
    rw [List.length_append, tag32_len, hb]
    omega
  simp only [claimHashWords, List.cons.injEq, and_true] at hw
  obtain ⟨-, -, -, rfl, rfl, rfl⟩ := hw
  rw [e3, e4, e7, e8]
  exact pcs_keccak_counter_placed (by rw [hD]; exact hK)
    (by simp only [claimWhole, pcsMaxBlockPairs]; omega)
    (by
      rw [List.length_append, length_cellsOfDigits, hKl]
      simp [claimTagCells, claimLast]
      omega)
    (fun c hm ↦ (List.mem_append.mp hm).elim (claimTagCells_tops c) (cellsOfDigits_limb2 _ _ c))
    (claim_holdsBytes (claimCells_holdsBytes (by omega) commitment claim)
      (by rw [hb, length_cellsOfDigits]; omega))
    msgE L hmsg

/-- **A claim's SHAKE256 hash, placed**, at the words of the size's row, the claim's cells an
entry of the caller's words. -/
theorem claim_shake_placed {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (commitment : Commitment)
    (claim : PcsClaim n) {s0 s1 s2 k0 k1 k2 : E}
    (hw : claimHashWords (claimBytes ⟨n, 1⟩ commitment claim) = [s0, s1, s2, k0, k1, k2])
    (cellsE : ℕ) (L : Layout) (hmsg : (cellsE, claimCells n commitment claim) ∈ L) :
    PlacedAt fn_idx% «pcs_shake» L
      [ptr cellsE, rowAt (n - 16) 5, rowAt (n - 16) 6, rowAt (n - 16) 9]
      (Returns [s0, s1, s2]) (.leaf fn_idx% «pcs_shake» [(1, (90 + 24 * n) / 136 / 2)]) [] := by
  have hb : (claimBytes ⟨n, 1⟩ commitment claim).length = 90 + 24 * n :=
    claimBytes_length ⟨n, 1⟩ commitment claim
  obtain ⟨-, -, e5, e6, -, -, e9⟩ := rowAt_tail h16 h32 hb
  obtain ⟨-, -, hS, hSl, -⟩ := claimShape_ok h16 h32
  simp only [claimHashWords, List.cons.injEq, and_true] at hw
  obtain ⟨rfl, rfl, rfl, -, -, -⟩ := hw
  rw [e5, e6, e9]
  exact pcs_shake_sponge_placed (by rw [hb]; exact hS)
    (by simp only [claimShakeWhole, pcsMaxBlockPairs]; omega)
    (by rw [length_cellsOfDigits, hSl]; rfl)
    (cellsOfDigits_limb2 _ _) (claimCells_holdsBytes (by omega) commitment claim) cellsE L hmsg

/-! ## The observed values' words -/

/-- **`pcs_claim`'s pointers and powers**: the loops' start and bounds, the pointers into its
buffers `el` (at `B`), `msg` (at `M`) and `carry` (at `C`), and the pointer of the value's cell of
the record (at `O`), as the body computes them. -/
theorem claim_ptrs {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (B M C O : ℕ) :
    word 1 0 = gen ^ 0 ∧ rowAt (n - 16) 0 = gen ^ (n / 2 + 1) ∧
      ptr M * word 4 0 = ptr (M + 2) ∧
      ptr O * word 64 0 = ptr (O + 6) ∧
      ptr C * rowAt (n - 16) 0 = ptr (C + (n / 2 + 1)) ∧
      ptr M * rowAt (n - 16) 2 = ptr (M + (11 + 3 * n) / 2) ∧
      ptr B * (gen ^ (n - 16) * word 65536 0) = ptr (B + n) ∧
      gen ^ (n - 16) * word 65536 0 = gen ^ n := by
  have hs := gen_sel_mul h16
  obtain ⟨i, rfl⟩ : ∃ i, n = 16 + i := ⟨n - 16, by omega⟩
  obtain ⟨p0, -, p2⟩ := rowAt_head (i := i) (by omega)
  rw [Nat.add_sub_cancel_left] at hs ⊢
  refine ⟨by rw [word_one, pow_zero], p0, ?_, ?_, ?_, ?_, ?_, hs⟩
  · rw [show word 4 0 = gen ^ 2 from word_two_pow (a := 2) (by norm_num), ← VerifySub.ptr_add]
  · rw [show word 64 0 = gen ^ 6 from word_two_pow (a := 6) (by norm_num), ← VerifySub.ptr_add]
  · rw [p0, ← VerifySub.ptr_add]
  · rw [p2, ← VerifySub.ptr_add]
  · rw [hs, ← VerifySub.ptr_add]

/-- A nonzero power of `g` is not one. -/
theorem word_one_add_pow_ne {m : ℕ} (h0 : 0 < m) (hm : m < 2 ^ 64 - 1) :
    word 1 0 + gen ^ m ≠ 0 := fun h ↦ by
  rw [word_one, e_add_eq_zero_iff] at h
  have := (gen_pow_eq_one_iff hm).mp h.symm
  omega

/-- **`pcs_claim`'s conditions**: both loops run, and the branch's condition vanishes exactly at
an odd size. -/
theorem claim_conds {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) :
    word 1 0 + rowAt (n - 16) 0 ≠ 0 ∧ word 1 0 + gen ^ (n - 16) * word 65536 0 ≠ 0 ∧
      (rowAt (n - 16) 1 + word 1 0 = 0 ↔ n % 2 = 1) := by
  have hs := gen_sel_mul h16
  obtain ⟨i, rfl⟩ : ∃ i, n = 16 + i := ⟨n - 16, by omega⟩
  obtain ⟨p0, p1, -⟩ := rowAt_head (i := i) (by omega)
  rw [Nat.add_sub_cancel_left] at hs ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [p0]
    exact word_one_add_pow_ne (by omega) (by omega)
  · rw [hs]
    exact word_one_add_pow_ne (by omega) (by omega)
  · rw [p1, word_one]
    exact parity_word _

/-- **The four words of the out-of-domain input**, the last four of `pcs_claim`'s observed
values, are the cells of its bytes. -/
theorem claim_ood_words {r0 r1 r2 r3 r4 : ℕ} (h0 : r0 < 2 ^ 64) (h1 : r1 < 2 ^ 64)
    (h2 : r2 < 2 ^ 64) (h3 : r3 < 2 ^ 64) (h4 : r4 < 2 ^ 64) {n : ℕ} (hn : n < 256)
    (tabs out el msg carry : E) :
    (claimObsW n tabs out el msg carry r0 r1 r2 r3 r4).getD 31 0 =
        cellAt (oodDigits n [r0, r1, r2, r3, r4]) 0 ∧
      (claimObsW n tabs out el msg carry r0 r1 r2 r3 r4).getD 32 0 =
        cellAt (oodDigits n [r0, r1, r2, r3, r4]) 1 ∧
      (claimObsW n tabs out el msg carry r0 r1 r2 r3 r4).getD 33 0 =
        cellAt (oodDigits n [r0, r1, r2, r3, r4]) 2 ∧
      (claimObsW n tabs out el msg carry r0 r1 r2 r3 r4).getD 34 0 =
        cellAt (oodDigits n [r0, r1, r2, r3, r4]) 3 := by
  have h := ood_cells h0 h1 h2 h3 h4 hn
  rw [show cellsOfDigits (oodDigits n [r0, r1, r2, r3, r4]) 4 =
    [cellAt (oodDigits n [r0, r1, r2, r3, r4]) 0, cellAt (oodDigits n [r0, r1, r2, r3, r4]) 1,
      cellAt (oodDigits n [r0, r1, r2, r3, r4]) 2,
      cellAt (oodDigits n [r0, r1, r2, r3, r4]) 3] from rfl] at h
  simp only [List.cons.injEq, and_true] at h
  exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

/-- **The four words hold the out-of-domain input**, then zeros, and their top limbs are zero. -/
theorem claim_ood_input {n : ℕ} (hn : n < 256) (root : Digest320) {r0 r1 r2 r3 r4 : ℕ}
    (hrs : rootNats root = [r0, r1, r2, r3, r4]) :
    cellsBytes [cellAt (oodDigits n [r0, r1, r2, r3, r4]) 0,
        cellAt (oodDigits n [r0, r1, r2, r3, r4]) 1, cellAt (oodDigits n [r0, r1, r2, r3, r4]) 2,
        cellAt (oodDigits n [r0, r1, r2, r3, r4]) 3] = oodInput n root ++ List.replicate 11 0 ∧
      ((cellAt (oodDigits n [r0, r1, r2, r3, r4]) 0).limb 2 = 0 ∧
        (cellAt (oodDigits n [r0, r1, r2, r3, r4]) 1).limb 2 = 0 ∧
        (cellAt (oodDigits n [r0, r1, r2, r3, r4]) 2).limb 2 = 0 ∧
        (cellAt (oodDigits n [r0, r1, r2, r3, r4]) 3).limb 2 = 0) := by
  have h := oodCells_bytes hn root
  rw [hrs] at h
  exact ⟨h, rfl, rfl, rfl, rfl⟩

/-! ## The cells the callees write -/

section Cells

variable {n : ℕ} (commitment : Commitment) (claim : PcsClaim n) {r0 r1 r2 r3 r4 : ℕ}
  (hrs : rootNats commitment.root = [r0, r1, r2, r3, r4])

include hrs

theorem claimDigitsOf_eq : claimDigitsOf n commitment claim =
    claimDigits n [r0, r1, r2, r3, r4] (claimElements commitment claim) := by
  rw [claimDigitsOf, hrs]

/-- **The cells and carries of the pairs' loop**: pair `j`'s three cells, from the claim's third,
and its next carry, of its two elements and its carry. -/
theorem claim_pairs : ∀ j < n / 2 + 1,
    (((claimCells n commitment claim).drop 2).take (3 * (n / 2 + 1))).getD (3 * j) 0 =
        (claimCarries n commitment claim).getD j 0 + word 0 1 * word (2 ^ 16 *
          pNat (((claimElements commitment claim).take (2 * (n / 2 + 1))).getD (2 * j) 0)) 0 ∧
      (((claimCells n commitment claim).drop 2).take (3 * (n / 2 + 1))).getD (3 * j + 1) 0 =
        Sig.cellOf (qNat (((claimElements commitment claim).take (2 * (n / 2 + 1))).getD (2 * j) 0))
          (rNat (((claimElements commitment claim).take (2 * (n / 2 + 1))).getD (2 * j) 0)) ∧
      (((claimCells n commitment claim).drop 2).take (3 * (n / 2 + 1))).getD (3 * j + 2) 0 =
        Sig.cellOf
          (sNat (((claimElements commitment claim).take (2 * (n / 2 + 1))).getD (2 * j) 0) +
            2 ^ 16 *
              pNat (((claimElements commitment claim).take (2 * (n / 2 + 1))).getD (2 * j + 1) 0))
          (qNat (((claimElements commitment claim).take (2 * (n / 2 + 1))).getD (2 * j + 1) 0)) ∧
      (claimCarries n commitment claim).getD (j + 1) 0 =
        Sig.cellOf
          (rNat (((claimElements commitment claim).take (2 * (n / 2 + 1))).getD (2 * j + 1) 0))
          (sNat
            (((claimElements commitment claim).take (2 * (n / 2 + 1))).getD (2 * j + 1) 0)) := by
  intro j hj
  have hlt := rootNats_lt commitment.root
  rw [hrs] at hlt
  have hxs := length_claimElements commitment claim
  obtain ⟨p1, p2, p3, p4⟩ := pair_cells (hlt r0 (by simp)) (hlt r1 (by simp)) (hlt r2 (by simp))
    (hlt r3 (by simp)) (hlt r4 (by simp)) n (claimElements commitment claim) (j := j)
    (by omega)
  have hw : ((claimCells n commitment claim).drop 2).take (3 * (n / 2 + 1)) =
      (List.range (3 * (n / 2 + 1))).map fun i ↦
        cellAt (claimDigitsOf n commitment claim) (2 + i) := by
    rw [claimCells, cellsOfDigits_eq]
    exact slice_map_range _ (by omega)
  have hc : claimCarries n commitment claim =
      (List.range (n / 2 + 1 + 1)).map (carryCell (claimDigitsOf n commitment claim)) := rfl
  have hx : ∀ k, k < 2 * (n / 2 + 1) → ∀ hk : k < (claimElements commitment claim).length,
      ((claimElements commitment claim).take (2 * (n / 2 + 1))).getD k 0 =
        (claimElements commitment claim)[k] := fun k h1 hk ↦ by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_take]; omega), List.getElem_take]
  have e0 := getD_map_range (fun i ↦ cellAt (claimDigitsOf n commitment claim) (2 + i))
    (n := 3 * (n / 2 + 1)) (t := 3 * j) (by omega)
  have e1 := getD_map_range (fun i ↦ cellAt (claimDigitsOf n commitment claim) (2 + i))
    (n := 3 * (n / 2 + 1)) (t := 3 * j + 1) (by omega)
  have e2 := getD_map_range (fun i ↦ cellAt (claimDigitsOf n commitment claim) (2 + i))
    (n := 3 * (n / 2 + 1)) (t := 3 * j + 2) (by omega)
  have c0 := getD_map_range (carryCell (claimDigitsOf n commitment claim)) (n := n / 2 + 1 + 1)
    (t := j) (by omega)
  have c1 := getD_map_range (carryCell (claimDigitsOf n commitment claim)) (n := n / 2 + 1 + 1)
    (t := j + 1) (by omega)
  rw [hw, hc, e0, e1, e2, c0, c1, hx (2 * j) (by omega) (by omega),
    hx (2 * j + 1) (by omega) (by omega), claimDigitsOf_eq commitment claim hrs,
    show 2 + (3 * j + 1) = 3 + 3 * j by omega, show 2 + (3 * j + 2) = 4 + 3 * j by omega]
  exact ⟨p1.symm, p2.symm, p3.symm, p4.symm⟩

omit hrs in
/-- The value of a claim is its last element. -/
theorem claimElements_drop : (claimElements commitment claim).drop (n + 1) = [claim.value] := by
  show ((commitment.oodValue :: claim.point.toList) ++ [claim.value]).drop (n + 1) = _
  exact List.drop_left' (by simp)

omit hrs in
/-- The point of a claim is its elements after the first. -/
theorem claimElements_point :
    ((claimElements commitment claim).drop 1).take n = claim.point.toList := by
  show (claim.point.toList ++ [claim.value]).take n = claim.point.toList
  exact List.take_left' (by simp)

omit hrs in
/-- The point of a claim is among the elements the pairs pop, after the first. -/
theorem claimElements_take_point :
    (((claimElements commitment claim).take (2 * (n / 2 + 1))).drop 1).take n =
      claim.point.toList := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), claimElements_point]

omit hrs in
/-- The pairs pop all the elements at an even size, all but the value at an odd one. -/
theorem length_claimElements_take :
    ((claimElements commitment claim).take (2 * (n / 2 + 1))).length = 2 * (n / 2 + 1) := by
  rw [List.length_take, length_claimElements]
  omega

omit hrs in
/-- The value's cell of a claim's record. -/
theorem claimRec_value :
    (claimRecOf n commitment claim).cells =
      (digestLanes commitment.root ++ [commitment.oodValue]) ++ [claim.value] ++
        (digestEven (claimRecOf n commitment claim).seed ++
          digestLanes (claimRecOf n commitment claim).hash) := by
  rw [ClaimRec.cells]
  show digestLanes commitment.root ++ [commitment.oodValue, claim.value] ++ digestEven _ ++
    digestLanes _ = _
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- **The last three cells of a claim of an odd size**, as `pcs_odd_value` writes them from the
last carry and the value. -/
theorem claim_odd (hodd : n % 2 = 1) :
    ((claimCells n commitment claim).drop (2 + 3 * (n / 2 + 1))).take 3 =
      [carryCell (claimDigitsOf n commitment claim) (n / 2 + 1) +
          word 0 1 * word (2 ^ 16 * pNat claim.value) 0,
        Sig.cellOf (qNat claim.value) (rNat claim.value), word (sNat claim.value) 0] := by
  have hlt := rootNats_lt commitment.root
  rw [hrs] at hlt
  have hxs := length_claimElements commitment claim
  obtain ⟨q1, q2, q3⟩ := odd_cells (hlt r0 (by simp)) (hlt r1 (by simp)) (hlt r2 (by simp))
    (hlt r3 (by simp)) (hlt r4 (by simp)) n (claimElements commitment claim) (p := n / 2 + 1)
    (by omega)
  have hv : ∀ (k : ℕ) (hk : k < (claimElements commitment claim).length), k = n + 1 →
      (claimElements commitment claim)[k] = claim.value := by
    rintro k hk rfl
    have hd : ((claimElements commitment claim).drop (n + 1))[0]? = some claim.value := by
      rw [claimElements_drop]
      rfl
    rw [List.getElem?_drop, Nat.add_zero] at hd
    obtain ⟨_, h⟩ := List.getElem?_eq_some_iff.mp hd
    exact h
  rw [hv _ _ (by omega)] at q1 q2 q3
  rw [claimCells, cellsOfDigits_eq, slice_map_range _ (by omega),
    claimDigitsOf_eq commitment claim hrs, q1, q2, q3]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, Nat.add_zero]
  rw [show 2 + 3 * (n / 2 + 1) + 1 = 3 + 3 * (n / 2 + 1) by omega,
    show 2 + 3 * (n / 2 + 1) + 2 = 4 + 3 * (n / 2 + 1) by omega]

end Cells

/-! ## The buffers and their slices -/

/-- The sizes of `pcs_claim`'s three buffers: the elements, the message and the carries. -/
def claimSizes : List ℕ :=
  [guest_const% PCS_ELEMS_CAP, guest_const% PCS_MSG_CELLS, guest_const% PCS_PAIRS_CAP + 1]

/-- **What `pcs_claim`'s buffers hold**: the elements its pairs pop (all the claim's at an even
size, all but the value at an odd one), the tag's cells then the claim's, and the carries. -/
def claimOwnBufs {n : ℕ} (commitment : Commitment) (claim : PcsClaim n) : List (List E) :=
  [(claimElements commitment claim).take (2 * (n / 2 + 1)),
    claimTagCells ++ claimCells n commitment claim, claimCarries n commitment claim]

/-- **The slices its callees read, of `pcs_claim`'s buffers, at `B`, and of the caller's record,
at `outE`**: the pairs' elements, cells and carries, the message, the claim's cells, the point,
and, at an odd size (`b`), the record's value cell, the last carry and the last three cells. -/
noncomputable def claimLay (b : Bool) {n : ℕ} (commitment : Commitment) (claim : PcsClaim n)
    (B outE : ℕ) : Layout :=
  [(B, (claimElements commitment claim).take (2 * (n / 2 + 1))),
    (B + 34 + 2 + 2, ((claimCells n commitment claim).drop 2).take (3 * (n / 2 + 1))),
    (B + 34 + 56, claimCarries n commitment claim),
    (B + 34, claimTagCells ++ claimCells n commitment claim),
    (B + 34 + 2, claimCells n commitment claim),
    (B + 1, claim.point.toList)] ++
  bif b then [(outE + 6, [claim.value]),
    (B + 34 + 56 + (n / 2 + 1), [carryCell (claimDigitsOf n commitment claim) (n / 2 + 1)]),
    (B + 34 + (11 + 3 * n) / 2, [carryCell (claimDigitsOf n commitment claim) (n / 2 + 1) +
        word 0 1 * word (2 ^ 16 * pNat claim.value) 0,
      Sig.cellOf (qNat claim.value) (rNat claim.value), word (sNat claim.value) 0])] else []

/-- A slice of a slice, by its offset and its length. -/
theorem subOf_drop_take {L : Layout} {e : ℕ} {xs : List E} (h : SubOf L (e, xs)) (off k : ℕ)
    (hl : off + k ≤ xs.length) : SubOf L (e + off, (xs.drop off).take k) :=
  subOf_sub h off _ (by rw [List.length_take, List.length_drop]; omega)
    (by rw [List.length_take]; exact List.take_eq_take_min)

/-- **The callees' slices lie in `pcs_claim`'s buffers or in the caller's words**, which hold the
claim's record at `outE`. -/
theorem claimLay_sub {n : ℕ} (b : Bool) (hb : b = true → n % 2 = 1) (commitment : Commitment)
    (claim : PcsClaim n) {r0 r1 r2 r3 r4 : ℕ}
    (hrs : rootNats commitment.root = [r0, r1, r2, r3, r4]) (B : ℕ) {outE : ℕ} {Lin : Layout}
    (hout : (outE, (claimRecOf n commitment claim).cells) ∈ Lin) :
    ∀ q ∈ claimLay b commitment claim B outE,
      SubOf (bufL B claimSizes (claimOwnBufs commitment claim)) q ∨ SubOf Lin q := by
  have hxs := length_claimElements_take commitment claim
  have hlc := length_claimCells commitment claim
  have hlk := length_claimCarries commitment claim
  have hE : (B, (claimElements commitment claim).take (2 * (n / 2 + 1))) ∈
      bufL B claimSizes (claimOwnBufs commitment claim) := mem_bufL_head _ _ _ _ _
  have hM : (B + 34, claimTagCells ++ claimCells n commitment claim) ∈
      bufL B claimSizes (claimOwnBufs commitment claim) := mem_bufL_tail (mem_bufL_head _ _ _ _ _)
  have hC : (B + 34 + 56, claimCarries n commitment claim) ∈
      bufL B claimSizes (claimOwnBufs commitment claim) :=
    mem_bufL_tail (mem_bufL_tail (mem_bufL_head _ _ _ _ _))
  have hcells : SubOf (bufL B claimSizes (claimOwnBufs commitment claim))
      (B + 34 + 2, claimCells n commitment claim) :=
    subOf_mid (P := claimTagCells) (X := claimCells n commitment claim) (R := [])
      (by rw [List.append_nil]; exact hM)
  intro q hq
  simp only [claimLay, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with (rfl | rfl | rfl | rfl | rfl | rfl) | hq
  · exact Or.inl (subOf_self hE)
  · exact Or.inl (subOf_drop_take hcells 2 _ (by omega))
  · exact Or.inl (subOf_self hC)
  · exact Or.inl (subOf_self hM)
  · exact Or.inl hcells
  · have h := subOf_drop_take (subOf_self hE) 1 n (by omega)
    rw [claimElements_take_point] at h
    exact Or.inl h
  · cases b with
    | false => simp at hq
    | true =>
      have hodd := hb rfl
      simp only [Bool.cond_true, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · rw [claimRec_value] at hout
        have h := subOf_mid hout
        rw [show (digestLanes commitment.root ++ [commitment.oodValue]).length = 6 by
          simp [digestLanes]] at h
        exact Or.inr h
      · have h := subOf_drop_take (subOf_self hC) (n / 2 + 1) 1 (by omega)
        rw [show ((claimCarries n commitment claim).drop (n / 2 + 1)).take 1 =
          [carryCell (claimDigitsOf n commitment claim) (n / 2 + 1)] from
            slice_map_range _ (len := n / 2 + 1 + 1) (by omega)] at h
        exact Or.inl h
      · have h := subOf_drop_take hcells (2 + 3 * (n / 2 + 1)) 3 (by omega)
        rw [claim_odd commitment claim hrs hodd,
          show B + 34 + 2 + (2 + 3 * (n / 2 + 1)) = B + 34 + (11 + 3 * n) / 2 by omega] at h
        exact Or.inl h

/-- **Words that are slices of the buffers or of the caller's, then the caller's, lie in the two
regions.** -/
theorem region_subs {LB Lin K : Layout} (hK : ∀ q ∈ K, SubOf LB q ∨ SubOf Lin q) {i : ℕ}
    (h : RegionL (K ++ Lin) i) : RegionL Lin i ∨ RegionL LB i := by
  obtain ⟨q, hq, h1, h2⟩ := h
  rcases List.mem_append.mp hq with hk | hl
  · exact (hK q hk).symm.imp (subOf_region · h1 h2) (subOf_region · h1 h2)
  · exact Or.inl ⟨q, hl, h1, h2⟩

/-- **A memory holding the buffers and the caller's words holds the slices.** -/
theorem memL_subs {rd : Reader} {LB Lin K : Layout} (hK : ∀ q ∈ K, SubOf LB q ∨ SubOf Lin q)
    (hB : MemL rd LB) (hL : MemL rd Lin) : MemL rd (K ++ Lin) :=
  Main.memL_append.mpr ⟨fun q hq ↦ (hK q hq).elim (subOf_memL hB) (subOf_memL hL), hL⟩

end
end LeanVM.Guest.B1.Pcs
