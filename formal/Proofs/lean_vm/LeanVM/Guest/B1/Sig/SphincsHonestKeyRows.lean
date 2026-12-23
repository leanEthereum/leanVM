/-
  LeanVM.Guest.B1.Sig.SphincsHonestKeyRows

  The FORS key's three `KECCAK` rows hold at the honest words.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonestKey
public import LeanVM.Guest.B1.Sig.KeyStreamComplete
import Mathlib.Tactic.Ring

/-!
# The FORS key's rows

`spForsKey` is `stream_hash` over `EP0`, the roots' type cell, the key pair's cell and the stream of
the roots (`streamHash`). At the honest words its cells' bytes are the key's padded message
(`keyCells_take`), the state cells are the states of its blocks and the output slot is the value
of the key's input (`shSigned pk m σ 0`), so every row holds (`forsKey_sat`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref LeanVM.Guest.Value
  LeanVM.Guest.Value.Keccak

@[expose] public section

section KeyRows

variable {pk : Sphincs.PublicKey} {m : HashSig.Message} {σ : Sphincs.Signature} {rd : Reader} {bb p : E}

/-- The key's rows are `stream_hash` over its cells. -/
theorem spForsKey_eq_rows : spForsKey = streamHash spC0 spTr (spKp 0) (fun j => (sv (.rv j) : Tm SphName)) spRgTm spRst
    [sv (.signed 0 0), sv (.signed 0 1)] spRootsLast 3 := by
  rfl

/-- **The key's prefix cells spell `P ‖ ADRS`.** -/
theorem keyPre : thPre ((spC0 : Tm SphName).eval (sphHonest pk m σ rd bb p))
    ((spTr : Tm SphName).eval (sphHonest pk m σ rd bb p)) ((spKp 0 : Tm SphName).eval (sphHonest pk m σ rd bb p)) =
    (shKeyInput pk m σ).take 42 := by
  have hl0 := shL0_lt (pk := pk) (m := m) (σ := σ)
  have e : shKeyInput pk m σ = (shP pk ++ HashSig.address 0 (shTree pk m σ) Sphincs.OverPermutation.AddressType.forsRoots
      (shLeaf pk m σ)) ++ shRoots pk m σ := rfl
  have hl : (shP pk ++ HashSig.address 0 (shTree pk m σ) Sphincs.OverPermutation.AddressType.forsRoots (shLeaf pk m σ)).length =
      42 := by simp [length_shP, HashSig.address]
  rw [e, List.take_left' hl]
  refine pre_of length_shP (p4 := leNat (shP pk) / 2 ^ 128) (by norm_num) shTree_lt (by native_decide)
    (by rw [shLeaf_eq]; omega) (by norm_num) rho_c0 rfl ?_ ?_
  · rw [rho_tr, shTree_eq]
    refine congrArg eOfNat192 ?_
    show _ = _ + 2 ^ 32 * (0 + 2 ^ 40 * be4 (32 * shTop pk m σ + shL1 pk m σ) + 2 ^ 72 * 4)
    ring
  · rw [rho_kp0, shLeaf_eq, be4_zero]
    simp

theorem rv_eval (j : ℕ) : ((sv (.rv j) : Tm SphName).eval (sphHonest pk m σ rd bb p)) =
    slotCell (shFors pk m σ (j / 2) 10) (j % 2) := rfl

theorem getD_take_lt (l : List UInt8) {n i : ℕ} (h : i < n) : (l.take n).getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, h]

theorem rgTm_one_eval : (spRgTm 1 : Tm SphName).eval (sphHonest pk m σ rd bb p) =
    Prover.cellOfBytes ((keyInp pk m σ).drop 80) := rho_rgTm_hint (by norm_num) (by norm_num)

/-- A cell whose first two bytes are zero has its first limb's low `16` bits zero. -/
theorem lane_low16_of_bytes (x : E) (h0 : (cellBytes x).getD 0 0 = 0) (h1 : (cellBytes x).getD 1 0 = 0) :
    ((x.limb 0).lane &&& 0xFFFF = 0) := by
  have a : ((x.limb 0).lane >>> 0).toUInt8 = 0 := h0
  have b : ((x.limb 0).lane >>> 8).toUInt8 = 0 := h1
  have a' := congrArg UInt8.toNat a
  have b' := congrArg UInt8.toNat b
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight] at a' b'
  rw [← UInt64.toNat_inj, UInt64.toNat_and]
  rw [show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp at a' b' ⊢
  omega

/-- **The stream's first hinted grid cell** has its low `16` bits zero: its first two bytes are the zero
bytes before the roots. -/
theorem rgTm_one_low16 :
    ((((spRgTm 1 : Tm SphName).eval (sphHonest pk m σ rd bb p)).limb 0).lane &&& 0xFFFF = 0) := by
  rw [rgTm_one_eval]
  have hl : 16 ≤ ((keyInp pk m σ).drop 80).length := by simp [length_keyInp]
  have h0 : (keyInp pk m σ).getD 80 0 = 0 := by
    simp [keyInp, List.getD_eq_getElem?_getD]
  have h1 : (keyInp pk m σ).getD 81 0 = 0 := by
    simp [keyInp, List.getD_eq_getElem?_getD]
  refine lane_low16_of_bytes _ ?_ ?_
  · rw [sph_cellBytes_cellOfBytes hl, getD_take_lt _ (by norm_num), getD_drop']; exact h0
  · rw [sph_cellBytes_cellOfBytes hl, getD_take_lt _ (by norm_num), getD_drop']; exact h1

/-- The key's stream. -/
noncomputable abbrev keyCells (rd : Reader) (bb p : E) (pk : Sphincs.PublicKey) (m : HashSig.Message)
    (σ : Sphincs.Signature) : List E :=
  streamCells (sphHonest pk m σ rd bb p) spC0 spTr (spKp 0) (fun j => (sv (.rv j) : Tm SphName)) spRgTm
    spRootsLast 3

theorem forsRv_slot (j : ℕ) (hj : j < 4) :
    SlotTail ((sv (.rv j) : Tm SphName).eval (sphHonest pk m σ rd bb p)) ∨ j % 2 = 0 := by
  rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
  · exact Or.inr (by omega)
  · refine Or.inl ?_
    rw [rv_eval, show (2 * t + 1) % 2 = 1 by omega]
    exact (slot_facts (length_forsAt 10)).2.1

/-- **The key's stream's bytes are the padded message's.** -/
theorem keyCells_take : (cellsBytes (keyCells rd bb p pk m σ)).take 408 = keyQ pk m σ := by
  have hl0 := shL0_lt (pk := pk) (m := m) (σ := σ)
  have hkp : (spKp 0 : Tm SphName).eval (sphHonest pk m σ rd bb p) = eOfNat192 (2 ^ 8 * shL0 pk m σ) := rho_kp0
  have ha : (((spKp 0 : Tm SphName).eval (sphHonest pk m σ rd bb p)).limb 1).lane >>> 16 = 0 := by
    rw [hkp]; exact limb1_shr16 (by omega)
  have f0 : (shFors pk m σ 0 10).length = 20 := length_forsAt 10
  have f1 : (shFors pk m σ 1 10).length = 20 := length_forsAt 10
  have s0 := slot_facts f0
  have s1 := slot_facts f1
  have hb := streamCells_bytes (ρ := sphHonest pk m σ rd bb p) (c0 := (spC0 : Tm SphName)) (t := spTr)
    (kp := spKp 0) (vals := fun j => (sv (.rv j) : Tm SphName)) (grid := spRgTm) (last := spRootsLast)
    (B := 3) (by simp [spRootsLast_eq]) (by simp [spRootsLast_eq]) ha rgTm_one_low16 s0.2.1 s1.2.1
  have e0 : slotValue ((sv (.rv 0) : Tm SphName).eval (sphHonest pk m σ rd bb p))
      ((sv (.rv 1) : Tm SphName).eval (sphHonest pk m σ rd bb p)) = shFors pk m σ 0 10 := s0.1
  have e1 : slotValue ((sv (.rv 2) : Tm SphName).eval (sphHonest pk m σ rd bb p))
      ((sv (.rv 3) : Tm SphName).eval (sphHonest pk m σ rd bb p)) = shFors pk m σ 1 10 := s1.1
  have hrep : 16 * (17 * (3 - 1) / 2 + 8 - spRootsLast) - 9 = 23 := by rw [spRootsLast_eq]
  have hG : (cellsBytes (streamGrid (sphHonest pk m σ rd bb p) spRgTm spRootsLast)).length = 320 := by
    rw [length_cellsBytes, length_streamGrid (by simp [spRootsLast_eq]), spRootsLast_eq]
  have hK := length_shKeyInput (pk := pk) (m := m) (σ := σ)
  have hA : ((shKeyInput pk m σ).take 42).length = 42 := by simp [hK]
  have hgd : ∀ k, k < 20 → (streamGrid (sphHonest pk m σ rd bb p) spRgTm spRootsLast).getD k 0 =
      (spRgTm k : Tm SphName).eval (sphHonest pk m σ rd bb p) := fun k hk => by
    rw [List.getD_eq_getElem?_getD]
    simp [streamGrid, spRootsLast_eq, gridStart_eq, hk]
  change (cellsBytes (streamCells ..)).take 408 = _
  rw [hb, keyPre, e0, e1, hrep]
  generalize hSG : cellsBytes (streamGrid (sphHonest pk m σ rd bb p) spRgTm spRootsLast) = G at hG
  have hlen : ((shKeyInput pk m σ).take 42 ++ shFors pk m σ 0 10 ++ shFors pk m σ 1 10 ++ G.drop 18 ++
      (List.replicate 23 0 ++ 128 :: List.replicate 8 0)).length = 416 := by
    simp [hA, f0, f1, hG]
  refine ext_getD (by rw [List.length_take, hlen, length_keyQ]; native_decide) fun i hi => ?_
  have hi408 : i < 408 := by
    have := List.length_take_le 408 ((shKeyInput pk m σ).take 42 ++ shFors pk m σ 0 10 ++
      shFors pk m σ 1 10 ++ G.drop 18 ++ (List.replicate 23 0 ++ 128 :: List.replicate 8 0))
    omega
  rw [getD_take_lt _ hi408]
  by_cases h384 : i < 384
  · rw [getD_append_left' (by simp [hA, f0, f1, hG]; omega)]
    by_cases h82 : i < 82
    · rw [getD_append_left' (by simp [hA, f0, f1]; omega)]
      by_cases h62 : i < 62
      · rw [getD_append_left' (by simp [hA, f0]; omega)]
        by_cases h42 : i < 42
        · rw [getD_append_left' (by rw [hA]; exact h42), getD_take_lt _ h42, keyQ_getD_lt (by omega)]
        · rw [getD_append_right' (by rw [hA]; omega), hA,
            shFors10_getD (by norm_num : 0 < 17) (by omega : i - 42 < 20), keyQ_roots (by omega) (by omega)]
          simp only [Nat.mul_zero, Nat.zero_add]
      · rw [getD_append_right' (by simp [hA, f0]; omega)]
        simp only [List.length_append, hA, f0, Nat.reduceAdd]
        rw [shFors10_getD (by norm_num : 1 < 17) (by omega : i - 62 < 20), keyQ_roots (by omega) (by omega)]
        congr 1
        omega
    · rw [getD_append_right' (by simp [hA, f0, f1]; omega)]
      simp only [List.length_append, hA, f0, f1, Nat.reduceAdd]
      rw [getD_drop', ← hSG, getD_cellsBytes, hgd _ (by omega), cellByte_eq_getD _ (Nat.mod_lt _ (by norm_num))]
      have := grid_byte (pk := pk) (m := m) (σ := σ) (rd := rd) (bb := bb) (p := p) (pos := i) (by omega) h384
      rw [show (18 + (i - 82)) / 16 = i / 16 - 4 by omega, show (18 + (i - 82)) % 16 = i % 16 by omega]
      exact this
  · rw [getD_append_right' (by simp [hA, f0, f1, hG]; omega)]
    simp only [List.length_append, List.length_drop, hA, f0, f1, hG, Nat.reduceAdd, Nat.reduceSub]
    by_cases h407 : i < 407
    · rw [getD_append_left' (by simp; omega), keyQ_getD_pad (by omega) h407, List.getD_eq_getElem?_getD,
        List.getElem?_replicate, ite_eq_left (by omega)]
      rfl
    · rw [getD_append_right' (by simp; omega), show i = 407 by omega, keyQ_getD_407]
      simp

theorem rho_tr_limb2 : ((spTr : Tm SphName).eval (sphHonest pk m σ rd bb p)).limb 2 = 0 := by
  rw [rho_tr]
  have := p4_lt (pk := pk)
  have := be4_lt (32 * shTop pk m σ + shL1 pk m σ)
  exact eOfNat192_limb2 (by omega)

/-- The states of the key's blocks, as the honest state cells hold them, are those of its stream. -/
theorem keyCells_absorb {n : ℕ} (hn : n ≤ 3) :
    absorbChunks n zeroState (cellsBytes (keyCells rd bb p pk m σ)) =
      absorbChunks n zeroState (padBytes (shKeyInput pk m σ)) := by
  have h := keyCells_take (rd := rd) (bb := bb) (p := p) (pk := pk) (m := m) (σ := σ)
  have e : (cellsBytes (keyCells rd bb p pk m σ)).take (rate * n) =
      (padBytes (shKeyInput pk m σ)).take (rate * n) := by
    calc (cellsBytes (keyCells rd bb p pk m σ)).take (rate * n)
        = ((cellsBytes (keyCells rd bb p pk m σ)).take 408).take (rate * n) := by
          rw [List.take_take, min_eq_left (by simp only [rate]; omega)]
      _ = _ := by rw [h]; rfl
  rw [← absorbChunks_take n _ (cellsBytes (keyCells rd bb p pk m σ)), e, absorbChunks_take]

/-- **The FORS key's rows hold at the honest words.** -/
theorem forsKey_sat : Cmd.SatList rd (sphHonest pk m σ rd bb p) spForsKey := by
  have hl0 := shL0_lt (pk := pk) (m := m) (σ := σ)
  have f0 : (shFors pk m σ 0 10).length = 20 := length_forsAt 10
  have f1 : (shFors pk m σ 1 10).length = 20 := length_forsAt 10
  have s0 := slot_facts f0
  have s1 := slot_facts f1
  have hkp : (spKp 0 : Tm SphName).eval (sphHonest pk m σ rd bb p) = eOfNat192 (2 ^ 8 * shL0 pk m σ) := rho_kp0
  have hrv : ∀ j, j < 4 → ((sv (.rv j) : Tm SphName).eval (sphHonest pk m σ rd bb p)).limb 2 = 0 := fun j _ => by
    rw [rv_eval]; exact slotCell_limb2 _ _
  rw [spForsKey_eq_rows]
  refine streamHash_complete_honest (by norm_num) (by simp [spRootsLast_eq]) (by simp [spRootsLast_eq])
    (by rfl) (streamCells_limb2 rho_c0_limb2 rho_tr_limb2 fun k => rgTm_limb2 k) ?_ rfl ?_ rgTm_one_low16
    s0.2.1 s1.2.1 ?_ ?_ ?_
  · exact valWords_tops rho_c0_limb2 rho_tr_limb2 (by rw [hkp]; exact eOfNat192_limb2' (by omega))
      (rgTm_limb2 1) (rgTm_limb2 2) (rgTm_limb2 3) (rgTm_limb2 4) (hrv 0 (by norm_num))
      (hrv 1 (by norm_num)) (hrv 2 (by norm_num)) (hrv 3 (by norm_num))
  · rw [hkp]; exact limb1_shr16 (by omega)
  · intro j hj
    show shRst pk m σ j = _
    rw [shRst, keyCells_absorb (by omega)]
  · have hv := keyHash (P := keyCells rd bb p pk m σ) (input := shKeyInput pk m σ) (B := 3)
      (by rw [show rate * 3 = 408 from rfl]; exact keyCells_take) (by rw [length_shKeyInput]; rfl)
    show _ = outputValue (absorbChunks 3 zeroState (cellsBytes (keyCells rd bb p pk m σ)))
    rw [hv]
    show placedBytes (placeAt 0) [slotCell (shSigned pk m σ 0) 0, slotCell (shSigned pk m σ 0) 1] = _
    exact (slot_facts (show (shSigned pk m σ 0).length = 20 from length_kHash _)).1
  · intro x hx
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact slotCell_limb2 _ _

end KeyRows

end

end LeanVM.Guest.B1.Sig
