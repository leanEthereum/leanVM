/-
  LeanVM.Guest.B1.Sig.SphincsHonestKD

  The check's honest names' `SphKD`, from a verifying signature.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonestK
public import LeanVM.Guest.B1.Sig.SpLayerHonestK
import LeanVM.Guest.B1.Sig.SphincsDigest
import LeanVM.Guest.B1.Sig.SphincsEnd
import LeanVM.Guest.B1.Sig.SphincsMdBits
import LeanVM.Guest.B1.Sig.KClaim
import LeanVM.Guest.B1.Sig.KStream
import LeanVM.Guest.B1.Sig.Codeword
import LeanVM.Facts.DigestValue
import LeanVM.Guest.Value.Bits
import LeanVM.Semantics.KeccakCells
import Sphincs.Codec
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# `SphKD`, honestly

`sph_kd`: the honest names of a signature that verifies (`sphHonest` at `shData`) satisfy `SphKD`
with the signature's FORS secrets and siblings (`shSecs`, `shFsib`), the top layer's node at height
`8` (`shLv`) and its last two siblings (`shV`): the claim's words are the hash of its cells
(`claim_outputs_sphincs`); `H_msg`'s cells, the windows' sums and the index's bytes, are its two
calls' outputs (`sh_hmsg`, bit by bit, `testBit_spAcc`); each FORS tree's root in the roots' stream
is the tree recovered from its opening (`sh_forsRoot`); the top tree's two nodes reach `PK.root`
(`sh_top10`, `spUp_top`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Memory LeanVM.Guest.EndExec LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.Verifier (gen eOfNat)

@[expose] public section

/-! ## The signature's values -/

/-- FORS tree `ch`'s secret. -/
def shSecs (sig : Sphincs.SignatureFields) (ch : ℕ) : Vector UInt8 18 :=
  if h : ch < Sphincs.forsTreeCount then v18 (sig.forsOpening ⟨ch, h⟩).secret else v18 0

/-- FORS tree `ch`'s sibling at height `z`. -/
def shFsib (sig : Sphincs.SignatureFields) (ch z : ℕ) : Vector UInt8 18 :=
  if h : ch < Sphincs.forsTreeCount ∧ z < Sphincs.forsTreeHeight then
    v18 ((sig.forsOpening ⟨ch, h.1⟩).path ⟨z, h.2⟩) else v18 0

/-- The top layer's node at height `8`, as bytes. -/
noncomputable def shLv (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) (sig : Sphincs.SignatureFields) :
    List UInt8 :=
  HashSig.littleEndianBytes 18 (spUp8 pk.publicSeed (shIdx pk m sig) sig 2 (shS pk m sig 2))

/-- The top layer's sibling at height `z`. -/
def shV (sig : Sphincs.SignatureFields) (z : ℕ) : Vector UInt8 18 := v18 (Sphincs.Verification.layerPath sig 2 z)

theorem shV_toList (sig : Sphincs.SignatureFields) (z : ℕ) :
    (shV sig z).toList = HashSig.littleEndianBytes 18 (Sphincs.Verification.layerPath sig 2 z) := v18_toList _

/-! ## Generic facts -/

theorem eOfNat_ofLimbs (n : ℕ) : eOfNat n = E.ofLimbs (K.ofBits n) 0 := rfl

theorem spIdxN_spKb (a b c d : ℕ) :
    2 ^ 48 * a ^^^ (2 ^ 40 * b ^^^ (2 ^ 32 * c ^^^ 2 ^ 24 * d)) = spIdxN (spKb a b c d) := rfl

/-- A cell is its number. -/
theorem cellNat_inj {x y : E} (h : cellNat x = cellNat y) : x = y := by
  have hx0 := kToNat_lt (x.limb 0)
  have hx1 := kToNat_lt (x.limb 1)
  have hy0 := kToNat_lt (y.limb 0)
  have hy1 := kToNat_lt (y.limb 1)
  unfold cellNat at h
  have e0 : LeanVM.Protocol.Verifier.kToNat (x.limb 0) = LeanVM.Protocol.Verifier.kToNat (y.limb 0) := by omega
  have e1 : LeanVM.Protocol.Verifier.kToNat (x.limb 1) = LeanVM.Protocol.Verifier.kToNat (y.limb 1) := by omega
  refine LeanVM.Semantics.E.ext_limbs ?_ ?_
  · rw [← ofBits_kToNat (x.limb 0), e0, ofBits_kToNat]
  · rw [← ofBits_kToNat (x.limb 1), e1, ofBits_kToNat]

theorem spOrder_length (l : Bool) (a b : List UInt8) : (spOrder l a b).length = a.length + b.length := by
  unfold spOrder; split <;> simp [Nat.add_comm]

/-- The claim row's state: the eight cells' padded block. -/
theorem spClaimState_eq (ρ : SphName → E) :
    freshOut ρ spClaimMsgs spW01Flags = keccakF1600 (xorRate zeroState (padBlock ((spCs ρ).flatMap E.toBytes))) := by
  obtain ⟨hpl, hod, hco, -, -, -, -, -⟩ := spW01Flags_facts
  have h := keccakInput_claim hpl hod hco (spCs ρ) (by simp [spCs]) zeroState []
  rw [keccakInput_plain hpl, hco, hod, withImmediate_zero] at h
  simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
  unfold freshOut plainOut
  rw [spClaimMsgs, spClaim_msgs, hco, hod, withImmediate_zero]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← h]
  rfl

section Honest

variable {read : K → Option E} {pk : Sphincs.PublicKeyFields} {m : HashSig.Message}
  {sig : Sphincs.SignatureFields} {p bb : E}

local notation "ρh" => sphHonest read (shData pk m sig) p bb

/-! ## The claim, the cells, the windows -/

/-- **The claim's words are the hash of its cells.** -/
theorem sh_claim : ρh (.sk 0) = firstOutputCell (freshOut ρh spClaimMsgs spW01Flags) ∧
    ρh (.sk 1) = secondOutputCell false (freshOut ρh spClaimMsgs spW01Flags) := by
  obtain ⟨h0, h1⟩ := claim_outputs_sphincs (pk.toPublicKey, m)
  rw [spClaimState_eq, sph_cs]
  exact ⟨h0.symm, h1.symm⟩

theorem sh_qp2 : SpQP (ρh (.c 0)) (spC2.eval ρh) pk.publicSeed 2 :=
  (sl_args (read := read) (pk := pk) (m := m) (sig := sig) (p := p) (bb := bb) ⟨2, by decide⟩).1

theorem sh_base : spBase.eval ρh = word (2 ^ 40 * ((shIdx pk m sig).val / 2 ^ 8) +
    2 ^ 32 * Sphincs.AddressType.forsTree.word + (shIdx pk m sig).val % 2 ^ 8) 0 := by
  refine eval_spBase (by omega) ?_
  rw [(sphData_hx (read := read) (p := p) (bb := bb) (shData pk m sig)).1,
    show (shData pk m sig).idx = (shIdx pk m sig).val from rfl, Nat.mul_comm]

theorem shArm_lt32 (s : ℕ) : shArm pk m sig s < spArms := by
  exact lt_of_lt_of_eq (shArm_lt s) (by decide)

theorem shk_fw (i : ℕ) : spFw ρh i = shArm pk m sig i :=
  logG_eq (shArm_lt32 i) spArms_le (gen_pow_eq_ofK _)

theorem shk_fh : ∀ ch < spTrees, ρh (.fh ch) = word (spFw ρh (2 * ch + 1)) 0 := by
  intro ch _
  rw [shk_fw, word_eOfNat]
  rfl

theorem sh_fwLt : ∀ i < 2 * spTrees, spFw ρh i < spArms := fun i _ => by
  rw [shk_fw]; exact shArm_lt32 i

/-! ## The top tree -/

theorem sph_win_eq (D : SphData) (v : ℕ) : sphHonest read D p bb (.win v) = gen ^ D.byte (38 - v) := rfl

theorem shData_byte_eq : (shData pk m sig).byte = shByte pk m sig := rfl

theorem sh_topH : spTopH ρh = shByte pk m sig 35 := by
  unfold spTopH
  rw [sph_win_eq, shData_byte_eq, show 38 - 3 = 35 from rfl]
  exact logG_gen_pow_256 (shByte_lt 35)

/-- What layer `2` signs reaches `PK.root`. -/
theorem sh_root (hv : Id.run (Sphincs.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true) :
    spUp pk.publicSeed (shIdx pk m sig) sig 2 (shS pk m sig 2) = pk.root := by
  obtain ⟨h0, h1, -, h3⟩ := (sphincs_verifyFields_iff pk m sig).mp hv
  rw [sh_index, sh_forsPk] at h0 h1 h3
  have s1 : shS pk m sig 1 = spUp pk.publicSeed (shIdx pk m sig) sig 0 (shS pk m sig 0) := by
    rw [shS_succ (by decide), sphincsLayer_root (l := ⟨0, by decide⟩) h0]; rfl
  rw [← s1] at h1 h3
  have s2 : shS pk m sig 2 = spUp pk.publicSeed (shIdx pk m sig) sig 1 (shS pk m sig 1) := by
    rw [shS_succ (by decide), sphincsLayer_root (l := ⟨1, by decide⟩) h1]; rfl
  rw [← s2] at h3
  exact h3

theorem spTop9V_value (P : Sphincs.PublicParameter) (h : ℕ) {lv : List UInt8} (hl : lv.length = 18)
    (v0 : Vector UInt8 18) :
    outputValue (spTop9V P h lv v0) = spTopNode P 9 (h / 2 % 2) (spOrder (h % 2 == 0) lv v0.toList) := by
  unfold spTop9V kstate spTopNode
  rw [sp_value P _ (by rw [spOrder_length, hl]; simp)]

theorem spTop10V_value (P : Sphincs.PublicParameter) (h : ℕ) {lv : List UInt8} (hl : lv.length = 18)
    (v0 v1 : Vector UInt8 18) :
    outputValue (spTop10V P h lv v0 v1) =
      spTopNode P 10 0 (spOrder (h / 2 % 2 == 0) (spTopNode P 9 (h / 2 % 2) (spOrder (h % 2 == 0) lv v0.toList))
        v1.toList) := by
  rw [← spTop9V_value P h hl v0]
  unfold spTop10V kstate spTopNode
  rw [sp_value P _ (by rw [spOrder_length]; simp)]

/-- **The top tree's two nodes write `PK.root`.** -/
theorem sh_top10 (hv : Id.run (Sphincs.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true) :
    streamWindow 2 (ρh (.c 3)) (ρh (.c 4)) =
      outputValue (spTop10V pk.publicSeed (spTopH ρh) (shLv pk m sig) (shV sig 8) (shV sig 9)) := by
  have hcan := spRoot_canon (sph_cs (read := read) (pk := pk) (m := m) (sig := sig) (p := p) (bb := bb))
  rw [Sphincs.PublicKeyFields.toPublicKey_fields] at hcan
  have hI := sh_idx (pk := pk) (m := m) (sig := sig)
  have b35 := shByte_lt (pk := pk) (m := m) (sig := sig) 35
  have b36 := shByte_lt (pk := pk) (m := m) (sig := sig) 36
  have b37 := shByte_lt (pk := pk) (m := m) (sig := sig) 37
  have b38 := shByte_lt (pk := pk) (m := m) (sig := sig) 38
  have hi := (shIdx pk m sig).isLt
  have hlf : (Sphincs.leafOfIndex 2 (shIdx pk m sig)).val = 256 * (shByte pk m sig 35 % 4) + shByte pk m sig 36 := by
    show (shIdx pk m sig).val / 2 ^ 16 % 2 ^ 10 = _
    simp only [Sphincs.indexBits] at hi
    omega
  have hτ : (Sphincs.treeOfIndex 2 (shIdx pk m sig)).val = 0 := by
    show (shIdx pk m sig).val / 2 ^ (16 + 10) = 0
    simp only [Sphincs.indexBits] at hi
    omega
  have ht := spUp_top pk.publicSeed (shIdx pk m sig) sig (shS pk m sig 2) b36 hlf hτ
  rw [sh_root hv] at ht
  rw [hcan, ht, spTop10V_value _ _ (by simp [shLv, HashSig.littleEndianBytes]), sh_topH]
  unfold shLv
  rw [shV_toList, shV_toList]

/-! ## `H_msg` -/

/-- **A fresh plain even row over nine cells holding a block** hashes the block. -/
theorem freshOut_block {f : KeccakFlags} (hf : plainFlags f = true) (hod : f.odd = false) (hco : f.cont = false)
    (hsk : ∀ c, f.skips c = false) {ρ : SphName → E} {ms : List (Tm SphName)} {D : List UInt8}
    (hB : (cellsBytes (ms.map (Tm.eval ρ))).take 136 = padBlock D) :
    freshOut ρ ms f = keccakF1600 (xorRate zeroState (padBlock D)) := by
  have h1 := keccakInput_block hf hod hco hsk hB zeroState []
  have hcells : cellsOf f (ms.map (Tm.eval ρ)) = cells9 (ms.map (Tm.eval ρ)) := by
    funext c
    simp only [cellsOf, hsk, Bool.false_eq_true, ite_false]
  rw [keccakInput_plain hf, hcells, hco] at h1
  unfold freshOut plainOut
  rw [hco, ← Option.some.inj h1]

/-- Eighteen bytes: their first sixteen, then the last two. -/
theorem list18_split {B : List UInt8} (h : B.length = 18) : B = B.take 16 ++ [B.getD 16 0, B.getD 17 0] := by
  rcases B with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15, _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, B⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first | rfl | simp at h

/-- The digest's FORS windows, as numbers. -/
noncomputable def shKf (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) (sig : Sphincs.SignatureFields)
    (c w : ℕ) : ℕ :=
  shArm pk m sig (2 * c + w)

/-- `H_msg`'s two calls' value. -/
noncomputable def shN (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) (sig : Sphincs.SignatureFields) : ℕ :=
  Sphincs.digestValue (shOut pk m sig)

section Hmsg

theorem shKf_lt : ∀ c < 28, ∀ w < 2, shKf pk m sig c w < 32 := fun c _ w _ =>
  lt_of_lt_of_eq (shArm_lt _) (by decide)

/-- **The two calls' value**: each call's two cells. -/
theorem sh_N : shN pk m sig =
    cellNat (digestHalves (keccak256 (spX sig.randomizer pk m))).1 +
      2 ^ 128 * cellNat (digestHalves (keccak256 (spX sig.randomizer pk m))).2 +
      2 ^ 256 * (cellNat (digestHalves (keccak256 (spX sig.randomizer pk m ++ [1]))).1 +
        2 ^ 128 * cellNat (digestHalves (keccak256 (spX sig.randomizer pk m ++ [1]))).2) := by
  have e : ∀ c : Sphincs.DigestCall, shOut pk m sig c =
      Node.keccakBits (spX sig.randomizer pk m ++ List.replicate c.val 1) := fun _ => rfl
  unfold shN
  rw [digestValue_eq_sum]
  simp only [e]
  rw [Fin.sum_univ_eq_sum_range (fun c => (Node.keccakBits (spX sig.randomizer pk m ++ List.replicate c 1)).toNat *
      2 ^ (256 * c)) Sphincs.digestCallCount,
    show Sphincs.digestCallCount = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, keccakBits_toNat, keccakBits_toNat]
  simp only [List.replicate_zero, List.append_nil, List.replicate_one]
  ring

/-- The cells' accumulators after `n` steps: the windows' sums. -/
theorem sh_accN {q : ℕ} (hq : q < 3) : ∀ n ≤ 56,
    cellNat ((shData pk m sig).accUpTo q n) = spAccN (shKf pk m sig) q n
  | 0, _ => by rw [SphData.accUpTo, cellNat_zero]; rfl
  | n + 1, hn => by
    rw [SphData.accUpTo, spCellNat_add, sh_accN hq n (by omega), spAccN_succ]
    congr 1
    have hs : n < spTopStep := lt_of_lt_of_eq (show n < 56 by omega) (by decide)
    by_cases ht : spTouch q n = true
    · simp only [ht, hs, and_self, ↓reduceIte]
      have e : (shData pk m sig).arm n = shKf pk m sig (n / 2) (n % 2) := by
        show shArm pk m sig n = shArm pk m sig (2 * (n / 2) + n % 2)
        congr 1; omega
      rw [e]
      exact cellNat_spWordN (spCst_lt shKf_lt (by omega) hq)
    · simp only [ht, Bool.false_eq_true, false_and, ↓reduceIte, cellNat_zero]

theorem sh_acc {q : ℕ} (hq : q < 3) :
    cellNat ((shData pk m sig).accUpTo q spTopStep) = spAcc (shKf pk m sig) q := by
  rw [show spTopStep = 56 by decide, sh_accN hq 56 le_rfl, spAccN_56 shKf_lt hq]

theorem spOwnC_lt_iff (b : ℕ) : spOwnC b < 28 ↔ b < 280 := by
  unfold spOwnC spMdPos; omega

/-- **Each window bit is the digest's bit it sits at.** -/
theorem shKf_testBit {b : ℕ} (hb : b < 280) :
    (shKf pk m sig (spOwnC b) (spOwnW b)).testBit (spOwnI b) = (shN pk m sig).testBit b := by
  have hc : spOwnC b < 28 := (spOwnC_lt_iff b).mpr hb
  have hw : spOwnW b < 2 := by unfold spOwnW; omega
  have hi : spOwnI b < 5 := by unfold spOwnI; omega
  have hown := spMdPi_own b
  unfold spMdPi at hown
  have h5 : spHalf = 5 := by decide
  have hdig : shDig pk m sig = spDigestOf (shN pk m sig % 2 ^ (8 * Sphincs.digestByteCount)) := by
    show BitVec.ofNat (8 * Sphincs.digestByteCount) (shN pk m sig) = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]
  have hL : shLeafN pk m sig (spOwnC b) =
      spForsLeafN (shN pk m sig % 2 ^ (8 * Sphincs.digestByteCount)) (spOwnC b) := by
    rw [show shLeafN pk m sig (spOwnC b) = shLeafN pk m sig (⟨spOwnC b, hc⟩ : Sphincs.ForsTreeIndex).val from rfl,
      shLeafN_val, hdig, spDigestForsLeaves_val (Nat.mod_lt _ (by positivity))]
  have hbit : ∀ j < 10, (shLeafN pk m sig (spOwnC b)).testBit j =
      (shN pk m sig % 2 ^ (8 * Sphincs.digestByteCount)).testBit (spMdPos (10 * spOwnC b + 9 - j)) := by
    intro j hj
    rw [hL, spForsLeafN, testBit_bitsVal]
    simp [hj]
  have hj : 10 * spOwnC b + 9 - (5 * spOwnW b + spOwnI b) = spMdPos b := by omega
  have e : (shKf pk m sig (spOwnC b) (spOwnW b)).testBit (spOwnI b) =
      (shLeafN pk m sig (spOwnC b)).testBit (5 * spOwnW b + spOwnI b) := by
    unfold shKf shArm
    rw [h5]
    interval_cases hwv : spOwnW b
    · simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_mod_right, ↓reduceIte,
        show 2 * spOwnC b / 2 = spOwnC b by omega, Nat.testBit_mod_two_pow, Nat.zero_add]
      simp [hi]
    · simp only [show (2 * spOwnC b + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte,
        show (2 * spOwnC b + 1) / 2 = spOwnC b by omega, Nat.testBit_div_two_pow]
      congr 1; omega
  rw [e, hbit _ (by omega), hj, spMdPos_spMdPos, Nat.testBit_mod_two_pow]
  have hb' : b < 8 * Sphincs.digestByteCount := lt_of_lt_of_le hb (by decide)
  simp [hb']

/-- **The cells' sums are the digest's bits**: the first two cells, the third's low `24` bits. -/
theorem sh_spAcc {q : ℕ} (hq : q < 3) :
    spAcc (shKf pk m sig) q = shN pk m sig / 2 ^ (128 * q) % 2 ^ (if q = 2 then 24 else 128) := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hr : r < 128
  · rw [testBit_spAcc _ q hr]
    by_cases hb : 128 * q + r < 280
    · rw [decide_eq_true ((spOwnC_lt_iff _).mpr hb), Bool.true_and, shKf_testBit hb, Nat.add_comm r]
      have : r < (if q = 2 then 24 else 128) := by split <;> omega
      simp [this]
    · have h1 : ¬ spOwnC (128 * q + r) < 28 := fun h => hb ((spOwnC_lt_iff _).mp h)
      have : ¬ r < (if q = 2 then 24 else 128) := by split <;> omega
      simp [h1, this]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (spAcc_lt _ q) (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    have : ¬ r < (if q = 2 then 24 else 128) := by split <;> omega
    simp [this]

end Hmsg

section HmsgNames

theorem sph_d1_eq (D : SphData) : sphHonest read D p bb .d1 =
    D.accTop + word (D.byte 39) 0 * word (2 ^ 56) 0 + eOfNat D.junk1 * spWordN (yTower * 2 ^ 0) := rfl

theorem sph_d0 (D : SphData) (j : ℕ) : sphHonest read D p bb (.d0 j) = D.accUpTo j spTopStep := rfl

theorem sh_c {i : ℕ} (hi : i < 8) : ρh (.c i) = spClaimCell pk m i := by
  rw [spCells_eq (sph_cs (read := read) (pk := pk) (m := m) (sig := sig) (p := p) (bb := bb)) hi,
    Sphincs.PublicKeyFields.toPublicKey_fields]

theorem sh_rBytes : HashSig.littleEndianBytes 18 sig.randomizer = (ρh .r0).toBytes ++
    [UInt8.ofNat ((shR sig).getD 16 0).toNat, UInt8.ofNat ((shR sig).getD 17 0).toNat] := by
  have hl : (shR sig).length = 18 := by simp [shR, HashSig.littleEndianBytes]
  have hc : (ρh .r0).toBytes = (shR sig).take 16 := by
    rw [← cellBytes_eq_toBytes]
    exact (cellBytes_ofLanes (a := 0) (show 8 * 0 + 16 ≤ (shR sig).length by omega)).trans
      (by rw [Nat.mul_zero, List.drop_zero])
  rw [hc, UInt8.ofNat_toNat, UInt8.ofNat_toNat]
  exact list18_split hl

theorem sh_d1c : ρh .d1c = spClaimCell pk m 2 +
    word (((shR sig).getD 16 0).toNat + 256 * ((shR sig).getD 17 0).toNat) 0 := by
  have h0 := UInt8.toNat_lt ((shR sig).getD 16 0)
  have h1 := UInt8.toNat_lt ((shR sig).getD 17 0)
  show ρh (.c 2) + word ((shR sig).getD 16 0).toNat 0 + word ((shR sig).getD 17 0).toNat 0 * word 256 0 = _
  rw [sh_c (by norm_num), show (256 : ℕ) = 2 ^ 8 from rfl, spWord_mul_two_pow (by norm_num) (by omega), add_assoc,
    word_add_word, Nat.xor_zero, Nat.xor_comm, Nat.mul_comm, two_pow_mul_xor (by omega), Nat.add_comm]

theorem sh_hmsgMsgs (last : Tm SphName) : (spHmsgMsgs last).map (Tm.eval ρh) =
    [ρh .r0, ρh .d1c, spClaimCell pk m 3, spClaimCell pk m 4, spFrame0, spFrame1, spClaimCell pk m 5,
      spClaimCell pk m 6, last.eval ρh] := by
  simp only [spHmsgMsgs, List.map_cons, List.map_nil, Tm.eval, sh_c (show 3 < 8 by norm_num),
    sh_c (show 4 < 8 by norm_num), sh_c (show 5 < 8 by norm_num), sh_c (show 6 < 8 by norm_num)]

theorem sh_hmsgOut1 : freshOut ρh (spHmsgMsgs (.v (.c 7))) spW01Flags =
    keccakF1600 (xorRate zeroState (padBlock (spX sig.randomizer pk m))) := by
  obtain ⟨hpl, hod, hco, -, -, -, -, hsk⟩ := spW01Flags_facts
  refine freshOut_block hpl hod hco hsk ?_
  rw [sh_hmsgMsgs, show (Tm.v (SphName.c 7)).eval ρh = spClaimCell pk m 7 from sh_c (by norm_num)]
  exact hmsg_block1 pk m (UInt8.toNat_lt _) (UInt8.toNat_lt _) sh_d1c sh_rBytes

theorem sh_hmsgOut2 : freshOut ρh (spHmsgMsgs (.add (.v (.c 7)) (nc (2 ^ 40)))) spW0Flags =
    keccakF1600 (xorRate zeroState (padBlock (spX sig.randomizer pk m ++ [1]))) := by
  obtain ⟨hpl, hod, hco, -, -, hsk⟩ := spW0Flags_facts
  refine freshOut_block hpl hod hco hsk ?_
  rw [sh_hmsgMsgs, show (Tm.add (.v (SphName.c 7)) (nc (2 ^ 40))).eval ρh = spClaimCell pk m 7 + word (2 ^ 40) 0 by
    simp only [Tm.eval, sh_c (show 7 < 8 by norm_num)]]
  exact hmsg_block2 pk m (UInt8.toNat_lt _) (UInt8.toNat_lt _) sh_d1c sh_rBytes

theorem spWordN_y : spWordN (yTower * 2 ^ 0) = y := by
  rw [show spWordN (yTower * 2 ^ 0) = (yShl 0).eval (fun _ => (0 : E)) from rfl, eval_yShl, pow_zero, y_eq]; rfl

/-- The unused lane times `y`, as a number. -/
theorem cellNat_junk {n : ℕ} (hn : n < 2 ^ 64) : cellNat (eOfNat n * spWordN (yTower * 2 ^ 0)) = 2 ^ 64 * n := by
  rw [spWordN_y, eOfNat_ofLimbs, ofLimbs_mul_y, cellNat, ofLimbs_limb0, ofLimbs_limb1]
  simp [kToNat_zero, kToNat_ofBits]
  omega

/-- The third cell's terms are disjoint: their `XOR` is their sum. -/
theorem d1_xor {A b35 b36 b37 b38 b39 j : ℕ} (hA : A < 2 ^ 24) (h35 : b35 < 256) (h36 : b36 < 256)
    (h37 : b37 < 256) (h38 : b38 < 256) (h39 : b39 < 256) :
    A ^^^ 2 ^ 48 * b38 ^^^ 2 ^ 40 * b37 ^^^ 2 ^ 32 * b36 ^^^ 2 ^ 24 * b35 ^^^ 2 ^ 56 * b39 ^^^ 2 ^ 64 * j =
      A + 2 ^ 24 * (b35 + 2 ^ 8 * b36 + 2 ^ 16 * b37 + 2 ^ 24 * b38) + 2 ^ 56 * b39 + 2 ^ 64 * j := by
  have hkb : ∀ l < 4, spKb b38 b37 b36 b35 l < 256 := by
    intro l hl; interval_cases l <;> simpa [spKb]
  have key : A ^^^ 2 ^ 48 * b38 ^^^ 2 ^ 40 * b37 ^^^ 2 ^ 32 * b36 ^^^ 2 ^ 24 * b35 =
      2 ^ 24 * (b35 + 2 ^ 8 * b36 + 2 ^ 16 * b37 + 2 ^ 24 * b38) + A := by
    rw [Nat.xor_assoc, Nat.xor_assoc, Nat.xor_assoc, spIdxN_spKb, spIdxN_eq _ hkb, Nat.xor_comm, two_pow_mul_xor hA]
    simp only [spKb, List.getD_cons_zero, List.getD_cons_succ]
  rw [key, Nat.xor_comm _ (2 ^ 56 * b39), two_pow_mul_xor (by omega), Nat.xor_comm _ (2 ^ 64 * j),
    two_pow_mul_xor (by omega)]
  ring

/-- `H_msg`'s second row's cell, as a number: the third cell's sum, the index's bytes, byte `39`, the
unused lane. -/
theorem sh_d1_cellNat : cellNat (ρh .d1) = spAcc (shKf pk m sig) 2 +
    2 ^ 24 * (shByte pk m sig 35 + 2 ^ 8 * shByte pk m sig 36 + 2 ^ 16 * shByte pk m sig 37 +
      2 ^ 24 * shByte pk m sig 38) + 2 ^ 56 * shByte pk m sig 39 + 2 ^ 64 * shJunk1 pk m sig := by
  have b35 := shByte_lt (pk := pk) (m := m) (sig := sig) 35
  have b36 := shByte_lt (pk := pk) (m := m) (sig := sig) 36
  have b37 := shByte_lt (pk := pk) (m := m) (sig := sig) 37
  have b38 := shByte_lt (pk := pk) (m := m) (sig := sig) 38
  have b39 := shByte_lt (pk := pk) (m := m) (sig := sig) 39
  have hj : shJunk1 pk m sig < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  rw [sph_d1_eq]
  unfold SphData.accTop
  rw [shData_byte_eq, show (shData pk m sig).junk1 = shJunk1 pk m sig from rfl, spCellNat_add, spCellNat_add,
    spCellNat_add, spCellNat_add, spCellNat_add, spCellNat_add, sh_acc (by norm_num),
    cellNat_word_mul (by norm_num) b38, cellNat_word_mul (by norm_num) b37,
    cellNat_word_mul (by norm_num) b36, cellNat_spWordN (by omega), cellNat_word_mul (by norm_num) b39,
    cellNat_junk hj, Nat.mul_comm (shByte pk m sig 35)]
  exact d1_xor (spAcc_two_lt _) b35 b36 b37 b38 b39

/-- **`H_msg`'s cells are its two calls' outputs.** -/
theorem sh_hmsg : ρh (.d0 0) = firstOutputCell (freshOut ρh (spHmsgMsgs (.v (.c 7))) spW01Flags) ∧
    ρh (.d0 1) = secondOutputCell false (freshOut ρh (spHmsgMsgs (.v (.c 7))) spW01Flags) ∧
    ρh .d1 = firstOutputCell (freshOut ρh (spHmsgMsgs (.add (.v (.c 7)) (nc (2 ^ 40)))) spW0Flags) := by
  have hX := length_spX sig.randomizer pk m
  rw [sh_hmsgOut1, sh_hmsgOut2, firstOutputCell_one (by omega), secondOutputCell_one (by omega),
    firstOutputCell_one (by simp [hX])]
  have hN := sh_N (pk := pk) (m := m) (sig := sig)
  have a0 := cellNat_lt (digestHalves (keccak256 (spX sig.randomizer pk m))).1
  have a1 := cellNat_lt (digestHalves (keccak256 (spX sig.randomizer pk m))).2
  have a2 := cellNat_lt (digestHalves (keccak256 (spX sig.randomizer pk m ++ [1]))).1
  have a3 := cellNat_lt (digestHalves (keccak256 (spX sig.randomizer pk m ++ [1]))).2
  have s0 := sh_spAcc (pk := pk) (m := m) (sig := sig) (q := 0) (by norm_num)
  have s1 := sh_spAcc (pk := pk) (m := m) (sig := sig) (q := 1) (by norm_num)
  have s2 := sh_spAcc (pk := pk) (m := m) (sig := sig) (q := 2) (by norm_num)
  simp only [Nat.mul_zero, pow_zero, Nat.div_one, Nat.mul_one, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat,
    ↓reduceIte] at s0 s1 s2
  have d := sh_d1_cellNat (read := read) (pk := pk) (m := m) (sig := sig) (p := p) (bb := bb)
  rw [s2] at d
  simp only [shByte_def, shJunk1_def, show Sphincs.digestValue (shOut pk m sig) = shN pk m sig from rfl] at d
  refine ⟨cellNat_inj ?_, cellNat_inj ?_, cellNat_inj ?_⟩
  · rw [sph_d0, sh_acc (by norm_num), s0]
    rw [hN]
    generalize cellNat (digestHalves (keccak256 (spX sig.randomizer pk m))).1 = C0 at a0 ⊢
    generalize cellNat (digestHalves (keccak256 (spX sig.randomizer pk m))).2 = C1 at a1 ⊢
    generalize cellNat (digestHalves (keccak256 (spX sig.randomizer pk m ++ [1]))).1 = C2 at a2 ⊢
    generalize cellNat (digestHalves (keccak256 (spX sig.randomizer pk m ++ [1]))).2 = C3 at a3 ⊢
    omega
  · rw [sph_d0, sh_acc (by norm_num), s1]
    rw [hN]
    generalize cellNat (digestHalves (keccak256 (spX sig.randomizer pk m))).1 = C0 at a0 ⊢
    generalize cellNat (digestHalves (keccak256 (spX sig.randomizer pk m))).2 = C1 at a1 ⊢
    generalize cellNat (digestHalves (keccak256 (spX sig.randomizer pk m ++ [1]))).1 = C2 at a2 ⊢
    generalize cellNat (digestHalves (keccak256 (spX sig.randomizer pk m ++ [1]))).2 = C3 at a3 ⊢
    omega
  · rw [d]
    rw [hN]
    generalize cellNat (digestHalves (keccak256 (spX sig.randomizer pk m))).1 = C0 at a0 ⊢
    generalize cellNat (digestHalves (keccak256 (spX sig.randomizer pk m))).2 = C1 at a1 ⊢
    generalize cellNat (digestHalves (keccak256 (spX sig.randomizer pk m ++ [1]))).1 = C2 at a2 ⊢
    generalize cellNat (digestHalves (keccak256 (spX sig.randomizer pk m ++ [1]))).2 = C3 at a3 ⊢
    omega

end HmsgNames

/-! ## The FORS trees -/

/-- **A FORS tree's states are the opening's fold**: node `z`'s value is the leaf's hash folded `z`
levels up the path, for the opening's secret and siblings. -/
theorem sh_forsState (P : Sphincs.PublicParameter) (idx : Sphincs.Index) (c : Sphincs.ForsTreeIndex)
    (lf : Sphincs.ForsLeafIndex) (op : Sphincs.ForsTreeOpening) {sec : Vector UInt8 18}
    {sib : ℕ → Vector UInt8 18} (hsec : sec.toList = HashSig.littleEndianBytes 18 op.secret)
    (hsib : ∀ z (hz : z < 10), (sib z).toList = HashSig.littleEndianBytes 18 (op.path ⟨z, hz⟩)) :
    ∀ z ≤ 10, outputValue (spForsState P idx c lf.val sec sib z) = HashSig.littleEndianBytes 18
      (spForsFold P idx c lf.val op z (Id.run (Sphincs.Verification.forsLeafHash (m := Id) keccakF1600 P idx c lf
        op.secret)))
  | 0, _ => by
    rw [spForsState, kstate, hsec, sp_value P _ (by simp [HashSig.littleEndianBytes])]
    rfl
  | z + 1, hz => by
    rw [spForsState, kstate, sh_forsState P idx c lf op hsec hsib z (by omega), hsib z (by omega),
      spForsFold_succ P idx c lf.val op (z := z) (by omega)]
    rw [sp_value P _ (by split <;> simp [HashSig.littleEndianBytes])]
    split <;> rfl

theorem stream_pad_getD_of {input : List UInt8} {j : ℕ} (hj : j < input.length) :
    (((input ++ List.replicate ((input.length / rate + 1) * rate + 8 - input.length) 0).modify input.length
        (· ^^^ padFirst)).modify ((input.length / rate + 1) * rate - 1) (· ^^^ padLast)).getD j 0 =
      input.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  simp only [rate, List.getElem?_modify, List.getElem?_append]
  split_ifs <;> first | omega | simp

/-- **The roots' stream holds the roots**: byte `j < 504` of its cells is the roots' bytes'. -/
theorem rootsStream_getD {vals : List UInt8} (hv : vals.length = 504) {j : ℕ} (hj : j < 504) :
    (cellsBytes (Prover.packedStream vals)).getD j 0 = vals.getD j 0 := by
  rw [getD_cellsBytes]
  simp only [Prover.packedStream]
  have hin : (List.replicate 40 (0 : UInt8) ++ vals).length = 544 := by simp [hv]
  have hpad := fun j' (h : j' < 544) => stream_pad_getD_of (input := List.replicate 40 0 ++ vals) (j := j')
    (by rw [hin]; exact h)
  have hin' : (List.replicate 40 (0 : UInt8) ++ vals).getD (40 + j) 0 = vals.getD j 0 := by
    rw [getD_append_right' (by simp), List.length_replicate, Nat.add_sub_cancel_left]
  rw [hv, List.getD_eq_getElem _ _ (by simp [Prover.streamCells, rate]; omega), List.getElem_map,
    List.getElem_range, cellByte]
  have h16 := Nat.mod_lt j (show 0 < 16 by omega)
  by_cases hlo : j % 16 < 8
  · have e : (⟨j % 16 / 8 % 2, by omega⟩ : Fin 2) = 0 := Fin.ext (by simp; omega)
    rw [e, LeanVM.Guest.Value.ofLimbs_limb0, K.toBytes, lane_ofLane, wordBytes_eq_map,
      List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
      byteOf_lane _ _ (by omega), hpad _ (by omega), ← hin']
    congr 1; omega
  · have e : (⟨j % 16 / 8 % 2, by omega⟩ : Fin 2) = 1 := Fin.ext (by simp; omega)
    rw [e, LeanVM.Guest.Value.ofLimbs_limb1, K.toBytes, lane_ofLane, wordBytes_eq_map,
      List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
      byteOf_lane _ _ (by omega), hpad _ (by omega), ← hin']
    congr 1; omega

theorem shRoots_length (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) (sig : Sphincs.SignatureFields) :
    (shRoots pk m sig).length = 28 :=
  (List.length_map _).trans List.length_finRange

/-- **FORS tree `ch`'s root at its window** is the tree's recovered root. -/
theorem sh_rootWindow {ch : ℕ} (hch : ch < spTrees) :
    spRootWindow ρh ch = HashSig.littleEndianBytes 18 ((shRoots pk m sig).getD ch 0) := by
  have hc : ch < 28 := lt_of_lt_of_eq hch (by decide)
  have h504 : ((shRoots pk m sig).flatMap (HashSig.littleEndianBytes 18)).length = 504 :=
    (length_flatMap_le18 _).trans (congrArg (18 * ·) (shRoots_length pk m sig))
  have hl : (shData pk m sig).roots.length = 32 := by
    show (Prover.packedStream ((shRoots pk m sig).flatMap (HashSig.littleEndianBytes 18))).length = _
    rw [Prover.packedStream, List.length_map, List.length_range, h504]
    rfl
  have hw : spRootWindow ρh ch = ((cellsBytes (shData pk m sig).roots).drop (18 * ch)).take 18 := by
    unfold spRootWindow
    rw [show spRootCell ch = 18 * ch / 16 by unfold spRootCell; omega]
    exact streamWindow_cellsBytes _ ch (by rw [hl]; omega)
  have hl18 : (HashSig.littleEndianBytes 18 ((shRoots pk m sig).getD ch 0)).length = 18 := by
    simp [HashSig.littleEndianBytes]
  rw [hw]
  apply List.ext_getElem
  · rw [hl18, List.length_take, List.length_drop, length_cellsBytes, hl]
    omega
  intro j h1 h2
  rw [hl18] at h2
  rw [List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0]
  rw [show (shData pk m sig).roots = Prover.packedStream ((shRoots pk m sig).flatMap (HashSig.littleEndianBytes 18))
    from rfl, rootsStream_getD h504 (by omega)]
  exact flatMap_le18_getD _ (lt_of_lt_of_eq hc (shRoots_length pk m sig).symm) h2

/-- **Each FORS tree's root at its window** is its states' last value. -/
theorem sh_forsRoot : ∀ ch (hch : ch < spTrees), spRootWindow ρh ch =
    outputValue (spForsState pk.publicSeed (shIdx pk m sig) ⟨ch, hch⟩ (spForsLeaf ρh ch) (shSecs sig ch)
      (shFsib sig ch) spHeight) := by
  intro ch hch
  have hc : ch < Sphincs.forsTreeCount := lt_of_lt_of_eq hch (by decide)
  set lf := Sphincs.digestForsLeaves (shDig pk m sig) ⟨ch, hc⟩
  set op := sig.forsOpening ⟨ch, hc⟩
  have hL : spForsLeaf ρh ch = lf.val := by
    have h5 : spHalf = 5 := by decide
    unfold spForsLeaf
    rw [shk_fw, shk_fw]
    unfold shArm
    rw [h5, show (2 * ch) % 2 = 0 by omega, show (2 * ch + 1) % 2 = 1 by omega, show (2 * ch) / 2 = ch by omega,
      show (2 * ch + 1) / 2 = ch by omega, show shLeafN pk m sig ch = shLeafN pk m sig
        (⟨ch, hc⟩ : Sphincs.ForsTreeIndex).val from rfl, shLeafN_val]
    simp only [↓reduceIte, one_ne_zero]
    omega
  have hst := sh_forsState pk.publicSeed (shIdx pk m sig) ⟨ch, hc⟩ lf op (sec := shSecs sig ch)
    (sib := shFsib sig ch) (by unfold shSecs; rw [dite_eq_left hc]; exact v18_toList _)
    (fun z hz => by unfold shFsib; rw [dite_eq_left ⟨hc, hz⟩]; exact v18_toList _) 10 le_rfl
  have hr : (shRoots pk m sig).getD ch 0 =
      Id.run (Sphincs.Verification.forsTreeRecover (m := Id) keccakF1600 pk.publicSeed (shIdx pk m sig) ⟨ch, hc⟩
        lf op) := by
    unfold shRoots
    exact getD_finRange_map _ _ ⟨ch, hc⟩
  rw [hL, show spHeight = 10 by decide, hst, sh_rootWindow hch, hr]
  exact le18_forsTreeRecover _ _ _ _ _

end Honest

/-! ## The check's honest data -/

/-- **The check's honest names' data**: a verifying signature's names satisfy `SphKD` with its FORS
secrets and siblings, the top layer's node at height `8` and its last two siblings. -/
theorem sph_kd {read : K → Option E} {pk : Sphincs.PublicKeyFields} {m : HashSig.Message}
    {sig : Sphincs.SignatureFields} {p bb : E}
    (hv : Id.run (Sphincs.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true) :
    SphKD (sphHonest read (shData pk m sig) p bb) pk.publicSeed (shIdx pk m sig) (shSecs sig) (shFsib sig)
      (shLv pk m sig) (shV sig 8) (shV sig 9) where
  claim := sh_claim
  hmsg := sh_hmsg
  qp0 := sph_qp0
  c0 := sph_c0
  base := sh_base
  fh := shk_fh
  fwLt := sh_fwLt
  forsRoot := sh_forsRoot
  qp2 := sh_qp2
  top10 := sh_top10 hv

end
end LeanVM.Guest.B1.Sig
