/-
  LeanVM.Guest.B1.Sig.XmssMeaning

  What `verify_lean_xmss`'s reference commands establish at a table reader: the claim's cells
  hashed into the claim, and, the cells a key's and a message's, a signature that verifies.
-/

module

public import LeanVM.Guest.B1.Sig.XmssSig
public import LeanVM.Guest.B1.Sig.KClaim
public import LeanVM.Guest.B1.Sig.KDigest
public import LeanVM.Guest.CoreKeccak
public import LeanVM.Guest.B1.Sig.XmssWots
public import LeanVM.Guest.B1.Sig.XmssPath
public import LeanVM.Guest.B1.Sig.XmssHonest
public import LeanVM.Guest.B1.Sig.XmssVerify
import LeanXmss.Codec
import Common.Lanes
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# `verify_lean_xmss`'s commands, sound

`xClaim_sound`: the claim row hashes the eight hinted cells (`xCs`), and the two words at the claim's
pointer are the digest's cells.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

/-- A `KECCAK` command at a table reader holds at some row. -/
theorem keccakWords_row {rd : Reader} (hfree : rd.free = false) {msgs : List E} {tok : E}
    {outs : List E} {imm : ℕ} {flags : KeccakFlags} (h : KeccakWords rd msgs tok outs imm flags) :
    ∃ p, p < rd.rows ∧ KeccakAt rd p msgs tok outs imm flags := by
  rcases h.2.2 with h | h
  · simp [hfree] at h
  · exact h

/-- The claim row's message words: the eight cells, then the padding cell. -/
theorem claim_msgs (ρ : XName → E) :
    ((List.range 8).map (fun i => (Tm.v (XName.c i) : Tm XName)) ++ [kc (2 ^ 63 + 1)]).map (Tm.eval ρ) =
      xCs ρ ++ [claimPad] := by
  simp [xCs, Tm.eval, claimPad, List.range_succ]

/-- The claim row's flags. -/
abbrev xClaimFlags : KeccakFlags := .ofBits { w0 := true, w1 := true }

theorem xClaimFlags_facts : plainFlags xClaimFlags = true ∧ xClaimFlags.odd = false ∧
    xClaimFlags.cont = false ∧ xClaimFlags.sw = none ∧ xClaimFlags.w0 = true ∧
    xClaimFlags.w1 = true ∧ xClaimFlags.trunc = false ∧ ∀ c, xClaimFlags.skips c = false := by
  decide

/-- **The claim at the pointer is the digest of the hinted cells.** -/
theorem xClaim_sound {rd : Reader} {ρ : XName → E} (hfree : rd.free = false)
    (hs : Cmd.SatList rd ρ xPrologue) :
    XClaimAt rd.read (ρ .signer) (keccak256 ((xCs ρ).flatMap E.toBytes)) := by
  obtain ⟨hpl, hod, hco, hsw, hw0', hw1', htr, hsk⟩ := xClaimFlags_facts
  rw [xPrologue, Cmd.satList_append] at hs
  obtain ⟨hl0, hl1, hk, -⟩ := hs.1
  change LoadHolds rd (ρ .signer) 0 (ρ (.sk 0)) at hl0
  change LoadHolds rd (ρ .signer) 1 (ρ (.sk 1)) at hl1
  change KeccakWords rd (((List.range 8).map (fun i => (Tm.v (XName.c i) : Tm XName)) ++
    [kc (2 ^ 63 + 1)]).map (Tm.eval ρ)) ((kc (2 ^ 63 + 1)).eval ρ) [ρ (.sk 0), ρ (.sk 1)] 0
    xClaimFlags at hk
  rw [claim_msgs] at hk
  obtain ⟨p, -, hat⟩ := keccakWords_row hfree hk
  obtain ⟨⟨v, input, hin, hout⟩, -, hw, -⟩ := hat
  have hcs : (xCs ρ).length = 8 := by simp [xCs]
  have hcells : cellsOf xClaimFlags (xCs ρ ++ [claimPad]) = blockMsg (xCs ρ ++ [claimPad]) := by
    funext c
    simp only [cellsOf, hsk, Bool.false_eq_true, ite_false, cells9, blockMsg]
  rw [hcells, keccakInput_claim hpl hod hco _ hcs] at hin
  rw [← Option.some.inj hin] at hout
  obtain ⟨h0, h1⟩ := claim_outputs _ hcs
  rw [hsw] at hw
  obtain ⟨hw0, hw1⟩ := hw
  have e0 := hw0 hw0'
  have e1 := hw1 hw1'
  rw [hout, h0] at e0
  rw [hout, htr, h1] at e1
  simp only [List.getD_cons_zero, List.getD_cons_succ] at e0 e1
  refine ⟨?_, ?_⟩
  · simpa [digestCells, e0] using hl0
  · simpa [digestCells, e1] using hl1

/-- The digest row's flags. -/
abbrev xDigFlags : KeccakFlags := .ofBits { dig := true, w0 := true, w1 := true, trunc := true }

theorem xDigFlags_facts : xDigFlags.odd = false ∧ xDigFlags.kp = false ∧ xDigFlags.shift = none ∧
    xDigFlags.cont = false ∧ xDigFlags.chain = false ∧ xDigFlags.nodeL = false ∧
    xDigFlags.start = false ∧ xDigFlags.nodeR = false ∧ xDigFlags.dig = true ∧ xDigFlags.sw = none ∧
    xDigFlags.w0 = true ∧ xDigFlags.w1 = true ∧ xDigFlags.trunc = true ∧
    (∀ c : Fin 9, xDigFlags.skips c = decide (c.val = 0)) := by
  decide

/-- `LX_FRAME` is the claim's block's lanes `8` and `9`. -/
theorem xFrame_pair (pk : LeanXmss.PublicKeyFields) (M : HashSig.Message) : xFrame = xPair pk M 8 := by
  have hl : ∀ l, 8 ≤ l → l ≤ 9 → ∀ n : ℕ,
      (∀ t < 8, UInt8.ofNat (n / 256 ^ t) = LeanXmss.context.getD (8 * l + t - 56) 0) →
      K.ofBits n = K.ofLane (littleEndianLane (xBlock pk M) l) := by
    intro l h8 h9 n hn
    refine congrArg K.ofLane (eq_of_bytes fun t ht => ?_)
    rw [byteOf_ofNat' _ ht, byteOf_lane _ _ ht, getD_xBlock_ctx pk M (by omega) (by omega)]
    exact hn t ht
  unfold xFrame wordN xPair LeanVM.Guest.word
  congr 1
  · refine hl 8 le_rfl (by omega) _ fun t ht => ?_
    interval_cases t <;> decide
  · refine hl 9 (by omega) le_rfl _ fun t ht => ?_
    interval_cases t <;> decide

theorem yTowerW_eq : yTowerW = word 0 1 := rfl

/-- **The digest cells are the message digest's bytes**: with the claim's cells a key's and a
message's, `his` pinned by the windows' bytes, and the randomizer `v` fitting the row, the
digest's two written cells hold the 18 bytes of `messageDigest`. -/
theorem xDigest_sound {rd : Reader} {ρ : XName → E}
    (pk : LeanXmss.PublicKeyFields) (M : HashSig.Message)
    (hc : ∀ i, 2 ≤ i → i < 8 → ρ (.c i) = xClaimCell pk M i) {b0 b1 b2 b3 : ℕ}
    (hb0 : b0 < 256) (hb1 : b1 < 256) (hb2 : b2 < 256) (hb3 : b3 < 256)
    (e3 : ρ (.his 3) = word b3 0) (e2 : ρ (.his 2) = ρ (.his 3) * word 256 0 + word b2 0)
    (e1 : ρ (.his 1) = ρ (.his 2) * word 256 0 + word b1 0)
    (e0 : ρ (.his 0) = ρ (.his 1) * word 256 0 + word b0 0)
    {v : List UInt8} (hv : v.length = 18) (hfit : CmdFits rd ρ xRandCmd v) :
    (ρ (.dig 0)).toBytes ++ ((ρ (.dig 1)).toBytes.take 2) =
      HashSig.littleEndianBytes 18 (Id.run (LeanXmss.Verification.messageDigest (m := Id) keccakF1600
        pk.parameter pk.root ⟨idxOf b0 b1 b2 b3, idxOf_lt hb0 hb1 hb2 hb3⟩ M (rOf v))) := by
  obtain ⟨hod, hkp, hsh, hco, hch, hl, hst, hr, hd, hsw, hw0, hw1, htr, hsk⟩ := xDigFlags_facts
  obtain ⟨p, -, hat, input, hin, hout⟩ := hfit
  have hpair : ∀ i, 2 ≤ i → i < 8 → ρ (.c i) = xPair pk M (if i < 5 then 2 * i - 2 else 2 * i) :=
    fun i h1 h2 => (hc i h1 h2).trans (xClaimCell_pair pk M h1 h2)
  have hmsgs : cellsOf xDigFlags ([kc 0, .v (.c 2), .v (.c 3), .v (.c 4), .const xFrame, .v (.c 5),
      .v (.c 6), digCell, kc (2 ^ 63)].map (Tm.eval ρ)) =
      blockMsg [0, xPair pk M 2, xPair pk M 4, xPair pk M 6, xPair pk M 8, xPair pk M 10,
        xPair pk M 12, digCell7 (xPair pk M 14) (ρ (.his 0)) (ρ (.his 1)) (ρ (.his 2)) (ρ (.his 3)),
        word (2 ^ 63) 0] := by
    funext c
    rw [cellsOf, hsk]
    fin_cases c <;>
      simp [cells9, blockMsg, Tm.eval, digCell, leafBytes, digCell7, xFrame_pair pk M, yTowerW_eq,
        hpair 2 (by omega) (by omega), hpair 3 (by omega) (by omega), hpair 4 (by omega) (by omega),
        hpair 5 (by omega) (by omega), hpair 6 (by omega) (by omega), hpair 7 (by omega) (by omega)]
  rw [hmsgs, keccakInput_digest hod hkp hsh hco hch hl hst hr hd pk M 0 _ _ _ _
    hb0 hb1 hb2 hb3 e3 e2 e1 e0 v hv] at hin
  rw [← Option.some.inj hin] at hout
  obtain ⟨-, -, hw, -⟩ := hat
  rw [hsw] at hw
  have d0 := hw.1 hw0
  have d1 := hw.2 hw1
  rw [htr] at d1
  simp only [List.map_cons, List.map_nil, Tm.eval, List.getD_cons_zero, List.getD_cons_succ] at d0 d1
  rw [d0, d1]
  exact digest_cells _ _ _ _ _ hout

/-! ## The claim's cells, canonical -/

/-- A canonical claim's cell `i`, read. -/
theorem xCells_eq {ρ : XName → E} {pk : LeanXmss.PublicKey} {m : HashSig.Message}
    (h : xCs ρ = Node.LeanXmssClaim.cells (pk, m)) {i : ℕ} (hi : i < 8) :
    ρ (.c i) = xClaimCell pk.fields m i := by
  have := congrArg (fun l : List E => l.getD i 0) h
  simpa [xCs, hi, xClaimCell, Node.LeanXmssClaim.cells] using this

theorem xClaimCell_zero (pk : LeanXmss.PublicKeyFields) (m : HashSig.Message) :
    xClaimCell pk m 0 =
      E.ofLimbs 0 (K.ofLane (littleEndianLane (HashSig.littleEndianBytes 18 pk.parameter) 0)) := rfl

theorem xClaimCell_one (pk : LeanXmss.PublicKeyFields) (m : HashSig.Message) :
    xClaimCell pk m 1 =
      E.ofLimbs (K.ofLane (littleEndianLane (HashSig.littleEndianBytes 18 pk.parameter) 1))
        (K.ofLane (littleEndianLane (HashSig.littleEndianBytes 18 pk.parameter) 2)) := rfl

/-- Bytes `32 + k` of a block, read off its lanes `4` to `7`. -/
theorem lanes4to7_getD (x : List UInt8) {k : ℕ} (hk : k < 32) :
    (wordBytes (littleEndianLane x 4) ++ wordBytes (littleEndianLane x 5) ++
      (wordBytes (littleEndianLane x 6) ++ wordBytes (littleEndianLane x 7))).getD k 0 =
      x.getD (32 + k) 0 := by
  simp only [LeanVM.RpmVcv.wordBytes_leLane]
  interval_cases k <;> simp [List.range_succ]

/-- Two byte lists of one length agreeing at every index are equal. -/
theorem list_eq_of_getD {l1 l2 : List UInt8} (h : l1.length = l2.length)
    (hg : ∀ j < l1.length, l1.getD j 0 = l2.getD j 0) : l1 = l2 := by
  apply List.ext_getElem h
  intro j h1 h2
  have := hg j h1
  rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.getD_some, Option.getD_some] at this

/-- Byte `j` of a window from byte `4`. -/
theorem getD_drop4_take18 (l : List UInt8) {j : ℕ} (hj : j < 18) :
    ((l.drop 4).take 18).getD j 0 = l.getD (4 + j) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, ↓reduceIte, List.getElem?_drop]

/-- **A canonical claim's root**: cells `3` and `4` from byte `4` are the root's bytes. -/
theorem xRoot_canon (pk : LeanXmss.PublicKeyFields) (m : HashSig.Message) :
    streamWindow 2 (xClaimCell pk m 3) (xClaimCell pk m 4) = HashSig.littleEndianBytes 18 pk.root := by
  have h3 := xClaimCell_pair pk m (i := 3) (by omega) (by omega)
  have h4 := xClaimCell_pair pk m (i := 4) (by omega) (by omega)
  have hw : ∀ j < 18, (streamWindow 2 (xClaimCell pk m 3) (xClaimCell pk m 4)).getD j 0 =
      (xBlock pk m).getD (36 + j) 0 := by
    intro j hj
    rw [h3, h4]
    show ((((wordBytes (littleEndianLane (xBlock pk m) 4) ++ wordBytes (littleEndianLane (xBlock pk m) 5)) ++
      (wordBytes (littleEndianLane (xBlock pk m) 6) ++
        wordBytes (littleEndianLane (xBlock pk m) 7))).drop 4).take 18).getD j 0 = _
    rw [getD_drop4_take18 _ hj, lanes4to7_getD _ (by omega)]
    congr 1; omega
  have hl : (streamWindow 2 (xClaimCell pk m 3) (xClaimCell pk m 4)).length = 18 := by
    simp [streamWindow, E.toBytes, K.toBytes, wordBytes]
  apply list_eq_of_getD (hl.trans (by simp [HashSig.littleEndianBytes]))
  intro j h1
  rw [hl] at h1
  rw [hw j h1, xBlock, LeanXmss.claimDigestInput, getD_padDigest _ _ _ _ _ (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), getD_digestMid _ _ _ (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1; omega

/-! ## The digest's digits -/

/-- Byte `g` of a digest's 18 bytes. -/
theorem le18_byte (D : HashSig.Digest) {g : ℕ} (hg : g < 18) :
    ((HashSig.littleEndianBytes 18 D).getD g 0).toNat = D.toNat / 2 ^ (8 * g) % 256 := by
  have hl : g < (HashSig.littleEndianBytes 18 D).length := by simp [HashSig.littleEndianBytes, hg]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  simp only [HashSig.littleEndianBytes, List.getElem_ofFn, UInt8.toNat_ofBitVec]
  show (D.toNat >>> (8 * g)) % 2 ^ 8 = _
  rw [Nat.shiftRight_eq_div_pow]

/-- The digest whose bytes are the arms: its bytes are the arms' values. -/
theorem digest_arm {ρ : XName → E} {D : HashSig.Digest}
    (h : HashSig.littleEndianBytes 18 D = (List.range 18).map (fun g => UInt8.ofNat (xArm ρ g)))
    (ha : ∀ g < 18, xArm ρ g < 256) {g : ℕ} (hg : g < 18) :
    D.toNat / 2 ^ (8 * g) % 256 = xArm ρ g := by
  rw [← le18_byte D hg, h]
  simp [hg, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (ha g hg)]

/-! ## Assembly -/

theorem add_word_zero (x : E) : x + word 0 0 = x := by
  rw [show word 0 0 = 0 from rfl, add_zero]

/-- A window's arm pins `his[w]`. -/
theorem arm_his {rd : Reader} {ρ : XName → E} {w b : ℕ} (h : Cmd.SatList rd ρ (xWindowArm w b)) :
    ρ (.his w) = (hisTerm w b).eval ρ := by
  rw [xWindowArm, Cmd.satList_append] at h
  exact h.2.1

/-- `his[w]` from the arm, in the digest row's form. -/
theorem arm_his_word {rd : Reader} {ρ : XName → E} {w b : ℕ} (hw : w < 3)
    (h : Cmd.SatList rd ρ (xWindowArm w b)) :
    ρ (.his w) = ρ (.his (w + 1)) * word 256 0 + word b 0 := by
  rw [arm_his h, hisTerm, ite_eq_right (by omega)]
  by_cases hb : b = 0
  · subst hb; rw [ite_eq_left rfl, add_word_zero]; rfl
  · rw [ite_eq_right hb]; rfl

theorem idxOf_xIdx (ρ : XName → E) : idxOf (xWin ρ 0) (xWin ρ 1) (xWin ρ 2) (xWin ρ 3) = xIdx ρ := by
  unfold idxOf xIdx; omega

/-- **`verify_lean_xmss`'s commands, sound**: at a table reader, the claim at the pointer is the
digest of the hinted cells, and when those are a key's and a message's, every signature the rows
fit verifies the message under the key. -/
theorem xmss_out {rd : Reader} {ρ : XName → E} (hfree : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30)
    (hs : Cmd.SatList rd ρ xmssRef) :
    XClaimAt rd.read (ρ .signer) (keccak256 ((xCs ρ).flatMap E.toBytes)) ∧
      ∀ (pk : LeanXmss.PublicKey) (m : HashSig.Message), xCs ρ = Node.LeanXmssClaim.cells (pk, m) →
        ∀ vals, XFits rd ρ vals → LeanXmss.verifyWithKeccak pk m (xSigOf ρ vals).toSignature = true := by
  rw [xmssRef, Cmd.satList_append, Cmd.satList_append, Cmd.satList_append] at hs
  obtain ⟨⟨⟨hpro, hgrp⟩, hleaf⟩, hwin⟩ := hs
  refine ⟨xClaim_sound hfree hpro, fun pk m hcan vals hfits => ?_⟩
  obtain ⟨hlen, hrand, hchain, hsib⟩ := hfits
  -- the index
  obtain ⟨hw, hidx, hhis⟩ := xIndex_sound hwin
  have hlt : ∀ w < 4, xWin ρ w < 256 := fun w h => (hw w h).1
  have hidxL : xIdx ρ < LeanXmss.lifetime := by unfold LeanXmss.lifetime LeanXmss.logLifetime; exact hidx
  have hmod : xIdx ρ % LeanXmss.lifetime = xIdx ρ := Nat.mod_eq_of_lt hidxL
  -- the key's cells
  have hc0 := (xCells_eq hcan (i := 0) (by omega)).trans (xClaimCell_zero _ _)
  have hc1 := (xCells_eq hcan (i := 1) (by omega)).trans (xClaimCell_one _ _)
  have hh0 : ρ (.his 0) = ofK (K.ofBits (xIdx ρ)) := by
    simpa [LeanVM.Protocol.Verifier.eOfNat] using hhis 0 (by omega)
  have hC : ChainCells ρ 0 pk.fields.parameter (xIdx ρ) := ⟨hc0, hc1, hh0, hidx⟩
  have hP : PCells ρ pk.fields.parameter := ⟨by rw [hc0]; rfl, by rw [hc1]; rfl, by rw [hc1]; rfl⟩
  -- the digest
  have e3 : ρ (.his 3) = word (xWin ρ 3) 0 := by
    rw [arm_his (hw 3 (by omega)).2.2]; rfl
  have hD := xDigest_sound pk.fields m (fun i h1 h2 => xCells_eq hcan h2)
    (hlt 0 (by omega)) (hlt 1 (by omega)) (hlt 2 (by omega)) (hlt 3 (by omega)) e3
    (arm_his_word (by omega) (hw 2 (by omega)).2.2) (arm_his_word (by omega) (hw 1 (by omega)).2.2)
    (arm_his_word (by omega) (hw 0 (by omega)).2.2) (hlen .rand) hrand
  -- the codeword and the chains
  obtain ⟨harm, hbytes, hsum, hends⟩ := xGroups_sound hfree hrows hC hgrp hlen hchain
  set sig := xSigOf ρ vals
  have hkey : sig.leafIndex = ⟨idxOf (xWin ρ 0) (xWin ρ 1) (xWin ρ 2) (xWin ρ 3),
      idxOf_lt (hlt 0 (by omega)) (hlt 1 (by omega)) (hlt 2 (by omega)) (hlt 3 (by omega))⟩ := by
    ext; simp [sig, xSigOf, idxOf_xIdx, hmod]
  have hDsig : xmssDigest pk.fields.parameter pk.fields.root sig m = Id.run (LeanXmss.Verification.messageDigest (m := Id)
      keccakF1600 pk.fields.parameter pk.fields.root ⟨idxOf (xWin ρ 0) (xWin ρ 1) (xWin ρ 2) (xWin ρ 3),
        idxOf_lt (hlt 0 (by omega)) (hlt 1 (by omega)) (hlt 2 (by omega)) (hlt 3 (by omega))⟩ m
      (rOf (vals .rand))) := by
    rw [xmssDigest, hkey]; rfl
  set D := xmssDigest pk.fields.parameter pk.fields.root sig m
  have hDb : HashSig.littleEndianBytes 18 D = (List.range 18).map (fun g => UInt8.ofNat (xArm ρ g)) := by
    rw [hDsig]; exact hD.symm.trans hbytes
  have hbyte := fun g (hg : g < 18) => digest_arm hDb (fun g h => (harm g h).1) hg
  have hdig : ∀ (i : ℕ) (hi : i < LeanXmss.chainCount),
      HashSig.digestDigits D (⟨i, hi⟩ : LeanXmss.ChainIndex) = ⟨xDigit ρ i, xDigit_lt ρ i⟩ := by
    intro i hi
    have hi' : i < 72 := hi
    ext
    refine (digestDigits_val D hi').trans ?_
    rw [hbyte (i / 4) (by omega)]
    rfl
  have hvalid : LeanXmss.Codeword.Valid D := by
    rw [LeanXmss.Codeword.Valid, digitSum_bytes, show LeanXmss.targetSum = 147 from rfl, ← hsum]
    exact Finset.sum_congr rfl fun g hg => by rw [hbyte g (Finset.mem_range.mp hg)]
  -- the leaf
  obtain ⟨q, -, htok, hout⟩ := xLeaf_sound hfree hrows hleaf hP hidx hh0
  have htip : xmssTip pk.fields.parameter sig D = fun i => digestOfBytes (xEnd ρ i.val) := by
    funext i
    obtain ⟨i, hi⟩ := i
    have hk : sig.leafIndex = ⟨xIdx ρ, hC.key⟩ := Fin.ext (by simp [sig, xSigOf, hmod])
    unfold xmssTip
    rw [hdig i hi, hk]
    conv_rhs => rw [digestOfBytes, hends i hi]
    exact (HashSig.ofLittleEndianBytes_littleEndianBytes_digest _).symm
  have hleafEq : xmssLeaf pk.fields.parameter sig D = Id.run (LeanXmss.Verification.leafHash (m := Id) keccakF1600 pk.fields.parameter
      ⟨xIdx ρ % LeanXmss.lifetime, Nat.mod_lt _ (by decide)⟩ (fun i => digestOfBytes (xEnd ρ i.val))) := by
    rw [xmssLeaf, htip]; rfl
  -- the path
  have hout' : outputValue (rd.out q) = HashSig.littleEndianBytes 18 (xmssLeaf pk.fields.parameter sig D) := by
    rw [hleafEq]; exact hout
  have hroot := xPath_sound hP hrows hidx hlt hhis htok hout' (fun z _ => hlen (.sib z))
    (fun z hz => hsib z hz)
  have hrb : xRootBytes ρ = HashSig.littleEndianBytes 18 pk.fields.root := by
    rw [xRootBytes, xCells_eq hcan (i := 3) (by omega), xCells_eq hcan (i := 4) (by omega), xRoot_canon]
  have hR : xmssRoot pk.fields.parameter sig D = pk.fields.root := by
    have := congrArg (HashSig.ofLittleEndianBytes 18) (hroot.symm.trans hrb)
    exact (HashSig.ofLittleEndianBytes_littleEndianBytes_digest _).symm.trans
      (this.trans (HashSig.ofLittleEndianBytes_littleEndianBytes_digest _))
  rw [← LeanXmss.PublicKey.fields_toPublicKey pk, xmss_verify_iff]
  exact ⟨hvalid, hR⟩

end
end LeanVM.Guest.B1.Sig

