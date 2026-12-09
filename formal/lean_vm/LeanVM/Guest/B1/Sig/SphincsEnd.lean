/-
  LeanVM.Guest.B1.Sig.SphincsEnd

  `verify_lean_sphincs` is sound, inline in `main_loop3`: its link, the meaning of its rows and of
  its three `sp_layer` calls, assembled into leanSPHINCS verification.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsSig
public import LeanVM.Guest.B1.Sig.SphincsLinksAll
public import LeanVM.Guest.B1.Sig.SphincsDigest
public import LeanVM.Guest.B1.Sig.SphincsFors
public import LeanVM.Guest.B1.Sig.SpLayerMeaning
public import LeanVM.Guest.B1.Sig.SpTop
public import LeanVM.Guest.B1.Sig.SpIndex
public import LeanVM.Guest.B1.Sig.SphincsVerify
import LeanVM.Guest.B1.Sig.XmssHonest
import LeanVM.Guest.B1.Opening.WalkPath
import Common.Codec
import Sphincs.Codec
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# `verify_lean_sphincs`, sound

The link (`sphincs_fwd_layer`) gives the reference commands at the map's names. Their parts
(`sp_parts`) mean: the claim at the pointer (`spClaim_sound`); the message digest's FORS leaves and
index (`spDigest_sound`), the range checks bounded on a small memory (`spRangeOK_of`); each FORS
tree's root and the FORS key (`spForsTree_sound`, `spForsKey_sound`); each layer's call, at the
valuation the values fit (`SpFits`), its key signing what the layer below gives and its tree's
first eight levels (`spLayer_sound_low`, `spLayer_sound`), its cells the index's pieces
(`spHx_words`); the top layer's last two levels writing the root into the claim's cells
(`spTop_node9`, `spTop_node10`). With the claim's cells a key's and a message's, these are
leanSPHINCS verification (`sphincs_verify_iff`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.KeccakHash LeanVM.Guest.Value LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

/-- The reference commands' parts. -/
theorem sp_parts (hs : Cmd.SatList rd ρ sphincsRef) :
    Cmd.SatList rd ρ spPrologue ∧ (∀ ch < spTrees, Cmd.SatList rd ρ (spForsTree ch)) ∧
      Cmd.SatList rd ρ spForsKey ∧ Cmd.SatList rd ρ spLayers ∧ Cmd.SatList rd ρ spTop ∧
      Cmd.SatList rd ρ spDigest := by
  simp only [sphincsRef, Cmd.satList_append, Cmd.satList_unroll] at hs
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hs
  exact ⟨h1, fun ch hch => h2 ch (Nat.zero_le _) hch, h3, h4, h5, h6⟩

/-- **A range check against `xBound`** on a small memory: the word is `g^a`, `a < 256`. -/
theorem range_xBound {κ : ℕ} (hκ : κ ≤ 32) {L : MemoryImage κ} (hrd : rd.read = L.read) {x y t1 t2 : E}
    (hr : LoadHolds rd x 0 t1 ∧ xBound = x * y ∧ LoadHolds rd y 0 t2) : ∃ a < 256, x = gen ^ a := by
  have hk : xBound * gen = gen ^ 256 := by rw [xBound_eq, ← pow_succ]
  exact rangeCheck_lt hκ hrd (by norm_num) hr hk

/-- **The range checks of `R`'s tail and `H_msg`'s unused byte**, on a small memory. -/
theorem spRangeOK_of {κ : ℕ} (hκ : κ ≤ 32) {L : MemoryImage κ} (hrd : rd.read = L.read)
    (hpro : Cmd.SatList rd ρ spPrologue) (hdig : Cmd.SatList rd ρ spDigest) : SpRangeOK ρ := by
  simp only [spPrologue, Cmd.satList_append, Cmd.satList_unroll] at hpro
  refine ⟨fun j hj => ?_, ?_⟩
  · have h := hpro.1.1.2 j (Nat.zero_le _) hj
    simp only [Cmd.SatList, Cmd.Sat, Tm.eval, and_true] at h
    obtain ⟨a, ha, e⟩ := range_xBound hκ hrd h
    have hr : spRt ρ j = a := by rw [spRt, e, logG_gen_pow_256 ha]
    exact ⟨hr ▸ ha, hr ▸ e⟩
  · have h := (Cmd.satList_cons.mp hdig).1
    simp only [Cmd.Sat, Tm.eval] at h
    exact range_xBound hκ hrd h

/-! ## A layer's call -/

/-- **A layer's call's words**: its valuation's parameters are the call's arguments, its returns
the call's, and it satisfies `sp_layer`'s body. -/
theorem spLayerAt_words {l : ℕ} {ρ' : XName → E} (h : SpLayerAt rd ρ l ρ') :
    ρ' (.c 0) = ((spLayerArgs l).map (Tm.eval ρ)).getD 0 0 ∧
      ρ' (.c 1) = ((spLayerArgs l).map (Tm.eval ρ)).getD 1 0 ∧
      ρ' (.his 0) = ((spLayerArgs l).map (Tm.eval ρ)).getD 2 0 ∧
      ρ' (.his 1) = ((spLayerArgs l).map (Tm.eval ρ)).getD 3 0 ∧
      ρ' (.dt 2) = ((spLayerArgs l).map (Tm.eval ρ)).getD 4 0 ∧
      ρ' (.tk 19) = ρ (.t l) ∧ ρ' (.his 2) = ρ (.b l) ∧ Cmd.SatList rd ρ' spLayerRef.body := by
  obtain ⟨hp, hb, hr⟩ := h
  have g := fun i => congrArg (fun L : List E => L.getD i 0) hp
  simp only [spLayerRef, spLayerParams, List.map_cons, List.map_nil] at g hr
  refine ⟨(g 0).symm ▸ rfl, (g 1).symm ▸ rfl, (g 2).symm ▸ rfl, (g 3).symm ▸ rfl, (g 4).symm ▸ rfl, ?_, ?_, hb⟩
  · simpa [Tm.eval] using congrArg (fun L : List E => L.getD 0 0) hr
  · simpa [Tm.eval] using congrArg (fun L : List E => L.getD 1 0) hr

/-- **A layer's window byte**: below `256`, the call's returned byte. -/
theorem spLayer_byte {l : ℕ} {ρ' : XName → E} (h : SpLayerAt rd ρ l ρ') :
    xWin ρ' 0 < 256 ∧ ρ (.b l) = word (xWin ρ' 0) 0 := by
  obtain ⟨-, -, -, -, -, -, hb, hs⟩ := spLayerAt_words h
  rw [spLayerRef_body, Cmd.satList_cons, Cmd.satList_append, Cmd.satList_append,
    Cmd.satList_append] at hs
  obtain ⟨hw, -, h2, -⟩ := sp_win_arm hs.2.2
  exact ⟨hw, hb ▸ h2⟩

/-! ## The index's pieces -/

/-- **The index's pieces are the numbers the windows spell**: the layers' bytes `B l` and the top
window's byte. -/
theorem sp_hx (hL : Cmd.SatList rd ρ spLayers) (htop : Cmd.SatList rd ρ spTop) {B : ℕ → ℕ}
    (hB : ∀ l < 3, B l < 256) (hb : ∀ l < 3, ρ (.b l) = word (B l) 0) :
    ρ (.hx spH3) = word (spTopH ρ % 4) 0 ∧
      ρ (.hx spT1) = word (2 ^ 8 * (spTopH ρ % 4) + B 2) 0 ∧
      ρ (.hx spT0) = word (2 ^ 16 * (spTopH ρ % 4) + 2 ^ 8 * B 2 + B 1) 0 ∧
      ρ (.hx spK1) = word (2 ^ 40 * (2 ^ 8 * (spTopH ρ % 4) + B 2) + B 1) 0 ∧
      ρ (.hx spK0) = word (2 ^ 40 * (2 ^ 16 * (spTopH ρ % 4) + 2 ^ 8 * B 2 + B 1) + B 0) 0 := by
  obtain ⟨-, -, harm⟩ := spTop_arm htop
  have eH3 : ρ (.hx spH3) = word (spTopH ρ % 4) 0 := by
    have := harm.2.2.1
    simpa [Cmd.Sat, Tm.eval, nc] using this
  simp only [spLayers, Cmd.SatList, Cmd.Sat, Tm.eval, nc, and_true] at hL
  obtain ⟨-, eK0, -, eK1, eT0, -, eT1⟩ := hL
  obtain ⟨t1, t0, k1, k0⟩ := spHx_words (hB 0 (by norm_num)) (hB 1 (by norm_num)) (hB 2 (by norm_num))
    (hb 0 (by norm_num)) (hb 1 (by norm_num)) (hb 2 (by norm_num)) eH3 eT1 eT0 eK1 eK0
  exact ⟨eH3, t1, t0, k1, k0⟩

/-! ## A layer's cells -/

/-- **The QP cells of layer `l`**: layer `0`'s, the layer `y x^16 l` added to the second. -/
theorem spQP_layer {c0 c1 : E} {P : Sphincs.PublicParameter} (h : SpQP c0 c1 P 0) (l : ℕ) : SpQP c0 (c1 + word 0 (2 ^ 16 * l)) P l where
  lane0 := h.lane0
  lane1 := by
    rw [← h.lane1]; show (c1.limb 0 + K.ofBits 0).lane = _; rw [K.ofBits_zero, add_zero]
  lane2 := by
    show (c1.limb 1 + K.ofBits (2 ^ 16 * l)).lane = _
    rw [LeanVM.Guest.Value.Keccak.lane_add, h.lane2]
    simp [K.ofBits]

theorem word_limb0 (a b : ℕ) : (word a b).limb 0 = K.ofBits a := rfl
theorem word_limb1 (a b : ℕ) : (word a b).limb 1 = K.ofBits b := rfl

/-- **A layer's cells** from its call's words: the QP cells of its layer, the chain cell
`x^40 τ + e`, the window cell `x^40 τ + TREE` and `x^8 w` at `y`. -/
theorem spCells_of {ρ' : XName → E} {P : Sphincs.PublicParameter} {L : Sphincs.Layer}
    {T : Sphincs.TreeIndex} {lf : Sphincs.TreeLeafIndex} {w : ℕ} (hq : SpQP (ρ' (.c 0)) (ρ' (.c 1)) P L.val)
    (hT : T.val < 2 ^ 24) (hk : ρ' (.his 0) = word (2 ^ 40 * T.val + lf.val) 0)
    (hw : ρ' (.his 1) = word (2 ^ 40 * T.val + 2 ^ 32 * Sphincs.AddressType.tree.word) (2 ^ 8 * w)) :
    SpCells ρ' P L T lf w where
  qp := hq
  tree := hT
  key0 := by rw [hk]; rfl
  key1 := by rw [hk]; exact K.ofBits_zero
  win0 := by rw [hw]; rfl
  win1 := by rw [hw]; rfl

/-- The layers' window cells: `hx[j] x^40 + TREE` with `hx[j] = τ`. -/
theorem eval_spLayerCell {j τ : ℕ} (hτ : τ < 2 ^ 24) (h : ρ (.hx j) = word τ 0) :
    (spLayerCell j).eval ρ = word (2 ^ 40 * τ + 2 ^ 32 * Sphincs.AddressType.tree.word) (2 ^ 8 * 0) := by
  simp only [spLayerCell, Tm.eval, nc, h]
  rw [word_mul_two_pow (by omega), spTreeType_eq, word_add_word, Nat.mul_zero]
  congr 1
  rw [LeanVM.Guest.Value.two_pow_mul_xor (by simp [Sphincs.AddressType.word])]

/-! ## The root -/

/-- **A canonical claim's root**: its cells `3` and `4` hold `PK.root` at byte `4`. -/
theorem spRoot_canon {pk : Sphincs.PublicKey} {m : HashSig.Message}
    (hcan : spCs ρ = Node.LeanSphincsClaim.cells (pk, m)) :
    streamWindow 2 (ρ (.c 3)) (ρ (.c 4)) = HashSig.littleEndianBytes 18 pk.fields.root := by
  have hX := length_spX 0 pk.fields m
  have hB : (padBlock (spX 0 pk.fields m)).length = 136 := length_padBlock132 (by omega)
  rw [spCells_eq hcan (by norm_num), spCells_eq hcan (by norm_num),
    spClaimCell_lanes _ _ (by norm_num) (by norm_num), spClaimCell_lanes _ _ (by norm_num) (by norm_num)]
  unfold streamWindow
  simp only [show (3 : ℕ) < 5 from by norm_num, show (4 : ℕ) < 5 from by norm_num, ite_true]
  rw [← cellBytes_eq_toBytes, ← cellBytes_eq_toBytes, cellBytes_ofLanes (by omega),
    cellBytes_ofLanes (by omega)]
  rw [show 8 * (2 * 4 - 2) = 48 from rfl, show 8 * (2 * 3 - 2) = 32 from rfl,
    show (48 : ℕ) = 32 + 16 from rfl, ← List.drop_drop, ← List.take_add, List.drop_take, List.take_take]
  simp only [show (2 : Fin 8).val = 2 from rfl]
  rw [List.drop_drop, show 32 + 2 * 2 = 36 from rfl, show min 18 (16 + 16 - 2 * 2) = 18 from rfl,
    padBlock_eq _ (by simp only [length_spX]; norm_num), List.append_assoc, List.append_assoc,
    List.drop_append_of_le_length (by simp only [length_spX]; norm_num),
    List.take_append_of_le_length (by simp only [List.length_drop, length_spX]; norm_num)]
  simp only [spX, Sphincs.Verification.messageDigestInput, List.append_assoc]
  rw [show (36 : ℕ) = 18 + 18 from rfl, ← List.drop_drop, List.drop_left' (by simp [HashSig.littleEndianBytes]),
    List.drop_left' (by simp [HashSig.littleEndianBytes]), List.take_left' (by simp [HashSig.littleEndianBytes])]

/-- **The top layer's root above its node at height `8`**: its leaf `256 (h mod 4) + b`, its tree
`0`, the nodes at heights `9` and `10` in the order of `h`'s bits `0` and `1`. -/
theorem spUp_top (P : Sphincs.PublicParameter) (idx : Sphincs.Index) (σ : Sphincs.SignatureFields)
    (D : Sphincs.Digest) {h b : ℕ} (hb : b < 256)
    (hlf : (Sphincs.leafOfIndex 2 idx).val = 256 * (h % 4) + b) (hτ : (Sphincs.treeOfIndex 2 idx).val = 0) :
    HashSig.littleEndianBytes 18 (spUp P idx σ 2 D) =
      spTopNode P 10 0 (spOrder (h / 2 % 2 == 0)
        (spTopNode P 9 (h / 2 % 2) (spOrder (h % 2 == 0)
          (HashSig.littleEndianBytes 18 (spUp8 P idx σ 2 D))
          (HashSig.littleEndianBytes 18 (Sphincs.Verification.layerPath σ 2 8))))
        (HashSig.littleEndianBytes 18 (Sphincs.Verification.layerPath σ 2 9))) := by
  have hh := Nat.mod_lt h (show 4 > 0 by norm_num)
  have h10 : Sphincs.layerHeight 2 = 10 := rfl
  have b8 : (Sphincs.leafOfIndex 2 idx).val.testBit 8 = !(h % 2 == 0) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, hlf]
    rcases Nat.mod_two_eq_zero_or_one h with e | e <;> simp [e] <;> omega
  have b9 : (Sphincs.leafOfIndex 2 idx).val.testBit 9 = !(h / 2 % 2 == 0) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, hlf]
    rcases Nat.mod_two_eq_zero_or_one (h / 2) with e | e <;> simp [e] <;> omega
  have d9 : (Sphincs.leafOfIndex 2 idx).val / 2 ^ (8 + 1) = h / 2 % 2 := by rw [hlf]; omega
  have d10 : (Sphincs.leafOfIndex 2 idx).val / 2 ^ (8 + 1 + 1) = 0 := by rw [hlf]; omega
  unfold spUp spRoot spUp8
  rw [h10]
  simp only [Sphincs.Verification.treeFold]
  rw [show (10 : ℕ) = 8 + 1 + 1 from rfl, Sphincs.foldPath.eq_2 (l := 8 + 1), Sphincs.foldPath.eq_2 (l := 8)]
  simp only [Id.run_bind]
  generalize Id.run (Sphincs.foldPath _ _ _ 8 _) = c8
  rw [b8, b9, d9, d10]
  simp only [Sphincs.Verification.tweakableHash, Sphincs.hashDomainFields, spTopNode, spTopAddr, spOrder,
    Sphincs.nodePayload, hτ]
  cases h % 2 == 0 <;> cases h / 2 % 2 == 0 <;> rfl


/-- **The FORS key the verifier recovers** is `T_k` of the trees' roots at the digest's leaves. -/
theorem spForsPk_eq (pk : Sphincs.PublicKeyFields) (σ : Sphincs.SignatureFields) (msg : HashSig.Message) :
    spForsPk pk σ msg = Id.run (Sphincs.Verification.forsPublicKey (m := Id) keccakF1600 pk.publicSeed
      (spIndex pk σ msg) fun ch => Id.run (Sphincs.Verification.forsTreeRecover (m := Id) keccakF1600
        pk.publicSeed (spIndex pk σ msg) ch (Sphincs.digestForsLeaves (spMsgDigest pk σ msg) ch)
        (σ.forsOpening ch))) := by
  simp only [spForsPk, Sphincs.Verification.forsRecover, Id.run_bind, sp_sequenceFin_id]
  rfl

/-- A digest's little-endian bytes determine it. -/
theorem le18_inj {a b : Sphincs.Digest}
    (h : HashSig.littleEndianBytes 18 a = HashSig.littleEndianBytes 18 b) : a = b := by
  have := congrArg (HashSig.ofLittleEndianBytes 18) h
  exact (HashSig.ofLittleEndianBytes_littleEndianBytes_digest a).symm.trans
    (this.trans (HashSig.ofLittleEndianBytes_littleEndianBytes_digest b))

/-! ## Verification -/

theorem spLayerArgs_eval0 :
    (spLayerArgs 0).map (Tm.eval ρ) = [ρ (.c 0), ρ (.c 1), ρ (.hx spK0), (spLayerCell spT0).eval ρ,
      ρ (.fk 6), ρ (.win 0)] := rfl

theorem spLayerArgs_eval1 :
    (spLayerArgs 1).map (Tm.eval ρ) = [ρ (.c 0), spC1.eval ρ, ρ (.hx spK1), (spLayerCell spT1).eval ρ,
      ρ (.t 0), ρ (.win 1)] := rfl

theorem spLayerArgs_eval2 :
    (spLayerArgs 2).map (Tm.eval ρ) = [ρ (.c 0), spC2.eval ρ, ρ (.hx spT1),
      (Tm.add (nc spTreeType) (.mul (yShl 8) (.v (.hx spH3)))).eval ρ, ρ (.t 1), ρ (.win 2)] := rfl

theorem eval_spC (k : ℕ) (hk : k = 16 ∨ k = 17) :
    (Tm.add (.v (SphName.c 1)) (yShl k)).eval ρ = ρ (.c 1) + word 0 (2 ^ 16 * (k - 15)) := by
  simp only [Tm.eval, eval_yShl]
  rcases hk with rfl | rfl <;> rfl

/-- The top layer's window cell `TREE + y x^8 hx[H3]`. -/
theorem spTopCell_eval {w : ℕ} (hw : w < 4) (eH3 : ρ (.hx spH3) = word w 0) :
    (Tm.add (nc spTreeType) (.mul (yShl 8) (.v (SphName.hx spH3)))).eval ρ =
      word (2 ^ 40 * 0 + 2 ^ 32 * Sphincs.AddressType.tree.word) (2 ^ 8 * w) := by
  simp only [Tm.eval, eval_yShl, eH3]
  rw [word_y_mul (by norm_num) (by omega), word_add_word, spTreeType_eq, Nat.xor_zero, Nat.zero_xor,
    Nat.mul_zero, Nat.zero_add, Nat.mul_comm w]

/-- **`verify_lean_sphincs`'s commands verify the signature the values spell**, the claim's cells a
key's and a message's. -/
theorem sp_verify (hfree : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {κ : ℕ} (hκ : κ ≤ 32)
    {L : MemoryImage κ} (hrd : rd.read = L.read) (hbb : ByteBits rd.read (ρ .bb))
    (hs : Cmd.SatList rd ρ sphincsRef) {pk : Sphincs.PublicKey} {m : HashSig.Message}
    (hcan : spCs ρ = Node.LeanSphincsClaim.cells (pk, m)) {vals : SpSlot → List UInt8}
    (hfits : SpFits rd ρ vals) :
    Sphincs.verifyWithKeccak pk m (spSigOf ρ vals).toSignature = true := by
  obtain ⟨hpro, htrees, hfk, hlay, htop, hdig⟩ := sp_parts hs
  obtain ⟨hlen, hforsfit, hlayfit, htopfit⟩ := hfits
  obtain ⟨ρ0, hA0, hF0⟩ := hlayfit 0 (by decide)
  obtain ⟨ρ1, hA1, hF1⟩ := hlayfit 1 (by decide)
  obtain ⟨ρ2, hA2, hF2⟩ := hlayfit 2 (by decide)
  obtain ⟨hB0, eb0⟩ := spLayer_byte hA0
  obtain ⟨hB1, eb1⟩ := spLayer_byte hA1
  obtain ⟨hB2, eb2⟩ := spLayer_byte hA2
  set B0 := xWin ρ0 0
  set B1 := xWin ρ1 0
  set B2 := xWin ρ2 0
  set h := spTopH ρ with hh_def
  have hR := spRangeOK_of hκ hrd hpro hdig
  have hbw : ∀ l < 3, ∃ B < 256, ρ (.b l) = word B 0 := fun l hl => by
    interval_cases l
    exacts [⟨B0, hB0, eb0⟩, ⟨B1, hB1, eb1⟩, ⟨B2, hB2, eb2⟩]
  obtain ⟨hleaves, hidx⟩ := spDigest_sound hfree hbb hpro htrees htop hdig hR hbw hcan
  set pkf := pk.fields
  set σ' := spSigOf ρ vals
  set P := pkf.publicSeed
  have hDm : Id.run (Sphincs.Verification.messageDigest (m := Id) keccakF1600 pkf (spR ρ) m) =
      spMsgDigest pkf σ' m := rfl
  rw [hDm] at hleaves hidx
  rw [eb0, eb1, eb2, spCellNat_word (by omega) (by norm_num), spCellNat_word (by omega) (by norm_num),
    spCellNat_word (by omega) (by norm_num)] at hidx
  have hI : spIndex pkf σ' m = spIndexOf B0 B1 B2 h hB0 hB1 hB2 := by
    apply Fin.ext
    rw [spIndex, hidx]
    simp only [spIndexOf, spIdxOf, hh_def]
    ring
  set idx := spIndex pkf σ' m with hidx_def
  -- the index's pieces
  have hBf : ∀ l < 3, ([B0, B1, B2].getD l 0) < 256 := fun l hl => by interval_cases l <;> simpa
  have hbf : ∀ l < 3, ρ (.b l) = word ([B0, B1, B2].getD l 0) 0 := fun l hl => by
    interval_cases l <;> simpa
  obtain ⟨eH3, eT1, eT0, eK1, eK0⟩ := sp_hx hlay htop hBf hbf
  simp only [List.getD_cons_zero, List.getD_cons_succ] at eT1 eT0 eK1 eK0
  rw [← hh_def] at eH3 eT1 eT0 eK1 eK0
  have hhm := Nat.mod_lt h (show 4 > 0 by norm_num)
  have tr0 := spTree0 (h := h) hB0 hB1 hB2
  have lf0 := spLeaf0 (h := h) hB0 hB1 hB2
  have tr1 := spTree1 (h := h) hB0 hB1 hB2
  have lf1 := spLeaf1 (h := h) hB0 hB1 hB2
  have tr2 := spTree2 (h := h) hB0 hB1 hB2
  have lf2 := spLeaf2 (h := h) hB0 hB1 hB2
  rw [← hI] at tr0 lf0 tr1 lf1 tr2 lf2
  have hK0 : ρ (.hx spK0) = word (2 ^ 40 * (idx.val / 2 ^ 8) + idx.val % 2 ^ 8) 0 := by
    rw [eK0, hI]; simp only [spIndexOf, spIdxOf]; congr 1; omega
  -- FORS
  have hq0 := spQP_of_canon hcan
  set roots : Sphincs.ForsTreeIndex → Sphincs.Digest := fun ch =>
    Id.run (Sphincs.Verification.forsTreeRecover (m := Id) keccakF1600 P idx ch
      (Sphincs.forsLeafOfNat (spForsLeaf ρ ch)) (σ'.forsOpening ch)) with hroots_def
  have hroots : ∀ ch : Sphincs.ForsTreeIndex, spRootWindow ρ ch = HashSig.littleEndianBytes 18 (roots ch) :=
    fun ch => spForsTree_sound hrows ch.isLt (htrees ch ch.isLt) hq0 hK0 hlen
      (hforsfit ch ch.isLt).1 (hforsfit ch ch.isLt).2
  obtain ⟨q, hq, hTF, hvF⟩ := spForsKey_sound hfree hrows hfk hq0 hK0 roots hroots
  have hF : spForsPk pkf σ' m = Id.run (Sphincs.Verification.forsPublicKey (m := Id) keccakF1600 P idx roots) := by
    rw [spForsPk_eq]
    simp only [roots, hleaves]
    rfl
  have hvF' : outputValue (rd.out q) = HashSig.littleEndianBytes 18 (spForsPk pkf σ' m) := by
    rw [hF]; exact hvF
  -- layer 0
  obtain ⟨w0c0, w0c1, w0k, w0w, w0t, w0tk, -, hs0⟩ := spLayerAt_words hA0
  simp only [spLayerArgs_eval0, List.getD_cons_zero, List.getD_cons_succ] at w0c0 w0c1 w0k w0w w0t
  have hc0 : SpCells ρ0 P 0 (Sphincs.treeOfIndex 0 idx) (Sphincs.leafOfIndex 0 idx) 0 :=
    spCells_of (by rw [w0c0, w0c1]; exact hq0) (treeOfIndex_lt 0 idx)
      (by rw [w0k, eK0, tr0, lf0])
      (by rw [w0w, eval_spLayerCell (treeOfIndex_lt 0 idx) (by rw [eT0, tr0])])
  obtain ⟨sg0, S1, hT1, hv1⟩ := spLayer_sound_low (L := 0) hfree hrows hs0 (idx := idx) (by decide) hc0
    (by rw [lf0]; simp [B0]) hlen hF0 (σ := σ') rfl (fun _ => rfl) (fun _ _ => rfl) (by rw [w0t]; exact hTF) hvF'
  -- layer 1
  obtain ⟨w1c0, w1c1, w1k, w1w, w1t, w1tk, -, hs1⟩ := spLayerAt_words hA1
  simp only [spLayerArgs_eval1, List.getD_cons_zero, List.getD_cons_succ] at w1c0 w1c1 w1k w1w w1t
  rw [spC1, eval_spC 16 (Or.inl rfl)] at w1c1
  have hc1 : SpCells ρ1 P 1 (Sphincs.treeOfIndex 1 idx) (Sphincs.leafOfIndex 1 idx) 0 :=
    spCells_of (by rw [w1c0, w1c1]; exact spQP_layer hq0 1) (treeOfIndex_lt 1 idx)
      (by rw [w1k, eK1, tr1, lf1])
      (by rw [w1w, eval_spLayerCell (treeOfIndex_lt 1 idx) (by rw [eT1, tr1])])
  obtain ⟨sg1, S2, hT2, hv2⟩ := spLayer_sound_low (L := 1) hfree hrows hs1 (idx := idx) (by decide) hc1
    (by rw [lf1]; simp [B1]) hlen hF1 (σ := σ') rfl (fun _ => rfl) (fun _ _ => rfl)
    (by rw [w1t, ← w0tk]; exact hT1) hv1
  -- layer 2
  obtain ⟨w2c0, w2c1, w2k, w2w, w2t, w2tk, -, hs2⟩ := spLayerAt_words hA2
  simp only [spLayerArgs_eval2, List.getD_cons_zero, List.getD_cons_succ] at w2c0 w2c1 w2k w2w w2t
  have hC2 : spC2.eval ρ = ρ (.c 1) + word 0 (2 ^ 16 * 2) := by rw [spC2, eval_spC 17 (Or.inr rfl)]
  have hq2 : SpQP (ρ (.c 0)) (spC2.eval ρ) P 2 := by rw [hC2]; exact spQP_layer hq0 2
  have hc2 : SpCells ρ2 P 2 (Sphincs.treeOfIndex 2 idx) (Sphincs.leafOfIndex 2 idx) (h % 4) :=
    spCells_of (by rw [w2c0, w2c1]; exact hq2) (treeOfIndex_lt 2 idx)
      (by rw [w2k, eT1, tr2, lf2]; simp)
      (by rw [w2w, tr2]; exact spTopCell_eval hhm eH3)
  obtain ⟨sg2, S3, hT3, hv3⟩ := spLayer_sound (L := 2) hfree hrows hs2 (idx := idx) hc2
    (by rw [lf2]; simp [B2]) hlen hF2 (σ := σ') rfl (fun _ => rfl) (fun _ _ => rfl)
    (by rw [w2t, ← w1tk]; exact hT2) hv2
  -- the top
  obtain ⟨p, hp, hTp, hvp⟩ := spTop_node9 (h := h) hrows hq2 (by rw [← w2tk]; exact hT3) (hlen _)
    (htopfit 0 (by decide))
  have hroot := spTop_node10 (h := h) hrows hq2 hTp (hlen _) (htopfit 1 (by decide))
  rw [spRoot_canon hcan, hvp, hv3] at hroot
  have hup := spUp_top P idx σ' (spUp P idx σ' 1 (spUp P idx σ' 0 (spForsPk pkf σ' m))) hB2
    (by rw [lf2]; ring) tr2
  have hp8 : HashSig.littleEndianBytes 18 (Sphincs.Verification.layerPath σ' 2 8) = vals (.sib 2 8) :=
    le18_le18 (hlen _)
  have hp9 : HashSig.littleEndianBytes 18 (Sphincs.Verification.layerPath σ' 2 9) = vals (.sib 2 9) :=
    le18_le18 (hlen _)
  rw [hp8, hp9, ← hroot] at hup
  rw [← Sphincs.PublicKey.fields_toPublicKey pk, sphincs_verify_iff]
  exact ⟨sg0, sg1, sg2, le18_inj hup⟩

/-- **`verify_lean_sphincs(signer, byte_bits)` is sound**, inline in `main_loop3` as `sphSeg`: the
claim at the pointer is the Keccak-256 of the hinted cells, and when those are a key's and a
message's, every signature the rows fit verifies the message under the key. -/
theorem verify_lean_sphincs_sound :
    verify_lean_sphincs_sound_Spec sphSeg sphSigner sphBb (fun σ => spCs (sphMap.rho σ))
      (fun rd σ vals => SpFits rd (sphMap.rho σ) vals) (fun σ vals => spSigOf (sphMap.rho σ) vals) := by
  intro C rd hSR hC σ rest next kret hbb hb
  obtain ⟨hfree, hrows, κ, hκ, L, hrd⟩ := hSR
  obtain ⟨hr, hs, hp⟩ := sphincs_fwd_layer hC hb
  have hsig : sphMap.rho σ .signer = σ sphSigner := hp (sphSigner.idx, .signer) (List.mem_cons_self ..)
  have hbbe : sphMap.rho σ .bb = σ sphBb :=
    hp (sphBb.idx, .bb) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  refine ⟨hr, hsig ▸ spClaim_sound hfree (sp_parts hs).1, fun pk m hcan vals hfits => ?_⟩
  exact sp_verify hfree hrows hκ hrd (hbbe ▸ hbb) hs hcan hfits

end
end LeanVM.Guest.B1.Sig
