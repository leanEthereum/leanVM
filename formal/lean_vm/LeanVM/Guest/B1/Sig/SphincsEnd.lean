/-
  LeanVM.Guest.B1.Sig.SphincsEnd

  `verify_lean_sphincs` is sound, inline in `main_loop3`: its link, the meaning of its rows and of
  its three `sp_layer` calls, assembled into leanSPHINCS verification.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsSig
public import LeanVM.Guest.B1.Sig.SphincsLinksAll
public import LeanVM.Guest.B1.Sig.SpLayerMeaning
public import LeanVM.Guest.B1.Sig.SpTop
public import LeanVM.Guest.B1.Sig.SpIndex
public import LeanVM.Guest.B1.Sig.SphincsVerify
public import LeanVM.Guest.B1.Sig.KClaim
public import LeanVM.Guest.B1.Sig.SphincsDigest
public import LeanVM.Guest.B1.Sig.SphincsFors
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.Value.Tower
import Mathlib.Tactic.IntervalCases

/-!
# `verify_lean_sphincs`, sound

The link (`sphincs_fwd_le`) gives the reference commands at the map's names, and the claim's row
hashes the hinted cells (`spClaim_sound`). With the claim's cells a key's and a message's, the
check's rows verify the signature by parts (`verifyBytes_of`): the digest gives the windows' index
and the FORS leaves, and the FORS trees and key reach the FORS key in `fkey` (`sp_lower_sound`), and
the hypertree (`sp_hypertree`) signs it layer by layer: each layer's call
reads `P` and its key's tree and leaf (`spLayerCells_of`, the index's pieces `sp_hx_pins`), so its
key slot holds the key its WOTS+C signature reaches (`sp_layer_sound`), and its path's windows climb
from it (`sp_low_path`, `sp_top_path`), the top one to the root in the claim's cells `3`, `4`, the
key's (`spRoot_canon`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

/-! ## Words -/

/-- `y x^8` times a number below `2^56`. -/
theorem sp_y_mul {h : ℕ} (hh : 2 ^ 8 * h < 2 ^ 64) : word 0 256 * word h 0 = word 0 (2 ^ 8 * h) := by
  rw [show word h 0 = ofK (K.ofBits h) from rfl, show word 0 256 = E.ofLimbs (K.ofBits 0) (K.ofBits (2 ^ 8)) from rfl,
    LeanVM.Guest.Value.ofLimbs_mul_ofK, K.ofBits_zero, zero_mul, LeanVM.Guest.Value.ofBits_two_pow_mul hh]
  rfl

/-- The index's numbers in the three layers: its trees and leaves. -/
theorem position_eq {i : ℕ} (hi : i < 2 ^ 28) :
    Sphincs.position i 0 = (i / 32, i % 32) ∧ Sphincs.position i 1 = (i / 2 ^ 10, i / 32 % 32) ∧
      Sphincs.position i 2 = (0, i / 2 ^ 10) := by
  refine ⟨?_, ?_, ?_⟩ <;> refine Prod.ext ?_ ?_ <;> simp [Sphincs.position, Sphincs.layerHeights] <;> omega

/-! ## A layer's call -/

/-- **A layer's call's words**: its valuation's parameters are the call's arguments, its key the
call's returned slot, and it satisfies `sp_layer`'s body. -/
theorem spLayerAt_words {l : ℕ} (hl : l < 3) {ρ' : LName → E} (h : SpLayerAt rd ρ l ρ') :
    ρ' (.c 0) = ρ (.c 0) ∧ ρ' (.c 1) = (spCl l).eval ρ ∧ ρ' .kc = ((spLayerArgs l).getD 2 (kn 0)).eval ρ ∧
      ρ' (.m 0) = ((spLayerArgs l).getD 3 (kn 0)).eval ρ ∧ ρ' (.m 1) = ((spLayerArgs l).getD 4 (kn 0)).eval ρ ∧
      ρ' (.key 0) = ρ (.t l 0) ∧ ρ' (.key 1) = ρ (.t l 1) ∧ Cmd.SatList rd ρ' spLayerRef.body := by
  obtain ⟨hp, hb, hr⟩ := h
  simp only [spLayerRef, spLayerParams, List.map_cons, List.map_nil, Tm.eval, List.cons.injEq, and_true] at hp hr
  interval_cases l <;> simp only [spLayerArgs, List.map_cons, List.map_nil, List.cons.injEq, and_true,
    ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ, one_ne_zero, OfNat.ofNat_ne_zero,
    OfNat.ofNat_ne_one] at hp ⊢ <;>
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2, hr.1, hr.2, hb⟩

/-- **A layer's call reads `P` and its key's tree and leaf**: its QP cells the claim's with the
layer, its chain cell `x^40 τ + e`. -/
theorem spLayerCells_of {P : Sphincs.Bytes} (hq : SpQP (ρ (.c 0)) (ρ (.c 1)) P) {l : ℕ} (hl : l < 3)
    {ρ' : LName → E} (h : SpLayerAt rd ρ l ρ') {tree leaf : ℕ} (ht : tree < 2 ^ 24) (hlf : leaf < 2 ^ 32)
    (hkc : ((spLayerArgs l).getD 2 (kn 0)).eval ρ = word (2 ^ 40 * tree + leaf) 0) :
    SpLayerCells ρ' P l tree leaf := by
  obtain ⟨e0, e1, ek, -⟩ := spLayerAt_words hl h
  obtain ⟨c1a, c1b⟩ := spCl_lanes (ρ := ρ) hl
  exact ⟨hq.length, by rw [e0]; exact hq.low0, by rw [e0]; exact hq.lane0, by rw [e1, c1a]; exact hq.lane1,
    by rw [e1, c1b, hq.lane2], by omega, ht, hlf, by rw [ek, hkc]⟩

/-! ## The index's cells -/

/-- **The cells the index's pieces build**: the layers' chain cells and window cells. -/
theorem sp_index_cells (hs : Cmd.SatList rd ρ spLayers) :
    let i := spIndexOf ρ
    spK0.eval ρ = word (2 ^ 40 * (i / 32) + i % 32) 0 ∧ spK1.eval ρ = word (2 ^ 40 * (i / 2 ^ 10) + i / 32 % 32) 0 ∧
      ρ (.hx 2) = word (2 ^ 40 * 0 + i / 2 ^ 10) 0 ∧
      (spLowCell 0).eval ρ = word (2 ^ 40 * (i / 32) + 2 ^ 32 * 2) (2 ^ 8 * 0) ∧
      (spLowCell 1).eval ρ = word (2 ^ 40 * (i / 2 ^ 10) + 2 ^ 32 * 2) (2 ^ 8 * 0) ∧
      ∀ w < 3, (spTopCell w).eval ρ =
        word (2 ^ 40 * 0 + 2 ^ 32 * 2) (2 ^ 8 * (i / 2 ^ 10 / 2 ^ (spTopLo w + spTopN w))) := by
  intro i
  obtain ⟨p0, p1, p2, p3, p4, hi⟩ := sp_hx_pins hs
  have t0 : (Tm.add (sv (.hx 1)) (.mul (sv (.hx 2)) (kn 32))).eval ρ = word (i / 32) 0 := by
    have e32 : word 32 0 = word (2 ^ 5) 0 := by norm_num
    show ρ (.hx 1) + ρ (.hx 2) * word 32 0 = _
    rw [e32, p1, p2, word_mul_two_pow (by omega), add_comm, word_add_low (by omega)]
    congr 1
    omega
  have k0 : ∀ c, c < 2 ^ 40 → (Tm.add (.mul (.add (sv (.hx 1)) (.mul (sv (.hx 2)) (kn 32))) (kn (2 ^ 40))) (kn c)).eval ρ =
      word (2 ^ 40 * (i / 32) + c) 0 := fun c hc => by
    show (Tm.add (sv (.hx 1)) (.mul (sv (.hx 2)) (kn 32))).eval ρ * word (2 ^ 40) 0 + word c 0 = _
    rw [t0, word_mul_two_pow (by omega), word_add_low hc]
  have k1 : ∀ c, c < 2 ^ 40 → (Tm.add (.mul (sv (.hx 2)) (kn (2 ^ 40))) (kn c)).eval ρ =
      word (2 ^ 40 * (i / 2 ^ 10) + c) 0 := fun c hc => by
    show ρ (.hx 2) * word (2 ^ 40) 0 + word c 0 = _
    rw [p2, word_mul_two_pow (by omega), word_add_low hc]
  refine ⟨?_, ?_, by rw [p2, Nat.mul_zero, Nat.zero_add], ?_, ?_, fun w hw => ?_⟩
  · show (Tm.add (.mul (.add (sv (.hx 1)) (.mul (sv (.hx 2)) (kn 32))) (kn (2 ^ 40))) (sv (.hx 0))).eval ρ = _
    rw [show (Tm.add (.mul (.add (sv (.hx 1)) (.mul (sv (.hx 2)) (kn 32))) (kn (2 ^ 40))) (sv (.hx 0))).eval ρ =
      (Tm.add (sv (.hx 1)) (.mul (sv (.hx 2)) (kn 32))).eval ρ * word (2 ^ 40) 0 + ρ (.hx 0) from rfl,
      t0, p0, word_mul_two_pow (by omega), word_add_low (by omega)]
  · show (Tm.add (.mul (sv (.hx 2)) (kn (2 ^ 40))) (sv (.hx 1))).eval ρ = _
    rw [show (Tm.add (.mul (sv (.hx 2)) (kn (2 ^ 40))) (sv (.hx 1))).eval ρ = ρ (.hx 2) * word (2 ^ 40) 0 +
      ρ (.hx 1) from rfl, p2, p1, word_mul_two_pow (by omega), word_add_low (by omega)]
  · rw [Nat.mul_zero, show (spLowCell 0) = .add (.mul (.add (sv (.hx 1)) (.mul (sv (.hx 2)) (kn 32)))
      (kn (2 ^ 40))) (kn spTreeType) from rfl, k0 _ (by decide)]
    rfl
  · rw [Nat.mul_zero, show (spLowCell 1) = .add (.mul (sv (.hx 2)) (kn (2 ^ 40))) (kn spTreeType) from rfl,
      k1 _ (by decide)]
    rfl
  · have hd : ∀ k, i / 2 ^ 10 / 2 ^ k = i / 2 ^ (10 + k) := fun k => by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
    interval_cases w
    · show word (2 ^ 33) 0 + word 0 256 * ρ (.hx 3) = _
      rw [p3, sp_y_mul (by omega), word_add_word, hd]
      congr 1
      simp [spTopLo, spTopN]
      rfl
    · show word (2 ^ 33) 0 + word 0 256 * ρ (.hx 4) = _
      rw [p4, sp_y_mul (by omega), word_add_word, hd]
      congr 1
      simp [spTopLo, spTopN]
      rfl
    · show word (2 ^ 33) 0 = _
      rw [hd, show 10 + (spTopLo 2 + spTopN 2) = 28 from rfl, Nat.div_eq_of_lt hi]
      norm_num

/-! ## The hypertree -/

/-- **The hypertree verifies**: with `P` in the QP cells and the FORS key `M0` in `fkey`, each layer
reaches the next layer's signed value from its own, the top one the root the claim's cells `3`, `4`
hold. -/
theorem sp_hypertree {P : Sphincs.Bytes} (hq : SpQP (ρ (.c 0)) (ρ (.c 1)) P) (hs : Cmd.SatList rd ρ spLayers)
    {vals : SpSlot → Vector UInt8 18} (hfit : SpFits rd ρ vals) {M0 : List UInt8}
    (hM0 : SlotOf (ρ (.fkey 0)) (ρ (.fkey 1)) M0) :
    ∃ M1 M2, Id.run (Sphincs.verifyLayer (m := Id) keccakF1600 P (spIndexOf ρ) 0 M0 (spLayerBytes vals 0)) = some M1 ∧
      Id.run (Sphincs.verifyLayer (m := Id) keccakF1600 P (spIndexOf ρ) 1 M1 (spLayerBytes vals 1)) = some M2 ∧
      Id.run (Sphincs.verifyLayer (m := Id) keccakF1600 P (spIndexOf ρ) 2 M2 (spLayerBytes vals 2)) =
        some (streamWindow 2 (ρ (.c 3)) (ρ (.c 4))) := by
  obtain ⟨-, -, hlay, hpath⟩ := hfit
  obtain ⟨hl, ht⟩ := sp_layers_arms hs
  obtain ⟨-, -, -, -, -, hi⟩ := sp_hx_pins hs
  obtain ⟨ek0, ek1, ek2, ec0, ec1, ect⟩ := sp_index_cells hs
  set i := spIndexOf ρ with hi_def
  obtain ⟨pos0, pos1, pos2⟩ := position_eq hi
  have a0 := (hl 0 (by omega)).1
  have a1 := (hl 1 (by omega)).1
  have a2 := (ht 0 (by omega)).1
  have a3 := (ht 1 (by omega)).1
  have a4 := (ht 2 (by omega)).1
  simp only [spWinArms] at a0 a1 a2 a3 a4
  norm_num at a0 a1 a2 a3 a4
  have hP := hq.length
  -- layer 0
  obtain ⟨ρ0, hA0, hF0⟩ := hlay 0 (by omega)
  obtain ⟨-, -, -, m00, m01, k00, k01, hb0⟩ := spLayerAt_words (by omega) hA0
  obtain ⟨K0, hw0, hK0⟩ := sp_layer_sound (spLayerCells_of hq (by omega) hA0 (tree := i / 32) (leaf := i % 32)
    (by omega) (by omega) ek0) hb0 (M := M0) (by rw [m00, m01]; exact hM0) hF0
  rw [k00, k01] at hK0
  have leaf0 : spWinArm ρ 0 % 32 = i % 32 := by rw [hi_def]; unfold spIndexOf; omega
  have hp0 := sp_low_path hP (l := 0) (by omega) hq.low0 hq.lane0 hq.lane1 hq.lane2 (tree := i / 32)
    (leaf := i % 32) (by omega) (by omega) ec0 (vals := vals) (fun z hz => by
      have := hpath 0 (by omega) z (show z < 5 from hz)
      simpa [spPathCmd, leaf0] using this) hK0
  -- layer 1
  obtain ⟨ρ1, hA1, hF1⟩ := hlay 1 (by omega)
  obtain ⟨-, -, -, m10, m11, k10, k11, hb1⟩ := spLayerAt_words (by omega) hA1
  obtain ⟨K1, hw1, hK1⟩ := sp_layer_sound (spLayerCells_of hq (by omega) hA1 (tree := i / 2 ^ 10)
    (leaf := i / 32 % 32) (by omega) (by omega) ek1) hb1 (by rw [m10, m11]; exact hp0) hF1
  rw [k10, k11] at hK1
  have leaf1 : spWinArm ρ 1 % 32 = i / 32 % 32 := by rw [hi_def]; unfold spIndexOf; omega
  have hp1 := sp_low_path hP (l := 1) (by omega) hq.low0 hq.lane0 hq.lane1 hq.lane2 (tree := i / 2 ^ 10)
    (leaf := i / 32 % 32) (by omega) (by omega) ec1 (vals := vals) (fun z hz => by
      have := hpath 1 (by omega) z (show z < 5 from hz)
      simpa [spPathCmd, leaf1] using this) hK1
  -- layer 2
  obtain ⟨ρ2, hA2, hF2⟩ := hlay 2 (by omega)
  obtain ⟨-, -, -, m20, m21, k20, k21, hb2⟩ := spLayerAt_words (by omega) hA2
  obtain ⟨K2, hw2, hK2⟩ := sp_layer_sound (spLayerCells_of hq (by omega) hA2 (tree := 0) (leaf := i / 2 ^ 10)
    (by omega) (by omega) ek2) hb2 (by rw [m20, m21]; exact hp1) hF2
  rw [k20, k21] at hK2
  have hp2 := sp_top_path hP hq.low0 hq.lane0 hq.lane1 hq.lane2 (leaf := i / 2 ^ 10) (by omega) ect
    (vals := vals) (fun w hw r hr => by
      have hz : spTopLo w + r < 18 := by interval_cases w <;> simp [spTopLo, spTopN] at hr ⊢ <;> omega
      have := hpath 2 (by omega) (spTopLo w + r) (show spTopLo w + r < 18 from hz)
      have hwin : spTopWin (spTopLo w + r) = w := by
        interval_cases w <;> simp [spTopLo, spTopN, spTopWin] at hr ⊢ <;> omega
      have harm : spWinArm ρ (w + 2) % 2 ^ spTopN w = i / 2 ^ 10 / 2 ^ spTopLo w % 2 ^ spTopN w := by
        rw [hi_def]; unfold spIndexOf
        interval_cases w <;> simp only [spTopLo, spTopN] <;> norm_num <;> omega
      simpa [spPathCmd, hwin, harm] using this) hK2
  -- the layers
  have hlen : ∀ l, ((vals (.ctr l)).toList.take 4).length = 4 := fun l => by simp
  have hch : ∀ l, (spChainBytes vals l).length = Sphincs.chainCount * Sphincs.valueBytes := fun l => by
    simp [spChainBytes, length_valsBytes, Sphincs.chainCount, Sphincs.valueBytes, Nat.mul_comm]
  refine ⟨_, _, verifyLayer_of _ (hlen 0) (hch 0) (by rw [pos0]; exact hw0) (by rw [pos0]),
    verifyLayer_of _ (hlen 1) (hch 1) (by rw [pos1]; exact hw1) (by rw [pos1]),
    verifyLayer_of _ (hlen 2) (hch 2) (by rw [pos2]; exact hw2) (by rw [pos2]; exact hp2.symm)⟩

/-! ## The claim -/

/-- The claim row's read words: the eight cells, the padding cell, the zero capacity. -/
theorem spClaim_ins (ρ : SphName → E) :
    ((List.range 8).map (fun i => sv (SphName.c i)) ++ [kn (2 ^ 63 + 1)] ++ capZero).map (Tm.eval ρ) =
      spCs ρ ++ [claimPad, 0, 0, 0, 0] := by
  simp [spCs, Tm.eval, claimPad, capZero, List.range_succ]
  rfl

/-- **The claim at the pointer is the digest of the hinted cells.** -/
theorem spClaim_sound (hs : Cmd.SatList rd ρ spPrologue) :
    ClaimAt rd (ρ .signer) (Node.cellsDigest (spCs ρ)) := by
  simp only [spPrologue, Cmd.satList_append] at hs
  obtain ⟨hl0, hl1, hk, -⟩ := hs.1.1.1
  change LoadHolds rd (ρ .signer) 0 (ρ (.sk 0)) at hl0
  change LoadHolds rd (ρ .signer) 1 (ρ (.sk 1)) at hl1
  change KeccakWords (((List.range 8).map (fun i => sv (SphName.c i)) ++ [kn (2 ^ 63 + 1)] ++ capZero).map
    (Tm.eval ρ)) [ρ (.sk 0), ρ (.sk 1)] 0 (.ofBits { w0 := true, w1 := true }) at hk
  rw [spClaim_ins] at hk
  obtain ⟨-, -, v, input, hin, hwr⟩ := hk
  have hcs : (spCs ρ).length = 8 := by simp [spCs]
  rw [cellsOf_plain (by decide), keccakInput_claim (by decide) (by decide) _ hcs] at hin
  rw [← Option.some.inj hin] at hwr
  obtain ⟨h0, h1⟩ := claim_outputs _ hcs
  unfold KeccakWrites at hwr
  rw [ite_eq_right (by decide)] at hwr
  have e0 := hwr.1 (by decide)
  have e1 := hwr.2 (by decide)
  rw [h0] at e0
  rw [show (KeccakFlags.ofBits { w0 := true, w1 := true }).trunc = false by decide, h1] at e1
  simp only [List.getD_cons_zero, List.getD_cons_succ] at e0 e1
  refine ⟨?_, ?_⟩
  · simpa [digestCells, Node.cellsDigest, e0] using hl0
  · simpa [digestCells, Node.cellsDigest, e1] using hl1

/-- **A canonical claim's root**: its cells `3` and `4` hold the key's root at byte `4`. -/
theorem spRoot_canon {pk : Sphincs.PublicKey} {m : HashSig.Message}
    (hc : spCs ρ = Node.LeanSphincsClaim.cells (pk, m)) :
    streamWindow 2 (ρ (.c 3)) (ρ (.c 4)) = spRoot pk := by
  obtain ⟨-, -, -, h3, h4, -⟩ := spCell_canon hc
  let X := Sphincs.messageDigestInput (List.replicate 18 0) (spP pk) (spRoot pk) m.bytes.toList
  have hX : X.length = 132 := length_mdi (by simp) (length_spP pk) (length_spRoot pk) (by simp)
  have hB : (padBlock X).length = 136 := by rw [length_padBlock _ (by rw [hX]; decide)]; rfl
  have h3' : ρ (.c 3) = cellL (padBlock X) 4 := h3
  have h4' : ρ (.c 4) = cellL (padBlock X) 6 := h4
  rw [h3', h4']
  show ((cellBytes (cellL (padBlock X) 4) ++ cellBytes (cellL (padBlock X) 6)).drop 4).take 18 = _
  rw [cellBytes_ofLanes (by rw [hB]; decide), cellBytes_ofLanes (by rw [hB]; decide),
    show 8 * 6 = 8 * 4 + 16 from rfl, ← List.drop_drop, ← List.take_add, List.drop_take, List.take_take,
    List.drop_drop, show min 18 (16 + 16 - 4) = 18 from rfl, show 4 + 8 * 4 = 36 from rfl,
    padBlock_eq _ (by rw [hX]; decide), List.append_assoc, List.append_assoc,
    List.drop_append_of_le_length (by rw [hX]; decide),
    List.take_append_of_le_length (by rw [List.length_drop, hX]; decide)]
  simp only [X, Sphincs.messageDigestInput, List.append_assoc]
  simp only [List.drop_append, List.length_replicate, length_spP, List.drop_eq_nil_of_le
    (show (List.replicate 18 (0 : UInt8)).length ≤ 36 by simp), List.nil_append, List.drop_eq_nil_of_le
    (show (spP pk).length ≤ 36 - 18 by simp), show 36 - 18 - 18 = 0 from rfl, List.drop_zero]
  exact List.take_left' (length_spRoot pk)

/-! ## Verification -/

/-- **`verify_lean_sphincs`'s commands verify the signature the values spell**, the claim's cells a
key's and a message's. -/
theorem sp_verify (hs : Cmd.SatList rd ρ sphincsRef) {pk : Sphincs.PublicKey} {m : HashSig.Message}
    (hc : spCs ρ = Node.LeanSphincsClaim.cells (pk, m)) {vals : SpSlot → Vector UInt8 18}
    (hfit : SpFits rd ρ vals) : Sphincs.verifyWithKeccak pk m (spSigOf vals) = true := by
  obtain ⟨hd, hF⟩ := sp_lower_sound hs hc hfit
  have hL : Cmd.SatList rd ρ spLayers := by
    simp only [sphincsRef, Cmd.satList_append] at hs
    exact hs.1.2
  obtain ⟨M1, M2, h0, h1, h2⟩ := sp_hypertree (spQP_canon hc) hL hfit hF
  rw [spRoot_canon hc] at h2
  show Id.run (Sphincs.verifyBytes (m := Id) keccakF1600 pk.bytes.toList m.bytes.toList (spSigOf vals).bytes.toList) = true
  rw [spSigOf_bytes, spSigBytes_eq]
  exact verifyBytes_of keccakF1600 (by simp) (by simp) (by simp [Sphincs.valueBytes]) (length_spForsBytes vals)
    (by rw [length_spLayerBytes]; rfl) (by rw [length_spLayerBytes]; rfl) (by rw [length_spLayerBytes]; rfl)
    hd rfl h0 h1 h2

/-- **`verify_lean_sphincs(signer)` is sound**, inline in `main_loop3` as `sphSeg`: the claim at the
pointer is the Keccak-256 of the hinted cells, and when those are a key's and a message's, every
signature whose values fit the check's rows verifies the message under the key. -/
theorem verify_lean_sphincs_sound :
    verify_lean_sphincs_sound_Spec sphSeg sphSigner (fun σ => spCs (sphMap.rho σ))
      (fun rd σ vals => SpFits rd (sphMap.rho σ) vals) spSigOf := by
  intro C rd hC σ rest next kret hb
  obtain ⟨hr, hs, hp⟩ := sphincs_fwd_le hC hb
  have hsig : sphMap.rho σ .signer = σ sphSigner := hp (sphSigner.idx, .signer) (List.mem_cons_self ..)
  refine ⟨hr, ?_, fun pk m hcan vals hfits => sp_verify hs hcan hfits⟩
  rw [← hsig]
  simp only [sphincsRef, Cmd.satList_append] at hs
  exact spClaim_sound hs.1.1.1.1

end
end LeanVM.Guest.B1.Sig
