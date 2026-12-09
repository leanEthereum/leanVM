/-
  LeanVM.Guest.B1.Sig.XmssHonestPath

  `verify_lean_xmss` is complete: under the honest valuation, the leaf, the path's windows and the
  root's loads hold, so every command does.
-/

module

public import LeanVM.Guest.B1.Sig.XmssHonest
import LeanVM.Guest.B1.Sig.SpWotsSem
import LeanVM.Guest.Value.Bits

/-!
# `verify_lean_xmss` is complete

Under the honest valuation (`LxInput.val`) of a claim leanXMSS verifies:

* `LxInput.leaf_sat`: the leaf's sponge at the side `L mod 2`, its states the absorbed blocks';
* `LxInput.node_succ`, `LxInput.level_sat`: each level's parent is the scheme's next node, held at
  the window the next level reads;
* `LxInput.window_sat`: each window's range check and arm, its shift `his[w]` and the next side;
* `lxRef_complete`: every command of `verify_lean_xmss` holds, the names before the check kept.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open HashSig HashSig.OverPermutation LeanXmss LeanXmss.Verification

@[expose] public section

namespace LxInput

variable (X : LxInput) {rd : Reader} {pre : ℕ → E}

private theorem lit_eq_eOfNat' {n : ℕ} (h : n < 2 ^ 64) : lit n = eOfNat n := by
  rw [lit, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, Nat.zero_mod, word_eOfNat]

private theorem word_pow_ofK' {a : ℕ} (h : a < 64) : word (2 ^ a) 0 = ofK (addressOfIndex a) := by
  rw [word_two_pow h, gen_pow_eq_ofK]

private theorem bit_mod8 (x j : ℕ) (hj : j < 8) : x % 2 ^ 8 / 2 ^ j % 2 = x / 2 ^ j % 2 := by
  rw [show (2 : ℕ) ^ 8 = 2 ^ j * 2 ^ (8 - j) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]

private theorem levels_le (w : ℕ) : lxLevels w ≤ 7 := by unfold lxLevels; split <;> omega

theorem K_lt {w : ℕ} (hw : w < 5) : X.K w < 2 ^ (lxLevels w + if w = 4 then 0 else 1) := by
  unfold K lxLevels
  by_cases h4 : w = 4
  · subst h4
    simp only [show ¬ (4 : ℕ) < 4 by decide, ite_false, ite_true, Nat.add_zero]
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact X.L_lt
  · simp only [show w < 4 by omega, ite_true, h4, ite_false]
    exact Nat.mod_lt _ (by positivity)

/-- **Bit `j` of window `w`'s arm** is bit `7 w + j` of the index. -/
theorem K_bit {w j : ℕ} (hw : w < 5) (hj : j < 8) : X.K w / 2 ^ j % 2 = X.L / 2 ^ (7 * w + j) % 2 := by
  rw [pow_add, ← Nat.div_div_eq_div_mul]
  unfold K
  by_cases h4 : w < 4
  · rw [ite_eq_left h4]; exact bit_mod8 _ _ hj
  · obtain rfl : w = 4 := by omega
    rfl

/-- Window `w`'s levels' bits of the index are those of its arm. -/
theorem K_mod_levels {w : ℕ} (hw : w < 5) : X.L / 2 ^ (7 * w) % 2 ^ lxLevels w = X.K w % 2 ^ lxLevels w := by
  unfold K lxLevels
  by_cases h4 : w = 4
  · subst h4; rfl
  · simp only [show w < 4 by omega, ite_true, h4, ite_false]
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by norm_num))]

theorem node_lt (z : ℕ) : X.node z < 2 ^ 144 := BitVec.isLt _

/-- **The window a level writes its parent at** is the next node's. -/
theorem outW_eq {w r : ℕ} (hw : w < 5) (hr : r < lxLevels w) :
    (lxOutW w (X.K w) r).val = X.winZ (7 * w + r + 1) := by
  have hK := X.K_lt hw
  have hl := levels_le w
  simp only [lxOutW, lxOutWin, winZ]
  by_cases hlast : r + 1 = lxLevels w
  · rw [ite_eq_right (fun h => h hlast)]
    by_cases h4 : w = 4
    · subst h4
      have : r = 3 := by simp [lxLevels] at hlast; omega
      subst this
      rfl
    · have h7 : lxLevels w = 7 := ite_eq_right h4
      have hz : 7 * w + r + 1 < 32 := by omega
      rw [ite_eq_right h4, ite_eq_left hz, h7]
      rw [h7, ite_eq_right h4] at hK
      have hb := X.K_bit hw (j := 7) (by norm_num)
      have hlt : X.K w / 2 ^ 7 < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]; simpa using hK
      rw [Nat.mod_eq_of_lt hlt] at hb
      rw [hb, show 7 * w + 7 = 7 * w + r + 1 by omega]
      have := Nat.mod_lt (X.L / 2 ^ (7 * w + r + 1)) (show 0 < 2 by norm_num)
      omega
  · have hz : 7 * w + r + 1 < 32 := by
      unfold lxLevels at hr hlast; split_ifs at hr hlast <;> omega
    rw [ite_eq_left hlast, ite_eq_left hz, X.K_bit hw (j := r + 1) (by omega),
      show 7 * w + (r + 1) = 7 * w + r + 1 by ring]
    have := Nat.mod_lt (X.L / 2 ^ (7 * w + r + 1)) (show 0 < 2 by norm_num)
    omega

/-- **A level's parent is the scheme's next node**: the parent of the node at height `z = 7 w + r`
and the signature's sibling, at the level's address cell, in the order bit `z` of the index says. -/
theorem node_succ {w r : ℕ} (hw : w < 5) (hr : r < lxLevels w) :
    X.node (7 * w + r + 1) = lxParent X.plo (lxNodeAt (X.val rd pre) w (X.K w) r)
      (X.K w / 2 ^ r % 2) (X.node (7 * w + r)) (X.sib w r).toNat := by
  have hl := levels_le w
  have hz : 7 * w + r < 32 := by unfold lxLevels at hr; split_ifs at hr <;> omega
  have hat := cellNat_lxNodeAt (ρ := X.val rd pre) (L := X.L) (k := X.K w) X.L_lt hw hr X.ptail_lt
    (fun _ => rfl) (X.K_mod_levels hw)
  have hbit : X.sig.leafIndex.val.testBit (7 * w + r) = true ↔ X.K w / 2 ^ r % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff, X.K_bit hw (j := r) (by omega)]
    rfl
  have hsib : (if h : 7 * w + r < logLifetime then X.sig.authenticationPath ⟨7 * w + r, h⟩ else 0) =
      X.sib w r := by
    rw [dite_eq_left (show 7 * w + r < logLifetime from hz), sib, dite_eq_left hz]
  have hS : (X.sib w r).toNat < 2 ^ 144 := BitVec.isLt _
  unfold node
  rw [treeFold_succ, tweakableHash_eq]
  unfold lxParent
  by_cases hb : X.K w / 2 ^ r % 2 = 1
  · rw [ite_eq_left (hbit.mpr hb), ite_eq_right (show ¬ X.K w / 2 ^ r % 2 = 0 by omega),
      nodePayload_leBytes, hsib]
    have := lxPair_eq (plo := X.plo) (ptail := X.ptail) _ hS (X.node_lt (7 * w + r)) X.ptail_lt hat
    rw [X.valueOf_p] at this
    exact this.symm
  · rw [ite_eq_right (fun h => hb (hbit.mp h)), ite_eq_left (show X.K w / 2 ^ r % 2 = 0 by omega),
      nodePayload_leBytes, hsib]
    have := lxPair_eq (plo := X.plo) (ptail := X.ptail) _ (X.node_lt (7 * w + r)) hS X.ptail_lt hat
    rw [X.valueOf_p] at this
    exact this.symm

/-- **A level holds**: level `r` of window `w`'s arm. -/
theorem level_sat {w r : ℕ} (hw : w < 5) (hr : r < lxLevels w) :
    Cmd.SatList rd (X.val rd pre) (lxNode w (X.K w) r (7 * w + r) (X.K w / 2 ^ r % 2) (lxNodeAtTm w (X.K w) r)
      (lxOutW w (X.K w) r)) := by
  have hl := levels_le w
  have hz : 7 * w + r < 32 := by unfold lxLevels at hr; split_ifs at hr <;> omega
  have hwin : X.winZ (7 * w + r) = 1 + X.K w / 2 ^ r % 2 := by
    rw [winZ, ite_eq_left hz, X.K_bit hw (j := r) (by omega)]
  refine satList_lxNode_of (V := X.node (7 * w + r)) (S := (X.sib w r).toNat) (X.node_lt _) (BitVec.isLt _)
    (Nat.mod_lt _ (by norm_num)) ?_ ?_ ?_ (fun c => ?_) (fun c => ?_)
  · simp only [val, hwin]
  · simp only [val, hwin]
  · simp only [val, ite_true, one_ne_zero, ite_false]
    exact congrArg BitVec.toNat (valueOf_valueCellsOf' _)
  · rcases Nat.mod_two_eq_zero_or_one (X.K w / 2 ^ r) with h | h <;> simp [val, h]
  · simp only [val]
    rw [X.outW_eq hw hr, X.node_succ (rd := rd) (pre := pre) hw hr]
    rfl

/-- The leaf's cells are the cells it hashes, as the names hold them. -/
theorem leafMsg_eval : lxLeafMsg.map (Tm.eval (X.val rd pre)) = X.leafCells := by
  simp only [lxLeafMsg, leafCells, lxLeafCells, List.map_cons, List.map_map, Tm.eval, tl]
  refine congrArg _ (congrArg _ (List.map_congr_left fun r hr => ?_))
  exact eval_lxValueCell (ρ := X.val rd pre) (w := X.tip) (fun i _ => ⟨rfl, rfl⟩) (List.mem_range.mp hr)

/-- The leaf's message: its bytes past `1330` are zero. -/
private theorem leafMsg_zero : ∀ j, lxLeafLen ≤ j →
    (cellsBytes (lxLeafMsg.map (Tm.eval (X.val rd pre)))).getD j 0 = 0 := by
  intro j hj
  have hsplit : X.leafCells = (X.plo :: (X.keyed + lit lxTwLeaf) ::
      (List.range 81).map (valueCellE (fun i j => wcell ((1 + i) % 8) (X.tip i) j) 72)) ++
      [wcell 0 (X.tip 71) 1] := by
    rw [leafCells, lxLeafCells, List.range_succ, List.map_append]
    simp [valueCellE]
  rw [X.leafMsg_eval, hsplit]
  refine getD_cellsBytes_last _ (m := 2) ?_ j (by simp [lxLeafLen] at hj ⊢; omega)
  exact lt_of_lt_of_le (wcell_lt (X.tip_lt 71) (by norm_num)) (by norm_num)

/-- **The leaf holds**: its sponge at the side `L mod 2`, the leaf in the first node's window. -/
theorem leaf_sat : Cmd.SatList rd (X.val rd pre) (lxLeaf (X.L % 2)) := by
  rw [lxLeaf, Cmd.satList_append, satList_spongeW_hash _ _ _ _ _ rfl (by simp [lxLeafMsg, lxLeafLen])
    X.leafMsg_zero, X.leafMsg_eval]
  refine ⟨⟨fun b _ _ c => ?_, ?_⟩, ?_⟩
  · simp [Tm.eval, val, c.isLt]
  · have hn : X.node 0 = hashV X.leafCells lxLeafLen := by
      rw [node, treeFold_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show X.leaf < 2 ^ digestBits from X.leaf_lt)]
      rfl
    have hw : X.winZ 0 = ((1 + X.L % 2) % 8 : ℕ) := by
      rw [winZ, ite_eq_left (by norm_num), pow_zero, Nat.div_one]
      have := Nat.mod_lt X.L (show 0 < 2 by norm_num)
      omega
    simp only [List.map_cons, List.map_nil, Tm.eval, val, hn, hw]
  · simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval, val, K]
    rw [ite_eq_left (by norm_num), Nat.mul_zero, pow_zero, Nat.div_one,
      Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 2 ^ 8)]

/-- **Window `w`'s arm holds**: its side, its levels, its shift and the next window's side. -/
theorem arm_sat {w : ℕ} (hw : w < 5) : Cmd.SatList rd (X.val rd pre) (lxArm w (X.K w)) := by
  rw [satList_lxArm_iff]
  refine ⟨by simp [val], fun r hr => X.level_sat hw hr, ?_⟩
  by_cases h4 : w = 4
  · subst h4
    rw [ite_eq_left rfl]
    simp only [val, his, K, show ¬ (4 : ℕ) < 4 by decide, ite_false, ite_true]
    have hq : X.L / 2 ^ 28 < 2 ^ 64 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      exact lt_trans X.L_lt (by norm_num)
    rw [lit_eq_eOfNat' hq]
  · have h7 : lxLevels w = 7 := ite_eq_right h4
    rw [ite_eq_right h4, h7]
    have hK := X.K_lt hw
    rw [h7, ite_eq_right h4] at hK
    refine ⟨?_, ?_⟩
    · simp only [val]
      congr 1
      have h1 := X.K_bit (w := w + 1) (j := 0) (by omega) (by norm_num)
      have h2 := X.K_bit hw (j := 7) (by norm_num)
      have hlt : X.K w / 2 ^ 7 < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]; simpa using hK
      rw [pow_zero, Nat.div_one] at h1
      rw [Nat.mod_eq_of_lt hlt] at h2
      rw [h1, h2, show 7 * (w + 1) + 0 = 7 * w + 7 by ring]
    · simp only [val, his]
      have hX : X.L / 2 ^ (7 * (w + 1)) < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) X.L_lt
      have hY : X.L / 2 ^ (7 * w) = 2 ^ 7 * (X.L / 2 ^ (7 * (w + 1))) + X.K w % 2 ^ 7 := by
        have hk : X.K w % 2 ^ 7 = X.L / 2 ^ (7 * w) % 2 ^ 7 := by
          have := X.K_mod_levels hw
          rw [h7] at this
          exact this.symm
        rw [hk, show 7 * (w + 1) = 7 * w + 7 by ring, pow_add, ← Nat.div_div_eq_div_mul, Nat.div_add_mod]
      have hr : X.K w % 2 ^ 7 < 2 ^ 7 := Nat.mod_lt _ (by positivity)
      rw [word_eOfNat, mul_comm (eOfNat (X.L / 2 ^ (7 * (w + 1)))), eOfNat_two_pow_mul (by omega),
        lit_eq_eOfNat' (lt_of_lt_of_le hr (by norm_num)), eOfNat_add_of_lt hr, hY]

/-- **Window `w` holds**: its arm's range check below `2^8` (`2^4` at the top) and its arm. -/
theorem window_sat (hm : MemOK rd 256) {w : ℕ} (hw : w < 5) :
    Cmd.SatList rd (X.val rd pre) (lxWindow w) := by
  have hK := X.K_lt hw
  have hB : lxBnd w = 2 ^ (lxLevels w + if w = 4 then 0 else 1) := by
    by_cases h4 : w = 4
    · subst h4; rfl
    · simp [lxBnd, lxLevels, h4, show w ≠ 5 by omega]
  have hB256 : lxBnd w ≤ 256 := by unfold lxBnd; split_ifs <;> norm_num
  rw [lxWindow]
  simp only [Cmd.satList_cons, Cmd.satList_nil, and_true]
  refine ⟨?_, ?_⟩
  · refine sat_range_rcW hm (B := lxBnd w) hB256 (by rw [hB]; exact hK) (by simp [Tm.eval, val])
      (by simp [Tm.eval, val]) (by simp [Tm.eval, val]) (by simp [Tm.eval, val]) ?_
    by_cases h4 : w = 4
    · subst h4
      simp only [ite_true, tpow, Tm.eval]
      exact word_pow_ofK' (by norm_num)
    · rw [ite_eq_right h4]
      simp only [Tm.eval, lxBnd, h4, show w ≠ 5 by omega, ite_false]
      exact lxBound255_eq
  · rw [Cmd.Sat, Cmd.satArms_iff]
    refine ⟨X.K w, by simpa using hK, by simp [Tm.eval, val], ?_⟩
    simp only [List.getElem_map, List.getElem_range]
    exact X.arm_sat hw

/-- **The path holds**: the leaf's side range checked, the leaf, the windows, the root's loads. -/
theorem path_sat (hm : MemOK rd 256) (hroot : X.node 32 = X.pk.root.toNat)
    (hc2 : LoadHolds rd (pre lxSignerV) 2 (valueCellsOf X.pk.root).1)
    (hc3 : LoadHolds rd (pre lxSignerV) 3 (valueCellsOf X.pk.root).2) :
    Cmd.SatList rd (X.val rd pre) lxPath := by
  have hK5 : X.K 5 = X.L % 2 := by simp [K]
  have e0 : X.val rd pre (.node 32 0) = (valueCellsOf X.pk.root).1 := by
    simp only [val, winZ, show ¬ (32 : ℕ) < 32 by decide, ite_false, hroot]
    exact (valueCellsOf_eq_wcell X.pk.root).1.symm
  have e1 : X.val rd pre (.node 32 1) = (valueCellsOf X.pk.root).2 := by
    simp only [val, winZ, show ¬ (32 : ℕ) < 32 by decide, ite_false, hroot]
    exact (valueCellsOf_eq_wcell X.pk.root).2.symm
  rw [lxPath, Cmd.satList_append, Cmd.satList_append, Cmd.satList_unroll]
  simp only [Cmd.satList_cons, Cmd.satList_nil, and_true]
  refine ⟨⟨⟨?_, ?_⟩, fun w _ hw => X.window_sat hm hw⟩, ?_, ?_⟩
  · refine sat_range_rcW hm (a := X.K 5) (B := lxBnd 5) (by norm_num [lxBnd]) (by rw [hK5]; simp [lxBnd]; omega)
      (by simp [Tm.eval, val]) (by simp [Tm.eval, val]) (by simp [Tm.eval, val]) (by simp [Tm.eval, val]) ?_
    simp only [Tm.eval, tpow, lxBnd]
    exact word_pow_ofK' (by norm_num)
  · rw [Cmd.Sat, Cmd.satArms_iff]
    refine ⟨X.L % 2, by simp; omega, by simp [Tm.eval, val, hK5], ?_⟩
    simp only [List.getElem_map, List.getElem_range]
    exact X.leaf_sat
  · show LoadHolds rd (X.val rd pre (.pre lxSignerV)) 2 (X.val rd pre (.node 32 0))
    rw [e0]
    exact hc2
  · show LoadHolds rd (X.val rd pre (.pre lxSignerV)) 3 (X.val rd pre (.node 32 1))
    rw [e1]
    exact hc3

end LxInput

/-- **`verify_lean_xmss` is complete**: for a claim at `signer` (`pre lxSignerV`) of a public key
and a message leanXMSS verifies a signature of, on a memory holding its first `256` words, the
honest valuation satisfies every command of the check, and keeps the names before it. -/
theorem lxRef_complete {rd : Reader} (pre : ℕ → E) (pk : PublicKeyFields) (m : Message)
    (sig : SignatureFields) (hmem : MemOK rd 256)
    (hclaim : ClaimAt rd (pre lxSignerV) (valueCellsOf pk.parameter).1 (valueCellsOf pk.parameter).2
      (valueCellsOf pk.root).1 (valueCellsOf pk.root).2 (msgLo m) (msgHi m))
    (hv : verifyWithKeccak pk.toPublicKey m sig.toSignature = true) :
    Cmd.SatList rd (lxHonest rd pre pk m sig) lxRef.body ∧ (∀ k, lxHonest rd pre pk m sig (.pre k) = pre k) := by
  let X : LxInput := ⟨pk, m, sig⟩
  obtain ⟨hsum, hroot⟩ := X.facts hv
  have hc := hclaim
  obtain ⟨-, -, c2, c3, -, -⟩ := hc
  refine ⟨?_, fun _ => rfl⟩
  show Cmd.SatList rd (X.val rd pre) (lxPrologue ++ lxCodeword ++ lxPath)
  rw [Cmd.satList_append, Cmd.satList_append]
  exact ⟨⟨X.prologue_sat hmem hclaim, X.codeword_sat hsum⟩, X.path_sat hmem hroot c2 c3⟩

end
end LeanVM.Guest.B1.Sig
