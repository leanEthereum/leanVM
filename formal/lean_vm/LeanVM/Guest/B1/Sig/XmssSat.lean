/-
  LeanVM.Guest.B1.Sig.XmssSat

  What `verify_lean_xmss`'s reference function checks, on its names: the claim's cells, the message
  digest, the codeword, the leaf and the path up to the root, as truncated hashes of cells.
-/

module

public import LeanVM.Guest.B1.Sig.XmssPathSem
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.B1.Sig.SpWotsSem

/-!
# `verify_lean_xmss`'s commands, on the names

* `lxMsgV ρ`: the message digest `D`, the truncated hash of `P`'s first cell, the message's
  address cell, the message's two cells from byte `2` and the randomizer after them;
* `lxWinArm ρ w`: the arm window `w`'s dispatch takes (`w = 5`: the leaf's side);
* `lxLeafOf ρ`: the leaf of the tips; `lxTopV ρ w`: the node at height `7 w`; `lxRootV ρ`: the root;
* `lxRef_sat`: what the commands give.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.Verifier

@[expose] public section

/-- The message digest's input cells but the last, from the message's two cells' numbers `M0`, `M1`
and the randomizer `R`. -/
def lxMsgCells (plo at_ : E) (M0 M1 R : ℕ) : List E :=
  [plo, at_, wcell 1 M0 0, wcell 1 M0 1 + wcell 1 M1 0, wcell 1 M1 1 + wcell 1 R 0]

/-- **The message digest** `D`: the truncated hash of the 84 bytes of `lxMsgCells` and `R`'s last
four. -/
def lxMsgH (plo at_ : E) (M0 M1 R : ℕ) : ℕ := hashV (lxMsgCells plo at_ M0 M1 R ++ [wcell 1 R 1]) 84

/-- The randomizer, as a number. -/
noncomputable def lxRhoV (ρ : LxName → E) : ℕ := (valueOf (ρ (.rho 0)) (ρ (.rho 1))).toNat

/-- The message digest, on the names. -/
noncomputable def lxMsgV (ρ : LxName → E) : ℕ :=
  lxMsgH (ρ .plo) (ρ .keyed + lit lxTwMsg) (cellNat (ρ (.msg 0))) (cellNat (ρ (.msg 1))) (lxRhoV ρ)

/-- The number of arms of window `w`'s dispatch; `w = 5`, the leaf's side. -/
def lxWinArms (w : ℕ) : ℕ := if w = 5 then 2 else 2 ^ (lxLevels w + if w = 4 then 0 else 1)

/-- The arm window `w`'s dispatch takes. -/
noncomputable def lxWinArm (ρ : LxName → E) (w : ℕ) : ℕ := logG (ρ (.win w)) (lxWinArms w)

/-- The leaf of the tips, on the names. -/
noncomputable def lxLeafOf (ρ : LxName → E) : ℕ := lxLeafV (ρ .plo) (ρ .keyed + lit lxTwLeaf) (lxTipV ρ)

/-- The node at height `7 w`: the leaf, then each window's arm up from it. -/
noncomputable def lxTopV (ρ : LxName → E) : ℕ → ℕ
  | 0 => lxLeafOf ρ
  | w + 1 => lxUp ρ w (lxWinArm ρ w) (lxTopV ρ w) 7

/-- The root: the top window's arm up from the node at height `28`. -/
noncomputable def lxRootV (ρ : LxName → E) : ℕ := lxUp ρ 4 (lxWinArm ρ 4) (lxTopV ρ 4) 4

variable {rd : Reader} {ρ : LxName → E}

private theorem byteCell_msg : byteCell 84 1 = word (2 ^ 32) 0 := by simp [byteCell]

private theorem byteCell_last'' : byteCell 135 0x80 = lit lxPadLast := by
  simp [byteCell, lit, lxPadLast]

private theorem word_inj {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : word a 0 = word b 0) :
    a = b := by
  rw [word_eq_eOfNat', word_eq_eOfNat'] at h
  exact eOfNat_inj ha hb h

/-- A single cell placed: the value of the cell and zeros. -/
private theorem sat_place_one {a : Tm LxName} {o : ℕ → LxName} {kw : Fin 8}
    (h : Cmd.Sat rd ρ (lxPlace [a] o kw)) :
    ρ (o 0) = wcell kw.val (cellNat (a.eval ρ)) 0 ∧ ρ (o 1) = wcell kw.val (cellNat (a.eval ρ)) 1 := by
  have e : lxPlace [a] o kw = lxPlace [a, tz] o kw := rfl
  rw [e] at h
  have := sat_lxPlace_iff.mp h
  have hv : (valueOf (a.eval ρ) (tz.eval ρ)).toNat = cellNat (a.eval ρ) := by
    have h0 : cellNat (tz.eval ρ) = 0 := by
      have := cellNat_eOfNat128 (n := 0) (by norm_num)
      rwa [eOfNat128_zero, ← word_zero] at this
    rw [toNat_valueOf, h0]
    simp
  simpa [hv] using this

/-- **The message digest's `KECCAK`**: the digest's cells are the window at byte `4` of `D`. -/
private theorem sat_digest {M0 M1 R : ℕ} (hR : R < 2 ^ 144)
    (hm : ρ (.mw 0) = wcell 1 M0 0 ∧ ρ (.mw 1) = wcell 1 M0 1)
    (hm' : ρ (.mw 2) = wcell 1 M1 0 ∧ ρ (.mw 3) = wcell 1 M1 1)
    (hr : ρ (.rw 0) = wcell 1 R 0 ∧ ρ (.rw 1) = wcell 1 R 1)
    (h : Cmd.Sat rd ρ (.keccakM ([.v .plo, .add (.v .keyed) (tl lxTwMsg), .v (.mw 0),
        .add (.v (.mw 1)) (.v (.mw 2)), .add (.v (.mw 3)) (.v (.rw 0)),
        .add (.v (.rw 1)) (.const (word (2 ^ 32) 0)), tz, tz] ++ lxCap)
      [.v (.dig 0), .v (.dig 1)] (.window false ⟨lxEncAt / 2, by decide⟩))) :
    ρ (.dig 0) = wcell 2 (lxMsgH (ρ .plo) (ρ .keyed + lit lxTwMsg) M0 M1 R) 0 ∧
      ρ (.dig 1) = wcell 2 (lxMsgH (ρ .plo) (ρ .keyed + lit lxTwMsg) M0 M1 R) 1 := by
  have e : ([.v .plo, .add (.v .keyed) (tl lxTwMsg), .v (.mw 0),
        .add (.v (.mw 1)) (.v (.mw 2)), .add (.v (.mw 3)) (.v (.rw 0)),
        .add (.v (.rw 1)) (.const (word (2 ^ 32) 0)), tz, tz] ++ lxCap).map (Tm.eval ρ) =
      lxMsgCells (ρ .plo) (ρ .keyed + lit lxTwMsg) M0 M1 R ++
        [wcell 1 R 1 + byteCell (16 * (lxMsgCells (ρ .plo) (ρ .keyed + lit lxTwMsg) M0 M1 R).length + 4) 1] ++
        List.replicate (7 - (lxMsgCells (ρ .plo) (ρ .keyed + lit lxTwMsg) M0 M1 R).length) 0 ++
        [byteCell 135 0x80, 0, 0, 0, 0] := by
    rw [byteCell_last'']
    simp [lxMsgCells, lxCap, Tm.eval, tl, hm.1, hm.2, hm'.1, hm'.2, hr.1, hr.2, byteCell_msg, tz,
      word_zero]
  have hl : (lxMsgCells (ρ .plo) (ρ .keyed + lit lxTwMsg) M0 M1 R).length = 5 := rfl
  have := (show Cmd.Sat rd ρ _ from h)
  rw [Cmd.Sat, e, keccakWordsM_short _ _ 4 _ (by simp [lxMsgCells]) (by norm_num)
    (lt_of_lt_of_le (wcell_lt hR (by norm_num)) (by norm_num)), hl] at this
  simp only [List.map_cons, List.map_nil, Tm.eval, List.cons.injEq, and_true] at this
  exact this

/-- **The leaf's arm**: its side and the leaf in the window `1 + b`. -/
private theorem sat_lxLeaf {b : ℕ}
    (ht : ∀ i < 72, ρ (.tip i 0) = wcell ((1 + i) % 8) (lxTipV ρ i) 0 ∧
      ρ (.tip i 1) = wcell ((1 + i) % 8) (lxTipV ρ i) 1)
    (h : Cmd.SatList rd ρ (lxLeaf b)) :
    ρ (.node 0 0) = wcell ((1 + b) % 8) (lxLeafOf ρ) 0 ∧
      ρ (.node 0 1) = wcell ((1 + b) % 8) (lxLeafOf ρ) 1 ∧ ρ (.side 0) = word b 0 := by
  have hw : ∀ i < 72, lxTipV ρ i < 2 ^ 144 := fun i _ => lxChainN_lt _ _ _ _ _ (BitVec.isLt _)
  have hm : lxLeafMsg.map (Tm.eval ρ) = lxLeafCells (ρ .plo) (ρ .keyed + lit lxTwLeaf) (lxTipV ρ) := by
    simp only [lxLeafMsg, lxLeafCells, List.map_cons, List.map_map, Tm.eval, tl]
    congr 2
    exact List.map_congr_left fun r hr => eval_lxValueCell ht (List.mem_range.mp hr)
  have hsplit : lxLeafCells (ρ .plo) (ρ .keyed + lit lxTwLeaf) (lxTipV ρ) =
      (ρ .plo :: (ρ .keyed + lit lxTwLeaf) ::
        (List.range 81).map (valueCellE (fun i j => wcell ((1 + i) % 8) (lxTipV ρ i) j) 72)) ++
      [wcell 0 (lxTipV ρ 71) 1] := by
    rw [lxLeafCells, List.range_succ, List.map_append]
    simp [valueCellE]
  have hz : ∀ j, lxLeafLen ≤ j → (cellsBytes (lxLeafMsg.map (Tm.eval ρ))).getD j 0 = 0 := by
    intro j hj
    rw [hm, hsplit]
    refine getD_cellsBytes_last _ (m := 2) ?_ j (by simp [lxLeafLen] at hj ⊢; omega)
    exact lt_of_lt_of_le (wcell_lt (hw 71 (by norm_num)) (by norm_num)) (by norm_num)
  simp only [lxLeaf, Cmd.satList_append] at h
  obtain ⟨hs, he⟩ := h
  rw [satList_spongeW_hash _ _ _ _ _ rfl (by simp [lxLeafMsg, lxLeafLen]) hz, hm] at hs
  simp only [Tm.eval, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hs
  simp only [ref_norm, Tm.eval, and_true] at he
  exact ⟨hs.2.1, hs.2.2, he⟩

/-- **What `verify_lean_xmss`'s commands give**, on the names. -/
structure LxFacts (rd : Reader) (ρ : LxName → E) : Prop where
  /-- The claim's six cells at `signer`. -/
  ld0 : LoadHolds rd (ρ (.pre lxSignerV)) 0 (ρ .plo)
  ld1 : LoadHolds rd (ρ (.pre lxSignerV)) 1 (ρ .ptail)
  ld2 : LoadHolds rd (ρ (.pre lxSignerV)) 2 (ρ (.node 32 0))
  ld3 : LoadHolds rd (ρ (.pre lxSignerV)) 3 (ρ (.node 32 1))
  ld4 : LoadHolds rd (ρ (.pre lxSignerV)) 4 (ρ (.msg 0))
  ld5 : LoadHolds rd (ρ (.pre lxSignerV)) 5 (ρ (.msg 1))
  /-- The address cells. -/
  keyed : ρ .keyed = ρ (.his 0) * word lxLoMul 0 + ρ .ptail
  step : ∀ s < 3, ρ (.step s) = ρ .keyed + lit (lxTwChain + s * lxStepMul)
  /-- The codeword: each group's arm, the digits' sum, the digest's cells as the digits' literals. -/
  arm : ∀ p < 24, lxArmOf ρ p < 64
  sum : ∑ i ∈ Finset.range 72, lxDig ρ i = 147
  dig0 : wcell 2 (lxMsgV ρ) 0 = ∑ p ∈ Finset.range 16, lit (lxDigitsC p (lxArmOf ρ p))
  dig1 : wcell 2 (lxMsgV ρ) 1 = ∑ q ∈ Finset.range 8, lit (lxDigitsC (16 + q) (lxArmOf ρ (16 + q)))
  /-- The path's arms, consistent at their shared sides. -/
  win : ∀ w < 6, lxWinArm ρ w < lxWinArms w
  side0 : lxWinArm ρ 5 = lxWinArm ρ 0 % 2
  sides : ∀ w < 4, lxWinArm ρ w / 2 ^ 7 = lxWinArm ρ (w + 1) % 2
  /-- The shifts the arms spell. -/
  his4 : ρ (.his 4) = lit (lxWinArm ρ 4)
  his : ∀ w < 4, ρ (.his w) = ρ (.his (w + 1)) * word (2 ^ 7) 0 + lit (lxWinArm ρ w % 2 ^ 7)
  /-- The root's cells. -/
  root0 : ρ (.node 32 0) = wcell 0 (lxRootV ρ) 0
  root1 : ρ (.node 32 1) = wcell 0 (lxRootV ρ) 1

private theorem lxLevels_lt {w : ℕ} : lxLevels w ≤ 7 := by unfold lxLevels; split <;> omega

theorem lxTopV_lt : ∀ w, lxTopV ρ w < 2 ^ 144
  | 0 => hashV_lt _ _
  | w + 1 => lxUp_lt w _ _ (lxTopV_lt w) 7

/-- **What `verify_lean_xmss`'s commands give**, on the names. -/
theorem lxRef_sat (h : Cmd.SatList rd ρ lxRef.body) : LxFacts rd ρ := by
  simp only [lxRef, lxPrologue, lxPath, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil,
    Cmd.satList_unroll, zero_le, true_implies, and_true, and_assoc] at h
  obtain ⟨l0, l1, hk, l4, p0, l5, p1, pr, hd, hst, hrg, hcw, -, hleaf, hwin, l2, l3⟩ := h
  simp only [Cmd.Sat, Tm.eval] at l0 l1 l2 l3 l4 l5 hk
  -- the message's and the randomizer's windows, the digest
  obtain ⟨m0, m1⟩ := sat_place_one p0
  obtain ⟨m2, m3⟩ := sat_place_one p1
  have hr := sat_lxPlace_iff.mp pr
  simp only [Tm.eval, List.cons.injEq, and_true] at hr m0 m1 m2 m3
  have hdig := sat_digest (M0 := cellNat (ρ (.msg 0))) (M1 := cellNat (ρ (.msg 1))) (R := lxRhoV ρ)
    (BitVec.isLt _) ⟨m0, m1⟩ ⟨m2, m3⟩ ⟨hr.1, hr.2⟩ hd
  -- the codeword
  obtain ⟨harm, hsum, hd0, hd1, htip⟩ := lxCodeword_sat hrg hcw
  -- the leaf
  obtain ⟨b, hb, hbx, hbl⟩ := (Cmd.satArms_iff 0 _).mp hleaf
  simp only [List.length_map, List.length_range, Nat.zero_add, List.getElem_map,
    List.getElem_range] at hb hbx hbl
  have hb5 : lxWinArm ρ 5 = b := logG_eq (by simpa [lxWinArms] using hb) (by norm_num [lxWinArms]) hbx
  obtain ⟨n0, n1, hs0⟩ := sat_lxLeaf htip hbl
  -- each window's arm
  have hw : ∀ w < 5, lxWinArm ρ w < lxWinArms w ∧ Cmd.SatList rd ρ (lxArm w (lxWinArm ρ w)) := by
    intro w hw5
    have := hwin w hw5
    simp only [lxWindow, Cmd.satList_cons, Cmd.satList_nil, and_true] at this
    obtain ⟨i, hi, hx, ha⟩ := (Cmd.satArms_iff 0 _).mp this.2
    simp only [List.length_map, List.length_range, Nat.zero_add, List.getElem_map,
      List.getElem_range] at hi hx ha
    have hbound : lxWinArms w = 2 ^ (lxLevels w + if w = 4 then 0 else 1) := by
      simp [lxWinArms, show w ≠ 5 by omega]
    have hle : lxWinArms w ≤ 256 := by unfold lxWinArms lxLevels; split_ifs <;> norm_num
    have hi' : i < lxWinArms w := by rw [hbound]; exact hi
    obtain rfl : lxWinArm ρ w = i := logG_eq hi' (by omega) hx
    exact ⟨hi', ha⟩
  have hai := fun w (hw5 : w < 5) => satList_lxArm_iff.mp (hw w hw5).2
  -- the sides
  have hside0 : lxWinArm ρ 5 = lxWinArm ρ 0 % 2 := by
    have e := (hai 0 (by norm_num)).1
    rw [hs0] at e
    rw [hb5]
    exact word_inj (by omega) (by omega) e.symm |>.symm
  have hlev : ∀ w < 4, lxLevels w = 7 := fun w hw => by simp [lxLevels, show w ≠ 4 by omega]
  have hK : ∀ w < 5, lxWinArm ρ w < 2 ^ (lxLevels w + 1) := by
    intro w hw5
    have := (hw w hw5).1
    simp only [lxWinArms, show w ≠ 5 by omega, ite_false] at this
    split_ifs at this <;> exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hsides : ∀ w < 4, lxWinArm ρ w / 2 ^ 7 = lxWinArm ρ (w + 1) % 2 := by
    intro w hw4
    have e1 := (hai w (by omega)).2.2
    simp only [show w ≠ 4 by omega, ite_false, hlev w hw4] at e1
    have e2 := (hai (w + 1) (by omega)).1
    rw [e1.1] at e2
    have hb : lxWinArm ρ w < 2 ^ 8 := by have := hK w (by omega); rwa [hlev w hw4] at this
    exact word_inj (by omega) (by omega) e2
  -- the nodes
  have hnode : ∀ w ≤ 4, ρ (.node (7 * w) 0) = wcell (1 + lxWinArm ρ w % 2) (lxTopV ρ w) 0 ∧
      ρ (.node (7 * w) 1) = wcell (1 + lxWinArm ρ w % 2) (lxTopV ρ w) 1 := by
    intro w
    induction w with
    | zero =>
      intro _
      rw [← hside0, hb5, show (1 + b) % 8 = 1 + b by omega] at *
      exact ⟨by simpa [lxTopV] using n0, by simpa [lxTopV] using n1⟩
    | succ w ih =>
      intro hw4
      obtain ⟨g0, g1⟩ := ih (by omega)
      have := sat_lxArm_nodes (hK w (by omega)) (lxTopV_lt w) g0 g1 (hw w (by omega)).2 7 (le_of_eq (hlev w (by omega)).symm)
      have hin : lxInWin w (lxWinArm ρ w) 7 = 1 + lxWinArm ρ (w + 1) % 2 := by
        have := hsides w (by omega)
        simp [lxInWin, lxOutWin, hlev w (by omega), show w ≠ 4 by omega]
        omega
      rw [hin, show 7 * w + 7 = 7 * (w + 1) by ring] at this
      exact this
  -- the root
  have hroot := sat_lxArm_nodes (hK 4 (by norm_num)) (lxTopV_lt 4) (hnode 4 le_rfl).1 (hnode 4 le_rfl).2
    (hw 4 (by norm_num)).2 4 (by simp [lxLevels])
  have hin4 : lxInWin 4 (lxWinArm ρ 4) 4 = 0 := by simp [lxInWin, lxOutWin, lxLevels]
  rw [hin4] at hroot
  have h4 := (hai 4 (by norm_num)).2.2
  simp only [ite_true] at h4
  exact {
    ld0 := l0, ld1 := l1, ld2 := l2, ld3 := l3, ld4 := l4, ld5 := l5
    keyed := hk
    step := fun s hs => by simpa [ref_norm, Tm.eval, tl] using hst s hs
    arm := fun p hp => (harm p hp).1
    sum := hsum
    dig0 := by rw [← hd0, hdig.1]; rfl
    dig1 := by rw [← hd1, hdig.2]; rfl
    win := fun w hw6 => by
      rcases (show w < 5 ∨ w = 5 by omega) with hw5 | rfl
      · exact (hw w hw5).1
      · rw [hb5]; simpa [lxWinArms] using hb
    side0 := hside0
    sides := hsides
    his4 := h4
    his := fun w hw4 => by
      have e := (hai w (by omega)).2.2
      simp only [show w ≠ 4 by omega, ite_false, hlev w hw4] at e
      exact e.2
    root0 := by simpa [lxRootV] using hroot.1
    root1 := by simpa [lxRootV] using hroot.2 }


end
end LeanVM.Guest.B1.Sig
