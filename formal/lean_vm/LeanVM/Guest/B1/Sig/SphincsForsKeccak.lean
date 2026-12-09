/-
  LeanVM.Guest.B1.Sig.SphincsForsKeccak

  leanSPHINCS's FORS trees' `KECCAK` commands are exact: the leaf's `start` row and the nodes' rows of
  each tree, in its two windows' arms.
-/

module

public import LeanVM.Guest.B1.Sig.LinkKeccak
public import LeanVM.Guest.B1.Sig.SphincsFors
public import LeanVM.Guest.B1.Sig.SphincsSig
public import LeanVM.Guest.B1.Sig.SpTop
public import LeanVM.Guest.B1.Sig.WotsKeccak
import Mathlib.Tactic.IntervalCases

/-!
# The FORS trees, exact

At the names' words `ρ`, on the QP cells of layer `0` (`SpQP`), the base cell at the index `idx`
(as the soundness side's `spFors_node`), FORS tree `ch`'s leaf `spForsLeaf ρ ch` the windows' arms
spell, its states are `spForsState`: the leaf's the hash of the hinted secret `sec`, node `z + 1` the
parent of node `z` and the hinted sibling `sib z`. `spSecret_ok` and `spForsSib_ok`: each row is
exact when its token names its state, the top row writing the root at the root's window;
`spForsLow_ok`, `spForsHigh_ok`: the windows' `match`es.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

/-- **FORS tree `ch`'s states**: the leaf `L`'s the hash of the secret `sec`, node `z + 1` the parent
of node `z` and the sibling `sib z`, in the order of `L`'s bit `z`, at the node's address. -/
noncomputable def spForsState (P : Sphincs.PublicParameter) (idx : Sphincs.Index) (ch : Sphincs.ForsTreeIndex)
    (L : ℕ) (sec : Vector UInt8 18) (sib : ℕ → Vector UInt8 18) : ℕ → KeccakState
  | 0 => kstate (spPrefix P (Sphincs.forsNodeAddress idx ch 0 L)) sec.toList
  | z + 1 => kstate (spPrefix P (Sphincs.forsNodeAddress idx ch (z + 1) (L / 2 ^ (z + 1))))
      (if L.testBit z then (sib z).toList ++ outputValue (spForsState P idx ch L sec sib z)
        else outputValue (spForsState P idx ch L sec sib z) ++ (sib z).toList)

theorem spNodeFlags_out (l : Bool) (s : ℕ) :
    (spNodeFlags l s).sw = none ∧ (spNodeFlags l s).w0 = false ∧ (spNodeFlags l s).w1 = false := by
  cases l <;> simp [spNodeFlags, KeccakFlags.ofBits, KeccakFlagBits.valid]

variable {rd : Reader} {ρ : SphName → E} {P : Sphincs.PublicParameter} {idx : Sphincs.Index} {ch : ℕ}

/-- **The leaf's `start` row is exact with its secret `sec`.** -/
theorem spSecret_okV (hch : ch < spTrees) (hq : SpQP (ρ (.c 0)) (ρ (.c 1)) P 0)
    (hbase : spBase.eval ρ = word (2 ^ 40 * (idx.val / 2 ^ 8) +
      2 ^ 32 * Sphincs.AddressType.forsTree.word + idx.val % 2 ^ 8) 0)
    (hk : spFw ρ (2 * ch) < spArms) (hh : spFw ρ (2 * ch + 1) < spArms)
    (hfh : ρ (.fh ch) = word (spFw ρ (2 * ch + 1)) 0) (sec : Vector UInt8 18) (sib : ℕ → Vector UInt8 18)
    (htok : rd.TokenOf (ρ (.ftk ch 2)) (spForsState P idx ⟨ch, hch⟩ (spForsLeaf ρ ch) sec sib 0)) :
    KOkV rd ρ sec (spSecretCmd ρ ch) := by
  rw [spSecretCmd_eq]
  have hfb := spStartFlags_bits
  have hd : spStartFlags.dig = false := congrArg KeccakFlagBits.dig hfb
  have hc0 := cellsOf_low hd ((spStartMsgs (spCellL ch)).map (Tm.eval ρ)) (c := 0) (by decide)
  have hc1 := cellsOf_low hd ((spStartMsgs (spCellL ch)).map (Tm.eval ρ)) (c := 1) (by decide)
  have hc2 := cellsOf_low hd ((spStartMsgs (spCellL ch)).map (Tm.eval ρ)) (c := 2) (by decide)
  have hcell := eval_spCellL (ρ := ρ) hch hh hbase hfh
  simp only [spArms, spTrees] at hk hh hch
  have hpre : RowPrefix spStartFlags (cellsOf spStartFlags ((spStartMsgs (spCellL ch)).map (Tm.eval ρ))) (K.ofBits (spFw ρ (2 * ch) * 2 ^ (8 - spHalf)))
      (spPrefix P (Sphincs.forsNodeAddress idx ⟨ch, hch⟩ 0 (spForsLeaf ρ ch))) := by
    refine fors_prefix (s := fin8 spHalf) (w := 2 ^ 5 * ch + spFw ρ (2 * ch + 1)) (y := spFw ρ (2 * ch))
      (z := 0) (congrArg KeccakFlagBits.kp hfb) (congrArg KeccakFlagBits.shift hfb) ?_ ?_ ?_ ?_ ?_ ?_
      (by norm_num) ?_
    · rw [hc0, hc1]; exact hq
    · rw [hc2]; show ((spCellL ch).eval ρ).limb 0 = _; rw [hcell]; rfl
    · rw [hc2]; show ((spCellL ch).eval ρ).limb 1 = _; rw [hcell]; rfl
    · congr 1; simp only [fin8, spHalf]; norm_num; ring
    · simp only [fin8, spHalf]; norm_num; omega
    · simp only [fin8, spHalf]; norm_num; omega
    · simp only [fin8, spHalf, spForsLeaf]; norm_num; omega
  have hst : spStartFlags.start = true := congrArg KeccakFlagBits.start hfb
  have hnl : spStartFlags.nodeL = false := congrArg KeccakFlagBits.nodeL hfb
  exact kwv_start hst hpre (start_oddTail hnl _) sec
    (kOutOk_cells (by decide) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) fun _ => htok)

/-- **The leaf's `start` row is exact** (`spSecret_okV`). -/
theorem spSecret_ok (hch : ch < spTrees) (hq : SpQP (ρ (.c 0)) (ρ (.c 1)) P 0)
    (hbase : spBase.eval ρ = word (2 ^ 40 * (idx.val / 2 ^ 8) +
      2 ^ 32 * Sphincs.AddressType.forsTree.word + idx.val % 2 ^ 8) 0)
    (hk : spFw ρ (2 * ch) < spArms) (hh : spFw ρ (2 * ch + 1) < spArms)
    (hfh : ρ (.fh ch) = word (spFw ρ (2 * ch + 1)) 0) (sec : Vector UInt8 18) (sib : ℕ → Vector UInt8 18)
    (htok : rd.TokenOf (ρ (.ftk ch 2)) (spForsState P idx ⟨ch, hch⟩ (spForsLeaf ρ ch) sec sib 0)) :
    KOk rd ρ (spSecretCmd ρ ch) :=
  (spSecret_okV hch hq hbase hk hh hfh sec sib htok).kOk

/-- A node row over the prefix `pre`, its children in the order of `b`, exact with the sibling `v`. -/
theorem fors_node_row {X : Type} {ρ : X → E} {f : KeccakFlags} {ms os : List (Tm X)} {t : Tm X} {imm : ℕ} {pre : List UInt8}
    {b : Bool} (hpre : RowPrefix f (cellsOf f (ms.map (Tm.eval ρ))) (K.ofBits imm) pre)
    (ht : OddTail (cellsOf f (ms.map (Tm.eval ρ))) 0 (2 ^ 32)) (hR : f.nodeR = b) (hL : f.nodeL = !b)
    (prev : KeccakState) (hprev : rd.TokenOf (t.eval ρ) prev) (v : Vector UInt8 18)
    (hout : KOutOk rd f (cellsOf f (ms.map (Tm.eval ρ)) 0) (os.map (Tm.eval ρ))
      (kstate pre (if b then v.toList ++ outputValue prev else outputValue prev ++ v.toList))) :
    KOkV rd ρ v (.keccak ms t os imm f) := by
  cases b
  · exact kwv_nodeL hL hpre ht prev hprev v hout
  · exact kwv_nodeR hR hpre ht prev hprev v hout

/-- **Node `z + 1`'s row of FORS tree `ch` is exact with the sibling `sib z`**: it continues node `z`'s state;
its token names its own, the top row writing it at the root's window, its cell `0` (`c[0]`) without a low
limb. -/
theorem spForsSib_okV (hch : ch < spTrees) (hq : SpQP (ρ (.c 0)) (ρ (.c 1)) P 0) (hl0 : (ρ (.c 0)).limb 0 = 0)
    (hbase : spBase.eval ρ = word (2 ^ 40 * (idx.val / 2 ^ 8) +
      2 ^ 32 * Sphincs.AddressType.forsTree.word + idx.val % 2 ^ 8) 0)
    (hk : spFw ρ (2 * ch) < spArms) (hh : spFw ρ (2 * ch + 1) < spArms)
    (hfh : ρ (.fh ch) = word (spFw ρ (2 * ch + 1)) 0) (sec : Vector UInt8 18) (sib : ℕ → Vector UInt8 18)
    {z : ℕ} (hz : z < spHeight)
    (hprev : rd.TokenOf (ρ (.ftk ch (z + 2))) (spForsState P idx ⟨ch, hch⟩ (spForsLeaf ρ ch) sec sib z))
    (htok : z + 1 < spHeight →
      rd.TokenOf (ρ (.ftk ch (z + 3))) (spForsState P idx ⟨ch, hch⟩ (spForsLeaf ρ ch) sec sib (z + 1)))
    (hroot : z + 1 = spHeight →
      spRootWindow ρ ch = outputValue (spForsState P idx ⟨ch, hch⟩ (spForsLeaf ρ ch) sec sib (z + 1))) :
    KOkV rd ρ (sib z) (spForsSibCmd ρ ch z) := by
  have hO : z + 1 < spHeight → rd.TokenOf (ρ (.ftk ch (z + 3))) (kstate
      (spPrefix P (Sphincs.forsNodeAddress idx ⟨ch, hch⟩ (z + 1) (spForsLeaf ρ ch / 2 ^ (z + 1))))
      (if (spForsLeaf ρ ch).testBit z then (sib z).toList ++ outputValue (spForsState P idx ⟨ch, hch⟩ (spForsLeaf ρ ch) sec sib z)
        else outputValue (spForsState P idx ⟨ch, hch⟩ (spForsLeaf ρ ch) sec sib z) ++ (sib z).toList)) := htok
  have hR : z + 1 = spHeight → spRootWindow ρ ch = outputValue (kstate
      (spPrefix P (Sphincs.forsNodeAddress idx ⟨ch, hch⟩ (z + 1) (spForsLeaf ρ ch / 2 ^ (z + 1))))
      (if (spForsLeaf ρ ch).testBit z then (sib z).toList ++ outputValue (spForsState P idx ⟨ch, hch⟩ (spForsLeaf ρ ch) sec sib z)
        else outputValue (spForsState P idx ⟨ch, hch⟩ (spForsLeaf ρ ch) sec sib z) ++ (sib z).toList)) :=
    hroot
  have hch' := hch
  simp only [spArms, spHeight, spTrees] at hk hh hz hch'
  by_cases hlow : z < 5
  · rw [spForsSibCmd_low ρ (by simpa only [spHalf] using hlow)]
    obtain ⟨hsw, hw0, hw1⟩ := spNodeFlags_out (spFw ρ (2 * ch) / 2 ^ z % 2 == 0) (spHalf - (z + 1))
    have hfb := spNodeFlags_bits (spFw ρ (2 * ch) / 2 ^ z % 2 == 0) (spHalf - (z + 1))
    set f := spNodeFlags (spFw ρ (2 * ch) / 2 ^ z % 2 == 0) (spHalf - (z + 1)) with hf
    have hd : f.dig = false := by exact congrArg KeccakFlagBits.dig hfb
    have hc0 := cellsOf_low hd ((spNodeMsgs (.v (.c 1)) (spCellL ch)).map (Tm.eval ρ)) (c := 0) (by decide)
    have hc1 := cellsOf_low hd ((spNodeMsgs (.v (.c 1)) (spCellL ch)).map (Tm.eval ρ)) (c := 1) (by decide)
    have hc2 := cellsOf_low hd ((spNodeMsgs (.v (.c 1)) (spCellL ch)).map (Tm.eval ρ)) (c := 2) (by decide)
    have hcell := eval_spCellL (ρ := ρ) (by simpa only [spTrees] using hch)
      (by simpa only [spArms] using hh) hbase hfh
    have hpre : RowPrefix f (cellsOf f ((spNodeMsgs (.v (.c 1)) (spCellL ch)).map (Tm.eval ρ))) (K.ofBits (((z + 1) * 2 ^ 32 + spFw ρ (2 * ch) / 2 ^ (z + 1)) *
        2 ^ (8 - spHalf + (z + 1)))) (spPrefix P (Sphincs.forsNodeAddress idx ⟨ch, hch⟩ (z + 1)
          (spForsLeaf ρ ch / 2 ^ (z + 1)))) := by
      refine fors_prefix (s := fin8 (spHalf - (z + 1))) (w := 2 ^ 5 * ch + spFw ρ (2 * ch + 1)) (y := spFw ρ (2 * ch) / 2 ^ (z + 1))
        (by exact congrArg KeccakFlagBits.kp hfb) (by exact congrArg KeccakFlagBits.shift hfb) ?_ ?_ ?_ ?_ ?_ ?_
        (by omega) ?_
      · rw [hc0, hc1]; exact hq
      · rw [hc2]; show ((spCellL ch).eval ρ).limb 0 = _; rw [hcell]; rfl
      · rw [hc2]; show ((spCellL ch).eval ρ).limb 1 = _; rw [hcell]; rfl
      · congr 1; simp only [fin8, spHalf]; interval_cases z <;> norm_num <;> ring
      · simp only [fin8, spHalf]; interval_cases z <;> norm_num <;> omega
      · simp only [fin8, spHalf]; interval_cases z <;> norm_num <;> omega
      · simp only [fin8, spHalf, spForsLeaf]; interval_cases z <;> norm_num <;> omega
    have e : spFw ρ (2 * ch) / 2 ^ z % 2 = spForsLeaf ρ ch / 2 ^ z % 2 := by
      simp only [spForsLeaf]; interval_cases z <;> omega
    have hb : f.nodeR = (spForsLeaf ρ ch).testBit z := by
      rw [show f.nodeR = _ from congrArg KeccakFlagBits.nodeR hfb, testBit_eq_bne]
      dsimp only
      rw [e]
    have hb' : f.nodeL = !(spForsLeaf ρ ch).testBit z := by
      rw [show f.nodeL = _ from congrArg KeccakFlagBits.nodeL hfb, testBit_eq_bne, Bool.not_not]
      dsimp only
      rw [e]
    exact fors_node_row hpre (spNode_oddTail f _ _) hb hb' _ hprev (sib z)
      (kOutOk_more hsw hw0 hw1 (hO (by simp only [spHeight]; omega)))
  by_cases hmid : z < 9
  · rw [spForsSibCmd_mid ρ (by simp only [spHalf]; omega) (by simp only [spHeight]; omega)]
    obtain ⟨hsw, hw0, hw1⟩ := spNodeFlags_out (spFw ρ (2 * ch + 1) / 2 ^ (z - spHalf) % 2 == 0) (spHeight - (z + 1))
    have hfb := spNodeFlags_bits (spFw ρ (2 * ch + 1) / 2 ^ (z - spHalf) % 2 == 0) (spHeight - (z + 1))
    set f := spNodeFlags (spFw ρ (2 * ch + 1) / 2 ^ (z - spHalf) % 2 == 0) (spHeight - (z + 1)) with hf
    have hd : f.dig = false := by exact congrArg KeccakFlagBits.dig hfb
    have hc0 := cellsOf_low hd ((spNodeMsgs (.v (.c 1)) (spCellH ch)).map (Tm.eval ρ)) (c := 0) (by decide)
    have hc1 := cellsOf_low hd ((spNodeMsgs (.v (.c 1)) (spCellH ch)).map (Tm.eval ρ)) (c := 1) (by decide)
    have hc2 := cellsOf_low hd ((spNodeMsgs (.v (.c 1)) (spCellH ch)).map (Tm.eval ρ)) (c := 2) (by decide)
    have hcell := eval_spCellH (ρ := ρ) (ch := ch) hbase
    have hpre : RowPrefix f (cellsOf f ((spNodeMsgs (.v (.c 1)) (spCellH ch)).map (Tm.eval ρ))) (K.ofBits (((z + 1) * 2 ^ 32 + spFw ρ (2 * ch + 1) / 2 ^ (z + 1 - spHalf)) *
        2 ^ (z + 1 + 8 - spHeight))) (spPrefix P (Sphincs.forsNodeAddress idx ⟨ch, hch⟩ (z + 1)
          (spForsLeaf ρ ch / 2 ^ (z + 1)))) := by
      refine fors_prefix (s := fin8 (spHeight - (z + 1))) (w := ch) (y := spFw ρ (2 * ch + 1) / 2 ^ (z + 1 - spHalf))
        (by exact congrArg KeccakFlagBits.kp hfb) (by exact congrArg KeccakFlagBits.shift hfb) ?_ ?_ ?_ ?_ ?_ ?_
        (by omega) ?_
      · rw [hc0, hc1]; exact hq
      · rw [hc2]; show ((spCellH ch).eval ρ).limb 0 = _; rw [hcell]; rfl
      · rw [hc2]; show ((spCellH ch).eval ρ).limb 1 = _; rw [hcell]; rfl
      · congr 1; simp only [fin8, spHalf, spHeight]
        interval_cases z <;> first | omega | (norm_num; ring)
      · simp only [fin8, spHalf, spHeight]; interval_cases z <;> first | omega | (norm_num; omega)
      · simp only [fin8, spHalf, spHeight]; interval_cases z <;> first | omega | (norm_num; omega)
      · simp only [fin8, spHalf, spHeight, spForsLeaf]; interval_cases z <;> first | omega | (norm_num; omega)
    have e : spFw ρ (2 * ch + 1) / 2 ^ (z - spHalf) % 2 = spForsLeaf ρ ch / 2 ^ z % 2 := by
      simp only [spForsLeaf, spHalf]; interval_cases z <;> omega
    have hb : f.nodeR = (spForsLeaf ρ ch).testBit z := by
      rw [show f.nodeR = _ from congrArg KeccakFlagBits.nodeR hfb, testBit_eq_bne]
      dsimp only
      rw [e]
    have hb' : f.nodeL = !(spForsLeaf ρ ch).testBit z := by
      rw [show f.nodeL = _ from congrArg KeccakFlagBits.nodeL hfb, testBit_eq_bne, Bool.not_not]
      dsimp only
      rw [e]
    exact fors_node_row hpre (spNode_oddTail f _ _) hb hb' _ hprev (sib z)
      (kOutOk_more hsw hw0 hw1 (hO (by simp only [spHeight]; omega)))
  · have hz9 : z = 9 := by omega
    subst hz9
    rw [show (9 : ℕ) = spHeight - 1 from rfl, spForsSibCmd_top]
    have hsw := (spTopFlags_facts (spFw ρ (2 * ch + 1) / 2 ^ 4 % 2 == 0) 0 ch).2.2.2.2
    have hfb := spTopFlags_bits (spFw ρ (2 * ch + 1) / 2 ^ 4 % 2 == 0) 0 ch
    set f := spTopFlags (spFw ρ (2 * ch + 1) / 2 ^ 4 % 2 == 0) 0 ch with hf
    have hd : f.dig = false := by exact congrArg KeccakFlagBits.dig hfb
    have hc0 := cellsOf_low hd ((spNodeMsgs (.v (.c 1)) (spCellH ch)).map (Tm.eval ρ)) (c := 0) (by decide)
    have hc1 := cellsOf_low hd ((spNodeMsgs (.v (.c 1)) (spCellH ch)).map (Tm.eval ρ)) (c := 1) (by decide)
    have hc2 := cellsOf_low hd ((spNodeMsgs (.v (.c 1)) (spCellH ch)).map (Tm.eval ρ)) (c := 2) (by decide)
    have hcell := eval_spCellH (ρ := ρ) (ch := ch) hbase
    have hpre : RowPrefix f (cellsOf f ((spNodeMsgs (.v (.c 1)) (spCellH ch)).map (Tm.eval ρ))) (K.ofBits (10 * 2 ^ 32 * 2 ^ 8))
        (spPrefix P (Sphincs.forsNodeAddress idx ⟨ch, hch⟩ (9 + 1) (spForsLeaf ρ ch / 2 ^ (9 + 1)))) := by
      refine fors_prefix (s := fin8 0) (w := ch) (y := 0)
        (by exact congrArg KeccakFlagBits.kp hfb) (by exact congrArg KeccakFlagBits.shift hfb) ?_ ?_ ?_ ?_ ?_ ?_
        (by omega) ?_
      · rw [hc0, hc1]; exact hq
      · rw [hc2]; show ((spCellH ch).eval ρ).limb 0 = _; rw [hcell]; rfl
      · rw [hc2]; show ((spCellH ch).eval ρ).limb 1 = _; rw [hcell]; rfl
      · rfl
      · simp [fin8]
      · simp only [fin8]; norm_num; omega
      · simp only [fin8, spForsLeaf]; norm_num; omega
    have e : spFw ρ (2 * ch + 1) / 2 ^ 4 % 2 = spForsLeaf ρ ch / 2 ^ 9 % 2 := by
      simp only [spForsLeaf]; omega
    have hb : f.nodeR = (spForsLeaf ρ ch).testBit 9 := by
      rw [show f.nodeR = _ from congrArg KeccakFlagBits.nodeR hfb, testBit_eq_bne]
      dsimp only
      rw [e]
    have hb' : f.nodeL = !(spForsLeaf ρ ch).testBit 9 := by
      rw [show f.nodeL = _ from congrArg KeccakFlagBits.nodeL hfb, testBit_eq_bne, Bool.not_not]
      dsimp only
      rw [e]
    exact fors_node_row hpre (spNode_oddTail f _ _) hb hb' _ hprev (sib 9)
      (kOutOk_stream hsw (by rw [hc0]; exact hl0) (hR rfl))

/-- **Node `z + 1`'s row of FORS tree `ch` is exact** (`spForsSib_okV`). -/
theorem spForsSib_ok (hch : ch < spTrees) (hq : SpQP (ρ (.c 0)) (ρ (.c 1)) P 0) (hl0 : (ρ (.c 0)).limb 0 = 0)
    (hbase : spBase.eval ρ = word (2 ^ 40 * (idx.val / 2 ^ 8) +
      2 ^ 32 * Sphincs.AddressType.forsTree.word + idx.val % 2 ^ 8) 0)
    (hk : spFw ρ (2 * ch) < spArms) (hh : spFw ρ (2 * ch + 1) < spArms)
    (hfh : ρ (.fh ch) = word (spFw ρ (2 * ch + 1)) 0) (sec : Vector UInt8 18) (sib : ℕ → Vector UInt8 18)
    {z : ℕ} (hz : z < spHeight)
    (hprev : rd.TokenOf (ρ (.ftk ch (z + 2))) (spForsState P idx ⟨ch, hch⟩ (spForsLeaf ρ ch) sec sib z))
    (htok : z + 1 < spHeight →
      rd.TokenOf (ρ (.ftk ch (z + 3))) (spForsState P idx ⟨ch, hch⟩ (spForsLeaf ρ ch) sec sib (z + 1)))
    (hroot : z + 1 = spHeight →
      spRootWindow ρ ch = outputValue (spForsState P idx ⟨ch, hch⟩ (spForsLeaf ρ ch) sec sib (z + 1))) :
    KOk rd ρ (spForsSibCmd ρ ch z) :=
  (spForsSib_okV hch hq hl0 hbase hk hh hfh sec sib hz hprev htok hroot).kOk

end
end LeanVM.Guest.B1.Sig
