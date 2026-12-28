module

public import LeanVM.Ram.Price.Decoder.LinkRead
public import LeanVM.Ram.Price.Decoder.LinkSigsKids
public import LeanVM.Ram.Price.Decoder.LinkLeanPcsOpen
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Decoder.LinkSplit
import LeanVM.Ram.Price.Decoder.LinkWalkOpen
import LeanVM.Ram.Price.Decoder.LinkLeanPcsPath
import LeanVM.Ram.Price.Extractor.LinkKit
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main

/-!
# The decoder's readers within their bounds: a merge's claim hashes

The compiled reader of the claim hashes a `merge_lean_pcs_statements` call read: a hash off its
five lanes (`laneHashR_le`, `laneHashesR_le`), the two lists of at most
`LeanPcs.maxClaimsPerStatement` each off the call's frame (`mergeHashesR_le`), and the call's frame
found off `main`'s (`mergeOptR_le`, at most `mergeConst`). No validity is needed: each list's length
is a logarithm below `255`, plus one.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Decoder LeanVM.Ram.Price.Ext
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR

@[expose] public section

variable {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {cW cL : ℕ}

/-- A claim hash's bytes: five words' low limbs, `8` bytes each. -/
private theorem length_laneBytes (ws : List E) :
    (ws.flatMap fun w ↦ K.toBytes (w.limb 0)).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes, List.length_map, List.length_range]
    omega

/-- **A claim hash off its five lanes**: five words, their low limbs' bytes, its `40`. -/
theorem laneHashR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (p : E) :
    Auto.LeanVM.Guest.DecodeR.laneHashR.c0.price d L p ≤ 5 * cW + 80000 := by
  have e2 := wordsFromR_le h 5 (p.limb 0) (by omega)
  have hm5 := Sharp.map_le (fun w : E ↦ K.toBytes (w.limb 0))
    (fun x ↦ Auto.LeanVM.Guest.DecodeR.laneHashR.c0.lam0.price x + capture 0) (c := 2000)
    (wordsFromR d L (p.limb 0) 5) fun x _ ↦ by
      have := wordBytesOnto_price (x.limb 0).lane []
      rw [Auto.LeanVM.Guest.DecodeR.laneHashR.c0.lam0.price_eq]
      link_norm
      omega
  have hf := Ext.flatten_le ((wordsFromR d L (p.limb 0) 5).map fun w ↦ K.toBytes (w.limb 0))
  rw [← List.flatMap_def, length_laneBytes, length_wordsFromR] at hf
  have hv := vec40Of_le ((wordsFromR d L (p.limb 0) 5).flatMap fun w ↦ K.toBytes (w.limb 0)).toArray
    (e := 40) (a := 0) (b := 0) (by norm_num) (by norm_num)
  have hu : ((wordsFromR d L (p.limb 0) 5).map fun w ↦ K.toBytes (w.limb 0)).length = 5 := by
    rw [List.length_map, length_wordsFromR]
  have hfl := length_laneBytes (wordsFromR d L (p.limb 0) 5)
  rw [length_wordsFromR] at hm5 hfl
  rw [Auto.LeanVM.Guest.DecodeR.laneHashR.c0.price_eq]
  link_norm
  link_omega

/-- **The claim hashes `c, c + 1, …` of a merge**, `m` of them, each within `5 cW + 82000`. -/
theorem laneHashesR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (a : K) :
    ∀ (m c : ℕ), c + m ≤ 510 →
      Auto.LeanVM.Guest.DecodeR.laneHashesR.c0.price d L a m c ≤ m * (5 * cW + 80000 + 2000) + 200
  | 0, c, hm => by
    rw [Auto.LeanVM.Guest.DecodeR.laneHashesR.c0.price_eq]
    bound_ops
    simp only [Nat.rec_zero]
    link_norm
    link_omega
  | m + 1, c, hm => by
    have ih := laneHashesR_le h a m (c + 1) (by omega)
    have e1 := cellPow_le_small (c := 5 * c) (by omega)
    have e2 := laneHashR_le h (ofK (a * addressOfIndex (5 * c)))
    rw [Auto.LeanVM.Guest.DecodeR.laneHashesR.c0.price_eq]
    have hsm : (m + 1) * (5 * cW + 80000 + 2000) = m * (5 * cW + 80000 + 2000) +
        (5 * cW + 80000 + 2000) := Nat.succ_mul m _
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    link_omega

/-- **A merge's claim hashes off its frame**: three words, two lists of at most `255`. -/
theorem mergeHashesR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T)
    (fo : Option K) :
    mergeHashesRC.price T d L fo ≤ 510 * (5 * cW + 80000 + 2000) + 3 * cW + 13000 := by
  have h255 : LeanPcs.maxClaimsPerStatement = 255 := rfl
  have hs : LeanPcs.siteWordM = 2800 := rfl
  have e1 := LeanPcs.siteWords_le h fo hT.leanPcsWords (k := 17) (n := 3) (by omega)
  rw [mergeHashesRC.price_eq]
  generalize siteWords d L fo T.leanPcsWords 17 3 = mw
  have l1 := logGTR_lt d (mw.getD 1 0) (b := LeanPcs.maxClaimsPerStatement) (by decide)
  have l2 := logGTR_lt d (mw.getD 2 0) (b := LeanPcs.maxClaimsPerStatement) (by decide)
  have g1 := logGTR_le h (mw.getD 1 0) (b := LeanPcs.maxClaimsPerStatement) (by decide)
  have g2 := logGTR_le h (mw.getD 2 0) (b := LeanPcs.maxClaimsPerStatement) (by decide)
  generalize logGTR d (mw.getD 1 0) LeanPcs.maxClaimsPerStatement = a at *
  generalize logGTR d (mw.getD 2 0) LeanPcs.maxClaimsPerStatement = b at *
  have e2 := laneHashesR_le h ((mw.getD 0 0).limb 0) (a + 1) 0 (by omega)
  have e3 := laneHashesR_le h ((mw.getD 0 0).limb 0) (b + 1) (a + 1) (by omega)
  have p1 := Nat.mul_le_mul_right (5 * cW + 80000 + 2000) (show a + 1 ≤ 255 by omega)
  have p2 := Nat.mul_le_mul_right (5 * cW + 80000 + 2000) (show b + 1 ≤ 255 by omega)
  bound_ops
  link_norm
  link_omega

/-- **The merge's claim hashes** off `main`'s frame, if `main` merges. The slot's search (`cS`),
the window table (`cT`) and the count's logarithm (`cD`) are bounded by hypothesis. -/
theorem mergeOptR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T)
    {tp : Array ℕ × Array ℕ} {cS cT cD : ℕ}
    (hslot : ∀ e, e < 2 ^ 64 → Auto.LeanVM.Guest.Fast.slotIn.c0.price tp.1 tp.2 e ≤ cS)
    (hslotv : ∀ e, Guest.Fast.slotIn tp.1 tp.2 e < 2 ^ 40)
    (htab : Auto.LeanVM.Guest.DecodeR.tabsR.c0.price T d L ≤ cT)
    (hdl : gLogRC.price d dl₀ pdl₀ (mw T d L (val% «main» "n_merge")) ≤ cD)
    {base : ℕ} (hb : base < 2 ^ 64) :
    mergeOptRC.price T d L dl₀ pdl₀ tp base ≤
      510 * (5 * cW + 80000 + 2000) + (3 * cS + cT + cD + 8 * cW + 1000000) := by
  have m1 := mw_le h hT.main (k := val% «main» "pc_table") (by omega)
  have m2 := mw_le h hT.main (k := val% «main» "pc_last_g") (by omega)
  have m3 := mw_le h hT.main (k := val% «main» "child_marks_g") (by omega)
  have m4 := mw_le h hT.main (k := val% «main» "n_merge") (by omega)
  have es := hslot base hb
  have hsv := hslotv base
  have hmul : 6 * Guest.Fast.slotIn tp.1 tp.2 base < 2 ^ 43 := by omega
  have p1 := powSqE_le Protocol.Verifier.gen 43 (6 * Guest.Fast.slotIn tp.1 tp.2 base) hmul
    (by omega)
  have l9 := gLogR_lt d dl₀ (mw T d L (val% «main» "n_merge"))
  have e9 := Ext.op_le_word (o := .equal) (a := gLogR d dl₀ (mw T d L (val% «main» "n_merge")))
    (b := 1) (by omega) (by omega) (by decide)
  rw [mergeOptRC.price_eq]
  generalize hA : frRC.price d _ _ _ = A
  have eA : A ≤ 20 * (5 * 5) + 4000 * 5 + 5000 := by
    rw [← hA]
    exact fr_le h _ _ _ (by rfl) (by omega)
  generalize frR d _ _ _ = fo
  have ew := mergeHashesR_le h hT fo
  bound_ops
  generalize op .equal (gLogR d dl₀ (mw T d L (val% «main» "n_merge"))) 1 = y at *
  generalize gLogR d dl₀ (mw T d L (val% «main» "n_merge")) = g9 at *
  by_cases hg : g9 = 1
  · simp only [hg, ↓reduceIte]
    link_norm
    link_omega
  · simp only [hg, ↓reduceIte]
    link_norm
    link_omega

end

end LeanVM.Ram.Price.Dec
