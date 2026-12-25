module

public import LeanVM.Ram.Price.Decoder.PcsOwed
public import LeanVM.Ram.Price.Decoder.LinkWhirQuery
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Extractor.LinkKit

/-!
# The decoder's readers within their bounds: a level's walked paths

The path readers of a raw leanPCS statement (`Guest/DecodeR/Pcs.lean`) compiled, under `ReadOK`,
one bound a reader:

* `siteWords_le`: a frame's words at a site's cells;
* `shakeDataR_le`, `walkFramesR_le`, `partFrameR_le`: a hashed window's data, the windows of a
  path and the part of a window, `pathWinM` a window;
* `pathWitnessR_le`, `leafRowR_le`, `walkedAtP_le`: a walked path off its frames;
* `walkedsP_le`, `walkedsR_le`: a level's walked paths, `walkedM` a path;
* `walkedsR_fit`, `length_walkedsR`: each walked path fits (`WalkedFit`), as many as asked;
* **`pathOwed`**: `Pcs.PathOwed`.
-/

namespace LeanVM.Ram.Price.Dec.Pcs

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Decoder LeanVM.Ram.Price.Ext
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Guest.B1.Pcs
open LeanVM.CostMachine (Op limbs)
open LeanPcs (Walked Digest320)
open LeanVM.Guest.Sites

@[expose] public section

variable {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {cW cL : ℕ}

/-! ## The sizes of what the readers return -/

private theorem length_siteRun (a : Array ℕ) (k n : ℕ) : (siteRun a k n).length = n := by
  unfold siteRun
  rw [List.length_map, List.length_range]

private theorem mem_siteRun_lt {a : Array ℕ} (ha : Small a) {k n c : ℕ}
    (hc : c ∈ siteRun a k n) : c < 2 ^ 14 := by
  unfold siteRun at hc
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
  exact siteAt_lt14 ha _

private theorem length_rowOfWords : ∀ row : List E, (rowOfWords row).length = 2 * row.length
  | [] => rfl
  | x :: row => by
    have ih := length_rowOfWords row
    unfold rowOfWords at ih ⊢
    rw [List.flatMap_cons, List.length_append, ih]
    simp only [List.length_cons, List.length_nil]
    omega

/-- A row off its leaf's call's frame holds at most `96` words. -/
theorem length_leafRowR_le (T : CellTabs) (d : Dict) (L : MemoryImage κ) (i : ℕ)
    (fo : Option K) : (leafRowR T d L i fo).length ≤ 96 := by
  have h0 : pcsLanes0 ≤ 96 := by decide
  have h1 : 2 * pcsRowCells ≤ 96 := by decide
  unfold leafRowR
  split
  · rw [List.length_map, length_fwList, length_siteRun]
    exact h0
  · rw [length_rowOfWords, length_fwList, length_siteRun]
    exact h1

private theorem length_shakeDataR (d : Dict) (L : MemoryImage κ) (fo : Option K) (a : Array ℕ)
    (row levels : ℕ) : (shakeDataR d L fo a row levels).2.1.length = levels ∧
      (shakeDataR d L fo a row levels).2.2.length = levels := by
  unfold shakeDataR
  exact ⟨by rw [List.length_map, List.length_range], by rw [List.length_map, List.length_range]⟩

/-- The frames of `n` windows hold `qw` siblings and `qw` nodes above a window. -/
theorem length_walkFramesR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (pw : Array E) :
    ∀ n v, ((walkFramesR T d L pw n v).flatMap fun f ↦ f.2.1).length = n * qw ∧
      ((walkFramesR T d L pw n v).flatMap fun f ↦ f.2.2).length = n * qw
  | 0, _ => ⟨by rw [walkFramesR, List.flatMap_nil, List.length_nil, Nat.zero_mul],
      by rw [walkFramesR, List.flatMap_nil, List.length_nil, Nat.zero_mul]⟩
  | n + 1, v => by
    have ih := length_walkFramesR T d L pw n (v + 1)
    rw [walkFramesR, List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append,
      ih.1, ih.2, (length_shakeDataR _ _ _ _ _ _).1, (length_shakeDataR _ _ _ _ _ _).2,
      Nat.add_one_mul]
    omega

/-- The frame of a part of a window holds at most `qw` siblings and `qw` nodes above. -/
theorem length_partFrameR_le (T : CellTabs) (d : Dict) (L : MemoryImage κ) (pw : Array E)
    (dd : ℕ) : ((partFrameR T d L pw dd).flatMap fun f ↦ f.2.1).length ≤ qw ∧
      ((partFrameR T d L pw dd).flatMap fun f ↦ f.2.2).length ≤ qw := by
  unfold partFrameR
  by_cases hb : ppB dd = 0
  · rw [ite_eq_left hb, List.flatMap_nil, List.flatMap_nil, List.length_nil]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · rw [ite_eq_right hb]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [(length_shakeDataR _ _ _ _ _ _).1, (length_shakeDataR _ _ _ _ _ _).2]
    exact ⟨LeanVM.Guest.DecodeR.partLevels_le _, LeanVM.Guest.DecodeR.partLevels_le _⟩

/-- The frames of a path of `w ≤ 4` windows hold at most `24` siblings and `24` nodes above. -/
theorem length_pathFrames_le (T : CellTabs) (d : Dict) (L : MemoryImage κ) (pw : Array E)
    (c : ℕ) {w : ℕ} (hw : w ≤ 4) :
    ((if c < 2 then walkFramesR T d L pw w 0 else if c = 2 then []
      else walkFramesR T d L pw (ppI w (c - 3)) 0 ++ partFrameR T d L pw (c - 3)).flatMap
        fun f ↦ f.2.1).length ≤ 24 ∧
    ((if c < 2 then walkFramesR T d L pw w 0 else if c = 2 then []
      else walkFramesR T d L pw (ppI w (c - 3)) 0 ++ partFrameR T d L pw (c - 3)).flatMap
        fun f ↦ f.2.2).length ≤ 24 := by
  have h4 : 4 * qw ≤ 24 := by decide
  have hw' : w * qw ≤ 4 * qw := Nat.mul_le_mul_right qw hw
  have hI0 : ppI w (c - 3) ≤ w - 1 := Nat.sub_le _ _
  have hI : (ppI w (c - 3) + 1) * qw ≤ 4 * qw := Nat.mul_le_mul_right qw (by omega)
  rw [Nat.add_one_mul] at hI
  have hp := length_partFrameR_le T d L pw (c - 3)
  have hf := length_walkFramesR T d L pw
  split_ifs
  · rw [(hf w 0).1, (hf w 0).2]
    omega
  · rw [List.flatMap_nil, List.flatMap_nil, List.length_nil]
    omega
  · rw [List.flatMap_append, List.flatMap_append, List.length_append, List.length_append,
      (hf _ 0).1, (hf _ 0).2]
    omega

private theorem tieCode_ofCode : ∀ c : ℕ, (LeanPcs.Tie.ofCode c).code = c
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => rfl

private theorem idxLogR_lt (d : Dict) (x : E) : idxLogR d x < 512 := by
  unfold idxLogR
  split
  · omega
  · split <;> omega

/-- The walked path off a `pcs_path` frame fits, its tie, its position and its row fitting. -/
theorem pathWitnessR_fit (T : CellTabs) (d : Dict) (L : MemoryImage κ) {c : ℕ}
    (hc : c < 2 ^ 64) {w : ℕ} (hw : w ≤ 4) (fo : Option K) {q : ℕ} (hq : q < 2 ^ 64)
    {row : List K} (hrow : row.length ≤ 96) : WalkedFit (pathWitnessR T d L c w fo q row) where
  index := hq
  leaf := hrow
  owner := by
    show (if 3 ≤ c then idxLogR d _ else 0) < 2 ^ 34
    split
    · exact (idxLogR_lt d _).trans (by decide)
    · decide
  siblings := (length_pathFrames_le T d L
    (siteWords d L fo T.pcsPathWords (ppPlace c w * pcsPathReads) pcsPathReads) c hw).1
  nodes := Nat.succ_le_succ (length_pathFrames_le T d L
    (siteWords d L fo T.pcsPathWords (ppPlace c w * pcsPathReads) pcsPathReads) c hw).2
  tie := by
    show (LeanPcs.Tie.ofCode c).code < 2 ^ 64
    rw [tieCode_ofCode]
    exact hc

/-- A walked path of a level of `w ≤ 4` windows fits. -/
theorem walkedAtP_fit (T : CellTabs) (d : Dict) (L : MemoryImage κ) (i : ℕ) {w : ℕ} (hw : w ≤ 4)
    (links eqw tabs leaves reached : E) (la : List E) (gj prev cur : E) :
    WalkedFit (walkedAtP T d L i w links eqw tabs leaves reached la gj prev cur) := by
  have hT : pcsTies w < 2 ^ 64 := by
    have : pcsTies w = pcsTieLevel + qw * w := rfl
    have h1 : pcsTieLevel + qw * 4 < 2 ^ 64 := by decide
    have h2 : qw * w ≤ qw * 4 := Nat.mul_le_mul_left qw hw
    omega
  have hpos : 0 < pcsTies w := by
    have : pcsTies w = pcsTieLevel + qw * w := rfl
    have h1 : 0 < pcsTieLevel := by decide
    omega
  unfold walkedAtP
  exact pathWitnessR_fit T d L ((logGTR_lt d _ hpos).trans hT) hw _
    (LeanVM.Core.Value.kToNat_lt _) (length_leafRowR_le T d L i _)

/-- As many walked paths by products as asked. -/
theorem length_walkedsP (T : CellTabs) (d : Dict) (L : MemoryImage κ) (i w : ℕ)
    (links eqw tabs leaves reached : E) (la : List E) (step : E) : ∀ (n : ℕ) (gj prev : E),
    (walkedsP T d L i w links eqw tabs leaves reached la step n gj prev).length = n
  | 0, _, _ => rfl
  | n + 1, _, _ => by
    show (_ :: walkedsP T d L i w links eqw tabs leaves reached la step n _ _).length = n + 1
    rw [List.length_cons, length_walkedsP T d L i w links eqw tabs leaves reached la step n]

/-- As many walked paths as asked. -/
theorem length_walkedsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (i w : ℕ)
    (links eqw tabs leaves reached : E) (la : List E) (n j : ℕ) :
    (walkedsR T d L i w links eqw tabs leaves reached la n j).length = n := by
  unfold walkedsR
  exact length_walkedsP T d L i w links eqw tabs leaves reached la _ n _ _

/-- Each walked path by products of a level of `w ≤ 4` windows fits. -/
theorem walkedsP_fit (T : CellTabs) (d : Dict) (L : MemoryImage κ) (i : ℕ) {w : ℕ} (hw : w ≤ 4)
    (links eqw tabs leaves reached : E) (la : List E) (step : E) : ∀ (n : ℕ) (gj prev : E),
    ∀ x ∈ walkedsP T d L i w links eqw tabs leaves reached la step n gj prev, WalkedFit x
  | 0, _, _, x, hx => by
    rw [walkedsP] at hx
    exact absurd hx List.not_mem_nil
  | n + 1, gj, prev, x, hx => by
    have hx' : x ∈ walkedAtP T d L i w links eqw tabs leaves reached la gj prev (prev * step) ::
        walkedsP T d L i w links eqw tabs leaves reached la step n (gj * Protocol.Verifier.gen)
          (prev * step) := hx
    rcases List.mem_cons.1 hx' with rfl | hx''
    · exact walkedAtP_fit T d L i hw links eqw tabs leaves reached la _ _ _
    · exact walkedsP_fit T d L i hw links eqw tabs leaves reached la step n _ _ x hx''

/-- Each walked path of a level of `w ≤ 4` windows fits. -/
theorem walkedsR_fit (T : CellTabs) (d : Dict) (L : MemoryImage κ) (i : ℕ) {w : ℕ} (hw : w ≤ 4)
    (links eqw tabs leaves reached : E) (la : List E) (n j : ℕ) :
    ∀ x ∈ walkedsR T d L i w links eqw tabs leaves reached la n j, WalkedFit x := by
  unfold walkedsR
  exact walkedsP_fit T d L i hw links eqw tabs leaves reached la _ n _ _

/-- The frames of `n` windows are `n`. -/
private theorem length_walkFramesR' (T : CellTabs) (d : Dict) (L : MemoryImage κ)
    (pw : Array E) : ∀ n v, (walkFramesR T d L pw n v).length = n
  | 0, _ => rfl
  | n + 1, v => by
    rw [walkFramesR, List.length_cons, length_walkFramesR' T d L pw n (v + 1)]

/-- A path of `w ≤ 4` windows has at most `4` frames. -/
private theorem length_pathFrames_le4 (T : CellTabs) (d : Dict) (L : MemoryImage κ)
    (pw : Array E) (c : ℕ) {w : ℕ} (hw : w ≤ 4) :
    (if c < 2 then walkFramesR T d L pw w 0 else if c = 2 then []
      else walkFramesR T d L pw (ppI w (c - 3)) 0 ++ partFrameR T d L pw (c - 3)).length ≤ 4 := by
  have hI0 : ppI w (c - 3) ≤ w - 1 := Nat.sub_le _ _
  have hp : (partFrameR T d L pw (c - 3)).length ≤ 1 := by
    unfold partFrameR
    split
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  split_ifs
  · rw [length_walkFramesR']
    exact hw
  · exact Nat.zero_le _
  · rw [List.length_append, length_walkFramesR']
    omega

/-! ## A site's words -/

/-- A frame's words at a site's cells: the cells, the words, the array. -/
private theorem siteWords_le' (h : ReadOK d L dl₀ pdl₀ cW cL) (fo : Option K) {a : Array ℕ}
    (ha : Small a) {k n : ℕ} (hk : k + n < 2 ^ 63) :
    siteWordsC.price d L fo a k n ≤ n * (cW + 2625) + 1270 := by
  have h1 := siteRun_le ha.s hk
  have h2 := fwList_le h fo (siteRun a k n) fun c hc ↦ mem_siteRun_lt ha hc
  rw [length_siteRun] at h2
  rw [siteWordsC.price_eq, length_fwList, length_siteRun]
  link_norm
  simp only [Nat.mul_add] at *
  link_omega

/-- **The `n` words of a frame at a site's cells from `k`**: `cW + siteWordM` a word. -/
theorem siteWords_le (h : ReadOK d L dl₀ pdl₀ cW cL) (fo : Option K) {a : Array ℕ}
    (ha : Small a) {k n : ℕ} (hk : k + n < 2 ^ 63) :
    siteWordsC.price d L fo a k n ≤ n * (cW + siteWordM) + 1500 := by
  have h1 := siteWords_le' h fo ha hk
  have h2 : n * (cW + 2625) ≤ n * (cW + siteWordM) :=
    Nat.mul_le_mul_left n (by unfold siteWordM; omega)
  omega

/-! ## Lists -/

/-- `l.flatten`: `160` an element, `210` a list. -/
private theorem pathFlatten_le {α : Type} : ∀ l : List (List α),
    List.flatten.c0.price l ≤ 160 * l.flatten.length + 210 * l.length + 54
  | [] => by
    rw [List.flatten.c0.price_eq]
    simp only [List.flatten_nil, List.length_nil]
    link_norm
    omega
  | x :: l => by
    have ih := pathFlatten_le l
    have := Closed.append_le x l.flatten
    rw [List.flatten.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, List.flatten_cons,
      List.length_append]
    link_norm
    omega

/-- A deeper row's `K` words off its words: `970` a word. -/
private theorem pathRowOfWords_le (row : List E) :
    Auto.LeanVM.Guest.DecodeR.rowOfWords.c0.price row ≤ row.length * 970 + 400 := by
  have h2 := Sharp.map_le (fun x : E ↦ [x.limb 0, x.limb 1])
    (fun x ↦ Auto.LeanVM.Guest.DecodeR.rowOfWords.c0.lam0.price x + capture 0) (c := 0) row
    fun x _ ↦ by
      rw [Auto.LeanVM.Guest.DecodeR.rowOfWords.c0.lam0.price_eq]; link_norm; link_omega
  have h3 := pathFlatten_le (row.map fun x : E ↦ [x.limb 0, x.limb 1])
  have hf := length_flatten_limbs row
  rw [hf, List.length_map] at h3
  rw [Auto.LeanVM.Guest.DecodeR.rowOfWords.c0.price_eq]
  link_norm
  link_omega

/-! ## The small functions -/

/-- A node off its three cells: five lanes, the vector. -/
private theorem nodeOfCells_le (c0 c1 c2 : E) :
    Auto.LeanVM.Guest.B1.Pcs.nodeOfCells.c0.price c0 c1 c2 ≤ 460 := by
  rw [Auto.LeanVM.Guest.B1.Pcs.nodeOfCells.c0.price_eq]
  link_norm
  omega

/-- A sibling off its three cells: five lanes, the vector. -/
private theorem sibOfCells_le (c0 c1 c2 : E) :
    Auto.LeanVM.Guest.B1.Pcs.sibOfCells.c0.price c0 c1 c2 ≤ 460 := by
  rw [Auto.LeanVM.Guest.B1.Pcs.sibOfCells.c0.price_eq]
  link_norm
  omega

/-- The list of `shake_window`'s specializations. -/
private theorem shakeWindowNames_le :
    Auto.LeanVM.Guest.B1.Pcs.shakeWindowNames.c0.price ≤ 2600 := by
  rw [Auto.LeanVM.Guest.B1.Pcs.shakeWindowNames.c0.price_eq]
  link_norm
  omega

/-- The list of `shake_part`'s specializations. -/
private theorem shakePartNames_le :
    Auto.LeanVM.Guest.B1.Pcs.shakePartNames.c0.price ≤ 2500 := by
  rw [Auto.LeanVM.Guest.B1.Pcs.shakePartNames.c0.price_eq]
  link_norm
  omega

/-- The list of `pcs_path`'s specializations. -/
private theorem pcsPathNames_le :
    Auto.LeanVM.Guest.B1.Pcs.pcsPathNames.c0.price ≤ 2900 := by
  rw [Auto.LeanVM.Guest.B1.Pcs.pcsPathNames.c0.price_eq]
  link_norm
  omega

private theorem ppPlace_le {c w : ℕ} (hw : w ≤ 4) : ppPlace c w ≤ 45 + c := by
  have h1 : 3 * (w - 1) * (w + 1) ≤ 3 * 3 * 5 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 3 (by omega)) (by omega)
  unfold ppPlace
  omega

/-- Where a tie of `w ≤ 4` windows is in `pcs_path`'s specializations. -/
private theorem ppPlace_price_le {c w : ℕ} (hc : c < 2 ^ 32) (hw : w ≤ 4) :
    Auto.LeanVM.Guest.B1.Pcs.ppPlace.c0.price c w ≤ 140 := by
  have h1 : 3 * (w - 1) * (w + 1) ≤ 3 * 3 * 5 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 3 (by omega)) (by omega)
  rw [Auto.LeanVM.Guest.B1.Pcs.ppPlace.c0.price_eq]
  bound_ops
  link_norm
  link_omega

/-- The windows a merged path hashes whole. -/
private theorem ppI_price_le {w dd : ℕ} (hw : w ≤ 4) (hd : dd < 2 ^ 64) :
    Auto.LeanVM.Guest.B1.Pcs.ppI.c0.price w dd ≤ 100 := by
  have hq : qw ≤ 6 := by decide
  have h1 := Nat.div_le_self dd qw
  rw [Auto.LeanVM.Guest.B1.Pcs.ppI.c0.price_eq]
  bound_ops
  link_norm
  link_omega

/-- The levels a merged path hashes of its last window, less one. -/
private theorem ppB_price_le {dd : ℕ} (hd : dd < 2 ^ 64) :
    Auto.LeanVM.Guest.B1.Pcs.ppB.c0.price dd ≤ 100 := by
  have hq : qw ≤ 6 := by decide
  have h1 := Nat.mod_lt dd (show 0 < qw by decide)
  rw [Auto.LeanVM.Guest.B1.Pcs.ppB.c0.price_eq]
  bound_ops
  link_norm
  link_omega

/-- The levels of a part of a window. -/
private theorem partLevels_price_le {a : ℕ} (ha : a < 2 ^ 64) :
    Auto.LeanVM.Guest.B1.Pcs.partLevels.c0.price a ≤ 400 := by
  rw [Auto.LeanVM.Guest.B1.Pcs.partLevels.c0.price_eq]
  bound_ops
  split_ifs <;> (link_norm; link_omega)

/-- The exponent below `512` off the lane table: one lookup. -/
private theorem idxLogR_price_le (h : ReadOK d L dl₀ pdl₀ cW cL) (x : E) :
    Auto.LeanVM.Guest.DecodeR.idxLogR.c0.price d x ≤ 400 := by
  have h1 := tagKey_c0_le (t := tagLanes) (by decide) (x.limb 0)
  have h2 := (dict_lane_le (t := tagLanes) (by decide) (laneCode_lt64 (x.limb 0))).1
  have hv := h.lanes (x.limb 0)
  rw [Auto.LeanVM.Guest.DecodeR.idxLogR.c0.price_eq]
  generalize d.get (tagKey tagLanes (Guest.Located.laneCode (x.limb 0))) = v at *
  generalize LeanVM.Ram.tagKey.c0.price tagLanes (Guest.Located.laneCode (x.limb 0)) = u at *
  cases v with
  | zero => simp only [Nat.rec_zero]; bound_ops; dl_omega
  | succ k => simp only []; bound_ops; dl_omega

/-- The loop of `pcs_queries`' specialization. -/
private theorem queriesLoopFn_price_le {i w : ℕ} (hi : i < 2 ^ 64) (hw : w < 2 ^ 64) :
    Auto.LeanVM.Guest.B1.Pcs.queriesLoopFn.c0.price i w ≤ 150 := by
  rw [Auto.LeanVM.Guest.B1.Pcs.queriesLoopFn.c0.price_eq]
  simp only [ite_self]
  split_ifs <;> (bound_ops; link_norm; link_omega)

/-- The function that hashes a row. -/
private theorem leafFn_price_le {i : ℕ} (hi : i < 2 ^ 64) :
    Auto.LeanVM.Guest.B1.Pcs.leafFn.c0.price i ≤ 100 := by
  rw [Auto.LeanVM.Guest.B1.Pcs.leafFn.c0.price_eq]
  simp only [ite_self]
  bound_ops
  link_norm
  link_omega

/-- A level's kind. -/
private theorem pathLvKind_price_le {i : ℕ} (hi : i < 2 ^ 64) :
    Auto.LeanVM.Guest.DecodeR.lvKind.c0.price i ≤ 100 := by
  rw [Auto.LeanVM.Guest.DecodeR.lvKind.c0.price_eq]
  simp only [ite_self]
  bound_ops
  link_norm
  link_omega

/-! ## A hashed window's data -/

/-- **A `shake_window` or `shake_part` frame's node, siblings and nodes above**, at most six
levels: its `39` words, two digests a level. -/
theorem shakeDataR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (fo : Option K) {a : Array ℕ}
    (ha : Small a) {row levels : ℕ} (hr : row < 2 ^ 32) (hl : levels ≤ 6) :
    shakeDataRC.price d L fo a row levels ≤ 39 * (cW + 2625) + 23400 := by
  have hsr : pcsShakeReads ≤ 64 := by decide
  have hrp : row * pcsShakeReads ≤ row * 64 := Nat.mul_le_mul_left row hsr
  have e1 := siteWords_le' h fo ha (k := row * pcsShakeReads) (n := 3 + 6 * levels) (by omega)
  have hc : (3 + 6 * levels) * (cW + 2625) ≤ 39 * (cW + 2625) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [shakeDataRC.price_eq]
  generalize siteWords d L fo a (row * pcsShakeReads) (3 + 6 * levels) = ws
  have e2 := nodeOfCells_le (ws.getD 0 0) (ws.getD 1 0) (ws.getD 2 0)
  have e3 := Sharp.rangeLoop_le (n := levels) (by omega) []
  have e4 := Sharp.map_le
    (fun r ↦ sibOfCells (ws.getD (3 + 6 * r) 0) (ws.getD (3 + 6 * r + 1) 0)
      (ws.getD (3 + 6 * r + 2) 0))
    (fun r ↦ shakeDataRC.lam0.price ws r + capture 1) (c := 821) (List.range levels)
    fun r hr' ↦ by
      have := List.mem_range.1 hr'
      have := sibOfCells_le (ws.getD (3 + 6 * r) 0) (ws.getD (3 + 6 * r + 1) 0)
        (ws.getD (3 + 6 * r + 2) 0)
      rw [shakeDataRC.lam0.price_eq]
      bound_ops
      link_norm
      link_omega
  have e5 := Sharp.map_le
    (fun r ↦ nodeOfCells (ws.getD (3 + 6 * r + 3) 0) (ws.getD (3 + 6 * r + 4) 0)
      (ws.getD (3 + 6 * r + 5) 0))
    (fun r ↦ shakeDataRC.lam1.price ws r + capture 1) (c := 843) (List.range levels)
    fun r hr' ↦ by
      have := List.mem_range.1 hr'
      have := nodeOfCells_le (ws.getD (3 + 6 * r + 3) 0) (ws.getD (3 + 6 * r + 4) 0)
        (ws.getD (3 + 6 * r + 5) 0)
      rw [shakeDataRC.lam1.price_eq]
      bound_ops
      link_norm
      link_omega
  rw [List.length_range] at e4 e5
  bound_ops
  link_norm
  link_omega

/-! ## A path's frames -/

/-- A hashed window: its `39` words, its frame's lookup, its specialization's name. -/
def pathWinM (cW : ℕ) : ℕ := 39 * (cW + 2625) + 55200

/-- **The windows a walk hashed**, `n` of them from window `v`: `pathWinM` a window. -/
theorem walkFramesR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T)
    (pw : Array E) : ∀ (n v : ℕ), v + n < 2 ^ 32 →
      Auto.LeanVM.Guest.DecodeR.walkFramesR.c0.price T d L pw n v ≤ n * pathWinM cW + 100
  | 0, v, hv => by
    have hq : qw ≤ 6 := by decide
    rw [Auto.LeanVM.Guest.DecodeR.walkFramesR.c0.price_eq]
    bound_ops
    simp only [Nat.rec_zero]
    link_norm
    link_omega
  | n + 1, v, hv => by
    have ih := walkFramesR_le h hT pw n (v + 1) (by omega)
    have hW : pathWinM cW = 39 * (cW + 2625) + 55200 := rfl
    have hq : qw ≤ 6 := by decide
    have h64 : 2 ^ qw ≤ 64 := by decide
    have hlt := logGTR_lt d (pw.getD (2 + 3 * v) 0) (b := 2 ^ qw) (by decide)
    have e1 := logGTR_le h (pw.getD (2 + 3 * v) 0) (b := 2 ^ qw) (by decide)
    have e2 := shakeWindowNames_le
    have e3 := Closed.getD_le shakeWindowNames
      (i := logGTR d (pw.getD (2 + 3 * v) 0) (2 ^ qw)) (by omega) 0
    rw [Auto.LeanVM.Guest.DecodeR.walkFramesR.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    generalize logGTR d (pw.getD (2 + 3 * v) 0) (2 ^ qw) = k at *
    generalize hF : frRC.price d _ _ _ = F
    have eF : F ≤ 20 * (2 * 2) + 4000 * 2 + 5000 := by
      rw [← hF]
      exact fr_le h _ _ _ (by rfl) (by omega)
    generalize hS : shakeDataRC.price d L _ T.pcsWindowWords k qw = S
    have eS : S ≤ 39 * (cW + 2625) + 23400 := by
      rw [← hS]
      exact shakeDataR_le h _ hT.pcsWindowWords (by omega) hq
    bound_ops
    rw [Nat.succ_mul n (pathWinM cW)]
    link_norm
    link_omega

/-- **The part of a window a merged path hashed**: within a window's bound. -/
theorem partFrameR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T)
    (pw : Array E) {dd : ℕ} (hd : dd < 2 ^ 64) : partFrameRC.price T d L pw dd ≤ pathWinM cW := by
  have hW : pathWinM cW = 39 * (cW + 2625) + 55200 := rfl
  have hq : qw ≤ 6 := by decide
  have hpa : pcsPartArms ≤ 62 := by decide
  have hpb : ppB dd ≤ qw - 1 := Nat.sub_le _ _
  have hlt := logGTR_lt d (pw.getD 14 0) (b := pcsPartArms) (by decide)
  have hpl := LeanVM.Guest.DecodeR.partLevels_le (logGTR d (pw.getD 14 0) pcsPartArms)
  have e0 := ppB_price_le hd
  have e1 := logGTR_le h (pw.getD 14 0) (b := pcsPartArms) (by decide)
  have e2 := shakePartNames_le
  have e3 := Closed.getD_le shakePartNames (i := logGTR d (pw.getD 14 0) pcsPartArms)
    (by omega) 0
  have e4 := partLevels_price_le (a := logGTR d (pw.getD 14 0) pcsPartArms) (by omega)
  rw [partFrameRC.price_eq]
  generalize logGTR d (pw.getD 14 0) pcsPartArms = k at *
  by_cases hb : ppB dd = 0
  · simp only [hb, ↓reduceIte]
    bound_ops
    link_norm
    link_omega
  · simp only [hb, ↓reduceIte]
    generalize hF : frRC.price d _ _ _ = F
    have eF : F ≤ 20 * (2 * 2) + 4000 * 2 + 5000 := by
      rw [← hF]
      exact fr_le h _ _ _ (by rfl) (by omega)
    generalize hS : shakeDataRC.price d L _ T.pcsPartWords k (partLevels k) = S
    have eS : S ≤ 39 * (cW + 2625) + 23400 := by
      rw [← hS]
      exact shakeDataR_le h _ hT.pcsPartWords (by omega) (by omega)
    bound_ops
    link_norm
    link_omega

/-! ## A walked path -/

/-- **The walked path of a tie and `w ≤ 4` windows off `pcs_path`'s frame**: its `20` words, at
most four windows' frames, the siblings and the nodes gathered. -/
theorem pathWitnessR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T)
    {c : ℕ} (hc : c < 2 ^ 32) {w : ℕ} (hw : w ≤ 4) (fo : Option K) (q : ℕ) (row : List K) :
    pathWitnessRC.price T d L c w fo q row ≤ 4 * pathWinM cW + 20 * (cW + 2625) + 18100 := by
  have hpr : pcsPathReads ≤ 20 := by decide
  have hpp := ppPlace_le (c := c) hw
  have hpm : ppPlace c w * pcsPathReads ≤ (45 + c) * 20 := Nat.mul_le_mul hpp hpr
  have hI0 : ppI w (c - 3) ≤ w - 1 := Nat.sub_le _ _
  have hW1 : w * pathWinM cW ≤ 4 * pathWinM cW := Nat.mul_le_mul_right _ hw
  have hW2 : (ppI w (c - 3) + 1) * pathWinM cW ≤ 4 * pathWinM cW :=
      Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_one_mul] at hW2
  have e1 := ppPlace_price_le hc hw
  have e2 := siteWords_le' h fo hT.pcsPathWords (k := ppPlace c w * pcsPathReads)
    (n := pcsPathReads) (by omega)
  have hs : pcsPathReads * (cW + 2625) ≤ 20 * (cW + 2625) := Nat.mul_le_mul_right _ hpr
  have e3 := ppI_price_le (w := w) (dd := c - 3) hw (by omega)
  rw [pathWitnessRC.price_eq]
  generalize siteWords d L fo T.pcsPathWords (ppPlace c w * pcsPathReads) pcsPathReads = pw
  have e4 := walkFramesR_le h hT pw w 0 (by omega)
  have e5 := walkFramesR_le h hT pw (ppI w (c - 3)) 0 (by omega)
  have e6 := partFrameR_le h hT pw (dd := c - 3) (by omega)
  have e7 := Closed.append_le (walkFramesR T d L pw (ppI w (c - 3)) 0)
    (partFrameR T d L pw (c - 3))
  rw [length_walkFramesR'] at e7
  have e8 := idxLogR_price_le h (pw.getD 1 0)
  have e9 := nodeOfCells_le (pw.getD 17 0) (pw.getD 18 0) (pw.getD 19 0)
  generalize hFS : (if c < 2 then walkFramesR T d L pw w 0 else _) = FS
  have hn : FS.length ≤ 4 := by
    rw [← hFS]
    exact length_pathFrames_le4 T d L pw c hw
  have hl : (FS.flatMap fun f ↦ f.2.1).length ≤ 24 ∧ (FS.flatMap fun f ↦ f.2.2).length ≤ 24 := by
    rw [← hFS]
    exact length_pathFrames_le T d L pw c hw
  have m1 := Sharp.map_le (fun f : Digest320 × List Digest320 × List Digest320 ↦ f.2.1)
    (fun f ↦ pathWitnessRC.lam0.price f + capture 0) (c := 0) FS fun f _ ↦ by
      rw [pathWitnessRC.lam0.price_eq]; link_norm; link_omega
  have m2 := Sharp.map_le (fun f : Digest320 × List Digest320 × List Digest320 ↦ f.2.2)
    (fun f ↦ pathWitnessRC.lam1.price f + capture 0) (c := 0) FS fun f _ ↦ by
      rw [pathWitnessRC.lam1.price_eq]; link_norm; link_omega
  have f1 := pathFlatten_le (FS.map fun f ↦ f.2.1)
  have f2 := pathFlatten_le (FS.map fun f ↦ f.2.2)
  have hl1 : (FS.map fun f ↦ f.2.1).flatten.length ≤ 24 := hl.1
  have hl2 : (FS.map fun f ↦ f.2.2).flatten.length ≤ 24 := hl.2
  rw [List.length_map] at f1 f2
  generalize hC : List.casesOn (motive := fun _ ↦ ℕ) FS _ _ = C
  have eC : C ≤ 800 := by
    rw [← hC]
    cases FS <;> simp only [] <;> link_norm <;> link_omega
  generalize hN : Nat.casesOn (motive := fun _ ↦ ℕ) c _ _ = N
  have eN : N ≤ 250 := by
    rw [← hN]
    cases c with
    | zero => exact Nat.zero_le _
    | succ k =>
      simp only []
      cases k with
      | zero => bound_ops; simp only [Nat.rec_zero]; link_norm; link_omega
      | succ k =>
        simp only []
        cases k with
        | zero => bound_ops; simp only [Nat.rec_zero]; link_norm; link_omega
        | succ k => simp only []; bound_ops; link_norm; link_omega
  bound_ops
  split_ifs <;> (link_norm; link_omega)

/-- **A row off its leaf's call's frame**: at most `64` words and their limbs. -/
theorem leafRowR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T) {i : ℕ}
    (hi : i < 2 ^ 64) (fo : Option K) :
    leafRowRC.price T d L i fo ≤ 64 * (cW + 2625) + 28000 := by
  have h0 : pcsLanes0 ≤ 64 := by decide
  have h1 : pcsRowCells ≤ 48 := by decide
  have a1 := siteRun_le hT.pcsLeaf0Row.s (k := 0) (n := pcsLanes0) (by omega)
  have a2 := fwList_le h fo (siteRun T.pcsLeaf0Row 0 pcsLanes0) fun c hc ↦
    mem_siteRun_lt hT.pcsLeaf0Row hc
  have a3 := Sharp.map_le (fun x : E ↦ x.limb 0) (fun x ↦ leafRowRC.lam0.price x + capture 0)
    (c := 0) (fwList d L fo (siteRun T.pcsLeaf0Row 0 pcsLanes0)) fun x _ ↦ by
      rw [leafRowRC.lam0.price_eq]; link_norm; link_omega
  have a4 : pcsLanes0 * (cW + 1400) ≤ 64 * (cW + 1400) := Nat.mul_le_mul_right _ h0
  have b1 := siteRun_le hT.pcsLeaf1Row.s (k := 0) (n := pcsRowCells) (by omega)
  have b2 := fwList_le h fo (siteRun T.pcsLeaf1Row 0 pcsRowCells) fun c hc ↦
    mem_siteRun_lt hT.pcsLeaf1Row hc
  have b3 := pathRowOfWords_le (fwList d L fo (siteRun T.pcsLeaf1Row 0 pcsRowCells))
  have b4 : pcsRowCells * (cW + 1400) ≤ 48 * (cW + 1400) := Nat.mul_le_mul_right _ h1
  rw [length_fwList, length_siteRun] at a3 b3
  rw [length_siteRun] at a2 b2
  rw [leafRowRC.price_eq]
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp only [↓reduceIte]
    bound_ops
    link_norm
    link_omega
  · simp only [show i ≠ 0 by omega, ↓reduceIte]
    bound_ops
    link_norm
    link_omega

/-- **A walked path of a level of `w ≤ 4` windows**, its powers of `g` given: its loop's frame
and three words, its position, its row, its `pcs_path` frame and its path. -/
theorem walkedAtP_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T) {i : ℕ}
    (hi : i < 2 ^ 64) {w : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4) (links eqw tabs leaves reached : E)
    {la : List E} (hla : la.length = 8) (gj prev cur : E) :
    walkedAtPC.price T d L i w links eqw tabs leaves reached la gj prev cur ≤
      4 * pathWinM cW + 88 * (cW + 2625) + 169000 := by
  have hk := lvKind_lt i
  have hq : qw ≤ 6 := by decide
  have htl : pcsTieLevel ≤ 3 := by decide
  have hqw : qw * w ≤ qw * 4 := Nat.mul_le_mul_left qw hw4
  have hT' : pcsTies w = pcsTieLevel + qw * w := rfl
  have hpos : 0 < pcsTies w := by
    have h1 : 0 < pcsTieLevel := by decide
    omega
  have e1 := queriesLoopFn_price_le (i := i) (w := w) hi (by omega)
  have e2 := pathLvKind_price_le hi
  have e3 := leafFn_price_le hi
  have e4 := pcsPathNames_le
  have e5 := cellPow_le_small (c := 0) (by omega)
  rw [walkedAtPC.price_eq]
  generalize hF1 : frRC.price d (queriesLoopFn i w) _ _ = F1
  have eF1 : F1 ≤ 20 * (9 * 9) + 4000 * 9 + 5000 := by
    rw [← hF1]
    exact fr_le h _ _ _ (by simp [hla]) (by omega)
  generalize frR d (queriesLoopFn i w) (gj :: la) [] = fo
  have e6 := siteWords_le' h fo hT.pcsLoopWords (k := (lvKind i * 4 + (w - 1)) * 3) (n := 3)
    (by omega)
  generalize siteWords d L fo T.pcsLoopWords ((lvKind i * 4 + (w - 1)) * 3) 3 = lw
  have htie := logGTR_lt d (lw.getD 2 0) hpos
  have e7 := logGTR_le h (lw.getD 2 0) (b := pcsTies w) (by omega)
  generalize logGTR d (lw.getD 2 0) (pcsTies w) = tie at *
  have hp72 := (ppPlace_shape w hw1 hw4 tie htie).1
  have e8 := ppPlace_price_le (c := tie) (w := w) (by omega) hw4
  have e9 := Closed.getD_le pcsPathNames (i := ppPlace tie w) (by omega) 0
  generalize hF2 : frRC.price d (pcsPathName tie w) _ _ = F2
  have eF2 : F2 ≤ 20 * (9 * 9) + 4000 * 9 + 5000 := by
    rw [← hF2]
    exact fr_le h _ _ _ (by rfl) (by omega)
  have e10 := h.word ((lw.getD 0 0).limb 0 * addressOfIndex 0)
  generalize hF3 : frRC.price d (leafFn i) _ _ = F3
  have eF3 : F3 ≤ 20 * (3 * 3) + 4000 * 3 + 5000 := by
    rw [← hF3]
    exact fr_le h _ _ _ (by rfl) (by omega)
  generalize hR : leafRowRC.price T d L i _ = R
  have eR : R ≤ 64 * (cW + 2625) + 28000 := by
    rw [← hR]
    exact leafRowR_le h hT hi _
  generalize hP : pathWitnessRC.price T d L tie w _ _ _ = P
  have eP : P ≤ 4 * pathWinM cW + 20 * (cW + 2625) + 18100 := by
    rw [← hP]
    exact pathWitnessR_le h hT (by omega) hw4 _ _ _
  bound_ops
  link_norm
  link_omega

/-! ## A level's walked paths -/

/-- **The walked paths by products**, `n` of them: `walkedM` a path. -/
theorem walkedsP_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T) {i : ℕ}
    (hi : i < 2 ^ 64) {w : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4) (links eqw tabs leaves reached : E)
    {la : List E} (hla : la.length = 8) (step : E) : ∀ (n : ℕ) (gj prev : E), n < 2 ^ 32 →
      Auto.LeanVM.Guest.DecodeR.walkedsP.c0.price T d L i w links eqw tabs leaves reached la step
        n gj prev ≤ n * walkedM cW + 100
  | 0, gj, prev, _ => by
    rw [Auto.LeanVM.Guest.DecodeR.walkedsP.c0.price_eq]
    bound_ops
    simp only [Nat.rec_zero]
    link_norm
    link_omega
  | n + 1, gj, prev, hn => by
    have ih := walkedsP_le h hT hi hw1 hw4 links eqw tabs leaves reached hla step n
      (gj * Protocol.Verifier.gen) (prev * step) (by omega)
    have e1 := walkedAtP_le h hT hi hw1 hw4 links eqw tabs leaves reached hla gj prev
      (prev * step)
    have hM : walkedM cW = 244 * (cW + siteWordM) + 352700 := rfl
    have hs : siteWordM = 2800 := rfl
    have hW : pathWinM cW = 39 * (cW + 2625) + 55200 := rfl
    rw [Auto.LeanVM.Guest.DecodeR.walkedsP.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    rw [Nat.succ_mul n (walkedM cW)]
    link_norm
    link_omega

/-- **The walked paths `j, j + 1, …` of a level of `w ≤ 4` windows**, `n` of them: three powers
of `g` by squaring, then `walkedM` a path. -/
theorem walkedsR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T) (i : ℕ)
    (hi : i < 2 ^ 64) {w : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4) (links eqw tabs leaves reached : E)
    {la : List E} (hla : la.length = 8) (n j : ℕ) (hj : j + n ≤ 512) :
    Auto.LeanVM.Guest.DecodeR.walkedsR.c0.price T d L i w links eqw tabs leaves reached la n j ≤
      n * walkedM cW + walkTopM := by
  have hT0 : walkTopM = 136000 := rfl
  have hrec : pcsRec ≤ 8 := by decide
  have hrj : pcsRec * j ≤ 8 * 512 := Nat.mul_le_mul hrec (by omega)
  have p1 := powSqE_le Protocol.Verifier.gen 13 (pcsRec * j) (by omega) (by omega)
  have p2 := powSqE_le Protocol.Verifier.gen 4 pcsRec (by omega) (by omega)
  have p3 := powSqE_le Protocol.Verifier.gen 10 j (by omega) (by omega)
  have e1 := walkedsP_le h hT hi hw1 hw4 links eqw tabs leaves reached hla
    (Protocol.Verifier.gen ^ pcsRec) n (Protocol.Verifier.gen ^ j)
    (links * Protocol.Verifier.gen ^ (pcsRec * j)) (by omega)
  rw [Auto.LeanVM.Guest.DecodeR.walkedsR.c0.price_eq]
  bound_ops
  link_norm
  link_omega

/-! ## The path readers -/

/-- **The path readers' prices and sizes**: a site's words, a level's walked paths, their count,
each fitting. -/
theorem pathOwed : PathOwed where
  siteWords := siteWords_le
  walkeds := walkedsR_le
  length := length_walkedsR
  fit := walkedsR_fit

end

end LeanVM.Ram.Price.Dec.Pcs
