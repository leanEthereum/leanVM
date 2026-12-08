module

import LeanVM.ToMathlib.List
public import LeanVM.Guest.DecodeR.Cells

/-!
# leanSPHINCS's signature, off the sites

`sphincsSigR T d L fo` reads the leanSPHINCS signature `verify_sig_lean_sphincs` checks off its
frame `fo`, the dictionary `d` an argument: its words (the randomizer, the counters' marks, each
layer's call of `sp_wots`), the FORS trees' secrets and siblings and the layers' siblings (one cell
at every arm of their window, so read without the window's arm), and each layer's chain starts off
its `sp_wots` frame (`wotsChainsR`: each group's digit word's exponent, then each chain's start at
that arm), at the sites' cells. A value is its two cells (`digestOf`). **`sphincsSigR_eq`**: it is
`Fast.sphincsSigOfN` of the frame map's frame.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Fast LeanVM.Guest.Sites
open LeanVM.Ram LeanVM.Guest.B1.Sig

@[expose] public section

variable {κ : ℕ}

/-- The arms the digit words of the groups name, off the lane table: below `64`. -/
def wotsLogs (d : Dict) : List E → List ℕ
  | [] => []
  | x :: xs => logGTR d x 64 :: wotsLogs d xs

theorem wotsLogs_getD (d : Dict) : ∀ (l : List E) (k : ℕ), k < l.length →
    (wotsLogs d l).getD k 0 = logGTR d (l.getD k 0) 64
  | [], _, h => absurd h (by simp)
  | _ :: _, 0, _ => by simp [wotsLogs]
  | _ :: l, k + 1, h => by
    rw [wotsLogs, List.getD_cons_succ, List.getD_cons_succ,
      wotsLogs_getD d l k (by simpa using h)]

@[simp] theorem length_wotsLogs (d : Dict) : ∀ (l : List E), (wotsLogs d l).length = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (length_wotsLogs d l)

/-- Chains `i, i + 1, …`' starts, `n` of them, off `sp_wots`' frame `w`: chain `i`'s two cells at
the arm its group `i / 3` takes (`ks`). -/
def wotsStartsFrom (T : CellTabs) (d : Dict) (L : MemoryImage κ) (w : Option K) (ks : Array ℕ) :
    ℕ → ℕ → List Sphincs.Digest
  | _, 0 => []
  | i, n + 1 =>
    digestOf (fwR d L w (siteAt T.wotsStarts (64 * (2 * i) + ks.getD (i / 3) 0)))
        (fwR d L w (siteAt T.wotsStarts (64 * (2 * i + 1) + ks.getD (i / 3) 0))) ::
      wotsStartsFrom T d L w ks (i + 1) n

/-- Entry `k` of chains `i, …`' starts is chain `i + k`'s. -/
theorem wotsStartsFrom_getD (T : CellTabs) (d : Dict) (L : MemoryImage κ) (w : Option K)
    (ks : Array ℕ) : ∀ n i k, k < n → (wotsStartsFrom T d L w ks i n).getD k 0 =
      digestOf (fwR d L w (siteAt T.wotsStarts (64 * (2 * (i + k)) + ks.getD ((i + k) / 3) 0)))
        (fwR d L w (siteAt T.wotsStarts (64 * (2 * (i + k) + 1) + ks.getD ((i + k) / 3) 0)))
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, 0, _ => by simp only [wotsStartsFrom, List.getD_cons_zero, Nat.add_zero]
  | n + 1, i, k + 1, h => by
    rw [wotsStartsFrom, List.getD_cons_succ,
      wotsStartsFrom_getD T d L w ks n (i + 1) k (by omega), show i + 1 + k = i + (k + 1) by omega]

/-- **`sp_wots`' chain starts, off its frame `w`**. -/
def wotsChainsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (w : Option K) :
    Array Sphincs.Digest :=
  (wotsStartsFrom T d L w (wotsLogs d (fwSitesFrom d L w T.wotsGroups 0 24)).toArray 0 72).toArray

/-- FORS tree `c`'s opening: its secret's cells (`sec`), its siblings' (`fs`). -/
def forsR (sec fs : Array E) (c : ℕ) : Sphincs.ForsTreeOpening :=
  ⟨digestOf (sec.getD (2 * c) 0) (sec.getD (2 * c + 1) 0),
    fun z ↦ digestOf (fs.getD (2 * (10 * c + z.val)) 0) (fs.getD (2 * (10 * c + z.val) + 1) 0)⟩

/-- Layer `l`'s signature: its counter's marks (`ws`, `verify_sig_lean_sphincs`' words), its chain
starts `cs`, its siblings' cells (`ls`). -/
def spLayerR (d : Dict) (ws ls : Array E) (cs : Array Sphincs.Digest) (l : ℕ)
    (layer : Sphincs.Layer) : Sphincs.LayerSignature layer :=
  ⟨BitVec.ofNat 32 (logGTR d (ws.getD (2 + 4 * l) 0) 256 * 2 ^ 24 +
      logGTR d (ws.getD (3 + 4 * l) 0) 256 * 2 ^ 16 + logGTR d (ws.getD (4 + 4 * l) 0) 256 * 2 ^ 8 +
      logGTR d (ws.getD (5 + 4 * l) 0) 256),
    fun i ↦ cs.getD i.val 0,
    fun j ↦ digestOf (ls.getD (2 * (10 * l + j.val)) 0) (ls.getD (2 * (10 * l + j.val) + 1) 0)⟩

/-- Layer `l`'s `sp_wots` call: its six arguments and its three returns, off the words `ws`. -/
def wotsArgsR (ws : Array E) (l : ℕ) : List E :=
  [ws.getD (14 + 9 * l) 0, ws.getD (15 + 9 * l) 0, ws.getD (16 + 9 * l) 0,
    ws.getD (17 + 9 * l) 0, ws.getD (18 + 9 * l) 0, ws.getD (19 + 9 * l) 0]
def wotsRetsR (ws : Array E) (l : ℕ) : List E :=
  [ws.getD (20 + 9 * l) 0, ws.getD (21 + 9 * l) 0, ws.getD (22 + 9 * l) 0]

/-- **leanSPHINCS's signature, off `verify_sig_lean_sphincs`' frame `fo`** (`sphincsSigOfN`). -/
def sphincsSigR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    Sphincs.SignatureFields :=
  let ws := (fwSitesFrom d L fo T.sphincsWords 0 41).toArray
  let sec := (fwSitesFrom d L fo T.forsSecrets 0 56).toArray
  let fs := (fwSitesFrom d L fo T.forsSibs 0 560).toArray
  let ls := (fwSitesFrom d L fo T.layerSibs 0 60).toArray
  let c0 := wotsChainsR T d L (frR d (fn_idx% sp_wots) (wotsArgsR ws 0) (wotsRetsR ws 0))
  let c1 := wotsChainsR T d L (frR d (fn_idx% sp_wots) (wotsArgsR ws 1) (wotsRetsR ws 1))
  let c2 := wotsChainsR T d L (frR d (fn_idx% sp_wots) (wotsArgsR ws 2) (wotsRetsR ws 2))
  ⟨digestOf (ws.getD 0 0) (ws.getD 1 0), fun c ↦ forsR sec fs c.val,
    LeanVM.Ram.Lang.depFin3 (spLayerR d ws ls c0 0 0) (spLayerR d ws ls c1 1 1)
      (spLayerR d ws ls c2 2 2)⟩

/-! ## The reader is `sphincsSigOfN` -/

/-- The words' positions: the randomizer's, the counters' marks, the calls' values. -/
theorem spWords_rand : spWords.getD 0 0 = spRandPos ∧ spWords.getD 1 0 = spRandPos + 1 :=
  ⟨rfl, rfl⟩

theorem spWords_ctr : ∀ l < 3, ∀ t < 4, spWords.getD (2 + 4 * l + t) 0 = spCtrPos.getD (4 * l + t) 0 := by
  decide

theorem spWords_args : ∀ l < 3,
    spCallArgs.getD l [] = [spWords.getD (14 + 9 * l) 0, spWords.getD (15 + 9 * l) 0,
      spWords.getD (16 + 9 * l) 0, spWords.getD (17 + 9 * l) 0, spWords.getD (18 + 9 * l) 0,
      spWords.getD (19 + 9 * l) 0] ∧
    spCallRets.getD l [] = [spWords.getD (20 + 9 * l) 0, spWords.getD (21 + 9 * l) 0,
      spWords.getD (22 + 9 * l) 0] := by
  decide

/-- A site's list read off a frame, entry `k`. -/
theorem fwSites_getD (d : Dict) (L : MemoryImage κ) (fo : Option K) (a : Array ℕ) {n k : ℕ}
    (hk : k < n) : ((fwSitesFrom d L fo a 0 n).toArray).getD k 0 = fwR d L fo (siteAt a k) := by
  rw [fwSitesFrom_zero, siteList, fwList_map, getD_toArray_map_range _ _ hk]

/-- `sp_wots`' chain starts, off the frame map's frame, are the reader's. -/
theorem wotsChainsR_eq {d : Dict} (hl : Lanes256 d) (L : MemoryImage κ) (args rets : List E)
    {i : ℕ} (hi : i < 72) :
    (wotsChainsR cellTabs d L (frR d (fn_idx% sp_wots) args rets)).getD i 0 =
      chainA spTabs (framesR d L (fn_idx% sp_wots) args rets) i := by
  generalize hw' : framesR d L (fn_idx% sp_wots) args rets = w
  generalize hwo : frR d (fn_idx% sp_wots) args rets = wo
  have hw : ∀ v, w (.n v) = fwR d L wo (cellOf (fn_idx% sp_wots) v) := fun v ↦ by
    rw [← hw', ← hwo, framesR_n, canon_sp_wots]
  have hp : i / 3 < 24 := by omega
  have hks : ((wotsLogs d (fwSitesFrom d L wo cellTabs.wotsGroups 0 24)).toArray).getD (i / 3) 0 =
      armA spTabs w (spTabs.groups.getD (i / 3) 0) 64 := by
    rw [List.getD_toArray, wotsLogs_getD _ _ _ (by simp; omega), fwSitesFrom_zero,
      wotsGroups_list, fwList_map, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hp, Option.map_some, Option.getD_some, ← hw,
      hl.logGTR_eq (by omega), show spTabs.groups = spGroups.toArray from rfl, List.getD_toArray]
    rfl
  have hk : armA spTabs w (spTabs.groups.getD (i / 3) 0) 64 < 64 := logGTWith_lt _ _ (by omega)
  unfold wotsChainsR chainA valAt
  rw [List.getD_toArray (wotsStartsFrom cellTabs d L wo _ 0 72) i 0,
    wotsStartsFrom_getD _ _ _ _ _ 72 0 i hi, Nat.zero_add]
  have e0 := wotsStarts_at hi hk (j := 0) (by omega)
  have e1 := wotsStarts_at hi hk (j := 1) (by omega)
  simp only [Nat.add_zero] at e0
  rw [Nat.add_right_comm _ 1] at e1
  rw [hks, e0, e1, hw, hw,
    show spTabs.groups = spGroups.toArray from rfl, show spTabs.startRel = tabA spStartRel from rfl,
    List.getD_toArray, offAtA_tabA, Nat.add_zero, Nat.add_right_comm]

theorem sphincsSigR_eq {d : Dict} (hd : Lanes256 d) (L : MemoryImage κ) (args : List E) :
    sphincsSigR cellTabs d L (frR d (fn_idx% verify_sig_lean_sphincs) args []) =
      sphincsSigOfN (framesR d L (fn_idx% verify_sig_lean_sphincs) args []) (framesR d L) := by
  generalize hσ' : framesR d L (fn_idx% verify_sig_lean_sphincs) args [] = σ
  generalize hfo : frR d (fn_idx% verify_sig_lean_sphincs) args [] = fo
  have hσ : ∀ v, σ (.n v) = fwR d L fo (cellOf (fn_idx% verify_sig_lean_sphincs) v) := fun v ↦ by
    rw [← hσ', ← hfo, framesR_n, canon_verify_sig_lean_sphincs]
  have hws : ∀ k < 41, ((fwSitesFrom d L fo cellTabs.sphincsWords 0 41).toArray).getD k 0 =
      σ (.n (spWords.getD k 0)) := fun k hk ↦ by
    rw [fwSitesFrom_zero, sphincsWords_list, fwList_map, getD_toArray_map_range _ _ hk, hσ]
  have hargs : ∀ l < 3,
      wotsArgsR (fwSitesFrom d L fo cellTabs.sphincsWords 0 41).toArray l = spWotsArgs σ l ∧
        wotsRetsR (fwSitesFrom d L fo cellTabs.sphincsWords 0 41).toArray l = spWotsRets σ l :=
    fun l hl ↦ by
      obtain ⟨ha, hr⟩ := spWords_args l hl
      simp only [wotsArgsR, wotsRetsR, spWotsArgs, spWotsRets, ha, hr, List.map_cons, List.map_nil,
        hws _ (show 14 + 9 * l < 41 by omega), hws _ (show 15 + 9 * l < 41 by omega),
        hws _ (show 16 + 9 * l < 41 by omega), hws _ (show 17 + 9 * l < 41 by omega),
        hws _ (show 18 + 9 * l < 41 by omega), hws _ (show 19 + 9 * l < 41 by omega),
        hws _ (show 20 + 9 * l < 41 by omega), hws _ (show 21 + 9 * l < 41 by omega),
        hws _ (show 22 + 9 * l < 41 by omega)]
      exact ⟨trivial, trivial⟩
  have hlayer : ∀ (l : Sphincs.Layer),
      spLayerR d (fwSitesFrom d L fo cellTabs.sphincsWords 0 41).toArray
        (fwSitesFrom d L fo cellTabs.layerSibs 0 60).toArray
        (wotsChainsR cellTabs d L (frR d (fn_idx% sp_wots)
          (wotsArgsR (fwSitesFrom d L fo cellTabs.sphincsWords 0 41).toArray l.val)
          (wotsRetsR (fwSitesFrom d L fo cellTabs.sphincsWords 0 41).toArray l.val))) l.val l =
        layerA spTabs σ (framesR d L (fn_idx% sp_wots) (spWotsArgs σ l.val) (spWotsRets σ l.val))
          l.val l := by
    intro l
    have hl : l.val < 3 := l.isLt
    obtain ⟨ha, hr⟩ := hargs l.val hl
    rw [ha, hr]
    apply layerSignature_ext
    · have hc : ∀ t < 4, logGTR d ((fwSitesFrom d L fo cellTabs.sphincsWords 0 41).toArray.getD
          (2 + 4 * l.val + t) 0) 256 = armA spTabs σ (spTabs.ctr.getD (4 * l.val + t) 0) 256 :=
        fun t ht ↦ by
          rw [hws _ (by omega), spWords_ctr _ hl _ ht, hd.logGTR_eq le_rfl,
            show spTabs.ctr = spCtrPos.toArray from rfl, List.getD_toArray]
          rfl
      have h0 := hc 0 (by omega)
      have h1 := hc 1 (by omega)
      have h2 := hc 2 (by omega)
      have h3 := hc 3 (by omega)
      simp only [Nat.add_zero] at h0
      rw [show 2 + 4 * l.val + 1 = 3 + 4 * l.val by omega] at h1
      rw [show 2 + 4 * l.val + 2 = 4 + 4 * l.val by omega] at h2
      rw [show 2 + 4 * l.val + 3 = 5 + 4 * l.val by omega] at h3
      simp only [spLayerR, layerA, counterA, h0, h1, h2, h3]
      rfl
    · funext i
      exact wotsChainsR_eq hd L _ _ i.isLt
    · funext j
      have hj := j.isLt
      unfold Sphincs.layerHeight at hj
      have hz : j.val < 10 := by split at hj <;> omega
      have hn := winArms_le l.val hl j.val hz
      have hk : armA spTabs σ (spLwin.getD (3 * l.val + pathWin j.val) 0)
          (winArms (layerHeightN l.val) (pathWin j.val)) < 16 :=
        (logGTWith_lt _ _ (by unfold winArms; positivity)).trans_le hn
      have e0 := layerSib_at hl hz hk (j := 0) (by omega)
      have e1 := layerSib_at hl hz hk (j := 1) (by omega)
      simp only [Nat.add_zero] at e0
      rw [Nat.add_right_comm _ 1] at e1
      simp only [spLayerR, layerA, layerSibA, valAt]
      rw [fwSites_getD _ _ _ _ (by omega), fwSites_getD _ _ _ _ (by omega), e0, e1, ← hσ, ← hσ,
        show spTabs.lwin = spLwin.toArray from rfl, show spTabs.layerRel = tabA spLayerRel from rfl,
        List.getD_toArray, offAtA_tabA]
  unfold sphincsSigR sphincsSigOfN sphincsSigOfA
  dsimp only
  apply signature_ext
  · show digestOf _ _ = valAt σ spRandPos
    rw [hws 0 (by omega), hws 1 (by omega), spWords_rand.1, spWords_rand.2]
    rfl
  · funext c
    have hc : c.val < 28 := c.isLt
    apply forsTreeOpening_ext
    · have hk : armA spTabs σ (spFwin.getD (3 * c.val) 0) 16 < 16 := logGTWith_lt _ _ (by omega)
      have e0 := forsSec_at hc hk (j := 0) (by omega)
      have e1 := forsSec_at hc hk (j := 1) (by omega)
      simp only [Nat.add_zero] at e0
      rw [Nat.add_right_comm _ 1] at e1
      simp only [forsR, forsOpeningA, valAt]
      rw [fwSites_getD _ _ _ _ (by omega), fwSites_getD _ _ _ _ (by omega), e0, e1, ← hσ, ← hσ,
        show spTabs.fwin = spFwin.toArray from rfl, show spTabs.secRel = spSecRel.toArray from rfl,
        List.getD_toArray, List.getD_toArray]
    · funext z
      have hz : z.val < 10 := z.isLt
      have hk : armA spTabs σ (spFwin.getD (3 * c.val + pathWin z.val) 0) 16 < 16 :=
        logGTWith_lt _ _ (by omega)
      have e0 := forsSib_at hc hz hk (j := 0) (by omega)
      have e1 := forsSib_at hc hz hk (j := 1) (by omega)
      simp only [Nat.add_zero] at e0
      rw [Nat.add_right_comm _ 1] at e1
      simp only [forsR, forsOpeningA, valAt]
      rw [fwSites_getD _ _ _ _ (by omega), fwSites_getD _ _ _ _ (by omega), e0, e1, ← hσ, ← hσ,
        show spTabs.fwin = spFwin.toArray from rfl, show spTabs.forsRel = tabA spForsRel from rfl,
        List.getD_toArray, offAtA_tabA]
  · funext l
    match l with
    | ⟨0, _⟩ => exact hlayer 0
    | ⟨1, _⟩ => exact hlayer 1
    | ⟨2, _⟩ => exact hlayer 2

end

end LeanVM.Guest.DecodeR
