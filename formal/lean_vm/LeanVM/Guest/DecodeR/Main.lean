module

public import LeanVM.Guest.DecodeR.Sphincs
public import LeanVM.Guest.DecodeR.Da
public import LeanVM.Guest.Fast.Search
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Guest.Data.ValNames.aggregate_claims
import LeanVM.Guest.Fast.DiscreteLog
public import LeanVM.Guest.DecodeR.Cells
import LeanVM.ToMathlib.List
import LeanVM.Guest.Data.ValNames.«main_loop2»

/-!
# leanXMSS's signature, off the sites

`xmssSigR T d L fo` reads the leanXMSS signature `main_loop2`'s iteration checks off its
frame `fo`, the dictionary `d` an argument: the windows', randomizer's and digits' words (the
exponents of the windows and digits off the lane table, `logGTR`), then each
chain's start at the arm its group's digit takes (`xmssStartCells`), each level's sibling (one
cell at every arm), at the sites' cells (`Sites/Inventory.lean`). **`xmssSigR_eq`**: it is
`Fast.xmssSigOfN` of the frame map's frame.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Fast LeanVM.Guest.Sites
open LeanVM.Ram LeanVM.Guest.B1.Sig

@[expose] public section

variable {κ : ℕ}

/-- Chain `q`'s start, at the arm its group's digit takes (`ks`: the digits' exponents). -/
def xmssStartCells (T : CellTabs) (ks : List ℕ) : List ℕ :=
  (List.range 64).map fun q ↦ siteAt T.xmssStartsCls (9 * (q / 4) +
    siteAt T.xmssStartsIds (256 * (4 * lxTabIdx (q / 4) + q % 4) + ks.getD (q / 4) 0))

/-- **leanXMSS's signature, off `main_loop2`'s frame `fo`** (`xmssSigOfN`). -/
def xmssSigR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    LeanXmss.SignatureFields :=
  let kw := logGTList d 256 (fwList d L fo (siteList T.xmssWins 4))
  let rhos := (fwList d L fo (siteList T.xmssRhos 1)).toArray
  let ks := logGTList d 256 (fwList d L fo (siteList T.xmssDigits 16))
  let starts := (fwList d L fo (xmssStartCells T ks)).toArray
  let sibs := (fwList d L fo (siteList T.xmssSibs 32)).toArray
  ⟨⟨lxLeafOf kw, lxLeafOf_lt kw⟩, xv (rhos.getD 0 0), fun i ↦ xv (starts.getD i.val 0),
    fun l ↦ xv (sibs.getD l.val 0)⟩

/-! ## The reader is `xmssSigOfN` -/

/-- **Off the frame map's frame, the reader is `xmssSigOfN`**, the lane table holding the first
`256` powers (`Lanes256`). -/
theorem xmssSigR_eq {d : Dict} (hl : Lanes256 d) (L : MemoryImage κ) (args : List E) :
    xmssSigR cellTabs d L (frR d (fn_idx% main_loop2) args []) =
      xmssSigOfN (framesR d L (fn_idx% main_loop2) args []) := by
  have hg : (logGTR d · 256) = (logGTWith gLanes · 256) :=
    funext (hl.logGTR_eq le_rfl)
  generalize hσ' : framesR d L (fn_idx% main_loop2) args [] = σ
  generalize hfo : frR d (fn_idx% main_loop2) args [] = fo
  have hσ : ∀ v, σ (.n v) = fwR d L fo (cellOf (fn_idx% main_loop2) v) := fun v ↦ by
    rw [← hσ', ← hfo, framesR_n, canon_xmss]
  have hkw : (fwList d L fo (siteList cellTabs.xmssWins 4)).map (logGTWith gLanes · 256) =
      (List.range 4).map fun w ↦ logGTWith gLanes (σ (.n ((val% «main_loop2» "windows[0]") + w))) 256 := by
    simp only [xmssWins_list, fwList_map, List.map_map, Function.comp_def, hσ]
  have hks : (fwList d L fo (siteList cellTabs.xmssDigits 16)).map (logGTWith gLanes · 256) =
      (List.range 16).map fun k ↦ logGTWith gLanes (σ (.n (lxDigitBase + k))) 256 := by
    simp only [xmssDigits_list, fwList_map, List.map_map, Function.comp_def, hσ]
  have hk256 : ∀ x : E, logGTWith gLanes x 256 < 256 := fun x ↦ logGTWith_lt _ x (by norm_num)
  unfold xmssSigR xmssSigOfN xmssSigOfA
  simp only [logGTList_eq, hg, hkw]
  rw [LeanXmss.SignatureFields.mk.injEq]
  refine ⟨rfl, ?_, funext fun i ↦ ?_, funext fun l ↦ ?_⟩
  · rw [xmssRhos_list, fwList_map, getD_toArray_map_range _ _ (by norm_num), hσ]
  · have hi : i.val < 64 := i.isLt
    rw [hks, xmssStartCells, fwList_map, getD_toArray_map_range _ _ hi,
      List.getD_map_range _ (by omega), xmssStarts_at hi (hk256 _)]
    unfold lxChainCell lxArmsTaken
    rw [lxGroupTab_eq, offAtA_tabA, List.getD_map_range _ (by omega)]
    simp only [xmssTabs, hσ]
  · have hl32 : l.val < 32 := l.isLt
    have hw : l.val / 8 < 4 := by omega
    rw [xmssSibs_list (hk256 (σ (.n ((val% «main_loop2» "windows[0]") + l.val / 8)))), fwList_map,
      getD_toArray_map_range _ _ hl32, List.getD_map_range _ hw]
    simp only [xmssTabs, hσ]

end

end LeanVM.Guest.DecodeR

/-!
# `main`'s readers, off the sites

`main`'s frame is at `fp = 1`; its words are read at its cells (the site `mainRow`): `mw T d L k`
is `End.mainValWith`'s value `k` (`mw_eq`). Off them and the memory, the dictionary `d` an
argument:

* `decIvR`, `decStmtR`: the IV and the statement (`B1.Main.decIv`, `decStmt`), a table's
  claims read slot by slot (`xmssRunR`, `sphincsRunR`);
* the coverage table's marks read once (`marksR`), each region's sorted (`regionR`,
  `Fast.coverTable`): a child's statement (`kidStmtR`, `B1.Main.kidStmt`), the raw signatures'
  slots (`slotIn`, `B1.Main.slotOf`);
* the raw signatures (`rawXmssR`, `rawSphincsR`), the direct DA check (`daOptR`), the batching's
  hints (`aggHintsR`).
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Fast LeanVM.Guest.Sites
open LeanVM.Ram LeanVM.Guest.B1 LeanVM.Guest.B1.Main LeanVM.Protocol.Verifier LeanVM.Guest.Located
open LeanVM.Node LeanVM.Protocol

@[expose] public section

variable {κ : ℕ}

/-! ## `main`'s words -/

/-- `main`'s word `k`, its frame at `fp = 1`. -/
def mw (T : CellTabs) (d : Dict) (L : MemoryImage κ) (k : ℕ) : E :=
  fwR d L (some 1) (siteAt T.main k)

theorem mw_eq (d : Dict) (L : MemoryImage κ) (k : ℕ) :
    mw cellTabs d L k = End.mainValWith (rdR d L) (.n k) := by
  rw [mw, main_at]
  rfl

/-- `main`'s words `ks`. -/
def mwList (T : CellTabs) (d : Dict) (L : MemoryImage κ) (ks : List ℕ) : List E :=
  fwList d L (some 1) (ks.map (siteAt T.main))

theorem mwList_eq (d : Dict) (L : MemoryImage κ) (ks : List ℕ) :
    mwList cellTabs d L ks = ks.map fun k ↦ End.mainValWith (rdR d L) (.n k) := by
  rw [mwList, fwList_map]
  exact List.map_congr_left fun k _ ↦ mw_eq d L k

/-! ## The memory's cells -/

theorem limb0_mul_gen_pow (p : E) (n : ℕ) : (p * gen ^ n).limb 0 = p.limb 0 * addressOfIndex n := by
  rw [mul_gen_pow_eq, LeanVM.Guest.Value.ofLimbs_limb0]

theorem readCells_eq (d : Dict) (L : MemoryImage κ) (p : E) (n : ℕ) :
    readCells (rdR d L) p n = wordsFromR d L (p.limb 0) n := by
  rw [wordsFromR_eq, wordsFrom_eq]
  rfl

theorem cellAt_eq (d : Dict) (L : MemoryImage κ) (p : E) (k : ℕ) :
    cellAt (rdR d L) p k = wordR d L (p.limb 0 * addressOfIndex k) := rfl

/-- The leanXMSS claim of the slot at `x`. -/
def xmssAtR (d : Dict) (L : MemoryImage κ) (x : K) : LeanXmssClaim :=
  let c := wordsFromR d L x 4
  Sig.xmssClaimOf (c.getD 0 0) (c.getD 1 0) (c.getD 2 0) (c.getD 3 0)

/-- The leanSPHINCS claim of the slot at `x`. -/
def sphincsAtR (d : Dict) (L : MemoryImage κ) (x : K) : LeanSphincsClaim :=
  let c := wordsFromR d L x 4
  Sig.sphincsClaimOf (c.getD 0 0) (c.getD 1 0) (c.getD 2 0) (c.getD 3 0)

theorem xmssAt_eq (d : Dict) (L : MemoryImage κ) (p : E) (s : ℕ) :
    xmssAt (rdR d L) p s = xmssAtR d L (p.limb 0 * addressOfIndex (4 * s)) := by
  rw [xmssAt, xmssAtR, slotCells, readCells_eq, limb0_mul_gen_pow]

theorem sphincsAt_eq (d : Dict) (L : MemoryImage κ) (p : E) (s : ℕ) :
    sphincsAt (rdR d L) p s = sphincsAtR d L (p.limb 0 * addressOfIndex (4 * s)) := by
  rw [sphincsAt, sphincsAtR, slotCells, readCells_eq, limb0_mul_gen_pow]

/-- The leanXMSS claims of `n` consecutive slots from `x`, each `step` further. -/
def xmssRunR (d : Dict) (L : MemoryImage κ) (step : K) : K → ℕ → List LeanXmssClaim
  | _, 0 => []
  | x, n + 1 => xmssAtR d L x :: xmssRunR d L step (x * step) n

/-- The leanSPHINCS claims of `n` consecutive slots (`xmssRunR`). -/
def sphincsRunR (d : Dict) (L : MemoryImage κ) (step : K) : K → ℕ → List LeanSphincsClaim
  | _, 0 => []
  | x, n + 1 => sphincsAtR d L x :: sphincsRunR d L step (x * step) n

/-- The leanXMSS claims of the slots `ss` of the table at `a`. -/
def xmssSlotsR (d : Dict) (L : MemoryImage κ) (a : K) : List ℕ → List LeanXmssClaim
  | [] => []
  | s :: ss => xmssAtR d L (a * addressOfIndex (4 * s)) :: xmssSlotsR d L a ss

/-- The leanSPHINCS claims of the slots `ss` of the table at `a`. -/
def sphincsSlotsR (d : Dict) (L : MemoryImage κ) (a : K) : List ℕ → List LeanSphincsClaim
  | [] => []
  | s :: ss => sphincsAtR d L (a * addressOfIndex (4 * s)) :: sphincsSlotsR d L a ss

theorem gpow_four_succ (a : K) (s : ℕ) :
    a * addressOfIndex (4 * s) * addressOfIndex 4 = a * addressOfIndex (4 * (s + 1)) := by
  rw [mul_assoc]
  show a * (g ^ (4 * s) * g ^ 4) = a * g ^ (4 * (s + 1))
  rw [← pow_add]
  ring_nf

theorem xmssRunR_eq (d : Dict) (L : MemoryImage κ) (p : E) : ∀ n s,
    xmssRunR d L (addressOfIndex 4) (p.limb 0 * addressOfIndex (4 * s)) n =
      (List.range' s n).map (xmssAt (rdR d L) p)
  | 0, _ => rfl
  | n + 1, s => by
    rw [xmssRunR, gpow_four_succ, xmssRunR_eq d L p n (s + 1), List.range'_succ, List.map_cons,
      xmssAt_eq]

theorem sphincsRunR_eq (d : Dict) (L : MemoryImage κ) (p : E) : ∀ n s,
    sphincsRunR d L (addressOfIndex 4) (p.limb 0 * addressOfIndex (4 * s)) n =
      (List.range' s n).map (sphincsAt (rdR d L) p)
  | 0, _ => rfl
  | n + 1, s => by
    rw [sphincsRunR, gpow_four_succ, sphincsRunR_eq d L p n (s + 1), List.range'_succ,
      List.map_cons, sphincsAt_eq]

theorem xmssSlotsR_eq (d : Dict) (L : MemoryImage κ) (p : E) :
    ∀ ss, xmssSlotsR d L (p.limb 0) ss = ss.map (xmssAt (rdR d L) p)
  | [] => rfl
  | s :: ss => by rw [xmssSlotsR, xmssSlotsR_eq d L p ss, List.map_cons, xmssAt_eq]

theorem sphincsSlotsR_eq (d : Dict) (L : MemoryImage κ) (p : E) :
    ∀ ss, sphincsSlotsR d L (p.limb 0) ss = ss.map (sphincsAt (rdR d L) p)
  | [] => rfl
  | s :: ss => by rw [sphincsSlotsR, sphincsSlotsR_eq d L p ss, List.map_cons, sphincsAt_eq]

theorem gpow_four_zero (a : K) : a * addressOfIndex (4 * 0) = a := by
  show a * g ^ (4 * 0) = a
  rw [Nat.mul_zero, pow_zero, mul_one]

/-- The DA digest of slot `k` of the digests at `p` (`daDigestAt`). -/
def daDigestR (d : Dict) (L : MemoryImage κ) (p : E) (k : ℕ) : Digest256 :=
  Main.digestOfCells (wordR d L (p.limb 0 * addressOfIndex (2 * k)))
    (wordR d L (p.limb 0 * addressOfIndex (2 * k + 1)))

/-! ## The IV and the statement -/

/-- **The iv** (`decIv`). -/
def decIvR (T : CellTabs) (d : Dict) (L : MemoryImage κ) : Digest256 :=
  Main.digestOfCells (mw T d L (val% «main» "fiat_shamir_iv[0]")) (mw T d L (val% «main» "fiat_shamir_iv[1]"))

/-- **The statement** (`decStmt`). -/
def decStmtR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ) :
    NodeStatement :=
  ⟨⟨xmssRunR d L (addressOfIndex 4) ((mw T d L (val% «main» "lx_table")).limb 0)
      (gLogR d dl₀ (mw T d L (val% «main» "meta[0]"))),
    sphincsRunR d L (addressOfIndex 4) ((mw T d L (val% «main» "lean_sphincs_table")).limb 0)
      (gLogR d dl₀ (mw T d L (val% «main» "meta[3]"))),
    daDigestR d L (mw T d L (val% «main» "da_digests"))
      (gLogR d dl₀ (mw T d L (val% «main» "da_pick")))⟩,
   deferOfCells (wordsFromR d L ((mw T d L (val% «main» "defer_stmt")).limb 0) 24)⟩

theorem decIvR_eq (d : Dict) (L : MemoryImage κ) :
    decIvR cellTabs d L = decIv (End.mainValWith (rdR d L)) := by
  rw [decIvR, decIv, mw_eq, mw_eq]

theorem xmssRunR_range (d : Dict) (L : MemoryImage κ) (p : E) (n : ℕ) :
    xmssRunR d L (addressOfIndex 4) (p.limb 0) n = (List.range n).map (xmssAt (rdR d L) p) := by
  have h := xmssRunR_eq d L p n 0
  rwa [gpow_four_zero, ← List.range_eq_range'] at h

theorem sphincsRunR_range (d : Dict) (L : MemoryImage κ) (p : E) (n : ℕ) :
    sphincsRunR d L (addressOfIndex 4) (p.limb 0) n =
      (List.range n).map (sphincsAt (rdR d L) p) := by
  have h := sphincsRunR_eq d L p n 0
  rwa [gpow_four_zero, ← List.range_eq_range'] at h

theorem decStmtR_eq {d : Dict} {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec (dlR d dl₀))
    (L : MemoryImage κ) :
    decStmtR cellTabs d L dl₀ = decStmt (End.mainValWith (rdR d L)) (rdR d L) := by
  simp only [decStmtR, decStmt, mw_eq, gLogR_eq hdl, xmssRunR_range, sphincsRunR_range,
    readCells_eq]
  rfl

/-! ## The coverage table -/

/-- The coverage table's marks, slots `0 … n − 1`, each read once (`markOf`). -/
def marksR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ) (n : ℕ) :
    Array ℕ :=
  (gLogList d dl₀ (wordsFromR d L ((mw T d L (val% «main» "cover")).limb 0) n)).toArray

/-- The region `[lo, lo + len)` of the marks `ms`, sorted with its slots (`coverTable`). -/
def regionR (ms : Array ℕ) (lo len : ℕ) : Array ℕ × Array ℕ :=
  coverTable (regionPairs (fun s ↦ ms.getD (lo + s) 0) len)

theorem marksR_getD {d : Dict} {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec (dlR d dl₀))
    (L : MemoryImage κ) {n s : ℕ} (hs : s < n) :
    (marksR cellTabs d L dl₀ n).getD s 0 = markOf (rdR d L) (End.mainValWith (rdR d L)) s := by
  rw [marksR, gLogList_eq, wordsFromR_eq, wordsFrom_eq, List.map_map,
    getD_toArray_map_range _ _ hs, Function.comp_apply, gLogR_eq hdl, mw_eq]
  rfl

theorem regionR_eq {ms : Array ℕ} {lo len : ℕ} {mk : ℕ → ℕ}
    (h : ∀ s < len, ms.getD (lo + s) 0 = mk s) :
    regionR ms lo len = coverTable (regionPairs mk len) := by
  unfold regionR regionPairs
  congr 1
  exact List.map_congr_left fun s hs ↦ by
    show (ms.getD (lo + s) 0, s) = (mk s, s)
    rw [h s (List.mem_range.1 hs)]

section Region

variable {rd : Reader} {σ : Val} {ms : Array ℕ} {lo len : ℕ}

theorem kidSlotsIn_regionR (h : ∀ s < len, ms.getD (lo + s) 0 = markOf rd σ (lo + s))
    (a b : ℕ) :
    kidSlotsIn (regionR ms lo len).1 (regionR ms lo len).2 a b = kidSlots rd σ lo len a b := by
  rw [regionR_eq h, kidSlotsIn_coverTable]
  rfl

theorem countIn_regionR (h : ∀ s < len, ms.getD (lo + s) 0 = markOf rd σ (lo + s)) (a b : ℕ) :
    countIn (regionR ms lo len).1 a b = segCount rd σ lo len a b := by
  rw [regionR_eq h, countIn_coverTable]
  rfl

theorem slotIn_regionR (h : ∀ s < len, ms.getD (lo + s) 0 = markOf rd σ (lo + s)) (e : ℕ) :
    slotIn (regionR ms lo len).1 (regionR ms lo len).2 e = slotOf rd σ lo len e := by
  rw [regionR_eq h, slotIn_coverTable]
  rfl

end Region

/-- **Child `c`'s statement** (`kidStmt`), off the regions' tables `tx`, `ts`. -/
def kidStmtR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ)
    (tx ts : Array ℕ × Array ℕ) (c : ℕ) : NodeStatement :=
  let w := (mw T d L (val% «main» "written")).limb 0
  let a := gLogR d dl₀ (wordR d L (w * addressOfIndex c))
  let b := gLogR d dl₀ (wordR d L (w * addressOfIndex (c + 1)))
  ⟨⟨xmssSlotsR d L ((mw T d L (val% «main» "lx_table")).limb 0) (kidSlotsIn tx.1 tx.2 a b),
    sphincsSlotsR d L ((mw T d L (val% «main» "lean_sphincs_table")).limb 0)
      (kidSlotsIn ts.1 ts.2 (a + countIn tx.1 a b) b),
    daDigestR d L (mw T d L (val% «main» "da_digests")) c⟩,
   deferOfCells (wordsFromR d L
     ((mw T d L (val% «main» "child_carried")).limb 0 * addressOfIndex (24 * c)) 24)⟩

/-- The two regions' tables off the marks: leanXMSS's slots, then leanSPHINCS's. -/
def regionsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ) :
    (Array ℕ × Array ℕ) × (Array ℕ × Array ℕ) :=
  let nx := gLogR d dl₀ (mw T d L (val% «main» "lx_slots_g"))
  let ns := gLogR d dl₀ (mw T d L (val% «main» "lean_sphincs_slots_g"))
  let ms := marksR T d L dl₀ (nx + ns)
  (regionR ms 0 nx, regionR ms nx ns)

section Kids

variable {d : Dict} {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec (dlR d dl₀)) (L : MemoryImage κ)
include hdl

theorem regionsR_fst :
    ∀ s < lxSlots (End.mainValWith (rdR d L)),
      (marksR cellTabs d L dl₀ (lxSlots (End.mainValWith (rdR d L)) +
        lsSlots (End.mainValWith (rdR d L)))).getD (0 + s) 0 =
      markOf (rdR d L) (End.mainValWith (rdR d L)) (0 + s) :=
  fun _ hs ↦ marksR_getD hdl L (by omega)

theorem regionsR_snd :
    ∀ s < lsSlots (End.mainValWith (rdR d L)),
      (marksR cellTabs d L dl₀ (lxSlots (End.mainValWith (rdR d L)) +
        lsSlots (End.mainValWith (rdR d L)))).getD (lxSlots (End.mainValWith (rdR d L)) + s) 0 =
      markOf (rdR d L) (End.mainValWith (rdR d L)) (lxSlots (End.mainValWith (rdR d L)) + s) :=
  fun _ hs ↦ marksR_getD hdl L (by omega)

theorem regionsR_eq : regionsR cellTabs d L dl₀ =
    (regionR (marksR cellTabs d L dl₀ (lxSlots (End.mainValWith (rdR d L)) +
        lsSlots (End.mainValWith (rdR d L)))) 0 (lxSlots (End.mainValWith (rdR d L))),
      regionR (marksR cellTabs d L dl₀ (lxSlots (End.mainValWith (rdR d L)) +
        lsSlots (End.mainValWith (rdR d L)))) (lxSlots (End.mainValWith (rdR d L)))
        (lsSlots (End.mainValWith (rdR d L)))) := by
  simp only [regionsR, mw_eq, gLogR_eq hdl]
  rfl

/-- **Off the regions' tables, child `c`'s statement is `kidStmt`'s.** -/
theorem kidStmtR_eq (c : ℕ) :
    kidStmtR cellTabs d L dl₀ (regionsR cellTabs d L dl₀).1 (regionsR cellTabs d L dl₀).2 c =
      kidStmt (rdR d L) (End.mainValWith (rdR d L)) c := by
  rw [regionsR_eq hdl L]
  simp only [kidStmtR, kidStmt, kidSlotsIn_regionR (regionsR_fst hdl L),
    kidSlotsIn_regionR (regionsR_snd hdl L), countIn_regionR (regionsR_fst hdl L), mw_eq,
    gLogR_eq hdl, xmssSlotsR_eq, sphincsSlotsR_eq, readCells_eq, limb0_mul_gen_pow]
  rfl

end Kids

/-! ## The raw signatures, the direct DA check, the hints -/

/-- `main_loop2`'s arguments after its counter (`l2Args`). -/
def l2ArgsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) : List E :=
  mwList T d L [val% «main» "meta[2]", val% «main» "lx_slots_g", val% «main» "cover",
    val% «main» "lx_table"]

/-- The raw leanXMSS signatures of the marks `j, j + 1, …`, `n` of them, `x = g^j`: each the
claim of the slot holding its mark (`tx`), with the signature of `main_loop2`'s iteration. -/
def rawXmssR (T : CellTabs) (d : Dict) (L : MemoryImage κ)
    (tx : Array ℕ × Array ℕ) (la : List E) (lx : K) :
    ℕ → E → ℕ → List (LeanXmssClaim × LeanXmss.Signature)
  | 0, _, _ => []
  | n + 1, x, j =>
    (xmssAtR d L (lx * addressOfIndex (4 * slotIn tx.1 tx.2 j)),
      (xmssSigR T d L (frR d (fn_idx% main_loop2) (x :: la) [])).toSignature) ::
      rawXmssR T d L tx la lx n (x * gen) (j + 1)

/-- The raw leanSPHINCS signatures of the marks `m + j, …`, `n` of them: each the claim of the
slot holding its mark (`ts`), with the signature `verify_sig_lean_sphincs` checks at the slot's
address (`g^(4s)` computed once). -/
def rawSphincsR (T : CellTabs) (d : Dict) (L : MemoryImage κ)
    (ts : Array ℕ × Array ℕ) (ls bb : E) (m : ℕ) :
    ℕ → ℕ → List (LeanSphincsClaim × Sphincs.Signature)
  | 0, _ => []
  | n + 1, j =>
    let s := slotIn ts.1 ts.2 (m + j)
    let p := addressOfIndex (4 * s)
    (sphincsAtR d L (ls.limb 0 * p),
      Sphincs.SignatureFields.toSignature
        (sphincsSigR T d L (frR d (fn_idx% verify_sig_lean_sphincs) [ls * ofK p, bb] []))) ::
      rawSphincsR T d L ts ls bb m n (j + 1)

/-- The direct DA check's claim and matrix, if `n_direct_da = g` (`decWit`'s). -/
def daOptR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ) :
    Option (DaClaim × LeanVM.Da.MatrixWitness) :=
  if gLogR d dl₀ (mw T d L (val% «main» "meta[7]")) = 1 then
    some (⟨Main.digestOfCells (mw T d L (val% «main» "root_0")) (mw T d L (val% «main» "root_1")),
        mw T d L (val% «main» "z")⟩,
      dvWitR T d L dl₀ (frR d (fn_idx% da_verify) [mw T d L (val% «main» "byte_bits")]
        [mw T d L (val% «main» "root_0"), mw T d L (val% «main» "root_1"),
          mw T d L (val% «main» "z")]))
  else none

/-- The sumcheck's rounds, off the words from `bc_sumcheck_msgs` on (`aggRounds`). -/
def aggRoundsR (ws : Array E) : List (E × E) :=
  (List.range 23).map fun k ↦ (ws.getD (1 + 2 * k) 0, ws.getD (2 + 2 * k) 0)

/-- **The batching's hints, off `aggregate_claims`' frame `fo`** (`aggHints`). -/
def aggHintsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) : BatchingHints :=
  let ws := (wordsFromR d L ((fwR d L fo (siteAt T.aggWords 0)).limb 0) 47).toArray
  ⟨ws.getD 0 0, aggRoundsR ws, fwR d L fo (siteAt T.aggWords 1)⟩

theorem aggHintsR_eq (d : Dict) (L : MemoryImage κ) (args : List E) :
    aggHintsR cellTabs d L (frR d (fn_idx% aggregate_claims) args []) =
      aggHints (rdR d L) (framesR d L (fn_idx% aggregate_claims) args []) := by
  obtain ⟨h0, h1⟩ := aggWords_at
  have hw : ∀ k < 47, ((wordsFromR d L
      ((fwR d L (frR d (fn_idx% aggregate_claims) args []) (siteAt cellTabs.aggWords 0)).limb 0)
        47).toArray).getD k 0 =
      Digest.memAt (rdR d L) (framesR d L (fn_idx% aggregate_claims) args []
        (.n (val% «aggregate_claims» "bc_msgs"))) k := fun k hk ↦ by
    rw [wordsFromR_eq, wordsFrom_eq, getD_toArray_map_range _ _ hk, h0,
      ← framesR_canon d L canon_aggregate_claims]
    rfl
  unfold aggHintsR aggHints aggRounds aggRoundsR
  dsimp only
  rw [hw 0 (by omega), h1, ← framesR_canon d L canon_aggregate_claims, BatchingHints.mk.injEq]
  refine ⟨rfl, List.map_congr_left fun k hk ↦ ?_, rfl⟩
  have := List.mem_range.1 hk
  rw [hw _ (by omega), hw _ (by omega)]

end

end LeanVM.Guest.DecodeR
