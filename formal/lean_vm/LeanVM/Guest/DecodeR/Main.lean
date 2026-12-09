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

/-!
# leanXMSS's check, off the sites and the rows

`xmssCheckR T d L pcs fo` reads the raw leanXMSS check `main_loop2`'s iteration makes off its frame
`fo`, the dictionary `d` an argument: the words of its owner table (`Fast.xmssTabs`, the site
`xmssFrame`), the claim's cells among them, the windows' and groups' exponents off the lane table
(`logGTList`), then each hinted value's digest off the rows index (`rowDigR`) at its instruction's
`pc` in its arm (the positions as `pc`s, `pcsK`) and the frame's pointer, eagerly, so no closure
holds the dictionary.
**`xmssCheckR_eq`**: it is `Fast.xCsA` and `Fast.xmssSigOfA` of the frame map's frame at the
hinted values `Fast.xvN` reads off the rows.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Fast LeanVM.Guest.Sites
open LeanVM.Ram LeanVM.Guest.B1.Sig LeanVM.Guest.Located

@[expose] public section

variable {κ : ℕ}

/-- Chains `i, i + 1, …`, `n` of them: each one's row digest at its group's arm (`arms`), the
positions as `pc`s (`pcsK`). -/
def xChainsR (d : Dict) (pcs : Array K) (arms : Array ℕ) (fp : K) : ℕ → ℕ → List (BitVec (8 * 18))
  | 0, _ => []
  | n + 1, i =>
    rowDigR d (pcs.getD (xPcIdx (.chain i) (arms.getD (i / 4) 0)) 1) fp ::
      xChainsR d pcs arms fp n (i + 1)

/-- Nodes `z, z + 1, …`, `n` of them: each one's row digest at its window's arm (`wins`). -/
def xSibsR (d : Dict) (pcs : Array K) (wins : Array ℕ) (fp : K) : ℕ → ℕ → List (BitVec (8 * 18))
  | 0, _ => []
  | n + 1, z =>
    rowDigR d (pcs.getD (xPcIdx (.sib z) (wins.getD (z / 8) 0)) 1) fp ::
      xSibsR d pcs wins fp n (z + 1)

theorem xChainsR_eq (d : Dict) (pcs : Array K) (arms : Array ℕ) (fp : K) : ∀ n i,
    xChainsR d pcs arms fp n i = (List.range' i n).map fun i ↦
      rowDigR d (pcs.getD (xPcIdx (.chain i) (arms.getD (i / 4) 0)) 1) fp
  | 0, _ => rfl
  | n + 1, i => by rw [xChainsR, xChainsR_eq d pcs arms fp n (i + 1), List.range'_succ, List.map_cons]

theorem xSibsR_eq (d : Dict) (pcs : Array K) (wins : Array ℕ) (fp : K) : ∀ n z,
    xSibsR d pcs wins fp n z = (List.range' z n).map fun z ↦
      rowDigR d (pcs.getD (xPcIdx (.sib z) (wins.getD (z / 8) 0)) 1) fp
  | 0, _ => rfl
  | n + 1, z => by rw [xSibsR, xSibsR_eq d pcs wins fp n (z + 1), List.range'_succ, List.map_cons]

/-- **A raw leanXMSS check, off `main_loop2`'s frame `fo`** (`Fast.xCsA`, `Fast.xmssSigOfA`): the
claim's cells and the signature, its hinted values the row digests at the frame's pointer. -/
def xmssCheckR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (pcs : Array K) (fo : Option K) :
    List E × LeanXmss.SignatureFields :=
  let ws := (fwList d L fo (siteList T.xmssFrame xmssWordsList.length)).toArray
  let fp := fo.getD 0
  let wins := (logGTList d 256 ((List.range 4).map fun w ↦ ws.getD (8 + w) 0)).toArray
  let arms := (logGTList d 256 ((List.range 18).map fun g ↦ ws.getD (12 + g) 0)).toArray
  let chains := (xChainsR d pcs arms fp 72 0).toArray
  let sibs := (xSibsR d pcs wins fp 32 0).toArray
  ((List.range 8).map (ws.getD · 0),
    ⟨⟨(wins.getD 0 0 + 2 ^ 8 * wins.getD 1 0 + 2 ^ 16 * wins.getD 2 0 + 2 ^ 24 * wins.getD 3 0) %
        LeanXmss.lifetime, Nat.mod_lt _ (by decide)⟩,
      rowDigR d (pcs.getD 0 1) fp,
      fun i ↦ if byteDigit (arms.getD (i.val / 4) 0) (i.val % 4) = 3 then
          windowDigR (i.val % 8) (ws.getD (30 + xEndCell i.val) 0)
            (ws.getD (30 + (xEndCell i.val + 1)) 0)
        else chains.getD i.val 0,
      fun z ↦ sibs.getD z.val 0⟩)

/-! ## The reader is the frame map's -/

theorem xSigFields_congr {a a' : LeanXmss.LeafIndex} {b b' : HashSig.Randomizer}
    {c c' : LeanXmss.ChainIndex → HashSig.Digest} {e e' : Fin LeanXmss.logLifetime → HashSig.Digest}
    (ha : a = a') (hb : b = b') (hc : c = c') (he : e = e') :
    LeanXmss.SignatureFields.mk a b c e = ⟨a', b', c', e'⟩ := by
  subst ha hb hc he
  rfl

/-- **Off the frame map's frame, the check is `Fast.xCsA` and `Fast.xmssSigOfA`** at the hinted
values `Fast.xvN` reads off the rows `R` at the positions `pcs`, the lane table holding the first
`256` powers (`Lanes256`) and the rows index the rows' (`hR`). -/
theorem xmssCheckR_eq {d : Dict} (hl : Lanes256 d) {R : KeccakRows}
    (hR : ∀ pc fp, rowValR d pc fp = rowVal R pc fp) (L : MemoryImage κ) (pcs : Array ℕ)
    (args : List E) :
    xmssCheckR cellTabs d L (pcsK pcs) (frR d (fn_idx% main_loop2) args []) =
      (xCsA xmssTabs (framesR d L (fn_idx% main_loop2) args []),
        xmssSigOfA xmssTabs (framesR d L (fn_idx% main_loop2) args [])
          (xvN pcs R (fun j a r ↦ (emGet d (callKey (canonIndex j) a r)).getD 0) (framesR d L)
            args)) := by
  have hg : (logGTR d · 256) = (logGTWith gLanes · 256) :=
    funext (hl.logGTR_eq le_rfl)
  have hlen : xmssWordsList.length = 111 := rfl
  generalize hσ' : framesR d L (fn_idx% main_loop2) args [] = σ
  generalize hfo : frR d (fn_idx% main_loop2) args [] = fo
  have hσ : ∀ v, σ (.n v) = fwR d L fo (cellOf (fn_idx% main_loop2) v) := fun v ↦ by
    rw [← hσ', ← hfo, framesR_n, canon_xmss]
  have hfp : (emGet d (callKey (canonIndex (fn_idx% main_loop2)) args [])).getD 0 = fo.getD 0 := by
    rw [← hfo]
    rfl
  have hws : ∀ j < 111, ((fwList d L fo (siteList cellTabs.xmssFrame xmssWordsList.length)).toArray).getD
      j 0 = xWordA xmssTabs σ j := fun j hj ↦ by
    rw [xmssFrame_list, fwList_map, getD_toArray_map_range _ _ (hlen ▸ hj), ← hσ]
    unfold xWordA
    rw [show xmssTabs.words = xmssWordsList.toArray from rfl, List.getD_toArray]
  have hwin : ∀ w < 4, ((logGTList d 256 ((List.range 4).map fun w ↦
      ((fwList d L fo (siteList cellTabs.xmssFrame xmssWordsList.length)).toArray).getD (8 + w) 0)).toArray).getD
        w 0 = xWinA xmssTabs σ w := fun w hw ↦ by
    rw [logGTList_eq, List.map_map, hg, getD_toArray_map_range _ _ hw, Function.comp_apply,
      hws _ (by omega)]
    rfl
  have harm : ∀ g < 18, ((logGTList d 256 ((List.range 18).map fun g ↦
      ((fwList d L fo (siteList cellTabs.xmssFrame xmssWordsList.length)).toArray).getD (12 + g) 0)).toArray).getD
        g 0 = xArmA xmssTabs σ g := fun g hg' ↦ by
    rw [logGTList_eq, List.map_map, hg, getD_toArray_map_range _ _ hg', Function.comp_apply,
      hws _ (by omega)]
    rfl
  unfold xmssCheckR
  dsimp only
  rw [Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · unfold xCsA
    exact List.map_congr_left fun j hj ↦ hws j (by have := List.mem_range.1 hj; omega)
  · unfold xmssSigOfA xvN xValsA
    simp only [hfp, hσ', xSlotArmA]
    refine xSigFields_congr ?_ ?_ (funext fun i ↦ ?_) (funext fun z ↦ ?_)
    · simp only [xIdxA, hwin 0 (by omega), hwin 1 (by omega), hwin 2 (by omega),
        hwin 3 (by omega)]
    · rw [← rowDigR_eq, hR, getD_pcsK]
      rfl
    · have hi : i.val < 72 := i.isLt
      unfold xDigitA xEndA
      rw [apply_ite (HashSig.ofLittleEndianBytes 18), harm _ (by omega), xChainsR_eq,
        ← List.range_eq_range', getD_toArray_map_range _ _ hi, harm _ (by omega), ← rowDigR_eq, hR,
        getD_pcsK, ← windowDigR_eq _ (Nat.mod_lt _ (by decide)), hws _ (by unfold xEndCell; omega),
        hws _ (by unfold xEndCell; omega)]
      rfl
    · have hz : z.val < 32 := z.isLt
      rw [xSibsR_eq, ← List.range_eq_range', getD_toArray_map_range _ _ hz, hwin _ (by omega),
        ← rowDigR_eq, hR, getD_pcsK]
      rfl

end

end LeanVM.Guest.DecodeR

/-!
# `main`'s readers, off the sites

`main`'s frame is at `fp = 1`; its words are read at its cells (the site `mainRow`): `mw T d L k`
is `End.mainValWith`'s value `k` (`mw_eq`). Off them and the memory, the dictionary `d` an
argument:

* `decIvR`, `decStmtR`: the IV and the statement (`B1.Main.decIv`, `decStmt`), a table's
  claims read slot by slot (`claimRunR`, a claim two cells);
* the coverage table's marks read once (`marksR`), each region's sorted (`regionR`,
  `Fast.coverTable`): a child's statement (`kidStmtR`, `B1.Main.kidStmt`);
* the raw checks (`rawXmssR`, `rawSphincsR`: each iteration's cells and signature), the direct DA
  check (`daOptR`), the batching's hints (`aggHintsR`).

The specification reads the memory through the reader of the dictionary's memory and the rows `R`
(`End.rowsReader (rdR d L) R`, the one `decodeR` reads).
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Fast LeanVM.Guest.Sites
open LeanVM.Ram LeanVM.Guest.B1 LeanVM.Guest.B1.Main LeanVM.Protocol.Verifier LeanVM.Guest.Located
open LeanVM.Node LeanVM.Protocol

@[expose] public section

variable {κ : ℕ} {R : KeccakRows}

/-! ## `main`'s words -/

/-- `main`'s word `k`, its frame at `fp = 1`. -/
def mw (T : CellTabs) (d : Dict) (L : MemoryImage κ) (k : ℕ) : E :=
  fwR d L (some 1) (siteAt T.main k)

theorem mw_eq (d : Dict) (L : MemoryImage κ) (R : KeccakRows) (k : ℕ) :
    mw cellTabs d L k = End.mainValWith (End.rowsReader (rdR d L) R) (.n k) := by
  rw [mw, main_at]
  rfl

/-- `main`'s words `ks`. -/
def mwList (T : CellTabs) (d : Dict) (L : MemoryImage κ) (ks : List ℕ) : List E :=
  fwList d L (some 1) (ks.map (siteAt T.main))

theorem mwList_eq (d : Dict) (L : MemoryImage κ) (R : KeccakRows) (ks : List ℕ) :
    mwList cellTabs d L ks = ks.map fun k ↦ End.mainValWith (End.rowsReader (rdR d L) R) (.n k) := by
  rw [mwList, fwList_map]
  exact List.map_congr_left fun k _ ↦ mw_eq d L R k

/-! ## The memory's cells -/

theorem limb0_mul_gen_pow (p : E) (n : ℕ) : (p * gen ^ n).limb 0 = p.limb 0 * addressOfIndex n := by
  rw [mul_gen_pow_eq, LeanVM.Guest.Value.ofLimbs_limb0]

theorem readCells_eq (d : Dict) (L : MemoryImage κ) (R : KeccakRows) (p : E) (n : ℕ) :
    readCells (End.rowsReader (rdR d L) R) p n = wordsFromR d L (p.limb 0) n := by
  rw [wordsFromR_eq d L R, wordsFrom_eq]
  rfl

theorem cellAt_eq (d : Dict) (L : MemoryImage κ) (R : KeccakRows) (p : E) (k : ℕ) :
    cellAt (End.rowsReader (rdR d L) R) p k = wordR d L (p.limb 0 * addressOfIndex k) := rfl

/-- The claim of slot `s` of the table at `a` (`claimAt`): the digest of its two cells. -/
def claimAtR (d : Dict) (L : MemoryImage κ) (a : K) (s : ℕ) : Claim :=
  Main.digestOfCells (wordR d L (a * addressOfIndex (2 * s))) (wordR d L (a * addressOfIndex (2 * s + 1)))

theorem claimAt_eq (d : Dict) (L : MemoryImage κ) (R : KeccakRows) (p : E) (s : ℕ) :
    claimAt (End.rowsReader (rdR d L) R) p s = claimAtR d L (p.limb 0) s := rfl

/-- The claims of `n` consecutive slots from the cell at `x`, a slot two cells. -/
def claimRunR (d : Dict) (L : MemoryImage κ) : K → ℕ → List Claim
  | _, 0 => []
  | x, n + 1 => Main.digestOfCells (wordR d L x) (wordR d L (x * Parameters.g)) ::
    claimRunR d L (x * Parameters.g * Parameters.g) n

/-- The claims of the slots `ss` of the table at `a`. -/
def claimsR (d : Dict) (L : MemoryImage κ) (a : K) : List ℕ → List Claim
  | [] => []
  | s :: ss => claimAtR d L a s :: claimsR d L a ss

theorem claimRunR_eq (d : Dict) (L : MemoryImage κ) (a : K) : ∀ n s,
    claimRunR d L (a * addressOfIndex (2 * s)) n = (List.range' s n).map (claimAtR d L a)
  | 0, _ => rfl
  | n + 1, s => by
    have h1 : a * addressOfIndex (2 * s) * Parameters.g = a * addressOfIndex (2 * s + 1) := by
      rw [mul_assoc]
      exact congrArg (a * ·) (pow_succ _ _).symm
    have h2 : a * addressOfIndex (2 * s) * Parameters.g * Parameters.g =
        a * addressOfIndex (2 * (s + 1)) := by
      rw [h1, mul_assoc, show 2 * (s + 1) = 2 * s + 1 + 1 by omega]
      exact congrArg (a * ·) (pow_succ _ _).symm
    rw [claimRunR, h2, claimRunR_eq d L a n (s + 1), List.range'_succ, List.map_cons, h1]
    rfl

theorem claimRunR_range (d : Dict) (L : MemoryImage κ) (R : KeccakRows) (p : E) (n : ℕ) :
    claimRunR d L (p.limb 0) n = (List.range n).map (claimAt (End.rowsReader (rdR d L) R) p) := by
  have h := claimRunR_eq d L (p.limb 0) n 0
  rw [show p.limb 0 * addressOfIndex (2 * 0) = p.limb 0 from by
    show p.limb 0 * Parameters.g ^ (2 * 0) = _
    rw [Nat.mul_zero, pow_zero, mul_one], ← List.range_eq_range'] at h
  rw [h]
  rfl

theorem claimsR_eq (d : Dict) (L : MemoryImage κ) (R : KeccakRows) (p : E) :
    ∀ ss, claimsR d L (p.limb 0) ss = ss.map (claimAt (End.rowsReader (rdR d L) R) p)
  | [] => rfl
  | s :: ss => by rw [claimsR, claimsR_eq d L R p ss, List.map_cons, claimAt_eq]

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
  ⟨⟨claimRunR d L ((mw T d L (val% «main» "lx_table")).limb 0)
      (gLogR d dl₀ (mw T d L (val% «main» "meta[0]"))),
    claimRunR d L ((mw T d L (val% «main» "lean_sphincs_table")).limb 0)
      (gLogR d dl₀ (mw T d L (val% «main» "meta[3]"))),
    daDigestR d L (mw T d L (val% «main» "da_digests"))
      (gLogR d dl₀ (mw T d L (val% «main» "da_pick")))⟩,
   deferOfCells (wordsFromR d L ((mw T d L (val% «main» "defer_stmt")).limb 0) 24)⟩

theorem decIvR_eq (d : Dict) (L : MemoryImage κ) :
    decIvR cellTabs d L = decIv (End.mainValWith (End.rowsReader (rdR d L) R)) := by
  rw [decIvR, decIv, mw_eq (R := R), mw_eq (R := R)]

theorem decStmtR_eq {d : Dict} {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec (dlR d dl₀))
    (L : MemoryImage κ) :
    decStmtR cellTabs d L dl₀ = decStmt (End.mainValWith (End.rowsReader (rdR d L) R)) (End.rowsReader (rdR d L) R) := by
  simp only [decStmtR, decStmt, mw_eq d L R, gLogR_eq hdl, claimRunR_range d L R,
    readCells_eq d L R]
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
    (marksR cellTabs d L dl₀ n).getD s 0 = markOf (End.rowsReader (rdR d L) R) (End.mainValWith (End.rowsReader (rdR d L) R)) s := by
  rw [marksR, gLogList_eq, wordsFromR_eq, wordsFrom_eq, List.map_map,
    getD_toArray_map_range _ _ hs, Function.comp_apply, gLogR_eq hdl, mw_eq (R := R)]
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
  ⟨⟨claimsR d L ((mw T d L (val% «main» "lx_table")).limb 0) (kidSlotsIn tx.1 tx.2 a b),
    claimsR d L ((mw T d L (val% «main» "lean_sphincs_table")).limb 0)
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
    ∀ s < lxSlots (End.mainValWith (End.rowsReader (rdR d L) R)),
      (marksR cellTabs d L dl₀ (lxSlots (End.mainValWith (End.rowsReader (rdR d L) R)) +
        lsSlots (End.mainValWith (End.rowsReader (rdR d L) R)))).getD (0 + s) 0 =
      markOf (End.rowsReader (rdR d L) R) (End.mainValWith (End.rowsReader (rdR d L) R)) (0 + s) :=
  fun _ hs ↦ marksR_getD hdl L (by omega)

theorem regionsR_snd :
    ∀ s < lsSlots (End.mainValWith (End.rowsReader (rdR d L) R)),
      (marksR cellTabs d L dl₀ (lxSlots (End.mainValWith (End.rowsReader (rdR d L) R)) +
        lsSlots (End.mainValWith (End.rowsReader (rdR d L) R)))).getD (lxSlots (End.mainValWith (End.rowsReader (rdR d L) R)) + s) 0 =
      markOf (End.rowsReader (rdR d L) R) (End.mainValWith (End.rowsReader (rdR d L) R)) (lxSlots (End.mainValWith (End.rowsReader (rdR d L) R)) + s) :=
  fun _ hs ↦ marksR_getD hdl L (by omega)

theorem regionsR_eq : regionsR cellTabs d L dl₀ =
    (regionR (marksR cellTabs d L dl₀ (lxSlots (End.mainValWith (End.rowsReader (rdR d L) R)) +
        lsSlots (End.mainValWith (End.rowsReader (rdR d L) R)))) 0 (lxSlots (End.mainValWith (End.rowsReader (rdR d L) R))),
      regionR (marksR cellTabs d L dl₀ (lxSlots (End.mainValWith (End.rowsReader (rdR d L) R)) +
        lsSlots (End.mainValWith (End.rowsReader (rdR d L) R)))) (lxSlots (End.mainValWith (End.rowsReader (rdR d L) R)))
        (lsSlots (End.mainValWith (End.rowsReader (rdR d L) R)))) := by
  simp only [regionsR, mw_eq (R := R), gLogR_eq hdl]
  rfl

/-- **Off the regions' tables, child `c`'s statement is `kidStmt`'s.** -/
theorem kidStmtR_eq (c : ℕ) :
    kidStmtR cellTabs d L dl₀ (regionsR cellTabs d L dl₀).1 (regionsR cellTabs d L dl₀).2 c =
      kidStmt (End.rowsReader (rdR d L) R) (End.mainValWith (End.rowsReader (rdR d L) R)) c := by
  rw [regionsR_eq hdl L]
  simp only [kidStmtR, kidStmt, kidSlotsIn_regionR (regionsR_fst hdl L),
    kidSlotsIn_regionR (regionsR_snd hdl L), countIn_regionR (regionsR_fst hdl L), mw_eq (R := R),
    gLogR_eq hdl, claimsR_eq d L R, readCells_eq d L R, limb0_mul_gen_pow]
  rfl

end Kids

/-! ## The raw signatures, the direct DA check, the hints -/

/-- `main_loop2`'s arguments after its counter (`l2Args`). -/
def l2ArgsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) : List E :=
  mwList T d L [val% «main» "meta[2]", val% «main» "lx_slots_g", val% «main» "cover",
    val% «main» "lx_table"]

/-- `main_loop3`'s arguments after its counter (`l3Args`). -/
def l3ArgsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) : List E :=
  mwList T d L [val% «main» "meta[5]", val% «main» "lean_sphincs_slots_g", val% «main» "sp_cover",
    val% «main» "meta[2]", val% «main» "lean_sphincs_table", val% «main» "byte_bits"]

/-- The raw leanXMSS checks of `main_loop2`'s iterations from `x`, `n` of them, each `gen` the
last's: each one's cells and signature (`xmssCheckR`). -/
def rawXmssR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (pcs : Array K) (la : List E) :
    ℕ → E → List (List E × LeanXmss.SignatureFields)
  | 0, _ => []
  | n + 1, x => xmssCheckR T d L pcs (frR d (fn_idx% main_loop2) (x :: la) []) ::
    rawXmssR T d L pcs la n (x * gen)

/-- The raw leanSPHINCS checks of `main_loop3`'s iterations from `x`, `n` of them (`sphincsCheckR`). -/
def rawSphincsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (pcs : Array K) (la : List E) :
    ℕ → E → List (List E × Sphincs.SignatureFields)
  | 0, _ => []
  | n + 1, x => sphincsCheckR T d L pcs (frR d (fn_idx% main_loop3) (x :: la) []) ::
    rawSphincsR T d L pcs la n (x * gen)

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
      aggHints (End.rowsReader (rdR d L) R) (framesR d L (fn_idx% aggregate_claims) args []) := by
  obtain ⟨h0, h1⟩ := aggWords_at
  have hw : ∀ k < 47, ((wordsFromR d L
      ((fwR d L (frR d (fn_idx% aggregate_claims) args []) (siteAt cellTabs.aggWords 0)).limb 0)
        47).toArray).getD k 0 =
      Digest.memAt (End.rowsReader (rdR d L) R) (framesR d L (fn_idx% aggregate_claims) args []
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
