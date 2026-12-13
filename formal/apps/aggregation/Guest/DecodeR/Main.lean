module

public import Guest.DecodeR.Sphincs
public import Guest.DecodeR.Da
public import Guest.Fast.Search
import Guest.ValRef
import Guest.Data.ValNames.main
import Guest.Data.ValNames.aggregate_claims
import Guest.Fast.DiscreteLog
public import Guest.DecodeR.Cells
import Iop.ToMathlib.List

/-!
# leanXMSS's check, off the sites

`xmssCheckR T d L fo` reads the raw leanXMSS check `main_loop2`'s iteration makes off its frame
`fo`, the dictionary `d` an argument: each word of its owner table at its cell (`xwR`, the site
`xmssFrame`), the claim's cells among them, the windows' and groups' exponents off the lane table
(`logGTR`), then each chain's and sibling's digest (`windowDigR`), eagerly, so no closure holds the
dictionary. **`xmssCheckR_eq`**: it is `Fast.xCsA` and `Fast.xmssSigOfA` of the frame map's frame.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Fast LeanVM.Guest.Sites
open LeanVM.Ram Cost.Ram LeanVM.Guest.Functions.Sig LeanVM.Guest.Located LeanVM.Guest.Ref

@[expose] public section

variable {κ : ℕ}

/-- The word of entry `j` of leanXMSS's owner table, off `main_loop2`'s frame `fo` (`Fast.xWordA`). -/
def xwR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (j : ℕ) : E :=
  fwR d L fo (siteAt T.xmssFrame j)

/-- The word of a grid's name (`Fast.xNameA`). -/
def xnR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (x : XName) : E :=
  match xNameIdx x with
  | some j => xwR T d L fo j
  | none => 0

/-- Grid cell `k`'s word (`xGrid`), its term evaluated at the grid's names: no term built. -/
def xGridR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (k : ℕ) : E :=
  if k = 0 then word 0 1 * xnR T d L fo (.edge 0)
  else if k = 81 then xnR T d L fo (.edge 1) + word 0 1
  else if k = 82 then word 0 (2 ^ 63)
  else xnR T d L fo (.st k)

theorem xGridR_eq (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (k : ℕ) :
    xGridR T d L fo k = (xGrid k).eval (xnR T d L fo) := by
  unfold xGridR xGrid
  split_ifs <;> rfl

/-- Chain `i`'s digest at its group's arm `a` (`Fast.xChainValueA`). -/
def xChainR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (a i : ℕ) :
    BitVec (8 * 18) :=
  if byteDigit a (i % 4) = 3 then
    windowDigR ((4 + i) % 8) (xGridR T d L fo ((8 + 18 * i) / 16))
      (xGridR T d L fo ((8 + 18 * i) / 16 + 1))
  else windowDigR 0 (xwR T d L fo (xCvIdx i a 0)) (xwR T d L fo (xCvIdx i a 1))

/-- Chains `i, i + 1, …`, `n` of them, each at its group's arm (`arms`). -/
def xChainsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (arms : Array ℕ) :
    ℕ → ℕ → List (BitVec (8 * 18))
  | 0, _ => []
  | n + 1, i => xChainR T d L fo (arms.getD (i / 4) 0) i :: xChainsR T d L fo arms n (i + 1)

/-- Siblings `z, z + 1, …`, `n` of them. -/
def xSibsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    ℕ → ℕ → List (BitVec (8 * 18))
  | 0, _ => []
  | n + 1, z =>
    windowDigR 0 (xwR T d L fo (115 + 2 * z)) (xwR T d L fo (115 + (2 * z + 1))) ::
      xSibsR T d L fo n (z + 1)

theorem xChainsR_eq (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (arms : Array ℕ) :
    ∀ n i, xChainsR T d L fo arms n i = (List.range' i n).map fun i ↦
      xChainR T d L fo (arms.getD (i / 4) 0) i
  | 0, _ => rfl
  | n + 1, i => by
    rw [xChainsR, xChainsR_eq T d L fo arms n (i + 1), List.range'_succ, List.map_cons]

theorem xSibsR_eq (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) : ∀ n z,
    xSibsR T d L fo n z = (List.range' z n).map fun z ↦
      windowDigR 0 (xwR T d L fo (115 + 2 * z)) (xwR T d L fo (115 + (2 * z + 1)))
  | 0, _ => rfl
  | n + 1, z => by rw [xSibsR, xSibsR_eq T d L fo n (z + 1), List.range'_succ, List.map_cons]

/-- **A raw leanXMSS check, off `main_loop2`'s frame `fo`** (`Fast.xCsA`, `Fast.xmssSigOfA`): the
claim's cells, the third `c 2 + c 15`, and the signature. -/
def xmssCheckR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    List E × LeanXmss.SignatureFields :=
  let wins := (logGTList d 256 (siteWordsR d L fo T.xmssFrame 4 8)).toArray
  let arms := (logGTList d 256 (siteWordsR d L fo T.xmssFrame 18 12)).toArray
  let chains := (xChainsR T d L fo arms 72 0).toArray
  let sibs := (xSibsR T d L fo 32 0).toArray
  (addThird (siteWordsR d L fo T.xmssFrame 8 0) (xwR T d L fo xC15Idx),
    ⟨⟨(wins.getD 0 0 + 2 ^ 8 * wins.getD 1 0 + 2 ^ 16 * wins.getD 2 0 + 2 ^ 24 * wins.getD 3 0) %
        LeanXmss.lifetime, Nat.mod_lt _ (by decide)⟩,
      HashSig.ofLittleEndianBytes 18 ((xwR T d L fo 112).toBytes ++
        [(logGTR d (xwR T d L fo 113) 256).toUInt8, (logGTR d (xwR T d L fo 114) 256).toUInt8]),
      fun i ↦ chains.getD i.val 0,
      fun z ↦ sibs.getD z.val 0⟩)

/-! ## The reader is the frame map's -/

/-- **Off the frame map's frame, the check is `Fast.xCsA` and `Fast.xmssSigOfA`**, the lane table
holding the first `256` powers (`Lanes256`). -/
theorem xmssCheckR_eq {d : Dict} (hl : Lanes256 d) (L : MemoryImage κ) (args : List E) :
    xmssCheckR cellTabs d L (frR d (fn_idx% main_loop2) args []) =
      (xCsA xmssTabs (framesR d L (fn_idx% main_loop2) args []),
        xmssSigOfA xmssTabs (framesR d L (fn_idx% main_loop2) args [])) := by
  have hg : (logGTR d · 256) = (logGTWith gLanes · 256) :=
    funext (hl.logGTR_eq le_rfl)
  generalize hσ' : framesR d L (fn_idx% main_loop2) args [] = σ
  generalize hfo : frR d (fn_idx% main_loop2) args [] = fo
  have hσ : ∀ v, σ (.n v) = fwR d L fo (cellOf (fn_idx% main_loop2) v) := fun v ↦ by
    rw [← hσ', ← hfo, framesR_n, canon_xmss]
  have hw : ∀ j < xWordsSize, xwR cellTabs d L fo j = xWordA xmssTabs σ j := fun j hj ↦ by
    rw [xwR, xmssFrame_at hj, ← hσ]
    unfold xWordA
    rw [show xmssTabs.words = xmssWordsList.toArray from rfl, List.getD_toArray]
  have hlg : ∀ j < xWordsSize, logGTR d (xwR cellTabs d L fo j) 256 =
      logGTWith xmssTabs.lanes (xWordA xmssTabs σ j) 256 := fun j hj ↦ by
    rw [hw j hj, hl.logGTR_eq le_rfl]
    rfl
  have hrun : ∀ n k, siteWordsR d L fo cellTabs.xmssFrame n k =
      (List.range n).map fun i ↦ xwR cellTabs d L fo (k + i) := fun n k ↦ by
    rw [siteWordsR_eq, List.range'_eq_map_range, List.map_map]
    rfl
  have hwin : ∀ w < 4, ((logGTList d 256 (siteWordsR d L fo cellTabs.xmssFrame 4 8)).toArray).getD
      w 0 = xWinA xmssTabs σ w := fun w hw' ↦ by
    rw [hrun, logGTList_eq, List.map_map, getD_toArray_map_range _ _ hw', Function.comp_apply,
      hlg _ (by unfold xWordsSize xCvIdx; omega)]
    rfl
  have harm : ∀ g < 18, ((logGTList d 256 (siteWordsR d L fo cellTabs.xmssFrame 18 12)).toArray).getD
      g 0 = xArmA xmssTabs σ g := fun g hg' ↦ by
    rw [hrun, logGTList_eq, List.map_map, getD_toArray_map_range _ _ hg', Function.comp_apply,
      hlg _ (by unfold xWordsSize xCvIdx; omega)]
    rfl
  unfold xmssCheckR
  dsimp only
  rw [Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [siteWordsR_eq, ← List.range_eq_range', addThird_map_range]
    unfold xCsA
    refine List.map_congr_left fun j hj ↦ ?_
    have hj := List.mem_range.1 hj
    split
    · exact congrArg₂ (· + ·) (hw 2 (by decide)) (hw xC15Idx (by decide))
    · exact hw j (by unfold xWordsSize xCvIdx; omega)
  · unfold xmssSigOfA
    refine xSigFields_congr ?_ ?_ (funext fun i ↦ ?_) (funext fun z ↦ ?_)
    · simp only [xIdxA, hwin 0 (by omega), hwin 1 (by omega), hwin 2 (by omega),
        hwin 3 (by omega)]
    · unfold xRandBytesA
      rw [hw 112 (by decide), hlg 113 (by decide), hlg 114 (by decide)]
    · have hi : i.val < 72 := i.isLt
      have ha : xArmA xmssTabs σ (i.val / 4) < 256 := by
        unfold xArmA; exact logGTWith_lt _ _ (by decide)
      rw [xChainsR_eq, ← List.range_eq_range', getD_toArray_map_range _ _ hi, harm _ (by omega)]
      unfold xChainR xChainValueA xDigitA
      split
      · have hxn : xnR cellTabs d L fo = xNameA xmssTabs σ := by
          funext x
          unfold xnR xNameA
          cases hj : xNameIdx x with
          | none => rfl
          | some j => exact hw j (xNameIdx_spec hj).1
        rw [← windowDigR_eq _ (Nat.mod_lt _ (by decide)), xGridR_eq, xGridR_eq, hxn]
        rfl
      · rw [← windowDigR_eq 0 (by decide), hw _ (by unfold xWordsSize xCvIdx; omega),
          hw _ (by unfold xWordsSize xCvIdx; omega)]
        rfl
    · have hz : z.val < 32 := z.isLt
      rw [xSibsR_eq, ← List.range_eq_range', getD_toArray_map_range _ _ hz,
        ← windowDigR_eq 0 (by decide), hw _ (by unfold xWordsSize xCvIdx; omega),
        hw _ (by unfold xWordsSize xCvIdx; omega)]
      rfl

end

end LeanVM.Guest.DecodeR

/-!
# `main`'s readers, off the sites

`main`'s frame is at `fp = 1`; its words are read at its cells (the site `mainRow`): `mw T d L k`
is `End.mainValWith`'s value `k` (`mw_eq`). Off them and the memory, the dictionary `d` an
argument:

* `decIvR`, `decStmtR`: the IV and the statement (`Functions.Main.decIv`, `decStmt`), a table's
  claims read slot by slot (`claimRunR`, five cells a slot), each read as a key and a message
  (`LeanXmssClaim.ofClaim`, `LeanSphincsClaim.ofClaim`);
* the coverage table's marks read once (`marksR`), each region's sorted (`regionR`,
  `Fast.coverTable`): a child's statement (`kidStmtR`, `Functions.Main.kidStmt`);
* the raw checks (`rawXmssR`, `rawSphincsR`: each iteration's cells and signature), the direct DA
  check (`daOptR`), the batching's hints (`aggHintsR`).

The specification reads the memory through the reader of the dictionary's memory
(`(rdR d L)`, the one `decodeR` reads).
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Fast LeanVM.Guest.Sites
  Common.Parameters
open LeanVM.Ram LeanVM.Guest.Functions LeanVM.Guest.Functions.Main LeanVM.Protocol.Verifier
  LeanVM.Guest.Located Common.Parameters Cost.Ram
open LeanVM.Node LeanVM.Protocol Common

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
  rw [wordsFromR_eq d L, wordsFrom_eq]
  rfl

theorem cellAt_eq (d : Dict) (L : MemoryImage κ) (p : E) (k : ℕ) :
    cellAt (rdR d L) p k = wordR d L (p.limb 0 * addressOfIndex k) := rfl

/-- The claim of the five cells from the cell at `x`. -/
def claimFromR (d : Dict) (L : MemoryImage κ) (x : K) : Claim :=
  let x1 := x * Common.Parameters.g
  let x2 := x1 * Common.Parameters.g
  let x3 := x2 * Common.Parameters.g
  let x4 := x3 * Common.Parameters.g
  #v[wordR d L x, wordR d L x1, wordR d L x2, wordR d L x3, wordR d L x4]

theorem mul_addressOfIndex_g (a : K) (m : ℕ) :
    a * addressOfIndex m * Common.Parameters.g = a * addressOfIndex (m + 1) := by
  rw [mul_assoc]
  exact congrArg (a * ·) (pow_succ _ _).symm

theorem claimFromR_eq (d : Dict) (L : MemoryImage κ) (a : K) (m : ℕ) :
    claimFromR d L (a * addressOfIndex m) =
      Vector.ofFn fun i : Fin 5 ↦ wordR d L (a * addressOfIndex (m + i)) := by
  simp only [claimFromR, mul_addressOfIndex_g]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  rcases i with _ | _ | _ | _ | _ | i <;> first | omega | rfl

/-- The claim of slot `s` of the table at `a` (`claimAt`): its five cells. -/
def claimAtR (d : Dict) (L : MemoryImage κ) (a : K) (s : ℕ) : Claim :=
  claimFromR d L (a * addressOfIndex (5 * s))

theorem claimAt_eq (d : Dict) (L : MemoryImage κ) (p : E) (s : ℕ) :
    claimAt (rdR d L) p s = claimAtR d L (p.limb 0) s := by
  rw [claimAtR, claimFromR_eq]
  rfl

/-- The claims of `n` consecutive slots from the cell at `x`, a slot five cells. -/
def claimRunR (d : Dict) (L : MemoryImage κ) : K → ℕ → List Claim
  | _, 0 => []
  | x, n + 1 => claimFromR d L x ::
    claimRunR d L (x * Common.Parameters.g * Common.Parameters.g * Common.Parameters.g * Common.Parameters.g * Common.Parameters.g) n

/-- The claims of the slots `ss` of the table at `a`. -/
def claimsR (d : Dict) (L : MemoryImage κ) (a : K) : List ℕ → List Claim
  | [] => []
  | s :: ss => claimAtR d L a s :: claimsR d L a ss

theorem claimRunR_eq (d : Dict) (L : MemoryImage κ) (a : K) : ∀ n s,
    claimRunR d L (a * addressOfIndex (5 * s)) n = (List.range' s n).map (claimAtR d L a)
  | 0, _ => rfl
  | n + 1, s => by
    rw [claimRunR]
    simp only [mul_addressOfIndex_g]
    rw [show 5 * s + 1 + 1 + 1 + 1 + 1 = 5 * (s + 1) by omega, claimRunR_eq d L a n (s + 1),
      List.range'_succ, List.map_cons]
    rfl

theorem claimRunR_range (d : Dict) (L : MemoryImage κ) (p : E) (n : ℕ) :
    claimRunR d L (p.limb 0) n = (List.range n).map (claimAt (rdR d L) p) := by
  have h := claimRunR_eq d L (p.limb 0) n 0
  rw [show p.limb 0 * addressOfIndex (5 * 0) = p.limb 0 from by
    show p.limb 0 * Common.Parameters.g ^ (5 * 0) = _
    rw [Nat.mul_zero, pow_zero, mul_one], ← List.range_eq_range'] at h
  rw [h]
  exact List.map_congr_left fun s _ ↦ (claimAt_eq d L p s).symm

theorem claimsR_eq (d : Dict) (L : MemoryImage κ) (p : E) :
    ∀ ss, claimsR d L (p.limb 0) ss = ss.map (claimAt (rdR d L) p)
  | [] => rfl
  | s :: ss => by rw [claimsR, claimsR_eq d L p ss, List.map_cons, claimAt_eq]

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
  ⟨⟨(claimRunR d L ((mw T d L (val% «main» "lx_table")).limb 0)
      (gLogR d dl₀ (mw T d L (val% «main» "meta[0]")))).map LeanXmssClaim.ofClaim,
    (claimRunR d L ((mw T d L (val% «main» "lean_sphincs_table")).limb 0)
      (gLogR d dl₀ (mw T d L (val% «main» "meta[3]")))).map LeanSphincsClaim.ofClaim,
    daDigestR d L (mw T d L (val% «main» "da_digests"))
      (gLogR d dl₀ (mw T d L (val% «main» "da_pick")))⟩,
   deferOfCells (wordsFromR d L ((mw T d L (val% «main» "defer_stmt")).limb 0) 24)⟩

theorem decIvR_eq (d : Dict) (L : MemoryImage κ) :
    decIvR cellTabs d L = decIv (End.mainValWith (rdR d L)) := by
  rw [decIvR, decIv, mw_eq, mw_eq]

theorem decStmtR_eq {d : Dict} {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec (dlR d dl₀))
    (L : MemoryImage κ) :
    decStmtR cellTabs d L dl₀ = decStmt (End.mainValWith (rdR d L)) (rdR d L) := by
  simp only [decStmtR, decStmt, mw_eq d L, gLogR_eq hdl, claimRunR_range d L,
    readCells_eq d L, List.map_map]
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
  ⟨⟨(claimsR d L ((mw T d L (val% «main» "lx_table")).limb 0) (kidSlotsIn tx.1 tx.2 a b)).map
      LeanXmssClaim.ofClaim,
    (claimsR d L ((mw T d L (val% «main» "lean_sphincs_table")).limb 0)
      (kidSlotsIn ts.1 ts.2 (a + countIn tx.1 a b) b)).map LeanSphincsClaim.ofClaim,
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
    gLogR_eq hdl, claimsR_eq d L, readCells_eq d L, limb0_mul_gen_pow, List.map_map]
  rfl

end Kids

/-! ## The raw signatures, the direct DA check, the hints -/

/-- `main`'s window table (`tabsW`). -/
def tabsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) : E :=
  mw T d L (val% «main» "g_squares") * word 133823759239872512 0

/-- `main_loop2`'s arguments after its counter (`l2Args`). -/
def l2ArgsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) : List E :=
  mwList T d L [val% «main» "meta[2]", val% «main» "lx_slots_g", val% «main» "cover",
    val% «main» "lx_table"] ++ [tabsR T d L]

/-- `main_loop3`'s arguments after its counter (`l3Args`). -/
def l3ArgsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) : List E :=
  mwList T d L [val% «main» "meta[5]", val% «main» "lean_sphincs_slots_g", val% «main» "sp_cover",
    val% «main» "meta[2]", val% «main» "lean_sphincs_table"] ++ [tabsR T d L]

/-- The raw leanXMSS checks of `main_loop2`'s iterations from `x`, `n` of them, each `gen` the
last's: each one's cells and signature (`xmssCheckR`). -/
def rawXmssR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (la : List E) :
    ℕ → E → List (List E × LeanXmss.SignatureFields)
  | 0, _ => []
  | n + 1, x => xmssCheckR T d L (frR d (fn_idx% main_loop2) (x :: la) []) ::
    rawXmssR T d L la n (x * gen)

/-- The raw leanSPHINCS checks of `main_loop3`'s iterations from `x`, `n` of them (`sphincsCheckR`). -/
def rawSphincsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (la : List E) :
    ℕ → E → List (List E × Sphincs.Signature)
  | 0, _ => []
  | n + 1, x => sphincsCheckR T d L (frR d (fn_idx% main_loop3) (x :: la) []) ::
    rawSphincsR T d L la n (x * gen)

/-- The direct DA check's claim and matrix, if `n_direct_da = g` (`decWit`'s). -/
def daOptR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ) :
    Option (DaClaim × LeanVM.Da.MatrixWitness) :=
  if gLogR d dl₀ (mw T d L (val% «main» "meta[7]")) = 1 then
    some (⟨Main.digestOfCells (mw T d L (val% «main» "root_0")) (mw T d L (val% «main» "root_1")),
        mw T d L (val% «main» "z")⟩,
      dvWitR T d L dl₀ (frR d (fn_idx% da_verify) [tabsR T d L]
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
