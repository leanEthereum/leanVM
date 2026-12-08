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

`xmssSigR T d L fo` reads the leanXMSS signature `main_loop2`'s iteration checks off its frame
`fo`, the dictionary `d` an argument: its words (the windows', the randomizer's two cells, the
digit groups'; the windows' exponents off the lane table, `xmssLeafR`), each chain's start at the
arm its group's digit word names (`xmssStartsFrom`), each level's sibling (one cell at every arm
of its window, so read without the window's arm), at the sites' cells
(`Sites/Inventory.lean`). **`xmssSigR_eq`**: it is `Fast.xmssSigOfN` of the frame map's frame.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Fast LeanVM.Guest.Sites
open LeanVM.Ram LeanVM.Guest.B1.Sig HashSig

@[expose] public section

variable {κ : ℕ}

/-- The 18-byte value of two cells, as a digest. -/
def xmssDigestR (a b : E) : Digest := BitVec.ofNat HashSig.digestBits (valueOf a b).toNat

/-- The leaf index off the words `ws`: the five windows' arms, the top window's below `16`. -/
def xmssLeafR (d : Dict) (ws : Array E) : LeanXmss.LeafIndex :=
  ⟨(logGTR d (ws.getD 0 0) 256 % 2 ^ 7 + 2 ^ 7 * (logGTR d (ws.getD 1 0) 256 % 2 ^ 7 +
      2 ^ 7 * (logGTR d (ws.getD 2 0) 256 % 2 ^ 7 + 2 ^ 7 * (logGTR d (ws.getD 3 0) 256 % 2 ^ 7 +
        2 ^ 7 * logGTR d (ws.getD 4 0) 16)))) % LeanXmss.lifetime,
    Nat.mod_lt _ (by simp [LeanXmss.lifetime])⟩

/-- Chains `i, i + 1, …`' starts, `n` of them, off `main_loop2`'s frame `fo`: chain `i`'s two cells
at the arm its group's digit word (in the words `ws`) names. -/
def xmssStartsFrom (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (ws : Array E) :
    ℕ → ℕ → List Digest
  | _, 0 => []
  | i, n + 1 =>
    xmssDigestR (fwR d L fo (siteAt T.xmssStarts (64 * (2 * i) + logGTR d (ws.getD (7 + i / 3) 0) 64)))
        (fwR d L fo (siteAt T.xmssStarts (64 * (2 * i + 1) + logGTR d (ws.getD (7 + i / 3) 0) 64))) ::
      xmssStartsFrom T d L fo ws (i + 1) n

/-- Entry `k` of chains `i, …`' starts is chain `i + k`'s. -/
theorem xmssStartsFrom_getD (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K)
    (ws : Array E) : ∀ n i k, k < n → (xmssStartsFrom T d L fo ws i n).getD k 0 =
      xmssDigestR
        (fwR d L fo (siteAt T.xmssStarts (64 * (2 * (i + k)) + logGTR d (ws.getD (7 + (i + k) / 3) 0) 64)))
        (fwR d L fo (siteAt T.xmssStarts
          (64 * (2 * (i + k) + 1) + logGTR d (ws.getD (7 + (i + k) / 3) 0) 64)))
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, 0, _ => by simp only [xmssStartsFrom, List.getD_cons_zero, Nat.add_zero]
  | n + 1, i, k + 1, h => by
    rw [xmssStartsFrom, List.getD_cons_succ,
      xmssStartsFrom_getD T d L fo ws n (i + 1) k (by omega), show i + 1 + k = i + (k + 1) by omega]

/-- **leanXMSS's signature, off `main_loop2`'s frame `fo`** (`xmssSigOfN`). -/
def xmssSigR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    LeanXmss.SignatureFields :=
  let ws := (fwSitesFrom d L fo T.xmssWords 0 31).toArray
  let cs := (xmssStartsFrom T d L fo ws 0 72).toArray
  let ss := (fwSitesFrom d L fo T.xmssSibs 0 64).toArray
  ⟨xmssLeafR d ws, xmssDigestR (ws.getD 5 0) (ws.getD 6 0), fun i ↦ cs.getD i.val 0,
    fun z ↦ xmssDigestR (ss.getD (2 * z.val) 0) (ss.getD (2 * z.val + 1) 0)⟩

/-! ## The reader is `xmssSigOfN` -/

/-- A level's window has the level's arms. -/
theorem lxWinArms_sibWin : ∀ z < 32, lxWinArms (lxSibWin z) = lxSibArms z := by decide

/-- **Off the frame map's frame, the reader is `xmssSigOfN`**, the lane table holding the first
`256` powers (`Lanes256`). -/
theorem xmssSigR_eq {d : Dict} (hl : Lanes256 d) (L : MemoryImage κ) (args : List E) :
    xmssSigR cellTabs d L (frR d (fn_idx% main_loop2) args []) =
      xmssSigOfN (framesR d L (fn_idx% main_loop2) args []) := by
  generalize hσ' : framesR d L (fn_idx% main_loop2) args [] = σ
  generalize hfo : frR d (fn_idx% main_loop2) args [] = fo
  have hσ : ∀ v, σ (.n v) = fwR d L fo (cellOf (fn_idx% main_loop2) v) := fun v ↦ by
    rw [← hσ', ← hfo, framesR_n, canon_xmss]
  have eW : xmssTabs.words = lxWords.toArray := rfl
  have hws : ∀ k < 31, ((fwSitesFrom d L fo cellTabs.xmssWords 0 31).toArray).getD k 0 =
      σ (.n (xmssTabs.words.getD k 0)) := fun k hk ↦ by
    rw [fwSitesFrom_zero, xmssWords_list, fwList_map, getD_toArray_map_range _ _ hk, hσ, eW,
      List.getD_toArray]
  have hlog : ∀ k < 31, ∀ b ≤ 256,
      logGTR d (((fwSitesFrom d L fo cellTabs.xmssWords 0 31).toArray).getD k 0) b =
        lxArmA xmssTabs σ (xmssTabs.words.getD k 0) b := fun k hk b hb ↦ by
    rw [hws k hk, hl.logGTR_eq hb]
    rfl
  have hss : ∀ q < 64, ((fwSitesFrom d L fo cellTabs.xmssSibs 0 64).toArray).getD q 0 =
      fwR d L fo (siteAt cellTabs.xmssSibs q) := fun q hq ↦ by
    rw [fwSitesFrom_zero, siteList, fwList_map, getD_toArray_map_range _ _ hq]
  generalize hW : (fwSitesFrom d L fo cellTabs.xmssWords 0 31).toArray = ws at hws hlog
  unfold xmssSigR xmssSigOfN xmssSigOfA
  dsimp only
  rw [hW]
  apply xmssSignature_ext
  · have k0 := hlog 0 (by omega) (lxWinArms 0) (by decide)
    have k1 := hlog 1 (by omega) (lxWinArms 1) (by decide)
    have k2 := hlog 2 (by omega) (lxWinArms 2) (by decide)
    have k3 := hlog 3 (by omega) (lxWinArms 3) (by decide)
    have k4 := hlog 4 (by omega) (lxWinArms 4) (by decide)
    rw [show lxWinArms 0 = 256 by decide] at k0
    rw [show lxWinArms 1 = 256 by decide] at k1
    rw [show lxWinArms 2 = 256 by decide] at k2
    rw [show lxWinArms 3 = 256 by decide] at k3
    rw [show lxWinArms 4 = 16 by decide] at k4
    show Fin.mk _ _ = Fin.mk _ _
    rw [Fin.mk.injEq, lxIndexOf_eq, k0, k1, k2, k3, k4]
    rfl
  · show xmssDigestR _ _ = BitVec.ofNat _ _
    rw [hws 5 (by omega), hws 6 (by omega)]
    rfl
  · funext i
    have hi : i.val < 72 := i.isLt
    have hp : 7 + i.val / 3 < 31 := by omega
    have ha := hlog _ hp 64 (by omega)
    have hk : lxArmA xmssTabs σ (xmssTabs.words.getD (7 + i.val / 3) 0) 64 < 64 :=
      logGTWith_lt _ _ (by omega)
    have e0 := xmssStarts_at hi hk (j := 0) (by omega)
    have e1 := xmssStarts_at hi hk (j := 1) (by omega)
    simp only [Nat.add_zero] at e0
    rw [Nat.add_right_comm (lxStartBase.getD (i.val / 3) 0) 1] at e1
    show (List.toArray _).getD _ _ = BitVec.ofNat _ _
    rw [List.getD_toArray, xmssStartsFrom_getD _ _ _ _ _ 72 0 i.val hi, Nat.zero_add, ha, e0, e1,
      ← hσ, ← hσ]
    unfold lxStartA lxNatAt
    rw [show xmssTabs.startBase = lxStartBase.toArray from rfl, List.getD_toArray lxStartBase,
      show xmssTabs.startRel = tabA lxStartRel from rfl, offAtA_tabA]
    rfl
  · funext z
    have hz : z.val < 32 := z.isLt
    have hk : lxWinA xmssTabs σ (lxSibWin z.val) < lxSibArms z.val :=
      (logGTWith_lt _ _ (by unfold lxWinArms; split <;> positivity)).trans_eq
        (lxWinArms_sibWin z.val hz)
    have e0 := xmssSibs_at hz hk (j := 0) (by omega)
    have e1 := xmssSibs_at hz hk (j := 1) (by omega)
    simp only [Nat.add_zero] at e0
    rw [Nat.add_right_comm _ 1] at e1
    show xmssDigestR _ _ = BitVec.ofNat _ _
    rw [hss (2 * z.val) (by omega), hss (2 * z.val + 1) (by omega), e0, e1, ← hσ, ← hσ]
    unfold lxSibA lxNatAt
    rw [show xmssTabs.sibBase = lxSibBase.toArray from rfl, List.getD_toArray,
      show xmssTabs.sibRel = tabA lxSibRel from rfl, offAtA_tabA]
    rfl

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
  let c := wordsFromR d L x 6
  Sig.xmssClaimOf (c.getD 0 0) (c.getD 1 0) (c.getD 2 0) (c.getD 3 0) (c.getD 4 0) (c.getD 5 0)

/-- The leanSPHINCS claim of the slot at `x`. -/
def sphincsAtR (d : Dict) (L : MemoryImage κ) (x : K) : LeanSphincsClaim :=
  let c := wordsFromR d L x 6
  Sig.sphincsClaimOf (c.getD 0 0) (c.getD 1 0) (c.getD 2 0) (c.getD 3 0) (c.getD 4 0) (c.getD 5 0)

theorem xmssAt_eq (d : Dict) (L : MemoryImage κ) (p : E) (s : ℕ) :
    xmssAt (rdR d L) p s = xmssAtR d L (p.limb 0 * addressOfIndex (6 * s)) := by
  rw [xmssAt, xmssAtR, slotCells, readCells_eq, limb0_mul_gen_pow]

theorem sphincsAt_eq (d : Dict) (L : MemoryImage κ) (p : E) (s : ℕ) :
    sphincsAt (rdR d L) p s = sphincsAtR d L (p.limb 0 * addressOfIndex (6 * s)) := by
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
  | s :: ss => xmssAtR d L (a * addressOfIndex (6 * s)) :: xmssSlotsR d L a ss

/-- The leanSPHINCS claims of the slots `ss` of the table at `a`. -/
def sphincsSlotsR (d : Dict) (L : MemoryImage κ) (a : K) : List ℕ → List LeanSphincsClaim
  | [] => []
  | s :: ss => sphincsAtR d L (a * addressOfIndex (6 * s)) :: sphincsSlotsR d L a ss

theorem gpow_six_succ (a : K) (s : ℕ) :
    a * addressOfIndex (6 * s) * addressOfIndex 6 = a * addressOfIndex (6 * (s + 1)) := by
  rw [mul_assoc]
  show a * (g ^ (6 * s) * g ^ 6) = a * g ^ (6 * (s + 1))
  rw [← pow_add]
  ring_nf

theorem xmssRunR_eq (d : Dict) (L : MemoryImage κ) (p : E) : ∀ n s,
    xmssRunR d L (addressOfIndex 6) (p.limb 0 * addressOfIndex (6 * s)) n =
      (List.range' s n).map (xmssAt (rdR d L) p)
  | 0, _ => rfl
  | n + 1, s => by
    rw [xmssRunR, gpow_six_succ, xmssRunR_eq d L p n (s + 1), List.range'_succ, List.map_cons,
      xmssAt_eq]

theorem sphincsRunR_eq (d : Dict) (L : MemoryImage κ) (p : E) : ∀ n s,
    sphincsRunR d L (addressOfIndex 6) (p.limb 0 * addressOfIndex (6 * s)) n =
      (List.range' s n).map (sphincsAt (rdR d L) p)
  | 0, _ => rfl
  | n + 1, s => by
    rw [sphincsRunR, gpow_six_succ, sphincsRunR_eq d L p n (s + 1), List.range'_succ,
      List.map_cons, sphincsAt_eq]

theorem xmssSlotsR_eq (d : Dict) (L : MemoryImage κ) (p : E) :
    ∀ ss, xmssSlotsR d L (p.limb 0) ss = ss.map (xmssAt (rdR d L) p)
  | [] => rfl
  | s :: ss => by rw [xmssSlotsR, xmssSlotsR_eq d L p ss, List.map_cons, xmssAt_eq]

theorem sphincsSlotsR_eq (d : Dict) (L : MemoryImage κ) (p : E) :
    ∀ ss, sphincsSlotsR d L (p.limb 0) ss = ss.map (sphincsAt (rdR d L) p)
  | [] => rfl
  | s :: ss => by rw [sphincsSlotsR, sphincsSlotsR_eq d L p ss, List.map_cons, sphincsAt_eq]

theorem gpow_six_zero (a : K) : a * addressOfIndex (6 * 0) = a := by
  show a * g ^ (6 * 0) = a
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
  ⟨⟨xmssRunR d L (addressOfIndex 6) ((mw T d L (val% «main» "lx_table")).limb 0)
      (gLogR d dl₀ (mw T d L (val% «main» "meta[0]"))),
    sphincsRunR d L (addressOfIndex 6) ((mw T d L (val% «main» "lean_sphincs_table")).limb 0)
      (gLogR d dl₀ (mw T d L (val% «main» "meta[3]"))),
    daDigestR d L (mw T d L (val% «main» "da_digests"))
      (gLogR d dl₀ (mw T d L (val% «main» "da_pick")))⟩,
   deferOfCells (wordsFromR d L ((mw T d L (val% «main» "defer_stmt")).limb 0) 24)⟩

theorem decIvR_eq (d : Dict) (L : MemoryImage κ) :
    decIvR cellTabs d L = decIv (End.mainValWith (rdR d L)) := by
  rw [decIvR, decIv, mw_eq, mw_eq]

theorem xmssRunR_range (d : Dict) (L : MemoryImage κ) (p : E) (n : ℕ) :
    xmssRunR d L (addressOfIndex 6) (p.limb 0) n = (List.range n).map (xmssAt (rdR d L) p) := by
  have h := xmssRunR_eq d L p n 0
  rwa [gpow_six_zero, ← List.range_eq_range'] at h

theorem sphincsRunR_range (d : Dict) (L : MemoryImage κ) (p : E) (n : ℕ) :
    sphincsRunR d L (addressOfIndex 6) (p.limb 0) n =
      (List.range n).map (sphincsAt (rdR d L) p) := by
  have h := sphincsRunR_eq d L p n 0
  rwa [gpow_six_zero, ← List.range_eq_range'] at h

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
    (xmssAtR d L (lx * addressOfIndex (6 * slotIn tx.1 tx.2 j)),
      (xmssSigR T d L (frR d (fn_idx% main_loop2) (x :: la) [])).toSignature) ::
      rawXmssR T d L tx la lx n (x * gen) (j + 1)

/-- The raw leanSPHINCS signatures of the marks `m + j, …`, `n` of them: each the claim of the
slot holding its mark (`ts`), with the signature `verify_sig_lean_sphincs` checks at the slot's
address (`g^(6s)` computed once). -/
def rawSphincsR (T : CellTabs) (d : Dict) (L : MemoryImage κ)
    (ts : Array ℕ × Array ℕ) (ls bb : E) (m : ℕ) :
    ℕ → ℕ → List (LeanSphincsClaim × Sphincs.Signature)
  | 0, _ => []
  | n + 1, j =>
    let s := slotIn ts.1 ts.2 (m + j)
    let p := addressOfIndex (6 * s)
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
