module

public import LeanVM.Guest.DecodeR.Sphincs
public import LeanVM.Guest.DecodeR.Da
public import LeanVM.Guest.Fast.Search
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Guest.Data.ValNames.aggregate_claims
import LeanVM.Guest.Fast.DiscreteLog
public import LeanVM.Guest.DecodeR.Cells
public import LeanVM.Guest.DecodeR.Xmss
public import LeanVM.Guest.DecodeR.LeanPcs
import LeanVM.ToMathlib.List

/-!
# `main`'s readers, off the sites

`main`'s frame is at `fp = 1`; its words are read at its cells (the site `mainRow`): `mw T d L k`
is `End.mainValWith`'s value `k` (`mw_eq`). Off them and the memory, the dictionary `d` an
argument:

* `decIvR`, `decStmtR`: the IV and the statement (`B1.Main.decIv`, `decStmt`), a table's
  claims read slot by slot (`claimRunR`, six cells a slot, five of them the claim's), each read as a key and a message
  (`LeanXmssClaim.ofClaim`, `LeanSphincsClaim.ofClaim`), the leanPCS table's statements off the first three
  cells of a slot (`leanPcsAtR`, `leanPcsRunR`);
* the marks, each slot's last cell, read once (`marksR`), each of the three regions' sorted (`regionR`,
  `Fast.coverTable`): a child's statement (`kidStmtR`, `B1.Main.kidStmt`);
* the raw checks (`rawXmssR`, `rawSphincsR`: each iteration's cells and signature), the raw
  leanPCS statement's claims (`rawLeanPcsClaimsR`: its claims and opening proofs off its check's frame,
  `leanPcsWitR`), the merge's claim hashes (`mergeOptR`: off its call's frame, `mergeHashesR`), the
  direct DA check (`daOptR`), the batching's hints (`aggHintsR`).

The specification reads the memory through the reader of the dictionary's memory
(`(rdR d L)`, the one `decodeR` reads).
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.Fast LeanVM.Guest.Sites
open LeanVM.Ram LeanVM.Guest.B1 LeanVM.Guest.B1.Main LeanVM.Protocol.Verifier LeanVM.Guest.Located
open LeanVM.Node LeanVM.Protocol
open LeanVM.Protocol.Compile (Bytes Proof)
open _root_.LeanPcs (ClaimHash)

@[expose] public section

variable {κ : ℕ}

/-! ## `main`'s words -/

/-- `main`'s word `k`, its frame at `fp = 1`. -/
def mw (T : CellTabs) (d : Dict) (L : MemoryImage κ) (k : ℕ) : E :=
  fwR d L (some 1) (siteAt T.main k)

theorem mw_eq (d : Dict) (L : MemoryImage κ) (k : ℕ) :
    mw cellTabs d L k = End.mainValWith (rdR d L) (.n k) := by
  -- through `placeWith`'s arguments, as `framesR_n`
  rw [mw, main_at, fwR_some, End.mainValWith]
  unfold Sites.cellOf
  congr 1

/-- `main`'s words `ks`. -/
def mwList (T : CellTabs) (d : Dict) (L : MemoryImage κ) (ks : List ℕ) : List E :=
  fwList d L (some 1) (ks.map (siteAt T.main))

theorem mwList_eq (d : Dict) (L : MemoryImage κ) (ks : List ℕ) :
    mwList cellTabs d L ks = ks.map fun k ↦ End.mainValWith (rdR d L) (.n k) := by
  rw [mwList, fwList_map]
  exact List.map_congr_left fun k _ ↦ mw_eq d L k

/-! ## The memory's cells -/

theorem limb0_mul_gen_pow (p : E) (n : ℕ) : (p * gen ^ n).limb 0 = p.limb 0 * addressOfIndex n := by
  rw [mul_gen_pow_eq, LeanVM.Core.Value.ofLimbs_limb0]

theorem cellAt_eq (d : Dict) (L : MemoryImage κ) (p : E) (k : ℕ) :
    cellAt (rdR d L) p k = wordR d L (p.limb 0 * addressOfIndex k) := rfl

theorem mul_addressOfIndex_g (a : K) (m : ℕ) :
    a * addressOfIndex m * Parameters.g = a * addressOfIndex (m + 1) := by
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
  claimFromR d L (a * addressOfIndex (6 * s))

theorem claimAt_eq (d : Dict) (L : MemoryImage κ) (p : E) (s : ℕ) :
    claimAt (rdR d L) p s = claimAtR d L (p.limb 0) s := by
  rw [claimAtR, claimFromR_eq]
  rfl

/-- The claims of `n` consecutive slots from the cell at `x`, a slot six cells. -/
def claimRunR (d : Dict) (L : MemoryImage κ) : K → ℕ → List Claim
  | _, 0 => []
  | x, n + 1 => claimFromR d L x ::
    claimRunR d L (x * Parameters.g * Parameters.g * Parameters.g * Parameters.g * Parameters.g * Parameters.g) n

/-- The claims of the slots `ss` of the table at `a`. -/
def claimsR (d : Dict) (L : MemoryImage κ) (a : K) : List ℕ → List Claim
  | [] => []
  | s :: ss => claimAtR d L a s :: claimsR d L a ss

theorem claimRunR_eq (d : Dict) (L : MemoryImage κ) (a : K) : ∀ n s,
    claimRunR d L (a * addressOfIndex (6 * s)) n = (List.range' s n).map (claimAtR d L a)
  | 0, _ => rfl
  | n + 1, s => by
    rw [claimRunR]
    simp only [mul_addressOfIndex_g]
    rw [show 6 * s + 1 + 1 + 1 + 1 + 1 + 1 = 6 * (s + 1) by omega, claimRunR_eq d L a n (s + 1),
      List.range'_succ, List.map_cons]
    rfl

theorem claimRunR_range (d : Dict) (L : MemoryImage κ) (p : E) (n : ℕ) :
    claimRunR d L (p.limb 0) n = (List.range n).map (claimAt (rdR d L) p) := by
  have h := claimRunR_eq d L (p.limb 0) n 0
  rw [show p.limb 0 * addressOfIndex (6 * 0) = p.limb 0 from by
    show p.limb 0 * Parameters.g ^ (6 * 0) = _
    rw [Nat.mul_zero, pow_zero, mul_one], ← List.range_eq_range'] at h
  rw [h]
  exact List.map_congr_left fun s _ ↦ (claimAt_eq d L p s).symm

theorem claimsR_eq (d : Dict) (L : MemoryImage κ) (p : E) :
    ∀ ss, claimsR d L (p.limb 0) ss = ss.map (claimAt (rdR d L) p)
  | [] => rfl
  | s :: ss => by rw [claimsR, claimsR_eq d L p ss, List.map_cons, claimAt_eq]

/-- The leanPCS statement of slot `s` of the table at `a` (`leanPcsAt`), off the first three of its
six cells, which hold its `40` bytes. -/
def leanPcsAtR (d : Dict) (L : MemoryImage κ) (a : K) (s : ℕ) : LeanPcs.Statement :=
  leanPcsStatementOfCells (wordsFromR d L (a * addressOfIndex (6 * s)) 3)

theorem leanPcsAt_eq (d : Dict) (L : MemoryImage κ) (p : E) (s : ℕ) :
    leanPcsAt (rdR d L) p s = leanPcsAtR d L (p.limb 0) s := by
  rw [leanPcsAtR, wordsFromR_eq, wordsFrom_gpow]
  exact leanPcsStatementOfCells_firstThree _ _ _ _

/-- The statements of the slots `s, s + 1, …` of the leanPCS table at `a`, `n` of them. -/
def leanPcsRunR (d : Dict) (L : MemoryImage κ) (a : K) : ℕ → ℕ → List LeanPcs.Statement
  | 0, _ => []
  | n + 1, s => leanPcsAtR d L a s :: leanPcsRunR d L a n (s + 1)

/-- The statements of the slots `ss` of the leanPCS table at `a`. -/
def leanPcsListR (d : Dict) (L : MemoryImage κ) (a : K) : List ℕ → List LeanPcs.Statement
  | [] => []
  | s :: ss => leanPcsAtR d L a s :: leanPcsListR d L a ss

theorem leanPcsRunR_eq (d : Dict) (L : MemoryImage κ) (p : E) : ∀ n s,
    leanPcsRunR d L (p.limb 0) n s = (List.range' s n).map (leanPcsAt (rdR d L) p)
  | 0, _ => rfl
  | n + 1, s => by
    rw [leanPcsRunR, leanPcsRunR_eq d L p n (s + 1), List.range'_succ, List.map_cons, leanPcsAt_eq]

theorem leanPcsListR_eq (d : Dict) (L : MemoryImage κ) (p : E) :
    ∀ ss, leanPcsListR d L (p.limb 0) ss = ss.map (leanPcsAt (rdR d L) p)
  | [] => rfl
  | s :: ss => by rw [leanPcsListR, leanPcsListR_eq d L p ss, List.map_cons, leanPcsAt_eq]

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
    leanPcsRunR d L ((mw T d L (val% «main» "pc_table")).limb 0)
      (gLogR d dl₀ (mw T d L (val% «main» "meta[6]"))) 0,
    daDigestR d L (mw T d L (val% «main» "da_digests"))
      (gLogR d dl₀ (mw T d L (val% «main» "da_pick")))⟩,
   deferOfCells (wordsFromR d L ((mw T d L (val% «main» "defer_stmt")).limb 0) 24)⟩

theorem decIvR_eq (d : Dict) (L : MemoryImage κ) :
    decIvR cellTabs d L = decIv (End.mainValWith (rdR d L)) := by
  rw [decIvR, decIv, mw_eq, mw_eq]

theorem decStmtR_eq {d : Dict} {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec (dlR d dl₀))
    (L : MemoryImage κ) :
    decStmtR cellTabs d L dl₀ = decStmt (End.mainValWith (rdR d L)) (rdR d L) := by
  simp only [decStmtR, decStmt, mw_eq d L, gLogR_eq hdl, claimRunR_range d L, leanPcsRunR_eq d L,
    ← List.range_eq_range', readCells_eq d L, List.map_map]
  rfl

/-! ## The marks -/

/-- The words of `n` cells from the cell at `x`, a slot apart. -/
def markRunR (d : Dict) (L : MemoryImage κ) : K → ℕ → List E
  | _, 0 => []
  | x, n + 1 => wordR d L x ::
    markRunR d L (x * Parameters.g * Parameters.g * Parameters.g * Parameters.g * Parameters.g * Parameters.g) n

theorem length_markRunR (d : Dict) (L : MemoryImage κ) : ∀ (x : K) (n : ℕ), (markRunR d L x n).length = n
  | _, 0 => rfl
  | _, n + 1 => congrArg (· + 1) (length_markRunR d L _ n)

theorem markRunR_eq (d : Dict) (L : MemoryImage κ) (p : E) : ∀ n s,
    markRunR d L (p.limb 0 * addressOfIndex (6 * s + 5)) n =
      (List.range' s n).map fun s ↦ cellAt (rdR d L) p (slotLen * s + 5)
  | 0, _ => rfl
  | n + 1, s => by
    rw [markRunR]
    simp only [mul_addressOfIndex_g]
    rw [show 6 * s + 5 + 1 + 1 + 1 + 1 + 1 + 1 = 6 * (s + 1) + 5 by omega, markRunR_eq d L p n (s + 1),
      List.range'_succ, List.map_cons]
    rfl

/-- The mark cells of the leanXMSS table's `nx` slots, then of the leanSPHINCS table's `ns` slots,
then of the leanPCS table's `np` slots. -/
def markWordsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (nx ns np : ℕ) : List E :=
  markRunR d L ((mw T d L (val% «main» "lx_table")).limb 0 * addressOfIndex 5) nx ++
    (markRunR d L ((mw T d L (val% «main» "lean_sphincs_table")).limb 0 * addressOfIndex 5) ns ++
      markRunR d L ((mw T d L (val% «main» "pc_table")).limb 0 * addressOfIndex 5) np)

theorem length_markWordsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (nx ns np : ℕ) :
    (markWordsR T d L nx ns np).length = nx + ns + np := by
  rw [markWordsR, List.length_append, List.length_append, length_markRunR, length_markRunR, length_markRunR,
    Nat.add_assoc]

/-- They are the slots' mark cells (`markCell`). -/
theorem markWordsR_eq (d : Dict) (L : MemoryImage κ) (nx ns np : ℕ) :
    markWordsR cellTabs d L nx ns np = (List.range (nx + ns + np)).map
      (markCell (rdR d L) (End.mainValWith (rdR d L) (.n (val% «main» "lx_table")))
        (End.mainValWith (rdR d L) (.n (val% «main» "lean_sphincs_table")))
        (End.mainValWith (rdR d L) (.n (val% «main» "pc_table"))) nx ns) := by
  have h := fun (p : E) n ↦ markRunR_eq d L p n 0
  simp only [Nat.mul_zero, Nat.zero_add, ← List.range_eq_range'] at h
  rw [markWordsR, mw_eq, mw_eq, mw_eq, h, h, h, Nat.add_assoc, List.range_add, List.map_append, List.map_map,
    List.range_add, List.map_append, List.map_map]
  refine congrArg₂ _ (List.map_congr_left fun s hs ↦ ?_) (congrArg₂ _ (List.map_congr_left fun s hs ↦ ?_)
    (List.map_congr_left fun s _ ↦ ?_))
  · rw [markCell, lineAt, ite_eq_left (List.mem_range.1 hs)]
  · have := List.mem_range.1 hs
    rw [Function.comp_apply, markCell, lineAt, ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left]
  · rw [Function.comp_apply, Function.comp_apply, markCell, lineAt, ite_eq_right (by omega),
      ite_eq_right (by omega), show nx + (ns + s) - (nx + ns) = s by omega]

/-- The marks of the leanXMSS region's `nx` slots, then of the leanSPHINCS region's `ns`, then of
the leanPCS region's `np`, each read once (`markOf`). -/
def marksR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ) (nx ns np : ℕ) :
    Array ℕ :=
  (gLogList d dl₀ (markWordsR T d L nx ns np)).toArray

/-- The region `[lo, lo + len)` of the marks `ms`, sorted with its slots (`coverTable`). -/
def regionR (ms : Array ℕ) (lo len : ℕ) : Array ℕ × Array ℕ :=
  coverTable (regionPairs (fun s ↦ ms.getD (lo + s) 0) len)

theorem marksR_getD {d : Dict} {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec (dlR d dl₀))
    (L : MemoryImage κ) {np s : ℕ}
    (hs : s < lxSlots (End.mainValWith (rdR d L)) + lsSlots (End.mainValWith (rdR d L)) + np) :
    (marksR cellTabs d L dl₀ (lxSlots (End.mainValWith (rdR d L))) (lsSlots (End.mainValWith (rdR d L)))
        np).getD s 0 =
      markOf (rdR d L) (End.mainValWith (rdR d L)) s := by
  rw [marksR, gLogList_eq, markWordsR_eq, List.map_map,
    getD_toArray_map_range _ _ hs, Function.comp_apply, gLogR_eq hdl]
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

/-- **Child `c`'s statement** (`kidStmt`), off the regions' tables `tx`, `ts`, `tp`. -/
def kidStmtR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ)
    (tx ts tp : Array ℕ × Array ℕ) (c : ℕ) : NodeStatement :=
  let w := (mw T d L (val% «main» "written")).limb 0
  let a := gLogR d dl₀ (wordR d L (w * addressOfIndex c))
  let b := gLogR d dl₀ (wordR d L (w * addressOfIndex (c + 1)))
  ⟨⟨(claimsR d L ((mw T d L (val% «main» "lx_table")).limb 0) (kidSlotsIn tx.1 tx.2 a b)).map
      LeanXmssClaim.ofClaim,
    (claimsR d L ((mw T d L (val% «main» "lean_sphincs_table")).limb 0)
      (kidSlotsIn ts.1 ts.2 (a + countIn tx.1 a b) b)).map LeanSphincsClaim.ofClaim,
    leanPcsListR d L ((mw T d L (val% «main» "pc_table")).limb 0)
      (kidSlotsIn tp.1 tp.2 (a + countIn tx.1 a b + countIn ts.1 (a + countIn tx.1 a b) b) b),
    daDigestR d L (mw T d L (val% «main» "da_digests")) c⟩,
   deferOfCells (wordsFromR d L
     ((mw T d L (val% «main» "child_carried")).limb 0 * addressOfIndex (24 * c)) 24)⟩

/-- The three regions' tables off the marks: leanXMSS's slots, leanSPHINCS's, then leanPCS's. -/
def regionsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ) :
    (Array ℕ × Array ℕ) × (Array ℕ × Array ℕ) × (Array ℕ × Array ℕ) :=
  let nx := gLogR d dl₀ (mw T d L (val% «main» "lx_slots_g"))
  let ns := gLogR d dl₀ (mw T d L (val% «main» "lean_sphincs_slots_g"))
  let np := gLogR d dl₀ (mw T d L (val% «main» "pc_slots_g"))
  let ms := marksR T d L dl₀ nx ns np
  (regionR ms 0 nx, regionR ms nx ns, regionR ms (nx + ns) np)

section Kids

variable {d : Dict} {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec (dlR d dl₀)) (L : MemoryImage κ)
include hdl

/-- The marks the regions' tables are built of. -/
noncomputable abbrev allMarksR (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ) : Array ℕ :=
  marksR cellTabs d L dl₀ (lxSlots (End.mainValWith (rdR d L)))
    (lsSlots (End.mainValWith (rdR d L))) (pcSlots (End.mainValWith (rdR d L)))

theorem regionsR_fst :
    ∀ s < lxSlots (End.mainValWith (rdR d L)),
      (allMarksR d L dl₀).getD (0 + s) 0 =
      markOf (rdR d L) (End.mainValWith (rdR d L)) (0 + s) :=
  fun _ hs ↦ marksR_getD hdl L (by omega)

theorem regionsR_snd :
    ∀ s < lsSlots (End.mainValWith (rdR d L)),
      (allMarksR d L dl₀).getD (lxSlots (End.mainValWith (rdR d L)) + s) 0 =
      markOf (rdR d L) (End.mainValWith (rdR d L)) (lxSlots (End.mainValWith (rdR d L)) + s) :=
  fun _ hs ↦ marksR_getD hdl L (by omega)

theorem regionsR_thd :
    ∀ s < pcSlots (End.mainValWith (rdR d L)),
      (allMarksR d L dl₀).getD (lxSlots (End.mainValWith (rdR d L)) +
        lsSlots (End.mainValWith (rdR d L)) + s) 0 =
      markOf (rdR d L) (End.mainValWith (rdR d L)) (lxSlots (End.mainValWith (rdR d L)) +
        lsSlots (End.mainValWith (rdR d L)) + s) :=
  fun _ hs ↦ marksR_getD hdl L (by omega)

theorem regionsR_eq : regionsR cellTabs d L dl₀ =
    (regionR (allMarksR d L dl₀) 0 (lxSlots (End.mainValWith (rdR d L))),
      regionR (allMarksR d L dl₀) (lxSlots (End.mainValWith (rdR d L)))
        (lsSlots (End.mainValWith (rdR d L))),
      regionR (allMarksR d L dl₀) (lxSlots (End.mainValWith (rdR d L)) +
        lsSlots (End.mainValWith (rdR d L))) (pcSlots (End.mainValWith (rdR d L)))) := by
  simp only [regionsR, mw_eq, gLogR_eq hdl]
  rfl

/-- **Off the regions' tables, child `c`'s statement is `kidStmt`'s.** -/
theorem kidStmtR_eq (c : ℕ) :
    kidStmtR cellTabs d L dl₀ (regionsR cellTabs d L dl₀).1 (regionsR cellTabs d L dl₀).2.1
        (regionsR cellTabs d L dl₀).2.2 c =
      kidStmt (rdR d L) (End.mainValWith (rdR d L)) c := by
  rw [regionsR_eq hdl L]
  simp only [kidStmtR, kidStmt, kidSlotsIn_regionR (regionsR_fst hdl L),
    kidSlotsIn_regionR (regionsR_snd hdl L), kidSlotsIn_regionR (regionsR_thd hdl L),
    countIn_regionR (regionsR_fst hdl L), countIn_regionR (regionsR_snd hdl L), mw_eq,
    gLogR_eq hdl, claimsR_eq d L, leanPcsListR_eq d L, readCells_eq d L, limb0_mul_gen_pow,
    List.map_map]
  rfl

end Kids

/-! ## The raw signatures, the direct DA check, the hints -/

/-- `main`'s window table (`tabsW`). -/
def tabsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) : E :=
  mw T d L (val% «main» "g_squares") * word 133823759239872512 0

/-- `main_loop3`'s arguments after its counter (`rawXArgs`). -/
def rawXArgsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) : List E :=
  mwList T d L [val% «main» "meta[2]", val% «main» "lx_last_g", val% «main» "lx_table"]

/-- `main_loop4`'s arguments after its counter (`rawSArgs`). -/
def rawSArgsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) : List E :=
  mwList T d L [val% «main» "meta[5]", val% «main» "lean_sphincs_last_g", val% «main» "sp_marks",
    val% «main» "lean_sphincs_table"] ++ [tabsR T d L]

/-- The raw leanXMSS checks of `main_loop3`'s iterations from `x`, `n` of them, each `gen` the
last's: each one's claim and signature (`xmssCheckR`). -/
def rawXmssR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (la : List E) :
    ℕ → E → List (LeanXmssClaim × LeanXmss.Signature)
  | 0, _ => []
  | n + 1, x => xmssCheckR T d L (frR d (fn_idx% main_loop3) (x :: la) []) ::
    rawXmssR T d L la n (x * gen)

/-- The raw leanSPHINCS checks of `main_loop4`'s iterations from `x`, `n` of them
(`sphincsCheckR`). -/
def rawSphincsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (la : List E) :
    ℕ → E → List (LeanSphincsClaim × Sphincs.Signature)
  | 0, _ => []
  | n + 1, x => sphincsCheckR T d L (frR d (fn_idx% main_loop4) (x :: la) []) ::
    rawSphincsR T d L la n (x * gen)

/-- **The raw leanPCS statement's claims** (`rawLeanPcsClaims`), if `n_raw_p = g`: the claims and
opening proofs off the frame of its `verify_lean_pcs_statement` call (`leanPcsWitR`), on the slot
of its mark `base` in the leanPCS region's table `tp`. -/
def rawLeanPcsClaimsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ)
    (tp : Array ℕ × Array ℕ) (base : ℕ) : List OpenedLeanPcsClaim :=
  if gLogR d dl₀ (mw T d L (val% «main» "meta[8]")) = 1 then
    leanPcsWitR T d L (frR d (fn_idx% «verify_lean_pcs_statement»)
      [mw T d L (val% «main» "pc_table") * gen ^ (6 * slotIn tp.1 tp.2 base), tabsR T d L] [])
  else []

/-- **The merge's claim hashes** (`decWit`'s `leanPcsMerge`), if `n_merge = g`: the hashes off the
frame of its `merge_lean_pcs_statements` call (`mergeHashesR`), on the slot of its mark `base` in the
leanPCS region's table `tp` (`mergeArgs`). -/
def mergeOptR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ)
    (tp : Array ℕ × Array ℕ) (base : ℕ) : Option (List ClaimHash × List ClaimHash) :=
  if gLogR d dl₀ (mw T d L (val% «main» "n_merge")) = 1 then
    some (mergeHashesR T d L (frR d (fn_idx% «merge_lean_pcs_statements»)
      [mw T d L (val% «main» "pc_table") * gen ^ (6 * slotIn tp.1 tp.2 base), mw T d L (val% «main» "pc_table"),
        mw T d L (val% «main» "pc_last_g"), mw T d L (val% «main» "child_marks_g"), tabsR T d L] []))
  else none

/-- The direct DA check's claim and matrix, if `n_direct_da = g` (`decWit`'s). -/
def daOptR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ) :
    Option (DaClaim × LeanVM.Da.MatrixWitness) :=
  if gLogR d dl₀ (mw T d L (val% «main» "n_direct_da")) = 1 then
    some (⟨Main.digestOfCells (mw T d L (val% «main» "root_0")) (mw T d L (val% «main» "root_1")),
        mw T d L (val% «main» "z")⟩,
      dvWitR T d L dl₀ (frR d (fn_idx% da_verify) [tabsR T d L]
        [mw T d L (val% «main» "root_0"), mw T d L (val% «main» "root_1"),
          mw T d L (val% «main» "z")]))
  else none

/-- The sumcheck's rounds, off the words from `bc_sumcheck_msgs` on (`aggRounds`). -/
def aggRoundsR (ws : Array E) : List (E × E) :=
  (List.range 23).map fun k ↦ (ws.getD (2 * k) 0, ws.getD (2 * k + 1) 0)

/-- **The batching's hints, off `aggregate_claims`' frame `fo`** (`aggHints`). -/
def aggHintsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) : BatchingHints :=
  let ws := (wordsFromR d L ((fwR d L fo (siteAt T.aggWords 0)).limb 0) 46).toArray
  ⟨aggRoundsR ws, fwR d L fo (siteAt T.aggWords 1)⟩

theorem aggHintsR_eq (d : Dict) (L : MemoryImage κ) (args : List E) :
    aggHintsR cellTabs d L (frR d (fn_idx% aggregate_claims) args []) =
      aggHints (rdR d L) (framesR d L (fn_idx% aggregate_claims) args []) := by
  obtain ⟨h0, h1⟩ := aggWords_at
  have hw : ∀ k < 46, ((wordsFromR d L
      ((fwR d L (frR d (fn_idx% aggregate_claims) args []) (siteAt cellTabs.aggWords 0)).limb 0)
        46).toArray).getD k 0 =
      Digest.memAt (rdR d L) (framesR d L (fn_idx% aggregate_claims) args []
        (.n (val% «aggregate_claims» "bc_msgs"))) k := fun k hk ↦ by
    rw [wordsFromR_eq, wordsFrom_eq, getD_toArray_map_range _ _ hk, h0,
      ← framesR_canon d L canon_aggregate_claims]
    rfl
  unfold aggHintsR aggHints aggRounds aggRoundsR
  dsimp only
  rw [h1, ← framesR_canon d L canon_aggregate_claims, BatchingHints.mk.injEq]
  refine ⟨List.map_congr_left fun k hk ↦ ?_, rfl⟩
  have := List.mem_range.1 hk
  rw [hw _ (by omega), hw _ (by omega)]

end

end LeanVM.Guest.DecodeR
