module

public import LeanVM.Ram.Price.Decoder.LinkSigsWit
public import LeanVM.Ram.Price.Decoder.LinkWhirProof
import LeanVM.Ram.Price.Decoder.LinkWhirCover
public import LeanVM.Ram.Price.Decoder.LinkReplay
public import LeanVM.Ram.Price.Decoder.LinkWalk
import LeanVM.Guest.DecodeR.Counts
public import LeanVM.Guest.EndFinal
import LeanVM.Guest.DecodeR.KidRead
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
public import LeanVM.Ram.Price.Decoder.LinkSigsKids
import LeanVM.Guest.DecodeR.CoverFacts
import LeanVM.Guest.Fast.DiscreteLog
import LeanVM.Guest.Bytecode
public import LeanVM.Ram.Price.Decoder.LinkRead
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Extractor.LinkKit
import LeanVM.Ram.Price.Decoder.LinkBytes

/-!
# The decoder's readers within their bounds: the statement

`main`'s statement (`decStmtR`, `Guest/DecodeR/Main.lean`) compiled, under `ReadOK`: a claim is
five words read (`claimRunR_le`) then read as a key and a message (`claimParse`), a leanPCS
statement three words (`leanPcsRunR_le`), the DA digest two words (`daDigestR_le`), the deferred
claim `24` words (`deferOfCells_le`). **`decStmtR_le`**: at most
`(nx + ns)·(5·cW + 4000) + (nx + ns)·(claimParse + 600) + np·(3·cW + leanPcsAtM + 400) + 40·cW +
4·cL + 110000`, `nx`, `ns`, `np` the claims and statements read (the `gLogR`s of `main`'s words
`meta[0]`, `meta[3]`, `meta[6]`).
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Decoder LeanVM.Ram.Price.Ext
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR
open LeanVM.CostMachine (Op limbs)

@[expose] public section

variable {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {cW cL : ℕ}

variable (h : ReadOK d L dl₀ pdl₀ cW cL)
include h

/-- **`n` claims from the cell at `a`**: five words a claim. -/
theorem claimRunR_le : ∀ (n : ℕ) (a : K), n < 2 ^ 64 →
    Auto.LeanVM.Guest.DecodeR.claimRunR.c0.price d L a n ≤ n * (5 * cW + 4000) + 100
  | 0, a, _ => by
    rw [Auto.LeanVM.Guest.DecodeR.claimRunR.c0.price_eq]
    bound_ops
    simp only [Nat.rec_zero]
    link_norm
    link_omega
  | n + 1, a, hn => by
    have ih := claimRunR_le n
      (a * Parameters.g * Parameters.g * Parameters.g * Parameters.g * Parameters.g * Parameters.g) (by omega)
    have h1 := claimFromR_le h a
    rw [Auto.LeanVM.Guest.DecodeR.claimRunR.c0.price_eq]
    simp only [show n < n + 1 by omega, ↓reduceIte]
    bound_ops
    rw [Nat.succ_mul]
    link_norm
    link_omega

omit h in
theorem length_claimRunR : ∀ (n : ℕ) (a : K), (claimRunR d L a n).length = n
  | 0, _ => rfl
  | n + 1, _ => congrArg (· + 1) (length_claimRunR n _)

/-- **`n` leanPCS statements of the table at `a`**, from slot `s`: three words each. -/
theorem leanPcsRunR_le (a : K) : ∀ (n s : ℕ), s + n ≤ 2 ^ 40 →
    Auto.LeanVM.Guest.DecodeR.leanPcsRunR.c0.price d L a n s ≤ n * (3 * cW + leanPcsAtM + 400) + 100
  | 0, s, _ => by
    rw [Auto.LeanVM.Guest.DecodeR.leanPcsRunR.c0.price_eq]
    bound_ops
    simp only [Nat.rec_zero]
    link_norm
    link_omega
  | n + 1, s, hs => by
    have ih := leanPcsRunR_le a n (s + 1) (by omega)
    have h1 := leanPcsAt_le h a (s := s) (by omega)
    have := Ext.op_le_word (o := .add) (a := s) (b := 1) (by omega) (by omega)
    rw [Auto.LeanVM.Guest.DecodeR.leanPcsRunR.c0.price_eq]
    simp only [show n < n + 1 by omega, ↓reduceIte]
    bound_ops
    rw [Nat.succ_mul]
    link_norm
    link_omega

/-- **The DA digest of slot `k < 2^34`**: two words. -/
theorem daDigestR_le (p : E) {k : ℕ} (hk : k < 2 ^ 34) :
    Auto.LeanVM.Guest.DecodeR.daDigestR.c0.price d L p k ≤ 2 * cW + 53000 := by
  have h1 := cellPow_le (c := 2 * k) (k := 35) (by omega) (by omega)
  have h2 := cellPow_le (c := 2 * k + 1) (k := 35) (by omega) (by omega)
  have h3 := h.word (p.limb 0 * addressOfIndex (2 * k))
  have h4 := h.word (p.limb 0 * addressOfIndex (2 * k + 1))
  have h5 := digestOfCells_le (wordR d L (p.limb 0 * addressOfIndex (2 * k)))
    (wordR d L (p.limb 0 * addressOfIndex (2 * k + 1)))
  rw [Auto.LeanVM.Guest.DecodeR.daDigestR.c0.price_eq]
  bound_ops
  link_norm
  link_omega

/-- **The statement**: the leanXMSS and leanSPHINCS claims (`nx`, `ns` of them, the `gLogR`s of
`main`'s words `meta[0]` and `meta[3]`), the leanPCS statements (`np`, that of `meta[6]`), the DA
digest, the deferred claim. -/
theorem decStmtR_le {T : CellTabs} (hT : Small T.main) :
    decStmtRC.price T d L dl₀ pdl₀ ≤
      (gLogR d dl₀ (mw T d L (val% «main» "meta[0]")) +
          gLogR d dl₀ (mw T d L (val% «main» "meta[3]"))) * (5 * cW + 4000) +
        (gLogR d dl₀ (mw T d L (val% «main» "meta[0]")) +
          gLogR d dl₀ (mw T d L (val% «main» "meta[3]"))) * (claimParse + 600) +
        gLogR d dl₀ (mw T d L (val% «main» "meta[6]")) * (3 * cW + leanPcsAtM + 400) +
        40 * cW + 4 * cL + 110000 := by
  have n0 := gLogR_lt (d := d) (dl₀ := dl₀) (mw T d L (val% «main» "meta[0]"))
  have n3 := gLogR_lt (d := d) (dl₀ := dl₀) (mw T d L (val% «main» "meta[3]"))
  have n6 := gLogR_lt (d := d) (dl₀ := dl₀) (mw T d L (val% «main» "meta[6]"))
  have n405 := gLogR_lt (d := d) (dl₀ := dl₀) (mw T d L (val% «main» "da_pick"))
  have r1 := claimRunR_le h (gLogR d dl₀ (mw T d L (val% «main» "meta[0]")))
    ((mw T d L (val% «main» "lx_table")).limb 0) (by omega)
  have r2 := claimRunR_le h (gLogR d dl₀ (mw T d L (val% «main» "meta[3]")))
    ((mw T d L (val% «main» "lean_sphincs_table")).limb 0) (by omega)
  have r2' := leanPcsRunR_le h ((mw T d L (val% «main» "pc_table")).limb 0)
    (gLogR d dl₀ (mw T d L (val% «main» "meta[6]"))) 0 (by omega)
  have r3 := daDigestR_le h (mw T d L (val% «main» "da_digests")) n405
  have r4 := wordsFromR_le h 24 ((mw T d L (val% «main» "defer_stmt")).limb 0) (by omega)
  have r5 := deferOfCells_le (wordsFromR d L ((mw T d L (val% «main» "defer_stmt")).limb 0) 24)
  have r6 := map_le Node.LeanXmssClaim.ofClaim (fun x ↦ decStmtRC.lam0.price x + capture 0)
    (c := claimParse + 100) (claimRunR d L ((mw T d L (val% «main» "lx_table")).limb 0)
      (gLogR d dl₀ (mw T d L (val% «main» "meta[0]")))) fun x _ ↦ by
    have := xmssOfClaimR_le x
    rw [decStmtRC.lam0.price_eq]
    link_norm
    omega
  have r7 := map_le Node.LeanSphincsClaim.ofClaim (fun x ↦ decStmtRC.lam1.price x + capture 0)
    (c := claimParse + 100) (claimRunR d L ((mw T d L (val% «main» "lean_sphincs_table")).limb 0)
      (gLogR d dl₀ (mw T d L (val% «main» "meta[3]")))) fun x _ ↦ by
    have := sphincsOfClaimR_le x
    rw [decStmtRC.lam1.price_eq]
    link_norm
    omega
  simp only [length_claimRunR, loop_eq] at r6 r7
  rw [decStmtRC.price_eq]
  bound_by [mw_le h hT, gLogR_le h]
  generalize gLogR d dl₀ (mw T d L (val% «main» "meta[0]")) = nx at *
  generalize gLogR d dl₀ (mw T d L (val% «main» "meta[3]")) = ns at *
  generalize gLogR d dl₀ (mw T d L (val% «main» "meta[6]")) = np at *
  unfold claimParse at *
  rw [Nat.add_mul, Nat.add_mul]
  link_norm
  link_omega

end

end LeanVM.Ram.Price.Dec

/-!
# The decoder's readers within their bounds

The fast decoder's readers, compiled (the IV `decIvRC`, the statement `decStmtRC`, the children's
walks `kidOutsKC`, the witness `decWitRC`), on the dictionary the replay of a valid execution of
the guest leaves (`replayDict`), the fallback logarithm priced at most `Dl`, the decoder's
obligations holding. **`readers_le`**: together at most
`readersConst + 112·Dl + readersWord·2^κ + P + Mg`, `2^κ` the memory's words, `P` and `Mg` bounds on
the raw leanPCS statements' and the merge's prices (hypotheses):

* the replay keeps the tables (`ReplayOK.replay`), so a word costs `1086`, a logarithm `306` and
  the fallback's price (`readOK_replayDict`);
* the counts `main` declares are below `2^κ`, at most `32` children (`counts_valid`), each
  list's raw checks at most its slots (`raws_le_slots`), and the children's claims and leanPCS
  statements together at most the regions' slots, `main`'s running counts rising (`written_mono`,
  `kidClaims_kidsR_le`, `kidLeanPcsClaims_kidsR_le`);
* every mark's logarithm is the lane table's (`marksR_words_lane`), so the regions cost no
  fallback a slot;
* each child's frame read at most `4096` scalars and `369` openings, their leaves of at most
  `128` words (`KidFit`, `kidRead_valid`), so its read and its walk cost at most `kidOutM`
  (`kidOutsK_price_le`: the skeleton from the bytecode's length, `926000` an opening).
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder LeanVM.Ram.Auto
open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.DecodeR

@[expose] public section

/-- The fallback logarithm the decoder passes its readers. -/
noncomputable abbrev dlFallback : K → Option ℕ :=
  Extraction.Fast.discreteLogWith Extraction.Fast.discreteLogTables

/-- **The dictionary the replay of `t` leaves**, from the empty one: the lane and pc tables, the
entry map. -/
noncomputable def replayDict (t : Execution guestProgram) : Dict :=
  replayR guestProgram t.memory Fast.genPows t.stepCount
    (tablesR Dict.empty t.logMemorySize guestProgram) Registers.initial

/-- The tables the replay starts from hold its invariant. -/
theorem replayOK_tablesR {d : Dict} (hl : Fresh d tagLanes) (he : Fresh d tagEntries) {κ : ℕ}
    {prog : LeanIsaProgram} (hm : max κ prog.logSize < 64) : ReplayOK (tablesR d κ prog) := by
  have hN : 2 ^ max κ prog.logSize ≤ 2 ^ 64 - 1 := by
    have := Nat.pow_lt_pow_right (show 1 < 2 by omega) hm
    omega
  obtain ⟨hp, hc, he⟩ := tablesR_ok hl he hN
  refine ⟨⟨_, hN, hp⟩, hc, fun k ↦ ?_⟩
  have := he k
  unfold emGet at this
  split at this
  · rename_i h; omega
  · cases this

variable {input : PublicInput} {t : Execution guestProgram}

theorem logMemorySize_le (hv : ValidExecution guestProgram input t) : t.logMemorySize ≤ 30 :=
  hv.1.2.1

/-- The lane table the replay leaves: the first `2^max(κ, 19)` powers. -/
theorem powsOK_replayDict (hv : ValidExecution guestProgram input t) :
    PowsOK (replayDict t) tagLanes (2 ^ max t.logMemorySize 19) := by
  have hκ := logMemorySize_le hv
  have hN : 2 ^ max t.logMemorySize guestProgram.logSize ≤ 2 ^ 64 - 1 :=
    (Nat.pow_le_pow_right (by omega) (show max t.logMemorySize guestProgram.logSize ≤ 63 by
      rw [guest_logSize]; omega)).trans (by norm_num)
  obtain ⟨h0, hc0, -⟩ := tablesR_ok (fresh_empty tagLanes)
    (fresh_empty tagEntries) hN
  have := (tables_replayR guestProgram t.memory Fast.genPows t.stepCount
    Registers.initial h0 hc0).1
  rwa [guest_logSize] at this

theorem replayOK_replayDict (hv : ValidExecution guestProgram input t) :
    ReplayOK (replayDict t) := by
  have hκ := logMemorySize_le hv
  exact ReplayOK.replay _ _ _ _ _ (replayOK_tablesR (fresh_empty tagLanes)
    (fresh_empty tagEntries) (by rw [guest_logSize]; omega))

/-- **The reads on the replay's dictionary**: a word `1086`, a logarithm `306` and the
fallback's price. -/
theorem readOK_replayDict (hv : ValidExecution guestProgram input t) {pdl₀ : K → ℕ} {Dl : ℕ}
    (hdl : ∀ x, pdl₀ x ≤ Dl) : Reads (replayDict t) t.logMemorySize dlFallback pdl₀ Dl :=
  fun L ↦
    have h := replayOK_replayDict hv
    have hκ := logMemorySize_le hv
    ⟨wordRC_le h.lanes (by omega) L, dlRC_le h.lanes dlFallback hdl, h.2.2, h.lanes⟩

/-- `main`'s counts off the replay's dictionary are `main`'s. -/
theorem gLogR_replayDict (hv : ValidExecution guestProgram input t) (k : ℕ) :
    gLogR (replayDict t) dlFallback (mw cellTabs (replayDict t) t.memory k) =
      B1.Main.gLog (End.mainValWith (t.memory.read) (.n k)) :=
  gLogR_mw (powsOK_replayDict hv) (by
      have := logMemorySize_le hv
      have : 2 ^ max t.logMemorySize 19 ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
      omega)
    (Nat.pow_le_pow_right (by omega) (le_max_left _ _)) Fast.discreteLog_discreteLogSpec
    t.memory k

/-- A word at cell `c` from `main`'s word `k`, its count off the replay's dictionary, is the
memory's. -/
theorem gLogR_cell_replayDict (hv : ValidExecution guestProgram input t) (k c : ℕ) :
    gLogR (replayDict t) dlFallback
        (wordR (replayDict t) t.memory
          ((mw cellTabs (replayDict t) t.memory k).limb 0 * addressOfIndex c)) =
      B1.Main.gLog (B1.Digest.memAt (t.memory.read)
        (End.mainValWith (t.memory.read) (.n k)) c) :=
  gLogR_cell (powsOK_replayDict hv) (by
      have := logMemorySize_le hv
      have : 2 ^ max t.logMemorySize 19 ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
      omega)
    (Nat.pow_le_pow_right (by omega) (le_max_left _ _)) Fast.discreteLog_discreteLogSpec
    t.memory k c

/-! ## The children's claims -/

/-- A table's lower bound rises with its key. -/
theorem lowerBound_mono {tm : Array ℕ} (ht : Fast.Ascends tm) {a b : ℕ} (h : a ≤ b) :
    Fast.lowerBound tm a 0 tm.size ≤ Fast.lowerBound tm b 0 tm.size := by
  rw [← Fast.countP_lt_lowerBound tm ht, ← Fast.countP_lt_lowerBound tm ht]
  exact List.countP_mono_left fun x _ hx ↦ by simp only [decide_eq_true_eq] at hx ⊢; omega

/-- A region's marks ascend (`coverTable`'s keys). -/
theorem regionR_ascends (ms : Array ℕ) (lo len : ℕ) : Fast.Ascends (regionR ms lo len).1 :=
  Fast.monotone_toArray (Fast.coverKeys_fst_sorted _)

/-- **The children's claims together**: on running counts `wc` that rise, the children of the
walks `outs`, the first one child `c`, claim the regions' slots whose marks lie between the count
before the first and after the last, each slot once. -/
theorem kidClaims_kidsR_le {κ : ℕ} (T : CellTabs) (d : Dict)
    (L : MemoryImage κ) (dl₀ : K → Option ℕ) (tx ts tp : Array ℕ × Array ℕ)
    (hx : Fast.Ascends tx.1) (hs : Fast.Ascends ts.1) (wc : ℕ → ℕ)
    (hwc : ∀ j, gLogR d dl₀ (wordR d L ((mw T d L (val% «main» "written")).limb 0 * addressOfIndex j)) = wc j) :
    ∀ (outs : List (List UInt8)) (c : ℕ), (∀ j, c ≤ j → j < c + outs.length → wc j ≤ wc (j + 1)) →
      kidClaims (kidsR T d L dl₀ tx ts tp outs c) + Fast.lowerBound tx.1 (wc c) 0 tx.1.size +
          Fast.lowerBound ts.1 (wc c) 0 ts.1.size ≤
        Fast.lowerBound tx.1 (wc (c + outs.length)) 0 tx.1.size +
          Fast.lowerBound ts.1 (wc (c + outs.length)) 0 ts.1.size
  | [], c, _ => by simp [kidsR, kidClaims]
  | o :: outs, c, hm => by
    simp only [List.length_cons] at hm
    have ih := kidClaims_kidsR_le T d L dl₀ tx ts tp hx hs wc hwc outs (c + 1)
      fun j h1 h2 ↦ hm j (by omega) (by omega)
    have h0 := hm c le_rfl (by omega)
    have m1 := lowerBound_mono hx h0
    have m2 := lowerBound_mono hs h0
    have m3 := lowerBound_mono hs (Nat.le_add_right (wc c) (Fast.countIn tx.1 (wc c) (wc (c + 1))))
    simp only [kidsR, kidClaims, List.map_cons, List.sum_cons, decKidR, kidStmtR,
      List.length_map, length_claimsR, length_kidSlotsIn, hwc, List.length_cons] at ih ⊢
    rw [show c + (outs.length + 1) = c + 1 + outs.length by omega]
    unfold Fast.countIn at *
    omega

/-- The children's claims together, the running counts rising: at most the regions' slots. -/
theorem kidClaims_le_size {κ : ℕ} (T : CellTabs) (d : Dict)
    (L : MemoryImage κ) (dl₀ : K → Option ℕ) (tx ts tp : Array ℕ × Array ℕ)
    (hx : Fast.Ascends tx.1) (hs : Fast.Ascends ts.1) (wc : ℕ → ℕ)
    (hwc : ∀ j, gLogR d dl₀ (wordR d L ((mw T d L (val% «main» "written")).limb 0 * addressOfIndex j)) = wc j)
    (outs : List (List UInt8)) (c : ℕ)
    (hm : ∀ j, c ≤ j → j < c + outs.length → wc j ≤ wc (j + 1)) :
    kidClaims (kidsR T d L dl₀ tx ts tp outs c) ≤ tx.1.size + ts.1.size := by
  have h := kidClaims_kidsR_le T d L dl₀ tx ts tp hx hs wc hwc outs c hm
  have h1 := lowerBound_le_hi tx.1 (wc (c + outs.length)) tx.1.size 0 tx.1.size (Nat.sub_zero _)
    (Nat.zero_le _)
  have h2 := lowerBound_le_hi ts.1 (wc (c + outs.length)) ts.1.size 0 ts.1.size (Nat.sub_zero _)
    (Nat.zero_le _)
  omega

/-- **The children's leanPCS statements together**: on running counts that rise, at most the
third region's slots from the count before the first. -/
theorem kidLeanPcsClaims_kidsR_le {κ : ℕ} (T : CellTabs) (d : Dict)
    (L : MemoryImage κ) (dl₀ : K → Option ℕ) (tx ts tp : Array ℕ × Array ℕ)
    (hp : Fast.Ascends tp.1) (wc : ℕ → ℕ)
    (hwc : ∀ j, gLogR d dl₀
      (wordR d L ((mw T d L (val% «main» "written")).limb 0 * addressOfIndex j)) = wc j) :
    ∀ (outs : List (List UInt8)) (c : ℕ), (∀ j, c ≤ j → j < c + outs.length → wc j ≤ wc (j + 1)) →
      kidLeanPcsClaims (kidsR T d L dl₀ tx ts tp outs c) + Fast.lowerBound tp.1 (wc c) 0 tp.1.size ≤
        Fast.lowerBound tp.1 (wc (c + outs.length)) 0 tp.1.size
  | [], c, _ => by simp [kidsR, kidLeanPcsClaims]
  | o :: outs, c, hm => by
    simp only [List.length_cons] at hm
    have ih := kidLeanPcsClaims_kidsR_le T d L dl₀ tx ts tp hp wc hwc outs (c + 1)
      fun j h1 h2 ↦ hm j (by omega) (by omega)
    have h0 := hm c le_rfl (by omega)
    have m1 := lowerBound_mono hp h0
    have m3 := lowerBound_mono hp (show wc c ≤ wc c + Fast.countIn tx.1 (wc c) (wc (c + 1)) +
      Fast.countIn ts.1 (wc c + Fast.countIn tx.1 (wc c) (wc (c + 1))) (wc (c + 1)) by omega)
    simp only [kidsR, kidLeanPcsClaims, List.map_cons, List.sum_cons, decKidR, kidStmtR,
      length_leanPcsListR, length_kidSlotsIn, hwc, List.length_cons] at ih ⊢
    rw [show c + (outs.length + 1) = c + 1 + outs.length by omega]
    generalize wc c + Fast.countIn tx.1 (wc c) (wc (c + 1)) +
      Fast.countIn ts.1 (wc c + Fast.countIn tx.1 (wc c) (wc (c + 1))) (wc (c + 1)) = lo at m3 ⊢
    unfold Fast.countIn
    omega

/-- The children's leanPCS statements, the running counts rising: at most the third region's
slots. -/
theorem kidLeanPcsClaims_le_size {κ : ℕ} (T : CellTabs) (d : Dict)
    (L : MemoryImage κ) (dl₀ : K → Option ℕ) (tx ts tp : Array ℕ × Array ℕ)
    (hp : Fast.Ascends tp.1) (wc : ℕ → ℕ)
    (hwc : ∀ j, gLogR d dl₀
      (wordR d L ((mw T d L (val% «main» "written")).limb 0 * addressOfIndex j)) = wc j)
    (outs : List (List UInt8)) (c : ℕ)
    (hm : ∀ j, c ≤ j → j < c + outs.length → wc j ≤ wc (j + 1)) :
    kidLeanPcsClaims (kidsR T d L dl₀ tx ts tp outs c) ≤ tp.1.size := by
  have h := kidLeanPcsClaims_kidsR_le T d L dl₀ tx ts tp hp wc hwc outs c hm
  have h1 := lowerBound_le_hi tp.1 (wc (c + outs.length)) tp.1.size 0 tp.1.size (Nat.sub_zero _)
    (Nat.zero_le _)
  omega

theorem size_regionR (ms : Array ℕ) (lo len : ℕ) : (regionR ms lo len).1.size = len := by
  have := (Fast.coverKeys_perm (fun s ↦ ms.getD (lo + s) 0) len).length_eq
  simp only [regionR, Fast.coverTable, List.size_toArray, List.length_map, Fast.regionPairs,
    List.length_range] at this ⊢
  exact this

/-! ## A child's read and walk -/

/-- **A child's cursor is at most the scalars its frame read.** -/
theorem cursorLenR_le_scalars {κ : ℕ} (T : CellTabs) (W : Fast.WhirTabs) (d : Dict)
    (L : MemoryImage κ) (dl₀ : K → Option ℕ) (fo : Option K) :
    cursorLenR d dl₀ ((fwList d L fo (siteList T.verifySubWords 18)).toArray.getD 2 0)
        ((fwList d L fo (siteList T.verifySubWords 18)).toArray.getD 3 0) ≤
      (vsPiR T W d L dl₀ fo).scalars.length := by
  simp only [vsPiR, List.length_append, length_wordsFromR]
  omega

/-- What the bounds need of what a child's frame read: at most `4096` scalars and `369` openings,
their leaves of at most `128` words, their positions below `2^64`. -/
structure KidFit (r : Protocol.Compile.Read) : Prop where
  scalars : r.scalars.length ≤ 4096
  count : openCount r.openings ≤ 369
  openings : OpeningsFit r.openings

/-- A child's bound, but the fallback logarithm: its `verify_sub` call's words and frame, its
read, its skeleton, its walk over `369` openings. -/
abbrev kidOutM : ℕ := 2100000000

theorem length_kidOutsK {κ : ℕ} (T : CellTabs) (W : Fast.WhirTabs) (n : ℕ) (d : Dict)
    (L : MemoryImage κ) (dl₀ : K → Option ℕ) :
    ∀ k c, (kidOutsK T W n d L dl₀ k c).length = k
  | 0, _ => rfl
  | k + 1, c => congrArg (· + 1) (length_kidOutsK T W n d L dl₀ k (c + 1))

variable {d : Dict} {κ : ℕ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {Dl : ℕ} in
/-- **The walks of children `c, c + 1, …`, `k` of them**: each child's read and walk. -/
theorem kidOutsK_price_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    {W : Fast.WhirTabs} (hW : WhirOK W 445231836 38869) (L : MemoryImage κ) {n : ℕ}
    (hn : n < 2 ^ 64) : ∀ (k c : ℕ), c + k ≤ 2 ^ 34 →
      (∀ c', c ≤ c' → c' < c + k →
        KidFit (vsPiR T W d L dl₀ (frR d (fn_idx% verify_sub) (subArgsR T d L c') []))) →
      kidOutsKC.price T W n d L dl₀ pdl₀ k c ≤ k * (kidOutM + Dl) + 100
  | 0, c, _, _ => by
    rw [kidOutsKC.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | k + 1, c, hc, hk => by
    have ih := kidOutsK_price_le h hT hW L hn k (c + 1) (by omega)
      fun c' h1 h2 ↦ hk c' (by omega) (by omega)
    have hf := hk c le_rfl (by omega)
    have e1 := subArgs_le h hT L (c := c) (by omega)
    have e2 := fr_le (h L) (fn_idx% verify_sub) (subArgsR T d L c) [] (w := 6) rfl (by omega)
    have e3 := vsPiR_le (h L) hT hW (frR d (fn_idx% verify_sub) (subArgsR T d L c) [])
    have e4 := (cursorLenR_le_scalars T W d L dl₀
      (frR d (fn_idx% verify_sub) (subArgsR T d L c) [])).trans hf.scalars
    have e5 := readOutK_price_le hn
      (vsPiR T W d L dl₀ (frR d (fn_idx% verify_sub) (subArgsR T d L c) [])) hf.openings
      (hf.count.trans (by omega))
    have e9 : Auto.LeanVM.Ram.Decoder.readOutK.c0.price n
        (vsPiR T W d L dl₀ (frR d (fn_idx% verify_sub) (subArgsR T d L c) [])) ≤
        decoderSkelNC.price n
            (vsPiR T W d L dl₀ (frR d (fn_idx% verify_sub) (subArgsR T d L c) [])).scalars +
          skelBytesKC.price (decoderSkelN n
              (vsPiR T W d L dl₀ (frR d (fn_idx% verify_sub) (subArgsR T d L c) [])).scalars) []
            (vsPiR T W d L dl₀ (frR d (fn_idx% verify_sub) (subArgsR T d L c) [])).scalars
            (vsPiR T W d L dl₀ (frR d (fn_idx% verify_sub) (subArgsR T d L c) [])).openings [] +
          1000 := by
      rw [Auto.LeanVM.Ram.Decoder.readOutK.c0.price_eq]
      link_norm
      omega
    have e6 := Nat.mul_le_mul_right 926000 hf.count
    have e7 := Nat.mul_le_mul hf.count hf.count
    have e8 := Nat.mul_le_mul_right (1086 + 1100) e4
    rw [kidOutsKC.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    rw [Nat.succ_mul]
    unfold kidOutM at ih ⊢
    generalize k * (2100000000 + Dl) = Y at *
    generalize openCount (vsPiR T W d L dl₀
      (frR d (fn_idx% verify_sub) (subArgsR T d L c) [])).openings = N at *
    bound_ops
    link_norm
    omega

/-! ## The readers -/

/-- The readers' price per memory word: a region's slot with a child's claim and a raw
leanSPHINCS check, and a declared claim. -/
abbrev readersWord : ℕ := 6640000

/-- The readers' constant price: `32` children's walks and statements, the direct DA check, the
statement's and the regions' fixed reads. -/
abbrev readersConst : ℕ := 70000000000

set_option linter.concreteInstances false

variable [LeanVM.Guest.Compiled.Cpl.GuestChecks]

/-- **On a valid execution, what each child's frame read fits**: the deferring verifier accepts
it. -/
theorem kidFit_replayDict (hD : End.DecoderObligations) (hv : ValidExecution guestProgram input t)
    {c : ℕ} (hc : c < gLogR (replayDict t) dlFallback
      (mw cellTabs (replayDict t) t.memory (val% «main» "n_children"))) :
    KidFit (vsPiR cellTabs Fast.whirTabs (replayDict t) t.memory dlFallback
      (frR (replayDict t) (fn_idx% verify_sub) (subArgsR cellTabs (replayDict t) t.memory c) [])) := by
  obtain ⟨h1, h2, h3⟩ := kidRead_valid (fresh_empty tagLanes)
    (fresh_empty tagEntries) Fast.discreteLog_discreteLogSpec hD hv hc
  exact ⟨h1, h2, h3⟩

/-- **The readers' prices on a valid execution**, the decoder's obligations holding, the fallback
logarithm priced at most `Dl`, the children's walks from a bytecode's length `n`, the raw leanPCS
statement's claims at most `P`, the merge's claim hashes at most `Mg`. -/
theorem readers_le (hD : End.DecoderObligations) (hv : ValidExecution guestProgram input t)
    (pdl₀ : K → ℕ) {Dl : ℕ} (hdl : ∀ x, pdl₀ x ≤ Dl) {n : ℕ} (hn : n < 2 ^ 64) {P : ℕ}
    (hP : rawLeanPcsClaimsRC.price cellTabs (replayDict t) t.memory
      dlFallback pdl₀ (regionsR cellTabs (replayDict t) t.memory dlFallback).2.2
      (gLogR (replayDict t) dlFallback
          (mw cellTabs (replayDict t) t.memory (val% «main» "meta[2]")) +
        gLogR (replayDict t) dlFallback
          (mw cellTabs (replayDict t) t.memory (val% «main» "meta[5]"))) ≤ P) {Mg : ℕ}
    (hMg : mergeOptRC.price cellTabs (replayDict t) t.memory
      dlFallback pdl₀ (regionsR cellTabs (replayDict t) t.memory dlFallback).2.2
      (gLogR (replayDict t) dlFallback
          (mw cellTabs (replayDict t) t.memory (val% «main» "meta[2]")) +
        gLogR (replayDict t) dlFallback
          (mw cellTabs (replayDict t) t.memory (val% «main» "meta[5]")) +
        gLogR (replayDict t) dlFallback
          (mw cellTabs (replayDict t) t.memory (val% «main» "meta[8]"))) ≤ Mg) :
    decIvRC.price cellTabs (replayDict t) t.memory +
        decStmtRC.price cellTabs (replayDict t) t.memory dlFallback pdl₀ +
        kidOutsKC.price cellTabs Fast.whirTabs n (replayDict t) t.memory dlFallback pdl₀
          (gLogR (replayDict t) dlFallback
            (mw cellTabs (replayDict t) t.memory (val% «main» "n_children"))) 0 +
        decWitRC.price cellTabs (replayDict t) t.memory dlFallback pdl₀
          (kidOutsK cellTabs Fast.whirTabs n (replayDict t) t.memory dlFallback
            (gLogR (replayDict t) dlFallback
              (mw cellTabs (replayDict t) t.memory (val% «main» "n_children"))) 0) ≤
      readersConst + 112 * Dl + readersWord * 2 ^ t.logMemorySize + P + Mg := by
  have hκ := logMemorySize_le hv
  have hR := readOK_replayDict hv hdl
  have hT := cellTabs_small
  have hW := whirTabs_ok
  have hc := counts_valid hD hv
  have hM : 2 ^ t.logMemorySize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hκ
  have hraw := raws_le_slots hD hv
  rw [← gLogR_replayDict hv (val% «main» "meta[0]"),
    ← gLogR_replayDict hv (val% «main» "meta[3]"),
    ← gLogR_replayDict hv (val% «main» "meta[6]"),
    ← gLogR_replayDict hv (val% «main» "lx_slots_g"),
    ← gLogR_replayDict hv (val% «main» "lean_sphincs_slots_g"),
    ← gLogR_replayDict hv (val% «main» "pc_slots_g"),
    ← gLogR_replayDict hv (val% «main» "meta[2]"),
    ← gLogR_replayDict hv (val% «main» "meta[5]"),
    ← gLogR_replayDict hv (val% «main» "meta[8]"),
    ← gLogR_replayDict hv (val% «main» "n_children")] at hc
  rw [← gLogR_replayDict hv (val% «main» "lx_slots_g"),
    ← gLogR_replayDict hv (val% «main» "lean_sphincs_slots_g"),
    ← gLogR_replayDict hv (val% «main» "pc_slots_g"),
    ← gLogR_replayDict hv (val% «main» "meta[2]"),
    ← gLogR_replayDict hv (val% «main» "meta[5]"),
    ← gLogR_replayDict hv (val% «main» "meta[8]")] at hraw
  obtain ⟨hs036, hsl, -, -, -, hs9⟩ := hc
  -- the IV, the statement
  have e1 := decIvR_le (hR t.memory) hT.main
  have e2 := decStmtR_le (hR t.memory) hT.main
  -- the regions, every mark off the lane table
  have hrg := regionsR_le (hR t.memory) hT.main (cM := 306) fun x hx ↦ by
    obtain ⟨k, -, hk⟩ := marksR_words_lane hD hv (powsOK_replayDict hv)
      (by have : 2 ^ max t.logMemorySize 19 ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega)
            (by omega)
          omega)
      (Nat.pow_le_pow_right (by omega) (le_max_left _ _)) Fast.discreteLog_discreteLogSpec x hx
    exact dlRC_le_hit (replayOK_replayDict hv).lanes dlFallback hk
  -- the children's walks
  have hlen := length_kidOutsK cellTabs Fast.whirTabs n (replayDict t) t.memory dlFallback
    (gLogR (replayDict t) dlFallback
      (mw cellTabs (replayDict t) t.memory (val% «main» "n_children"))) 0
  have ek := kidOutsK_price_le hR hT hW t.memory hn
    (gLogR (replayDict t) dlFallback
      (mw cellTabs (replayDict t) t.memory (val% «main» "n_children"))) 0 (by omega)
    fun c' _ hc' ↦ kidFit_replayDict hD hv (by omega)
  have e3 := decWit_le hR hT t.memory
    (kidOutsK cellTabs Fast.whirTabs n (replayDict t) t.memory dlFallback
      (gLogR (replayDict t) dlFallback
        (mw cellTabs (replayDict t) t.memory (val% «main» "n_children"))) 0)
    (by rw [hlen]; omega) hrg hP hMg
  -- the witness's sizes
  have hmono : ∀ j, 0 ≤ j → j < 0 + (kidOutsK cellTabs Fast.whirTabs n (replayDict t) t.memory
      dlFallback (gLogR (replayDict t) dlFallback
        (mw cellTabs (replayDict t) t.memory (val% «main» "n_children"))) 0).length →
      gLogR (replayDict t) dlFallback (wordR (replayDict t) t.memory
          ((mw cellTabs (replayDict t) t.memory (val% «main» "written")).limb 0 *
            addressOfIndex j)) ≤
        gLogR (replayDict t) dlFallback (wordR (replayDict t) t.memory
          ((mw cellTabs (replayDict t) t.memory (val% «main» "written")).limb 0 *
            addressOfIndex (j + 1))) := fun j _ hj ↦ by
    rw [hlen] at hj
    rw [gLogR_cell_replayDict hv, gLogR_cell_replayDict hv]
    exact written_mono hD hv (by rw [← gLogR_replayDict hv (val% «main» "n_children")]; omega)
  have hk := kidClaims_le_size cellTabs (replayDict t) t.memory dlFallback
    (regionsR cellTabs (replayDict t) t.memory dlFallback).1
    (regionsR cellTabs (replayDict t) t.memory dlFallback).2.1
    (regionsR cellTabs (replayDict t) t.memory dlFallback).2.2
    (regionR_ascends _ _ _) (regionR_ascends _ _ _) _ (fun j ↦ rfl) _ 0 hmono
  have hk' := kidLeanPcsClaims_le_size cellTabs (replayDict t) t.memory dlFallback
    (regionsR cellTabs (replayDict t) t.memory dlFallback).1
    (regionsR cellTabs (replayDict t) t.memory dlFallback).2.1
    (regionsR cellTabs (replayDict t) t.memory dlFallback).2.2
    (regionR_ascends _ _ _) _ (fun j ↦ rfl) _ 0 hmono
  have hz1 : (regionsR cellTabs (replayDict t) t.memory dlFallback).1.1.size =
      gLogR (replayDict t) dlFallback
        (mw cellTabs (replayDict t) t.memory (val% «main» "lx_slots_g")) := by
    simp only [regionsR, size_regionR]
  have hz2 : (regionsR cellTabs (replayDict t) t.memory dlFallback).2.1.1.size =
      gLogR (replayDict t) dlFallback
        (mw cellTabs (replayDict t) t.memory (val% «main» "lean_sphincs_slots_g")) := by
    simp only [regionsR, size_regionR]
  have hz3 : (regionsR cellTabs (replayDict t) t.memory dlFallback).2.2.1.size =
      gLogR (replayDict t) dlFallback
        (mw cellTabs (replayDict t) t.memory (val% «main» "pc_slots_g")) := by
    simp only [regionsR, size_regionR]
  rw [hz1, hz2] at hk
  rw [hz3] at hk'
  simp only [decWitR, hlen] at e3
  generalize kidClaims (kidsR cellTabs (replayDict t) t.memory dlFallback
    (regionsR cellTabs (replayDict t) t.memory dlFallback).1
    (regionsR cellTabs (replayDict t) t.memory dlFallback).2.1
    (regionsR cellTabs (replayDict t) t.memory dlFallback).2.2
    (kidOutsK cellTabs Fast.whirTabs n (replayDict t) t.memory dlFallback
      (gLogR (replayDict t) dlFallback
        (mw cellTabs (replayDict t) t.memory (val% «main» "n_children"))) 0) 0) = kc at *
  generalize kidLeanPcsClaims (kidsR cellTabs (replayDict t) t.memory dlFallback
    (regionsR cellTabs (replayDict t) t.memory dlFallback).1
    (regionsR cellTabs (replayDict t) t.memory dlFallback).2.1
    (regionsR cellTabs (replayDict t) t.memory dlFallback).2.2
    (kidOutsK cellTabs Fast.whirTabs n (replayDict t) t.memory dlFallback
      (gLogR (replayDict t) dlFallback
        (mw cellTabs (replayDict t) t.memory (val% «main» "n_children"))) 0) 0) = kp at *
  generalize 2 ^ t.logMemorySize = M at *
  generalize gLogR (replayDict t) dlFallback
    (mw cellTabs (replayDict t) t.memory (val% «main» "lx_slots_g")) = nx at *
  generalize gLogR (replayDict t) dlFallback
    (mw cellTabs (replayDict t) t.memory (val% «main» "lean_sphincs_slots_g")) = ns at *
  generalize gLogR (replayDict t) dlFallback
    (mw cellTabs (replayDict t) t.memory (val% «main» "pc_slots_g")) = np at *
  generalize gLogR (replayDict t) dlFallback
    (mw cellTabs (replayDict t) t.memory (val% «main» "n_children")) = nk at *
  generalize gLogR (replayDict t) dlFallback
    (mw cellTabs (replayDict t) t.memory (val% «main» "meta[2]")) = n2 at *
  generalize gLogR (replayDict t) dlFallback
    (mw cellTabs (replayDict t) t.memory (val% «main» "meta[5]")) = n5 at *
  generalize gLogR (replayDict t) dlFallback
    (mw cellTabs (replayDict t) t.memory (val% «main» "meta[0]")) +
    gLogR (replayDict t) dlFallback
      (mw cellTabs (replayDict t) t.memory (val% «main» "meta[3]")) = n03 at *
  generalize gLogR (replayDict t) dlFallback
    (mw cellTabs (replayDict t) t.memory (val% «main» "meta[6]")) = n6 at *
  have hB : (nx + ns + np).log2 + 1 ≤ 30 := by
    by_cases hz : nx + ns + np = 0
    · rw [hz]; simp
    · have := (Nat.log2_lt hz (k := 30)).2 (by omega)
      omega
  generalize (nx + ns + np).log2 + 1 = B at *
  have p1 := Nat.mul_le_mul_left (nx + ns + np)
    (show 1086 + 306 + 1800 * B + 9700 ≤ 65092 by omega)
  have p3 := Nat.mul_le_mul_right (1090500 + 2 * Dl) hs9
  have p5 := Nat.mul_le_mul_right (kidOutM + Dl) hs9
  unfold readersConst readersWord kidOutM kidClaim kidLeanPcs leanPcsAtM claimParse at *
  omega

end

end LeanVM.Ram.Price.Dec
