module

import LeanVM.Ram.Price.Decoder.LinkSigsWit
public import LeanVM.Ram.Price.Decoder.LinkWhirProof
import LeanVM.Ram.Price.Decoder.LinkWhirCover
public import LeanVM.Ram.Price.Decoder.LinkReplay
public import LeanVM.Ram.Price.Decoder.LinkWalk
import LeanVM.Guest.DecodeR.Counts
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

`main`'s statement (`decStmtR`, `Guest/DecodeR/Main.lean`) compiled, under `ReadOK`: a claim's
slot is six words read and their bytes written (`xmssAtR_le`, `sphincsAtR_le`), `n` slots `n`
times that (`xmssRunR_le`, `sphincsRunR_le`), the DA digest two words (`daDigestR_le`), the
deferred claim `24` words (`deferOfCells_le`). **`decStmtR_le`**: at most
`(nx + ns)·(6·cW + 46600) + 40·cW + 3·cL + 300000`, `nx`, `ns` the claims read (the `gLogR`s of
`main`'s words `0` and `3`).
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Decoder LeanVM.Ram.Price.Ext
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR
open LeanVM.CostMachine (Op limbs)

@[expose] public section

variable {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {cW cL : ℕ}

variable (h : ReadOK d L dl₀ pdl₀ cW cL)
include h

/-- **A leanXMSS claim's slot**: six words, their bytes. -/
theorem xmssAtR_le (x : K) : Auto.LeanVM.Guest.DecodeR.xmssAtR.c0.price d L x ≤ 6 * cW + 46000 := by
  have h1 := wordsFromR_le h 6 x (by omega)
  have g0 := getD_le (wordsFromR d L x 6) (i := 0) (by omega) 0
  have g1 := getD_le (wordsFromR d L x 6) (i := 1) (by omega) 0
  have g2 := getD_le (wordsFromR d L x 6) (i := 2) (by omega) 0
  have g3 := getD_le (wordsFromR d L x 6) (i := 3) (by omega) 0
  have g4 := getD_le (wordsFromR d L x 6) (i := 4) (by omega) 0
  have g5 := getD_le (wordsFromR d L x 6) (i := 5) (by omega) 0
  rw [Auto.LeanVM.Guest.DecodeR.xmssAtR.c0.price_eq]
  bound_by [cellPairBytes_le, keyBytes_le]
  simp only [nth] at g0 g1 g2 g3 g4 g5
  link_norm
  link_omega

/-- **A leanSPHINCS claim's slot**: six words, their bytes. -/
theorem sphincsAtR_le (x : K) :
    Auto.LeanVM.Guest.DecodeR.sphincsAtR.c0.price d L x ≤ 6 * cW + 46000 := by
  have h1 := wordsFromR_le h 6 x (by omega)
  have g0 := getD_le (wordsFromR d L x 6) (i := 0) (by omega) 0
  have g1 := getD_le (wordsFromR d L x 6) (i := 1) (by omega) 0
  have g2 := getD_le (wordsFromR d L x 6) (i := 2) (by omega) 0
  have g3 := getD_le (wordsFromR d L x 6) (i := 3) (by omega) 0
  have g4 := getD_le (wordsFromR d L x 6) (i := 4) (by omega) 0
  have g5 := getD_le (wordsFromR d L x 6) (i := 5) (by omega) 0
  rw [Auto.LeanVM.Guest.DecodeR.sphincsAtR.c0.price_eq]
  bound_by [cellPairBytes_le, keyBytes_le]
  simp only [nth] at g0 g1 g2 g3 g4 g5
  link_norm
  link_omega

/-- **`n` leanXMSS slots**: `6·cW + 46600` a slot. -/
theorem xmssRunR_le (step : K) :
    ∀ (n : ℕ) (a : K), n < 2 ^ 64 →
      Auto.LeanVM.Guest.DecodeR.xmssRunR.c0.price d L step a n ≤ n * (6 * cW + 46600) + 100
  | 0, a, _ => by
    rw [Auto.LeanVM.Guest.DecodeR.xmssRunR.c0.price_eq]
    bound_ops
    simp only [Nat.rec_zero]
    link_norm
    link_omega
  | n + 1, a, hn => by
    have ih := xmssRunR_le step n (a * step) (by omega)
    have hw := xmssAtR_le h a
    rw [Auto.LeanVM.Guest.DecodeR.xmssRunR.c0.price_eq]
    simp only [show n < n + 1 by omega, ↓reduceIte]
    bound_ops
    rw [Nat.succ_mul]
    link_norm
    link_omega

/-- **`n` leanSPHINCS slots**: `6·cW + 46600` a slot. -/
theorem sphincsRunR_le (step : K) :
    ∀ (n : ℕ) (a : K), n < 2 ^ 64 →
      Auto.LeanVM.Guest.DecodeR.sphincsRunR.c0.price d L step a n ≤ n * (6 * cW + 46600) + 100
  | 0, a, _ => by
    rw [Auto.LeanVM.Guest.DecodeR.sphincsRunR.c0.price_eq]
    bound_ops
    simp only [Nat.rec_zero]
    link_norm
    link_omega
  | n + 1, a, hn => by
    have ih := sphincsRunR_le step n (a * step) (by omega)
    have hw := sphincsAtR_le h a
    rw [Auto.LeanVM.Guest.DecodeR.sphincsRunR.c0.price_eq]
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
`main`'s words `0` and `3`), the DA digest, the deferred claim. -/
theorem decStmtR_le {T : CellTabs} (hT : Small T.main) :
    decStmtRC.price T d L dl₀ pdl₀ ≤ (gLogR d dl₀ (mw T d L 0) + gLogR d dl₀ (mw T d L 3)) *
      (6 * cW + 46600) + 40 * cW + 3 * cL + 300000 := by
  have n0 := gLogR_lt (d := d) (dl₀ := dl₀) (mw T d L 0)
  have n3 := gLogR_lt (d := d) (dl₀ := dl₀) (mw T d L 3)
  have n405 := gLogR_lt (d := d) (dl₀ := dl₀) (mw T d L (val% «main» "da_pick"))
  have r1 := xmssRunR_le h (addressOfIndex 6) (gLogR d dl₀ (mw T d L 0))
    ((mw T d L (val% «main» "lx_table")).limb 0) (by omega)
  have r2 := sphincsRunR_le h (addressOfIndex 6) (gLogR d dl₀ (mw T d L 3))
    ((mw T d L (val% «main» "lean_sphincs_table")).limb 0) (by omega)
  have r3 := daDigestR_le h (mw T d L (val% «main» "da_digests")) n405
  have r4 := wordsFromR_le h 24 ((mw T d L (val% «main» "defer_stmt")).limb 0) (by omega)
  have r5 := deferOfCells_le (wordsFromR d L ((mw T d L (val% «main» "defer_stmt")).limb 0) 24)
  have r6 := cellPow_le_small (c := 6) (by omega)
  rw [decStmtRC.price_eq]
  bound_by [mw_le h hT, gLogR_le h]
  generalize gLogR d dl₀ (mw T d L 0) = nx at *
  generalize gLogR d dl₀ (mw T d L 3) = ns at *
  rw [Nat.add_mul]
  link_norm
  link_omega

end

end LeanVM.Ram.Price.Dec

/-!
# The decoder's readers within their bounds

The fast decoder's readers, compiled (the IV `decIvRC`, the statement `decStmtRC`, the children's
walks `kidOutsKC`, the witness `decWitRC`), on the dictionary the replay of a valid execution of
the guest leaves (`replayDict`), the fallback logarithm priced at most `Dl`.
**`readers_le`**: together at most `readersConst + 58·Dl + readersWord·2^κ`, `2^κ` the memory's
words:

* the replay keeps the tables (`ReplayOK.replay`), so a word costs `1074`, a logarithm `306` and
  the fallback's price (`readOK_replayDict`);
* the counts `main` declares are below `2^κ`, at most `16` children (`counts_valid`), each
  scheme's raw signatures at most its slots (`raws_le_slots`), and the children's claims together
  at most the regions' slots, `main`'s running counts rising (`written_mono`,
  `kidClaims_kidsR_le`);
* every mark's logarithm is the lane table's (`marksR_words_lane`), so the regions cost no
  fallback a slot;
* each child's frame read at most `8192` scalars and `362` openings, their leaves of at most
  `128` words (`KidFit`, `kidRead_valid`), so its read and its walk cost at most `kidOutM`
  (`kidOutsK_price_le`: the skeleton from the bytecode's length, `926000` an opening).
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder LeanVM.Ram.Auto
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.DecodeR

@[expose] public section

/-- The fallback logarithm the decoder passes its readers. -/
noncomputable abbrev dlFallback : K → Option ℕ :=
  Extraction.Fast.discreteLogWith Extraction.Fast.discreteLogTables

/-- **The dictionary the replay of `t` leaves**, from the empty one: the lane and pc tables, the
entry map. -/
noncomputable def replayDict (t : Execution guestProgram) : Dict :=
  replayR dlFallback guestProgram t.memory Fast.genPows t.stepCount
    (tablesR Dict.empty t.logMemorySize guestProgram) Registers.initial

/-- The tables the replay starts from hold its invariant. -/
theorem replayOK_tablesR {κ : ℕ} {prog : LeanIsaProgram} (hm : max κ prog.logSize < 64) :
    ReplayOK (tablesR Dict.empty κ prog) := by
  have hN : 2 ^ max κ prog.logSize ≤ 2 ^ 64 - 1 := by
    have := Nat.pow_lt_pow_right (show 1 < 2 by omega) hm
    omega
  obtain ⟨hp, hc, he⟩ := tablesR_ok (fresh_empty tagLanes) (fresh_empty tagEntries) hN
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
  obtain ⟨h0, hc0, -⟩ := tablesR_ok (fresh_empty tagLanes) (fresh_empty tagEntries) hN
  have := (tables_replayR dlFallback guestProgram t.memory Fast.genPows t.stepCount
    Registers.initial h0 hc0).1
  rwa [guest_logSize] at this

theorem replayOK_replayDict (hv : ValidExecution guestProgram input t) :
    ReplayOK (replayDict t) := by
  have hκ := logMemorySize_le hv
  exact ReplayOK.replay _ _ _ _ _ _ (replayOK_tablesR (by rw [guest_logSize]; omega))

/-- **The reads on the replay's dictionary**: a word `1074`, a logarithm `306` and the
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
      B1.Main.gLog (End.mainValWith t.memory.read (.n k)) :=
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
      B1.Main.gLog (B1.Digest.memAt t.memory.read (End.mainValWith t.memory.read (.n k)) c) :=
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
    (L : MemoryImage κ) (dl₀ : K → Option ℕ) (tx ts : Array ℕ × Array ℕ)
    (hx : Fast.Ascends tx.1) (hs : Fast.Ascends ts.1) (wc : ℕ → ℕ)
    (hwc : ∀ j, gLogR d dl₀ (wordR d L ((mw T d L (val% «main» "written")).limb 0 * addressOfIndex j)) = wc j) :
    ∀ (outs : List (List UInt8)) (c : ℕ), (∀ j, c ≤ j → j < c + outs.length → wc j ≤ wc (j + 1)) →
      kidClaims (kidsR T d L dl₀ tx ts outs c) + Fast.lowerBound tx.1 (wc c) 0 tx.1.size +
          Fast.lowerBound ts.1 (wc c) 0 ts.1.size ≤
        Fast.lowerBound tx.1 (wc (c + outs.length)) 0 tx.1.size +
          Fast.lowerBound ts.1 (wc (c + outs.length)) 0 ts.1.size
  | [], c, _ => by simp [kidsR, kidClaims]
  | o :: outs, c, hm => by
    simp only [List.length_cons] at hm
    have ih := kidClaims_kidsR_le T d L dl₀ tx ts hx hs wc hwc outs (c + 1)
      fun j h1 h2 ↦ hm j (by omega) (by omega)
    have h0 := hm c le_rfl (by omega)
    have m1 := lowerBound_mono hx h0
    have m2 := lowerBound_mono hs h0
    have m3 := lowerBound_mono hs (Nat.le_add_right (wc c) (Fast.countIn tx.1 (wc c) (wc (c + 1))))
    simp only [kidsR, kidClaims, List.map_cons, List.sum_cons, decKidR, kidStmtR,
      length_xmssSlotsR, length_sphincsSlotsR, length_kidSlotsIn, hwc, List.length_cons] at ih ⊢
    rw [show c + (outs.length + 1) = c + 1 + outs.length by omega]
    unfold Fast.countIn at *
    omega

/-- The children's claims together, the running counts rising: at most the regions' slots. -/
theorem kidClaims_le_size {κ : ℕ} (T : CellTabs) (d : Dict)
    (L : MemoryImage κ) (dl₀ : K → Option ℕ) (tx ts : Array ℕ × Array ℕ)
    (hx : Fast.Ascends tx.1) (hs : Fast.Ascends ts.1) (wc : ℕ → ℕ)
    (hwc : ∀ j, gLogR d dl₀ (wordR d L ((mw T d L (val% «main» "written")).limb 0 * addressOfIndex j)) = wc j)
    (outs : List (List UInt8)) (c : ℕ)
    (hm : ∀ j, c ≤ j → j < c + outs.length → wc j ≤ wc (j + 1)) :
    kidClaims (kidsR T d L dl₀ tx ts outs c) ≤ tx.1.size + ts.1.size := by
  have h := kidClaims_kidsR_le T d L dl₀ tx ts hx hs wc hwc outs c hm
  have h1 := lowerBound_le_hi tx.1 (wc (c + outs.length)) tx.1.size 0 tx.1.size (Nat.sub_zero _)
    (Nat.zero_le _)
  have h2 := lowerBound_le_hi ts.1 (wc (c + outs.length)) ts.1.size 0 ts.1.size (Nat.sub_zero _)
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
    cursorLenR d dl₀ ((fwList d L fo (siteList T.verifySubWords 22)).toArray.getD 2 0)
        ((fwList d L fo (siteList T.verifySubWords 22)).toArray.getD 3 0) ≤
      (vsPiR T W d L dl₀ fo).scalars.length := by
  simp only [vsPiR, List.length_append, length_wordsFromR]
  omega

/-- What the bounds need of what a child's frame read: at most `8192` scalars and `362` openings,
their leaves of at most `128` words, their positions below `2^64`. -/
structure KidFit (r : Protocol.Compile.Read) : Prop where
  scalars : r.scalars.length ≤ 8192
  count : openCount r.openings ≤ 362
  openings : OpeningsFit r.openings

/-- A child's bound, but the fallback logarithm: its `verify_sub` call's words and frame, its
read, its skeleton, its walk over `362` openings. -/
abbrev kidOutM : ℕ := 1930000000

theorem length_kidOutsK {κ : ℕ} (T : CellTabs) (W : Fast.WhirTabs) (n : ℕ) (d : Dict)
    (L : MemoryImage κ) (dl₀ : K → Option ℕ) :
    ∀ k c, (kidOutsK T W n d L dl₀ k c).length = k
  | 0, _ => rfl
  | k + 1, c => congrArg (· + 1) (length_kidOutsK T W n d L dl₀ k (c + 1))

variable {d : Dict} {κ : ℕ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {Dl : ℕ} in
/-- **The walks of children `c, c + 1, …`, `k` of them**: each child's read and walk. -/
theorem kidOutsK_price_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    {W : Fast.WhirTabs} (hW : WhirOK W 416486896 36741) (L : MemoryImage κ) {n : ℕ}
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
    have e8 := Nat.mul_le_mul_right (1074 + 1100) e4
    rw [kidOutsKC.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    rw [Nat.succ_mul]
    unfold kidOutM at ih ⊢
    generalize k * (1930000000 + Dl) = Y at *
    generalize openCount (vsPiR T W d L dl₀
      (frR d (fn_idx% verify_sub) (subArgsR T d L c) [])).openings = N at *
    bound_ops
    link_norm
    omega

/-! ## The readers -/

/-- The readers' price per memory word. -/
abbrev readersWord : ℕ := 6400000

/-- The readers' constant price. -/
abbrev readersConst : ℕ := 32600000000

/-- **On a valid execution, what each child's frame read fits**: the deferring verifier accepts
it. -/
theorem kidFit_replayDict (hv : ValidExecution guestProgram input t) {c : ℕ}
    (hc : c < gLogR (replayDict t) dlFallback (mw cellTabs (replayDict t) t.memory 6)) :
    KidFit (vsPiR cellTabs Fast.whirTabs (replayDict t) t.memory dlFallback
      (frR (replayDict t) (fn_idx% verify_sub) (subArgsR cellTabs (replayDict t) t.memory c) [])) := by
  obtain ⟨h1, h2, h3⟩ := kidRead_valid (fresh_empty tagLanes) (fresh_empty tagEntries)
    Fast.discreteLog_discreteLogSpec hv hc
  exact ⟨h1, h2, h3⟩

/-- **The readers' prices on a valid execution**, the fallback logarithm priced at most `Dl`, the
children's walks from a bytecode's length `n`. -/
theorem readers_le (hv : ValidExecution guestProgram input t) (pdl₀ : K → ℕ) {Dl : ℕ}
    (hdl : ∀ x, pdl₀ x ≤ Dl) {n : ℕ} (hn : n < 2 ^ 64) :
    decIvRC.price cellTabs (replayDict t) t.memory +
        decStmtRC.price cellTabs (replayDict t) t.memory dlFallback pdl₀ +
        kidOutsKC.price cellTabs Fast.whirTabs n (replayDict t) t.memory dlFallback pdl₀
          (gLogR (replayDict t) dlFallback (mw cellTabs (replayDict t) t.memory 6)) 0 +
        decWitRC.price cellTabs (replayDict t) t.memory dlFallback pdl₀
          (kidOutsK cellTabs Fast.whirTabs n (replayDict t) t.memory dlFallback
            (gLogR (replayDict t) dlFallback (mw cellTabs (replayDict t) t.memory 6)) 0) ≤
      readersConst + 58 * Dl + readersWord * 2 ^ t.logMemorySize := by
  have hκ := logMemorySize_le hv
  have hR := readOK_replayDict hv hdl
  have hT := cellTabs_small
  have hW := whirTabs_ok
  have hc := counts_valid hv
  have hM : 2 ^ t.logMemorySize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hκ
  have hraw := raws_le_slots hv
  rw [← gLogR_replayDict hv 0, ← gLogR_replayDict hv 3, ← gLogR_replayDict hv 22,
    ← gLogR_replayDict hv 23, ← gLogR_replayDict hv 2, ← gLogR_replayDict hv 5,
    ← gLogR_replayDict hv 6] at hc
  rw [← gLogR_replayDict hv 22, ← gLogR_replayDict hv 23, ← gLogR_replayDict hv 2,
    ← gLogR_replayDict hv 5] at hraw
  obtain ⟨hs03, hs2223, hs2, hs5, hs6⟩ := hc
  -- the IV, the statement
  have e1 := decIvR_le (hR t.memory) hT.main
  have e2 := decStmtR_le (hR t.memory) hT.main
  -- the regions, every mark off the lane table
  have hrg := regionsR_le (hR t.memory) hT.main (cM := 306) fun x hx ↦ by
    obtain ⟨k, -, hk⟩ := marksR_words_lane hv (powsOK_replayDict hv)
      (by have : 2 ^ max t.logMemorySize 19 ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega)
            (by omega)
          omega)
      (Nat.pow_le_pow_right (by omega) (le_max_left _ _)) Fast.discreteLog_discreteLogSpec x hx
    exact dlRC_le_hit (replayOK_replayDict hv).lanes dlFallback hk
  -- the children's walks
  have hlen := length_kidOutsK cellTabs Fast.whirTabs n (replayDict t) t.memory dlFallback
    (gLogR (replayDict t) dlFallback (mw cellTabs (replayDict t) t.memory 6)) 0
  have ek := kidOutsK_price_le hR hT hW t.memory hn
    (gLogR (replayDict t) dlFallback (mw cellTabs (replayDict t) t.memory 6)) 0 (by omega)
    fun c' _ hc' ↦ kidFit_replayDict hv (by omega)
  have e3 := decWit_le hR hT t.memory
    (kidOutsK cellTabs Fast.whirTabs n (replayDict t) t.memory dlFallback
      (gLogR (replayDict t) dlFallback (mw cellTabs (replayDict t) t.memory 6)) 0)
    (by rw [hlen]; omega) hrg
  -- the witness's sizes
  have hk : kidClaims (kidsR cellTabs (replayDict t) t.memory dlFallback
      (regionsR cellTabs (replayDict t) t.memory dlFallback).1
      (regionsR cellTabs (replayDict t) t.memory dlFallback).2
      (kidOutsK cellTabs Fast.whirTabs n (replayDict t) t.memory dlFallback
        (gLogR (replayDict t) dlFallback (mw cellTabs (replayDict t) t.memory 6)) 0) 0) ≤
        (regionsR cellTabs (replayDict t) t.memory dlFallback).1.1.size +
          (regionsR cellTabs (replayDict t) t.memory dlFallback).2.1.size := by
    exact kidClaims_le_size cellTabs (replayDict t) t.memory dlFallback
      (regionsR cellTabs (replayDict t) t.memory dlFallback).1
      (regionsR cellTabs (replayDict t) t.memory dlFallback).2
      (regionR_ascends _ _ _) (regionR_ascends _ _ _) _ (fun j ↦ rfl) _ 0
      fun j _ hj ↦ by
        rw [hlen] at hj
        rw [gLogR_cell_replayDict hv, gLogR_cell_replayDict hv]
        exact written_mono hv (by rw [← gLogR_replayDict hv 6]; omega)
  have hz1 : (regionsR cellTabs (replayDict t) t.memory dlFallback).1.1.size =
      gLogR (replayDict t) dlFallback (mw cellTabs (replayDict t) t.memory 22) := by
    simp only [regionsR, size_regionR]
  have hz2 : (regionsR cellTabs (replayDict t) t.memory dlFallback).2.1.size =
      gLogR (replayDict t) dlFallback (mw cellTabs (replayDict t) t.memory 23) := by
    simp only [regionsR, size_regionR]
  rw [hz1, hz2] at hk
  simp only [decWitR, length_rawXmssR, length_rawSphincsR, hlen] at e3
  generalize kidClaims (kidsR cellTabs (replayDict t) t.memory dlFallback
    (regionsR cellTabs (replayDict t) t.memory dlFallback).1
    (regionsR cellTabs (replayDict t) t.memory dlFallback).2
    (kidOutsK cellTabs Fast.whirTabs n (replayDict t) t.memory dlFallback
      (gLogR (replayDict t) dlFallback (mw cellTabs (replayDict t) t.memory 6)) 0) 0) = kc at *
  generalize 2 ^ t.logMemorySize = M at *
  generalize gLogR (replayDict t) dlFallback (mw cellTabs (replayDict t) t.memory 22) = nx at *
  generalize gLogR (replayDict t) dlFallback (mw cellTabs (replayDict t) t.memory 23) = ns at *
  generalize gLogR (replayDict t) dlFallback (mw cellTabs (replayDict t) t.memory 6) = nk at *
  generalize gLogR (replayDict t) dlFallback (mw cellTabs (replayDict t) t.memory 2) = n2 at *
  generalize gLogR (replayDict t) dlFallback (mw cellTabs (replayDict t) t.memory 5) = n5 at *
  generalize gLogR (replayDict t) dlFallback (mw cellTabs (replayDict t) t.memory 0) +
    gLogR (replayDict t) dlFallback (mw cellTabs (replayDict t) t.memory 3) = n03 at *
  have hB : (nx + ns).log2 + 1 ≤ 30 := by
    by_cases hz : nx + ns = 0
    · rw [hz]; simp
    · have := (Nat.log2_lt hz (k := 30)).2 (by omega)
      omega
  generalize (nx + ns).log2 + 1 = B at *
  have p1 := Nat.mul_le_mul_left (nx + ns)
    (show 1074 + 306 + 1800 * B + 8100 ≤ 63480 by omega)
  have p2 := Nat.mul_le_mul hs6 (show nx + ns ≤ M by omega)
  have p3 := Nat.mul_le_mul_right (903000 + 2 * Dl) hs6
  have p5 := Nat.mul_le_mul_right (kidOutM + Dl) hs6
  have p4 := Nat.mul_le_mul_left (6 * 1074 + 46600) (show n03 ≤ M by omega)
  rw [Nat.mul_comm n03] at e2
  unfold readersConst readersWord kidOutM at *
  omega

end

end LeanVM.Ram.Price.Dec
