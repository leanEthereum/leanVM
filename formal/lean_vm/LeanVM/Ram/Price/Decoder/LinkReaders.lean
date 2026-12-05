module

public import LeanVM.Ram.Price.Decoder.LinkSigsWit
public import LeanVM.Ram.Price.Decoder.LinkWhirProof
public import LeanVM.Ram.Price.Decoder.LinkWhirCover
public import LeanVM.Ram.Price.Decoder.LinkReplay
public import LeanVM.Guest.DecodeR.Counts
public import LeanVM.Guest.Child.Reads
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«main»

/-!
# The decoder's readers within their bounds

The fast decoder's readers, compiled (the IV `decIvRC`, the statement `decStmtRC`, the witness
`decWitRC`), on the dictionary the replay of a valid execution of the guest leaves
(`replayDict`), the fallback logarithm priced at most `Dl`. **`readers_le`**: together at most
`readersConst + 58·Dl + readersWord·2^κ`, `2^κ` the memory's words:

* the replay keeps the tables (`ReplayOK.replay`), so a word costs `1074`, a logarithm `306` and
  the fallback's price (`readOK_replayDict`);
* the counts `main` declares are below `2^κ`, at most `16` children (`counts_valid`), each
  scheme's raw signatures at most its slots (`raws_le_slots`), and the children's claims together
  at most the regions' slots, `main`'s running counts rising (`written_mono`,
  `kidClaims_kidsR_le`);
* every mark's logarithm is the lane table's (`marksR_words_lane`), so the regions cost no
  fallback a slot;
* each child's cursor is at most its proof's stream (`cursorLenR_le_stream`), at most `8192`
  words: the decoding explains the input (`guest_knowledge`), so the deferring verifier accepts
  each child's proof (`stream_le_of_verifyDeferred`).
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

/-- **The children's claims together**: on running counts `wc` that rise, children `c, …` claim
the regions' slots whose marks lie between the count before the first and after the last, each
slot once. -/
theorem kidClaims_kidsR_le {κ : ℕ} (T : CellTabs) (W : Fast.WhirTabs) (d : Dict)
    (L : MemoryImage κ) (dl₀ : K → Option ℕ) (tx ts : Array ℕ × Array ℕ)
    (hx : Fast.Ascends tx.1) (hs : Fast.Ascends ts.1) (wc : ℕ → ℕ)
    (hwc : ∀ j, gLogR d dl₀ (wordR d L ((mw T d L (val% «main» "written")).limb 0 * addressOfIndex j)) = wc j) :
    ∀ n c, (∀ j, c ≤ j → j < c + n → wc j ≤ wc (j + 1)) →
      kidClaims (kidsR T W d L dl₀ tx ts n c) + Fast.lowerBound tx.1 (wc c) 0 tx.1.size +
          Fast.lowerBound ts.1 (wc c) 0 ts.1.size ≤
        Fast.lowerBound tx.1 (wc (c + n)) 0 tx.1.size +
          Fast.lowerBound ts.1 (wc (c + n)) 0 ts.1.size
  | 0, c, _ => by simp [kidsR, kidClaims]
  | n + 1, c, hm => by
    have ih := kidClaims_kidsR_le T W d L dl₀ tx ts hx hs wc hwc n (c + 1)
      fun j h1 h2 ↦ hm j (by omega) (by omega)
    have h0 := hm c le_rfl (by omega)
    have m1 := lowerBound_mono hx h0
    have m2 := lowerBound_mono hs h0
    have m3 := lowerBound_mono hs (Nat.le_add_right (wc c) (Fast.countIn tx.1 (wc c) (wc (c + 1))))
    simp only [kidsR, kidClaims, List.map_cons, List.sum_cons, decKidR, kidStmtR,
      length_xmssSlotsR, length_sphincsSlotsR, length_kidSlotsIn, hwc] at ih ⊢
    rw [show c + (n + 1) = c + 1 + n by omega]
    unfold Fast.countIn at *
    omega

/-- The children's claims together, the running counts rising: at most the regions' slots. -/
theorem kidClaims_le_size {κ : ℕ} (T : CellTabs) (W : Fast.WhirTabs) (d : Dict)
    (L : MemoryImage κ) (dl₀ : K → Option ℕ) (tx ts : Array ℕ × Array ℕ)
    (hx : Fast.Ascends tx.1) (hs : Fast.Ascends ts.1) (wc : ℕ → ℕ)
    (hwc : ∀ j, gLogR d dl₀ (wordR d L ((mw T d L (val% «main» "written")).limb 0 * addressOfIndex j)) = wc j)
    (n c : ℕ) (hm : ∀ j, c ≤ j → j < c + n → wc j ≤ wc (j + 1)) :
    kidClaims (kidsR T W d L dl₀ tx ts n c) ≤ tx.1.size + ts.1.size := by
  have h := kidClaims_kidsR_le T W d L dl₀ tx ts hx hs wc hwc n c hm
  have h1 := lowerBound_le_hi tx.1 (wc (c + n)) tx.1.size 0 tx.1.size (Nat.sub_zero _)
    (Nat.zero_le _)
  have h2 := lowerBound_le_hi ts.1 (wc (c + n)) ts.1.size 0 ts.1.size (Nat.sub_zero _)
    (Nat.zero_le _)
  omega

theorem size_regionR (ms : Array ℕ) (lo len : ℕ) : (regionR ms lo len).1.size = len := by
  have := (Fast.coverKeys_perm (fun s ↦ ms.getD (lo + s) 0) len).length_eq
  simp only [regionR, Fast.coverTable, List.size_toArray, List.length_map, Fast.regionPairs,
    List.length_range] at this ⊢
  exact this

theorem mem_kidsR {κ : ℕ} (T : CellTabs) (W : Fast.WhirTabs) (d : Dict) (L : MemoryImage κ)
    (dl₀ : K → Option ℕ) (tx ts : Array ℕ × Array ℕ) :
    ∀ n c₀ c, c₀ ≤ c → c < c₀ + n → decKidR T W d L dl₀ tx ts c ∈ kidsR T W d L dl₀ tx ts n c₀
  | 0, _, _, _, h => by omega
  | n + 1, c₀, c, h1, h2 => by
    rw [kidsR]
    rcases Nat.eq_or_lt_of_le h1 with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_kidsR T W d L dl₀ tx ts n (c₀ + 1) c (by omega) (by omega))

/-! ## A child's proof -/

/-- **A child's cursor is at most its proof's stream.** -/
theorem cursorLenR_le_stream {κ : ℕ} (T : CellTabs) (W : Fast.WhirTabs) (d : Dict)
    (L : MemoryImage κ) (dl₀ : K → Option ℕ) (fo : Option K) :
    cursorLenR d dl₀ ((fwList d L fo (siteList T.verifySubWords 20)).toArray.getD 2 0)
        ((fwList d L fo (siteList T.verifySubWords 20)).toArray.getD 3 0) ≤
      (vsPiR T W d L dl₀ fo).stream.length := by
  simp only [vsPiR, List.length_append, length_wordsFromR]
  omega

/-- **On a valid execution, each child's proof has at most `8192` words**: the decoding
explains the input, so the deferring verifier accepts it. -/
theorem stream_le_replayDict (hv : ValidExecution guestProgram input t) {c : ℕ}
    (hc : c < gLogR (replayDict t) dlFallback (mw cellTabs (replayDict t) t.memory 6)) :
    (vsPiR cellTabs Fast.whirTabs (replayDict t) t.memory dlFallback
      (frR (replayDict t) 19 (subArgsR cellTabs (replayDict t) t.memory c) [])).stream.length ≤
        8192 := by
  have hD : decodeSites Dict.empty dlFallback guestProgram t.memory t.stepCount =
      End.decode t.memory :=
    decodeSites_eq (fresh_empty tagLanes) (fresh_empty tagEntries)
      Fast.discreteLog_discreteLogSpec hv
  have hk : Node.ChildrenProven (bytecodeWords guestProgram) (End.decode t.memory).iv
      (End.decode t.memory).witness := (End.guest_knowledge input t hv).2.2.2.1
  rw [← hD] at hk
  have hmem : decKidR cellTabs Fast.whirTabs (replayDict t) t.memory dlFallback
      (regionsR cellTabs (replayDict t) t.memory dlFallback).1
      (regionsR cellTabs (replayDict t) t.memory dlFallback).2 c ∈
        (decodeSites Dict.empty dlFallback guestProgram t.memory t.stepCount).witness.children :=
    mem_kidsR _ _ _ _ _ _ _ _ 0 c (by omega) (by unfold replayDict at hc; omega)
  exact Child.stream_le_of_verifyDeferred (hk _ hmem)

/-! ## The readers -/

/-- The readers' price per memory word. -/
abbrev readersWord : ℕ := 3380000

/-- The readers' constant price. -/
abbrev readersConst : ℕ := 7970000000

/-- **The readers' prices on a valid execution**, the fallback logarithm priced at most `Dl`. -/
theorem readers_le (hv : ValidExecution guestProgram input t) (pdl₀ : K → ℕ) {Dl : ℕ}
    (hdl : ∀ x, pdl₀ x ≤ Dl) :
    decIvRC.price cellTabs (replayDict t) t.memory +
        decStmtRC.price cellTabs (replayDict t) t.memory dlFallback pdl₀ +
        decWitRC.price cellTabs Fast.whirTabs (replayDict t) t.memory dlFallback pdl₀ ≤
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
  -- each child's proof
  have hvs : ∀ c, c < gLogR (replayDict t) dlFallback (mw cellTabs (replayDict t) t.memory 6) →
      vsPiRC.price cellTabs Fast.whirTabs (replayDict t) t.memory dlFallback pdl₀
        (frR (replayDict t) 19 (subArgsR cellTabs (replayDict t) t.memory c) []) ≤
          8192 * (1074 + 1100) + 1074 * (46000 + 280) + (306 + Dl) + 329190695 + 600000 :=
    fun c hc ↦ by
      have h1 := vsPiR_le (hR t.memory) hT hW
        (frR (replayDict t) 19 (subArgsR cellTabs (replayDict t) t.memory c) [])
      have h3 := (cursorLenR_le_stream cellTabs Fast.whirTabs (replayDict t) t.memory dlFallback
        (frR (replayDict t) 19 (subArgsR cellTabs (replayDict t) t.memory c) [])).trans
          (stream_le_replayDict hv hc)
      exact h1.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ h3) _) _) _) _)
  have e3 := decWit_le hR hT (W := Fast.whirTabs) t.memory hvs hrg
  -- the witness's sizes
  have hk : kidClaims (kidsR cellTabs Fast.whirTabs (replayDict t) t.memory dlFallback
      (regionsR cellTabs (replayDict t) t.memory dlFallback).1
      (regionsR cellTabs (replayDict t) t.memory dlFallback).2
      (gLogR (replayDict t) dlFallback (mw cellTabs (replayDict t) t.memory 6)) 0) ≤
        (regionsR cellTabs (replayDict t) t.memory dlFallback).1.1.size +
          (regionsR cellTabs (replayDict t) t.memory dlFallback).2.1.size := by
    exact kidClaims_le_size cellTabs Fast.whirTabs (replayDict t) t.memory dlFallback
      (regionsR cellTabs (replayDict t) t.memory dlFallback).1
      (regionsR cellTabs (replayDict t) t.memory dlFallback).2
      (regionR_ascends _ _ _) (regionR_ascends _ _ _) _ (fun j ↦ rfl)
      (gLogR (replayDict t) dlFallback (mw cellTabs (replayDict t) t.memory 6)) 0
      fun j _ hj ↦ by
        rw [gLogR_cell_replayDict hv, gLogR_cell_replayDict hv]
        exact written_mono hv (by rw [← gLogR_replayDict hv 6]; omega)
  have hz1 : (regionsR cellTabs (replayDict t) t.memory dlFallback).1.1.size =
      gLogR (replayDict t) dlFallback (mw cellTabs (replayDict t) t.memory 22) := by
    simp only [regionsR, size_regionR]
  have hz2 : (regionsR cellTabs (replayDict t) t.memory dlFallback).2.1.size =
      gLogR (replayDict t) dlFallback (mw cellTabs (replayDict t) t.memory 23) := by
    simp only [regionsR, size_regionR]
  rw [hz1, hz2] at hk
  simp only [decWitR, length_kidsR, length_rawXmssR, length_rawSphincsR] at e3
  generalize kidClaims (kidsR cellTabs Fast.whirTabs (replayDict t) t.memory dlFallback
    (regionsR cellTabs (replayDict t) t.memory dlFallback).1
    (regionsR cellTabs (replayDict t) t.memory dlFallback).2
    (gLogR (replayDict t) dlFallback (mw cellTabs (replayDict t) t.memory 6)) 0) = kc at *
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
  have p3 := Nat.mul_le_mul_right (903000 + 2 * Dl +
    (8192 * (1074 + 1100) + 1074 * (46000 + 280) + (306 + Dl) + 329190695 + 600000)) hs6
  have p4 := Nat.mul_le_mul_left (4 * 1074 + 14600) (show n03 ≤ M by omega)
  rw [Nat.mul_comm n03] at e2
  unfold readersConst readersWord
  omega

end

end LeanVM.Ram.Price.Dec
