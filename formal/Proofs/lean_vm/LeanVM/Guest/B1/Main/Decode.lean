/-
  LeanVM.Guest.B1.Main.Decode

  The decoders of `main`'s witness against the claim tables' marks: the marks, the running
  counts, the child of a mark, the slot of a mark, a segment's count in a region.
-/

module

public import LeanVM.Guest.B1.Main.World
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Guest.B1.Main.Basic

/-!
# The decoders, read off the claim tables' marks

With the claim tables covered (`Writers` of `writers`, every slot its writer's, `Writers.onto`):
`markOf` is the mark of the slot's writer (`markAt_sl`), `countOf` the base `a c` (`countOf_eq`),
a list's slots in a region (`kidSlots_eq`: its count, and by slot or by mark its slots), so child `c`'s
list of region `r` is its records' (`kid_writer`, `kid_slots`), and its statement, its three lists each in its
region, is its records' (`kidStmt_eq`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

variable {C : CallRel}

variable {rd : Reader} {σ : Val} {K : ℕ → KidRec} {sl : ℕ → ℕ}

/-! ## Counts -/

theorem lg_eq_gLog (σ : Val) (v : ℕ) : lg σ v = gLog (σ (.n v)) := by unfold lg; rfl

/-- The region sizes the decoders read are the regions'. -/
theorem slots_eq (MF : MainFacts C rd σ) : lxSlots σ = LXS σ ∧ lsSlots σ = LSS σ ∧ pcSlots σ = LPS σ := by
  have hT := MF.total.2
  unfold lxSlots lsSlots pcSlots
  rw [MF.lxs, MF.lss, MF.pcs]
  exact ⟨gLog_gen_pow (by omega), gLog_gen_pow (by omega), gLog_gen_pow (by omega)⟩

theorem nKids_eq (σ : Val) : nKids σ = lg σ 10 := by unfold nKids; rw [lg_eq_gLog]

theorem nRawX_eq (σ : Val) : nRawX σ = lg σ 2 := by unfold nRawX; rw [lg_eq_gLog]
theorem nRawS_eq (σ : Val) : nRawS σ = lg σ 5 := by unfold nRawS; rw [lg_eq_gLog]
theorem nRawP_eq (σ : Val) : nRawP σ = lg σ 8 := by unfold nRawP; rw [lg_eq_gLog]
theorem nDirect_eq (σ : Val) : nDirect σ = lg σ 11 := by unfold nDirect; rw [lg_eq_gLog]
theorem nMerge_eq (σ : Val) : nMerge σ = lg σ 9 := by unfold nMerge; rw [lg_eq_gLog]

theorem countOf_eq (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 10, KidOk C rd σ c (K c)) {c : ℕ}
    (hc : c ≤ lg σ 10) : countOf rd σ c = (segsOf σ K).a c := by
  have hb := a_lt MF hK hc
  unfold countOf
  rw [cellAt_eq_memAt, memAt_of_load (written_eq MF hK c hc), gLog_mark (by omega)]

/-! ## The marks -/

theorem markOf_eq (MF : MainFacts C rd σ) (s : ℕ) :
    markOf rd σ s = markAt rd (σ (.n (val% «main» "lx_table"))) (σ (.n (val% «main» "lean_sphincs_table")))
      (σ (.n (val% «main» "pc_table"))) (LXS σ) (LSS σ) s := by
  unfold markOf markAt; rw [(slots_eq MF).1, (slots_eq MF).2.1]

/-! ## A list's slots in a region -/

/-- **A list's slots read off a region**: `n` claims at slots `f j` of the region `[lo, lo + len)`
with marks `a + j`, or all `a` along a gap walk (`mono`, the slots increasing), the only slots of
the region with marks in `[a, b)`: the region's count of `[a, b)` is `n`, and `kidSlots` reads
the slots `f j` in order. -/
theorem kidSlots_eq {lo len a b n : ℕ} {mono : Bool} (f : ℕ → ℕ)
    (hf : ∀ j < n, f j < len ∧ markOf rd σ (lo + f j) = a + (if mono then 0 else j))
    (hinj : ∀ i < n, ∀ j < n, f i = f j → i = j)
    (hmono : mono = true → ∀ i j, i < j → j < n → f i < f j) (hab : a + n ≤ b)
    (hall : ∀ s < len, a ≤ markOf rd σ (lo + s) → markOf rd σ (lo + s) < b → ∃ j < n, f j = s) :
    segCount rd σ lo len a b = n ∧ kidSlots rd σ lo len a b = (List.range n).map f := by
  have hcount : segCount rd σ lo len a b = n := by
    unfold segCount
    refine filter_card f (fun j hj => ⟨(hf j hj).1, ?_⟩) hinj (fun s hs hP => ?_)
    · rw [(hf j hj).2]; simp only [decide_eq_true_eq]; split <;> omega
    · simp only [decide_eq_true_eq] at hP; exact hall s hs hP.1 hP.2
  refine ⟨hcount, ?_⟩
  unfold kidSlots
  rw [hcount]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    split
    · unfold segCount at hcount; exact List.eq_nil_of_length_eq_zero hcount
    · rfl
  -- the filter's slots, in order, when the slots increase
  have hfilt : (∀ i j, i < j → j < n → f i < f j) →
      ((List.range len).filter fun s => decide (a ≤ markOf rd σ (lo + s) ∧
        markOf rd σ (lo + s) < b)) = (List.range n).map f := by
    intro hm
    refine filter_eq_map f (fun j hj => ⟨(hf j hj).1, ?_⟩) hm (fun s hs hP => ?_)
    · rw [(hf j hj).2]; simp only [decide_eq_true_eq]; split <;> omega
    · simp only [decide_eq_true_eq] at hP; exact hall s hs hP.1 hP.2
  cases mono with
  | true =>
    -- every slot holds `a`
    have hfirst : segCount rd σ lo len a (a + 1) = n := by
      unfold segCount
      refine filter_card f (fun j hj => ⟨(hf j hj).1, ?_⟩) hinj (fun s hs hP => ?_)
      · rw [(hf j hj).2]; simp
      · simp only [decide_eq_true_eq] at hP; exact hall s hs hP.1 (by omega)
    rw [ite_pos' hfirst]
    exact hfilt (hmono rfl)
  | false =>
    split
    · -- one claim
      rename_i hfirst
      have h1 : segCount rd σ lo len a (a + 1) = 1 := by
        unfold segCount
        refine filter_card f (fun j hj => ?_) (fun i hi j hj _ => by omega)
          (fun s hs hP => ?_)
        · obtain rfl : j = 0 := by omega
          refine ⟨(hf 0 hn).1, ?_⟩
          rw [(hf 0 hn).2]; simp
        · simp only [decide_eq_true_eq] at hP
          obtain ⟨j, hj, rfl⟩ := hall s hs hP.1 (by omega)
          have := (hf j hj).2
          simp only [Bool.false_eq_true, ↓reduceIte] at this
          exact ⟨0, by omega, by congr 1; omega⟩
      exact hfilt fun i j hij hj => by omega
    · -- by mark
      refine List.map_congr_left fun j hj => ?_
      have hj := List.mem_range.mp hj
      unfold slotOf
      refine find_unique (hf j hj).1 ?_ (fun t ht hp => ?_)
      · have := (hf j hj).2
        simp only [Bool.false_eq_true, ↓reduceIte] at this
        simp [this]
      · simp only [decide_eq_true_eq] at hp
        obtain ⟨j', hj', rfl⟩ := hall t ht (by omega) (by omega)
        have := (hf j' hj').2
        simp only [Bool.false_eq_true, ↓reduceIte] at this
        rw [show j' = j by omega]

/-! ## A child's statement -/

section Kid

variable {rx rs rp : ℕ → ℕ}

/-- The writer of a slot of region `r`, its mark in child `c`'s segment: an entry of the child's list of
region `r`. -/
theorem kid_writer (hW : MainWriters rd σ K rx rs rp) {c r s : ℕ} (hc : c < lg σ 10) (hr : r ≤ 2)
    (hs : s < byRegion (LXS σ) (LSS σ) (LPS σ) r)
    (h1 : (segsOf σ K).a c ≤ markAt rd (σ (.n (val% «main» "lx_table"))) (σ (.n (val% «main» "lean_sphincs_table")))
      (σ (.n (val% «main» "pc_table"))) (LXS σ) (LSS σ) (regionLo (LXS σ) (LSS σ) r + s))
    (h2 : markAt rd (σ (.n (val% «main» "lx_table"))) (σ (.n (val% «main» "lean_sphincs_table")))
      (σ (.n (val% «main» "pc_table"))) (LXS σ) (LSS σ) (regionLo (LXS σ) (LSS σ) r + s) <
        (segsOf σ K).a (c + 1)) :
    ∃ j < (K c).len r, (K c).slot r j = s := by
  have hend := regionLo_end (X := LXS σ) (Y := LSS σ) (Z := LPS σ) hr
  obtain ⟨m, hm, hsm⟩ := hW.onto (regionLo (LXS σ) (LSS σ) r + s) (by omega)
  rw [← hsm, markAt_sl hW hm] at h1 h2
  -- the writer is an entry of the child's, of the slot's region
  obtain ⟨r', hr', j, hj, rfl⟩ := (segsOf σ K).entry_of_wmark (by rw [hW.total]; exact hm) hc h1 h2
  have hreg : r' = r := by
    have := (hW.reg _ hm).unique ⟨by omega, by omega⟩ (region_le _ _) hr
    rwa [((segsOf σ K).entry hc hr' hj).2] at this
  subst hreg
  have := slOf_kid (σ := σ) (K := K) (rx := rx) (rs := rs) (rp := rp) hc hr' hj
  exact ⟨j, hj, by omega⟩

/-- **Child `c`'s list of region `r`, read off the region's marks**: the region's count of the list's marks
is the list's length, and `kidSlots` reads the list's slots in order. -/
theorem kid_slots (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 10, KidOk C rd σ c (K c))
    (hW : MainWriters rd σ K rx rs rp) {c r : ℕ} (hc : c < lg σ 10) (hr : r ≤ 2) :
    segCount rd σ (regionLo (LXS σ) (LSS σ) r) (byRegion (LXS σ) (LSS σ) (LPS σ) r) ((segsOf σ K).lo c r)
        ((segsOf σ K).a (c + 1)) = (K c).len r ∧
      kidSlots rd σ (regionLo (LXS σ) (LSS σ) r) (byRegion (LXS σ) (LSS σ) (LPS σ) r) ((segsOf σ K).lo c r)
        ((segsOf σ K).a (c + 1)) = (List.range ((K c).len r)).map ((K c).slot r) := by
  obtain ⟨hlo1, hlo2⟩ := (segsOf σ K).lo_le c hr
  have hmk : ∀ s, markOf rd σ s = markAt rd (σ (.n (val% «main» "lx_table"))) (σ (.n (val% «main» "lean_sphincs_table")))
      (σ (.n (val% «main» "pc_table"))) (LXS σ) (LSS σ) s := fun s => markOf_eq MF s
  refine kidSlots_eq (mono := (K c).mono r) ((K c).slot r) (fun j hj => ?_) (fun i hi j hj h => ?_)
    (fun hm _ _ hij hj => ((hK c hc).list r hr).slot_mono hm hij hj) hlo2 (fun s hs h1 h2 => ?_)
  · -- entry `j`'s slot holds its mark
    refine ⟨(kid_w MF hK hc hr hj).slot_lt, ?_⟩
    rw [hmk, ← slOf_kid (rx := rx) (rs := rs) (rp := rp) hc hr hj, markAt_sl hW (kid_lt MF hK hc hr hj),
      (segsOf σ K).wmark_entry hc hr hj, segsOf_mono]
    split <;> simp
  · -- no two entries share a slot
    have := hW.inj _ (kid_lt MF hK hc hr hi) _ (kid_lt MF hK hc hr hj)
      (by rw [slOf_kid hc hr hi, slOf_kid hc hr hj, h])
    omega
  · -- a slot of the region with a mark of the list is an entry's
    rw [hmk] at h1 h2
    exact kid_writer hW hc hr hs (le_trans hlo1 h1) h2

/-- **Child `c`'s statement, read off the marks**, is its records'. -/
theorem kidStmt_eq (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 10, KidOk C rd σ c (K c))
    (hW : MainWriters rd σ K rx rs rp) {c : ℕ}
    (hc : c < lg σ 10) :
    kidStmt rd σ c =
      ⟨⟨(List.range ((K c).len 0)).map fun j => xmssAt rd (σ (.n (val% «main» "lx_table"))) ((K c).slot 0 j),
        (List.range ((K c).len 1)).map fun j =>
          sphincsAt rd (σ (.n (val% «main» "lean_sphincs_table"))) ((K c).slot 1 j),
        (List.range ((K c).len 2)).map fun j => leanPcsAt rd (σ (.n (val% «main» "pc_table"))) ((K c).slot 2 j),
        daDigestAt rd σ c⟩,
       deferOfCells (readCells rd (σ (.n (val% «main» "child_carried")) * gen ^ (24 * c)) 24)⟩ := by
  obtain ⟨hnx, hX⟩ := kid_slots MF hK hW hc (r := 0) (by omega)
  obtain ⟨hns, hS⟩ := kid_slots MF hK hW hc (r := 1) (by omega)
  obtain ⟨-, hP⟩ := kid_slots MF hK hW hc (r := 2) (by omega)
  obtain ⟨eX, eS, eP⟩ := slots_eq MF
  simp only [regionLo_eq, byRegion_eq, segsOf_lo] at hnx hX hns hS hP
  unfold kidStmt
  simp only [countOf_eq MF hK (show c ≤ lg σ 10 by omega),
    countOf_eq MF hK (show c + 1 ≤ lg σ 10 by omega), eX, eS, eP, hnx, hns, hX, hS, hP, List.map_map]
  rfl

end Kid

end
end LeanVM.Guest.B1.Main
