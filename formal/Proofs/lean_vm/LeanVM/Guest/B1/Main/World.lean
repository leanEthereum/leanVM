/-
  LeanVM.Guest.B1.Main.World

  `main`'s run as the claim tables' writers: the segments of the marks, the running counts as
  their bases, the writers in their regions, and the bijection.
-/

module

public import LeanVM.Guest.B1.Main.Kids
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Core.Value.Bits

/-!
# `main`'s claim tables, covered

From `MainFacts` and the children's records (`KidOk`): the segments (`segsOf`), the running
counts `written[c] = MARK · g^(a c)` (`written_eq`), the writers' offsets, each in its region's table (`pOf`: the raw
checks' chosen, `raw_slots`; a child's entries' its records'), their windows (`windows`), and their slots on the tables'
line (`slOf`, `writers`). The three regions are the leanXMSS slots, then the leanSPHINCS slots, then the leanPCS slots
(`LXS`, `LSS`, `LPS`), and the lemmas are stated once over a region `r ≤ 2`.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

variable {C : CallRel}

/-- The segments of `main`'s marks: the leanPCS region's raw writers are the raw statement, then the merge. -/
noncomputable def segsOf (σ : Val) (K : ℕ → KidRec) : Segs :=
  ⟨byRegion (lg σ 2) (lg σ 5) (lg σ 8 + lg σ 9), lg σ 10, fun c => (K c).len, fun c => (K c).mono⟩

variable {rd : Reader} {σ : Val} {K : ℕ → KidRec}

theorem segsOf_raws : (segsOf σ K).raws = lg σ 2 + lg σ 5 + lg σ 8 + lg σ 9 := (Nat.add_assoc _ _ _).symm
theorem segsOf_mono (c r : ℕ) : (segsOf σ K).mono c r = (K c).mono r := rfl

theorem segsOf_succ (c : ℕ) :
    (segsOf σ K).a (c + 1) = (segsOf σ K).a c + ((K c).len 0 + (K c).len 1 + (K c).len 2) := rfl

/-- The regions' first raw writers. -/
theorem segsOf_rawLo : (segsOf σ K).rawLo 0 = 0 ∧ (segsOf σ K).rawLo 1 = lg σ 2 ∧
    (segsOf σ K).rawLo 2 = lg σ 2 + lg σ 5 := ⟨rfl, rfl, rfl⟩

/-- A child's three lists' first writers. -/
theorem segsOf_lo (c : ℕ) : (segsOf σ K).lo c 0 = (segsOf σ K).a c ∧
    (segsOf σ K).lo c 1 = (segsOf σ K).a c + (K c).len 0 ∧
    (segsOf σ K).lo c 2 = (segsOf σ K).a c + (K c).len 0 + (K c).len 1 :=
  ⟨rfl, rfl, (Nat.add_assoc _ _ _).symm⟩

/-- The region sizes: leanXMSS slots, leanSPHINCS slots, leanPCS slots. -/
noncomputable abbrev LXS (σ : Val) : ℕ := lg σ 0 + lg σ 1
noncomputable abbrev LSS (σ : Val) : ℕ := lg σ 3 + lg σ 4
noncomputable abbrev LPS (σ : Val) : ℕ := lg σ 6 + lg σ 7

/-- The region sizes, in the counts. -/
theorem regions_eq (σ : Val) :
    LXS σ = lg σ 0 + lg σ 1 ∧ LSS σ = lg σ 3 + lg σ 4 ∧ LPS σ = lg σ 6 + lg σ 7 :=
  ⟨rfl, rfl, rfl⟩

/-- The tables hold fewer than `2^32` slots. -/
theorem total_lt (MF : MainFacts C rd σ) : LXS σ + LSS σ + LPS σ < 2 ^ 32 := MF.total.2

theorem a_le (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 10, KidOk C rd σ c (K c)) :
    ∀ c ≤ lg σ 10, (segsOf σ K).a c ≤ 2 ^ 34 + c * 2 ^ 34 := by
  intro c
  induction c with
  | zero =>
    intro _
    have h2 := (MF.counts 2 (by simp)).2
    have h5 := (MF.counts 5 (by simp)).2
    have h8 := (MF.counts 8 (by simp)).2
    have h9 := MF.mergeOne.2
    rw [Segs.a.eq_1, segsOf_raws]
    omega
  | succ c ih =>
    intro hc
    have := ih (by omega)
    have b := (hK c (by omega)).bounds
    have b0 := b 0 (by omega)
    have b1 := b 1 (by omega)
    have b2 := b 2 (by omega)
    rw [segsOf_succ]
    omega

/-- **The running counts**: `written[c] = MARK · g^(a c)`. -/
theorem written_eq (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 10, KidOk C rd σ c (K c)) :
    ∀ c ≤ lg σ 10, LoadHolds rd (σ (.n (val% «main» "written"))) c (markE * gen ^ (segsOf σ K).a c) := by
  intro c
  induction c with
  | zero => intro _; rw [Segs.a.eq_1, segsOf_raws]; exact MF.written0
  | succ c ih =>
    intro hc
    have hk := hK c (by omega)
    have hb := loadHolds_unique hk.base (ih (by omega))
    have := hk.next
    rw [hb, ← pow_add, ← pow_add, mul_assoc, ← pow_add] at this
    rw [segsOf_succ]
    exact this

/-- **The last running count is the number of slots.** -/
theorem a_total (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 10, KidOk C rd σ c (K c)) :
    (segsOf σ K).a (lg σ 10) = LXS σ + LSS σ + LPS σ := by
  have hT := total_lt MF
  have h2 := MF.writtenN
  rw [MF.total.1] at h2
  have := loadHolds_unique (written_eq MF hK (lg σ 10) le_rfl) h2
  have hb := a_le MF hK (lg σ 10) le_rfl
  have hk9 := MF.kids.2
  have hb' : (segsOf σ K).a (lg σ 10) < 2 ^ 64 - 1 := by
    have : lg σ 10 * 2 ^ 34 ≤ 32 * 2 ^ 34 := Nat.mul_le_mul_right _ hk9
    omega
  refine gen_pow_inj hb' (by omega) ?_
  rw [gen_pow_eq_ofK, gen_pow_eq_ofK, ← (markE_limb _).1, ← (markE_limb _).1, this]

/-- **Every running count is below `2^32`**: at most the last. -/
theorem a_lt (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 10, KidOk C rd σ c (K c)) {c : ℕ}
    (hc : c ≤ lg σ 10) : (segsOf σ K).a c < 2 ^ 32 := by
  have h := (segsOf σ K).a_mono hc
  rw [a_total MF hK] at h
  have hT := total_lt MF
  omega

/-- `SlotFits` against a known number of slots: the window is inside. -/
theorem slotFits_le {b : E} {e M : ℕ} (hM : M < 2 ^ 33) (hb : b = gen ^ M) (h : SlotFits b e) :
    e + slotCells ≤ slotCells * M := by
  obtain ⟨L, hL, hbL, he⟩ := h
  rw [hb, ← pow_mul, mul_comm] at hbL
  have := gen_pow_inj (by simp only [slotCells]; omega) (by omega) hbL
  omega

/-- `AtMostLog` against a region's last slot: the window is inside, and the region is not empty. -/
theorem atMostLog_le {b : E} {e M : ℕ} (hM : M < 2 ^ 36) (hb : b * gen ^ slotCells = gen ^ M) (h : AtMostLog b e) :
    e + slotCells ≤ M := by
  obtain ⟨e', he', he, hbe⟩ := h
  rw [hbe, ← pow_add] at hb
  have := gen_pow_inj (by simp only [slotCells]; omega) (by omega) hb
  omega

/-! ## The raw checks' windows -/

/-- A claim's cells at the offset `o` of a table have zero top limbs. -/
theorem claimAt_tops {p : E} {o : ℕ} {cl : Claim} (hc : Canonical cl) (h : Sig.ClaimAt rd (p * gen ^ o) cl) :
    ∀ c < claimCells, ∃ w, LoadHolds rd p (o + c) w ∧ w.limb 2 = 0 := fun c hc' =>
  ⟨_, (loadHolds_mul_gen_pow _ _ _ _ _).mp (h c hc'), by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hc'), Option.getD_some]
    simpa using hc ⟨c, hc'⟩⟩

/-- The cells a leanPCS statement's check writes are cells of bytes: their top limbs are zero. -/
theorem leanPcsWritten_tops (st : LeanPcs.Statement) : ∀ x ∈ LeanPcs.leanPcsWritten st, x.limb 2 = 0 := by
  rw [LeanPcs.leanPcsWritten_eq]
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  rfl

/-- **The five claim cells of a leanPCS statement's own slot have zero top limbs**: the three its check
writes, and the two zeros its iteration writes. -/
theorem written_tops {p : E} {o : ℕ} {st : LeanPcs.Statement}
    (hr : ReadsAt rd (p * gen ^ o) (LeanPcs.leanPcsWritten st))
    (h3 : LoadHolds rd p (o + 3) 0) (h4 : LoadHolds rd p (o + 4) 0) :
    ∀ c < claimCells, ∃ x, LoadHolds rd p (o + c) x ∧ x.limb 2 = 0 := by
  have hl := LeanPcs.length_leanPcsWritten st
  intro c hc
  rcases (show c < 3 ∨ c = 3 ∨ c = 4 by simp only [claimCells] at hc; omega) with h | rfl | rfl
  · exact ⟨_, (loadHolds_mul_gen_pow _ _ _ _ _).mp (hr c (by omega)),
      leanPcsWritten_tops st _ (List.getElem_mem _)⟩
  · exact ⟨0, h3, limb_zero 2⟩
  · exact ⟨0, h4, limb_zero 2⟩

variable {wX : List E → LeanXmssClaim × LeanXmss.Signature} {wS : List E → LeanSphincsClaim × Sphincs.Signature}
  {wP : List E → List OpenedLeanPcsClaim} {wM : List E → List _root_.LeanPcs.ClaimHash × List _root_.LeanPcs.ClaimHash}

/-- **The raw checks' offsets** `rx`, `rs`, `rp`, each in its table: its window (`WindowAt`), holding its mark, and what
its check gives: the claim and signature (`wX`, `wS`), or the statement of `wP`'s claims in the slot's first three
cells, every opening proof accepted (`LeanPcs.LeanPcsStatementOut`); in the leanPCS region the raw statement's
offsets, then the merge's, whose call gives the merged statement of `wM`'s hashes (`LeanPcs.MergeOut`). -/
structure RawSlots (rd : Reader) (σ : Val) (wX : List E → LeanXmssClaim × LeanXmss.Signature)
    (wS : List E → LeanSphincsClaim × Sphincs.Signature) (wP : List E → List OpenedLeanPcsClaim)
    (wM : List E → List _root_.LeanPcs.ClaimHash × List _root_.LeanPcs.ClaimHash)
    (rx rs rp : ℕ → ℕ) : Prop where
  x : ∀ i < lg σ 2, WindowAt rd (σ (.n (val% «main» "lx_table"))) (LXS σ) (rx i) (markE * gen ^ i) ∧
    Sig.XmssOut rd (σ (.n (val% «main» "lx_table")) * gen ^ rx i) (wX (gen ^ i :: rawXArgs σ)).1
      (wX (gen ^ i :: rawXArgs σ)).2
  s : ∀ j < lg σ 5, WindowAt rd (σ (.n (val% «main» "lean_sphincs_table"))) (LSS σ) (rs j)
      (markE * gen ^ (lg σ 2 + j)) ∧
    Sig.SphincsOut rd (σ (.n (val% «main» "lean_sphincs_table")) * gen ^ rs j) (tabsW σ) (wS (gen ^ j :: rawSArgs σ)).1.1
      (wS (gen ^ j :: rawSArgs σ)).1.2 (wS (gen ^ j :: rawSArgs σ)).2
  pw : ∀ j < lg σ 8 + lg σ 9, WindowAt rd (σ (.n (val% «main» "pc_table"))) (LPS σ) (rp j)
      (markE * gen ^ (lg σ 2 + lg σ 5 + j))
  p : ∀ j < lg σ 8, LeanPcs.LeanPcsStatementOut rd (σ (.n (val% «main» "pc_table")) * gen ^ rp j)
      (wP [σ (.n (val% «main» "pc_table")) * gen ^ rp j, tabsW σ])
  m : ∀ j < lg σ 9, LeanPcs.MergeOut rd (σ (.n (val% «main» "pc_table")) * gen ^ rp (lg σ 8 + j))
      (σ (.n (val% «main» "pc_table"))) (σ (.n (val% «main» "pc_last_g"))) (σ (.n (val% «main» "child_marks_g")))
      (wM (mergeArgsAt σ (rp (lg σ 8 + j)))).1 (wM (mergeArgsAt σ (rp (lg σ 8 + j)))).2

/-- **The raw checks' windows**, from the raw loops' iterations and the checks' contracts. -/
theorem raw_slots (hm : MemOk rd) (MF : MainFacts C rd σ)
    (hX : ∀ args, C fn_idx% «main_loop3» args [] → RawXOut C rd args (wX args).1 (wX args).2)
    (hS : ∀ args, C fn_idx% «main_loop4» args [] → RawSOut C rd args (wS args).1 (wS args).2)
    (hP : ∀ slot, C fn_idx% «verify_lean_pcs_statement» [slot, tabsW σ] [] →
      LeanPcs.LeanPcsPre rd [slot, tabsW σ] → LeanPcs.LeanPcsStatementOut rd slot (wP [slot, tabsW σ]))
    (hM : ∀ slot table last marks, C fn_idx% «merge_lean_pcs_statements» [slot, table, last, marks, tabsW σ] [] →
      LeanPcs.MergePre rd [slot, table, last, marks, tabsW σ] →
      LeanPcs.MergeOut rd slot table last marks (wM [slot, table, last, marks, tabsW σ]).1
        (wM [slot, table, last, marks, tabsW σ]).2) :
    ∃ rx rs rp : ℕ → ℕ, RawSlots rd σ wX wS wP wM rx rs rp := by
  have hT := total_lt MF
  obtain ⟨eX, eS, eP⟩ := regions_eq σ
  have hx : ∀ i, i < lg σ 2 → ∃ o,
      WindowAt rd (σ (.n (val% «main» "lx_table"))) (LXS σ) o (markE * gen ^ i) ∧
      Sig.XmssOut rd (σ (.n (val% «main» "lx_table")) * gen ^ o) (wX (gen ^ i :: rawXArgs σ)).1
        (wX (gen ^ i :: rawXArgs σ)).2 := fun i hi => by
    obtain ⟨o, h1, h2, h3⟩ := rawX_of_out hm (hX _ (MF.rawx i hi)) _ _ _ rfl
    exact ⟨o, ⟨atMostLog_le (by simp only [slotCells]; omega) MF.lxl h1, h2,
      claimAt_tops (LeanXmssClaim.canonical_toClaim _) (claimAt_of_xmssOut h3)⟩, h3⟩
  have hs : ∀ j, j < lg σ 5 → ∃ o,
      WindowAt rd (σ (.n (val% «main» "lean_sphincs_table"))) (LSS σ) o (markE * gen ^ (lg σ 2 + j)) ∧
      Sig.SphincsOut rd (σ (.n (val% «main» "lean_sphincs_table")) * gen ^ o) (tabsW σ)
        (wS (gen ^ j :: rawSArgs σ)).1.1 (wS (gen ^ j :: rawSArgs σ)).1.2 (wS (gen ^ j :: rawSArgs σ)).2 :=
      fun j hj => by
    obtain ⟨o, h1, h2, h3⟩ := rawS_of_out hm (hS _ (MF.raws j hj))
    rw [MF.spm, mul_assoc, ← pow_add] at h2
    exact ⟨o, ⟨atMostLog_le (by simp only [slotCells]; omega) MF.lsl h1, h2,
      claimAt_tops (LeanSphincsClaim.canonical_toClaim _) (claimAt_of_sphincsOut h3)⟩, h3⟩
  have hp : ∀ j, j < lg σ 8 → ∃ o,
      WindowAt rd (σ (.n (val% «main» "pc_table"))) (LPS σ) o (markE * gen ^ (lg σ 2 + lg σ 5 + j)) ∧
      LeanPcs.LeanPcsStatementOut rd (σ (.n (val% «main» "pc_table")) * gen ^ o)
        (wP [σ (.n (val% «main» "pc_table")) * gen ^ o, tabsW σ]) := fun j hj => by
    obtain ⟨o, h1, h3, h4, hmk, hcall⟩ := MF.rawp j hj
    have hpre : LeanPcs.LeanPcsPre rd [σ (.n (val% «main» "pc_table")) * gen ^ o, tabsW σ] := by
      rw [tabsW, word_winTab]; exact LeanPcs.leanPcsPre_of_exp MF.win MF.split
    have hout := hP _ hcall hpre
    rw [MF.pcm, mul_assoc, ← pow_add] at hmk
    obtain ⟨st, -, hr, -, -⟩ := hout
    exact ⟨o, ⟨atMostLog_le (by simp only [slotCells]; omega) MF.pcl h1, hmk, written_tops hr h3 h4⟩,
      hP _ hcall hpre⟩
  have hg : ∀ j, j < lg σ 9 → ∃ o,
      WindowAt rd (σ (.n (val% «main» "pc_table"))) (LPS σ) o (markE * gen ^ (lg σ 2 + lg σ 5 + (lg σ 8 + j))) ∧
      LeanPcs.MergeOut rd (σ (.n (val% «main» "pc_table")) * gen ^ o) (σ (.n (val% «main» "pc_table")))
        (σ (.n (val% «main» "pc_last_g"))) (σ (.n (val% «main» "child_marks_g")))
        (wM (mergeArgsAt σ o)).1 (wM (mergeArgsAt σ o)).2 := fun j hj => by
    obtain ⟨o, h1, h3, h4, hmk, hcall⟩ := MF.merge j hj
    have hpre : LeanPcs.MergePre rd (mergeArgsAt σ o) := by
      rw [mergeArgsAt, tabsW, word_winTab]
      exact LeanPcs.leanPcsPre_of_exp (slot := 0) MF.win MF.split
    have hout := hM _ _ _ _ hcall hpre
    rw [MF.mgm, mul_assoc, ← pow_add, Nat.add_assoc] at hmk
    obtain ⟨⟨st, -, hr⟩, -⟩ := hout
    exact ⟨o, ⟨atMostLog_le (by simp only [slotCells]; omega) MF.pcl h1, hmk, written_tops hr h3 h4⟩,
      hM _ _ _ _ hcall hpre⟩
  choose! rx hrx using hx
  choose! rs hrs using hs
  choose! rp hrp using hp
  choose! rm hrm using hg
  refine ⟨rx, rs, fun j => if j < lg σ 8 then rp j else rm (j - lg σ 8), hrx, hrs, fun j hj => ?_,
    fun j hj => ?_, fun j hj => ?_⟩
  · by_cases h8 : j < lg σ 8
    · rw [ite_eq_left h8]; exact (hrp j h8).1
    · rw [ite_eq_right h8]
      have := (hrm (j - lg σ 8) (by omega)).1
      rwa [Nat.add_sub_cancel' (by omega)] at this
  · rw [ite_eq_left hj]; exact (hrp j hj).2
  · rw [ite_eq_right (show ¬ lg σ 8 + j < lg σ 8 by omega), Nat.add_sub_cancel_left]; exact (hrm j hj).2

/-! ## The writers' offsets and slots -/

/-- **Raw check `j` of region `r`**: its window of the region's table, holding its mark. -/
theorem RawSlots.win {rx rs rp : ℕ → ℕ} (hR : RawSlots rd σ wX wS wP wM rx rs rp) {r j : ℕ} (hr : r ≤ 2)
    (hj : j < byRegion (lg σ 2) (lg σ 5) (lg σ 8 + lg σ 9) r) :
    WindowAt rd (byRegion (σ (.n (val% «main» "lx_table"))) (σ (.n (val% «main» "lean_sphincs_table")))
        (σ (.n (val% «main» "pc_table"))) r) (byRegion (LXS σ) (LSS σ) (LPS σ) r) (byRegion rx rs rp r j)
      (markE * gen ^ ((segsOf σ K).rawLo r + j)) := by
  obtain rfl | rfl | rfl := region_cases hr
  · rw [segsOf_rawLo.1, Nat.zero_add]; exact (hR.x j hj).1
  · rw [segsOf_rawLo.2.1]; exact (hR.s j hj).1
  · rw [segsOf_rawLo.2.2]; exact hR.pw j hj

/-- **The writers' offsets, each in its region's table**, in cells: raw check `j` of region `r` at `rx j`,
`rs j` or `rp j`; entry `j` of child `c`'s list of region `r` at its record's. -/
noncomputable def pOf (σ : Val) (K : ℕ → KidRec) (rx rs rp : ℕ → ℕ) (m : ℕ) : ℕ :=
  if m < (segsOf σ K).raws then
    byRegion rx rs rp ((segsOf σ K).region m) (m - (segsOf σ K).rawLo ((segsOf σ K).region m))
  else (K ((segsOf σ K).kid m)).off ((segsOf σ K).region m)
    (m - (segsOf σ K).lo ((segsOf σ K).kid m) ((segsOf σ K).region m))

/-- **The writers' slots** on the tables' line. -/
noncomputable def slOf (σ : Val) (K : ℕ → KidRec) (rx rs rp : ℕ → ℕ) (m : ℕ) : ℕ :=
  lineSlot (segsOf σ K) (LXS σ) (LSS σ) (pOf σ K rx rs rp) m

section Slots

variable {rx rs rp : ℕ → ℕ}

/-- Raw check `j` of region `r`'s offset. -/
theorem pOf_raw {r j : ℕ} (hr : r ≤ 2) (hj : j < byRegion (lg σ 2) (lg σ 5) (lg σ 8 + lg σ 9) r) :
    pOf σ K rx rs rp ((segsOf σ K).rawLo r + j) = byRegion rx rs rp r j := by
  obtain ⟨hlt, hreg⟩ := (segsOf σ K).raw hr hj
  unfold pOf
  rw [ite_pos' hlt, hreg, Nat.add_sub_cancel_left]

/-- Entry `j` of child `c`'s list of region `r`'s offset. -/
theorem pOf_kid {c r j : ℕ} (hc : c < lg σ 10) (hr : r ≤ 2) (hj : j < (K c).len r) :
    pOf σ K rx rs rp ((segsOf σ K).lo c r + j) = (K c).off r j := by
  obtain ⟨hk, hreg⟩ := (segsOf σ K).entry hc hr hj
  have h0 := (segsOf σ K).a0_le c
  have h1 := ((segsOf σ K).lo_le c hr).1
  unfold pOf
  rw [ite_neg' (by omega), hk, hreg, Nat.add_sub_cancel_left]

/-- Raw check `j` of region `r`'s slot, past the regions before its own. -/
theorem slOf_raw {r j : ℕ} (hr : r ≤ 2) (hj : j < byRegion (lg σ 2) (lg σ 5) (lg σ 8 + lg σ 9) r) :
    slOf σ K rx rs rp ((segsOf σ K).rawLo r + j) =
      regionLo (LXS σ) (LSS σ) r + byRegion rx rs rp r j / slotCells := by
  unfold slOf lineSlot
  rw [((segsOf σ K).raw hr hj).2, pOf_raw hr hj]

/-- Entry `j` of child `c`'s list of region `r`'s slot, past the regions before its own. -/
theorem slOf_kid {c r j : ℕ} (hc : c < lg σ 10) (hr : r ≤ 2) (hj : j < (K c).len r) :
    slOf σ K rx rs rp ((segsOf σ K).lo c r + j) = regionLo (LXS σ) (LSS σ) r + (K c).slot r j := by
  unfold slOf lineSlot
  rw [((segsOf σ K).entry hc hr hj).2, pOf_kid hc hr hj]
  rfl

end Slots

/-! ## The children's windows -/

/-- A child's base is the running count before it. -/
theorem kid_base (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 10, KidOk C rd σ c (K c)) {c : ℕ}
    (hc : c < lg σ 10) : (K c).base = markE * gen ^ (segsOf σ K).a c :=
  loadHolds_unique (hK c hc).base (written_eq MF hK c (by omega))

/-- **An entry of a child's list is a window of its table**: the table has `L` slots and the list's first
mark is `MARK · g^b`. Entry `j`'s window holds the list's first mark along a gap walk, else `b + j`. -/
theorem kidList_w {table base limit d0 d1 : E} {n : ℕ} {mono : Bool} {o : ℕ → ℕ} {cells : List E}
    (hl : KidList rd table base limit n mono o cells d0 d1) {L b : ℕ}
    (hL : L < 2 ^ 33) (hlim : limit = gen ^ L) (hbase : base = markE * gen ^ b) {j : ℕ} (hj : j < n) :
    WindowAt rd table L (o j) (markE * gen ^ (if mono then b else b + j)) := by
  obtain ⟨hbl, hld, hc⟩ := hl.entry j hj
  refine ⟨slotFits_le hL hlim hbl, ?_, fun i hi => ⟨_, hc i hi, limb2_getD hl.tops _⟩⟩
  rw [hbase, mul_assoc, ← pow_add] at hld
  cases mono <;> simpa using hld

/-- **Entry `j` of child `c`'s list of region `r`**: its window of the region's table, holding its writer's
mark. -/
theorem kid_w (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 10, KidOk C rd σ c (K c)) {c r j : ℕ}
    (hc : c < lg σ 10) (hr : r ≤ 2) (hj : j < (K c).len r) :
    WindowAt rd (byRegion (σ (.n (val% «main» "lx_table"))) (σ (.n (val% «main» "lean_sphincs_table")))
        (σ (.n (val% «main» "pc_table"))) r) (byRegion (LXS σ) (LSS σ) (LPS σ) r) ((K c).off r j)
      (markE * gen ^ (segsOf σ K).wmark ((segsOf σ K).lo c r + j)) := by
  have hT := total_lt MF
  obtain ⟨eX, eS, eP⟩ := regions_eq σ
  -- the region's table has its slots, fewer than `2^33`
  have hL : byRegion (LXS σ) (LSS σ) (LPS σ) r < 2 ^ 33 ∧
      byRegion (σ (.n (val% «main» "lx_slots_g"))) (σ (.n (val% «main» "lean_sphincs_slots_g")))
        (σ (.n (val% «main» "pc_slots_g"))) r = gen ^ byRegion (LXS σ) (LSS σ) (LPS σ) r := by
    obtain rfl | rfl | rfl := region_cases hr
    · exact ⟨show LXS σ < 2 ^ 33 by omega, MF.lxs⟩
    · exact ⟨show LSS σ < 2 ^ 33 by omega, MF.lss⟩
    · exact ⟨show LPS σ < 2 ^ 33 by omega, MF.pcs⟩
  have h := kidList_w (b := (segsOf σ K).lo c r) ((hK c hc).list r hr) hL.1 hL.2
    (by rw [kid_base MF hK hc, mul_assoc, ← pow_add]; rfl) hj
  rw [(segsOf σ K).wmark_entry hc hr hj]
  exact h

/-- **The writers' windows on the claim tables.** -/
theorem windows (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 10, KidOk C rd σ c (K c)) {rx rs rp : ℕ → ℕ}
    (hR : RawSlots rd σ wX wS wP wM rx rs rp) :
    Windows rd (σ (.n (val% «main» "lx_table"))) (σ (.n (val% «main» "lean_sphincs_table")))
      (σ (.n (val% «main» "pc_table"))) (segsOf σ K) (LXS σ) (LSS σ) (LPS σ) (pOf σ K rx rs rp) := by
  have hT := total_lt MF
  have htot : (segsOf σ K).a (segsOf σ K).NC = LXS σ + LSS σ + LPS σ := a_total MF hK
  refine ⟨fun m hm => ?_, fun m₁ m₂ h12 hm₂ heq => ?_, htot, by omega⟩
  · -- each writer's window, in its region's table
    rcases (segsOf σ K).raw_or_entry (by rw [htot]; exact hm) with
      ⟨r, hr, j, hj, rfl⟩ | ⟨c, hc, r, hr, j, hj, rfl⟩
    · rw [((segsOf σ K).raw hr hj).2, pOf_raw hr hj, (segsOf σ K).wmark_raw ((segsOf σ K).raw hr hj).1]
      exact hR.win hr hj
    · rw [((segsOf σ K).entry hc hr hj).2, pOf_kid hc hr hj]
      exact kid_w MF hK hc hr hj
  · -- one mark, a gap-walked list: offsets a slot apart
    obtain ⟨c, hc, r, hr, i, j, hij, hj, hmono, rfl, rfl⟩ :=
      (segsOf σ K).of_wmark_eq h12 (by rw [htot]; exact hm₂) heq
    rw [pOf_kid hc hr (lt_trans hij hj), pOf_kid hc hr hj]
    exact ((hK c hc).list r hr).mono hmono i j hij hj

/-- The writers of `main`'s claim tables, in slots (`writers`). -/
abbrev MainWriters (rd : Reader) (σ : Val) (K : ℕ → KidRec) (rx rs rp : ℕ → ℕ) : Prop :=
  Writers rd (σ (.n (val% «main» "lx_table"))) (σ (.n (val% «main» "lean_sphincs_table")))
    (σ (.n (val% «main» "pc_table"))) (segsOf σ K) (LXS σ) (LSS σ) (LPS σ) (slOf σ K rx rs rp)

/-- **The writers in slots.** -/
theorem writers (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 10, KidOk C rd σ c (K c)) {rx rs rp : ℕ → ℕ}
    (hR : RawSlots rd σ wX wS wP wM rx rs rp) :
    MainWriters rd σ K rx rs rp :=
  (windows MF hK hR).writers

/-- The raw writers are among the writers. -/
theorem raws_le (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 10, KidOk C rd σ c (K c)) :
    (segsOf σ K).raws ≤ LXS σ + LSS σ + LPS σ := by
  have h := (segsOf σ K).a_mono (Nat.zero_le (lg σ 10))
  rwa [a_total MF hK] at h

/-- Raw check `j` of region `r` is a writer. -/
theorem raw_lt (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 10, KidOk C rd σ c (K c)) {r j : ℕ} (hr : r ≤ 2)
    (hj : j < byRegion (lg σ 2) (lg σ 5) (lg σ 8 + lg σ 9) r) :
    (segsOf σ K).rawLo r + j < LXS σ + LSS σ + LPS σ :=
  lt_of_lt_of_le ((segsOf σ K).raw hr hj).1 (raws_le MF hK)

/-- Entry `j` of child `c`'s list of region `r` is a writer. -/
theorem kid_lt (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 10, KidOk C rd σ c (K c)) {c r j : ℕ}
    (hc : c < lg σ 10) (hr : r ≤ 2) (hj : j < (K c).len r) :
    (segsOf σ K).lo c r + j < LXS σ + LSS σ + LPS σ := by
  have h2 := ((segsOf σ K).lo_le c hr).2
  have hj' : j < (segsOf σ K).e c r := hj
  have hm := (segsOf σ K).a_mono (show c + 1 ≤ lg σ 10 from hc)
  rw [a_total MF hK] at hm
  omega

/-- **An entry's offset is its slot's.** -/
theorem kid_off (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 10, KidOk C rd σ c (K c)) {rx rs rp : ℕ → ℕ}
    (hR : RawSlots rd σ wX wS wP wM rx rs rp) {c r j : ℕ} (hc : c < lg σ 10) (hr : r ≤ 2)
    (hj : j < (K c).len r) : slotCells * (K c).slot r j = (K c).off r j := by
  have := (windows MF hK hR).dvd (kid_lt MF hK hc hr hj)
  rwa [pOf_kid hc hr hj] at this

/-- **A raw check's offset is its window's slot's.** -/
theorem raw_off (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 10, KidOk C rd σ c (K c)) {rx rs rp : ℕ → ℕ}
    (hR : RawSlots rd σ wX wS wP wM rx rs rp) {r j : ℕ} (hr : r ≤ 2)
    (hj : j < byRegion (lg σ 2) (lg σ 5) (lg σ 8 + lg σ 9) r) :
    slotCells * (byRegion rx rs rp r j / slotCells) = byRegion rx rs rp r j := by
  have := (windows MF hK hR).dvd (raw_lt MF hK hr hj)
  rwa [pOf_raw hr hj] at this

/-- **Raw checks of one region with one slot are one check**: no two writers share a slot. -/
theorem raw_inj (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 10, KidOk C rd σ c (K c)) {rx rs rp : ℕ → ℕ}
    (hR : RawSlots rd σ wX wS wP wM rx rs rp) {r i j : ℕ} (hr : r ≤ 2)
    (hi : i < byRegion (lg σ 2) (lg σ 5) (lg σ 8 + lg σ 9) r) (hj : j < byRegion (lg σ 2) (lg σ 5) (lg σ 8 + lg σ 9) r)
    (h : byRegion rx rs rp r i / slotCells = byRegion rx rs rp r j / slotCells) : i = j := by
  have := (writers MF hK hR).inj _ (raw_lt MF hK hr hi) _ (raw_lt MF hK hr hj)
    (by rw [slOf_raw hr hi, slOf_raw hr hj, h])
  omega

end
end LeanVM.Guest.B1.Main
