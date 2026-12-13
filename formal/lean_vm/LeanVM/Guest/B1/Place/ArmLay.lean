/-
  LeanVM.Guest.B1.Place.ArmLay

  The layouts of `open_stacked`'s placed lift at the merged template: the buffers, the callees'
  words, the levels' window pointers, the named callees.
-/

module

import LeanVM.Guest.B1.Place.OsPlace
public import LeanVM.Guest.B1.Place.OsSqGroup
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.decode_query_windows__L
public import LeanVM.Guest.B1.Place.OsProtoSpec
public import LeanVM.Guest.B1.Place.HelperAt
public import LeanVM.Guest.B1.Tables.FlatAt
import Mathlib.Data.List.GetD

/-!
# The lift's layouts

* `baseA c b j`: buffer `j`'s base, the buffers from `b` (`osSizesL`); `osLkA`: the callees'
  words, the buffers but the queries' windows' pointers (the decoders write them) and the
  caller's. `osMemA_of_lk`, `osHA_of_lk`: a memory holding them holds the buffers (`OsMemA`) and
  the dispatch relation satisfies `OsHA`.
* `qbpA c ws`: the windows' pointers' words, level `l`'s `ws l` at its offset;
  `memL_qbp_slice`: level `l`'s slice of them, at the level's offset.
* `os_calls_of_allOkF`, `os_kid_namedO`: a named frame of a flat body proved at `osCR` on every
  memory holding `Lk`, at a valuation agreeing on the calls (`CallAg`), is complete placed on `Lk`, at
  an optional bound; `os_kid_namedX`: any statement its kind's
  callees satisfy on `Lk`.
-/

/-!
# A level's queries, placed

A level's `opening_queries` call reads the window pointers `sqW` and the decoders' runs `sqGroupRuns` of the level's
group at `p`, for every `p`: query `k`'s window pointer is decoder `k / per`'s run shifted to position
`k % per` (`sqEb`, `sqEb_split`), its windows that run's words (`sqGroup_wins`), in its region (`sqGroup_region`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Whir

@[expose] public section

/-- Query `k`'s windows in the level's group at `p`: decoder `k / per`'s run at position
`k % per`. -/
def sqEb (fs : FnId → ℕ) (cert : FnId → V → ℕ) (lv : OsLv) (L : FnId) (n p k : ℕ) : ℕ :=
  sqDecPos fs lv L n p (k / sqPer lv) + cert (sqDecName lv) (.n (valf% «decode_query_windows» "wins[0]")) +
    (k % sqPer lv) * qwN lv.depth lv.capDepth

/-- Decoder `j`'s run is one of the group's. -/
theorem sqGroupRuns_mem {fs : FnId → ℕ} {cert : FnId → V → ℕ} {lv : OsLv} {L : FnId}
    {n p : ℕ} {S0 : KeccakState} {w : ℕ → E} {j : ℕ} (hj : j < n) :
    (sqDecPos fs lv L n p j + cert (sqDecName lv) (.n (valf% «decode_query_windows» "wins[0]")),
      qwRunList lv.depth lv.capDepth (w j)) ∈ sqGroupRuns fs cert lv L n p S0 w := by
  unfold sqGroupRuns
  rcases j with _ | j
  · exact List.mem_append_left _ (by simp [qwRunL, sqDecPos])
  · refine List.mem_append_right _ (List.mem_append_right _ ?_)
    unfold sqRuns
    refine List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
    simp [qwRunL, sqDecPos, Nat.add_comm 1 j]

theorem sqEb_split {lv : OsLv} {n k t : ℕ} (hk : k < n * sqPer lv)
    (ht : t < qwN lv.depth lv.capDepth) :
    k / sqPer lv < n ∧ (k % sqPer lv) * qwN lv.depth lv.capDepth + t <
      sqPer lv * qwN lv.depth lv.capDepth := by
  have hper : 0 < sqPer lv := by
    rcases Nat.eq_zero_or_pos (sqPer lv) with h0 | h0
    · rw [h0] at hk; simp at hk
    · exact h0
  refine ⟨Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk), ?_⟩
  have h1 := Nat.mod_lt k hper
  have h2 : (k % sqPer lv + 1) * qwN lv.depth lv.capDepth ≤ sqPer lv * qwN lv.depth lv.capDepth :=
    Nat.mul_le_mul_right _ h1
  rw [Nat.add_mul, one_mul] at h2; omega

/-- **Query `k`'s windows** in the group's runs. -/
theorem sqGroup_wins {fs : FnId → ℕ} {cert : FnId → V → ℕ} {lv : OsLv} {L : FnId}
    {n p : ℕ} {S0 : KeccakState} {w : ℕ → E} {rd : Reader} (hm : MemL rd (sqGroupRuns fs cert lv L n p S0 w))
    {k t : ℕ}
    (hk : k < n * sqPer lv) (ht : t < qwN lv.depth lv.capDepth) :
    LoadHolds rd (ofK (Parameters.addressOfIndex (sqEb fs cert lv L n p k))) t
      (gen ^ qwVal lv.depth lv.capDepth (qwPosOf lv.depth (w (k / sqPer lv)) (k % sqPer lv)) t) := by
  obtain ⟨hj, hlt⟩ := sqEb_split hk ht
  have hr := hm _ (sqGroupRuns_mem (fs := fs) (cert := cert) (L := L) (p := p) (S0 := S0) (w := w) hj)
  have hlen : (k % sqPer lv) * qwN lv.depth lv.capDepth + t <
      (qwRunList lv.depth lv.capDepth (w (k / sqPer lv))).length := by
    simpa [qwRunList] using hlt
  have := hr _ hlen
  simp only [qwRunList, List.getElem_map, List.getElem_range] at this
  rw [qwRunW_at _ ht] at this
  exact (loadHolds_ofK_iff (by unfold sqEb; ring)).mp this

theorem sqGroup_region {fs : FnId → ℕ} {cert : FnId → V → ℕ} {lv : OsLv} {L : FnId}
    {n p : ℕ} {S0 : KeccakState} {w : ℕ → E} {k t : ℕ} (hk : k < n * sqPer lv)
    (ht : t < qwN lv.depth lv.capDepth) :
    RegionL (sqGroupRuns fs cert lv L n p S0 w) (sqEb fs cert lv L n p k + t) := by
  obtain ⟨hj, hlt⟩ := sqEb_split hk ht
  refine ⟨_, sqGroupRuns_mem (fs := fs) (cert := cert) (L := L) (p := p) (S0 := S0) (w := w) hj, ?_, ?_⟩
  · unfold sqEb; omega
  · simp only [qwRunList, List.length_map, List.length_range]
    unfold sqEb
    simp only [sqPer] at hlt ⊢
    omega

end
end LeanVM.Guest.B1

namespace LeanVM.Guest.B1.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.B1.Whir
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ}

/-! ## The buffers -/

/-- Buffer `j`'s base, the buffers from `b`. -/
def baseA (c : OsCfg) (b j : ℕ) : ℕ := (bases b (osSizesL c)).getD j 0

theorem osPtrA_eq (c : OsCfg) (b j : ℕ) : osPtrA c b j = ofK (addressOfIndex (baseA c b j)) := rfl

theorem osPtrA_mul (c : OsCfg) (b j o : ℕ) :
    osPtrA c b j * gen ^ o = ofK (addressOfIndex (baseA c b j + o)) :=
  ofK_addr_mul_gen_pow _ _

theorem baseA_eq (c : OsCfg) (b : ℕ) {j : ℕ} (hj : j < (osSizesL c).length) :
    baseA c b j = b + ((osSizesL c).take j).sum :=
  os_bases_getD b _ j hj

theorem forall₂_getD_len {own : List (List E)} {sizes : List ℕ}
    (h : List.Forall₂ (fun w s ↦ w.length = s) own sizes) {j : ℕ} (hj : j < sizes.length) :
    (own.getD j []).length = sizes.getD j 0 := by
  have hl := h.length_eq
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj]
  exact (List.forall₂_iff_get.mp h).2 j (by omega) hj

theorem forall₂_set {own : List (List E)} {sizes : List ℕ}
    (hf : List.Forall₂ (fun c s ↦ c.length ≤ s) own sizes) {j : ℕ} {q : List E}
    (hq : q.length ≤ sizes.getD j 0) :
    List.Forall₂ (fun c s ↦ c.length ≤ s) (own.set j q) sizes := by
  rw [List.forall₂_iff_get] at hf ⊢
  obtain ⟨hl, hg⟩ := hf
  refine ⟨by rw [List.length_set, hl], fun i h1 h2 ↦ ?_⟩
  simp only [List.get_eq_getElem, List.getElem_set]
  split
  · next he =>
    subst he
    rwa [List.getD_eq_getElem _ _ h2] at hq
  · exact hg i (by rw [List.length_set] at h1; exact h1) h2

/-- A buffer set to `q` is in the layout at its base. -/
theorem bufL_set_mem {b : ℕ} {sizes : List ℕ} {own : List (List E)} (hl : own.length = sizes.length)
    {j : ℕ} (hj : j < sizes.length) (q : List E) :
    ((bases b sizes).getD j 0, q) ∈ bufL b sizes (own.set j q) := by
  have hjl : j < (bufL b sizes (own.set j q)).length := by
    rw [bufL, List.length_zip, Memory.bases_length, List.length_set, hl, Nat.min_self]; exact hj
  have e : (bufL b sizes (own.set j q))[j]'hjl = ((bases b sizes).getD j 0, q) := by
    simp only [bufL, List.getElem_zip, List.getElem_set_self]
    rw [List.getD_eq_getElem _ _ (by rw [Memory.bases_length]; exact hj)]
  rw [← e]
  exact List.getElem_mem hjl

/-- The callees' words: the buffers, of the queries' cells those before the windows' pointers
and those from the marks on, and the caller's. -/
def osLkA (c : OsCfg) (b : ℕ) (own : List (List E)) (Lin : Layout) : Layout :=
  (bufL b (osSizesL c) own).eraseIdx osIxQposA ++
    [(baseA c b osIxQposA, (own.getD osIxQposA []).take qWins),
      (baseA c b osIxQposA + qMark, (own.getD osIxQposA []).drop qMark)] ++ Lin

theorem lkA_mem {c : OsCfg} {b : ℕ} {own : List (List E)} {Lin : Layout}
    (hl : own.length = (osSizesL c).length) {j : ℕ} (hj : j < (osSizesL c).length)
    (hne : j ≠ osIxQposA) : (baseA c b j, own.getD j []) ∈ osLkA c b own Lin := by
  have hjl : j < (bufL b (osSizesL c) own).length := by
    rw [bufL, List.length_zip, Memory.bases_length, hl, Nat.min_self]; exact hj
  refine List.mem_append_left _ (List.mem_append_left _
    (List.mem_eraseIdx_iff_getElem.mpr ⟨j, hjl, hne, ?_⟩))
  simp only [bufL, List.getElem_zip, baseA]
  rw [List.getD_eq_getElem _ _ (by rw [Memory.bases_length]; exact hj),
    List.getD_eq_getElem _ _ (by rw [hl]; exact hj)]

theorem lkA_mem_lo {c : OsCfg} {b : ℕ} {own : List (List E)} {Lin : Layout} :
    (baseA c b osIxQposA, (own.getD osIxQposA []).take qWins) ∈ osLkA c b own Lin :=
  List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)

theorem lkA_mem_hi {c : OsCfg} {b : ℕ} {own : List (List E)} {Lin : Layout} :
    (baseA c b osIxQposA + qMark, (own.getD osIxQposA []).drop qMark) ∈ osLkA c b own Lin :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-- **A memory holding the callees' words holds the buffers** but the queries' windows' pointers. -/
theorem osMemA_of_lk {rd : Reader} {c : OsCfg} {b : ℕ} {own : List (List E)} {Lin : Layout}
    (hl : own.length = (osSizesL c).length) (hm : MemL rd (osLkA c b own Lin)) :
    OsMemA rd c b own := fun j hj i hi hne ↦ by
  by_cases hj10 : j = osIxQposA
  · -- the base and the words named, so that no step evaluates the buffer's index
    obtain ⟨B, hB⟩ : ∃ B, B = baseA c b osIxQposA := ⟨_, rfl⟩
    obtain ⟨W, hW⟩ : ∃ W, W = own.getD osIxQposA [] := ⟨_, rfl⟩
    obtain ⟨Wn, hWn⟩ : ∃ n, n = qWins := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ n, n = qMark := ⟨_, rfl⟩
    have hp : osPtrA c b j = ofK (addressOfIndex B) := by rw [hj10, hB]; exact osPtrA_eq c b _
    have hw : osOwnA own j = W := by rw [hj10, hW, osOwnA]
    have hlo' : (B, W.take Wn) ∈ osLkA c b own Lin := by rw [hB, hW, hWn]; exact lkA_mem_lo
    have hhi' : (B + M, W.drop M) ∈ osLkA c b own Lin := by rw [hB, hW, hM]; exact lkA_mem_hi
    have hne' : ¬ (Wn ≤ i ∧ i < M) := fun h ↦ hne ⟨hj10, hWn ▸ h.1, hM ▸ h.2⟩
    rw [hw] at hi
    rw [hp, hw, List.getD_eq_getElem _ _ hi]
    by_cases hlo : i < Wn
    · have hlt : i < (W.take Wn).length := by rw [List.length_take]; exact lt_min hlo hi
      have := hm (B, W.take Wn) hlo' i hlt
      rwa [List.getElem_take] at this
    · have hge : M ≤ i := by
        by_contra h
        exact hne' ⟨Nat.le_of_not_lt hlo, Nat.lt_of_not_le h⟩
      have hlt : i - M < (W.drop M).length := by rw [List.length_drop]; omega
      have := hm (B + M, W.drop M) hhi' (i - M) hlt
      rw [List.getElem_drop, ← ofK_addr_mul_gen_pow, loadHolds_mul_gen_pow] at this
      simp only [Nat.add_sub_cancel' hge] at this
      exact this
  · have := hm (baseA c b j, own.getD j []) (lkA_mem (Lin := Lin) hl hj hj10) i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact this

theorem regionL_lkA_buf {c : OsCfg} {b : ℕ} {own : List (List E)} {Lin : Layout}
    (hl : own.length = (osSizesL c).length) {j t : ℕ} (hj : j < (osSizesL c).length)
    (hne : j ≠ osIxQposA) (ht : t < (own.getD j []).length) :
    RegionL (osLkA c b own Lin) (baseA c b j + t) :=
  ⟨_, lkA_mem hl hj hne, by simp, by simpa using ht⟩

/-- The queries' cells but the windows' pointers are among the callees' words. -/
theorem regionL_lkA_q {c : OsCfg} {b : ℕ} {own : List (List E)} {Lin : Layout} {t : ℕ}
    (ht : t < (own.getD osIxQposA []).length) (hk : t < qWins ∨ qMark ≤ t) :
    RegionL (osLkA c b own Lin) (baseA c b osIxQposA + t) := by
  rcases hk with hk | hk
  · exact ⟨_, lkA_mem_lo, by simp, by simp only [List.length_take]; omega⟩
  · exact ⟨_, lkA_mem_hi, by simp only; omega, by simp only [List.length_drop]; omega⟩

theorem regionL_lkA_lin {c : OsCfg} {b : ℕ} {own : List (List E)} {Lin : Layout} {i : ℕ}
    (h : RegionL Lin i) : RegionL (osLkA c b own Lin) i := by
  obtain ⟨q, hq, h1, h2⟩ := h
  exact ⟨q, List.mem_append_right _ hq, h1, h2⟩

theorem memL_lin_of_lkA {rd : Reader} {c : OsCfg} {b : ℕ} {own : List (List E)} {Lin : Layout}
    (hm : MemL rd (osLkA c b own Lin)) : MemL rd Lin :=
  (Main.memL_append.mp hm).2

/-- **The callees' words**, held where the buffers are, whatever the queries' windows' pointers
are: the queries' cells `q` are the buffer's before them and from the marks on. -/
theorem memL_osLkA {rd : Reader} {c : OsCfg} {b : ℕ} {own : List (List E)} {q : List E}
    {Lin : Layout} (hl : own.length = (osSizesL c).length) (h10 : osIxQposA < (osSizesL c).length)
    (hq1 : q.take qWins = (own.getD osIxQposA []).take qWins)
    (hq2 : q.drop qMark = (own.getD osIxQposA []).drop qMark)
    (hm : MemL rd (bufL b (osSizesL c) (own.set osIxQposA q))) (hLin : MemL rd Lin) :
    MemL rd (osLkA c b own Lin) := by
  obtain ⟨B, hB⟩ : ∃ B, B = baseA c b osIxQposA := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = own.getD osIxQposA [] := ⟨_, rfl⟩
  have hQ : ReadsAt rd (ofK (addressOfIndex B)) q :=
    hm (B, q) (hB ▸ bufL_set_mem (b := b) hl h10 q)
  unfold osLkA
  rw [← hW] at hq1 hq2
  rw [← hB, ← hW]
  refine Main.memL_append.mpr ⟨Main.memL_append.mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩, hLin⟩
  · obtain ⟨i, hi, hne, rfl⟩ := List.mem_eraseIdx_iff_getElem.mp hx
    have hlen : (bufL b (osSizesL c) (own.set osIxQposA q)).length =
        (bufL b (osSizesL c) own).length := by simp [bufL]
    have hi1 : i < (bufL b (osSizesL c) (own.set osIxQposA q)).length := by omega
    have e : (bufL b (osSizesL c) own)[i]'hi =
        (bufL b (osSizesL c) (own.set osIxQposA q))[i]'hi1 := by
      simp only [bufL, List.getElem_zip, List.getElem_set, Ne.symm hne, ↓reduceIte]
    rw [e]
    exact hm _ (List.getElem_mem hi1)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · intro k hk
      simp only [← hq1] at hk ⊢
      rw [List.getElem_take]
      exact hQ k (lt_of_lt_of_le hk (by rw [List.length_take]; exact min_le_right _ _))
    · intro k hk
      simp only [← hq2] at hk ⊢
      rw [List.length_drop] at hk
      rw [List.getElem_drop, ← ofK_addr_mul_gen_pow, loadHolds_mul_gen_pow]
      exact hQ (qMark + k) (by omega)

theorem regionL_osLkA {c : OsCfg} {b : ℕ} {own : List (List E)} {q : List E} {Lin : Layout}
    (hl : own.length = (osSizesL c).length) (h10 : osIxQposA < (osSizesL c).length)
    (hq : q.length = (own.getD osIxQposA []).length)
    {i : ℕ} (h : RegionL (osLkA c b own Lin) i) :
    RegionL Lin i ∨ RegionL (bufL b (osSizesL c) (own.set osIxQposA q)) i := by
  have hmem : (baseA c b osIxQposA, q) ∈ bufL b (osSizesL c) (own.set osIxQposA q) :=
    bufL_set_mem hl h10 q
  obtain ⟨x, hx, h1, h2⟩ := h
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨j, hj, hne, rfl⟩ := List.mem_eraseIdx_iff_getElem.mp hx
      refine Or.inr ⟨(bufL b (osSizesL c) (own.set osIxQposA q))[j]'(by simpa [bufL] using hj),
        List.getElem_mem _, ?_, ?_⟩
      · simpa [bufL, List.getElem_zip] using h1
      · simpa [bufL, List.getElem_zip, List.getElem_set, Ne.symm hne] using h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · refine Or.inr ⟨_, hmem, h1, ?_⟩
        simp only [List.length_take] at h2
        simp only [hq]; omega
      · refine Or.inr ⟨_, hmem, by simp only at h1 ⊢; omega, ?_⟩
        simp only [List.length_drop] at h2
        simp only [hq]; omega
  · exact Or.inl ⟨x, hx, h1, h2⟩

/-- **The dispatch relation on a memory holding the callees' words satisfies `OsHA`**, the
sponge's runs held on every memory holding them. -/
theorem osHA_of_lk {c : OsCfg} {b : ℕ} {own : List (List E)} {Lin : Layout} {cur tabs : E}
    {xs : List E} {Sp : OsSpD} (hl : own.length = (osSizesL c).length)
    (hLin : ∀ rd, LowDef κ rd → MemL rd Lin → ReadsAt rd cur xs ∧ WinTabs rd tabs)
    (hSp : ∀ rd, LowDef κ rd → MemL rd (osLkA c b own Lin) → OsSpMemA rd c Sp) {rd : Reader}
    (hlow : LowDef κ rd) (hm : MemL rd (osLkA c b own Lin)) :
    OsHA (osCR rd (fun _ _ _ ↦ True) (OsXOk κ (osLkA c b own Lin))) rd c b own cur tabs xs Sp := by
  obtain ⟨h1, h2⟩ := hLin rd hlow (memL_lin_of_lkA hm)
  refine ⟨⟨h1, h2, osMemA_of_lk hl hm, hSp rd hlow hm⟩, fun f K hK a r hp hx ↦ osCR_named hK hp ?_,
    fun f a r hK ↦ osCR_special hK trivial⟩
  have hq : ∀ rd', LowDef κ rd' → MemL rd' (osLkA c b own Lin) → OsMemQ c b own cur tabs xs Sp rd' :=
    fun rd' hl' hm' ↦ ⟨(hLin rd' hl' (memL_lin_of_lkA hm')).1, (hLin rd' hl' (memL_lin_of_lkA hm')).2,
      osMemA_of_lk hl hm', hSp rd' hl' hm'⟩
  refine ⟨fun q hq' ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨ws, hw, hr⟩ := hx.1 q hq'
    exact ⟨ws, hw, fun rd' hl' hm' ↦ hr rd' (hq rd' hl' hm')⟩
  · obtain ⟨ws, hw, hr⟩ := hx.2 i hi
    exact ⟨ws, hw, fun rd' hl' hm' ↦ hr rd' (hq rd' hl' hm')⟩

/-- A buffer's word, loaded. -/
theorem osMemA_load {rd : Reader} {c : OsCfg} {b : ℕ} {own : List (List E)} (hM : OsMemA rd c b own)
    {j : ℕ} (hj : j < (osSizesL c).length) (hne : j ≠ osIxQposA) {t : ℕ}
    (ht : t < (osOwnA own j).length) : LoadHolds rd (osPtrA c b j) t ((osOwnA own j).getD t 0) :=
  hM j hj t ht fun h ↦ hne h.1

theorem osMemA_load_mul {rd : Reader} {c : OsCfg} {b : ℕ} {own : List (List E)}
    (hM : OsMemA rd c b own) {j : ℕ} (hj : j < (osSizesL c).length) (hne : j ≠ osIxQposA) {o t : ℕ}
    (ht : o + t < (osOwnA own j).length) :
    LoadHolds rd (osPtrA c b j * gen ^ o) t ((osOwnA own j).getD (o + t) 0) :=
  (loadHolds_mul_gen_pow rd _ o t _).mpr (osMemA_load hM hj hne ht)

/-- A word of the queries' cells but the windows' pointers, loaded. -/
theorem osMemA_load_q {rd : Reader} {c : OsCfg} {b : ℕ} {own : List (List E)} (hM : OsMemA rd c b own)
    (hj : osIxQposA < (osSizesL c).length) {t : ℕ} (ht : t < (osOwnA own osIxQposA).length)
    (hk : t < qWins ∨ qMark ≤ t) :
    LoadHolds rd (osPtrA c b osIxQposA) t ((osOwnA own osIxQposA).getD t 0) :=
  hM _ hj t ht fun h ↦ by omega

theorem osMemA_load_mul_q {rd : Reader} {c : OsCfg} {b : ℕ} {own : List (List E)}
    (hM : OsMemA rd c b own) (hj : osIxQposA < (osSizesL c).length) {o t : ℕ}
    (ht : o + t < (osOwnA own osIxQposA).length) (hk : o + t < qWins ∨ qMark ≤ o + t) :
    LoadHolds rd (osPtrA c b osIxQposA * gen ^ o) t ((osOwnA own osIxQposA).getD (o + t) 0) :=
  (loadHolds_mul_gen_pow rd _ o t _).mpr (osMemA_load_q hM hj ht hk)

/-! ## The queries' windows' pointers -/

theorem levels_getElem_eq {c : OsCfg} {l : ℕ} (hl : l < c.levels.length) :
    c.levels[l] = osLvA c l := (List.getD_eq_getElem _ _ hl).symm

/-- Level `l`'s positions, its squeezes times the positions a squeezed word carries. -/
abbrev osPosN (c : OsCfg) (l : ℕ) : ℕ := (osLvA c l).squeezes * (192 / (osLvA c l).depth)

/-- The windows' pointers' words: level `l`'s `ws l`, `osPosN c l` of them, the levels in
order. -/
def qbpA (c : OsCfg) (ws : ℕ → List E) : List E :=
  ((List.range c.levels.length).map fun l ↦ (List.range (osPosN c l)).map ((ws l).getD · 0)).flatten

theorem osPosN_map (c : OsCfg) (n : ℕ) (hn : n ≤ c.levels.length) :
    (List.range n).map (osPosN c) =
      (c.levels.take n).map fun lv ↦ lv.squeezes * (192 / lv.depth) := by
  refine List.ext_getElem (by simp [Nat.min_eq_left hn]) fun i h1 h2 ↦ ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_take]
  simp only [List.length_map, List.length_range] at h1
  rw [osPosN, osLvA, List.getD_eq_getElem _ _ (by omega)]

theorem qbpA_length (c : OsCfg) (ws : ℕ → List E) : (qbpA c ws).length = osPosTotal c := by
  simp only [qbpA, List.length_flatten, List.map_map]
  have e : ((fun x : List E ↦ x.length) ∘ fun l ↦ (List.range (osPosN c l)).map ((ws l).getD · 0)) =
      osPosN c := by funext l; simp
  rw [e, osPosN_map c _ le_rfl, List.take_length]
  rfl

/-- The levels before `l`, then `l`'s positions, within the total. -/
theorem osPos_take_add_le {c : OsCfg} {l : ℕ} (hl : l < c.levels.length) :
    ((c.levels.take l).map fun lv ↦ lv.squeezes * (192 / lv.depth)).sum + osPosN c l ≤ osPosTotal c := by
  rw [osPosTotal, ← List.take_append_drop l c.levels, List.map_append, List.sum_append,
    List.take_append_drop]
  have hd : osPosN c l ≤ ((c.levels.drop l).map fun lv ↦ lv.squeezes * (192 / lv.depth)).sum := by
    rw [List.drop_eq_getElem_cons hl, List.map_cons, List.sum_cons, levels_getElem_eq hl]
    exact Nat.le_add_right _ _
  omega

/-- **A position of level `l` within `queries`**, its offset the levels' before it. -/
theorem posOff_add_lt {c : OsCfg} {l : ℕ} (hl : l < c.levels.length)
    (hpo : (osLvA c l).posOff = ((c.levels.take l).map fun lv ↦ lv.squeezes * (192 / lv.depth)).sum)
    {k : ℕ} (hk : k < osPosN c l) : (osLvA c l).posOff + k < osPosTotal c := by
  have := osPos_take_add_le hl
  omega

theorem flatten_getElem_off {α : Type} : ∀ (L : List (List α)) (l k : ℕ) (hl : l < L.length)
    (hk : k < L[l].length) (h : ((L.take l).map List.length).sum + k < L.flatten.length),
    L.flatten[((L.take l).map List.length).sum + k] = L[l][k]
  | [], _, _, hl, _, _ => absurd hl (by simp)
  | x :: L, 0, k, _, hk, h => by
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatten_cons,
      List.getElem_cons_zero] at h hk ⊢
    exact List.getElem_append_left hk
  | x :: L, l + 1, k, hl, hk, h => by
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons] at h ⊢
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.add_assoc, Nat.add_sub_cancel_left]
    exact flatten_getElem_off L l k (by simpa using hl) hk _

/-- Level `l`'s slice of the windows' pointers, `w`, at the level's offset. -/
theorem memL_qbp_slice {rd : Reader} {c : OsCfg} {ws : ℕ → List E} {e : ℕ}
    (hm : ReadsAt rd (ofK (addressOfIndex e)) (qbpA c ws)) {l : ℕ} (hl : l < c.levels.length)
    (hlen : (ws l).length ≤ osPosN c l) :
    MemL rd [(e + ((c.levels.take l).map fun lv ↦ lv.squeezes * (192 / lv.depth)).sum, ws l)] := by
  intro q hq
  rw [List.mem_singleton] at hq
  subst hq
  intro k hk
  simp only at hk
  set L : List (List E) :=
    (List.range c.levels.length).map fun l ↦ (List.range (osPosN c l)).map ((ws l).getD · 0) with hL
  have hLl : L.length = c.levels.length := by simp [hL]
  have hoff : ((L.take l).map List.length).sum =
      ((c.levels.take l).map fun lv ↦ lv.squeezes * (192 / lv.depth)).sum := by
    rw [← osPosN_map c l hl.le, hL, ← List.map_take, List.map_map, List.take_range,
      Nat.min_eq_left hl.le]
    congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    simp
  have hLk : k < (L[l]'(by omega)).length := by simp [hL]; omega
  have hlt : ((L.take l).map List.length).sum + k < L.flatten.length := by
    have := qbpA_length c ws
    rw [qbpA, ← hL] at this
    rw [this, hoff]
    have := osPos_take_add_le hl
    omega
  have h := hm (((L.take l).map List.length).sum + k) (by rw [qbpA, ← hL]; exact hlt)
  have hv : (qbpA c ws)[((L.take l).map List.length).sum + k]'(by rw [qbpA, ← hL]; exact hlt) =
      (ws l)[k] := by
    simp only [qbpA, ← hL]
    rw [flatten_getElem_off L l k (by omega) hLk hlt]
    simp [hL, List.getElem?_eq_getElem hk]
  rw [hv, hoff] at h
  exact (loadHolds_ofK_iff (by ring)).mp h

/-! ## The named callees -/

/-- **A flat block holding at `C` makes `C` hold of each taken frame**, a dispatch's the callee its
selector names. -/
theorem os_calls_of_allOkF {C : CallRel} {rd : Reader} {σ : Val} :
    ∀ {pre : List Stmt}, Whir.AllOk C rd σ pre → (∀ s ∈ pre, DispOk σ s) →
      (∀ s ∈ pre, ∀ x fs a r, s = .dispatch x fs a r → fs.length < 2 ^ 64 - 1) →
      ∀ c ∈ (pre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ), c.taken = true →
        C c.f (c.args.map σ) (c.rets.map σ)
  | [], _, _, _, c, hc, _ => by simp at hc
  | s :: pre, h, hdo, hfl, c, hc, ht => by
    have h0 : Whir.StmtOk C rd σ s := h s (List.mem_cons_self ..)
    have h1 : Whir.AllOk C rd σ pre := fun s' hs' => h s' (List.mem_cons_of_mem _ hs')
    have hdo1 : ∀ s ∈ pre, DispOk σ s := fun s' hs' ↦ hdo s' (List.mem_cons_of_mem _ hs')
    have hfl1 : ∀ s ∈ pre, ∀ x fs a r, s = .dispatch x fs a r → fs.length < 2 ^ 64 - 1 :=
      fun s' hs' ↦ hfl s' (List.mem_cons_of_mem _ hs')
    have ih := os_calls_of_allOkF h1 hdo1 hfl1 c
    match s, h0 with
    | .atom _, _ =>
      simp only [List.filterMap_cons, Stmt.callSF, Main.Stmt.callS] at hc
      exact ih hc ht
    | .call f args rets, h0 =>
      simp only [List.filterMap_cons, Stmt.callSF, Main.Stmt.callS, List.map_cons,
        List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact h0
      · exact ih hc ht
    | .callIf cv f args, h0 =>
      simp only [List.filterMap_cons, Stmt.callSF, Main.Stmt.callS, List.map_cons,
        List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp only [Main.mkCall, decide_eq_true_eq] at ht
        exact h0.2 ht
      · exact ih hc ht
    | .ret _, _ =>
      simp only [List.filterMap_cons, Stmt.callSF, Main.Stmt.callS] at hc
      exact ih hc ht
    | .ite .., _ =>
      simp only [List.filterMap_cons, Stmt.callSF, Main.Stmt.callS] at hc
      exact ih hc ht
    | .match_ .., _ =>
      simp only [List.filterMap_cons, Stmt.callSF, Main.Stmt.callS] at hc
      exact ih hc ht
    | .dispatch x fs args rets, h0 =>
      simp only [List.filterMap_cons, Stmt.callSF, List.map_cons, List.mem_cons] at hc
      rcases hc with rfl | hc
      · obtain ⟨j, -, hj64, hx⟩ := hdo _ (List.mem_cons_self ..)
        have hl := hfl _ (List.mem_cons_self ..) x fs args rets rfl
        have := (Whir.stmtOk_dispatch hx hj64 hl h0).2
        simp only [Main.mkCall]
        rw [hx, logG_spec hj64]
        exact this
      · exact ih hc ht

/-- `σ'` agrees with `σ` on every call statement's condition, selector, arguments and returns. -/
def CallAg (pre : List Stmt) (σ' σ : Val) : Prop :=
  ∀ s ∈ pre, ∀ vs, Stmt.callVarsS s = some vs → vs.map σ' = vs.map σ

theorem callAg_of_eq : ∀ {pre : List Stmt} {σ' σ : Val},
    (pre.filterMap Stmt.callVarsS).map (·.map σ') = (pre.filterMap Stmt.callVarsS).map (·.map σ) →
      CallAg pre σ' σ
  | [], _, _, _ => fun _ hs ↦ absurd hs List.not_mem_nil
  | s :: pre, σ', σ, h => by
    intro s' hs' vs hv
    rw [List.filterMap_cons] at h
    rcases List.mem_cons.mp hs' with rfl | hs'
    · rw [hv] at h
      simp only [List.map_cons, List.cons.injEq] at h
      exact h.1
    · cases e : Stmt.callVarsS s with
      | none => rw [e] at h; exact callAg_of_eq h s' hs' vs hv
      | some w =>
        rw [e] at h
        simp only [List.map_cons, List.cons.injEq] at h
        exact callAg_of_eq h.2 s' hs' vs hv

theorem callAg_v {pre : List Stmt} {σ' σ : Val} (h : CallAg pre σ' σ) {s : Stmt} (hs : s ∈ pre) {vs : List V}
    (hv : Stmt.callVarsS s = some vs) {v : V} (hvv : v ∈ vs) : σ' v = σ v :=
  List.map_inj_left.mp (h s hs vs hv) v hvv

/-- **Valuations agreeing on the call statements set up the same frames.** -/
theorem calls_congr : ∀ {pre : List Stmt} {σ' σ : Val}, CallAg pre σ' σ →
    (pre.filterMap (Stmt.callSF σ')).map (Main.mkCall σ') = (pre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ)
  | [], _, _, _ => rfl
  | s :: pre, σ', σ, h => by
    have ih := calls_congr (pre := pre) fun s' hs' ↦ h s' (List.mem_cons_of_mem _ hs')
    have h0 := h s List.mem_cons_self
    match s, h0 with
    | .atom _, _ => exact ih
    | .ite .., _ => exact ih
    | .match_ .., _ => exact ih
    | .ret _, _ => exact ih
    | .call f a r, _ => simpa [Stmt.callSF, Main.Stmt.callS, Main.mkCall] using ih
    | .callIf cv f a, h0 =>
      have e : σ' cv = σ cv := List.map_inj_left.mp (h0 _ rfl) cv List.mem_cons_self
      simpa [Stmt.callSF, Main.Stmt.callS, Main.mkCall, e] using ih
    | .dispatch x fs a r, h0 =>
      have e : σ' x = σ x := List.map_inj_left.mp (h0 _ rfl) x List.mem_cons_self
      simpa [Stmt.callSF, Main.mkCall, e] using ih

/-- A frame's arguments and returns are among its statement's call values. -/
theorem call_vars_mem {σ : Val} : ∀ {pre : List Stmt} {c : Call},
    c ∈ (pre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ) →
      ∃ s ∈ pre, ∃ vs, Stmt.callVarsS s = some vs ∧ (∀ v ∈ c.args, v ∈ vs) ∧ ∀ v ∈ c.rets, v ∈ vs
  | [], _, h => by simp at h
  | s :: pre, c, h => by
    rw [List.filterMap_cons] at h
    match s, h with
    | .atom _, h => obtain ⟨s', hs', r⟩ := call_vars_mem (pre := pre) h; exact ⟨s', List.mem_cons_of_mem _ hs', r⟩
    | .ite .., h => obtain ⟨s', hs', r⟩ := call_vars_mem (pre := pre) h; exact ⟨s', List.mem_cons_of_mem _ hs', r⟩
    | .match_ .., h => obtain ⟨s', hs', r⟩ := call_vars_mem (pre := pre) h; exact ⟨s', List.mem_cons_of_mem _ hs', r⟩
    | .ret _, h => obtain ⟨s', hs', r⟩ := call_vars_mem (pre := pre) h; exact ⟨s', List.mem_cons_of_mem _ hs', r⟩
    | .call f a r, h =>
      simp only [Stmt.callSF, Main.Stmt.callS, List.map_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨_, List.mem_cons_self, _, rfl, fun v hv ↦ List.mem_append_left _ hv,
          fun v hv ↦ List.mem_append_right _ hv⟩
      · obtain ⟨s', hs', r⟩ := call_vars_mem (pre := pre) h; exact ⟨s', List.mem_cons_of_mem _ hs', r⟩
    | .callIf cv f a, h =>
      simp only [Stmt.callSF, Main.Stmt.callS, List.map_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨_, List.mem_cons_self, _, rfl, fun v hv ↦ List.mem_cons_of_mem _ hv, fun v hv ↦ by
          simp [Main.mkCall] at hv⟩
      · obtain ⟨s', hs', r⟩ := call_vars_mem (pre := pre) h; exact ⟨s', List.mem_cons_of_mem _ hs', r⟩
    | .dispatch x fs a r, h =>
      simp only [Stmt.callSF, List.map_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨_, List.mem_cons_self, _, rfl,
          fun v hv ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hv),
          fun v hv ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hv)⟩
      · obtain ⟨s', hs', r⟩ := call_vars_mem (pre := pre) h; exact ⟨s', List.mem_cons_of_mem _ hs', r⟩

theorem dispOk_congr {pre : List Stmt} {σ' σ : Val} (h : CallAg pre σ' σ) (hdo : ∀ s ∈ pre, DispOk σ s) :
    ∀ s ∈ pre, DispOk σ' s := fun s hs ↦ by
  match s, hs with
  | .dispatch x fs a r, hs =>
    have e : σ' x = σ x := callAg_v h hs rfl List.mem_cons_self
    obtain ⟨j, h1, h2, h3⟩ := hdo _ hs
    exact ⟨j, h1, h2, e.trans h3⟩
  | .atom _, _ => trivial
  | .call .., _ => trivial
  | .callIf .., _ => trivial
  | .ite .., _ => trivial
  | .match_ .., _ => trivial
  | .ret _, _ => trivial

/-- **A taken frame of a flat block holding at `C` under a valuation agreeing on the calls**: `C`
holds of it at the block's valuation. -/
theorem os_call_of_allOkAg {C : CallRel} {rd : Reader} {σ σ' : Val} {pre : List Stmt}
    (h : Whir.AllOk C rd σ' pre) (hag : CallAg pre σ' σ) (hdo : ∀ s ∈ pre, DispOk σ s)
    (hfl : ∀ s ∈ pre, ∀ x fs a r, s = .dispatch x fs a r → fs.length < 2 ^ 64 - 1)
    {c : Call} (hc : c ∈ (pre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ)) (ht : c.taken = true) :
    C c.f (c.args.map σ) (c.rets.map σ) := by
  obtain ⟨s, hs, vs, hv, ha, hr⟩ := call_vars_mem hc
  have e1 : c.args.map σ' = c.args.map σ := List.map_inj_left.mpr fun v hv' ↦ callAg_v hag hs hv (ha v hv')
  have e2 : c.rets.map σ' = c.rets.map σ := List.map_inj_left.mpr fun v hv' ↦ callAg_v hag hs hv (hr v hv')
  rw [← e1, ← e2]
  exact os_calls_of_allOkF h (dispOk_congr hag hdo) hfl c (by rw [calls_congr hag]; exact hc) ht

/-- **A named frame of a flat body proved at `osCR` on every memory holding `Lk`** is complete
placed on `Lk`, given its kind's placed statement at an optional bound. -/
theorem os_kid_namedX {Lk : Layout} {σ : Val} {pre : List Stmt}
    {Sp : FnId → List E → List E → Prop}
    (hall : ∀ rd, LowDef κ rd → MemL rd Lk → ∃ σ', AllOk (osCR rd Sp (OsXOk κ Lk)) rd σ' pre ∧ CallAg pre σ' σ)
    (hdo : ∀ s ∈ pre, DispOk σ s)
    (hfl : ∀ s ∈ pre, ∀ x fs a r, s = .dispatch x fs a r → fs.length < 2 ^ 64 - 1)
    (hex : ∃ rd0, LowDef κ rd0 ∧ MemL rd0 Lk)
    {c : Call} (hc : c ∈ (pre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ)) (ht : c.taken = true)
    {K : OsKind} (hK : osKindOf c.f = some K) {X : List E → List E → Prop}
    (hnamed : ∀ (args rets : List E), RegPtrs K.spec args (RegionL Lk) →
      (∀ rd, LowDef κ rd → MemL rd Lk → K.Pre rd args rets) → X args rets) :
    X (c.args.map σ) (c.rets.map σ) := by
  have hpre : ∀ rd, LowDef κ rd → MemL rd Lk → K.Pre rd (c.args.map σ) (c.rets.map σ) ∧
      OsXOk κ Lk K (c.args.map σ) := fun rd hl hm ↦ by
    obtain ⟨σ', hA, hag⟩ := hall rd hl hm
    have h := os_call_of_allOkAg hA hag hdo hfl hc ht
    unfold osCR at h; rw [hK] at h; exact h
  obtain ⟨rd0, hl0, hm0⟩ := hex
  exact hnamed _ _ (fixedReads_region (hpre rd0 hl0 hm0).2.1 ⟨rd0, hl0, hm0⟩)
    fun rd hl hm ↦ (hpre rd hl hm).1

theorem os_kid_namedO {Lk : Layout} {σ : Val} {pre : List Stmt}
    {Sp : FnId → List E → List E → Prop}
    (hall : ∀ rd, LowDef κ rd → MemL rd Lk → ∃ σ', AllOk (osCR rd Sp (OsXOk κ Lk)) rd σ' pre ∧ CallAg pre σ' σ)
    (hdo : ∀ s ∈ pre, DispOk σ s)
    (hfl : ∀ s ∈ pre, ∀ x fs a r, s = .dispatch x fs a r → fs.length < 2 ^ 64 - 1)
    (hex : ∃ rd0, LowDef κ rd0 ∧ MemL rd0 Lk)
    {c : Call} (hc : c ∈ (pre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ)) (ht : c.taken = true)
    {K : OsKind} (hK : osKindOf c.f = some K) {Bd : Option ℕ}
    (hnamed : ∀ (args rets : List E), RegPtrs K.spec args (RegionL Lk) →
      (∀ rd, LowDef κ rd → MemL rd Lk → K.Pre rd args rets) →
      CompleteAtO fs cert κ c.f Lk args (Returns rets) Bd) :
    CompleteAtO fs cert κ c.f Lk (c.args.map σ) (Returns (c.rets.map σ)) Bd :=
  os_kid_namedX hall hdo hfl hex hc ht hK hnamed

end
end LeanVM.Guest.B1.Arm
