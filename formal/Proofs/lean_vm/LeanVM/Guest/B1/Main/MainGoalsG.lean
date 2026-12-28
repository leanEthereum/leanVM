/-
  LeanVM.Guest.B1.Main.MainGoalsG

  `main`'s raw signatures and raw leanPCS statement on an honest run, and its direct DA claim:
  `rawXD`, `rawSD`, `rawPD`, `checked_da`.

  The DA witness and `Da.MatrixWitness.Opens` are Benedikt Wagner's LeanDA formalization, as ported here.
-/

module

public import LeanVM.Guest.B1.Main.RawAt
public import LeanVM.Guest.B1.Main.RawLeanPcsData
public import LeanVM.Guest.B1.Main.MainGoals
import LeanVM.Guest.B1.Main.Basic
import LeanVM.Guest.B1.Da.AtBase
public import LeanVM.Guest.Data.NameStrings
import Common.LeanXmss.Codec
import Common.LeanXmss.Bridge
import LeanVM.Guest.Memory.Uniform
import Mathlib.Data.List.GetD
import LeanVM.Guest.B1.Da.Witness
import LeanVM.Guest.B1.Main.Facts
import LeanVM.Guest.B1.Main.ExpTablesAt
import LeanVM.Facts.NodeRelation

/-!
# Reading `main`'s honest words

* `idxOf_slot`: the slots are taken once each, so the taker of slot `(slotsOf p)[k]` is `k`;
* `hMarkX_raw`, `hMarkS_raw`, `hMarkP_raw`: the marks of the raw claims;
* on `hLmain` (`hPos i`: `main`'s buffer `i`'s first word): a claim table's marks and words,
  whatever the table (`table_mark`, `table_region`), so `tableX_mark`, `tableS_mark`, `tableP_mark`
  (any taker); `tableX_claim`, `tableS_claim`, `tableP_claim` (any slot), `bytes_hold`, and the
  words' regions.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.Coverage (coveragePlan)
open LeanVM.Guest.B1 (bufL)
open LeanVM.Guest.B1.Da (reads_of_memL regionL_of_mem)
open LeanVM.Guest.B1.Digest (claimCells slotCells markE)

@[expose] public section

/-! ## Takers and marks -/

/-- **The taker of slot `(slotsOf p)[k]` is `k`.** -/
theorem idxOf_slot {α : Type} [BEq α] [LawfulBEq α] (D R : List α) (Cs : List (List α)) {k : ℕ}
    (hk : k < (slotsOf (coveragePlan D R Cs)).length) :
    (slotsOf (coveragePlan D R Cs)).idxOf (slotsOf (coveragePlan D R Cs))[k] = k :=
  (plan_nodup D R Cs).idxOf_getElem k hk

variable (iv : Digest256) (s : NodeStatement) (w : NodeWitness)

theorem hMarkX_raw {k : ℕ} (hk : k < (hRawX s w).length) : hMarkX s w k = k := by
  simp [hMarkX, hk]

theorem hMarkS_raw {k : ℕ} (hk : k < (hRawS s w).length) :
    hMarkS s w k = (hRawX s w).length + k := by
  simp [hMarkS, hk]

/-- The marks of the node's own leanPCS statements, the raw one then the merged one. -/
theorem hMarkP_own {k : ℕ} (hk : k < (hRawP s w).length + (hMergeP s w).length) :
    hMarkP s w k = (hRawX s w).length + (hRawS s w).length + k := by
  rw [hMarkP, ite_pos' hk]

theorem hMarkP_raw {k : ℕ} (hk : k < (hRawP s w).length) :
    hMarkP s w k = (hRawX s w).length + (hRawS s w).length + k :=
  hMarkP_own s w (by omega)

/-! ## On `main`'s honest words -/

variable (fs : FnId → ℕ) (fp : ℕ)

/-- `main`'s buffer `i`'s first word. -/
abbrev hPos (i : ℕ) : ℕ := (mPos (hData iv s w) (fp + fs fn_idx% «main»)).getD i 0

theorem hOwn_length : (hOwn iv s w).length = 9 := rfl

theorem hOwn_mem {i : ℕ} (hi : i < 9) :
    (hPos iv s w fs fp i, (hOwn iv s w).getD i []) ∈ hLmain fs fp iv s w := by
  refine List.mem_append_left _ ?_
  have hb : (bases (fp + fs fn_idx% «main») (mSizes (hData iv s w))).length = 9 := by
    rw [length_bases]; rfl
  rw [bufL, List.mem_iff_getElem]
  refine ⟨i, by rw [List.length_zip, hb, hOwn_length]; omega, ?_⟩
  rw [List.getElem_zip]
  simp only [hPos, mPos]
  rw [List.getD_eq_getElem _ _ (by rw [hb]; exact hi),
    List.getD_eq_getElem _ _ (by rw [hOwn_length]; exact hi)]

variable {iv s w fs fp}

theorem hOwn_reads {rd : Reader} (h : MemL rd (hLmain fs fp iv s w)) {i : ℕ} (hi : i < 9) :
    ReadsAt rd (gen ^ hPos iv s w fs fp i) ((hOwn iv s w).getD i []) :=
  reads_of_memL h (hOwn_mem iv s w fs fp hi)

theorem hOwn_region {i k : ℕ} (hi : i < 9) (hk : k < ((hOwn iv s w).getD i []).length) :
    RegionL (hLmain fs fp iv s w) (hPos iv s w fs fp i + k) :=
  regionL_of_mem (hOwn_mem iv s w fs fp hi) hk

section Table

variable {α : Type} [BEq α] [LawfulBEq α] {f : α → List E} {mark : ℕ → ℕ} {D R : List α}
  {Cs : List (List α)} {i : ℕ}

/-- **The mark of taker `k`'s slot of a claim table**, read: buffer `i` holds the table of the plan
of `D`, `R` and `Cs`, a claim's cells `f`, slot `t` marked `MARK · g^(mark (t's taker))`. -/
theorem table_mark (hf : ∀ a, (f a).length = claimCells) (hi : i < 9)
    (hown : (hOwn iv s w).getD i [] =
      slotRows f (fun t ↦ markE * gen ^ mark ((slotsOf (coveragePlan D R Cs)).idxOf t))
        (D ++ (coveragePlan D R Cs).duplicates))
    {rd : Reader} (h : MemL rd (hLmain fs fp iv s w)) {k : ℕ} (hk : k < (slotsOf (coveragePlan D R Cs)).length) :
    LoadHolds rd (gen ^ (hPos iv s w fs fp i + slotCells * (slotsOf (coveragePlan D R Cs))[k])) claimCells
      (markE * gen ^ mark k) := by
  have hr := hOwn_reads h hi
  rw [hown] at hr
  have := (slotRows_slot hf hr (List.getElem?_eq_getElem (plan_lt D R Cs _ (List.getElem_mem hk)))).2
  rw [idxOf_slot D R Cs hk] at this
  rw [pow_add, loadHolds_mul_gen_pow]
  exact this

omit [BEq α] [LawfulBEq α] in
/-- A cell of a slot of the claim table in buffer `i` is one of `main`'s words. -/
theorem table_region (hf : ∀ a, (f a).length = claimCells) (hi : i < 9) {mk : ℕ → E} {l : List α}
    (hown : (hOwn iv s w).getD i [] = slotRows f mk l) {t k : ℕ} (ht : t < l.length) (hk : k < slotCells) :
    RegionL (hLmain fs fp iv s w) (hPos iv s w fs fp i + slotCells * t + k) := by
  rw [Nat.add_assoc]
  refine hOwn_region hi ?_
  rw [hown, length_slotRows hf]
  simp only [slotCells] at hk ⊢
  omega

end Table

/-- The leanXMSS table holds the claim at slot `t`. -/
theorem tableX_claim {rd : Reader} (h : MemL rd (hLmain fs fp iv s w)) {t : ℕ} {c : LeanXmssClaim}
    (ht : (s.claims.xmss ++ (xPlan s w).duplicates)[t]? = some c) :
    Sig.ClaimAt rd (gen ^ (hPos iv s w fs fp 0 + slotCells * t)) c.toClaim := fun i hi ↦ by
  rw [pow_add, loadHolds_mul_gen_pow]
  exact (slotRows_slot (fun c : LeanXmssClaim ↦ claimCells_length c.toClaim) (hOwn_reads h (i := 0) (by omega))
    ht).1 i hi

/-- **The mark of leanXMSS taker `k`'s slot**, read. -/
theorem tableX_mark {rd : Reader} (h : MemL rd (hLmain fs fp iv s w)) {k : ℕ}
    (hk : k < (slotsOf (xPlan s w)).length) :
    LoadHolds rd (gen ^ (hPos iv s w fs fp 0 + slotCells * (slotsOf (xPlan s w))[k])) claimCells
      (markE * gen ^ hMarkX s w k) :=
  table_mark (f := fun c : LeanXmssClaim ↦ c.toClaim.toList) (mark := hMarkX s w)
    (fun c ↦ claimCells_length c.toClaim) (i := 0) (by omega) rfl h hk

theorem tableX_region {t k : ℕ} (ht : t < rX s w) (hk : k < slotCells) :
    RegionL (hLmain fs fp iv s w) (hPos iv s w fs fp 0 + slotCells * t + k) :=
  table_region (f := fun c : LeanXmssClaim ↦ c.toClaim.toList) (fun c ↦ claimCells_length c.toClaim) (i := 0)
    (by omega) rfl (by rw [List.length_append]; exact ht) hk

/-- The leanSPHINCS table holds the claim at slot `t`. -/
theorem tableS_claim {rd : Reader} (h : MemL rd (hLmain fs fp iv s w)) {t : ℕ} {c : LeanSphincsClaim}
    (ht : (s.claims.sphincs ++ (sPlan s w).duplicates)[t]? = some c) :
    Sig.ClaimAt rd (gen ^ (hPos iv s w fs fp 1 + slotCells * t)) c.toClaim := fun i hi ↦ by
  rw [pow_add, loadHolds_mul_gen_pow]
  exact (slotRows_slot (fun c : LeanSphincsClaim ↦ claimCells_length c.toClaim)
    (hOwn_reads h (i := 1) (by omega)) ht).1 i hi

/-- **The mark of leanSPHINCS taker `k`'s slot**, read. -/
theorem tableS_mark {rd : Reader} (h : MemL rd (hLmain fs fp iv s w)) {k : ℕ}
    (hk : k < (slotsOf (sPlan s w)).length) :
    LoadHolds rd (gen ^ (hPos iv s w fs fp 1 + slotCells * (slotsOf (sPlan s w))[k])) claimCells
      (markE * gen ^ hMarkS s w k) :=
  table_mark (f := fun c : LeanSphincsClaim ↦ c.toClaim.toList) (mark := hMarkS s w)
    (fun c ↦ claimCells_length c.toClaim) (i := 1) (by omega) rfl h hk

theorem tableS_region {t k : ℕ} (ht : t < rY s w) (hk : k < slotCells) :
    RegionL (hLmain fs fp iv s w) (hPos iv s w fs fp 1 + slotCells * t + k) :=
  table_region (f := fun c : LeanSphincsClaim ↦ c.toClaim.toList) (fun c ↦ claimCells_length c.toClaim) (i := 1)
    (by omega) rfl (by rw [List.length_append]; exact ht) hk

/-- **The leanPCS table holds the statement at slot `t`**: its five cells at `slotCells * t`. -/
theorem tableP_claim {rd : Reader} (h : MemL rd (hLmain fs fp iv s w)) {t : ℕ} {c : LeanPcs.Statement}
    (ht : (s.claims.leanPcs ++ (pPlan s w).duplicates)[t]? = some c) :
    ReadsAt rd (gen ^ (hPos iv s w fs fp 2 + slotCells * t)) (LeanVM.Guest.Prover.leanPcsStatementCells c) :=
  fun i hi ↦ by
  have hi' : i < claimCells := by rwa [leanPcsStatementCells_length] at hi
  rw [pow_add, loadHolds_mul_gen_pow, ← List.getD_eq_getElem _ 0 hi]
  exact (slotRows_slot leanPcsStatementCells_length (hOwn_reads h (i := 2) (by omega)) ht).1 i hi'

/-- **The mark of leanPCS taker `k`'s slot**, read. -/
theorem tableP_mark {rd : Reader} (h : MemL rd (hLmain fs fp iv s w)) {k : ℕ}
    (hk : k < (slotsOf (pPlan s w)).length) :
    LoadHolds rd (gen ^ (hPos iv s w fs fp 2 + slotCells * (slotsOf (pPlan s w))[k])) claimCells
      (markE * gen ^ hMarkP s w k) :=
  table_mark (f := LeanVM.Guest.Prover.leanPcsStatementCells) (mark := hMarkP s w) leanPcsStatementCells_length (i := 2)
    (by omega) rfl h hk

theorem tableP_region {t k : ℕ} (ht : t < rP s w) (hk : k < slotCells) :
    RegionL (hLmain fs fp iv s w) (hPos iv s w fs fp 2 + slotCells * t + k) :=
  table_region (f := LeanVM.Guest.Prover.leanPcsStatementCells) leanPcsStatementCells_length (i := 2) (by omega) rfl
    (by rw [List.length_append]; exact ht) hk

/-- The window table's first word: `exponent_tables`' table at `WIN_TAB_AT`. -/
abbrev hTab (fs : FnId → ℕ) (fp : ℕ) (iv : Digest256) (s : NodeStatement) (w : NodeWitness) : ℕ :=
  etB (mK0 (hData iv s w) fs fp) + winTabAt

/-- `main`'s window table pointer `tabsW` is `g^hTab`. -/
theorem hm_tabsW : (hm fs fp iv s w).tabsW = gen ^ hTab fs fp iv s w := by
  rw [MainIn.tabsW, word_winTab, hTab, pow_add]; rfl

theorem et_mem : (etB (mK0 (hData iv s w) fs fp), expTabAllWords) ∈ hLmain fs fp iv s w :=
  List.mem_append_right _ List.mem_cons_self

/-- **The window table's first `256` words** are their indices. -/
theorem bytes_hold {rd : Reader} (h : MemL rd (hLmain fs fp iv s w)) :
    Sig.ByteBits rd (gen ^ hTab fs fp iv s w) := fun v hv => by
  have hw := (expTables_of_reads (reads_of_memL h et_mem)).2.1 v (lt_of_lt_of_le hv (by decide))
  rw [hTab, pow_add, loadHolds_mul_gen_pow, word_eOfNat]
  exact hw

theorem bytes_region {v : ℕ} (hv : v < 256) :
    RegionL (hLmain fs fp iv s w) (hTab fs fp iv s w + v) := by
  rw [hTab, Nat.add_assoc]
  exact regionL_of_mem et_mem
    (lt_of_lt_of_le (Nat.add_lt_add_left hv _) (by rw [length_expTabAllWords]; decide))

end
end LeanVM.Guest.B1.Main

/-!
# `main`'s raw signatures and checked DA claim, honestly

For a statement `s` held by `w` (`NodeRelation`) within the deployed limits (`Limits`), on `main`'s
honest words `hLmain`:

* `rawXD`, `rawSD`: the raw signatures' data (`RawXData`, `RawSData`): raw signature `i` takes
  slot `(slotsOf p)[i]` of its region (`plan_raw`), which holds its claim, then `MARK · g` to its
  index (`hMarkX_raw`, `hMarkS_raw`), the regions' slots below `2^20` (`regions_lt`);
* `rawPD`: the raw leanPCS statement's data (`RawPData`): raw statement `j` is the statement of its
  claims, each opening proof accepted (`ps_verify`), its slot holds its five cells (`ps_claim`),
  then `MARK · g` to its index (`ps_mark`, `hMarkP_raw`), and the exponent table is among `main`'s
  words;
* `checked_da`: the checked DA claim's witness opens it, `da_verify`'s returns its cells.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.Coverage (coveragePlan)
open LeanVM.Guest.B1 (Returns)
open LeanVM.Guest.B1.Da (reads_of_memL regionL_of_mem exists_of_length_succ wLog)
open LeanVM.Guest.B1.Digest (claimCells slotCells markE)
open LeanVM.Protocol.Compile (Bytes Proof)

@[expose] public section

variable {bytecode : List K} {iv : Digest256} {s : NodeStatement} {w : NodeWitness}

/-! ## Bounds -/

/-- The regions' slots are below `2^20`. -/
theorem regions_lt (hl : GuestLimits s w) : rX s w + rY s w + rP s w < 2 ^ 20 := by
  have := hl.planSlotsBelow2Pow20
  rw [coverage_eq] at this
  simp only [List.length_append] at this
  simp only [rX, rY, rP]
  omega

/-! ## The raw claims' slots -/

/-- **Raw claim `i` takes slot `(slotsOf p)[i]` of its plan's table, which holds it**, the claim
`f` reads of raw item `i`. -/
theorem raw_slot {α β : Type} [BEq α] [LawfulBEq α] (D : List α) (f : β → α) (R : List β)
    (Cs : List (List α)) {i : ℕ} (hi : i < R.length) :
    ∃ hk : i < (slotsOf (coveragePlan D (R.map f) Cs)).length,
      (D ++ (coveragePlan D (R.map f) Cs).duplicates)[(slotsOf (coveragePlan D (R.map f) Cs))[i]]? =
        some (f R[i]) := by
  obtain ⟨hk', hs, e, hc⟩ := plan_raw D (R.map f) Cs (k := i) (by simpa using hi)
  rw [← e, List.getElem_map] at hc
  exact ⟨hs, hc⟩

theorem xslot {i : ℕ} (hi : i < (hRawX s w).length) :
    ∃ hk : i < (slotsOf (xPlan s w)).length,
      (s.claims.xmss ++ (xPlan s w).duplicates)[(slotsOf (xPlan s w))[i]]? = some ((hRawX s w)[i]).1 :=
  raw_slot _ Prod.fst _ _ hi

theorem sslot {i : ℕ} (hi : i < (hRawS s w).length) :
    ∃ hk : i < (slotsOf (sPlan s w)).length,
      (s.claims.sphincs ++ (sPlan s w).duplicates)[(slotsOf (sPlan s w))[i]]? = some ((hRawS s w)[i]).1 :=
  raw_slot _ Prod.fst _ _ hi

/-- **The raw leanPCS statement or the merged one `k`** (the raw first) takes slot `(slotsOf pPlan)[k]` of the
leanPCS table, which holds it. -/
theorem pslotAll {k : ℕ} (hk : k < (w.rawLeanPcs.map (·.1) ++ w.mergedLeanPcs.toList).length) :
    ∃ hk' : k < (slotsOf (pPlan s w)).length,
      (s.claims.leanPcs ++ (pPlan s w).duplicates)[(slotsOf (pPlan s w))[k]]? =
        some (w.rawLeanPcs.map (·.1) ++ w.mergedLeanPcs.toList)[k] := by
  obtain ⟨_hk', hs, e, hc⟩ := plan_raw s.claims.leanPcs (w.rawLeanPcs.map (·.1) ++ w.mergedLeanPcs.toList)
    (w.children.map (·.statement.claims.leanPcs)) hk
  rw [← e] at hc
  exact ⟨hs, hc⟩

theorem pslot {j : ℕ} (hj : j < (hRawP s w).length) :
    ∃ hk : j < (slotsOf (pPlan s w)).length,
      (s.claims.leanPcs ++ (pPlan s w).duplicates)[(slotsOf (pPlan s w))[j]]? = some ((hRawP s w)[j]).1 := by
  have hj' : j < (w.rawLeanPcs.map (·.1)).length := by rw [List.length_map]; exact hj
  obtain ⟨hk, hc⟩ := pslotAll (s := s) (w := w) (k := j) (by rw [List.length_append]; omega)
  rw [List.getElem_append_left hj', List.getElem_map] at hc
  exact ⟨hk, hc⟩

/-- **The merged statement `j`** takes slot `(slotsOf pPlan)[nrp + j]` of the leanPCS table, which holds it. -/
theorem mslot {j : ℕ} (hj : j < (hMergeP s w).length) :
    ∃ hk : (hRawP s w).length + j < (slotsOf (pPlan s w)).length,
      (s.claims.leanPcs ++ (pPlan s w).duplicates)[(slotsOf (pPlan s w))[(hRawP s w).length + j]]? =
        some ((hMergeP s w)[j]) := by
  have hl : (w.rawLeanPcs.map (·.1)).length = (hRawP s w).length := List.length_map ..
  obtain ⟨hk, hc⟩ := pslotAll (s := s) (w := w) (k := (hRawP s w).length + j)
    (by rw [List.length_append, hl]; exact Nat.add_lt_add_left hj _)
  rw [List.getElem_append_right (by omega)] at hc
  simp only [hl, Nat.add_sub_cancel_left] at hc
  exact ⟨hk, hc⟩

/-! ## The raw leanXMSS signatures -/

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ) (fp : ℕ)

section
variable {fs fp}

theorem xs_lt {i : ℕ} (hi : i < (hRawX s w).length) : (slotsOf (xPlan s w)).getD i 0 < rX s w := by
  obtain ⟨hk, -⟩ := xslot hi
  have := plan_lt _ _ _ _ (List.getElem_mem (l := slotsOf (xPlan s w)) hk)
  rw [List.length_append] at this
  rwa [List.getD_eq_getElem _ _ hk]

theorem xs_verify (hn : NodeRelation bytecode iv s w) (d0 : LeanXmssClaim × LeanXmss.Signature) {i : ℕ}
    (hi : i < (hRawX s w).length) :
    LeanXmss.verifyWithKeccak ((hRawX s w).getD i d0).1.1
      ((hRawX s w).getD i d0).1.2 ((hRawX s w).getD i d0).2 = true := by
  rw [List.getD_eq_getElem _ _ hi, ← LeanXmss.verify_eq_verifyWithKeccak]
  exact hn.signatureClaimsHeld.1 _ (List.getElem_mem hi)

theorem xs_mark {rd : Reader} (hL : MemL rd (hLmain fs fp iv s w)) {i : ℕ}
    (hi : i < (hRawX s w).length) :
    LoadHolds rd (gen ^ (hPos iv s w fs fp 0 + slotCells * (slotsOf (xPlan s w)).getD i 0)) claimCells
      (markE * gen ^ i) := by
  obtain ⟨hk, -⟩ := xslot hi
  have := tableX_mark hL hk
  rw [hMarkX_raw s w hi] at this
  rw [List.getD_eq_getElem _ _ hk]
  exact this

theorem xs_claim {rd : Reader} (hL : MemL rd (hLmain fs fp iv s w))
    (d0 : LeanXmssClaim × LeanXmss.Signature) {i : ℕ} (hi : i < (hRawX s w).length) :
    Sig.ClaimAt rd (gen ^ (hPos iv s w fs fp 0 + slotCells * (slotsOf (xPlan s w)).getD i 0))
      (LeanXmssClaim.toClaim (((hRawX s w).getD i d0).1.1, ((hRawX s w).getD i d0).1.2)) := by
  obtain ⟨hk, hc⟩ := xslot hi
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hi]
  exact tableX_claim hL hc

theorem xs_regSlot {i : ℕ} (hi : i < (hRawX s w).length) {k : ℕ} (hk : k < slotCells) :
    RegionL (hLmain fs fp iv s w) (hPos iv s w fs fp 0 + slotCells * (slotsOf (xPlan s w)).getD i 0 + k) :=
  tableX_region (xs_lt hi) hk

end

/-- **The raw leanXMSS signatures' honest data.** -/
def rawXD (hn : NodeRelation bytecode iv s w) (d0 : LeanXmssClaim × LeanXmss.Signature) :
    RawXData (hRawX s w).length (rX s w) (hPos iv s w fs fp 0)
      (hLmain fs fp iv s w) where
  slot i := (slotsOf (xPlan s w)).getD i 0
  pk i := ((hRawX s w).getD i d0).1.1
  msg i := ((hRawX s w).getD i d0).1.2
  sig i := ((hRawX s w).getD i d0).2
  slot_lt _ hi := xs_lt hi
  verify _ hi := xs_verify hn d0 hi
  mark _ _ hL _ hi := xs_mark hL hi
  claim _ _ hL _ hi := xs_claim hL d0 hi
  regSlot _ hi _ hk := xs_regSlot hi hk

/-! ## The raw leanSPHINCS signatures -/

section
variable {fs fp}

theorem ss_lt {j : ℕ} (hj : j < (hRawS s w).length) : (slotsOf (sPlan s w)).getD j 0 < rY s w := by
  obtain ⟨hk, -⟩ := sslot hj
  have := plan_lt _ _ _ _ (List.getElem_mem (l := slotsOf (sPlan s w)) hk)
  rw [List.length_append] at this
  rwa [List.getD_eq_getElem _ _ hk]

theorem ss_verify (hn : NodeRelation bytecode iv s w) (d0 : LeanSphincsClaim × Sphincs.Signature) {j : ℕ}
    (hj : j < (hRawS s w).length) :
    Sphincs.OverPermutation.verifyWithKeccak ((hRawS s w).getD j d0).1.1 ((hRawS s w).getD j d0).1.2
      ((hRawS s w).getD j d0).2 = true := by
  rw [List.getD_eq_getElem _ _ hj, ← Sphincs.verify_eq_verifyWithKeccak]
  exact hn.signatureClaimsHeld.2.1 _ (List.getElem_mem hj)

theorem ss_mark {rd : Reader} (hL : MemL rd (hLmain fs fp iv s w)) {j : ℕ}
    (hj : j < (hRawS s w).length) :
    LoadHolds rd (gen ^ (hPos iv s w fs fp 1 + slotCells * (slotsOf (sPlan s w)).getD j 0)) claimCells
      (markE * gen ^ ((hRawX s w).length + j)) := by
  obtain ⟨hk, -⟩ := sslot hj
  have := tableS_mark hL hk
  rw [hMarkS_raw s w hj] at this
  rw [List.getD_eq_getElem _ _ hk]
  exact this

theorem ss_claim {rd : Reader} (hL : MemL rd (hLmain fs fp iv s w))
    (d0 : LeanSphincsClaim × Sphincs.Signature) {j : ℕ} (hj : j < (hRawS s w).length) :
    Sig.ClaimAt rd (gen ^ (hPos iv s w fs fp 1 + slotCells * (slotsOf (sPlan s w)).getD j 0))
      (LeanSphincsClaim.toClaim (((hRawS s w).getD j d0).1.1, ((hRawS s w).getD j d0).1.2)) := by
  obtain ⟨hk, hc⟩ := sslot hj
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hj]
  exact tableS_claim hL hc

theorem ss_regSlot {j : ℕ} (hj : j < (hRawS s w).length) {k : ℕ} (hk : k < slotCells) :
    RegionL (hLmain fs fp iv s w) (hPos iv s w fs fp 1 + slotCells * (slotsOf (sPlan s w)).getD j 0 + k) :=
  tableS_region (ss_lt hj) hk

end

/-- **The raw leanSPHINCS signatures' honest data.** -/
def rawSD (hn : NodeRelation bytecode iv s w) (d0 : LeanSphincsClaim × Sphincs.Signature) :
    RawSData (hRawS s w).length (rY s w) (hRawX s w).length (hPos iv s w fs fp 1)
      (hTab fs fp iv s w) (hLmain fs fp iv s w) where
  slot j := (slotsOf (sPlan s w)).getD j 0
  pk j := ((hRawS s w).getD j d0).1.1
  msg j := ((hRawS s w).getD j d0).1.2
  sig j := ((hRawS s w).getD j d0).2
  slot_lt _ hj := ss_lt hj
  verify _ hj := ss_verify hn d0 hj
  mark _ _ hL _ hj := ss_mark hL hj
  claim _ _ hL _ hj := ss_claim hL d0 hj
  bytes _ _ hL := bytes_hold hL
  regSlot _ hj _ hk := ss_regSlot hj hk
  regBytes _ hv := bytes_region hv

/-! ## The raw leanPCS statement -/

section
variable {fs fp}

theorem ps_lt {j : ℕ} (hj : j < (hRawP s w).length) : (slotsOf (pPlan s w)).getD j 0 < rP s w := by
  obtain ⟨hk, -⟩ := pslot hj
  have := plan_lt _ _ _ _ (List.getElem_mem (l := slotsOf (pPlan s w)) hk)
  rw [List.length_append] at this
  rwa [List.getD_eq_getElem _ _ hk]

/-- **Raw leanPCS statement `j` is the statement of its claims, and each of its opening proofs is
accepted.** -/
theorem ps_verify (hn : NodeRelation bytecode iv s w) (d0 : LeanPcs.Statement × List OpenedLeanPcsClaim)
    {j : ℕ} (hj : j < (hRawP s w).length) :
    LeanPcs.statement (((hRawP s w).getD j d0).2.map (·.1)) = some ((hRawP s w).getD j d0).1 ∧
      ∀ o ∈ ((hRawP s w).getD j d0).2, LeanPcs.verify o.1 o.2 = true := by
  rw [List.getD_eq_getElem _ _ hj]
  exact ⟨NodeWitness.rawLeanPcs_statement (List.getElem_mem hj),
    hn.leanPcsStatementsHeld.raw_verify (List.getElem_mem hj)⟩

/-- **The mark of raw leanPCS statement `j`'s slot** is `MARK · g` to its index after the raw
signatures. -/
theorem ps_mark {rd : Reader} (hL : MemL rd (hLmain fs fp iv s w)) {j : ℕ}
    (hj : j < (hRawP s w).length) :
    LoadHolds rd (gen ^ (hPos iv s w fs fp 2 + slotCells * (slotsOf (pPlan s w)).getD j 0)) claimCells
      (markE * gen ^ ((hRawX s w).length + (hRawS s w).length + j)) := by
  obtain ⟨hk, -⟩ := pslot hj
  have := tableP_mark hL hk
  rw [hMarkP_raw s w hj] at this
  rw [List.getD_eq_getElem _ _ hk]
  exact this

/-- **The leanPCS table holds raw statement `j`'s five cells at its slot.** -/
theorem ps_claim {rd : Reader} (hL : MemL rd (hLmain fs fp iv s w))
    (d0 : LeanPcs.Statement × List OpenedLeanPcsClaim) {j : ℕ} (hj : j < (hRawP s w).length) :
    ReadsAt rd (gen ^ (hPos iv s w fs fp 2 + slotCells * (slotsOf (pPlan s w)).getD j 0))
      (LeanVM.Guest.Prover.leanPcsStatementCells ((hRawP s w).getD j d0).1) := by
  obtain ⟨hk, hc⟩ := pslot hj
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hj]
  exact tableP_claim hL hc

theorem ps_regSlot {j : ℕ} (hj : j < (hRawP s w).length) {k : ℕ} (hk : k < slotCells) :
    RegionL (hLmain fs fp iv s w) (hPos iv s w fs fp 2 + slotCells * (slotsOf (pPlan s w)).getD j 0 + k) :=
  tableP_region (ps_lt hj) hk

end

/-- **The raw leanPCS statement's honest data.** -/
def rawPD (hn : NodeRelation bytecode iv s w) (d0 : LeanPcs.Statement × List OpenedLeanPcsClaim) :
    RawPData (hRawP s w).length (rP s w) (hRawX s w).length (hRawS s w).length
      (hPos iv s w fs fp 2)
      (etB (mK0 (hData iv s w) fs fp)) (hLmain fs fp iv s w) where
  slot j := (slotsOf (pPlan s w)).getD j 0
  st j := ((hRawP s w).getD j d0).1
  wj j := ((hRawP s w).getD j d0).2
  slot_lt _ hj := ps_lt hj
  statement _ hj := (ps_verify hn d0 hj).1
  verify _ hj := (ps_verify hn d0 hj).2
  mark _ hL _ hj := ps_mark hL hj
  cells _ hL _ hj := ps_claim hL d0 hj
  exp _ hL := reads_of_memL hL et_mem
  regSlot _ hj _ hk := ps_regSlot hj hk
  regExp _ hv := regionL_of_mem et_mem hv

/-! ## The direct DA claim -/

/-- **The checked DA claim**, when `main` checks one: its witness opens its root and vector
challenge, `da_verify`'s returns its cells. -/
theorem checked_da (hn : NodeRelation bytecode iv s w) (h1 : (hm fs fp iv s w).nd = 1) :
    ∃ p, w.daMatrix = some p ∧ (hm fs fp iv s w).daR = daCells p.1 ∧
      p.2.Opens p.1.daRoot p.1.membershipChallenge := by
  have hda := hn.daDigestHeld
  obtain ⟨p, hw⟩ : ∃ p, w.daMatrix = some p := by
    cases hw : w.daMatrix with
    | none => simp [hm, hData, MainData.toIn, hw] at h1
    | some p => exact ⟨p, rfl⟩
  rw [DaDigestHeld, hw] at hda
  exact ⟨p, hw, by simp [hm, hData, MainData.toIn, hw], hda.2⟩

end
end LeanVM.Guest.B1.Main
