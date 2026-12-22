/-
  LeanVM.Guest.B1.Main.MainGoalsG

  `main`'s raw signatures and raw leanPCS statements on an honest run, and its direct DA claim: `rawXD`,
  `rawSD`, `rawPD`, `checked_da`.

  The DA witness and `Da.MatrixWitness.Opens` are Benedikt Wagner's LeanDA formalization, as ported here.
-/

module

public import LeanVM.Guest.B1.Main.RawAt
public import LeanVM.Guest.B1.Main.RawPcsData
public import LeanVM.Guest.B1.Main.MainGoals
import LeanVM.Guest.B1.Main.Basic
import LeanVM.Guest.B1.Da.AtBase
import LeanVM.Protocol.Verifier.Load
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
* `hCover_takerX`, `hCover_takerS`, `hCover_takerP`: the coverage table's word at the slot of each region's
  taker `k` is `g` to `k`'s mark (the leanSPHINCS region after the leanXMSS one, the leanPCS region last);
* on `hLmain` (`hPos i`: `main`'s buffer `i`'s first word): `coverX_load`, `coverS_load`, `coverP_load` (any
  taker), `tableX_claim`, `tableS_claim`, `tableP_claim` (any slot), `opened_load` (the chain of the claims the
  raw leanPCS statements opened), `bytes_hold`, and the words' regions.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.Coverage (coveragePlan)
open LeanVM.Guest.B1 (bufL)
open LeanVM.Guest.B1.Da (reads_of_memL regionL_of_mem)
open LeanVM.Guest.B1.Digest (claimCells pcsCells)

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

theorem hMarkP_raw {k : ℕ} (hk : k < (hRawP s w).length) :
    hMarkP s w k = (hRawX s w).length + (hRawS s w).length + k := by
  simp [hMarkP, hk]

/-! ## The coverage table's words -/

theorem slotX_lt {k : ℕ} (hk : k < (slotsOf (xPlan s w)).length) : (slotsOf (xPlan s w))[k] < rX s w := by
  have := plan_lt _ _ _ _ (List.getElem_mem (l := slotsOf (xPlan s w)) hk)
  rw [List.length_append] at this
  exact this

theorem slotS_lt {k : ℕ} (hk : k < (slotsOf (sPlan s w)).length) : (slotsOf (sPlan s w))[k] < rY s w := by
  have := plan_lt _ _ _ _ (List.getElem_mem (l := slotsOf (sPlan s w)) hk)
  rw [List.length_append] at this
  exact this

theorem slotP_lt {k : ℕ} (hk : k < (slotsOf (pPlan s w)).length) : (slotsOf (pPlan s w))[k] < rP s w := by
  have := plan_lt _ _ _ _ (List.getElem_mem (l := slotsOf (pPlan s w)) hk)
  rw [List.length_append] at this
  exact this

/-- **The coverage word at leanXMSS taker `k`'s slot** is `g` to its mark. -/
theorem hCover_takerX {k : ℕ} (hk : k < (slotsOf (xPlan s w)).length) :
    (hCover s w)[(slotsOf (xPlan s w))[k]]? = some (gen ^ hMarkX s w k) := by
  rw [hCover_x s w (slotX_lt s w hk)]
  rw [show (slotsOf (xPlan s w)).idxOf (slotsOf (xPlan s w))[k] = k from idxOf_slot _ _ _ hk]

theorem hCover_takerS {k : ℕ} (hk : k < (slotsOf (sPlan s w)).length) :
    (hCover s w)[rX s w + (slotsOf (sPlan s w))[k]]? = some (gen ^ hMarkS s w k) := by
  rw [hCover_s s w (slotS_lt s w hk)]
  rw [show (slotsOf (sPlan s w)).idxOf (slotsOf (sPlan s w))[k] = k from idxOf_slot _ _ _ hk]

/-- **The coverage word at leanPCS taker `k`'s slot** is `g` to its mark. -/
theorem hCover_takerP {k : ℕ} (hk : k < (slotsOf (pPlan s w)).length) :
    (hCover s w)[rX s w + rY s w + (slotsOf (pPlan s w))[k]]? = some (gen ^ hMarkP s w k) := by
  rw [hCover_p s w (slotP_lt s w hk)]
  rw [show (slotsOf (pPlan s w)).idxOf (slotsOf (pPlan s w))[k] = k from idxOf_slot _ _ _ hk]

theorem length_flatMap_of {α β : Type} {f : α → List β} {w : ℕ} : ∀ (l : List α),
    (∀ a ∈ l, (f a).length = w) → (l.flatMap f).length = w * l.length
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.length_append, h a List.mem_cons_self,
      length_flatMap_of l fun b hb => h b (List.mem_cons_of_mem _ hb), List.length_cons]
    ring

/-! ## On `main`'s honest words -/

variable (fs : FnId → ℕ) (fp : ℕ)

/-- `main`'s buffer `i`'s first word. -/
abbrev hPos (i : ℕ) : ℕ := (mPos (hData iv s w) (fp + fs fn_idx% «main»)).getD i 0

theorem hOwn_length : (hOwn iv s w).length = 11 := rfl

theorem hOwn_mem {i : ℕ} (hi : i < 11) :
    (hPos iv s w fs fp i, (hOwn iv s w).getD i []) ∈ hLmain fs fp iv s w := by
  refine List.mem_append_left _ ?_
  have hb : (bases (fp + fs fn_idx% «main») (mSizes (hData iv s w))).length = 11 := by
    rw [length_bases]; rfl
  rw [bufL, List.mem_iff_getElem]
  refine ⟨i, by rw [List.length_zip, hb, hOwn_length]; omega, ?_⟩
  rw [List.getElem_zip]
  simp only [hPos, mPos]
  rw [List.getD_eq_getElem _ _ (by rw [hb]; exact hi),
    List.getD_eq_getElem _ _ (by rw [hOwn_length]; exact hi)]

variable {iv s w fs fp}

theorem hOwn_reads {rd : Reader} (h : MemL rd (hLmain fs fp iv s w)) {i : ℕ} (hi : i < 11) :
    ReadsAt rd (gen ^ hPos iv s w fs fp i) ((hOwn iv s w).getD i []) :=
  reads_of_memL h (hOwn_mem iv s w fs fp hi)

theorem hOwn_region {i k : ℕ} (hi : i < 11) (hk : k < ((hOwn iv s w).getD i []).length) :
    RegionL (hLmain fs fp iv s w) (hPos iv s w fs fp i + k) :=
  regionL_of_mem (hOwn_mem iv s w fs fp hi) hk

/-- The coverage table's word at `t`. -/
theorem cover_load {rd : Reader} (h : MemL rd (hLmain fs fp iv s w)) {t : ℕ} {v : E}
    (ht : (hCover s w)[t]? = some v) : LoadHolds rd (gen ^ hPos iv s w fs fp 4) t v := by
  obtain ⟨htl, rfl⟩ := List.getElem?_eq_some_iff.mp ht
  exact hOwn_reads h (i := 4) (by omega) t htl

theorem cover_region {t : ℕ} (ht : t < rX s w + rY s w + rP s w) :
    RegionL (hLmain fs fp iv s w) (hPos iv s w fs fp 4 + t) :=
  hOwn_region (i := 4) (by omega) (by
    show t < (hCover s w).length
    rw [hCover_length]; exact ht)

/-- **The coverage word at leanXMSS taker `k`'s slot**, read. -/
theorem coverX_load {rd : Reader} (h : MemL rd (hLmain fs fp iv s w)) {k : ℕ}
    (hk : k < (slotsOf (xPlan s w)).length) :
    LoadHolds rd (hm fs fp iv s w).a117 ((slotsOf (xPlan s w))[k]) (gen ^ hMarkX s w k) :=
  cover_load h (hCover_takerX s w hk)

/-- **The coverage word at leanSPHINCS taker `k`'s slot**, read. -/
theorem coverS_load {rd : Reader} (h : MemL rd (hLmain fs fp iv s w)) {k : ℕ}
    (hk : k < (slotsOf (sPlan s w)).length) :
    LoadHolds rd (hm fs fp iv s w).a117 (rX s w + (slotsOf (sPlan s w))[k]) (gen ^ hMarkS s w k) :=
  cover_load h (hCover_takerS s w hk)

/-- **The coverage word at leanPCS taker `k`'s slot**, read. -/
theorem coverP_load {rd : Reader} (h : MemL rd (hLmain fs fp iv s w)) {k : ℕ}
    (hk : k < (slotsOf (pPlan s w)).length) :
    LoadHolds rd (hm fs fp iv s w).a117 (rX s w + rY s w + (slotsOf (pPlan s w))[k])
      (gen ^ hMarkP s w k) :=
  cover_load h (hCover_takerP s w hk)

/-- The leanSPHINCS region's first coverage word is at `rX` words of the table. -/
theorem hm_spCover : (hm fs fp iv s w).spCover = gen ^ (hPos iv s w fs fp 4 + rX s w) := by
  rw [pow_add]; rfl

/-- The leanPCS region's first coverage word is at `rX + rY` words of the table. -/
theorem hm_pcCover : (hm fs fp iv s w).pcCover = gen ^ (hPos iv s w fs fp 4 + (rX s w + rY s w)) := by
  rw [pow_add, pow_add, ← mul_assoc]; rfl

/-- A table's words are among `main`'s: buffer `i` of `hOwn`, the cells `f a` of its entries, `wd` an entry. -/
theorem table_region {α : Type} {f : α → List E} {wd i : ℕ} {l : List α} (hi : i < 11)
    (hb : (hOwn iv s w).getD i [] = l.flatMap f) (hw : ∀ a ∈ l, (f a).length = wd) {t k : ℕ}
    (ht : t < l.length) (hk : k < wd) :
    RegionL (hLmain fs fp iv s w) (hPos iv s w fs fp i + wd * t + k) := by
  rw [Nat.add_assoc]
  refine hOwn_region hi ?_
  rw [hb, length_flatMap_of l hw]
  have h1 : wd * (t + 1) ≤ wd * l.length := Nat.mul_le_mul_left _ ht
  rw [Nat.mul_succ] at h1
  omega

/-- A claims table (the leanXMSS and leanSPHINCS buffers of `hOwn`) holds the cells `f c` of the claim `c` at
slot `t`. -/
theorem table_claim {α : Type} {f : α → Claim} {rd : Reader} {p : E} {cs : List α}
    (h : ReadsAt rd p (cs.flatMap fun c ↦ (f c).toList)) {t : ℕ} {c : α} (ht : cs[t]? = some c) :
    Sig.ClaimAt rd (p * gen ^ (claimCells * t)) (f c) := by
  obtain ⟨htl, rfl⟩ := List.getElem?_eq_some_iff.mp ht
  have hr := B1.Main.readsAt_flatMap_of (f := fun c ↦ (f c).toList) (w := claimCells) _
    (fun a _ => claimCells_length (f a)) h t htl
  intro i hi
  have := hr i (by rw [claimCells_length]; exact hi)
  simpa [List.getD_eq_getElem?_getD, hi] using this

/-- The leanXMSS table holds the claim at slot `t`. -/
theorem tableX_claim {rd : Reader} (h : MemL rd (hLmain fs fp iv s w)) {t : ℕ} {c : LeanXmssClaim}
    (ht : (s.claims.xmss ++ (xPlan s w).duplicates)[t]? = some c) :
    Sig.ClaimAt rd (gen ^ (hPos iv s w fs fp 1 + claimCells * t)) c.toClaim := by
  rw [pow_add]; exact table_claim (f := LeanXmssClaim.toClaim) (hOwn_reads h (i := 1) (by omega)) ht

theorem tableX_region {t k : ℕ} (ht : t < rX s w) (hk : k < claimCells) :
    RegionL (hLmain fs fp iv s w) (hPos iv s w fs fp 1 + claimCells * t + k) :=
  table_region (f := fun c : LeanXmssClaim ↦ c.toClaim.toList) (by omega) rfl
    (fun a _ => claimCells_length a.toClaim) (by simpa using ht) hk

/-- The leanSPHINCS table holds the claim at slot `t`. -/
theorem tableS_claim {rd : Reader} (h : MemL rd (hLmain fs fp iv s w)) {t : ℕ} {c : LeanSphincsClaim}
    (ht : (s.claims.sphincs ++ (sPlan s w).duplicates)[t]? = some c) :
    Sig.ClaimAt rd (gen ^ (hPos iv s w fs fp 2 + claimCells * t)) c.toClaim := by
  rw [pow_add]; exact table_claim (f := LeanSphincsClaim.toClaim) (hOwn_reads h (i := 2) (by omega)) ht

theorem tableS_region {t k : ℕ} (ht : t < rY s w) (hk : k < claimCells) :
    RegionL (hLmain fs fp iv s w) (hPos iv s w fs fp 2 + claimCells * t + k) :=
  table_region (f := fun c : LeanSphincsClaim ↦ c.toClaim.toList) (by omega) rfl
    (fun a _ => claimCells_length a.toClaim) (by simpa using ht) hk

/-- **The leanPCS table holds the statement at slot `t`**: its three cells at `pcsCells * t`. -/
theorem tableP_claim {rd : Reader} (h : MemL rd (hLmain fs fp iv s w)) {t : ℕ} {c : LeanPcs.Statement}
    (ht : (s.claims.pcs ++ (pPlan s w).duplicates)[t]? = some c) :
    ReadsAt rd (gen ^ (hPos iv s w fs fp 3 + pcsCells * t)) (LeanVM.Guest.Prover.pcsStatementCells c) := by
  obtain ⟨htl, rfl⟩ := List.getElem?_eq_some_iff.mp ht
  rw [pow_add]
  exact B1.Main.readsAt_flatMap_of (w := pcsCells) _ (fun a _ => pcsStatementCells_length a)
    (hOwn_reads h (i := 3) (by omega)) t htl

theorem tableP_region {t k : ℕ} (ht : t < rP s w) (hk : k < pcsCells) :
    RegionL (hLmain fs fp iv s w) (hPos iv s w fs fp 3 + pcsCells * t + k) :=
  table_region (f := LeanVM.Guest.Prover.pcsStatementCells) (by omega) rfl
    (fun a _ => pcsStatementCells_length a) (by simpa using ht) hk

/-! ## The chain of the claims opened -/

theorem length_chain : ((hOwn iv s w).getD 0 []).length = (hRawP s w).length + 1 := by
  show ((List.range ((hRawP s w).length + 1)).map _).length = _
  rw [List.length_map, List.length_range]

/-- **Cell `j` of the chain `pcs_opened`** is `g` to the claims of the first `j` raw leanPCS statements. -/
theorem opened_load {rd : Reader} (h : MemL rd (hLmain fs fp iv s w)) {j : ℕ}
    (hj : j ≤ (hRawP s w).length) :
    LoadHolds rd (gen ^ hPos iv s w fs fp 0) j (gen ^ hOpened s w j) := by
  have := hOwn_reads h (i := 0) (by omega) j (by rw [length_chain]; omega)
  simp only [hOwn, List.getD_cons_zero, List.getElem_map, List.getElem_range] at this
  exact this

theorem opened_region {j : ℕ} (hj : j ≤ (hRawP s w).length) :
    RegionL (hLmain fs fp iv s w) (hPos iv s w fs fp 0 + j) :=
  hOwn_region (i := 0) (by omega) (by rw [length_chain]; omega)

/-- The window table's first word: `exponent_tables`' table at `WIN_TAB_AT`. -/
abbrev hTab (fs : FnId → ℕ) (fp : ℕ) (iv : Digest256) (s : NodeStatement) (w : NodeWitness) : ℕ :=
  etB fs (mK0 (hData iv s w) fs fp) + winTabAt

/-- `main`'s window table pointer `tabsW` is `g^hTab`. -/
theorem hm_tabsW : (hm fs fp iv s w).tabsW = gen ^ hTab fs fp iv s w := by
  rw [MainIn.tabsW, word_winTab, hTab, pow_add]; rfl

theorem et_mem : (etB fs (mK0 (hData iv s w) fs fp), expTabAllWords) ∈ hLmain fs fp iv s w :=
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
  slot `(slotsOf p)[i]` of its region (`plan_raw`), whose coverage word is `g` to its mark
  (`hMarkX_raw`, `hMarkS_raw`) and whose table entry is its claim, the regions below `2^23`
  (`regions_lt`);
* `rawPD`: the raw leanPCS statements' data (`RawPData`): raw statement `j` is the statement of its claims,
  each opening accepted (`ps_verify`), its slot's coverage word is `g` to its mark (`ps_cover`, `hMarkP_raw`),
  the table holds its three cells there (`ps_claim`), cell `j` of the chain is `g` to the claims of the first
  `j` statements (`opened_load`, `ps_opened`), and the exponent table is among `main`'s words;
* `checked_da`: the checked DA claim's witness opens it, `da_verify`'s returns its cells.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.Coverage (coveragePlan)
open LeanVM.Guest.B1 (CompleteAtD Returns)
open LeanVM.Guest.B1.Da (reads_of_memL regionL_of_mem exists_of_length_succ wLog)
open LeanVM.Guest.B1.Digest (claimCells pcsCells)
open LeanVM.Protocol.Compile (Bytes Proof)

@[expose] public section

variable {bytecode : List K} {iv : Digest256} {s : NodeStatement} {w : NodeWitness}

/-! ## Bounds -/

/-- The coverage table is below `2^23`. -/
theorem regions_lt (hl : GuestLimits s w) : rX s w + rY s w + rP s w < 2 ^ 23 := by
  have := hl.planSlotsBelow2Pow23
  rw [coverage_eq] at this
  simp only [List.length_append] at this
  simp only [rX, rY, rP]
  omega

/-! ## The raw claims' slots -/

theorem xslot {i : ℕ} (hi : i < (hRawX s w).length) :
    ∃ hk : i < (slotsOf (xPlan s w)).length,
      (s.claims.xmss ++ (xPlan s w).duplicates)[(slotsOf (xPlan s w))[i]]? = some ((hRawX s w)[i]).1 := by
  obtain ⟨hk', hs, e, hc⟩ := plan_raw s.claims.xmss ((hRawX s w).map (·.1))
    (w.children.map (·.statement.claims.xmss)) (k := i) (by simpa using hi)
  rw [← e, List.getElem_map] at hc
  exact ⟨hs, hc⟩

theorem sslot {i : ℕ} (hi : i < (hRawS s w).length) :
    ∃ hk : i < (slotsOf (sPlan s w)).length,
      (s.claims.sphincs ++ (sPlan s w).duplicates)[(slotsOf (sPlan s w))[i]]? = some ((hRawS s w)[i]).1 := by
  obtain ⟨hk', hs, e, hc⟩ := plan_raw s.claims.sphincs ((hRawS s w).map (·.1))
    (w.children.map (·.statement.claims.sphincs)) (k := i) (by simpa using hi)
  rw [← e, List.getElem_map] at hc
  exact ⟨hs, hc⟩

theorem pslot {j : ℕ} (hj : j < (hRawP s w).length) :
    ∃ hk : j < (slotsOf (pPlan s w)).length,
      (s.claims.pcs ++ (pPlan s w).duplicates)[(slotsOf (pPlan s w))[j]]? = some ((hRawP s w)[j]).1 := by
  obtain ⟨hk', hs, e, hc⟩ := plan_raw s.claims.pcs ((hRawP s w).map (·.1))
    (w.children.map (·.statement.claims.pcs)) (k := j) (by simpa using hj)
  rw [← e, List.getElem_map] at hc
  exact ⟨hs, hc⟩

/-! ## The raw leanXMSS signatures -/

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ) (fp : ℕ)

section
variable {fs fp}

theorem xs_lt {i : ℕ} (hi : i < (hRawX s w).length) : (slotsOf (xPlan s w)).getD i 0 < rX s w := by
  obtain ⟨hk, -⟩ := xslot hi
  rw [List.getD_eq_getElem _ _ hk]
  exact slotX_lt s w hk

theorem xs_verify (hn : NodeRelation bytecode iv s w) (d0 : LeanXmssClaim × LeanXmss.Signature) {i : ℕ}
    (hi : i < (hRawX s w).length) :
    LeanXmss.verifyWithKeccak ((hRawX s w).getD i d0).1.1
      ((hRawX s w).getD i d0).1.2 ((hRawX s w).getD i d0).2 = true := by
  rw [List.getD_eq_getElem _ _ hi, ← LeanXmss.verify_eq_verifyWithKeccak]
  exact hn.signatureClaimsHeld.1 _ (List.getElem_mem hi)

theorem xs_cover {rd : Reader} (hL : MemL rd (hLmain fs fp iv s w)) {i : ℕ}
    (hi : i < (hRawX s w).length) :
    LoadHolds rd (gen ^ hPos iv s w fs fp 4) ((slotsOf (xPlan s w)).getD i 0) (gen ^ i) := by
  obtain ⟨hk, -⟩ := xslot hi
  have := coverX_load hL hk
  rw [hMarkX_raw s w hi] at this
  rw [List.getD_eq_getElem _ _ hk]
  exact this

theorem xs_claim {rd : Reader} (hL : MemL rd (hLmain fs fp iv s w))
    (d0 : LeanXmssClaim × LeanXmss.Signature) {i : ℕ} (hi : i < (hRawX s w).length) :
    Sig.ClaimAt rd (gen ^ (hPos iv s w fs fp 1 + claimCells * (slotsOf (xPlan s w)).getD i 0))
      (LeanXmssClaim.toClaim (((hRawX s w).getD i d0).1.1, ((hRawX s w).getD i d0).1.2)) := by
  obtain ⟨hk, hc⟩ := xslot hi
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hi]
  exact tableX_claim hL hc

theorem xs_regCover {i : ℕ} (hi : i < (hRawX s w).length) :
    RegionL (hLmain fs fp iv s w) (hPos iv s w fs fp 4 + (slotsOf (xPlan s w)).getD i 0) :=
  cover_region (by have := xs_lt hi; omega)

theorem xs_regClaim {i : ℕ} (hi : i < (hRawX s w).length) {k : ℕ} (hk : k < claimCells) :
    RegionL (hLmain fs fp iv s w) (hPos iv s w fs fp 1 + claimCells * (slotsOf (xPlan s w)).getD i 0 + k) :=
  tableX_region (xs_lt hi) hk

end

/-- **The raw leanXMSS signatures' honest data.** -/
def rawXD (hn : NodeRelation bytecode iv s w) (d0 : LeanXmssClaim × LeanXmss.Signature) :
    RawXData (hRawX s w).length (rX s w) (hPos iv s w fs fp 4) (hPos iv s w fs fp 1)
      (hLmain fs fp iv s w) where
  slot i := (slotsOf (xPlan s w)).getD i 0
  pk i := ((hRawX s w).getD i d0).1.1
  msg i := ((hRawX s w).getD i d0).1.2
  sig i := ((hRawX s w).getD i d0).2
  slot_lt _ hi := xs_lt hi
  verify _ hi := xs_verify hn d0 hi
  cover _ _ hL _ hi := xs_cover hL hi
  claim _ _ hL _ hi := xs_claim hL d0 hi
  regCover _ hi := xs_regCover hi
  regClaim _ hi _ hk := xs_regClaim hi hk

/-! ## The raw leanSPHINCS signatures -/

section
variable {fs fp}

theorem ss_lt {j : ℕ} (hj : j < (hRawS s w).length) : (slotsOf (sPlan s w)).getD j 0 < rY s w := by
  obtain ⟨hk, -⟩ := sslot hj
  rw [List.getD_eq_getElem _ _ hk]
  exact slotS_lt s w hk

theorem ss_verify (hn : NodeRelation bytecode iv s w) (d0 : LeanSphincsClaim × Sphincs.Signature) {j : ℕ}
    (hj : j < (hRawS s w).length) :
    Sphincs.OverPermutation.verifyWithKeccak ((hRawS s w).getD j d0).1.1 ((hRawS s w).getD j d0).1.2
      ((hRawS s w).getD j d0).2 = true := by
  rw [List.getD_eq_getElem _ _ hj, ← Sphincs.verify_eq_verifyWithKeccak]
  exact hn.signatureClaimsHeld.2.1 _ (List.getElem_mem hj)

theorem ss_cover {rd : Reader} (hL : MemL rd (hLmain fs fp iv s w)) {j : ℕ}
    (hj : j < (hRawS s w).length) :
    LoadHolds rd (gen ^ hPos iv s w fs fp 4) (rX s w + (slotsOf (sPlan s w)).getD j 0)
      (gen ^ ((hRawX s w).length + j)) := by
  obtain ⟨hk, -⟩ := sslot hj
  have := coverS_load hL hk
  rw [hMarkS_raw s w hj] at this
  rw [List.getD_eq_getElem _ _ hk]
  exact this

theorem ss_claim {rd : Reader} (hL : MemL rd (hLmain fs fp iv s w))
    (d0 : LeanSphincsClaim × Sphincs.Signature) {j : ℕ} (hj : j < (hRawS s w).length) :
    Sig.ClaimAt rd (gen ^ (hPos iv s w fs fp 2 + claimCells * (slotsOf (sPlan s w)).getD j 0))
      (LeanSphincsClaim.toClaim (((hRawS s w).getD j d0).1.1, ((hRawS s w).getD j d0).1.2)) := by
  obtain ⟨hk, hc⟩ := sslot hj
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hj]
  exact tableS_claim hL hc

theorem ss_regCover {j : ℕ} (hj : j < (hRawS s w).length) :
    RegionL (hLmain fs fp iv s w)
      (hPos iv s w fs fp 4 + (rX s w + (slotsOf (sPlan s w)).getD j 0)) :=
  cover_region (by have := ss_lt hj; omega)

theorem ss_regClaim {j : ℕ} (hj : j < (hRawS s w).length) {k : ℕ} (hk : k < claimCells) :
    RegionL (hLmain fs fp iv s w) (hPos iv s w fs fp 2 + claimCells * (slotsOf (sPlan s w)).getD j 0 + k) :=
  tableS_region (ss_lt hj) hk

end

/-- **The raw leanSPHINCS signatures' honest data.** -/
def rawSD (hn : NodeRelation bytecode iv s w) (d0 : LeanSphincsClaim × Sphincs.Signature) :
    RawSData (hRawS s w).length (rY s w) (rX s w) (hRawX s w).length (hPos iv s w fs fp 4)
      (hPos iv s w fs fp 2) (hTab fs fp iv s w) (hLmain fs fp iv s w) where
  slot j := (slotsOf (sPlan s w)).getD j 0
  pk j := ((hRawS s w).getD j d0).1.1
  msg j := ((hRawS s w).getD j d0).1.2
  sig j := ((hRawS s w).getD j d0).2
  slot_lt _ hj := ss_lt hj
  verify _ hj := ss_verify hn d0 hj
  cover _ _ hL _ hj := ss_cover hL hj
  claim _ _ hL _ hj := ss_claim hL d0 hj
  bytes _ _ hL := bytes_hold hL
  regCover _ hj := ss_regCover hj
  regClaim _ hj _ hk := ss_regClaim hj hk
  regBytes _ hv := bytes_region hv

/-! ## The raw leanPCS statements -/

section
variable {fs fp}

theorem ps_lt {j : ℕ} (hj : j < (hRawP s w).length) : (slotsOf (pPlan s w)).getD j 0 < rP s w := by
  obtain ⟨hk, -⟩ := pslot hj
  rw [List.getD_eq_getElem _ _ hk]
  exact slotP_lt s w hk

/-- **Raw leanPCS statement `j` is the statement of its claims, and each of its openings is accepted.** -/
theorem ps_verify (hn : NodeRelation bytecode iv s w) (d0 : LeanPcs.Statement × List (Bytes × Proof))
    {j : ℕ} (hj : j < (hRawP s w).length) :
    LeanPcs.statement (((hRawP s w).getD j d0).2.map (·.1)) = some ((hRawP s w).getD j d0).1 ∧
      ∀ o ∈ ((hRawP s w).getD j d0).2, LeanPcs.verify o.1 o.2 = true := by
  rw [List.getD_eq_getElem _ _ hj]
  exact ⟨hn.pcsStatementsHeld.raw_statement (List.getElem_mem hj),
    hn.pcsStatementsHeld.raw_verify (List.getElem_mem hj)⟩

/-- **The coverage word at raw leanPCS statement `j`'s slot**, from the leanPCS region's first word, is `g`
to its index after the raw signatures. -/
theorem ps_cover {rd : Reader} (hL : MemL rd (hLmain fs fp iv s w)) {j : ℕ}
    (hj : j < (hRawP s w).length) :
    LoadHolds rd (gen ^ (hPos iv s w fs fp 4 + (rX s w + rY s w))) ((slotsOf (pPlan s w)).getD j 0)
      (gen ^ ((hRawX s w).length + (hRawS s w).length + j)) := by
  obtain ⟨hk, -⟩ := pslot hj
  have := coverP_load hL hk
  rw [hMarkP_raw s w hj] at this
  rw [List.getD_eq_getElem _ _ hk, pow_add, loadHolds_mul_gen_pow]
  exact this

/-- **The leanPCS table holds raw statement `j`'s three cells at its slot.** -/
theorem ps_claim {rd : Reader} (hL : MemL rd (hLmain fs fp iv s w))
    (d0 : LeanPcs.Statement × List (Bytes × Proof)) {j : ℕ} (hj : j < (hRawP s w).length) :
    ReadsAt rd (gen ^ (hPos iv s w fs fp 3 + pcsCells * (slotsOf (pPlan s w)).getD j 0))
      (LeanVM.Guest.Prover.pcsStatementCells ((hRawP s w).getD j d0).1) := by
  obtain ⟨hk, hc⟩ := pslot hj
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hj]
  exact tableP_claim hL hc

/-- The chain's step at raw statement `j`: its claims' count. -/
theorem ps_opened (d0 : LeanPcs.Statement × List (Bytes × Proof)) {j : ℕ} (hj : j < (hRawP s w).length) :
    hOpened s w (j + 1) = hOpened s w j + ((hRawP s w).getD j d0).2.length := by
  rw [List.getD_eq_getElem _ _ hj, hOpened_succ s w hj]

theorem ps_regCover {j : ℕ} (hj : j < (hRawP s w).length) :
    RegionL (hLmain fs fp iv s w)
      (hPos iv s w fs fp 4 + (rX s w + rY s w) + (slotsOf (pPlan s w)).getD j 0) := by
  rw [Nat.add_assoc]
  exact cover_region (by have := ps_lt hj; omega)

theorem ps_regClaim {j : ℕ} (hj : j < (hRawP s w).length) {k : ℕ} (hk : k < pcsCells) :
    RegionL (hLmain fs fp iv s w) (hPos iv s w fs fp 3 + pcsCells * (slotsOf (pPlan s w)).getD j 0 + k) :=
  tableP_region (ps_lt hj) hk

end

/-- **The raw leanPCS statements' honest data.** -/
def rawPD (hn : NodeRelation bytecode iv s w) (d0 : LeanPcs.Statement × List (Bytes × Proof)) :
    RawPData (hRawP s w).length (rP s w) (hRawX s w).length (hRawS s w).length
      (hPos iv s w fs fp 4 + (rX s w + rY s w)) (hPos iv s w fs fp 3) (hPos iv s w fs fp 0)
      (etB fs (mK0 (hData iv s w) fs fp)) (hLmain fs fp iv s w) where
  slot j := (slotsOf (pPlan s w)).getD j 0
  st j := ((hRawP s w).getD j d0).1
  wj j := ((hRawP s w).getD j d0).2
  opened j := hOpened s w j
  slot_lt _ hj := ps_lt hj
  statement _ hj := (ps_verify hn d0 hj).1
  verify _ hj := (ps_verify hn d0 hj).2
  opened_succ _ hj := ps_opened d0 hj
  cover _ hL _ hj := ps_cover hL hj
  cells _ hL _ hj := ps_claim hL d0 hj
  chain _ hL _ hj := opened_load hL hj
  exp _ hL := reads_of_memL hL et_mem
  regCover _ hj := ps_regCover hj
  regCells _ hj _ hk := ps_regClaim hj hk
  regChain _ hj := opened_region hj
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
