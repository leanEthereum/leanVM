/-
  LeanVM.Guest.B1.Main.MainGoalsG

  `main`'s raw signatures on an honest run, and its direct DA claim: `rawXD`, `rawSD`,
  `checked_da`.

  The DA witness and `Da.MatrixWitness.Opens` are Benedikt Wagner's LeanDA formalization, as ported here.
-/

module

public import LeanVM.Guest.B1.Main.RawAt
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

/-!
# Reading `main`'s honest words

* `idxOf_slot`: the slots are taken once each, so the taker of slot `(slotsOf p)[k]` is `k`;
* `hMarkX_raw`, `hMarkS_raw`: the marks of the raw claims;
* on `hLmain` (`hPos i`: `main`'s buffer `i`'s first word): `tableX_mark`, `tableS_mark` (any taker),
  `tableX_claim`, `tableS_claim` (any slot), `bytes_hold`, and the words' regions.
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

/-! ## The regions -/

/-- The leanXMSS and leanSPHINCS regions' sizes. -/
abbrev rX : ℕ := s.claims.xmss.length + (xPlan s w).duplicates.length
abbrev rY : ℕ := s.claims.sphincs.length + (sPlan s w).duplicates.length

theorem slotX_lt {k : ℕ} (hk : k < (slotsOf (xPlan s w)).length) : (slotsOf (xPlan s w))[k] < rX s w := by
  have := plan_lt _ _ _ _ (List.getElem_mem (l := slotsOf (xPlan s w)) hk)
  rw [List.length_append] at this
  exact this

theorem slotS_lt {k : ℕ} (hk : k < (slotsOf (sPlan s w)).length) : (slotsOf (sPlan s w))[k] < rY s w := by
  have := plan_lt _ _ _ _ (List.getElem_mem (l := slotsOf (sPlan s w)) hk)
  rw [List.length_append] at this
  exact this

/-! ## On `main`'s honest words -/

variable (fs : FnId → ℕ) (fp : ℕ)

/-- `main`'s buffer `i`'s first word. -/
abbrev hPos (i : ℕ) : ℕ := (mPos (hData iv s w) (fp + fs fn_idx% «main»)).getD i 0

theorem hOwn_length : (hOwn iv s w).length = 8 := rfl

theorem hOwn_mem {i : ℕ} (hi : i < 8) :
    (hPos iv s w fs fp i, (hOwn iv s w).getD i []) ∈ hLmain fs fp iv s w := by
  refine List.mem_append_left _ ?_
  have hb : (bases (fp + fs fn_idx% «main») (mSizes (hData iv s w))).length = 8 := by
    rw [length_bases]; rfl
  rw [bufL, List.mem_iff_getElem]
  refine ⟨i, by rw [List.length_zip, hb, hOwn_length]; omega, ?_⟩
  rw [List.getElem_zip]
  simp only [hPos, mPos]
  rw [List.getD_eq_getElem _ _ (by rw [hb]; exact hi),
    List.getD_eq_getElem _ _ (by rw [hOwn_length]; exact hi)]

variable {iv s w fs fp}

theorem hOwn_reads {rd : Reader} (h : MemL rd (hLmain fs fp iv s w)) {i : ℕ} (hi : i < 8) :
    ReadsAt rd (gen ^ hPos iv s w fs fp i) ((hOwn iv s w).getD i []) :=
  reads_of_memL h (hOwn_mem iv s w fs fp hi)

theorem hOwn_region {i k : ℕ} (hi : i < 8) (hk : k < ((hOwn iv s w).getD i []).length) :
    RegionL (hLmain fs fp iv s w) (hPos iv s w fs fp i + k) :=
  regionL_of_mem (hOwn_mem iv s w fs fp hi) hk

/-- The leanXMSS table holds the claim at slot `t`. -/
theorem tableX_claim {rd : Reader} (h : MemL rd (hLmain fs fp iv s w)) {t : ℕ} {c : LeanXmssClaim}
    (ht : (s.claims.xmss ++ (xPlan s w).duplicates)[t]? = some c) :
    Sig.ClaimAt rd (gen ^ (hPos iv s w fs fp 0 + slotCells * t)) c.toClaim := fun i hi ↦ by
  rw [pow_add, loadHolds_mul_gen_pow]
  exact (slotRows_slot (hOwn_reads h (i := 0) (by omega)) ht).1 i hi

/-- **The mark of leanXMSS taker `k`'s slot**, read. -/
theorem tableX_mark {rd : Reader} (h : MemL rd (hLmain fs fp iv s w)) {k : ℕ}
    (hk : k < (slotsOf (xPlan s w)).length) :
    LoadHolds rd (gen ^ (hPos iv s w fs fp 0 + slotCells * (slotsOf (xPlan s w))[k])) claimCells
      (markE * gen ^ hMarkX s w k) := by
  have hlt := slotX_lt s w hk
  have := (slotRows_slot (hOwn_reads h (i := 0) (by omega))
    (List.getElem?_eq_getElem (by rw [List.length_append]; exact hlt))).2
  rw [hSlotX, show (slotsOf (xPlan s w)).idxOf (slotsOf (xPlan s w))[k] = k from idxOf_slot _ _ _ hk] at this
  rw [pow_add, loadHolds_mul_gen_pow]
  exact this

theorem tableX_region {t k : ℕ} (ht : t < rX s w) (hk : k < slotCells) :
    RegionL (hLmain fs fp iv s w) (hPos iv s w fs fp 0 + slotCells * t + k) := by
  rw [Nat.add_assoc]
  refine hOwn_region (i := 0) (by omega) ?_
  show slotCells * t + k < (slotRows _ _ _).length
  rw [length_slotRows, List.length_append]
  simp only [rX] at ht
  simp only [slotCells] at hk ⊢
  omega

/-- The leanSPHINCS table holds the claim at slot `t`. -/
theorem tableS_claim {rd : Reader} (h : MemL rd (hLmain fs fp iv s w)) {t : ℕ} {c : LeanSphincsClaim}
    (ht : (s.claims.sphincs ++ (sPlan s w).duplicates)[t]? = some c) :
    Sig.ClaimAt rd (gen ^ (hPos iv s w fs fp 1 + slotCells * t)) c.toClaim := fun i hi ↦ by
  rw [pow_add, loadHolds_mul_gen_pow]
  exact (slotRows_slot (hOwn_reads h (i := 1) (by omega)) ht).1 i hi

/-- **The mark of leanSPHINCS taker `k`'s slot**, read. -/
theorem tableS_mark {rd : Reader} (h : MemL rd (hLmain fs fp iv s w)) {k : ℕ}
    (hk : k < (slotsOf (sPlan s w)).length) :
    LoadHolds rd (gen ^ (hPos iv s w fs fp 1 + slotCells * (slotsOf (sPlan s w))[k])) claimCells
      (markE * gen ^ hMarkS s w k) := by
  have hlt := slotS_lt s w hk
  have := (slotRows_slot (hOwn_reads h (i := 1) (by omega))
    (List.getElem?_eq_getElem (by rw [List.length_append]; exact hlt))).2
  rw [hSlotS, show (slotsOf (sPlan s w)).idxOf (slotsOf (sPlan s w))[k] = k from idxOf_slot _ _ _ hk] at this
  rw [pow_add, loadHolds_mul_gen_pow]
  exact this

theorem tableS_region {t k : ℕ} (ht : t < rY s w) (hk : k < slotCells) :
    RegionL (hLmain fs fp iv s w) (hPos iv s w fs fp 1 + slotCells * t + k) := by
  rw [Nat.add_assoc]
  refine hOwn_region (i := 1) (by omega) ?_
  show slotCells * t + k < (slotRows _ _ _).length
  rw [length_slotRows, List.length_append]
  simp only [rY] at ht
  simp only [slotCells] at hk ⊢
  omega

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
* `checked_da`: the checked DA claim's witness opens it, `da_verify`'s returns its cells.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.Coverage (coveragePlan)
open LeanVM.Guest.B1 (Returns)
open LeanVM.Guest.B1.Da (reads_of_memL exists_of_length_succ wLog)
open LeanVM.Guest.B1.Digest (claimCells slotCells markE)

@[expose] public section

variable {bytecode : List K} {iv : Digest256} {s : NodeStatement} {w : NodeWitness}

/-! ## Bounds -/

/-- The regions' slots are below `2^20`. -/
theorem regions_lt (hl : GuestLimits s w) : rX s w + rY s w < 2 ^ 20 := by
  have := hl.planSlotsBelow2Pow20
  rw [coverage_eq] at this
  simp only [List.length_append] at this
  simp only [rX, rY]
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
  exact hn.1.1 _ (List.getElem_mem hi)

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
  rw [List.getD_eq_getElem _ _ hk]
  exact slotS_lt s w hk

theorem ss_verify (hn : NodeRelation bytecode iv s w) (d0 : LeanSphincsClaim × Sphincs.Signature) {j : ℕ}
    (hj : j < (hRawS s w).length) :
    Sphincs.OverPermutation.verifyWithKeccak ((hRawS s w).getD j d0).1.1 ((hRawS s w).getD j d0).1.2
      ((hRawS s w).getD j d0).2 = true := by
  rw [List.getD_eq_getElem _ _ hj, ← Sphincs.verify_eq_verifyWithKeccak]
  exact hn.1.2.1 _ (List.getElem_mem hj)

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

/-! ## The direct DA claim -/

/-- **The checked DA claim**, when `main` checks one: its witness opens its root and vector
challenge, `da_verify`'s returns its cells. -/
theorem checked_da (hn : NodeRelation bytecode iv s w) (h1 : (hm fs fp iv s w).nd = 1) :
    ∃ p, w.daMatrix = some p ∧ (hm fs fp iv s w).daR = daCells p.1 ∧
      p.2.Opens p.1.daRoot p.1.membershipChallenge := by
  obtain ⟨-, hda, -, -⟩ := hn
  obtain ⟨p, hw⟩ : ∃ p, w.daMatrix = some p := by
    cases hw : w.daMatrix with
    | none => simp [hm, hData, MainData.toIn, hw] at h1
    | some p => exact ⟨p, rfl⟩
  rw [DaDigestHeld, hw] at hda
  exact ⟨p, hw, by simp [hm, hData, MainData.toIn, hw], hda.2⟩

end
end LeanVM.Guest.B1.Main
