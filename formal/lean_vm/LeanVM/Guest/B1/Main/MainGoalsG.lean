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
import LeanVM.Guest.B1.Sig.Bytes
import LeanVM.Guest.B1.Da.AtBase
import LeanVM.Protocol.Verifier.Load
public import LeanVM.Guest.Data.NameStrings
import LeanXmss.Codec
import Sphincs.Codec
import Mathlib.Data.List.GetD
import LeanVM.Guest.B1.Da.Witness

/-!
# Reading `main`'s honest words

* `idxOf_slot`: the slots are taken once each, so the taker of slot `(slotsOf p)[k]` is `k`;
* `hMarkX_raw`, `hMarkS_raw`: the marks of the raw claims;
* `hCover_x`, `hCover_s`: the coverage table's word at each region's slot `t` (the leanSPHINCS
  region after the leanXMSS one); `hCover_takerX`, `hCover_takerS`: at the slot of taker `k`, `g`
  to `k`'s mark;
* `claimCells_eq`: a claim's four cells are `cellOf128` of its key's root and parameter and its
  message's halves;
* on `hLmain` (`hPos i`: `main`'s buffer `i`'s first word): `coverX_load`, `coverS_load` (any taker),
  `tableX_claim`, `tableS_claim` (any slot), `bytes_hold`, and the words' regions.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.Hints (claimCells cellsOfBytes cellOfBytes xmssCells sphincsCells)
open LeanVM.Guest.Coverage (coveragePlan)
open LeanVM.Guest.Value.Keccak (cellBytes cellsBytes)
open LeanVM.Guest.B1 (bufL)
open LeanVM.Guest.B1.Da (reads_of_memL regionL_of_mem)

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

/-! ## The coverage table's words -/

/-- The leanXMSS and leanSPHINCS regions' sizes. -/
abbrev rX : ℕ := s.claims.xmss.length + (xPlan s w).duplicates.length
abbrev rY : ℕ := s.claims.sphincs.length + (sPlan s w).duplicates.length

theorem hCover_length : (hCover s w).length = rX s w + rY s w := by
  rw [hCover]
  simp only [List.length_append, List.length_map, List.length_range, rX, rY]

theorem hCover_x {t : ℕ} (ht : t < rX s w) :
    (hCover s w)[t]? = some (gen ^ hMarkX s w ((slotsOf (xPlan s w)).idxOf t)) := by
  rw [hCover, List.getElem?_append_left (by simpa using ht)]
  simp [List.getElem?_map, List.getElem?_range (by simpa using ht)]

theorem hCover_s {t : ℕ} (ht : t < rY s w) :
    (hCover s w)[rX s w + t]? = some (gen ^ hMarkS s w ((slotsOf (sPlan s w)).idxOf t)) := by
  rw [hCover, List.getElem?_append_right (by simp)]
  simp [List.getElem?_map, List.getElem?_range (by simpa using ht)]

theorem slotX_lt {k : ℕ} (hk : k < (slotsOf (xPlan s w)).length) : (slotsOf (xPlan s w))[k] < rX s w := by
  have := plan_lt _ _ _ _ (List.getElem_mem (l := slotsOf (xPlan s w)) hk)
  rw [List.length_append] at this
  exact this

theorem slotS_lt {k : ℕ} (hk : k < (slotsOf (sPlan s w)).length) : (slotsOf (sPlan s w))[k] < rY s w := by
  have := plan_lt _ _ _ _ (List.getElem_mem (l := slotsOf (sPlan s w)) hk)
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

/-! ## A claim's cells -/

theorem cellOfBytes_cellBytes (x : E) (rest : List UInt8) :
    cellOfBytes (cellBytes x ++ rest) = x := by
  conv_rhs => rw [eq_ofLimbs x]
  rw [cellOfBytes, cellBytes, List.append_assoc, kOfBytes_kBytes_append,
    List.drop_left' (length_kBytes _), kOfBytes_kBytes_append]

theorem cellsOfBytes_cellsBytes : ∀ (l : List E), cellsOfBytes (cellsBytes l) = l
  | [] => by simp [cellsOfBytes, cellsBytes]
  | x :: l => by
    have ih := cellsOfBytes_cellsBytes l
    have hlen : (cellBytes x).length = 16 := by simp [cellBytes, length_kBytes]
    rw [cellsOfBytes, cellsBytes, List.flatMap_cons, List.length_append, hlen,
      show (16 + (l.flatMap cellBytes).length) / 16 = (l.flatMap cellBytes).length / 16 + 1 by omega,
      List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.mul_zero, List.drop_zero, cellOfBytes_cellBytes x]
    congr 1

theorem msg_split (m : BitVec 256) :
    Sig.cellPairVal (Sig.cellOf128 (m.extractLsb' 0 128)) (Sig.cellOf128 (m.extractLsb' 128 128)) = m := by
  apply BitVec.eq_of_toNat_eq
  have hm : m.toNat < 2 ^ 256 := m.isLt
  rw [Sig.cellPairVal, BitVec.toNat_append, Sig.cellVal_cellOf128, Sig.cellVal_cellOf128,
    BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq, mul_comm,
    two_pow_mul_or (Nat.mod_lt _ (by positivity)), Nat.shiftRight_eq_div_pow, Nat.shiftRight_zero,
    Nat.mod_eq_of_lt (a := m.toNat / 2 ^ 128) (by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; simpa using hm)]
  exact Nat.div_add_mod _ _

/-- **A claim's six cells**: each value's two (`Sig.valueCellsOf`), then the message's halves. -/
theorem claimCells_eq (a b : BitVec 144) (message : BitVec 256) :
    claimCells a b message = [(Sig.valueCellsOf a).1, (Sig.valueCellsOf a).2, (Sig.valueCellsOf b).1,
      (Sig.valueCellsOf b).2, Sig.cellOf128 (message.extractLsb' 0 128),
      Sig.cellOf128 (message.extractLsb' 128 128)] := by
  conv_lhs => rw [claimCells, ← valueOf_valueCellsOf a, ← valueOf_valueCellsOf b, ← msg_split message,
    claimBytes_cells _ _ _ _ _ _ (tailCanon_valueCellsOf a) (tailCanon_valueCellsOf b)]
  exact cellsOfBytes_cellsBytes _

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

theorem hOwn_length : (hOwn iv s w).length = 10 := rfl

theorem hOwn_mem {i : ℕ} (hi : i < 10) :
    (hPos iv s w fs fp i, (hOwn iv s w).getD i []) ∈ hLmain fs fp iv s w := by
  refine List.mem_append_left _ ?_
  have hb : (bases (fp + fs fn_idx% «main») (mSizes (hData iv s w))).length = 10 := by
    rw [length_bases]; rfl
  rw [bufL, List.mem_iff_getElem]
  refine ⟨i, by rw [List.length_zip, hb, hOwn_length]; omega, ?_⟩
  rw [List.getElem_zip]
  simp only [hPos, mPos]
  rw [List.getD_eq_getElem _ _ (by rw [hb]; exact hi),
    List.getD_eq_getElem _ _ (by rw [hOwn_length]; exact hi)]

variable {iv s w fs fp}

theorem hOwn_reads {rd : Reader} (h : MemL rd (hLmain fs fp iv s w)) {i : ℕ} (hi : i < 10) :
    ReadsAt rd (gen ^ hPos iv s w fs fp i) ((hOwn iv s w).getD i []) :=
  reads_of_memL h (hOwn_mem iv s w fs fp hi)

theorem hOwn_region {i k : ℕ} (hi : i < 10) (hk : k < ((hOwn iv s w).getD i []).length) :
    RegionL (hLmain fs fp iv s w) (hPos iv s w fs fp i + k) :=
  regionL_of_mem (hOwn_mem iv s w fs fp hi) hk

/-- The coverage table's word at `t`. -/
theorem cover_load {rd : Reader} (h : MemL rd (hLmain fs fp iv s w)) {t : ℕ} {v : E}
    (ht : (hCover s w)[t]? = some v) : LoadHolds rd (gen ^ hPos iv s w fs fp 3) t v := by
  obtain ⟨htl, rfl⟩ := List.getElem?_eq_some_iff.mp ht
  exact hOwn_reads h (i := 3) (by omega) t htl

theorem cover_region {t : ℕ} (ht : t < rX s w + rY s w) :
    RegionL (hLmain fs fp iv s w) (hPos iv s w fs fp 3 + t) :=
  hOwn_region (i := 3) (by omega) (by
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

/-- The leanXMSS table holds the claim at slot `t`. -/
theorem tableX_claim {rd : Reader} (h : MemL rd (hLmain fs fp iv s w)) {t : ℕ} {c : LeanXmssClaim}
    (ht : (s.claims.xmss ++ (xPlan s w).duplicates)[t]? = some c) :
    Sig.ClaimAt rd (gen ^ (hPos iv s w fs fp 0 + 6 * t)) (Sig.valueCellsOf c.1.fields.parameter).1
      (Sig.valueCellsOf c.1.fields.parameter).2 (Sig.valueCellsOf c.1.fields.root).1
      (Sig.valueCellsOf c.1.fields.root).2 (Sig.msgLo c.2) (Sig.msgHi c.2) := by
  have hc4 : xmssCells c = _ := claimCells_eq _ _ _
  obtain ⟨htl, rfl⟩ := List.getElem?_eq_some_iff.mp ht
  have hr := B1.Main.readsAt_flatMap_of (f := xmssCells) (w := 6) _
    (fun _ _ => claimCells_length _ _ _)
    (hOwn_reads h (i := 0) (by omega)) t htl
  rw [← pow_add, hc4] at hr
  exact ⟨hr 0 (by simp), hr 1 (by simp), hr 2 (by simp), hr 3 (by simp), hr 4 (by simp),
    hr 5 (by simp)⟩

theorem tableX_region {t k : ℕ} (ht : t < rX s w) (hk : k < 6) :
    RegionL (hLmain fs fp iv s w) (hPos iv s w fs fp 0 + 6 * t + k) := by
  rw [Nat.add_assoc]
  refine hOwn_region (i := 0) (by omega) ?_
  show 6 * t + k < ((s.claims.xmss ++ (xPlan s w).duplicates).flatMap _).length
  rw [length_flatMap_of (f := xmssCells) _ fun _ _ => claimCells_length _ _ _,
    List.length_append]
  simp only [rX] at ht
  omega

/-- The leanSPHINCS table holds the claim at slot `t`. -/
theorem tableS_claim {rd : Reader} (h : MemL rd (hLmain fs fp iv s w)) {t : ℕ} {c : LeanSphincsClaim}
    (ht : (s.claims.sphincs ++ (sPlan s w).duplicates)[t]? = some c) :
    Sig.ClaimAt rd (gen ^ (hPos iv s w fs fp 1 + 6 * t)) (Sig.valueCellsOf c.1.fields.publicSeed).1
      (Sig.valueCellsOf c.1.fields.publicSeed).2 (Sig.valueCellsOf c.1.fields.root).1
      (Sig.valueCellsOf c.1.fields.root).2 (Sig.msgLo c.2) (Sig.msgHi c.2) := by
  have hc4 : sphincsCells c = _ := claimCells_eq _ _ _
  obtain ⟨htl, rfl⟩ := List.getElem?_eq_some_iff.mp ht
  have hr := B1.Main.readsAt_flatMap_of (f := sphincsCells) (w := 6) _
    (fun _ _ => claimCells_length _ _ _)
    (hOwn_reads h (i := 1) (by omega)) t htl
  rw [← pow_add, hc4] at hr
  exact ⟨hr 0 (by simp), hr 1 (by simp), hr 2 (by simp), hr 3 (by simp), hr 4 (by simp),
    hr 5 (by simp)⟩

theorem tableS_region {t k : ℕ} (ht : t < rY s w) (hk : k < 6) :
    RegionL (hLmain fs fp iv s w) (hPos iv s w fs fp 1 + 6 * t + k) := by
  rw [Nat.add_assoc]
  refine hOwn_region (i := 1) (by omega) ?_
  show 6 * t + k < ((s.claims.sphincs ++ (sPlan s w).duplicates).flatMap _).length
  rw [length_flatMap_of (f := sphincsCells) _ fun _ _ => claimCells_length _ _ _,
    List.length_append]
  simp only [rY] at ht
  omega

/-- The byte table. -/
theorem bytes_hold {rd : Reader} (h : MemL rd (hLmain fs fp iv s w)) :
    Sig.ByteBits rd (gen ^ hPos iv s w fs fp 2) := fun v hv => by
  have := hOwn_reads h (i := 2) (by omega) v (by simpa [hOwn] using hv)
  simpa [hOwn] using this

theorem bytes_region {v : ℕ} (hv : v < 256) :
    RegionL (hLmain fs fp iv s w) (hPos iv s w fs fp 2 + v) :=
  hOwn_region (i := 2) (by omega) (by simpa [hOwn] using hv)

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
* `checked_da`: the checked DA claim's witness opens it, `da_verify`'s returns its cells.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.Coverage (coveragePlan)
open LeanVM.Guest.B1 (CompleteAtD Returns)
open LeanVM.Guest.B1.Da (reads_of_memL exists_of_length_succ wLog)

@[expose] public section

variable {bytecode : List K} {iv : Digest256} {s : NodeStatement} {w : NodeWitness}

/-! ## Bounds -/

/-- The coverage table is below `2^23`. -/
theorem regions_lt (hl : GuestLimits s w) : rX s w + rY s w < 2 ^ 23 := by
  have := hl.planSlotsBelow2Pow23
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
    LeanXmss.verifyWithKeccak ((hRawX s w).getD i d0).1.1.fields.toPublicKey
      ((hRawX s w).getD i d0).1.2 ((hRawX s w).getD i d0).2.fields.toSignature = true := by
  rw [LeanXmss.PublicKey.fields_toPublicKey, LeanXmss.Signature.fields_toSignature,
    List.getD_eq_getElem _ _ hi]
  exact hn.1.1 _ (List.getElem_mem hi)

theorem xs_cover {rd : Reader} (hL : MemL rd (hLmain fs fp iv s w)) {i : ℕ}
    (hi : i < (hRawX s w).length) :
    LoadHolds rd (gen ^ hPos iv s w fs fp 3) ((slotsOf (xPlan s w)).getD i 0) (gen ^ i) := by
  obtain ⟨hk, -⟩ := xslot hi
  have := coverX_load hL hk
  rw [hMarkX_raw s w hi] at this
  rw [List.getD_eq_getElem _ _ hk]
  exact this

theorem xs_claim {rd : Reader} (hL : MemL rd (hLmain fs fp iv s w))
    (d0 : LeanXmssClaim × LeanXmss.Signature) {i : ℕ} (hi : i < (hRawX s w).length) :
    Sig.ClaimAt rd (gen ^ (hPos iv s w fs fp 0 + 6 * (slotsOf (xPlan s w)).getD i 0))
      (Sig.valueCellsOf ((hRawX s w).getD i d0).1.1.fields.parameter).1
      (Sig.valueCellsOf ((hRawX s w).getD i d0).1.1.fields.parameter).2
      (Sig.valueCellsOf ((hRawX s w).getD i d0).1.1.fields.root).1
      (Sig.valueCellsOf ((hRawX s w).getD i d0).1.1.fields.root).2
      (Sig.msgLo ((hRawX s w).getD i d0).1.2)
      (Sig.msgHi ((hRawX s w).getD i d0).1.2) := by
  obtain ⟨hk, hc⟩ := xslot hi
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hi]
  exact tableX_claim hL hc

theorem xs_regCover {i : ℕ} (hi : i < (hRawX s w).length) :
    RegionL (hLmain fs fp iv s w) (hPos iv s w fs fp 3 + (slotsOf (xPlan s w)).getD i 0) :=
  cover_region (by have := xs_lt hi; omega)

theorem xs_regClaim {i : ℕ} (hi : i < (hRawX s w).length) {k : ℕ} (hk : k < 6) :
    RegionL (hLmain fs fp iv s w) (hPos iv s w fs fp 0 + 6 * (slotsOf (xPlan s w)).getD i 0 + k) :=
  tableX_region (xs_lt hi) hk

end

/-- **The raw leanXMSS signatures' honest data.** -/
def rawXD (hn : NodeRelation bytecode iv s w) (d0 : LeanXmssClaim × LeanXmss.Signature) :
    RawXData (hRawX s w).length (rX s w) (hPos iv s w fs fp 3) (hPos iv s w fs fp 0)
      (hLmain fs fp iv s w) where
  slot i := (slotsOf (xPlan s w)).getD i 0
  pk i := ((hRawX s w).getD i d0).1.1.fields
  msg i := ((hRawX s w).getD i d0).1.2
  sig i := ((hRawX s w).getD i d0).2.fields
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
    Sphincs.verifyWithKeccak ((hRawS s w).getD j d0).1.1.fields.toPublicKey
      ((hRawS s w).getD j d0).1.2 ((hRawS s w).getD j d0).2.fields.toSignature = true := by
  rw [Sphincs.PublicKey.fields_toPublicKey, Sphincs.Signature.fields_toSignature,
    List.getD_eq_getElem _ _ hj]
  exact hn.1.2.1 _ (List.getElem_mem hj)

theorem ss_cover {rd : Reader} (hL : MemL rd (hLmain fs fp iv s w)) {j : ℕ}
    (hj : j < (hRawS s w).length) :
    LoadHolds rd (gen ^ hPos iv s w fs fp 3) (rX s w + (slotsOf (sPlan s w)).getD j 0)
      (gen ^ ((hRawX s w).length + j)) := by
  obtain ⟨hk, -⟩ := sslot hj
  have := coverS_load hL hk
  rw [hMarkS_raw s w hj] at this
  rw [List.getD_eq_getElem _ _ hk]
  exact this

theorem ss_claim {rd : Reader} (hL : MemL rd (hLmain fs fp iv s w))
    (d0 : LeanSphincsClaim × Sphincs.Signature) {j : ℕ} (hj : j < (hRawS s w).length) :
    Sig.ClaimAt rd (gen ^ (hPos iv s w fs fp 1 + 6 * (slotsOf (sPlan s w)).getD j 0))
      (Sig.valueCellsOf ((hRawS s w).getD j d0).1.1.fields.publicSeed).1
      (Sig.valueCellsOf ((hRawS s w).getD j d0).1.1.fields.publicSeed).2
      (Sig.valueCellsOf ((hRawS s w).getD j d0).1.1.fields.root).1
      (Sig.valueCellsOf ((hRawS s w).getD j d0).1.1.fields.root).2
      (Sig.msgLo ((hRawS s w).getD j d0).1.2)
      (Sig.msgHi ((hRawS s w).getD j d0).1.2) := by
  obtain ⟨hk, hc⟩ := sslot hj
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hj]
  exact tableS_claim hL hc

theorem ss_regCover {j : ℕ} (hj : j < (hRawS s w).length) :
    RegionL (hLmain fs fp iv s w)
      (hPos iv s w fs fp 3 + (rX s w + (slotsOf (sPlan s w)).getD j 0)) :=
  cover_region (by have := ss_lt hj; omega)

theorem ss_regClaim {j : ℕ} (hj : j < (hRawS s w).length) {k : ℕ} (hk : k < 6) :
    RegionL (hLmain fs fp iv s w) (hPos iv s w fs fp 1 + 6 * (slotsOf (sPlan s w)).getD j 0 + k) :=
  tableS_region (ss_lt hj) hk

end

/-- **The raw leanSPHINCS signatures' honest data.** -/
def rawSD (hn : NodeRelation bytecode iv s w) (d0 : LeanSphincsClaim × Sphincs.Signature) :
    RawSData (hRawS s w).length (rY s w) (rX s w) (hRawX s w).length (hPos iv s w fs fp 3)
      (hPos iv s w fs fp 1) (hPos iv s w fs fp 2) (hLmain fs fp iv s w) where
  slot j := (slotsOf (sPlan s w)).getD j 0
  pk j := ((hRawS s w).getD j d0).1.1.fields
  msg j := ((hRawS s w).getD j d0).1.2
  sig j := ((hRawS s w).getD j d0).2.fields
  slot_lt _ hj := ss_lt hj
  verify _ hj := ss_verify hn d0 hj
  cover _ _ hL _ hj := ss_cover hL hj
  claim _ _ hL _ hj := ss_claim hL d0 hj
  bytes _ _ hL := bytes_hold hL
  regCover _ hj := ss_regCover hj
  regClaim _ hj _ hk := ss_regClaim hj hk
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
