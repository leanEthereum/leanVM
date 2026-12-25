/-
  LeanVM.Guest.B1.Main.MainHonestFit

  `main`'s honest run fits its buffers and its bounds: each honest buffer has its `HeapBuf`'s
  size, the oracle's counts are within `main`'s bounds under the deployed limits, and the running
  counts end at the coverage table's size.
-/

module

import LeanVM.Guest.Batch.Def
public import LeanVM.Guest.B1.Main.MainGoals
import LeanVM.Guest.B1.Main.Basic
import LeanVM.Guest.Batch.Node
import LeanVM.Guest.Budget.PcsCap
import LeanVM.Facts.NodeRelation
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Core.Value.Bits

/-!
# `main`'s honest run fits

`hOwn_lengths`: the honest buffers' lengths are `mSizes`, for a statement of the bytecode's
shape (`Nat.log2 bytecode.length = 23`) and children whose fresh claims are at points of `23`
coordinates; `hOwn_fit` the `Forall₂` `main_relAtInT_core` takes. `hData_bounds`: `MainBounds` under
`Limits`, the claims of the raw leanPCS statements within the guest's cap by the size budget. `hW_total`: the
running count after the last child is the coverage table's size. `hMainMem`: `main`'s own reads on a memory
holding its honest buffers.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.Prover (daPick)
open LeanVM.Guest.Coverage (coveragePlan planSlots)
open LeanVM.Core.Value.Keccak (cellsBytes)

@[expose] public section

/-- **The children's fresh claims are at points of `23` coordinates**, as the deferring
verifier's bus point is. -/
def FreshShaped (w : NodeWitness) : Prop := ∀ c ∈ w.children, c.freshClaim.bytecodePoint.length = 23

theorem forall₂_of_map_length : ∀ (l : List (List E)) (ss : List ℕ), l.map List.length = ss →
    List.Forall₂ (fun c s => c.length ≤ s) l ss
  | [], [], _ => .nil
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l, s :: ss, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact .cons h.1.le (forall₂_of_map_length l ss h.2)

theorem length_daCells (c : DaClaim) : (daCells c).length = 3 := by
  simp [daCells, digestCells]

theorem length_flatMap_const {α : Type} (l : List α) (f : α → List E) (k : ℕ)
    (h : ∀ a ∈ l, (f a).length = k) : (l.flatMap f).length = k * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, h a (by simp),
      ih fun b hb => h b (List.mem_cons_of_mem _ hb), List.length_cons]
    ring

variable {bytecode : List K} {iv : Digest256} {s : NodeStatement} {w : NodeWitness}

theorem length_hCover : (hCover s w).length = (hData iv s w).T := by
  simp only [hCover, hData, MainData.T, MainData.X, MainData.Y, MainData.P, List.length_append,
    List.length_map, List.length_range]

/-- **The honest buffers have their sizes.** -/
theorem hOwn_lengths (hlog : Nat.log2 bytecode.length = 23) (hr : NodeRelation bytecode iv s w)
    (hf : FreshShaped w) : (hOwn iv s w).map List.length = mSizes (hData iv s w) := by
  have hsd := hr.hasBytecodeShape
  have hsh := hr.child_shapes
  simp only [hOwn, mSizes, List.map_cons, List.map_nil, List.cons.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · rw [length_flatMap_const _ (fun c : LeanXmssClaim ↦ c.toClaim.toList) 5
      fun c _ => claimCells_length c.toClaim]
    simp [hData, MainData.X, Digest.claimCells]
  · rw [length_flatMap_const _ (fun c : LeanSphincsClaim ↦ c.toClaim.toList) 5
      fun c _ => claimCells_length c.toClaim]
    simp [hData, MainData.Y, Digest.claimCells]
  · rw [length_flatMap_const _ LeanVM.Guest.Prover.pcsStatementCells Digest.claimCells
      fun c _ => pcsStatementCells_length c]
    simp [hData, MainData.P]
  · exact length_hCover
  · simp [hData]
  · rw [length_flatMap_const _ _ 2 fun c _ => by simp [digestCells]]
    simp [hData]
  · rw [length_flatMap_const _ _ 2 fun c _ => by simp [digestCells]]
    simp [hData]
  · rw [length_flatMap_const _ _ 24 fun c hc => by simp [BytecodeClaim.toWords, hf c hc]]
    simp [hData]
  · rw [length_flatMap_const _ _ 24 fun c hc => by
      simp [BytecodeClaim.toWords, Eq.trans (hsh c hc).2 hlog]]
    simp [hData]
  · simp [hData]
  · simp [BytecodeClaim.toWords, Eq.trans hsd hlog]

theorem hOwn_fit (hlog : Nat.log2 bytecode.length = 23) (hr : NodeRelation bytecode iv s w)
    (hf : FreshShaped w) :
    List.Forall₂ (fun c s => c.length ≤ s) (hOwn iv s w) (mSizes (hData iv s w)) :=
  forall₂_of_map_length _ _ (hOwn_lengths hlog hr hf)

/-! ## The counts -/

theorem length_made {α : Type} (R : List α) (Cs : List (List α)) :
    (made R Cs).length = R.length + (Cs.map List.length).sum := by
  simp [made, List.length_flatten]

/-- The running count before child `c`: the raw claims, then the first `c` children's three lists. -/
theorem hW_eq (c : ℕ) : hW s w c = (hRawX s w).length + (hRawS s w).length + (hRawP s w).length +
    (((w.children.take c).map (·.statement.claims.xmss.length)).sum +
      ((w.children.take c).map (·.statement.claims.sphincs.length)).sum +
      ((w.children.take c).map (·.statement.claims.pcs.length)).sum) := by
  induction c with
  | zero => simp [hW]
  | succ c ih =>
    rw [hW, ih, List.take_add_one]
    simp only [hEx, hEs, hEp, List.map_append, List.sum_append, List.getD_eq_getElem?_getD,
      List.getElem?_map]
    rcases w.children[c]? with _ | ch
    · simp
    · simp; ring

/-- **After the last child, the running count is the coverage table's size.** -/
theorem hW_total (hl : GuestLimits s w) : hW s w w.children.length = planSlots s w := by
  rw [hW_eq, List.take_length, coverage_made hl.signatureClaimsHeld hl.pcsStatementsHeld, length_made,
    length_made, length_made]
  simp only [hRawX, hRawS, hRawP, List.length_map, List.map_map]
  simp only [Function.comp_def]
  omega


/-! ## The published DA digest -/

theorem digestCells_zero : digestCells zeroDigest = [0, 0] := by
  simp [digestCells, digestHalves, zeroDigest]
  exact zero_eq_ofLimbs.symm

theorem daPick_le : daPick s w ≤ w.children.length := by
  unfold daPick
  split
  · exact le_rfl
  · cases h : w.children.findIdx? (fun c ↦ c.statement.claims.daDigest == s.claims.daDigest) with
    | none => exact le_rfl
    | some i => exact (List.findIdx?_eq_some_iff_getElem.mp h).1.le

theorem daPick_da (h : w.daMatrix.isSome = true) : daPick s w = w.children.length := by
  simp [daPick, h]

/-- **The picked slot holds the published digest**: the children's DA digests, then the own. -/
theorem daPick_digest (hr : NodeRelation bytecode iv s w) :
    (w.children.map (·.statement.claims.daDigest) ++ [hOwnDa w]).getD (daPick s w) 0 = s.claims.daDigest := by
  have hda := hr.daDigestHeld
  have hown : daPick s w = w.children.length →
      (w.children.map (·.statement.claims.daDigest) ++ [hOwnDa w]).getD (daPick s w) 0 = hOwnDa w := by
    intro e
    rw [e, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
    simp
  unfold daPick at hown ⊢
  cases hw : w.daMatrix with
  | some p =>
    rw [DaDigestHeld, hw] at hda
    simp only [hw, Option.isSome_some, Bool.true_or, ↓reduceIte] at hown ⊢
    rw [hown (by simp), hOwnDa, hw, hda.1]
  | none =>
    rw [DaDigestHeld, hw] at hda
    simp only [hw, Option.isSome_none, Bool.false_or] at hown ⊢
    by_cases hz : (s.claims.daDigest == zeroDigest) = true
    · simp only [hz, ↓reduceIte] at hown ⊢
      rw [hown (by simp), hOwnDa, hw, (beq_iff_eq.mp hz)]
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hown ⊢
      cases hf : w.children.findIdx? (fun c ↦ c.statement.claims.daDigest == s.claims.daDigest) with
      | none =>
        exfalso
        rcases hda with h | ⟨c, hc, hcd⟩
        · exact hz (beq_iff_eq.mpr h)
        · have := List.findIdx?_eq_none_iff.mp hf c hc
          simp [hcd] at this
      | some i =>
        obtain ⟨hi, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
        rw [Option.getD_some, List.getD_eq_getElem _ _ (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_map]
        exact beq_iff_eq.mp hp

/-- The direct DA check's hashed cells are the bytes `daClaimDigest` hashes. -/
theorem daPre_bytes (c : DaClaim) :
    cellsBytes (daPre (daCells c)) = digestBytes c.daRoot ++ E.toBytes c.membershipChallenge ++
      List.replicate 8 0 := by
  rw [digestBytes_eq_cells]
  simp [daPre, daCells, digestCells, cellsBytes, Keccak.cellBytes, E.toBytes, List.append_assoc]
  decide +kernel

/-- A run of digests' cells: digest `k`'s at `2k`. -/
theorem readsAt_digests {rd : Reader} {p : E} {L : List Digest256}
    (h : ReadsAt rd p (L.flatMap digestCells)) {k : ℕ} (hk : k < L.length) :
    ReadsAt rd (p * gen ^ (2 * k)) (digestCells (L.getD k 0)) := by
  have hL : L = L.take k ++ L[k] :: L.drop (k + 1) := by simp
  rw [hL, List.flatMap_append, List.flatMap_cons, readsAt_append,
    readsAt_append] at h
  have hlen : ((L.take k).flatMap digestCells).length = 2 * k := by
    rw [length_flatMap_const _ _ 2 fun c _ => by simp [digestCells]]
    simp; omega
  rw [List.getD_eq_getElem _ _ hk, ← hlen]
  exact h.2.1

/-- **`main`'s honest counts are within its bounds**, under the deployed limits. -/
theorem hData_bounds (hl : GuestLimits s w) (fs : FnId → ℕ) (fp : ℕ) :
    MainBounds (2 ^ 23) ((hData iv s w).toIn fs fp) := by
  have hc := hl.planSlotsBelow2Pow23
  rw [coverage_eq] at hc
  have hx := xRaw_le hl.signatureClaimsHeld
  have hs := sRaw_le hl.signatureClaimsHeld
  have hp := pRaw_le hl.pcsStatementsHeld
  simp only [List.length_append] at hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hl.children_le, ?_, ?_, ?_, daPick_le, fun h => ?_,
    fun h => ?_, ?_⟩
  · show s.claims.xmss.length < 2 ^ 23; omega
  · show (xPlan s w).duplicates.length < 2 ^ 23; omega
  · show w.xmssSignatures.length < 2 ^ 23; omega
  · show s.claims.sphincs.length < 2 ^ 23; omega
  · show (sPlan s w).duplicates.length < 2 ^ 23; omega
  · show w.sphincsSignatures.length < 2 ^ 23; omega
  · show s.claims.pcs.length < 2 ^ 23; omega
  · show (pPlan s w).duplicates.length < 2 ^ 23; omega
  · show w.pcsStatements.length < 2 ^ 23; omega
  · show (w.daMatrix.map fun _ => 1).getD 0 ≤ 1
    cases w.daMatrix <;> simp
  · show s.claims.xmss.length + (xPlan s w).duplicates.length +
      (s.claims.sphincs.length + (sPlan s w).duplicates.length) +
      (s.claims.pcs.length + (pPlan s w).duplicates.length) < 2 ^ 23
    omega
  · show hOpened s w (hRawP s w).length ≤ pcsMaxOpenings
    rw [hOpened_all s w]
    exact Budget.rawPcsOpenings_le_cap hl.toDeployedLimits
  · have h' : (w.daMatrix.map fun _ => 1).getD 0 = 1 := h
    show daPick s w = w.children.length
    cases hw : w.daMatrix with
    | none => simp [hw] at h'
    | some p => exact daPick_da (by simp [hw])
  · have h' : (w.daMatrix.map fun _ => 1).getD 0 = 1 := h
    show ((w.daMatrix.map fun p => daCells p.1).getD [0, 0, 0]).length = 3
    cases hw : w.daMatrix with
    | none => simp [hw] at h'
    | some p => exact length_daCells _
  · show (((w.daMatrix.map fun p => daCells p.1).getD [0, 0, 0]).getD 0 0).limb 2 = 0 ∧
      (((w.daMatrix.map fun p => daCells p.1).getD [0, 0, 0]).getD 1 0).limb 2 = 0
    cases w.daMatrix <;> exact ⟨rfl, rfl⟩

/-! ## `main`'s words on an honest memory -/

theorem mem_bufL_getD {b : ℕ} {sizes : List ℕ} {own : List (List E)} (hlen : own.length = sizes.length)
    {i : ℕ} (hi : i < sizes.length) :
    ((bases b sizes).getD i 0, own.getD i []) ∈ bufL b sizes own := by
  have h1 : i < (bases b sizes).length := by rw [length_bases]; exact hi
  have h2 : i < own.length := by omega
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
  have h3 : i < ((bases b sizes).zip own).length := by simp [List.length_zip]; omega
  have := List.getElem_mem h3
  rwa [List.getElem_zip] at this

/-- **`main`'s header-free reads hold on a memory holding its honest buffers.** -/
theorem hMainMem (hlog : Nat.log2 bytecode.length = 23) (hr : NodeRelation bytecode iv s w)
    (hf : FreshShaped w) (hl : GuestLimits s w) (fs : FnId → ℕ) (fp : ℕ) (rd : Reader)
    (hM : B1.Main.MemL rd (bufL (fp + fs fn_idx% «main») (mSizes (hData iv s w)) (hOwn iv s w)))
    (h0 : LoadHolds rd 1 0 (digestHalves (statementDigest iv s)).1)
    (h1 : LoadHolds rd gen 0 (digestHalves (statementDigest iv s)).2) :
    MainMem rd ((hData iv s w).toIn fs fp) := by
  have hlen : (hOwn iv s w).length = (mSizes (hData iv s w)).length := by
    rw [← hOwn_lengths hlog hr hf, List.length_map]
  have hR : ∀ i < 11, ReadsAt rd (gen ^ ((mPos (hData iv s w) (fp + fs fn_idx% «main»)).getD i 0))
      ((hOwn iv s w).getD i []) := fun i hi =>
    by rw [gen_pow_eq_ofK]; exact hM (_, _) (mem_bufL_getD hlen (by simp [mSizes]; omega))
  have hD : ReadsAt rd (gen ^ ((mPos (hData iv s w) (fp + fs fn_idx% «main»)).getD 5 0))
      ((w.children.map (·.statement.claims.daDigest) ++ [hOwnDa w]).flatMap digestCells) :=
    hR 5 (by omega)
  have hdig := daPick_digest hr
  have hz := hr.deferredClaimBatched
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h0, h1⟩
  · have := hR 9 (by omega) 0 (by simp [hOwn])
    simpa [hOwn, MainData.toIn, hData, hW] using this
  · have := hR 9 (by omega) w.children.length (by simp [hOwn])
    simp only [hOwn, List.getD_cons_succ, List.getD_cons_zero, List.getElem_map,
      List.getElem_range] at this
    rw [hW_total hl, coverage_eq] at this
    show LoadHolds rd (gen ^ ((mPos (hData iv s w) (fp + fs fn_idx% «main»)).getD 9 0) * gen ^ w.children.length) 0
      (gen ^ (s.claims.xmss.length + (xPlan s w).duplicates.length + (s.claims.sphincs.length +
        (sPlan s w).duplicates.length) + (s.claims.pcs.length + (pPlan s w).duplicates.length)))
    rw [loadHolds_mul_gen_pow, Nat.add_zero]
    simp only [List.length_append] at this
    exact this
  · have := hR 4 (by omega) 0 (by simp [hOwn])
    simp only [hOwn, List.getD_cons_succ, List.getD_cons_zero, List.getElem_map, List.getElem_range,
      hOpened_zero s w, pow_zero] at this
    exact this
  · have := hR 4 (by omega) (hRawP s w).length (by simp [hOwn])
    simp only [hOwn, List.getD_cons_succ, List.getD_cons_zero, List.getElem_map, List.getElem_range] at this
    show LoadHolds rd (gen ^ ((mPos (hData iv s w) (fp + fs fn_idx% «main»)).getD 4 0) * gen ^ (hRawP s w).length) 0
      (gen ^ hOpened s w (hRawP s w).length)
    rw [loadHolds_mul_gen_pow, Nat.add_zero]
    exact this
  · have := readsAt_digests hD (k := w.children.length) (by simp)
    have e : (w.children.map (·.statement.claims.daDigest) ++ [hOwnDa w]).getD w.children.length 0 =
        hOwnDa w := by
      simp [List.getD_eq_getElem?_getD]
    rw [e] at this
    show ReadsAt rd (gen ^ _ * gen ^ (2 * w.children.length)) (MainIn.ownDa _)
    cases hw : w.daMatrix with
    | some p =>
      have e1 : hOwnDa w = daClaimDigest p.1 := by simp [hOwnDa, hw]
      have e2 : MainIn.ownDa ((hData iv s w).toIn fs fp) =
          digestCells (keccak256 (cellsBytes (daPre (daCells p.1)))) := by
        simp [MainIn.ownDa, hData, MainData.toIn, hw]
      rw [e1, daClaimDigest, ← daPre_bytes] at this
      rw [e2]; exact this
    | none =>
      have e1 : hOwnDa w = zeroDigest := by simp [hOwnDa, hw]
      have e2 : MainIn.ownDa ((hData iv s w).toIn fs fp) = [0, 0] := by
        simp [MainIn.ownDa, hData, MainData.toIn, hw]
      rw [e1, digestCells_zero] at this
      rw [e2]; exact this
  · have := readsAt_digests hD (k := daPick s w) (by simp; have := daPick_le (s := s) (w := w); omega)
    rw [hdig] at this
    exact this
  · intro hnc
    have hc : w.children = [] := List.eq_nil_of_length_eq_zero hnc
    simp only [DeferredClaimBatched, hc, ↓reduceIte] at hz
    have hz' : s.deferredClaim.bytecodePoint = List.replicate (Nat.log2 bytecode.length) 0 := hz
    rw [hlog] at hz'
    have := hR 10 (by omega)
    simp only [hOwn, List.getD_cons_succ, List.getD_cons_zero, BytecodeClaim.toWords, hz'] at this
    exact this
end
end LeanVM.Guest.B1.Main
