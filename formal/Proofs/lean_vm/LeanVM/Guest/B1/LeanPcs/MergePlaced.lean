/-
  LeanVM.Guest.B1.LeanPcs.MergePlaced

  `merge_lean_pcs_statements` complete, placed, from what it takes of `lean_pcs_statement`, and its
  completeness in the form `main` reads.
-/

module

public import LeanVM.Guest.B1.LeanPcs.MergeLoopPlaced
public import LeanVM.Guest.B1.LeanPcs.MergeSound
public import LeanVM.Guest.B1.LeanPcs.PlacedNode
public import LeanVM.Guest.Budget.BoundedR
import LeanVM.Guest.B1.LeanPcs.GluedLeaves
import LeanVM.Guest.B1.LeanPcs.Glued
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Layout
import LeanVM.Guest.B1.Da.AtBase
import LeanVM.Guest.B1.Digest.LoopComplete
import LeanVM.Guest.B1.Place.ArmFinal
import LeanVM.Guest.B1.Tables.FlatAt
import LeanVM.Guest.B1.Whir.Flat
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Core.Memory.Straight
import LeanVM.Core.Value.FieldBits
import LeanVM.Core.StmtsAppend
import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import Mathlib.Tactic.Ring

/-!
# `merge_lean_pcs_statements`, placed

On two statements the children attest, of the claim hashes `h₁` (`a` of them) and `h₂` (`b`), the
merge pops `g^(a - 1)`, `g^(b - 1)`, the statements' offsets and marks, allocates the buffer `hl` of
the `a + b` hashes, five words each, runs its loop over them (`mergeLoop_placed`), checks each
input's offset and mark, and calls `lean_pcs_statement` on each input's hashes and slot and on all
of them and the merge's slot. What it takes of `lean_pcs_statement` is `StatementPlacedK`, the
statement of `lean_pcs_statement_placed` at a shape `S`; `merge_placed` places the merge from it,
and `mergeCompleteW_of` gives `MergeCompleteW`. This module does not import `StatementPlaced.lean`,
so the two placed proofs build side by side; `MergeStatement.lean` joins them.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory
open LeanVM.Guest LeanVM.Guest.Memory LeanVM.Guest.B1 LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Bytes)
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)
open LeanVM.Guest.B1.Digest (markE claimCells)
open LeanVM.Guest.Prover (slotCells)
open LeanVM.Guest.B1.Whir (holdsList_flat_ret allOk_cons allOk_nil StmtOk)
open _root_.LeanPcs (ClaimHash Statement statementOfHashes maxClaimsPerStatement h40 digestOfBytes)

@[expose] public section

variable {cert : FnId → V → ℕ}

/-! ## What a merge takes of `lean_pcs_statement` -/

/-- **What a merge takes of `lean_pcs_statement`, placed**: `lean_pcs_statement_placed`'s statement
at the shape `S`. On `k` hashes of `40` bytes, `1 ≤ k ≤ LEAN_PCS_MAX_CLAIMS`, their lanes at
`g^hlE`, the statement's three cells at `g^slotE` and the exponent table at `g^sqE` among the
caller's words, the call is complete placed, by a tree of the shape `S k` that pops the hint of the
statement's hash. -/
def StatementPlacedK (cert : FnId → V → ℕ) (S : ℕ → Shp) : Prop :=
  ∀ (hashes : List Bytes), 1 ≤ hashes.length → hashes.length ≤ leanPcsMaxClaims →
    (∀ x ∈ hashes, x.length = 40) → ∀ (hlE slotE sqE : ℕ) (Lin : Layout),
    (hlE, hashes.flatMap fun x ↦ digestLanes (digestOfBytes x)) ∈ Lin →
    (slotE, LeanVM.Guest.Prover.cellsOfBytes
      (h40 statementTag (statementInput hashes) ++ List.replicate 8 0)) ∈ Lin →
    (sqE, expTabAllWords) ∈ Lin →
    PlacedAt cert fn_idx% «lean_pcs_statement» Lin
      [ptr hlE, ptr slotE, gen ^ (hashes.length - 1), ptr sqE * gen ^ winTabAt] (Returns [])
      (S hashes.length) [LeanVM.Guest.Prover.leanPcsPeriods hashes.length]

/-- The words of `lean_pcs_statement` at `k` hashes, its shape's. -/
noncomputable def statementW (S : ℕ → Shp) (k : ℕ) : ℕ :=
  ((S k).eval true wcertOf Deployed.fs).getD 0

/-- The words `lean_pcs_statement` reads for the statement `st` of the hashes `hs`. -/
noncomputable def statementLin (hs : List ClaimHash) (st : Statement) (hlE slotE sqE : ℕ) : Layout :=
  [(sqE, expTabAllWords), (hlE, mergeHashWords hs), (slotE, leanPcsWritten st)]

/-- **`lean_pcs_statement` on the statement of claim hashes**, within `statementW`. -/
theorem statement_kid {S : ℕ → Shp} (hS : StatementPlacedK cert S) {hs : List ClaimHash}
    {st : Statement} (hst : statementOfHashes hs = some st) (hlE slotE sqE : ℕ) :
    CompleteAtDTBR Deployed.fs cert 16 fn_idx% «lean_pcs_statement» (statementLin hs st hlE slotE sqE)
      [ptr hlE, ptr slotE, gen ^ (hs.length - 1), ptr sqE * gen ^ winTabAt] (Returns [])
      (PlacedT (S hs.length) [LeanVM.Guest.Prover.leanPcsPeriods hs.length]) (statementW S hs.length) := by
  obtain ⟨h1, h255⟩ := LeanVM.LeanPcs.length_of_statementOfHashes_eq_some hst
  have hl : (hs.map (·.toList)).length = hs.length := List.length_map _
  have h := hS (hs.map (·.toList)) (by rw [hl]; exact h1) (by rw [hl]; exact h255)
    (fun x hx ↦ by obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact Vector.length_toList)
    hlE slotE sqE (statementLin hs st hlE slotE sqE)
    (by rw [← mergeHashWords_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (by
      rw [← leanPcsWritten_of ((statementOfHashes_eq hs).symm.trans hst)]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    List.mem_cons_self
  rw [hl] at h
  obtain ⟨v, hv, hc⟩ := h
  rw [statementW, hv, Option.getD_some]
  exact hc

/-! ## The merge's shape, words and calls -/

/-- **The shape of a merge** of `a` and `b` hashes: its buffer of `5 (a + b)` words, its loop over
the hashes, and the three statements' hashes. -/
def mergeShp (S : ℕ → Shp) (a b : ℕ) : Shp :=
  .node fn_idx% «merge_lean_pcs_statements» (5 * (a + b))
    [.loop fn_idx% «merge_lean_pcs_statements_loop0» 0 (a + b), S a, S b, S (a + b)]

/-- **The words of a merge** of `a` and `b` hashes: its frame, its buffer, its loop's frames and
the three statements' hashes. -/
noncomputable def mergeStmtsB (S : ℕ → Shp) (a b : ℕ) : ℕ :=
  Deployed.fs fn_idx% «merge_lean_pcs_statements» + 5 * (a + b) +
    ((a + b) * Deployed.fs fn_idx% «merge_lean_pcs_statements_loop0» +
        Deployed.fs (tailKey fn_idx% «merge_lean_pcs_statements_loop0») +
      (statementW S a + (statementW S b + statementW S (a + b))))

/-- The merge's statements before its `ret`. -/
def mergeStmtsPre : List Stmt := mergeBody.dropLast

theorem mergeBody_eq : mergeBody = mergeStmtsPre ⧺ [.ret []] := rfl

theorem merge_not_loop : coreProgram.loop fn_idx% «merge_lean_pcs_statements» = false := by
  decide +kernel

/-- The merge computes no hint it does not pin. -/
theorem merge_pinned : Stmt.blockNextOk isComputed pinsInverse mergeBody = true := by
  decide +kernel

/-- The frames the merge sets up: its loop, entered when its guard is nonzero, and three
`lean_pcs_statement`s. -/
theorem merge_calls (σ : Val) : flatCalls mergeStmtsPre σ =
    [⟨fn_idx% «merge_lean_pcs_statements_loop0», [.n 34, .n 27, .n 31], [], decide (σ (.n 33) ≠ 0)⟩,
      ⟨fn_idx% «lean_pcs_statement», [.n 31, .n 44, .n 5, .n 4], [], true⟩,
      ⟨fn_idx% «lean_pcs_statement», [.n 40, .n 53, .n 6, .n 4], [], true⟩,
      ⟨fn_idx% «lean_pcs_statement», [.n 31, .n 0, .n 21, .n 4], [], true⟩] := rfl

/-- **The merge's callees**, in call order, its buffer at `g^B`: the loop, the two inputs' hashes
and the merged statement's. -/
noncomputable def mergeKids (h₁ h₂ : List ClaimHash) (st₁ st₂ st : Statement)
    (slotE tb s₁ s₂ sqE B : ℕ) : List Kid :=
  [⟨fn_idx% «merge_lean_pcs_statements_loop0», true,
      [gen ^ 0, gen ^ (h₁.length + h₂.length), ptr B], [(B, mergeHashWords (h₁ ++ h₂))], Returns []⟩,
    ⟨fn_idx% «lean_pcs_statement», true,
      [ptr B, ptr (tb + slotCells * s₁), gen ^ (h₁.length - 1), ptr sqE * gen ^ winTabAt],
      statementLin h₁ st₁ B (tb + slotCells * s₁) sqE, Returns []⟩,
    ⟨fn_idx% «lean_pcs_statement», true,
      [ptr (B + 5 * h₁.length), ptr (tb + slotCells * s₂), gen ^ (h₂.length - 1),
        ptr sqE * gen ^ winTabAt],
      statementLin h₂ st₂ (B + 5 * h₁.length) (tb + slotCells * s₂) sqE, Returns []⟩,
    ⟨fn_idx% «lean_pcs_statement», true,
      [ptr B, ptr slotE, gen ^ (h₁.length + h₂.length - 1), ptr sqE * gen ^ winTabAt],
      statementLin (h₁ ++ h₂) st B slotE sqE, Returns []⟩]

/-- **The merge's honest values**: its words, the hint (the counts, the offsets and the marks
`g^j₁`, `g^j₂`), the counts and pointers, the buffer at `g^B`, and the seven range checks'
witnesses `rc` (three each). -/
noncomputable def mergeVals (slotE tb l c sqE a b s₁ s₂ j₁ j₂ B : ℕ) (rc : List E) : List E :=
  [ptr slotE, ptr tb, gen ^ l, gen ^ c, ptr sqE * gen ^ winTabAt,
    gen ^ (a - 1), gen ^ (b - 1), gen ^ (slotCells * s₁), gen ^ (slotCells * s₂), gen ^ j₁, gen ^ j₂,
    rcBound (guest_const% LEAN_PCS_MAX_CLAIMS), rc.getD 0 0, rc.getD 1 0, rc.getD 2 0,
    rcBound (guest_const% LEAN_PCS_MAX_CLAIMS), rc.getD 3 0, rc.getD 4 0, rc.getD 5 0,
    gen ^ (a - 1) * gen ^ (b - 1), word 2 0, gen ^ (a + b - 1),
    rcBound (guest_const% LEAN_PCS_MAX_CLAIMS), rc.getD 6 0, rc.getD 7 0, rc.getD 8 0,
    word 2 0, gen ^ (a + b), gen ^ (a + b) * gen ^ (a + b),
    gen ^ (a + b) * gen ^ (a + b) * (gen ^ (a + b) * gen ^ (a + b)), gen ^ (5 * (a + b)), ptr B,
    gen ^ 0, gen ^ 0 + gen ^ (a + b), gen ^ 0,
    word 2 0, gen ^ a, gen ^ a * gen ^ a, gen ^ a * gen ^ a * (gen ^ a * gen ^ a), gen ^ (5 * a),
    ptr (B + 5 * a),
    rc.getD 9 0, rc.getD 10 0, rc.getD 11 0, ptr (tb + slotCells * s₁),
    rc.getD 12 0, rc.getD 13 0, rc.getD 14 0, markE, markE * gen ^ j₁,
    rc.getD 15 0, rc.getD 16 0, rc.getD 17 0, ptr (tb + slotCells * s₂),
    rc.getD 18 0, rc.getD 19 0, rc.getD 20 0, markE, markE * gen ^ j₂]

/-! ## Arithmetic of the honest values -/

theorem gen_pow_pred_mul {a : ℕ} (ha : 1 ≤ a) : gen ^ a = gen ^ (a - 1) * word 2 0 := by
  rw [word_gen, ← pow_succ, Nat.sub_add_cancel ha]

theorem gen_pow_pred_two {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gen ^ (a + b - 1) = gen ^ (a - 1) * gen ^ (b - 1) * word 2 0 := by
  rw [word_gen, ← pow_add, ← pow_succ]
  congr 1
  omega

theorem gen_pow_zero_word : gen ^ 0 = word 1 0 := (pow_zero gen).trans word_one.symm

/-- The count of a hint is its power of `g`. -/
theorem count_eq (n : ℕ) : LeanVM.Guest.Prover.count n = gen ^ n := by
  rw [LeanVM.Guest.Prover.count, LeanVM.Protocol.Verifier.gpow]

/-! ## The merge, placed -/

/-- **`merge_lean_pcs_statements` is complete, placed**, from what it takes of
`lean_pcs_statement`: on the claim hashes `h₁` and `h₂` of two statements in slots of the leanPCS
region (`MergeSlotIn`), marked at least the children's first mark `g^c`, the region's offsets and
the marks below `2^κ`, on a layout holding the exponent table and the merged statement's three
cells at `slotE`, by a tree of the shape `mergeShp` that pops the merge's honest hints
(`Prover.leanPcsMergeHints`) and is exact, within `mergeStmtsB`. -/
theorem merge_placed {S : ℕ → Shp} (hS : StatementPlacedK cert S) {κ : ℕ} (hκ : 16 ≤ κ)
    {h₁ h₂ : List ClaimHash} {st₁ st₂ st : Statement} (hst₁ : statementOfHashes h₁ = some st₁)
    (hst₂ : statementOfHashes h₂ = some st₂) (hst : statementOfHashes (h₁ ++ h₂) = some st)
    {sqE slotE tb l c s₁ s₂ j₁ j₂ : ℕ} {Lin : Layout} (hl : l < 2 ^ κ) (hc₁ : c ≤ j₁) (hc₂ : c ≤ j₂)
    (hj₁ : j₁ < 2 ^ κ) (hj₂ : j₂ < 2 ^ κ) (hs₁ : MergeSlotIn Lin tb l st₁ s₁ j₁)
    (hs₂ : MergeSlotIn Lin tb l st₂ s₂ j₂) (hsq : (sqE, expTabAllWords) ∈ Lin)
    (hslot : (slotE, leanPcsWritten st) ∈ Lin) :
    CompleteAtDTBR Deployed.fs cert κ fn_idx% «merge_lean_pcs_statements» Lin
      (mergeCallArgs slotE tb l c sqE) (Returns [])
      (PlacedT (mergeShp S h₁.length h₂.length)
        (LeanVM.Guest.Prover.leanPcsMergeHints h₁ h₂ (s₁, j₁) (s₂, j₂)))
      (mergeStmtsB S h₁.length h₂.length) := by
  obtain ⟨fn, hf, hps, hb⟩ := merge_body
  obtain ⟨ha1, ha255⟩ := LeanVM.LeanPcs.length_of_statementOfHashes_eq_some hst₁
  obtain ⟨hb1, hb255⟩ := LeanVM.LeanPcs.length_of_statementOfHashes_eq_some hst₂
  obtain ⟨-, hab⟩ := LeanVM.LeanPcs.length_of_statementOfHashes_eq_some hst
  rw [List.length_append] at hab
  simp only [maxClaimsPerStatement] at ha255 hb255 hab
  have hκ16 : 2 ^ 16 ≤ 2 ^ κ := Nat.pow_le_pow_right (by decide) hκ
  have hlen : (mergeHashWords (h₁ ++ h₂)).length = 5 * (h₁.length + h₂.length) := by
    rw [length_mergeHashWords, List.length_append]
  -- the loop and the three statements' hashes
  have hL := mergeLoop_placed (fs := Deployed.fs) (cert := cert) (κ := κ) (hs := h₁ ++ h₂)
    (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)
  have hK3 : ∀ B, CompleteAtDTBR Deployed.fs cert 16 fn_idx% «lean_pcs_statement»
      (statementLin (h₁ ++ h₂) st B slotE sqE)
      [ptr B, ptr slotE, gen ^ (h₁.length + h₂.length - 1), ptr sqE * gen ^ winTabAt] (Returns [])
      (PlacedT (S (h₁.length + h₂.length))
        [LeanVM.Guest.Prover.leanPcsPeriods (h₁.length + h₂.length)])
      (statementW S (h₁.length + h₂.length)) := fun B ↦ by
    have h := statement_kid hS hst B slotE sqE
    rw [List.length_append] at h
    exact h
  -- the input slots' cells and marks
  have hmark : ∀ {st' : Statement} {s j : ℕ}, MergeSlotIn Lin tb l st' s j → ∀ rd, MemL rd Lin →
      LoadHolds rd (ptr (tb + slotCells * s)) 5 (markE * gen ^ j) := fun h rd hM ↦ by
    have := (h.2.1 rd hM).2
    rwa [gen_pow_eq_ofK (tb + slotCells * _)] at this
  have hcells : ∀ {st' : Statement} {s j : ℕ}, MergeSlotIn Lin tb l st' s j → ∀ rd, MemL rd Lin →
      ReadsAt rd (ptr (tb + slotCells * s)) (leanPcsWritten st') := fun h rd hM ↦ by
    have := (h.2.1 rd hM).1
    rwa [gen_pow_eq_ofK (tb + slotCells * _)] at this
  refine ((Digest.completeAt_selDTBRK (fs := Deployed.fs) (cert := cert) hf merge_not_loop κ Lin
    (mergeCallArgs slotE tb l c sqE) [] (pre := mergeStmtsPre) (vs := []) rfl rfl
    [5 * (h₁.length + h₂.length)] (fun _ ↦ [mergeHashWords (h₁ ++ h₂)])
    (fun _ ↦ .cons (by rw [hlen]) .nil)
    (fun fp ↦ mergeKids h₁ h₂ st₁ st₂ st slotE tb s₁ s₂ sqE
      (fp + Deployed.fs fn_idx% «merge_lean_pcs_statements»))
    (fun _ σ ↦ σ (.n 5) = gen ^ (h₁.length - 1) ∧ σ (.n 6) = gen ^ (h₂.length - 1) ∧
      σ (.n 7) = gen ^ (slotCells * s₁) ∧ σ (.n 8) = gen ^ (slotCells * s₂) ∧ σ (.n 9) = gen ^ j₁ ∧
      σ (.n 10) = gen ^ j₂ ∧ σ (.n 33) ≠ 0)
    (fun rd ↦ [PlacedT (.loop fn_idx% «merge_lean_pcs_statements_loop0» 0 (h₁.length + h₂.length))
        ((h₁ ++ h₂).map fun h ↦ ("lean_pcs_merge_hashes", mergeLanes h)) rd,
      PlacedT (S h₁.length) [LeanVM.Guest.Prover.leanPcsPeriods h₁.length] rd,
      PlacedT (S h₂.length) [LeanVM.Guest.Prover.leanPcsPeriods h₂.length] rd,
      PlacedT (S (h₁.length + h₂.length))
        [LeanVM.Guest.Prover.leanPcsPeriods (h₁.length + h₂.length)] rd])
    [(h₁.length + h₂.length) * Deployed.fs fn_idx% «merge_lean_pcs_statements_loop0» +
        Deployed.fs (tailKey fn_idx% «merge_lean_pcs_statements_loop0»),
      statementW S h₁.length, statementW S h₂.length, statementW S (h₁.length + h₂.length)]
    ((h₁.length + h₂.length) * Deployed.fs fn_idx% «merge_lean_pcs_statements_loop0» +
        Deployed.fs (tailKey fn_idx% «merge_lean_pcs_statements_loop0») +
      (statementW S h₁.length + (statementW S h₂.length + statementW S (h₁.length + h₂.length))))
    (fun fp ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, trivial⟩)
    (fun _ ↦ by simp only [mergeKids, kidsBoundL, ↓reduceIte, List.headD_cons, List.tail_cons]; omega)
    (fun _ _ ↦ le_rfl) (fun fp k hk _ i hi ↦ ?_) (fun fp rd hB hLin k hk ↦ ?_)
    (fun fp outs ho rd hlow hB hLin hKF ↦ ?_)).mono ?_ (fun _ _ h ↦ h)).monoNV
      fun rd t _ _ hv hT ↦ ?_
  · -- the loop
    rw [List.length_append] at hL
    exact hL _
  · exact (statement_kid hS hst₁ _ _ sqE).lowMono hκ
  · exact (statement_kid hS hst₂ _ _ sqE).lowMono hκ
  · exact (hK3 _).lowMono hκ
  · -- the callees read the caller's words and the buffer
    set B := fp + Deployed.fs fn_idx% «merge_lean_pcs_statements»
    have hbuf : (B, mergeHashWords (h₁ ++ h₂)) ∈ bufL B [5 * (h₁.length + h₂.length)]
        [mergeHashWords (h₁ ++ h₂)] := mem_bufL_head _ _ _ _ _
    have inBuf : ∀ i, B ≤ i → i < B + 5 * (h₁.length + h₂.length) →
        RegionL Lin i ∨ RegionL (bufL B [5 * (h₁.length + h₂.length)] [mergeHashWords (h₁ ++ h₂)]) i :=
      fun i h1 h2 ↦ Or.inr (B1.regionL_of_mem hbuf h1 (by rw [hlen]; exact h2))
    have inSlot : ∀ {st' : Statement} {s j : ℕ}, MergeSlotIn Lin tb l st' s j → ∀ i,
        tb + slotCells * s ≤ i → i < tb + slotCells * s + (leanPcsWritten st').length →
        RegionL Lin i ∨ RegionL (bufL B [5 * (h₁.length + h₂.length)] [mergeHashWords (h₁ ++ h₂)]) i := by
        intro st' s j h i h1 h2
        rw [length_leanPcsWritten] at h2
        have := h.2.2 (i - (tb + slotCells * s)) (by have h6 : slotCells = 6 := rfl; omega)
        rw [Nat.add_sub_cancel' h1] at this
        exact Or.inl this
    obtain ⟨q, hq, h1, h2⟩ := hi
    simp only [mergeKids, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;>
      simp only [statementLin, List.mem_cons, List.not_mem_nil, or_false] at hq
    · rw [hq] at h1 h2
      exact inBuf i h1 (by rw [← hlen]; exact h2)
    · rcases hq with hq | hq | hq
      · exact Or.inl ⟨q, hq ▸ hsq, h1, h2⟩
      · rw [hq] at h1 h2
        exact inBuf i h1 (by rw [length_mergeHashWords] at h2; omega)
      · rw [hq] at h1 h2
        exact inSlot hs₁ i h1 h2
    · rcases hq with hq | hq | hq
      · exact Or.inl ⟨q, hq ▸ hsq, h1, h2⟩
      · rw [hq] at h1 h2
        exact inBuf i (by omega) (by rw [length_mergeHashWords] at h2; omega)
      · rw [hq] at h1 h2
        exact inSlot hs₂ i h1 h2
    · rcases hq with hq | hq | hq
      · exact Or.inl ⟨q, hq ▸ hsq, h1, h2⟩
      · rw [hq] at h1 h2
        exact inBuf i h1 (by rw [← hlen]; exact h2)
      · exact Or.inl ⟨q, hq ▸ hslot, h1, h2⟩
  · -- the callees' words hold
    set B := fp + Deployed.fs fn_idx% «merge_lean_pcs_statements»
    have hbuf : ReadsAt rd (ptr B) (mergeHashWords (h₁ ++ h₂)) := hB _ (mem_bufL_head _ _ _ _ _)
    have hsplit := hbuf
    rw [mergeHashWords_append, readsAt_append, length_mergeHashWords, ofK_addr_mul_gen_pow] at hsplit
    simp only [mergeKids, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> intro q hq <;>
      simp only [statementLin, List.mem_cons, List.not_mem_nil, or_false] at hq
    · rw [hq]
      exact hbuf
    · rcases hq with hq | hq | hq
      · exact hLin q (hq ▸ hsq)
      · rw [hq]
        exact hsplit.1
      · rw [hq]
        exact hcells hs₁ rd hLin
    · rcases hq with hq | hq | hq
      · exact hLin q (hq ▸ hsq)
      · rw [hq]
        exact hsplit.2
      · rw [hq]
        exact hcells hs₂ rd hLin
    · rcases hq with hq | hq | hq
      · exact hLin q (hq ▸ hsq)
      · rw [hq]
        exact hbuf
      · exact hLin q (hq ▸ hslot)
  · -- the honest valuation
    set B := fp + Deployed.fs fn_idx% «merge_lean_pcs_statements»
    obtain ⟨ya, ta, ua, ca, da, fa⟩ := low_rangeChecked hlow (e := h₁.length - 1)
      (K := guest_const% LEAN_PCS_MAX_CLAIMS - 1) (by omega) (by omega)
    obtain ⟨yb, tb', ub, cb, db, fb⟩ := low_rangeChecked hlow (e := h₂.length - 1)
      (K := guest_const% LEAN_PCS_MAX_CLAIMS - 1) (by omega) (by omega)
    obtain ⟨y0, t0, u0, c0, d0, f0⟩ := low_rangeChecked hlow (e := h₁.length + h₂.length - 1)
      (K := guest_const% LEAN_PCS_MAX_CLAIMS - 1) (by omega) (by omega)
    obtain ⟨y1, t1, u1, c1, d1, f1⟩ := low_rangeChecked hlow hs₁.1 hl
    obtain ⟨y2, t2, u2, c2, d2, f2⟩ := low_rangeChecked hlow hc₁ hj₁
    obtain ⟨y3, t3, u3, c3, d3, f3⟩ := low_rangeChecked hlow hs₂.1 hl
    obtain ⟨y4, t4, u4, c4, d4, f4⟩ := low_rangeChecked hlow hc₂ hj₂
    match outs, ho with
    | [o0, o1, o2, o3], ⟨h0, h1, h2, h3, _⟩ =>
    let σ : Val := B1.Val.ofArgs (mergeVals slotE tb l c sqE h₁.length h₂.length s₁ s₂ j₁ j₂ B
      [ya, ta, ua, yb, tb', ub, y0, t0, u0, y1, t1, u1, y2, t2, u2, y3, t3, u3, y4, t4, u4])
    have hne : σ (.n 33) ≠ 0 := by
      show gen ^ 0 + gen ^ (h₁.length + h₂.length) ≠ 0
      intro h
      have := gen_pow_inj (by omega) (by omega) (e_add_eq_zero_iff.mp h)
      omega
    have hcm : CallsMatch σ (flatCalls mergeStmtsPre σ)
        (mergeKids h₁ h₂ st₁ st₂ st slotE tb s₁ s₂ sqE B) [o0, o1, o2, o3] := by
      rw [merge_calls]
      exact ⟨rfl, decide_eq_true hne, fun _ ↦ ⟨rfl, (h0 rfl).1.symm⟩, rfl, rfl,
        fun _ ↦ ⟨rfl, (h1 rfl).1.symm⟩, rfl, rfl, fun _ ↦ ⟨rfl, (h2 rfl).1.symm⟩, rfl, rfl,
        fun _ ↦ ⟨rfl, (h3 rfl).1.symm⟩, trivial⟩
    obtain ⟨R, Dacc, Dk, b', N', hkf⟩ := hKF σ hcm
    rw [merge_calls] at hkf
    have rel0 : coreProgram.Rel rd fn_idx% «merge_lean_pcs_statements_loop0»
        [σ (.n 34), σ (.n 27), σ (.n 31)] [] :=
      kidsFromInT_rel hkf ⟨fn_idx% «merge_lean_pcs_statements_loop0», [.n 34, .n 27, .n 31], [],
        decide (σ (.n 33) ≠ 0)⟩ (by simp) (decide_eq_true hne)
    have rel1 : coreProgram.Rel rd fn_idx% «lean_pcs_statement»
        [σ (.n 31), σ (.n 44), σ (.n 5), σ (.n 4)] [] :=
      kidsFromInT_rel hkf ⟨fn_idx% «lean_pcs_statement», [.n 31, .n 44, .n 5, .n 4], [], true⟩
        (by simp) rfl
    have rel2 : coreProgram.Rel rd fn_idx% «lean_pcs_statement»
        [σ (.n 40), σ (.n 53), σ (.n 6), σ (.n 4)] [] :=
      kidsFromInT_rel hkf ⟨fn_idx% «lean_pcs_statement», [.n 40, .n 53, .n 6, .n 4], [], true⟩
        (by simp) rfl
    have rel3 : coreProgram.Rel rd fn_idx% «lean_pcs_statement»
        [σ (.n 31), σ (.n 0), σ (.n 21), σ (.n 4)] [] :=
      kidsFromInT_rel hkf ⟨fn_idx% «lean_pcs_statement», [.n 31, .n 0, .n 21, .n 4], [], true⟩
        (by simp) rfl
    refine ⟨σ, by rw [hps]; rfl, ?_, ?_, ?_, ?_, hcm, fun q hq ↦ ?_, rfl, rfl, rfl, rfl, rfl, rfl, hne⟩
    · rw [hb, mergeBody_eq]
      exact walk_flat _ _ _ rfl (dispOk_of_noDisp rfl)
    · rw [hb, mergeBody_eq]
      refine (holdsList_flat_ret mergeStmtsPre rfl _ _).mpr ⟨?_, rfl⟩
      simp only [mergeStmtsPre, mergeBody, mergeInputT, rcT, List.dropLast, List.cons_append,
        List.nil_append, allOk_cons, allOk_nil, and_true, true_and, StmtOk, Atom.Holds,
        List.map_cons, List.map_nil]
      exact ⟨rfl, ⟨ca, (rcBound_eq_gen_pow (by decide)).trans da, fa⟩,
        rfl, ⟨cb, (rcBound_eq_gen_pow (by decide)).trans db, fb⟩,
        rfl, rfl, gen_pow_pred_two ha1 hb1, rfl,
        ⟨c0, (rcBound_eq_gen_pow (by decide)).trans d0, f0⟩, rfl,
        gen_pow_pred_mul (by omega), rfl, rfl, gen_pow_five _, gen_pow_zero_word, rfl,
        gen_pow_zero_word, ⟨Digest.gen_pow_add_isInK 0 _, fun _ ↦ rel0⟩, rfl,
        gen_pow_pred_mul ha1, rfl, rfl, gen_pow_five _, (ofK_addr_mul_gen_pow _ _).symm,
        ⟨c1, d1, f1⟩, (ofK_addr_mul_gen_pow _ _).symm, ⟨c2, d2, f2⟩, rfl, rfl,
        hmark hs₁ rd hLin, rel1,
        ⟨c3, d3, f3⟩, (ofK_addr_mul_gen_pow _ _).symm, ⟨c4, d4, f4⟩, rfl, rfl,
        hmark hs₂ rd hLin, rel2, rel3⟩
    · rw [show mergeStmtsPre.filterMap Main.Stmt.allocSz = [(.n 31, .inr (.n 30))] from rfl]
      exact congrArg (· :: []) (logG_gen_pow (by omega))
    · rw [show mergeStmtsPre.filterMap Main.Stmt.allocSz = [(.n 31, .inr (.n 30))] from rfl]
      rfl
    · rw [flatMap_loadsEv _ _ rfl, show mergeStmtsPre.filterMap B1.Stmt.loadS =
        [(.n 44, 5), (.n 53, 5)] from rfl] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨tb + slotCells * s₁ + 5, Main.addr_ofK _ _, Or.inl (hs₁.2.2 5 (by decide))⟩
      · exact ⟨tb + slotCells * s₂ + 5, Main.addr_ofK _ _, Or.inl (hs₂.2.2 5 (by decide))⟩
  · -- the words
    simp only [mergeStmtsB, List.sum_cons, List.sum_nil]
    omega
  · -- the shape, the entries and exactness
    obtain ⟨σ, ks, rfl, ⟨q5, q6, q7, q8, q9, q10, q33⟩, -, -, hK⟩ := hT
    have hw : walk σ fn.body = .ret (mergeStmtsPre.flatMap (flEvs σ)) [] := by
      rw [hb, mergeBody_eq]
      exact walk_flat _ _ _ rfl (dispOk_of_noDisp rfl)
    have hcs : calls (mergeStmtsPre.flatMap (flEvs σ)) = flatCalls mergeStmtsPre σ :=
      (flat_parts σ mergeStmtsPre rfl).2.2.2.1
    rw [merge_calls] at hK
    have hp := placedT_node hf hv hw (exactAt_of_body hf (by rw [hb]; exact merge_pinned) hv rd)
      (shps := [.loop fn_idx% «merge_lean_pcs_statements_loop0» 0 (h₁.length + h₂.length),
        S h₁.length, S h₂.length, S (h₁.length + h₂.length)])
      (pops := [(h₁ ++ h₂).map fun h ↦ ("lean_pcs_merge_hashes", mergeLanes h),
        [LeanVM.Guest.Prover.leanPcsPeriods h₁.length], [LeanVM.Guest.Prover.leanPcsPeriods h₂.length],
        [LeanVM.Guest.Prover.leanPcsPeriods (h₁.length + h₂.length)]])
      (by rw [hcs, merge_calls]; exact hK)
      (by
        rw [hcs, merge_calls]
        exact .cons (fun h ↦ absurd q33 (of_decide_eq_false h)) (.cons (fun h ↦ absurd h (by decide))
          (.cons (fun h ↦ absurd h (by decide)) (.cons (fun h ↦ absurd h (by decide)) .nil))))
      rfl (5 * (h₁.length + h₂.length))
    have hsp : splice rd σ (mergeStmtsPre.flatMap (flEvs σ))
        [(h₁ ++ h₂).map fun h ↦ ("lean_pcs_merge_hashes", mergeLanes h),
          [LeanVM.Guest.Prover.leanPcsPeriods h₁.length], [LeanVM.Guest.Prover.leanPcsPeriods h₂.length],
          [LeanVM.Guest.Prover.leanPcsPeriods (h₁.length + h₂.length)]] =
        LeanVM.Guest.Prover.leanPcsMergeHints h₁ h₂ (s₁, j₁) (s₂, j₂) := by
      rw [Digest.splice_flatND mergeStmtsPre rfl, show mergeStmtsPre.filterMap Digest.popSD =
        [some ("lean_pcs_merge", .stack [.n 5, .n 6, .n 7, .n 8, .n 9, .n 10]), none, none, none,
          none] from rfl,
        LeanVM.Guest.Prover.leanPcsMergeHints, count_eq, count_eq, count_eq, count_eq, count_eq,
        count_eq]
      show ("lean_pcs_merge", [σ (.n 5), σ (.n 6), σ (.n 7), σ (.n 8), σ (.n 9), σ (.n 10)]) :: _ = _
      rw [q5, q6, q7, q8, q9, q10]
      rfl
    rw [hsp] at hp
    exact hp

/-- **`merge_lean_pcs_statements` is complete on two statements the children attest**, in the form
`main` reads (`MergeCompleteW`), at the merge's shape and words, from what it takes of
`lean_pcs_statement`. -/
theorem mergeCompleteW_of {S : ℕ → Shp} (hS : StatementPlacedK cert S) {κ : ℕ} (hκ : 16 ≤ κ) :
    MergeCompleteW Deployed.fs cert κ LeanVM.Guest.Prover.leanPcsMergeHints
      (fun a b ↦ (mergeShp S a b).Holds coreProgram) (mergeStmtsB S) :=
  fun _ _ _ _ _ hst₁ hst₂ hst _ _ _ _ _ _ _ _ _ _ hl hc₁ hc₂ hj₁ hj₂ hs₁ hs₂ hsq hslot ↦
    merge_placed hS hκ hst₁ hst₂ hst hl hc₁ hc₂ hj₁ hj₂ hs₁ hs₂ hsq hslot

end
end LeanVM.Guest.B1.LeanPcs
