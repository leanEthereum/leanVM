/-
  LeanVM.Guest.B1.Main.MergeGoals

  `main`'s merge loop (`main_loop9`) on an honest run within its words, from
  `merge_lean_pcs_statements`' completeness: its trees pop the honest pushes' merge segment and are
  exact at every node.
-/

module

public import LeanVM.Guest.B1.Main.MainHonestE
public import LeanVM.Guest.B1.Main.SlotLoopAt
public import LeanVM.Guest.B1.LeanPcs.MergeInterface
public import LeanVM.Guest.B1.Main.MainPushes
public import LeanVM.Guest.Exact.Kids
import LeanVM.Guest.B1.Main.MainHonestFit
import LeanVM.Guest.B1.Main.ClaimParse
import LeanVM.Guest.B1.Common.Find

/-!
# The merge's loop on an honest run

A node merges at most one pair of statements, the merged one taking the leanPCS region's direct slot
after the raw statement's (`mslot`). Each of the two statements it merges is an entry of a child's
leanPCS list (`LeanPcsStatementsHeld.merge`); `childEntryOf` finds its slot and its mark as the
children's loop writes them (`childEntryOf_of_mem`, `childEntry_honest`): the coverage plan's slot
of the first child's entry equal to it, marked `MARK · g^m`, `m` that entry's global index, or its
list's first entry's when the children's loop walks the list by gaps (`kid_hMarkP_child`), at least
the children's first mark. So the inputs are `MergeSlotIn` the region, and
`merge_lean_pcs_statements`' completeness (`MergeCompleteW`) gives its call, popping the hints the
honest prover pushes (`mainGoalsRE_merge`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest (GuestLimits)
open LeanVM.Guest.B1 (LowDef CompleteAtDTBR Returns)
open LeanVM.Guest.B1.Digest (claimCells slotCells markE)
open _root_.LeanPcs (ClaimHash statementOfHashes)

@[expose] public section

/-! ## A child's entry -/

/-- **The entry `childEntryOf` finds**: the first child `c` whose leanPCS list holds `st`, at its
first index `jj` there; its slot that child's `jj`-th, its mark's exponent the children's first mark
`m`, then the claims of the children before it, then its own leanXMSS and leanSPHINCS claims, then
`jj` off the gap walk. -/
theorem childEntryOf_of_mem {st : LeanPcs.Statement} :
    ∀ (L : List NodeClaims) (S : List (List ℕ)) (m : ℕ), S.length = L.length →
      st ∈ (L.map (·.leanPcs)).flatten →
      ∃ c, ∃ hc : c < L.length, ∃ jj, ∃ hj : jj < L[c].leanPcs.length, L[c].leanPcs[jj] = st ∧
        Hints.childEntryOf st L S m = ((S.getD c []).getD jj 0,
          m + ((L.take c).map fun x ↦ x.xmss.length + x.sphincs.length + x.leanPcs.length).sum +
            (L[c].xmss.length + L[c].sphincs.length) + if Hints.increasing (S.getD c []) then 0 else jj)
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, hS, _ => by simp at hS
  | x :: L, sl :: S, m, hS, h => by
    cases hi : x.leanPcs.idxOf? st with
    | some jj =>
      obtain ⟨hj, he, -⟩ := List.idxOf?_eq_some_iff.mp hi
      refine ⟨0, by simp, jj, hj, he, ?_⟩
      simp only [Prover.childEntryOf, hi]
      simp
    | none =>
      have hn : st ∉ x.leanPcs := List.idxOf?_eq_none_iff.mp hi
      have h' : st ∈ (L.map (·.leanPcs)).flatten := by
        simp only [List.map_cons, List.flatten_cons, List.mem_append] at h
        exact h.resolve_left hn
      obtain ⟨c, hc, jj, hj, he, e⟩ := childEntryOf_of_mem L S
        (m + (x.xmss.length + x.sphincs.length) + x.leanPcs.length) (by simpa using hS) h'
      refine ⟨c + 1, by simp only [List.length_cons]; omega, jj, hj, he, ?_⟩
      have e1 : Hints.childEntryOf st (x :: L) (sl :: S) m = Hints.childEntryOf st L S
          (m + (x.xmss.length + x.sphincs.length) + x.leanPcs.length) := by
        simp only [Prover.childEntryOf, hi]
      rw [e1, e]
      simp only [List.getD_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons,
        List.getElem_cons_succ]
      congr 1
      omega

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement}
  {w : NodeWitness} {bytecode : List K}

/-- The running counts grow. -/
theorem hW_mono {c d : ℕ} (h : c ≤ d) : hW s w c ≤ hW s w d := by
  induction d with
  | zero => obtain rfl := Nat.le_zero.mp h; exact le_rfl
  | succ d ih =>
    rcases Nat.lt_or_ge c (d + 1) with hc | hc
    · exact (ih (by omega)).trans (by rw [hW]; omega)
    · obtain rfl : c = d + 1 := by omega
      exact le_rfl

/-- The running count after child `c`'s three lists. -/
theorem hW_succ (c : ℕ) : hW s w (c + 1) = hW s w c + (hEx w c + hEs w c + hEp w c) := rfl

/-- **An entry of the children's leanPCS lists, as `childEntryOf` finds it on an honest run**: a slot `sl` of the
leanPCS region holding the statement, marked `MARK · g^j`, `j` at least the children's first mark and below the
coverage slots. -/
theorem childEntry_honest (hl : GuestLimits s w) {st : LeanPcs.Statement}
    (hst : st ∈ (w.children.map (·.statement.claims.leanPcs)).flatten) :
    let e := Hints.childEntryOf st (w.children.map (·.statement.claims)) (pPlan s w).childSlots (hW s w 0)
    e.1 < rP s w ∧ (s.claims.leanPcs ++ (pPlan s w).duplicates)[e.1]? = some st ∧
      hW s w 0 ≤ e.2 ∧ e.2 < 2 ^ 20 ∧
      ∀ rd, MemL rd (hLmain fs fp iv s w) →
        LoadHolds rd (gen ^ (hPos iv s w fs fp 2 + slotCells * e.1)) claimCells (markE * gen ^ e.2) := by
  intro e
  have hCs0 : (pPlan s w).childSlots.map List.length =
      (w.children.map fun ch : Child ↦ ch.statement.claims.leanPcs).map List.length :=
    plan_children_lengths _ _ _
  have hCs : (pPlan s w).childSlots.length = (w.children.map (·.statement.claims)).length := by
    have := congrArg List.length hCs0
    simpa using this
  have hst' : st ∈ ((w.children.map (·.statement.claims)).map (·.leanPcs)).flatten := by
    simpa [List.map_map] using hst
  obtain ⟨c, hc, jj, hj, he, hE⟩ := childEntryOf_of_mem _ _ (hW s w 0) hCs hst'
  have hc' : c < w.children.length := by simpa using hc
  have hj' : jj < w.children[c].statement.claims.leanPcs.length := by simpa using hj
  have hj'' : jj < ((w.children.map fun ch : Child ↦ ch.statement.claims.leanPcs)[c]'(by simpa using hc')).length := by
    simpa using hj'
  obtain ⟨hc0, hk0, hs0, e10, e20⟩ := plan_child s.claims.leanPcs (w.rawLeanPcs.map (·.1) ++ w.mergedLeanPcs.toList)
    (w.children.map fun ch : Child ↦ ch.statement.claims.leanPcs) (c := c) (k := jj) (by simpa using hc') hj''
  set k := base (w.rawLeanPcs.map (·.1) ++ w.mergedLeanPcs.toList)
    (w.children.map fun ch : Child ↦ ch.statement.claims.leanPcs) c + jj with hkdef
  have hc3 : c < (pPlan s w).childSlots.length := hc0
  have hk3 : jj < ((pPlan s w).childSlots[c]).length := hk0
  have hs : k < (slotsOf (pPlan s w)).length := hs0
  have e1 : (slotsOf (pPlan s w))[k] = ((pPlan s w).childSlots[c])[jj] := e10
  have e2 : (s.claims.leanPcs ++ (pPlan s w).duplicates)[((pPlan s w).childSlots[c])[jj]]? = some st := by
    have h2 : (s.claims.leanPcs ++ (pPlan s w).duplicates)[((pPlan s w).childSlots[c])[jj]]? =
        some (((w.children.map fun ch : Child ↦ ch.statement.claims.leanPcs)[c]'(by simpa using hc'))[jj]) := e20
    rw [h2]
    simp only [List.getElem_map] at he ⊢
    exact congrArg some he
  have hsl : e.1 = ((pPlan s w).childSlots[c])[jj] := by
    show (Hints.childEntryOf st _ _ _).1 = _
    rw [hE]
    simp only
    rw [List.getD_eq_getElem _ _ hc3, List.getD_eq_getElem _ _ hk3]
  -- the mark
  have hmk := kid_hMarkP_child (s := s) hc' hj'
  have hcnt : hW s w 0 + ((((w.children.map (·.statement.claims)).take c).map
        fun x ↦ x.xmss.length + x.sphincs.length + x.leanPcs.length).sum) = hW s w c := by
    rw [hW_eq, hW_eq]
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.map_take, List.map_map]
    have := List.sum_map_add (l := w.children.take c)
      (f := fun x : Child ↦ x.statement.claims.xmss.length + x.statement.claims.sphincs.length)
      (g := fun x : Child ↦ x.statement.claims.leanPcs.length)
    have h2 := List.sum_map_add (l := w.children.take c)
      (f := fun x : Child ↦ x.statement.claims.xmss.length) (g := fun x : Child ↦ x.statement.claims.sphincs.length)
    simp only [Function.comp_def, List.map_take] at this h2 ⊢
    omega
  have hmark : e.2 = hW s w c + hEx w c + hEs w c + if hMonoP s w c then 0 else jj := by
    show (Hints.childEntryOf st _ _ _).2 = _
    rw [hE]
    simp only [List.getElem_map, hEx, hEs, hMonoP, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hc', Option.map_some, Option.getD_some]
    rw [← hcnt]
    omega
  -- the bounds
  have hlt : hW s w c + hEx w c + hEs w c + (if hMonoP s w c then 0 else jj) < hW s w (c + 1) := by
    rw [hW_succ]
    have : jj < hEp w c := by
      simp only [hEp, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hc',
        Option.map_some, Option.getD_some]
      exact hj'
    split <;> omega
  have htot : hW s w w.children.length < 2 ^ 20 := by
    rw [hW_total hl]; exact hl.planSlotsBelow2Pow20
  have hmono := hW_mono (s := s) (w := w) (show c + 1 ≤ w.children.length by omega)
  have h0c := hW_mono (s := s) (w := w) (Nat.zero_le c)
  have hlen : (s.claims.leanPcs ++ (pPlan s w).duplicates).length = rP s w := List.length_append ..
  refine ⟨?_, ?_, ?_, ?_, fun rd hM => ?_⟩
  · rw [hsl, ← e1, ← hlen]
    exact plan_lt _ _ _ _ (List.getElem_mem hs)
  · rw [hsl]; exact e2
  · rw [hmark]; omega
  · rw [hmark]; omega
  · have := tableP_mark (fs := fs) (fp := fp) (iv := iv) hM hs
    rw [e1, kid_hMarkP_child hc' hj', ← hmark, ← hsl] at this
    exact this

/-! ## The merge's data on an honest run -/

/-- The claim hashes of the two statements the node merges, empty without a merge. -/
def hMergeH (_ : NodeStatement) (w : NodeWitness) : List ClaimHash × List ClaimHash :=
  w.leanPcsMerge.getD ([], [])

/-- The input statement whose claims' hashes are `hs`, as the honest prover reads it. -/
def hMergeSt (hs : List ClaimHash) : LeanPcs.Statement := (statementOfHashes hs).getD (Vector.replicate 40 0)

/-- **The merge's call, from `merge_lean_pcs_statements`' completeness**: on an honest run that merges,
`merge_lean_pcs_statements` at the merged statement's slot is complete within `B a b` by trees of `T a b` popping
the honest hints and exact at every node, `a`, `b` the two statements' claim counts. -/
theorem merge_callee {T : ℕ → ℕ → Tree → Prop} {B : ℕ → ℕ → ℕ}
    (hMergeC : LeanPcs.MergeCompleteW fs cert 23 Prover.leanPcsMergeHints T B)
    (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w) (h0 : (hMergeP s w).length ≠ 0) :
    CompleteAtDTBR fs cert 23 fn_idx% «merge_lean_pcs_statements» (hLmain fs fp iv s w)
      [gen ^ (hPos iv s w fs fp 2 + slotCells * (slotsOf (pPlan s w)).getD ((hRawP s w).length + 0) 0),
        gen ^ hPos iv s w fs fp 2, gen ^ (slotCells * (rP s w - 1)),
        gen ^ hW s w 0, gen ^ etB (mK0 (hData iv s w) fs fp) * gen ^ winTabAt] (Returns [])
      (fun rd t ↦ (T (hMergeH s w).1.length (hMergeH s w).2.length t ∧
          SameStreams (t.pops coreProgram rd) (Prover.leanPcsMergeHints (hMergeH s w).1 (hMergeH s w).2
            (Hints.childEntryOf (hMergeSt (hMergeH s w).1) (w.children.map (·.statement.claims))
              (pPlan s w).childSlots (hW s w 0))
            (Hints.childEntryOf (hMergeSt (hMergeH s w).2) (w.children.map (·.statement.claims))
              (pPlan s w).childSlots (hW s w 0)))) ∧
        t.Every (ExactAt coreProgram rd))
      (B (hMergeH s w).1.length (hMergeH s w).2.length) := by
  -- the merge and its statements
  obtain ⟨h₁, h₂, st, hmg, hst, hst'⟩ := w.merge_of_mergedLeanPcs h0
  have hH : hMergeH s w = (h₁, h₂) := by simp [hMergeH, hmg]
  rw [hH]
  obtain ⟨-, hall⟩ := hn.leanPcsStatementsHeld.merge (merge := (h₁, h₂)) (by simp [hmg])
  obtain ⟨st₁, hm₁, hs₁⟩ := hall h₁ (by simp)
  obtain ⟨st₂, hm₂, hs₂⟩ := hall h₂ (by simp)
  have e₁ : hMergeSt h₁ = st₁ := by simp [hMergeSt, hs₁]
  have e₂ : hMergeSt h₂ = st₂ := by simp [hMergeSt, hs₂]
  rw [e₁, e₂]
  -- the inputs' entries
  obtain ⟨l₁, t₁, c₁, j₁, mk₁⟩ := childEntry_honest (fs := fs) (fp := fp) (iv := iv) hl hm₁
  obtain ⟨l₂, t₂, c₂, j₂, mk₂⟩ := childEntry_honest (fs := fs) (fp := fp) (iv := iv) hl hm₂
  set E₁ := Hints.childEntryOf st₁ (w.children.map (·.statement.claims)) (pPlan s w).childSlots (hW s w 0)
  set E₂ := Hints.childEntryOf st₂ (w.children.map (·.statement.claims)) (pPlan s w).childSlots (hW s w 0)
  -- the merged statement's slot
  have hrm : (hRawP s w).length + (hMergeP s w).length ≤ rP s w := pRaw_le hl.leanPcsStatementsHeld
  obtain ⟨hk, hc⟩ := mslot (s := s) (w := w) (j := 0) (by omega)
  have hM0 : (hMergeP s w)[0]'(by omega) = st := by simp [hMergeP, hst]
  rw [hM0] at hc
  set sl := (slotsOf (pPlan s w)).getD ((hRawP s w).length + 0) 0 with hsl
  have hsl' : sl = (slotsOf (pPlan s w))[(hRawP s w).length + 0] := List.getD_eq_getElem _ _ hk
  rw [← hsl'] at hc
  have hlen : (s.claims.leanPcs ++ (pPlan s w).duplicates).length = rP s w := List.length_append ..
  have hslt : sl < rP s w := by
    rw [hsl', ← hlen]
    exact plan_lt _ _ _ _ (List.getElem_mem hk)
  -- the layout the call reads
  set tb := hPos iv s w fs fp 2
  set sq := etB (mK0 (hData iv s w) fs fp)
  set Lin := hLmain fs fp iv s w ++ [(tb + slotCells * sl, LeanPcs.leanPcsWritten st)]
  have hP1 : 1 ≤ rP s w := by omega
  have hb := regions_lt hl
  have hslotIn : ∀ {st' : LeanPcs.Statement} {e : ℕ × ℕ}, e.1 < rP s w →
      (s.claims.leanPcs ++ (pPlan s w).duplicates)[e.1]? = some st' →
      (∀ rd, MemL rd (hLmain fs fp iv s w) →
        LoadHolds rd (gen ^ (tb + slotCells * e.1)) claimCells (markE * gen ^ e.2)) →
      LeanPcs.MergeSlotIn Lin tb (slotCells * (rP s w - 1)) st' e.1 e.2 := by
    intro st' e hlt ht hmk
    refine ⟨by simp only [Prover.slotCells, slotCells] at *; omega, fun rd hM => ?_, fun i hi => ?_⟩
    · have hM' := (Main.memL_append.mp hM).1
      refine ⟨fun k hk => ?_, hmk rd hM'⟩
      have hk3 : k < 3 := by rwa [LeanPcs.length_leanPcsWritten] at hk
      have h3 := tableP_claim (fs := fs) (fp := fp) (iv := iv) hM' ht k
        (by rw [leanPcsStatementCells_length]; simp only [claimCells]; omega)
      simp only [LeanPcs.leanPcsWritten, List.getElem_take]
      exact h3
    · obtain ⟨q, hq, h1, h2⟩ := tableP_region (fs := fs) (fp := fp) (iv := iv) hlt (k := i)
        (by simpa [Prover.slotCells, slotCells] using hi)
      exact ⟨q, List.mem_append_left _ hq, h1, h2⟩
  have hreg : ∀ i, RegionL Lin i → RegionL (hLmain fs fp iv s w) i := by
    rintro i ⟨q, hq, h1, h2⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact ⟨q, hq, h1, h2⟩
    · rw [List.mem_singleton] at hq
      subst hq
      simp only [LeanPcs.length_leanPcsWritten] at h1 h2
      have := tableP_region (fs := fs) (fp := fp) (iv := iv) hslt (k := i - (tb + slotCells * sl))
        (by simp only [slotCells] at h1 h2 ⊢; omega)
      rwa [show tb + slotCells * sl + (i - (tb + slotCells * sl)) = i by omega] at this
  have hmem : ∀ rd, MemL rd (hLmain fs fp iv s w) → MemL rd Lin := by
    intro rd hM
    refine Main.memL_append.mpr ⟨hM, fun q hq => ?_⟩
    rw [List.mem_singleton] at hq
    subst hq
    intro k hk
    have hk3 : k < 3 := by rwa [LeanPcs.length_leanPcsWritten] at hk
    have h3 := tableP_claim (fs := fs) (fp := fp) (iv := iv) hM hc k
      (by rw [leanPcsStatementCells_length]; simp only [claimCells]; omega)
    rw [← gen_pow_eq_ofK]
    simp only [LeanPcs.leanPcsWritten, List.getElem_take]
    exact h3
  have h := hMergeC h₁ h₂ st₁ st₂ st hs₁ hs₂ hst' sq (tb + slotCells * sl) tb (slotCells * (rP s w - 1))
    (hW s w 0) E₁.1 E₂.1 E₁.2 E₂.2 Lin (by simp only [slotCells] at *; omega) c₁ c₂ (by omega) (by omega)
    (hslotIn l₁ t₁ mk₁) (hslotIn l₂ t₂ mk₂) (List.mem_append_left _ (et_mem (fs := fs) (fp := fp) (iv := iv) (s := s)
      (w := w))) (List.mem_append_right _ List.mem_cons_self)
  rw [LeanPcs.mergeCallArgs, VerifySub.ptr, VerifySub.ptr, VerifySub.ptr, ← gen_pow_eq_ofK, ← gen_pow_eq_ofK,
    ← gen_pow_eq_ofK] at h
  exact h.linMono hmem hreg

/-- **The merge's segment of the honest pushes**, on a run that merges: the merged statement's slot, the region's
direct slot after the raw statement's, then the merge's hints. -/
theorem mergeSeg_eq (h1 : (hMergeP s w).length = 1) :
    mergeSeg s w = ("lean_pcs_merge_index", [gen ^ (slotCells * (slotsOf (pPlan s w)).getD ((hRawP s w).length + 0) 0)]) ::
      Prover.leanPcsMergeHints (hMergeH s w).1 (hMergeH s w).2
        (Hints.childEntryOf (hMergeSt (hMergeH s w).1) (w.children.map (·.statement.claims))
          (pPlan s w).childSlots (hW s w 0))
        (Hints.childEntryOf (hMergeSt (hMergeH s w).2) (w.children.map (·.statement.claims))
          (pPlan s w).childSlots (hW s w 0)) := by
  obtain ⟨h₁, h₂, _, hmg, _⟩ := w.merge_of_mergedLeanPcs (by show (hMergeP s w).length ≠ 0; omega)
  have hH : hMergeH s w = (h₁, h₂) := by simp [hMergeH, hmg]
  have hlen : (pPlan s w).directSlots.length = (w.rawLeanPcs.map (·.1) ++ w.mergedLeanPcs.toList).length :=
    plan_raw_length _ _ _
  have hl1 : w.mergedLeanPcs.toList.length = 1 := h1
  rw [List.length_append, List.length_map, hl1] at hlen
  have hd : (pPlan s w).directSlots.drop w.rawLeanPcs.length =
      [(pPlan s w).directSlots[w.rawLeanPcs.length]'(by rw [hlen]; omega)] := by
    apply List.ext_getElem
    · simp only [List.length_drop, List.length_singleton]
      show (pPlan s w).directSlots.length - _ = 1
      rw [hlen]; omega
    · intro i h1' _
      simp only [List.length_drop] at h1'
      have hi : i = 0 := by
        have : (pPlan s w).directSlots.length = w.rawLeanPcs.length + 1 := hlen
        omega
      subst hi
      simp
  obtain ⟨hk', hs0, e0, -⟩ := plan_raw s.claims.leanPcs (w.rawLeanPcs.map (·.1) ++ w.mergedLeanPcs.toList)
    (w.children.map (·.statement.claims.leanPcs)) (k := w.rawLeanPcs.length) (by simp [hl1])
  have hk2 : w.rawLeanPcs.length < (pPlan s w).directSlots.length := hk'
  have hs : w.rawLeanPcs.length < (slotsOf (pPlan s w)).length := hs0
  have e : (slotsOf (pPlan s w))[w.rawLeanPcs.length] = (pPlan s w).directSlots[w.rawLeanPcs.length] := e0
  have hsl : (slotsOf (pPlan s w)).getD ((hRawP s w).length + 0) 0 =
      (pPlan s w).directSlots[w.rawLeanPcs.length] := by
    show (slotsOf (pPlan s w)).getD w.rawLeanPcs.length 0 = _
    rw [List.getD_eq_getElem _ _ hs]
    exact e
  rw [hsl, hH, mergeSeg, hd, hmg]
  simp only [Option.toList_some, List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, gen_pow_count']
  rfl

/-- **`MainGoalsRE.merge`**: `main_loop9` on an honest run within its words, from `merge_lean_pcs_statements`'
completeness `hMergeC`: the merge's call by a tree of `T a b` within `B a b`, the loop's tree popping `q.pm`, the
honest pushes' merge segment, every node exact. -/
theorem mainGoalsRE_merge {T : ℕ → ℕ → Tree → Prop} {B : ℕ → ℕ → ℕ}
    (hMergeC : LeanPcs.MergeCompleteW fs cert 23 Prover.leanPcsMergeHints T B)
    (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w) {SB SK : FnId → ℕ} {Bw Bv : ℕ → ℕ}
    {Pws Pvs : ℕ → Tree → Prop} {q : MainPops} (hq : ∀ rd, q.pm rd = mergeSeg s w)
    (h0 : (hm fs fp iv s w).nm ≠ 0) :
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop9» (hLmain fs fp iv s w) ((hm fs fp iv s w).mgArgs 1) (Returns [])
      (mainPredsHP fs SB SK Bw Bv (fun _ => B (hMergeH s w).1.length (hMergeH s w).2.length) Pws Pvs
        (fun _ => T (hMergeH s w).1.length (hMergeH s w).2.length) iv s w q).withExact.Pm
      (mainBsH fs SB SK Bw Bv (fun _ => B (hMergeH s w).1.length (hMergeH s w).2.length) s w).Bm := by
  have h0' : (hMergeP s w).length ≠ 0 := h0
  have hnm : (hMergeP s w).length = 1 := by
    have := (hData_bounds (iv := iv) hl fs fp).rm
    change (hMergeP s w).length ≤ 1 at this
    omega
  have hG := merge_callee (fp := fp) hMergeC hn hl h0'
  have hb := regions_lt hl
  have hrm : (hRawP s w).length + (hMergeP s w).length ≤ rP s w := pRaw_le hl.leanPcsStatementsHeld
  have hP1 : 1 ≤ rP s w := by omega
  -- the merged statement's slot
  obtain ⟨hk, hc⟩ := mslot (s := s) (w := w) (j := 0) (by omega)
  have hlen : (s.claims.leanPcs ++ (pPlan s w).duplicates).length = rP s w := List.length_append ..
  have hsl : (slotsOf (pPlan s w)).getD ((hRawP s w).length + 0) 0 = (slotsOf (pPlan s w))[(hRawP s w).length + 0] :=
    List.getD_eq_getElem _ _ hk
  have hslt : (slotsOf (pPlan s w)).getD ((hRawP s w).length + 0) 0 < rP s w := by
    rw [hsl, ← hlen]
    exact plan_lt _ _ _ _ (List.getElem_mem hk)
  have hmem : ∀ j < 1, ∀ rd, MemL rd (hLmain fs fp iv s w) →
      LoadHolds rd (gen ^ (hPos iv s w fs fp 2 + slotCells * (slotsOf (pPlan s w)).getD ((hRawP s w).length + j) 0)) 3 0 ∧
      LoadHolds rd (gen ^ (hPos iv s w fs fp 2 + slotCells * (slotsOf (pPlan s w)).getD ((hRawP s w).length + j) 0)) 4 0 ∧
      LoadHolds rd (gen ^ (hPos iv s w fs fp 2 + slotCells * (slotsOf (pPlan s w)).getD ((hRawP s w).length + j) 0))
        claimCells (markE * gen ^ ((hRawX s w).length + (hRawS s w).length + (hRawP s w).length + j)) := by
    intro j hj rd hM
    obtain rfl : j = 0 := by omega
    have hc' : (s.claims.leanPcs ++ (pPlan s w).duplicates)[(slotsOf (pPlan s w)).getD ((hRawP s w).length + 0) 0]? =
        some ((hMergeP s w)[0]'(by omega)) := by rw [hsl]; exact hc
    have hcl := tableP_claim (fs := fs) (fp := fp) (iv := iv) hM hc'
    have hz : ∀ i, i = 3 ∨ i = 4 → LoadHolds rd (gen ^ (hPos iv s w fs fp 2 +
        slotCells * (slotsOf (pPlan s w)).getD ((hRawP s w).length + 0) 0)) i 0 := fun i hi => by
      have hi5 : i < (LeanVM.Guest.Prover.leanPcsStatementCells ((hMergeP s w)[0]'(by omega))).length := by
        rw [leanPcsStatementCells_length]; rcases hi with rfl | rfl <;> decide
      have h := hcl i hi5
      rwa [← List.getD_eq_getElem _ 0 hi5, leanPcsStatementCells_zero _ hi] at h
    refine ⟨hz 3 (Or.inl rfl), hz 4 (Or.inr rfl), ?_⟩
    have hmk := tableP_mark (fs := fs) (fp := fp) (iv := iv) hM hk
    rw [hMarkP_own s w (by omega), ← hsl] at hmk
    simpa only [Nat.add_assoc] using hmk
  have h := slot_completeAtTBR fs cert mg_is (Bc := fun _ => B (hMergeH s w).1.length (hMergeH s w).2.length)
    (Lin := hLmain fs fp iv s w) (n := 1) (P := rP s w)
    (k := (hRawX s w).length + (hRawS s w).length + (hRawP s w).length) (ex := [gen ^ hW s w 0])
    (tb := hPos iv s w fs fp 2) (tabs := gen ^ etB (mK0 (hData iv s w) fs fp) * gen ^ winTabAt)
    (slot := fun j => (slotsOf (pPlan s w)).getD ((hRawP s w).length + j) 0)
    (Ps := fun rd _ t => (T (hMergeH s w).1.length (hMergeH s w).2.length t ∧
      SameStreams (t.pops coreProgram rd) (Prover.leanPcsMergeHints (hMergeH s w).1 (hMergeH s w).2
        (Hints.childEntryOf (hMergeSt (hMergeH s w).1) (w.children.map (·.statement.claims))
          (pPlan s w).childSlots (hW s w 0))
        (Hints.childEntryOf (hMergeSt (hMergeH s w).2) (w.children.map (·.statement.claims))
          (pPlan s w).childSlots (hW s w 0)))) ∧ t.Every (ExactAt coreProgram rd))
    rfl (by norm_num) (by simp only [slotCells]; omega)
    (fun j hj => by obtain rfl : j = 0 := by omega
                    exact hslt)
    hmem
    (fun j hj i hi => by
      obtain rfl : j = 0 := by omega
      exact tableP_region (fs := fs) (fp := fp) (iv := iv) hslt hi)
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      exact hG) 0 (by norm_num)
  have e : (hm fs fp iv s w).mgArgs 1 = slotArgs 0 1 (rP s w)
      ((hRawX s w).length + (hRawS s w).length + (hRawP s w).length) [gen ^ hW s w 0] (hPos iv s w fs fp 2)
      (gen ^ etB (mK0 (hData iv s w) fs fp) * gen ^ winTabAt) := by
    have hc' : gen ^ ((hm fs fp iv s w).nrx + (hm fs fp iv s w).nrs + (hm fs fp iv s w).nrp +
        (hm fs fp iv s w).nm) = gen ^ hW s w 0 := rfl
    rw [MainIn.mgArgs, slotArgs, hc', ← lastG_eq hP1, hm_tabsW, hTab, pow_add (a := gen) (etB (mK0 (hData iv s w) fs fp)),
      pow_zero, show (hm fs fp iv s w).nm = 1 from hnm]
    rfl
  have hB : (mainBsH fs SB SK Bw Bv (fun _ => B (hMergeH s w).1.length (hMergeH s w).2.length) s w).Bm =
      loopChainB fs fn_idx% «main_loop9» (fun _ => B (hMergeH s w).1.length (hMergeH s w).2.length) (1 - 0 - 1) 0 := by
    show mgLoop.B fs _ (hMergeP s w).length = _
    rw [hnm]
    rfl
  rw [e, hB]
  refine h.monoValid fun rd _ _ t rets _ hv htot hT => ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · show MgFrom _ _ (hMergeP s w).length 0 t
    rw [hnm]
    exact SlotFrom.mono (fun _ _ h => h.1.1) _ _ t hT
  · show t.total fs ≤ (mainBsH fs SB SK Bw Bv (fun _ => B (hMergeH s w).1.length (hMergeH s w).2.length) s w).Bm
    rw [hB]
    exact htot
  · rw [hq, mergeSeg_eq hnm]
    have hp := slotFrom_popsS mg_is (rd := rd) (pc := fun _ => Prover.leanPcsMergeHints (hMergeH s w).1 (hMergeH s w).2
        (Hints.childEntryOf (hMergeSt (hMergeH s w).1) (w.children.map (·.statement.claims))
          (pPlan s w).childSlots (hW s w 0))
        (Hints.childEntryOf (hMergeSt (hMergeH s w).2) (w.children.map (·.statement.claims))
          (pPlan s w).childSlots (hW s w 0)))
      (fun j _ t ht => ht.1.2) (rest := (slotArgs 0 1 (rP s w) ((hRawX s w).length + (hRawS s w).length +
        (hRawP s w).length) [gen ^ hW s w 0] (hPos iv s w fs fp 2) (gen ^ etB (mK0 (hData iv s w) fs fp) * gen ^ winTabAt)).tail)
      (by norm_num) rfl 1 0 t rets (by omega) hv hT
    simpa [mgLoop] using hp
  · exact slotFrom_every mg_is (fun _ _ h => h.2) 1 0 t _ _ hv hT

/-- **`MainSegs.mg`**: the merge's loop's entries, `[]` when it does not run, are the honest pushes' merge segment. -/
theorem mainSegs_merge (hn : NodeRelation bytecode iv s w) {q : MainPops} (hq : ∀ rd, q.pm rd = mergeSeg s w)
    (rd : Reader) : SameStreams (if (hm fs 0 iv s w).nm = 0 then [] else q.pm rd) (mergeSeg s w) := by
  rw [hq]
  split
  · rename_i h0
    have e : mergeSeg s w = [] := by
      unfold mergeSeg
      cases hmg : w.leanPcsMerge with
      | none => simp
      | some m =>
        exfalso
        obtain ⟨hs, -⟩ := hn.leanPcsStatementsHeld.merge (merge := m) (by simp [hmg])
        have h0' : w.mergedLeanPcs.toList.length = 0 := h0
        cases h : w.mergedLeanPcs <;> simp_all
    rw [e]
    exact SameStreams.refl _
  · exact SameStreams.refl _

end
end LeanVM.Guest.B1.Main
