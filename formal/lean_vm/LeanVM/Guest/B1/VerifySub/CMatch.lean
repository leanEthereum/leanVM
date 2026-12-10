/-
  LeanVM.Guest.B1.VerifySub.CMatch

  `verify_sub`'s frames on an honest child match its callees: names, arguments and returns; its
  lift obligations.
-/

module

public import LeanVM.Guest.B1.VerifySub.H.KidLin
public import LeanVM.Guest.B1.VerifySub.CSig
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_sub
import LeanVM.Guest.B1.VerifySub.CLoads
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.B1.VerifySub.H.Vt
import LeanVM.Guest.B1.VerifySub.H.Runs
import LeanVM.Guest.B1.VerifySub.H.Sig
import LeanVM.Guest.B1.VerifySub.H.TermCtx
import LeanVM.Guest.B1.VerifySub.Lanes
import LeanVM.Guest.B1.VerifySub.Lam
import LeanVM.Guest.B1.VerifySub.Tail
import LeanVM.Guest.B1.VerifySub.Body
import LeanVM.Guest.B1.VerifySub.Mid
import LeanVM.Guest.B1.VerifySub.C.Vals
import LeanVM.Guest.B1.VerifySub.C.ValsB
import LeanVM.Guest.B1.VerifySub.H.WhirLen
import LeanVM.Guest.B1.VerifySub.RunId
import LeanVM.Guest.B1.KeccakGkr.VkSpec
import LeanVM.Guest.B1.Shift.RunShape
import LeanVM.Guest.B1.Shift.Layout

/-!
# The frames

On an honest child (`S : ChildSegs`) `verify_sub`'s callees are
`S.kids bs sqE S.tkH (S.honQ bs sqE S.tkH)` on the own buffers' bases `bs`: the tokens it makes
are the honest valuation's (`ChildSegs.tkH`), `verify_tables`, `open_stacked` and the terminal
the slots `honQ`.

* `honQ_vt`: `verify_tables`' slot returns what `verify_sub` reads (`VtRetsOk`).
* `kid9_lin_sub`, `kid14_lin_sub`: `verify_tables` reads the GKR leaves `verify_bus_gkr`
  returned, the terminal, entered, the buffers `certify_placement` and `open_stacked` returned;
  the other callees the caller's words and the own buffers (`kid_lin_sub`).
* `vs_obligations`: the lift obligations of `completeAt_flatDepRBPR`, given the frames' match.
* `vs_calls`: the fifteen frames the body sets up (by the kernel, the dispatches' names read off
  their selectors); `vs_honVals`: the honest valuation's values the frames pass;
  `vs_callsMatch`: the frames match the callees (`VsCallsMatch`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

theorem vs_take_getD {α : Type} (l : List α) {i j : ℕ} (h : i < j) (d : α) :
    (l.take j).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, h]

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- **The tokens `verify_sub` makes**, the honest valuation's: `0` the out-of-domain grind's
permutation's (`squeeze_point_from`'s argument), `1` the slot weights' last squeeze's
(`verify_bus_gkr`'s), `5` the batching challenge's squeeze's (`open_stacked`'s). `2`, `3`, `4` are
tokens its callees return (`verify_bus_gkr`, `verify_shift`, `verify_keccak`), any value. -/
noncomputable def tkH (i : ℕ) : E :=
  if i = 0 then S.kw (val% «verify_sub» "s40.i0:fs_ptr.s0#0")
  else if i = 1 then S.kw (val% «verify_sub» "s53.i3:fs_ptr.s0#0")
  else if i = 5 then S.kw (val% «verify_sub» "s82.i0:fs_ptr.s0#0") else 0

/-- **`verify_tables`' slot returns what `verify_sub` reads**: the cursor past the tables, the
bytecode value, `col_eval_words`. -/
theorem honQ_vt (hbl : bytecode.length = 2 ^ 23) (bs : List ℕ) (sqE : ℕ) (tk : ℕ → E)
    (pv : List (List E × Main.Layout)) :
    ((S.honQ bs sqE tk).vt pv).taken = true ∧
      ∀ rets L, ((S.honQ bs sqE tk).vt pv).Out rets L → S.VtRetsOk bs rets := by
  refine ⟨rfl, fun rets L h ↦ ?_⟩
  obtain ⟨rfl, -⟩ := h
  have hxl : S.xsT.length = 15 + 3 * S.nT + 219 := (S.H_run hbl).2.2.2
  have hn : S.H.n = S.nT := rfl
  refine ⟨?_, rfl, ?_⟩
  · show ptr (S.cT bs) * gen ^ 13 * gen ^ 2 * gen ^ (3 * S.H.n) * gen ^ 219 = ptr (S.cSh bs)
    rw [hn, show S.cSh bs = S.cT bs + 13 + 2 + 3 * S.nT + 219 by unfold ChildSegs.cSh; omega,
      vs_ptr_add, vs_ptr_add, vs_ptr_add, vs_ptr_add]
  · show ptr (S.cT bs) * gen ^ 13 * gen ^ 2 * gen ^ (3 * S.H.n) = ptr (S.cE bs)
    rw [hn, show S.cE bs = S.cT bs + 13 + 2 + 3 * S.nT by
        unfold ChildSegs.cE; rw [hxl, show Tables.nColEvals = 219 from rfl]; omega,
      vs_ptr_add, vs_ptr_add, vs_ptr_add]

/-- `dims_g`'s words as `verify_tables` reads them. -/
theorem dimsW_eq (hbl : bytecode.length = 2 ^ 23) : S.H.dimsW = vsDimsW S.logMem S.hs := by
  have ht : Tables.vtTauList S.H.τ = S.hs := by
    apply List.ext_getElem (by simp [Tables.vtTauList, heights_length6 S.rowsN S.hrowsL,
      ChildSegs.hs])
    intro t h1 h2
    simp only [Tables.vtTauList, List.getElem_map, List.getElem_range]
    rw [← List.getD_eq_getElem _ 0 h2]
    rfl
  rw [Tables.VtHonest.dimsW, vsDimsW, ht, S.hs_count hbl]
  rfl

/-- The stream's first eleven words: the memory's log, the rate, the root's two, the nonce. -/
theorem stream_words (hbl : bytecode.length = 2 ^ 23) :
    (vsStreamW (Coverage.childStream bytecode iv c)).getD 0 0 = eOfNat S.logMem ∧
      (vsStreamW (Coverage.childStream bytecode iv c)).getD 7 0 = eOfNat S.rate ∧
      (vsStreamW (Coverage.childStream bytecode iv c)).getD 8 0 = S.x0 ∧
      (vsStreamW (Coverage.childStream bytecode iv c)).getD 9 0 = S.x1 ∧
      (vsStreamW (Coverage.childStream bytecode iv c)).getD 10 0 = S.oodN := by
  obtain ⟨r0, r1, r2, r3, r4, r5, hr⟩ : ∃ r0 r1 r2 r3 r4 r5, S.rowsN = [r0, r1, r2, r3, r4, r5] := by
    match h : S.rowsN, S.hrowsL with
    | [r0, r1, r2, r3, r4, r5], _ => exact ⟨r0, r1, r2, r3, r4, r5, rfl⟩
  rw [S.stream_eq hbl]
  simp only [sizeWords, hr, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.append_assoc, List.getD_cons_succ, List.getD_cons_zero, and_self]

end ChildSegs

/-! ## The own buffers' sizes -/

private theorem alwaysR_readN : ∀ n, AlwaysR (VerifierProgram.readScalars n) fun l ↦ l.length = n
  | 0 => alwaysR_ret rfl
  | n + 1 => by
    simp only [VerifierProgram.readScalars, VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    exact always_bind_all fun _ ↦ AlwaysR.bind (fun xs h ↦ alwaysR_ret (by simp [h]))
      (alwaysR_readN n)

/-- Every return of `verifyKeccak τ`: a point of `τ + qkeccakSlotBits` coordinates, `kBits`
slices. -/
private theorem always_verifyKeccak_lengths (τ : ℕ) (inst : List E) (output inputs : List E × E) :
    AlwaysR (verifyKeccak τ inst output inputs) fun r ↦
      r.1.length = τ + qkeccakSlotBits ∧ r.2.length = kBits := by
  rw [verifyKeccak_eq]
  simp only [VerifierProgram.bind_eq]
  refine always_bind_all fun _ ↦ always_bind_all fun _ ↦ always_bind_all fun _ ↦
    always_bind_all fun _ ↦ ?_
  refine AlwaysR.bind (fun x hx ↦ ?_) (alwaysR_sumcheck 3 _ _)
  refine AlwaysR.bind (fun sl hsl ↦ ?_) (alwaysR_readN kBits)
  refine always_bind_all fun _ ↦ alwaysR_ret ⟨?_, hsl⟩
  simpa using hx

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- The Keccak reduction's point and slices. -/
theorem kc_lengths : S.kc.2.1.length = S.τ + qkeccakSlotBits ∧ S.kc.2.2.length = kBits := by
  obtain ⟨sp, hsp⟩ := Tables.RunsTo.carries S.runSh S.c5
  obtain ⟨_, -, e⟩ := S.runKk sp hsp [] [] []
  exact always_verifyKeccak_lengths _ _ _ _ _ (returns_of_runId e)

/-- The shift's point has the `KECCAK` table's height of coordinates. -/
theorem sh_length (hbl : bytecode.length = 2 ^ 23) : S.sh.1.length = S.τ := by
  have h := S.runSh
  rw [(S.H_run hbl).2.2.1] at h
  obtain ⟨hpt, -⟩ := vsh_shape h
  rw [hpt, show ((keccakVirt S.claims).headD default).point = (shiftIn S.claims).1 from rfl,
    S.shiftIn_point hbl, List.length_take, Tables.VtHonest.chiW_length S.H]
  have hn : S.τ ≤ S.H.n := by
    rw [S.τ_eq]; exact Tables.VtHonest.n_ge (H := S.H) S.hrowsL (t := 5) (by norm_num)
  exact min_eq_left hn

/-- **The own buffers fit their sizes.** -/
theorem ownW_fits (hbl : bytecode.length = 2 ^ 23)
    (hst : (Coverage.childStream bytecode iv c).length ≤ Coverage.childStreamCap) :
    List.Forall₂ (fun c s ↦ c.length ≤ s) S.ownW (vsSizes) := by
  obtain ⟨hok, -, -, -⟩ := S.H_run hbl
  obtain ⟨-, -, hpl, -⟩ := S.gkr_inv hbl
  obtain ⟨hkp, hks⟩ := S.kc_lengths
  have hnT := S.nT_le hbl
  have hτ : S.τ ≤ 24 := by rw [S.τ_eq]; exact (S.hs_bounds hbl).2
  have hd := S.d_bounds hbl
  have hμ : S.μs ≤ 30 := S.hmu30
  have h8 : (S.rchs.take ringMapWidth).length = 8 := by simp [S.rchs_length, ringMapWidth]
  have h8' : (S.rchs.drop ringMapWidth).length = 8 := by simp [S.rchs_length, ringMapWidth]
  simp only [ChildSegs.ownW, vsSizes, List.forall₂_cons, List.forall₂_nil_left_iff, and_true]
  refine ⟨?_, ?_, by simp [S.hrowsL], ?_, ?_, by rw [hpl]; omega, by rw [S.oodZ_length]; exact hμ,
    by simp, (S.wb_length hbl).le, ?_, by simp [Tables.vtIdxcW],
    by simp [Tables.VtHonest.slots, Tables.bcSlots, busBits], ?_, by rw [hks]; exact le_rfl, ?_,
    by rw [ChildSegs.shW, vshWts_length, shiftWord_counts.1, shiftWord_counts.2.2], S.rchs_length.le,
    by rw [ChildSegs.ctab, vs_ringCoefficients_length _ _ h8 h8']⟩
  · have hpl : S.H.poolW.length = 225 := by
      simp only [Tables.VtHonest.poolW, Tables.VtHonest.pcW, List.length_append,
        List.length_replicate, List.length_map, hok.hx4]; rfl
    omega
  · simp only [vsStreamW, List.length_append, List.length_replicate, Coverage.childStreamCap]
      at hst ⊢
    omega
  · simp [vsDimsW, heights_length6 S.rowsN S.hrowsL, ChildSegs.hs]
  · simp [vsKbW, heights_length6 S.rowsN S.hrowsL, ChildSegs.hs]
  · rw [Tables.VtHonest.chiW_length S.H]; show S.nT ≤ 34; omega
  · rw [hkp, show qkeccakSlotBits = 6 by decide]; omega
  · rw [ChildSegs.rhoW, List.length_append, S.sh_length hbl, squeezeN_length]; omega

end ChildSegs

/-! ## The regions of `verify_tables` and the terminal -/

/-- **`verify_tables` reads the caller's words, the own buffers and the GKR leaves**
`verify_bus_gkr` returned. -/
theorem kid9_lin_sub {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) {iv : Digest256}
    {c : Child} (S : ChildSegs bytecode iv c) (b : ℕ) {sqE : ℕ} {Lin : Main.Layout}
    (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) (tk : ℕ → E) (pv : List (List E × Main.Layout))
    (h8 : Tables.VbgOut (tk 2) (ptr (ChildSegs.cG (bases b (vsSizes))) * gen ^ S.xsG.length)
      S.rG.2.2 (pv.getD 8 ([], [])).1 (pv.getD 8 ([], [])).2) :
    ∀ q ∈ ((S.kids (bases b (vsSizes)) sqE tk (S.honQ (bases b (vsSizes)) sqE tk)).getD 9 noKid pv).Lin,
      SubOf Lin q ∨ SubOf (bufL b (vsSizes) S.ownW) q ∨ q ∈ (pv.getD 8 ([], [])).2 := by
  set bs := bases b (vsSizes)
  have own : ∀ i < 18, SubOf (bufL b (vsSizes) S.ownW) (vb bs i, S.ownW.getD i []) :=
    fun i hi ↦ S.sub_own b hi
  obtain ⟨-, hcur, -, -⟩ := S.H_run hbl
  have hleaves : (S.leavesB pv, S.rG.2.2) ∈ (pv.getD 8 ([], [])).2 := by
    obtain ⟨e, he, hm⟩ := h8
    have hex : ∃ b', (ChildSegs.gkRes pv).1.getD 2 0 = ptr b' ∧
        (b', S.rG.2.2) ∈ (ChildSegs.gkRes pv).2 := by
      refine ⟨e, ?_, hm⟩
      show (pv.getD 8 ([], [])).1.getD 2 0 = _
      rw [he]; rfl
    unfold ChildSegs.leavesB
    split
    · rename_i h'; exact (Classical.choose_spec h').2
    · exact absurd hex ‹_›
  intro q hq
  simp only [ChildSegs.kids, ChildSegs.honQ, List.getD_cons_succ, List.getD_cons_zero,
    Tables.VtHonest.linL, ChildSegs.vtB, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Tables.VtHonest.curW, ← hcur]; exact Or.inr (Or.inl (S.sub_xsT b hbl))
  · exact Or.inr (Or.inl (own 5 (by norm_num)))
  · rw [S.dimsW_eq hbl]; exact Or.inr (Or.inl (own 3 (by norm_num)))
  · exact Or.inr (Or.inl (own 2 (by norm_num)))
  · exact Or.inl (subOf_expTableWordsW hexp)
  · exact Or.inr (Or.inl (own 8 (by norm_num)))
  · exact Or.inr (Or.inl (own 0 (by norm_num)))
  · exact Or.inr (Or.inl (own 9 (by norm_num)))
  · exact Or.inr (Or.inl (own 10 (by norm_num)))
  · exact Or.inr (Or.inr hleaves)
  · exact Or.inr (Or.inl (own 11 (by norm_num)))

/-- **The terminal, entered, reads the caller's words, the own buffers and the buffers
`certify_placement` and `open_stacked` returned.** -/
theorem kid14_lin_sub {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) {iv : Digest256}
    {c : Child} (S : ChildSegs bytecode iv c) (b : ℕ) {sqE : ℕ} {Lin : Main.Layout}
    (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) (tk : ℕ → E) (pv : List (List E × Main.Layout)) :
    ∀ q ∈ ((S.kids (bases b (vsSizes)) sqE tk (S.honQ (bases b (vsSizes)) sqE tk)).getD 14 noKid pv).Lin,
      SubOf Lin q ∨ SubOf (bufL b (vsSizes) S.ownW) q ∨ q ∈ (pv.getD 3 ([], [])).2 ∨
        q ∈ (pv.getD 13 ([], [])).2 := by
  set bs := bases b (vsSizes)
  have own : ∀ i < 18, SubOf (bufL b (vsSizes) S.ownW) (vb bs i, S.ownW.getD i []) :=
    fun i hi ↦ S.sub_own b hi
  intro q hq
  by_cases hok : S.termOk pv
  · have hq' : q ∈ (ChildSegs.cpRes pv).2 ++ (ChildSegs.osRes pv).2 ++ S.termLin bs sqE := by
      have e : ((S.kids bs sqE tk (S.honQ bs sqE tk)).getD 14 noKid pv).Lin =
          (ChildSegs.cpRes pv).2 ++ (ChildSegs.osRes pv).2 ++ S.termLin bs sqE := by
        show @ite _ _ (Classical.propDecidable _) _ _ = _
        rw [@ite_pos' _ _ (Classical.propDecidable _) _ _ hok]
      rw [← e]; exact hq
    simp only [List.mem_append] at hq'
    rcases hq' with (h | h) | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · simp only [ChildSegs.termLin, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl (own 5 (by norm_num)))
      · exact Or.inr (Or.inl (own 9 (by norm_num)))
      · have := own 4 (by norm_num)
        rw [show S.ownW.getD 4 [] = vsKbW S.logMem S.hs from rfl, S.kbW_eq hbl] at this
        exact Or.inr (Or.inl this)
      · exact Or.inl (subOf_self (hexp _ List.mem_cons_self))
      · exact Or.inr (Or.inl (own 12 (by norm_num)))
      · exact Or.inr (Or.inl (own 17 (by norm_num)))
      · exact Or.inr (Or.inl (own 6 (by norm_num)))
  · have e : ((S.kids bs sqE tk (S.honQ bs sqE tk)).getD 14 noKid pv).Lin = [] := by
      show @ite _ _ (Classical.propDecidable _) _ _ = _
      rw [@ite_neg' _ _ (Classical.propDecidable _) _ _ hok]
    rw [e] at hq
    simp at hq

/-!
# `verify_sub`'s obligations

On an honest child, `verify_sub`'s body is flat (`completeAt_flatDepRBPR`): its own buffers hold
`S.ownW`, its callees are `S.kids` on the bump allocator's bases with the honest tokens and slots.
`vs_obligations`: the callees read the caller's words, the own buffers and the results before them
(`kid_lin_sub`, `kid9_lin_sub`, `kid14_lin_sub`), those words are in memory, and the honest
valuation `vsσ rd (vsW S.kw bs outs) (vsArgs …)` satisfies every statement (`vsCPre_complete` on
`vs_sig`), the allocations (`vs_alloc_sizes`, `vs_alloc_bases`), the frames (`VsCallsMatch`) and the
loads (`vs_loads`).
-/

/-- **The frames match the callees** on an honest child, with the own buffers at `b`, for results
satisfying the callees' `Out`s. -/
def VsCallsMatch {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (sqE outE : ℕ) (Lin : Main.Layout) : Prop :=
  ∀ (b : ℕ) (outs : List (List E × Main.Layout)), outs.length = 15 →
    OutsOk (kidsAt (S.kids (bases b (vsSizes)) sqE S.tkH (S.honQ (bases b (vsSizes)) sqE S.tkH)) []
      outs) outs →
    ∀ rd : Reader, Main.MemL rd (bufL b (vsSizes) S.ownW) → Main.MemL rd Lin →
      CallsMatch (vsσ rd (vsW S.kw (bases b (vsSizes)) outs) (vsArgs iv c sqE outE))
        ((vsCPre.filterMap (Stmt.callSF (vsσ rd (vsW S.kw (bases b (vsSizes)) outs)
          (vsArgs iv c sqE outE)))).map
          (Main.mkCall (vsσ rd (vsW S.kw (bases b (vsSizes)) outs) (vsArgs iv c sqE outE))))
        (kidsAt (S.kids (bases b (vsSizes)) sqE S.tkH (S.honQ (bases b (vsSizes)) sqE S.tkH)) [] outs)
        outs

theorem vs_kidsAt_getD (ks : List KidD) (outs : List (List E × Main.Layout)) (j : ℕ) :
    kidAt ks [] outs j = ks.getD j noKid (outs.take j) := by
  simp [kidAt]

/-- **`verify_sub`'s lift obligations on an honest child.** -/
theorem vs_obligations {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) {iv : Digest256}
    {c : Child} (S : ChildSegs bytecode iv c) (fs : FnId → ℕ) {sqE outE : ℕ}
    {Lin : Main.Layout} {κ : ℕ} (hκ : 14 ≤ κ) (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin)
    (hout : (outE, BytecodeClaim.toWords c.freshClaim) ∈ Lin) (hcm : VsCallsMatch S sqE outE Lin) :
    let K := fun fp ↦ S.kids (bases (fp + fs fn_idx% «verify_sub») (vsSizes)) sqE S.tkH
      (S.honQ (bases (fp + fs fn_idx% «verify_sub») (vsSizes)) sqE S.tkH)
    let own := fun fp ↦ bufL (fp + fs fn_idx% «verify_sub») (vsSizes) S.ownW
    let args := vsArgs iv c sqE outE
    (∀ fp outs, OutsOk (kidsAt (K fp) [] outs) outs →
      RegionsOk (fun i ↦ Main.RegionL Lin i ∨ Main.RegionL (own fp) i) (fun _ ↦ False)
        (kidsAt (K fp) [] outs) outs) ∧
    (∀ fp outs, OutsOk (kidsAt (K fp) [] outs) outs → ∀ rd, LowDef κ rd → Main.MemL rd (own fp) →
      Main.MemL rd Lin → Main.MemL rd (outsL (kidsAt (K fp) [] outs) outs) →
      Main.MemL rd (Kid.lins (kidsAt (K fp) [] outs))) ∧
    (∀ fp (outs : List (List E × Main.Layout)), outs.length = (K fp).length →
      OutsOk (kidsAt (K fp) [] outs) outs → ∀ rd, LowDef κ rd → Main.MemL rd (own fp) →
      Main.MemL rd Lin →
      Main.MemL rd (outsL (kidsAt (K fp) [] outs) outs) →
      ∃ σ : Val, σ = vsσ rd (vsW S.kw (bases (fp + fs fn_idx% «verify_sub») (vsSizes)) outs) args ∧
        (Fn.params fn% «verify_sub»).map σ = args ∧ (∀ s ∈ vsCPre, DispOk σ s) ∧
        Stmt.HoldsList (fun _ _ _ ↦ True) rd σ (Fn.body fn% «verify_sub») False (fun r ↦ r = []) ∧
        (vsCPre.filterMap Main.Stmt.allocSz).map (fun x ↦ x.2.elim id fun s ↦ logG (σ s)) =
          vsSizes ∧
        ((vsCPre.filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
          (bases (fp + fs fn_idx% «verify_sub») (vsSizes)).map (fun b ↦ ofK (addressOfIndex b)) ∧
        CallsMatch σ ((vsCPre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ))
          (kidsAt (K fp) [] outs) outs ∧
        ∀ q ∈ vsCPre.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * Parameters.addressOfIndex q.2 =
            Parameters.addressOfIndex i ∧
          (Main.RegionL Lin i ∨ Main.RegionL (own fp) i ∨
            outRegion (kidsAt (K fp) [] outs) outs i)) := by
  intro K own args
  -- callee `j`'s words: the caller's, the own buffers', or an earlier callee's result
  have hlin : ∀ fp (outs : List (List E × Main.Layout)), OutsOk (kidsAt (K fp) [] outs) outs →
      ∀ j < 15, j < outs.length → ∀ q ∈ (kidAt (K fp) [] outs j).Lin,
        SubOf Lin q ∨ SubOf (own fp) q ∨
          ∃ m < j, (kidAt (K fp) [] outs m).taken = true ∧ q ∈ (outs.getD m ([], [])).2 := by
    intro fp outs ho j hj hjo q hq
    rw [vs_kidsAt_getD] at hq
    by_cases h9 : j = 9
    · subst h9
      have h8 := outsOk_at ho 8 (by simp [K, ChildSegs.kids_length]) (by omega) rfl
      rw [vs_kidsAt_getD] at h8
      rcases kid9_lin_sub hbl S (fp + fs fn_idx% «verify_sub») hexp S.tkH (outs.take 9)
        (by rw [vs_take_getD _ (by norm_num : 8 < 9)]; exact h8) q hq with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨8, by norm_num, rfl, by rwa [vs_take_getD _ (show 8 < 9 by norm_num)] at h⟩)
    by_cases h14 : j = 14
    · subst h14
      rcases kid14_lin_sub hbl S (fp + fs fn_idx% «verify_sub») hexp S.tkH (outs.take 14) q hq with
        h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨3, by norm_num, rfl, by rwa [vs_take_getD _ (show 3 < 14 by norm_num)] at h⟩)
      · exact Or.inr (Or.inr ⟨13, by norm_num, rfl, by rwa [vs_take_getD _ (show 13 < 14 by norm_num)] at h⟩)
    exact (kid_lin_sub hbl S (fp + fs fn_idx% «verify_sub») hexp S.tkH hj h9 h14 (outs.take j) q
      hq).imp_right Or.inl
  refine ⟨?_, ?_, ?_⟩
  · -- the callees read the caller's words, the own buffers, the results before them
    intro fp outs ho
    refine regionsOk_kidsAt _ _ _ _ fun j hj hjo _ i hi ↦ ?_
    have hj15 : j < 15 := by simpa [K, ChildSegs.kids_length] using hj
    obtain ⟨q, hq, h1, h2⟩ := hi
    rcases hlin fp outs ho j hj15 hjo q hq with h | h | ⟨m, hm, hmt, hmq⟩
    · exact Or.inl (Or.inl (subOf_region h h1 h2))
    · exact Or.inl (Or.inr (subOf_region h h1 h2))
    · exact Or.inr (Or.inr ⟨m, hm, hmt, ⟨q, hmq, h1, h2⟩⟩)
  · -- the callees' words are in memory
    intro fp outs ho rd _ hB hL hLo
    refine memL_lins_kidsAt _ _ _ fun j hj hjo q hq ↦ ?_
    have hj15 : j < 15 := by simpa [K, ChildSegs.kids_length] using hj
    rcases hlin fp outs ho j hj15 hjo q hq with h | h | ⟨m, hm, hmt, hmq⟩
    · exact subOf_memL hL h
    · exact subOf_memL hB h
    · exact memL_outsL_at hLo m (by simp [K, ChildSegs.kids_length]; omega) (by omega) hmt q hmq
  · -- the honest valuation
    intro fp outs hlen ho rd hlow hB hL hLo
    have hl15 : outs.length = 15 := by rw [hlen]; rfl
    set b := fp + fs fn_idx% «verify_sub» with hb
    have O := vs_outs S (bases b (vsSizes)) sqE S.tkH (S.honQ (bases b (vsSizes)) sqE S.tkH) outs hl15
      (fun pv ↦ S.honQ_vt hbl _ sqE S.tkH pv) ho
    obtain ⟨D⟩ := vs_sig hbl S b sqE outE hexp hout O hκ hlow hB hL
    have hla : args.length = 6 := rfl
    refine ⟨vsσ rd (vsW S.kw (bases b (vsSizes)) outs) args, rfl, ?_, vs_dispOk D, ?_,
      vs_alloc_sizes, vs_alloc_bases hla S.kw _ outs (by rw [bases_length]; rfl),
      hcm b outs hl15 ho rd hB hL, fun q hq ↦ ?_⟩
    · rw [vs_params]
      simp only [List.map_cons, List.map_nil]
      rw [vsC_param hla (i := 0) (by norm_num), vsC_param hla (i := 1) (by norm_num),
        vsC_param hla (i := 2) (by norm_num), vsC_param hla (i := 3) (by norm_num),
        vsC_param hla (i := 4) (by norm_num), vsC_param hla (i := 5) (by norm_num)]
      rfl
    · rw [show Fn.body fn% «verify_sub» = vsCPre ⧺ [.ret []] from vs_body.trans vsT_splitPre,
        holdsList_append]
      exact vsCPre_complete D (by simp [Stmt.HoldsList, Stmt.Holds])
    · obtain ⟨i, hi, h⟩ := vs_loads hbl S b sqE outE hexp hout O hB D q hq
      exact ⟨i, hi, h.imp_right Or.inl⟩

/-! ## The frames, by the kernel -/

/-- A frame's shape: a call's callee, or a dispatch's selector and callees. -/
def vsCallSk : Stmt → Option (Option V × (FnId ⊕ (V × List FnId)) × List V × List V)
  | .call f a r => some (none, .inl f, a, r)
  | .callIf c f a => some (some c, .inl f, a, [])
  | .dispatch x fs a r => some (none, .inr (x, fs), a, r)
  | _ => none

/-- A frame's shape, its dispatch resolved on `σ`. -/
noncomputable def vsResolve (σ : Val) :
    Option V × (FnId ⊕ (V × List FnId)) × List V × List V → Option V × FnId × List V × List V
  | (c, .inl f, a, r) => (c, f, a, r)
  | (c, .inr (x, fs), a, r) => (c, fs.getD (logG (σ x)) 0, a, r)

theorem callSF_sk (σ : Val) (s : Stmt) : Stmt.callSF σ s = (vsCallSk s).map (vsResolve σ) := by
  cases s <;> rfl

/-- Numbered values. -/
def vsNs (l : List ℕ) : List V := l.map V.n

/-- **The fifteen frames' shapes**, the template's (`vsT`). -/
def vsCallSkL : List (Option V × (FnId ⊕ (V × List FnId)) × List V × List V) :=
  [(none, .inl fn_idx% «g_power_of_word», vsNs [39], vsNs [42]),
    (none, .inl fn_idx% «g_power_of_word», vsNs [15], vsNs [50]),
    (none, .inl fn_idx% «log2_ceil_in_the_exponent__L0_L34», vsNs [191, 4], vsNs [192]),
    (none, .inl fn_idx% «certify_placement», vsNs [61, 4], vsNs [203, 204]),
    (none, .inl fn_idx% «log2_ceil_in_the_exponent__L16_L34», vsNs [203, 4], vsNs [205]),
    (none, .inr (.n 278, vsSqpNames), vsNs [217, 215, 272], vsNs [273]),
    (none, .inl fn_idx% «opening_message__L1_L1», vsNs [273, 276, 274], vsNs [277, 278, 279, 280]),
    (none, .inr (.n 364, vsBgNames), vsNs [278, 288], vsNs [289]),
    (none, .inl fn_idx% «verify_bus_gkr», vsNs [338, 280, 192, 193, 340, 13], vsNs [341, 342, 343]),
    (none, .inl fn_idx% «verify_tables», vsNs [341, 342, 0, 1, 193, 192, 49, 14, 4, 290, 336, 6, 344,
      345, 343, 382, 380, 13], vsNs [383, 384, 385, 386, 387, 388]),
    (none, .inl fn_idx% «verify_shift», vsNs [383, 384, 389, 344, 395, 392, 393, 397],
      vsNs [398, 399, 400, 401]),
    (none, .inl fn_idx% «verify_keccak», vsNs [398, 399, 389, 392, 393, 400, 401, 390, 391, 403, 13],
      vsNs [404, 405]),
    (none, .inl fn_idx% «ring_switch_target», vsNs [391, 527], vsNs [1041]),
    (none, .inr (.n 278, vsOpenNames), vsNs [44, 1044, 1535, 197, 200, 203, 1537, 1539, 4],
      vsNs [1540, 1541, 1542, 1543, 1544]),
    (none, .inl fn_idx% «check_opening_terminal», vsNs [4, 193, 344, 387, 192, 385, 50, 389, 61, 1042,
      204, 390, 528, 1541, 1542, 1543, 1544, 1540, 272, 205], [])]

theorem vs_callsSk : vsCPre.filterMap vsCallSk = vsCallSkL := by decide +kernel

theorem vs_filterMap_map {α β γ : Type} (g : α → Option β) (f : β → γ) :
    ∀ l : List α, l.filterMap (fun x ↦ (g x).map f) = (l.filterMap g).map f
  | [] => rfl
  | a :: l => by
    cases h : g a <;> simp [h, vs_filterMap_map g f l]

/-- **The frames** of `verify_sub`'s body on `σ`. -/
theorem vs_calls (σ : Val) : (vsCPre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ) =
    (vsCallSkL.map (vsResolve σ)).map (Main.mkCall σ) := by
  rw [show Stmt.callSF σ = fun s ↦ (vsCallSk s).map (vsResolve σ) from funext (callSF_sk σ),
    vs_filterMap_map, vs_callsSk]

/-! ## The returns -/

theorem vsRetVars_w : ∀ j < 15, ∀ k < (vsRetVars.getD j []).length,
    (vsRetVars.getD j []).getD k 0 ∈ vsWVars := by decide

/-- **A frame's returns are the oracle's**: the callee's results. -/
theorem vs_rets {rd : Reader} {args : List E} (hl : args.length = 6) (kw : ℕ → E) (bs : List ℕ)
    (outs : List (List E × Main.Layout)) {j : ℕ} (hj : j < 15) {rs : List ℕ}
    (hrs : vsRetVars.getD j [] = rs) (hlen : (outs.getD j ([], [])).1.length = rs.length) :
    (vsNs rs).map (vsσ rd (vsW kw bs outs) args) = (outs.getD j ([], [])).1 := by
  subst hrs
  apply List.ext_getElem (by rw [vsNs, List.length_map, List.length_map, hlen])
  intro k h1 h2
  have hk : k < (vsRetVars.getD j []).length := by
    rw [vsNs, List.length_map, List.length_map] at h1; exact h1
  simp only [vsNs, List.getElem_map]
  rw [← List.getD_eq_getElem _ 0 hk,
    vs_w hl (vsRetVars_w j hj k hk), vsW_ret kw bs outs hj hk, List.getD_eq_getElem _ _ (by omega)]

/-! ## The honest valuation's values -/

theorem vs_sq_getD {k : ℕ} (hk : k < 34) : expTabAllWords.getD k 0 = gen ^ 2 ^ k := by
  have h := congrArg (fun l ↦ l.getD k 0) expTableWords_sq
  simp only [List.drop_zero] at h
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk, ← List.getD_eq_getElem?_getD] at h
  rw [h, Tables.gSquaresList, List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

local notation "ς" => vsσ rd w args

theorem vsPushStep_memT {b : ℕ} (hb : b < 41) {s : Stmt} (hs : s ∈ vsPushStep b) : s ∈ vsPushT := by
  rw [vsPushT, nPush_eq]
  exact List.mem_append_left _ (List.mem_flatMap.2 ⟨b, List.mem_range.2 hb, hs⟩)

/-- **A push block's square**: `g^(2^κ_b)` read from `g_squares`. -/
theorem vs_pushVal (hl : args.length = 6) {sqE logMem : ℕ} {hs : List ℕ}
    (hh : ∀ x ∈ hs, x < 33) (hm : logMem ≤ 32)
    (hkb : ∀ s < 8, ς (.n (84 + s)) = gen ^ (([0, logMem] ++ hs).getD s 0))
    (hp4 : ς (.n 4) = ptr sqE) (hsq : ReadsAt rd (ptr sqE) expTabAllWords) {b : ℕ} (hb : b < 41) :
    ς (.n (vsPushD b)) = gen ^ 2 ^ pushKappa logMem hs b := by
  have hsrc : Tables.blockKappaSrc.getD b 0 < 8 := blockKappaSrc_lt b hb
  have hk := pushKappa_lt hh hm hb
  have hg := vsPushT_good (rd := rd) (w := w) hl _ (vsPushStep_memT hb (vsPushStep_ld b))
  rw [vsg_rdAt hg (vs_notS.2.2.1 b hb), vs_pushP hl (by rw [nPush_eq]; exact hb), hp4, hkb _ hsrc]
  have hr := hsq (pushKappa logMem hs b) (by rw [length_expTabAllWords]; omega)
  rw [← List.getD_eq_getElem _ 0, vs_sq_getD hk, pushKappa, ← loadHolds_mul_gen_pow] at hr
  rw [vs_rdAt_of_load hr, pushKappa]

/-- **The push blocks' total** `g^(Σ_b 2^κ_b)`, block by block. -/
theorem vs_pushProd (hl : args.length = 6) {sqE logMem : ℕ} {hs : List ℕ}
    (hh : ∀ x ∈ hs, x < 33) (hm : logMem ≤ 32)
    (hkb : ∀ s < 8, ς (.n (84 + s)) = gen ^ (([0, logMem] ++ hs).getD s 0))
    (hp4 : ς (.n 4) = ptr sqE) (hsq : ReadsAt rd (ptr sqE) expTabAllWords) :
    ∀ n < 41, ς (.n (vsPV n)) =
      gen ^ ((List.range (n + 1)).map fun b ↦ 2 ^ pushKappa logMem hs b).sum := by
  intro n
  induction n with
  | zero =>
    intro _
    rw [show vsPV 0 = vsPushD 0 from rfl, vs_pushVal hl hh hm hkb hp4 hsq (by norm_num)]
    simp
  | succ n ih =>
    intro hn
    have hm3 : vsMul (vsPV (n + 1)) (vsPV n) (70 + 3 * (n + 1)) ∈ vsPushStep (n + 1) := by
      simp [vsPushStep]
    have e := vsg_mul (by unfold vsPV; omega) (by unfold vsPV; omega)
      (vsPushT_good (rd := rd) (w := w) hl _ (vsPushStep_memT hn hm3))
    rw [e, ih (by omega), show 70 + 3 * (n + 1) = vsPushD (n + 1) by simp [vsPushD],
      vs_pushVal hl hh hm hkb hp4 hsq hn, ← pow_add, List.range_succ (n := n + 1), List.map_append,
      List.sum_append]
    simp

/-- **The batching's targets and powers**, claim by claim. -/
theorem vs_lamChain (hl : args.length = 6) {lam : E} {W : ℕ → E}
    (hW : ∀ i < vsBatched, ς (.n (1468 + 4 * i)) = W i) (hlam0 : ς (.n 1455) = lam) :
    ∀ j ≤ vsBatched, ς (.n (vsTg j)) =
      ς (.n 1454) + ((List.range j).map fun i ↦ lam ^ (i + 1) * W i).sum ∧
      ς (.n (vsPw j)) = lam ^ (j + 1) := by
  intro j
  induction j with
  | zero => intro _; simp [vsTg, vsPw, hlam0]
  | succ j ih =>
    intro hj
    obtain ⟨e1, e2⟩ := ih (by omega)
    obtain ⟨m1, a2, m3⟩ := (vs_lamV (rd := rd) (w := w) hl).2.1 j (by omega)
    rw [show vsTg (j + 1) = 1047 + 4 * j by simp only [vsTg, Nat.add_one_ne_zero, ↓reduceIte]; omega,
      show vsPw (j + 1) = 1048 + 4 * j by simp only [vsPw, Nat.add_one_ne_zero, ↓reduceIte]; omega,
      a2, m1, m3, e1, e2, hW j (by omega), hlam0, List.range_succ, List.map_append, List.sum_append]
    refine ⟨?_, by rw [← pow_succ]⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]

end

/-- The batched target as `dot (powers λ 124)`. -/
theorem vs_dotTarget {lam T0 v : E} {W : ℕ → E} :
    T0 + ((List.range 122).map fun i ↦ lam ^ (i + 1) * W i).sum + lam ^ 123 * v =
      dot (powers lam 124) (T0 :: ((List.range' 0 122).map W ++ [v])) := by
  have hp : powers lam 124 =
      1 :: (powersFrom (lam ^ (0 + 1)) lam 122 ++ powersFrom (lam ^ (0 + 1) * lam ^ 122) lam 1) := by
    rw [← lam_powersFrom_add, powers, show (124 : ℕ) = 123 + 1 from rfl, powersFrom, one_mul,
      zero_add, pow_one]
  have hlen : (powersFrom (lam ^ (0 + 1)) lam 122).length = ((List.range' 0 122).map W).length := by
    rw [List.length_map, List.length_range', lam_powersFrom_length]
  rw [hp, lam_dot_cons, lam_dot_append hlen, lam_dot_range, List.range_eq_range']
  simp only [powersFrom, dot, List.zipWith_cons_cons, List.zipWith_nil_right, List.foldl_cons,
    List.foldl_nil]
  ring

/-- **What the honest valuation gives the frames' arguments** on an honest child. -/
structure VsHonVals {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (bs : List ℕ) (sqE : ℕ) (σ : Val) : Prop where
  rate : σ (.n (val% «verify_sub» "x@8")) = eOfNat S.rate
  logMem : σ (.n (val% «verify_sub» "x@1")) = eOfNat S.logMem
  push : σ (.n (val% «verify_sub» "push_total@41")) = gen ^ S.pushT
  sizeSel : σ (.n (val% «verify_sub» "size_sel")) = gen ^ (S.μs - 20)
  oodCh : σ (.n (val% «verify_sub» "nxt[0]@3")) = challengeOf S.oodSt
  tk0 : σ (.n (val% «verify_sub» "s40.i0:fs_ptr.s0#0")) = S.tkH 0
  oodPt : σ (.n (val% «verify_sub» "word0~5")) = ptr (vb bs 1) * gen ^ 11
  busSel : σ (.n (val% «verify_sub» "bus_grind")) = gen ^ (S.d - 20)
  beta : σ (.n (val% «verify_sub» "nxt[0]@19")) = S.wb.2
  tk1 : σ (.n (val% «verify_sub» "s53.i3:fs_ptr.s0#0")) = S.tkH 1
  tau : σ (.n (val% «verify_sub» "tau_keccak_g")) = gen ^ S.τ
  shWords : σ (.n (val% «verify_sub» "fs0@5~4")) = ptr (S.cL bs)
  rateSel : σ (.n (val% «verify_sub» "rate_sel")) = Whir.rateSel S.rate
  lam : σ (.n (val% «verify_sub» "nxt[0]@36")) = S.lam
  tk5 : σ (.n (val% «verify_sub» "s82.i0:fs_ptr.s0#0")) = S.tkH 5
  target : σ (.n (val% «verify_sub» "target@137")) = S.target
  x0 : σ (.n (val% «verify_sub» "x@9")) = S.x0
  x1 : σ (.n (val% «verify_sub» "x@10")) = S.x1
  cW : σ (.n (val% «verify_sub» "sumcheck_target~2")) = ptr (S.cW bs)
  tabs : ∀ d ∈ [val% «verify_sub» "done~2", val% «verify_sub» "fs0@3~5",
    val% «verify_sub» "fs0@4~7", val% «verify_sub» "fs0@5~7", val% «verify_sub» "fs0@6~3",
    val% «verify_sub» "sumcheck_target~4"], σ (.n d) = ptr sqE * gen ^ winTabAt

/-- **The honest valuation's values.** -/
theorem vs_honVals {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) {iv : Digest256}
    {c : Child} (S : ChildSegs bytecode iv c) (b sqE outE : ℕ) {Lin : Main.Layout}
    (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) {outs : List (List E × Main.Layout)}
    (O : VsOuts S (bases b (vsSizes)) outs) (o12 : (outs.getD 12 ([], [])).1 = [S.rs.1])
    {rd : Reader} (hB : Main.MemL rd (bufL b (vsSizes) S.ownW)) (hL : Main.MemL rd Lin) :
    VsHonVals S (bases b (vsSizes)) sqE
      (vsσ rd (vsW S.kw (bases b (vsSizes)) outs) (vsArgs iv c sqE outE)) := by
  set bs := bases b (vsSizes) with hbs
  set w := vsW S.kw bs outs with hw
  set args := vsArgs iv c sqE outE with hargs
  have hl : args.length = 6 := rfl
  have own : ∀ i < 18, ReadsAt rd (ptr (bs.getD i 0)) (S.ownW.getD i []) :=
    fun i hi ↦ hB (_, _) (vs_own_mem S b hi)
  have wa : ∀ {i a : ℕ}, i < 18 → vsAllocVars.getD i 0 = a → w a = ptr (bs.getD i 0) := by
    intro i a hi ha; rw [← ha]; exact vsW_alloc _ _ _ hi
  have wr : ∀ {j k a : ℕ}, j < 15 → k < (vsRetVars.getD j []).length →
      (vsRetVars.getD j []).getD k 0 = a → w a = (outs.getD j ([], [])).1.getD k 0 := by
    intro j k a hj hk ha; rw [← ha]; exact vsW_ret _ _ _ hj hk
  have wk : ∀ {n : ℕ}, vsKeyB n = true → w n = S.kw n := fun h ↦ vsW_key _ _ _ h
  have hd := S.d_bounds hbl
  -- the stream
  have hS : ReadsAt rd (w 13) (vsStreamW (Coverage.childStream bytecode iv c)) := by
    rw [wa (i := 1) (a := 13) (by norm_num) rfl]; exact own 1 (by norm_num)
  have hSl := vs_streamW_length (Coverage.childStream bytecode iv c)
  have hws : ∀ k < 11, LoadHolds rd (w 13) k
      ((vsStreamW (Coverage.childStream bytecode iv c)).getD k 0) :=
    fun k hk ↦ vs_rdg hS (by simp only [Coverage.childStreamCap] at hSl; omega)
  obtain ⟨st0, st7, st8, st9, st10⟩ := S.stream_words hbl
  have W := fun k (hk : k < 10) ↦ vs_word (rd := rd) (w := w) hl hk (hws k (by omega))
  obtain ⟨-, o215, o276⟩ := vs_ood (rd := rd) (w := w) hl (hws 10 (by omega))
  -- the callees' returns
  have h42 : w 42 = gen ^ S.rate := by
    rw [wr (j := 0) (k := 0) (a := 42) (by norm_num) (by decide) rfl, O.o0]; rfl
  have h50 : w 50 = gen ^ S.logMem := by
    rw [wr (j := 1) (k := 0) (a := 50) (by norm_num) (by decide) rfl, O.o1]; rfl
  have h192 : w 192 = gen ^ S.d := by
    rw [wr (j := 2) (k := 0) (a := 192) (by norm_num) (by decide) rfl, O.o2, S.d_eq hbl]; simp
  have h205 : w 205 = gen ^ S.μs := by
    rw [wr (j := 4) (k := 0) (a := 205) (by norm_num) (by decide) rfl, O.o4, S.μs_eq hbl]; rfl
  have h388 : w 388 = ptr (S.cE bs) := by
    rw [wr (j := 9) (k := 5) (a := 388) (by norm_num) (by decide) rfl]; exact O.o9.2.2
  -- the sizes and `kappa_base`
  obtain ⟨-, h44, -, -, -, -, -, -, h62, h63, h64⟩ :=
    vs_sizesV (rd := rd) (w := w) (args := args) hl S.hr1 S.hlm1 h42 h50
  have hdims : ReadsAt rd (w 49) (vsDimsW S.logMem S.hs) := by
    rw [wa (i := 3) (a := 49) (by norm_num) rfl]; exact own 3 (by norm_num)
  have hkb : ∀ s < 8, vsσ rd w args (.n (84 + s)) = gen ^ (([0, S.logMem] ++ S.hs).getD s 0) := by
    intro s hs
    rw [← S.kb_pow hbl hs]
    rcases s with _ | _ | t
    · exact h62
    · exact h63
    · rw [show 62 + (t + 2) = 64 + t by omega, h64 t (by omega),
        vs_rdAt_of_load (vs_rdg hdims (k := 1 + t) (by simp [vsDimsW, S.hs_length]; omega))]
      simp only [vsDimsW, List.getD_cons_succ, show 1 + t = t + 1 by omega]
  have hp4 : vsσ rd w args (.n 4) = ptr sqE := vsC_param hl (by norm_num)
  have hsq0 := hL (sqE, expTabAllWords) (hexp _ List.mem_cons_self)
  have hsq : ReadsAt rd (ptr sqE) expTabAllWords := by dsimp only at hsq0; exact hsq0
  -- the calls' arguments
  obtain ⟨c340, c382, c397, c403, c389, c395⟩ := vs_callsV (rd := rd) (w := w) (args := args) hl
  obtain ⟨t1537, t1539⟩ := vs_tailV (rd := rd) (w := w) (args := args) hl
  obtain ⟨h282, -, c288⟩ := vs_busGrind (rd := rd) (w := w) (args := args) hl hd.1 h192
  -- the batching
  have hlamW : vsσ rd w args (.n 1455) = S.lam := by
    rw [(vs_lamV (rd := rd) (w := w) hl).1, wk (by decide), ChildSegs.kw]; simp
  set sc := S.claims with hsc
  have hsv : sc.map (·.value) = S.H.xs4 ++ S.ysT ++ S.H.pcW := S.sent_values hbl
  have hx4 : S.H.xs4.length = 4 := (S.H_run hbl).1.hx4
  have hyl := S.ysT_length hbl
  have hpcl : S.H.pcW.length = 2 := by simp [Tables.VtHonest.pcW]
  have hcl : sc.length = 225 := by
    rw [← List.length_map (f := (·.value)), hsv]; simp [hx4, hyl, hpcl]
  have hpoolW : ReadsAt rd (vsσ rd w args (.n 6)) (S.H.xs4 ++ (List.replicate 219 0 ++ S.H.pcW)) := by
    rw [vs_w hl (by decide), wa (i := 0) (a := 6) (by norm_num) rfl, ← List.append_assoc]
    exact own 0 (by norm_num)
  have hpool : ReadsAt rd (vsσ rd w args (.n 6)) ((sc.take 4).map (·.value)) := by
    rw [List.map_take, hsv, List.append_assoc, List.take_left' hx4]
    exact (Main.readsAt_append'.1 hpoolW).1
  have hpi : ReadsAt rd (vsσ rd w args (.n 6) * gen ^ 223) ((sc.drop 223).map (·.value)) := by
    rw [List.map_drop, hsv, List.drop_left' (by simp [hx4, hyl])]
    have h2 := (Main.readsAt_append'.1 (Main.readsAt_append'.1 hpoolW).2).2
    rw [hx4, List.length_replicate, mul_assoc, ← pow_add] at h2
    exact h2
  have hcew : ReadsAt rd (vsσ rd w args (.n 636)) (((sc.drop 4).take 219).map (·.value)) := by
    rw [List.map_take, List.map_drop, hsv, List.append_assoc, List.drop_left' hx4,
      List.take_left' hyl, vs_w hl (by decide), h388]
    have hxl := (S.H_run hbl).2.2.2
    have h := subOf_memL hB (subOf_sub (S.sub_xsT b hbl) (15 + 3 * S.nT) S.ysT
      (by rw [hyl]; omega) (by rw [ChildSegs.ysT, List.take_length]))
    rwa [show S.cT bs + (15 + 3 * S.nT) = S.cE bs by
      unfold ChildSegs.cE; rw [hxl, show Tables.nColEvals = 219 from rfl]; omega] at h
  set Wv : ℕ → E := fun i ↦ (sc.map (·.value)).getD (vsKept i) 0 with hWv
  have hW : ∀ i < vsBatched, vsσ rd w args (.n (1468 + 4 * i)) = Wv i := fun i hi ↦
    vsg_read (vsLamT_good (rd := rd) (w := w) hl _ (vsLamStep_mem hi List.mem_cons_self))
      (vs_notS.2.2.2.2.2.2.1 i hi)
      (claim_load hcl hpool hcew hpi (vsKept i) (by rw [vsKept_eq]; rw [vsBatched_eq] at hi; split <;> omega))
  obtain ⟨e1531, e1532⟩ := vs_lamChain (rd := rd) (w := w) hl hW hlamW vsBatched le_rfl
  rw [vsBatched_eq, show vsTg 122 = 1531 from rfl] at e1531
  rw [vsBatched_eq, show vsPw 122 = 1532 from rfl] at e1532
  obtain ⟨m1534, a1535⟩ := (vs_lamV (rd := rd) (w := w) hl).2.2
  have h1533 : vsσ rd w args (.n 2008) = S.oodV := by
    refine vsg_read (vsLamT_good (rd := rd) (w := w) hl _ (by
      rw [vsLamT]; exact List.mem_append_right _ List.mem_cons_self)) vs_notS.2.2.2.2.2.1 ?_
    rw [vs_w hl (by decide), wa (i := 7) (a := 274) (by norm_num) rfl]
    exact vs_rdg (xs := [S.oodV]) (own 7 (by norm_num)) (by simp)
  have h1041 : vsσ rd w args (.n 1454) = S.rs.1 := by
    rw [vs_w hl (by decide), wr (j := 12) (k := 0) (a := 1041) (by norm_num) (by decide) rfl, o12]; rfl
  have hcol : sc.map (·.column) = Tables.claimColumns := by
    have e := congrArg (List.filter (· != Tables.keccakIdxColumn)) (S.claims_columns hbl)
    rw [List.filter_map, Tables.vtAllColumns_sent] at e
    exact e
  have hV : (sc.take 106 ++ sc.drop 209).map (·.value) = (List.range' 0 122).map Wv := by
    apply List.ext_getElem (by simp [hcl])
    intro i h1 h2
    simp only [List.length_range', List.length_map] at h2
    simp only [List.getElem_map, List.getElem_range', Wv, vsKept_eq, zero_add, Nat.one_mul]
    rw [List.getD_eq_getElem _ _ (by simp [hcl]; split <;> omega), List.getElem_map]
    by_cases hi : i < 106
    · simp only [hi, ↓reduceIte]
      rw [List.getElem_append_left (by simp [hcl]; omega), List.getElem_take]
    · simp only [hi, ↓reduceIte]
      rw [List.getElem_append_right (by simp [hcl]; omega), List.getElem_drop]
      simp only [List.length_take, hcl, show min 106 225 = 106 from rfl,
        show 209 + (i - 106) = i + 103 by omega]
  refine ⟨(W 7 (by omega)).1.trans st7, (W 0 (by omega)).1.trans st0, ?_,
    (vs_placeV (rd := rd) (w := w) (args := args) (m := S.μs) hl S.hmu20 h205).1, ?_, ?_,
    by rw [o276, wa (i := 1) (a := 13) (by norm_num) rfl]; rfl, h282, ?_, ?_, ?_, ?_,
    by rw [h44, Whir.rateSel, gen_pow_eq_ofK], hlamW, ?_, ?_, (W 8 (by omega)).1.trans st8,
    (W 9 (by omega)).1.trans st9, ?_, ?_⟩
  · -- the push blocks' total
    have h := vs_pushProd (rd := rd) (w := w) (args := args) hl (S.hs_lt33 hbl) (S.h30.trans (by norm_num))
      hkb hp4 hsq 40 (by norm_num)
    rw [ChildSegs.pushT, nPush_eq]
    exact h
  · rw [o215 0 (by norm_num), wk (by decide), ChildSegs.kw]; simp
  · rw [o215 2 (by norm_num), wk (by decide)]; simp [ChildSegs.tkH]
  · rw [(vs_fpw (rd := rd) (w := w) (args := args) hl).2, wk (by decide), ChildSegs.kw]; simp
  · have hk : vsσ rd w args (.n 586) = w 338 :=
      vsg_keccakOut (vsFpwT_good (rd := rd) (w := w) hl _ (show permA vsZeroMsgs (.n 335)
        (vsRun 336 3) ∈ vsFpwT by rw [vsFpwT]; exact List.mem_append_right _ List.mem_cons_self))
        (v := .n 586) (List.mem_map.2 ⟨2, List.mem_range.2 (by norm_num), rfl⟩)
    rw [hk, wk (by decide)]; simp [ChildSegs.tkH]
  · rw [c389, vs_rdAt_of_load (vs_rdg hdims (k := 6) (by simp [vsDimsW, S.hs_length])), S.τ_eq]
    simp only [vsDimsW, List.getD_cons_succ]
    rw [S.hs_count hbl, List.getD_eq_getElem _ _ (by simp [S.hs_length]), List.getElem_map,
      List.getD_eq_getElem _ _ (by simp [S.hs_length])]
  · rw [c395, h388, ← vs_ptr_add]
    unfold ChildSegs.cL
    rw [show (guest_const% KECCAK_OUT_POOL : ℕ) - Tables.nBusClaims = 102 from rfl]
  · have hk : vsσ rd w args (.n 2011) = w 1044 :=
      vsg_keccakOut (vsLamT_good (rd := rd) (w := w) hl _ (show permA vsZeroMsgs (.n 525)
        (vsRun 1042 3) ∈ vsLamT by rw [vsLamT]; exact List.mem_append_left _ List.mem_cons_self))
        (v := .n 2011) (List.mem_map.2 ⟨2, List.mem_range.2 (by norm_num), rfl⟩)
    rw [hk, wk (by decide)]; simp [ChildSegs.tkH]
  · -- the target
    rw [a1535, m1534, e1531, e1532, h1533, h1041, S.target_eq hbl, notLanes_eq hcol, ← hsc, hV,
      List.cons_append]
    exact vs_dotTarget
  · have hcW : S.cW bs = S.cK bs + S.xsKk.length + 1 := by
      simp only [ChildSegs.cW, ChildSegs.cR, ChildSegs.cK, S.ring_inv.1, S.hxsK, List.length_append,
        List.length_cons, List.length_nil]
      omega
    rw [t1537, wr (j := 11) (k := 1) (a := 405) (by norm_num) (by decide) rfl,
      O.o11, hcW, vs_ptr_add, vs_ptr_add, pow_one]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [c288, hp4]
    · rw [c340, hp4]
    · rw [c382, hp4]
    · rw [c397, hp4]
    · rw [c403, hp4]
    · rw [t1539, hp4]

/-! ## The frames match -/

/-- What the frames' match reads of the callees' results and the valuation `σ`. -/
structure VsCtx {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (bs : List ℕ) (sqE : ℕ) (outs : List (List E × Main.Layout)) (σ : Val) : Prop where
  V : VsHonVals S bs sqE σ
  O : VsOuts S bs outs
  o3 : Tables.cpOut S.logMem S.hs (outs.getD 3 ([], [])).1 (outs.getD 3 ([], [])).2
  o5 : (outs.getD 5 ([], [])).1.length = 1
  o6 : (outs.getD 6 ([], [])).1.length = 4 ∧
    (outs.getD 6 ([], [])).1.getD 0 0 = challengeOf (S.s2.nonceState S.busN) ∧
    (outs.getD 6 ([], [])).1.getD 1 0 = powCell (S.s2.nonceState S.busN) ∧
    (outs.getD 6 ([], [])).1.getD 3 0 = ptr (ChildSegs.cG bs)
  o7 : (outs.getD 7 ([], [])).1 = [0]
  o8 : Tables.VbgOut (S.tkH 2) (ptr (ChildSegs.cG bs) * gen ^ S.xsG.length) S.rG.2.2
    (outs.getD 8 ([], [])).1 (outs.getD 8 ([], [])).2
  o9 : (outs.getD 9 ([], [])).1 = S.H.retsH (S.vtB bs sqE (outs.take 9))
  o10 : (outs.getD 10 ([], [])).1 = [S.tkH 3, ptr (S.cSh bs) * gen ^ S.xsSh.length, S.sh.2.2.2,
    S.sh.2.1.2]
  o11 : (outs.getD 11 ([], [])).1 = [S.tkH 4, ptr (S.cK bs) * gen ^ S.xsKk.length]
  o12 : (outs.getD 12 ([], [])).1 = [S.rs.1]
  o13 : OsOut S.μs S.w (outs.getD 13 ([], [])).1 (outs.getD 13 ([], [])).2
  o14 : (outs.getD 14 ([], [])).1 = []
  hok : S.termOk (outs.take 14)
  pa : ∀ {i a : ℕ}, i < 18 → vsAllocVars.getD i 0 = a → σ (.n a) = ptr (bs.getD i 0)
  pr : ∀ {j k a : ℕ}, j < 15 → k < (vsRetVars.getD j []).length →
    (vsRetVars.getD j []).getD k 0 = a → σ (.n a) = (outs.getD j ([], [])).1.getD k 0
  p4 : σ (.n (val% «verify_sub» "g_squares")) = ptr sqE
  pi0 : σ (.n (val% «verify_sub» "pi_0")) = (digestHalves S.H.pi).1
  pi1 : σ (.n (val% «verify_sub» "pi_1")) = (digestHalves S.H.pi).2
  gmu : σ (.n (val% «verify_sub» "g_bus_mu")) = gen ^ S.d
  rets : ∀ {j : ℕ}, j < 15 → ∀ {rs : List ℕ}, vsRetVars.getD j [] = rs →
    (outs.getD j ([], [])).1.length = rs.length → (vsNs rs).map σ = (outs.getD j ([], [])).1

/-- Frame `j` matches callee `j`. -/
def VsFrameOk (σ : Val) (ks : List KidD) (outs : List (List E × Main.Layout)) (j : ℕ) : Prop :=
  (((vsCallSkL.map (vsResolve σ)).map (Main.mkCall σ)).getD j noCall).f = (kidAt ks [] outs j).f ∧
    (((vsCallSkL.map (vsResolve σ)).map (Main.mkCall σ)).getD j noCall).taken =
      (kidAt ks [] outs j).taken ∧
    ((kidAt ks [] outs j).taken = true →
      (((vsCallSkL.map (vsResolve σ)).map (Main.mkCall σ)).getD j noCall).args.map σ =
        (kidAt ks [] outs j).args ∧
      (((vsCallSkL.map (vsResolve σ)).map (Main.mkCall σ)).getD j noCall).rets.map σ =
        (outs.getD j ([], [])).1)

section
variable {bytecode : List K} {iv : Digest256} {c : Child} {S : ChildSegs bytecode iv c}
  {bs : List ℕ} {sqE : ℕ} {outs : List (List E × Main.Layout)} {σ : Val}

local notation "KS" => S.kids bs sqE S.tkH (S.honQ bs sqE S.tkH)

theorem vs_frame0 (C : VsCtx S bs sqE outs σ) : VsFrameOk σ KS outs 0 := by
  unfold VsFrameOk; rw [vs_kidsAt_getD]
  refine ⟨rfl, rfl, fun _ ↦ ⟨?_, C.rets (j := 0) (by norm_num) rfl (by simp only [C.O.o0, List.length_cons, List.length_nil])⟩⟩
  show [σ (.n (val% «verify_sub» "x@8"))] = [eOfNat S.rate]
  rw [C.V.rate]

theorem vs_frame1 (C : VsCtx S bs sqE outs σ) : VsFrameOk σ KS outs 1 := by
  unfold VsFrameOk; rw [vs_kidsAt_getD]
  refine ⟨rfl, rfl, fun _ ↦ ⟨?_, C.rets (j := 1) (by norm_num) rfl (by simp only [C.O.o1, List.length_cons, List.length_nil])⟩⟩
  show [σ (.n (val% «verify_sub» "x@1"))] = [eOfNat S.logMem]
  rw [C.V.logMem]

theorem vs_frame2 (C : VsCtx S bs sqE outs σ) : VsFrameOk σ KS outs 2 := by
  unfold VsFrameOk; rw [vs_kidsAt_getD]
  refine ⟨rfl, rfl, fun _ ↦ ⟨?_, C.rets (j := 2) (by norm_num) rfl (by simp only [C.O.o2, List.length_cons, List.length_nil])⟩⟩
  show [σ (.n (val% «verify_sub» "push_total@41")), σ (.n (val% «verify_sub» "g_squares"))] =
    [gen ^ S.pushT, ptr sqE]
  rw [C.V.push, C.p4]

/-- `certify_placement`. -/
theorem vs_frame3 (C : VsCtx S bs sqE outs σ) : VsFrameOk σ KS outs 3 := by
  obtain ⟨e10, e11, e134, e135, e291, hr3, -⟩ := C.o3
  unfold VsFrameOk; rw [vs_kidsAt_getD]
  refine ⟨rfl, rfl, fun _ ↦ ⟨?_, C.rets (j := 3) (by norm_num) rfl (by simp only [hr3, List.length_cons, List.length_nil])⟩⟩
  show [σ (.n (val% «verify_sub» "kappa_base")), σ (.n (val% «verify_sub» "g_squares"))] =
    [ptr (vb bs 4), ptr sqE]
  rw [C.pa (i := 4) (a := 61) (by norm_num) rfl, C.p4]; rfl

/-- `log2_ceil_in_the_exponent__L16_L34`. -/
theorem vs_frame4 (C : VsCtx S bs sqE outs σ) : VsFrameOk σ KS outs 4 := by
  obtain ⟨e10, e11, e134, e135, e291, hr3, -⟩ := C.o3
  unfold VsFrameOk; rw [vs_kidsAt_getD]
  refine ⟨rfl, rfl, fun _ ↦ ⟨?_, C.rets (j := 4) (by norm_num) rfl (by simp only [C.O.o4, List.length_cons, List.length_nil])⟩⟩
  show [σ (.n (val% «verify_sub» "g_total")), σ (.n (val% «verify_sub» "g_squares"))] =
    [gen ^ Tables.stackTotal S.kappas, ptr sqE]
  rw [C.pr (j := 3) (k := 0) (a := 203) (by norm_num) (by decide) rfl, hr3, C.p4]; rfl

/-- `squeeze_point_from`. -/
theorem vs_frame5 (C : VsCtx S bs sqE outs σ) : VsFrameOk σ KS outs 5 := by
  unfold VsFrameOk; rw [vs_kidsAt_getD]
  refine ⟨?_, rfl, fun _ ↦ ⟨?_, C.rets (j := 5) (by norm_num) rfl C.o5⟩⟩
  · show vsSqpNames.getD (logG (σ (.n (val% «verify_sub» "size_sel")))) 0 =
      squeezeNames.getD (S.μs - 20) 0
    rw [C.V.sizeSel, LeanVM.Guest.Memory.logG_gen_pow (by
      have := S.hmu30; show S.layout.stackLog - 20 < _; omega)]
    rfl
  · show [σ (.n (val% «verify_sub» "s40.i0:fs_ptr.s0#0")), σ (.n (val% «verify_sub» "nxt[0]@3")),
      σ (.n (val% «verify_sub» "ood_z"))] = [S.tkH 0, challengeOf S.oodSt, ptr (vb bs 6)]
    rw [C.V.tk0, C.V.oodCh, C.pa (i := 6) (a := 272) (by norm_num) rfl]; rfl

/-- `opening_message__L1_L1`. -/
theorem vs_frame6 (C : VsCtx S bs sqE outs σ) : VsFrameOk σ KS outs 6 := by
  unfold VsFrameOk; rw [vs_kidsAt_getD]
  refine ⟨rfl, rfl, fun _ ↦ ⟨?_, C.rets (j := 6) (by norm_num) rfl C.o6.1⟩⟩
  show [σ (.n (val% «verify_sub» "fs0@1")), σ (.n (val% «verify_sub» "word0~5")),
    σ (.n (val% «verify_sub» "ood_value"))] =
    [((outs.take 6).getD 5 ([], [])).1.getD 0 0, ptr (vb bs 1) * gen ^ 11, ptr (vb bs 7)]
  rw [C.pr (j := 5) (k := 0) (a := 273) (by norm_num) (by decide) rfl, C.V.oodPt,
    C.pa (i := 7) (a := 274) (by norm_num) rfl, vs_take_getD _ (show 5 < 6 by norm_num)]; rfl

/-- `bus_grind_check`. -/
theorem vs_frame7 (C : VsCtx S bs sqE outs σ) : VsFrameOk σ KS outs 7 := by
  unfold VsFrameOk; rw [vs_kidsAt_getD]
  refine ⟨?_, rfl, fun _ ↦ ⟨?_, C.rets (j := 7) (by norm_num) rfl (by simp only [C.o7, List.length_cons, List.length_nil])⟩⟩
  · show vsBgNames.getD (logG (σ (.n (val% «verify_sub» "bus_grind")))) 0 =
      busGrindNames.getD (S.d - 20) 0
    rw [C.V.busSel, LeanVM.Guest.Memory.logG_gen_pow (by have : S.d < 64 := S.hdepth; omega)]
    rfl
  · show [σ (.n (val% «verify_sub» "pow_word")), σ (.n (val% «verify_sub» "done~2"))] =
      [powCell (S.s2.nonceState S.busN), ptr sqE * gen ^ winTabAt]
    rw [C.pr (j := 6) (k := 1) (a := 278) (by norm_num) (by decide) rfl, C.o6.2.2.1,
      C.V.tabs 288 (by simp)]

/-- `verify_bus_gkr`. -/
theorem vs_frame8 (C : VsCtx S bs sqE outs σ) : VsFrameOk σ KS outs 8 := by
  obtain ⟨b9, hr8, -⟩ := C.o8
  unfold VsFrameOk; rw [vs_kidsAt_getD]
  refine ⟨rfl, rfl, fun _ ↦ ⟨?_, C.rets (j := 8) (by norm_num) rfl (by simp only [hr8, List.length_cons, List.length_nil])⟩⟩
  show [σ (.n (val% «verify_sub» "s53.i3:fs_ptr.s0#0")), σ (.n (val% «verify_sub» "cursor@1")),
    σ (.n (val% «verify_sub» "g_bus_mu")), σ (.n (val% «verify_sub» "zeta")),
    σ (.n (val% «verify_sub» "fs0@3~5")), σ (.n (val% «verify_sub» "stream"))] =
    [S.tkH 1, ptr (ChildSegs.cG bs), gen ^ S.d, ptr (vb bs 5), ptr sqE * gen ^ winTabAt,
      ptr (vb bs 1)]
  rw [C.V.tk1, C.pr (j := 6) (k := 3) (a := 280) (by norm_num) (by decide) rfl, C.o6.2.2.2, C.gmu,
    C.pa (i := 5) (a := 193) (by norm_num) rfl, C.V.tabs 340 (by simp),
    C.pa (i := 1) (a := 13) (by norm_num) rfl]; rfl

/-- `verify_tables`. -/
theorem vs_frame9 (hbl : bytecode.length = 2 ^ 23) (C : VsCtx S bs sqE outs σ) :
    VsFrameOk σ KS outs 9 := by
  obtain ⟨b9, hr8, hm8⟩ := C.o8
  obtain ⟨-, -, hpl, -⟩ := S.gkr_inv hbl
  unfold VsFrameOk; rw [vs_kidsAt_getD]
  refine ⟨rfl, rfl, fun _ ↦ ⟨?_, C.rets (j := 9) (by norm_num) rfl (by simp only [C.o9, Tables.VtHonest.retsH, List.length_cons, List.length_nil])⟩⟩
  have e341 : σ (.n (val% «verify_sub» "fs0@3")) = (ChildSegs.gkRes (outs.take 9)).1.getD 0 0 := by
    rw [C.pr (j := 8) (k := 0) (a := 341) (by norm_num) (by decide) rfl, ChildSegs.gkRes,
      vs_take_getD _ (show 8 < 9 by norm_num)]
  have e342 : σ (.n (val% «verify_sub» "cursor@2")) = ptr (S.cT bs) := by
    rw [C.pr (j := 8) (k := 1) (a := 342) (by norm_num) (by decide) rfl, hr8]
    show ptr (ChildSegs.cG bs) * gen ^ S.xsG.length = _
    rw [← vs_ptr_add]; rfl
  have e343 : σ (.n (val% «verify_sub» "gkr_leaves")) = ptr (S.leavesB (outs.take 9)) := by
    rw [C.pr (j := 8) (k := 2) (a := 343) (by norm_num) (by decide) rfl]
    have hex : ∃ b, (ChildSegs.gkRes (outs.take 9)).1.getD 2 0 = ptr b ∧
        (b, S.rG.2.2) ∈ (ChildSegs.gkRes (outs.take 9)).2 := by
      refine ⟨b9, ?_, ?_⟩
      · rw [ChildSegs.gkRes, vs_take_getD _ (show 8 < 9 by norm_num), hr8]; rfl
      · rw [ChildSegs.gkRes, vs_take_getD _ (show 8 < 9 by norm_num)]; exact hm8
    unfold ChildSegs.leavesB
    split
    · rename_i h
      rw [← (Classical.choose_spec h).1, ChildSegs.gkRes, vs_take_getD _ (show 8 < 9 by norm_num)]
    · exact absurd hex ‹_›
  have hμ : S.H.μ = S.d := hpl
  show [σ (.n (val% «verify_sub» "fs0@3")), σ (.n (val% «verify_sub» "cursor@2")),
    σ (.n (val% «verify_sub» "pi_0")), σ (.n (val% «verify_sub» "pi_1")),
    σ (.n (val% «verify_sub» "zeta")), σ (.n (val% «verify_sub» "g_bus_mu")),
    σ (.n (val% «verify_sub» "dims_g")), σ (.n (val% «verify_sub» "table_rows")),
    σ (.n (val% «verify_sub» "g_squares")), σ (.n (val% «verify_sub» "fp_w")),
    σ (.n (val% «verify_sub» "nxt[0]@19")), σ (.n (val% «verify_sub» "claim_pool")),
    σ (.n (val% «verify_sub» "chi")), σ (.n (val% «verify_sub» "idx_tab")),
    σ (.n (val% «verify_sub» "gkr_leaves")), σ (.n (val% «verify_sub» "fs0@4~7")),
    σ (.n (val% «verify_sub» "bc_point")), σ (.n (val% «verify_sub» "stream"))] =
    S.H.args (S.vtB bs sqE (outs.take 9))
  rw [e341, e342, C.pi0, C.pi1, C.pa (i := 5) (a := 193) (by norm_num) rfl, C.gmu,
    C.pa (i := 3) (a := 49) (by norm_num) rfl, C.pa (i := 2) (a := 14) (by norm_num) rfl, C.p4,
    C.pa (i := 8) (a := 290) (by norm_num) rfl, C.V.beta, C.pa (i := 0) (a := 6) (by norm_num) rfl,
    C.pa (i := 9) (a := 344) (by norm_num) rfl, C.pa (i := 10) (a := 345) (by norm_num) rfl, e343,
    C.V.tabs 382 (by simp), C.pa (i := 11) (a := 380) (by norm_num) rfl,
    C.pa (i := 1) (a := 13) (by norm_num) rfl, Tables.VtHonest.args, hμ]
  rfl

/-- `verify_shift`. -/
theorem vs_frame10 (C : VsCtx S bs sqE outs σ) : VsFrameOk σ KS outs 10 := by
  unfold VsFrameOk; rw [vs_kidsAt_getD]
  refine ⟨rfl, rfl, fun _ ↦ ⟨?_, C.rets (j := 10) (by norm_num) rfl (by simp only [C.o10, List.length_cons, List.length_nil])⟩⟩
  show [σ (.n (val% «verify_sub» "fs0@4")), σ (.n (val% «verify_sub» "cursor@3")),
    σ (.n (val% «verify_sub» "tau_keccak_g")), σ (.n (val% «verify_sub» "chi")),
    σ (.n (val% «verify_sub» "fs0@5~4")), σ (.n (val% «verify_sub» "rho")),
    σ (.n (val% «verify_sub» "word_weights")), σ (.n (val% «verify_sub» "fs0@5~7"))] =
    [(ChildSegs.vtRes (outs.take 10)).getD 0 0, ptr (S.cSh bs), gen ^ S.τ, ptr (vb bs 9),
      ptr (S.cL bs), ptr (vb bs 14), ptr (vb bs 15), ptr sqE * gen ^ winTabAt]
  rw [C.pr (j := 9) (k := 0) (a := 383) (by norm_num) (by decide) rfl, ChildSegs.vtRes,
    vs_take_getD _ (show 9 < 10 by norm_num), C.pr (j := 9) (k := 1) (a := 384) (by norm_num)
      (by decide) rfl, C.O.o9.1, C.V.tau, C.pa (i := 9) (a := 344) (by norm_num) rfl, C.V.shWords,
    C.pa (i := 14) (a := 392) (by norm_num) rfl, C.pa (i := 15) (a := 393) (by norm_num) rfl,
    C.V.tabs 397 (by simp)]; rfl

/-- `verify_keccak`. -/
theorem vs_frame11 (C : VsCtx S bs sqE outs σ) : VsFrameOk σ KS outs 11 := by
  unfold VsFrameOk; rw [vs_kidsAt_getD]
  refine ⟨rfl, rfl, fun _ ↦ ⟨?_, C.rets (j := 11) (by norm_num) rfl (by simp only [C.o11, List.length_cons, List.length_nil])⟩⟩
  show [σ (.n (val% «verify_sub» "fs0@5")), σ (.n (val% «verify_sub» "cursor@3")),
    σ (.n (val% «verify_sub» "tau_keccak_g")), σ (.n (val% «verify_sub» "rho")),
    σ (.n (val% «verify_sub» "word_weights")), σ (.n (val% «verify_sub» "in_value")),
    σ (.n (val% «verify_sub» "out_value")), σ (.n (val% «verify_sub» "z_vals")),
    σ (.n (val% «verify_sub» "slices")), σ (.n (val% «verify_sub» "fs0@6~3")),
    σ (.n (val% «verify_sub» "stream"))] =
    [(ChildSegs.shRes (outs.take 11)).getD 0 0, ptr (S.cK bs), gen ^ S.τ, ptr (vb bs 14),
      ptr (vb bs 15), S.sh.2.2.2, S.sh.2.1.2, ptr (vb bs 12), ptr (vb bs 13),
      ptr (sqE + winTabAt), ptr (vb bs 1)]
  rw [C.pr (j := 10) (k := 0) (a := 398) (by norm_num) (by decide) rfl, ChildSegs.shRes,
    vs_take_getD _ (show 10 < 11 by norm_num),
    C.pr (j := 10) (k := 1) (a := 399) (by norm_num) (by decide) rfl,
    C.pr (j := 10) (k := 2) (a := 400) (by norm_num) (by decide) rfl,
    C.pr (j := 10) (k := 3) (a := 401) (by norm_num) (by decide) rfl, C.o10, C.V.tau,
    C.pa (i := 14) (a := 392) (by norm_num) rfl, C.pa (i := 15) (a := 393) (by norm_num) rfl,
    C.pa (i := 12) (a := 390) (by norm_num) rfl, C.pa (i := 13) (a := 391) (by norm_num) rfl,
    C.V.tabs 403 (by simp), C.pa (i := 1) (a := 13) (by norm_num) rfl, vs_ptr_add sqE winTabAt,
    show S.cK bs = S.cSh bs + S.xsSh.length from rfl, vs_ptr_add (S.cSh bs)]
  rfl

/-- `ring_switch_target`. -/
theorem vs_frame12 (C : VsCtx S bs sqE outs σ) : VsFrameOk σ KS outs 12 := by
  unfold VsFrameOk; rw [vs_kidsAt_getD]
  refine ⟨rfl, rfl, fun _ ↦ ⟨?_, C.rets (j := 12) (by norm_num) rfl (by simp only [C.o12, List.length_cons, List.length_nil])⟩⟩
  show [σ (.n (val% «verify_sub» "slices")), σ (.n (val% «verify_sub» "map_challenges"))] =
    [ptr (vb bs 13), ptr (vb bs 16)]
  rw [C.pa (i := 13) (a := 391) (by norm_num) rfl, C.pa (i := 16) (a := 527) (by norm_num) rfl]; rfl

/-- `open_stacked`'s arm of the stack log. -/
theorem vs_frame13 (C : VsCtx S bs sqE outs σ) : VsFrameOk σ KS outs 13 := by
  obtain ⟨b13, b13', hr13, -⟩ := C.o13
  obtain ⟨e10, e11, e134, e135, e291, hr3, -⟩ := C.o3
  unfold VsFrameOk; rw [vs_kidsAt_getD]
  refine ⟨?_, rfl, fun _ ↦ ⟨?_, C.rets (j := 13) (by norm_num) rfl (by simp only [hr13, List.length_cons, List.length_nil])⟩⟩
  · show vsOpenNames.getD (logG (σ (.n (val% «verify_sub» "size_sel")))) 0 = Whir.openName S.μs
    have := S.hmu30
    have hlen : vsOpenNames.length = 11 := by rw [vsOpenNames_eq]; simp [Whir.openNames]
    rw [C.V.sizeSel, LeanVM.Guest.Memory.logG_gen_pow (by show S.layout.stackLog - 20 < _; omega),
      List.getD_eq_getElem _ _ (by rw [hlen]; show S.layout.stackLog - 20 < 11; omega)]
    show _ = openStackedName (S.μs - Whir.minOpenLog)
    simp only [vsOpenNames_eq, Whir.openNames, List.getElem_map, List.getElem_range]
  · show [σ (.n (val% «verify_sub» "rate_sel")), σ (.n (val% «verify_sub» "s82.i0:fs_ptr.s0#0")),
      σ (.n (val% «verify_sub» "target@137")), σ (.n (val% «verify_sub» "x@9")),
      σ (.n (val% «verify_sub» "x@10")), σ (.n (val% «verify_sub» "g_total")),
      σ (.n (val% «verify_sub» "sumcheck_target~2")), σ (.n (val% «verify_sub» "sumcheck_target~4")),
      σ (.n (val% «verify_sub» "g_squares"))] =
      [Whir.rateSel S.rate, S.tkH 5, S.target, (digestHalves S.root).1, (digestHalves S.root).2,
        gen ^ Tables.stackTotal S.kappas, ptr (S.cW bs), ptr sqE * gen ^ winTabAt, ptr sqE]
    rw [C.V.rateSel, C.V.tk5, C.V.target, C.V.x0, C.V.x1,
      C.pr (j := 3) (k := 0) (a := 203) (by norm_num) (by decide) rfl, hr3, C.V.cW,
      C.V.tabs 1539 (by simp), C.p4, ← S.hroot, digestScalars_digestOfScalars]
    rfl

/-- `check_opening_terminal`. -/
theorem vs_frame14 (C : VsCtx S bs sqE outs σ) : VsFrameOk σ KS outs 14 := by
  obtain ⟨e10, e11, e134, e135, e291, hr3, hL3⟩ := C.o3
  obtain ⟨b13, b13', hr13, hL13⟩ := C.o13
  have r9 : ∀ k < 6, σ (.n ((val% «verify_sub» "fs0@4") + k)) =
      (S.H.retsH (S.vtB bs sqE (outs.take 9))).getD k 0 := fun k hk ↦ by
    rw [C.pr (j := 9) (k := k) (a := 383 + k) (by norm_num) (by simp [vsRetVars]; omega)
      (by interval_cases k <;> rfl), C.o9]
  have r13 : ∀ k < 5, σ (.n ((val% «verify_sub» "sumcheck_target") + k)) =
      [S.w.target, ptr b13, ptr b13', S.w.inner, S.w.residual].getD k 0 := fun k hk ↦ by
    rw [C.pr (j := 13) (k := k) (a := 1540 + k) (by norm_num) (by simp [vsRetVars]; omega)
      (by interval_cases k <;> rfl), hr13]
  unfold VsFrameOk; rw [vs_kidsAt_getD]
  refine ⟨rfl, (@decide_eq_true _ (Classical.propDecidable _) C.hok).symm, fun _ ↦ ⟨?_,
    C.rets (j := 14) (rs := []) (by norm_num) rfl (by simp only [C.o14, List.length_nil])⟩⟩
  show [σ (.n (val% «verify_sub» "g_squares")), σ (.n (val% «verify_sub» "zeta")),
    σ (.n (val% «verify_sub» "chi")), σ (.n (val% «verify_sub» "rm")),
    σ (.n (val% «verify_sub» "g_bus_mu")), σ (.n (val% «verify_sub» "g_zc_n")),
    σ (.n (val% «verify_sub» "g_log_mem")), σ (.n (val% «verify_sub» "tau_keccak_g")),
    σ (.n (val% «verify_sub» "kappa_base")), σ (.n (val% «verify_sub» "nxt[0]@36")),
    σ (.n (val% «verify_sub» "col_offsets")), σ (.n (val% «verify_sub» "z_vals")),
    σ (.n (val% «verify_sub» "c_table")), σ (.n (val% «verify_sub» "point")),
    σ (.n (val% «verify_sub» "point1")), σ (.n (val% «verify_sub» "inner_total")),
    σ (.n (val% «verify_sub» "yr_at_tail")), σ (.n (val% «verify_sub» "sumcheck_target")),
    σ (.n (val% «verify_sub» "ood_z")), σ (.n (val% «verify_sub» "gmv"))] =
    termArgs (ChildSegs.termB bs sqE (outs.take 14)) S.H.rm (gen ^ S.d) (gen ^ S.nT)
      (gen ^ S.logMem) (gen ^ S.τ) S.lam S.w.inner S.w.residual S.w.target
      (gen ^ max 16 (log2Ceil (Tables.stackTotal S.kappas)))
  rw [C.p4, C.pa (i := 5) (a := 193) (by norm_num) rfl, C.pa (i := 9) (a := 344) (by norm_num) rfl,
    r9 4 (by norm_num), C.gmu, r9 2 (by norm_num),
    C.pr (j := 1) (k := 0) (a := 50) (by norm_num) (by decide) rfl, C.O.o1, C.V.tau,
    C.pa (i := 4) (a := 61) (by norm_num) rfl, C.V.lam,
    C.pr (j := 3) (k := 1) (a := 204) (by norm_num) (by decide) rfl, hr3,
    C.pa (i := 12) (a := 390) (by norm_num) rfl, C.pa (i := 17) (a := 528) (by norm_num) rfl,
    r13 1 (by norm_num), r13 2 (by norm_num), r13 3 (by norm_num), r13 4 (by norm_num),
    r13 0 (by norm_num), C.pa (i := 6) (a := 272) (by norm_num) rfl,
    C.pr (j := 4) (k := 0) (a := 205) (by norm_num) (by decide) rfl, C.O.o4]
  simp only [termArgs, ChildSegs.termB, ChildSegs.termBs, ChildSegs.cpRes, ChildSegs.osRes,
    vs_take_getD _ (show 3 < 14 by norm_num), vs_take_getD _ (show 13 < 14 by norm_num), hL3, hL13,
    Tables.cpOwn, Tables.VtHonest.retsH, List.getD_cons_succ, List.getD_cons_zero]
  rfl

end

/-- **The frames' context on an honest child**: the callees' results satisfying their `Out`s and
the honest valuation. -/
theorem vs_ctx {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) {iv : Digest256}
    {c : Child} (S : ChildSegs bytecode iv c) (b sqE outE : ℕ) {Lin : Main.Layout}
    (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) {outs : List (List E × Main.Layout)} (hlen : outs.length = 15)
    (ho : OutsOk (kidsAt (S.kids (bases b (vsSizes)) sqE S.tkH (S.honQ (bases b (vsSizes)) sqE S.tkH))
      [] outs) outs)
    {rd : Reader} (hB : Main.MemL rd (bufL b (vsSizes) S.ownW)) (hL : Main.MemL rd Lin) :
    VsCtx S (bases b (vsSizes)) sqE outs
      (vsσ rd (vsW S.kw (bases b (vsSizes)) outs) (vsArgs iv c sqE outE)) := by
  have O := vs_outs S (bases b (vsSizes)) sqE S.tkH (S.honQ (bases b (vsSizes)) sqE S.tkH) outs hlen
    (fun pv ↦ S.honQ_vt hbl _ sqE S.tkH pv) ho
  have hk : ∀ m < 15, (kidAt (S.kids (bases b (vsSizes)) sqE S.tkH (S.honQ (bases b (vsSizes)) sqE S.tkH))
      [] outs m).taken = true →
      (kidAt (S.kids (bases b (vsSizes)) sqE S.tkH (S.honQ (bases b (vsSizes)) sqE S.tkH)) [] outs m).Out
        (outs.getD m ([], [])).1 (outs.getD m ([], [])).2 :=
    fun m hm ht ↦ outsOk_at ho m (by rw [S.kids_length]; omega) (by omega) ht
  have o3 : Tables.cpOut S.logMem S.hs (outs.getD 3 ([], [])).1 (outs.getD 3 ([], [])).2 := by
    have := hk 3 (by norm_num) rfl; rwa [vs_kidsAt_getD] at this
  have o12 : (outs.getD 12 ([], [])).1 = [S.rs.1] := by
    have := hk 12 (by norm_num) rfl; rwa [vs_kidsAt_getD] at this
  have o13 : OsOut S.μs S.w (outs.getD 13 ([], [])).1 (outs.getD 13 ([], [])).2 := by
    have := hk 13 (by norm_num) rfl; rwa [vs_kidsAt_getD] at this
  have hok : S.termOk (outs.take 14) := by
    refine ⟨?_, ?_⟩
    · show Tables.cpOut _ _ ((outs.take 14).getD 3 ([], [])).1 ((outs.take 14).getD 3 ([], [])).2
      rw [vs_take_getD _ (show 3 < 14 by norm_num)]; exact o3
    · show OsOut _ _ ((outs.take 14).getD 13 ([], [])).1 ((outs.take 14).getD 13 ([], [])).2
      rw [vs_take_getD _ (show 13 < 14 by norm_num)]; exact o13
  have hl : (vsArgs iv c sqE outE).length = 6 := rfl
  refine ⟨vs_honVals hbl S b sqE outE hexp O o12 hB hL, O, o3,
    by have := hk 5 (by norm_num) rfl; rwa [vs_kidsAt_getD] at this,
    by have := hk 6 (by norm_num) rfl; rwa [vs_kidsAt_getD] at this,
    by have := hk 7 (by norm_num) rfl; rw [vs_kidsAt_getD] at this; exact this.1,
    by have := hk 8 (by norm_num) rfl; rwa [vs_kidsAt_getD] at this,
    by have := hk 9 (by norm_num) rfl; rw [vs_kidsAt_getD] at this; exact this.1,
    by have := hk 10 (by norm_num) rfl; rw [vs_kidsAt_getD] at this; exact this.1,
    by have := hk 11 (by norm_num) rfl; rw [vs_kidsAt_getD] at this; exact this.1,
    o12, o13,
    by
      have := hk 14 (by norm_num) (by
        rw [vs_kidsAt_getD]; exact @decide_eq_true _ (Classical.propDecidable _) hok)
      rw [vs_kidsAt_getD] at this; exact this.1,
    hok, fun hi ha ↦ ?_, fun hj hk' ha ↦ ?_, vsC_param hl (by norm_num), vsC_param hl (by norm_num),
    vsC_param hl (by norm_num), ?_, fun {j} hj {rs} hrs hlen' ↦ vs_rets hl _ _ outs hj hrs hlen'⟩
  · rw [vs_w hl (by rw [← ha]; exact vs_allocVars_w _ (vsAllocVars_idx _ hi).1), ← ha]
    exact vsW_alloc _ _ _ hi
  · rw [vs_w hl (by rw [← ha]; exact vsRetVars_w _ hj _ hk'), ← ha]; exact vsW_ret _ _ _ hj hk'
  · have h := vsW_ret S.kw (bases b (vsSizes)) outs (j := 2) (k := 0) (by norm_num) (by decide)
    rw [show (vsRetVars.getD 2 []).getD 0 0 = 192 from rfl, O.o2] at h
    rw [vs_w hl (by decide), h, S.d_eq hbl]
    simp

/-- **The frames match the callees** on an honest child. -/
theorem vs_callsMatch {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) {iv : Digest256}
    {c : Child} (S : ChildSegs bytecode iv c) {sqE outE : ℕ} {Lin : Main.Layout}
    (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) : VsCallsMatch S sqE outE Lin := by
  intro b outs hlen ho rd hB hL
  have C := vs_ctx hbl S b sqE outE hexp hlen ho hB hL
  rw [vs_calls]
  refine callsMatch_kidsAt _ _ _ _ rfl (by rw [S.kids_length, hlen]) fun j hj ↦ ?_
  have hj15 : j < 15 := by rw [List.length_map, List.length_map] at hj; exact hj
  interval_cases j
  · exact vs_frame0 C
  · exact vs_frame1 C
  · exact vs_frame2 C
  · exact vs_frame3 C
  · exact vs_frame4 C
  · exact vs_frame5 C
  · exact vs_frame6 C
  · exact vs_frame7 C
  · exact vs_frame8 C
  · exact vs_frame9 hbl C
  · exact vs_frame10 C
  · exact vs_frame11 C
  · exact vs_frame12 C
  · exact vs_frame13 C
  · exact vs_frame14 C

end
end LeanVM.Guest.B1.VerifySub
