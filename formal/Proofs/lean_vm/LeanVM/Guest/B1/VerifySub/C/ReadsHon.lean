/-
  LeanVM.Guest.B1.VerifySub.C.ReadsHon

  On an honest child, `verify_sub`'s loads on the oracle `vsWo 0` read its own buffers, the states and the
  cursor its callees return, the caller's deferred claim and the exponent tables.
-/

module

public import LeanVM.Guest.B1.VerifySub.CSig
public import LeanVM.Guest.B1.VerifySub.CLoads
public import LeanVM.Guest.B1.VerifySub.H.Defs
import LeanVM.Guest.B1.VerifySub.H.Facts
import LeanVM.Guest.B1.VerifySub.H.Runs
import LeanVM.Guest.B1.VerifySub.Ctab
import LeanVM.Guest.B1.VerifySub.Mid
import Mathlib.Data.List.GetD
import LeanVM.Guest.LitRef
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sub»

/-!
# The loads' regions, honestly

`vs_readsInHon`: `VsReadsIn` on the oracle `vsWo 0` with the own buffers `S.ownW`: the buffers' pointers
read their contents, `squeeze_point_from`'s and `verify_keccak`'s states their returned runs, the tables'
evaluations the stream buffer, `args[5]` the caller's 24 words, the push blocks' squares the exponent tables.
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_sub"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-- An entered callee's returned words are in the callees' region, by position. -/
theorem outRegion_at {x : ℕ} : ∀ {ks : List KidD} {prev outs : List (List E × Main.Layout)} (m : ℕ),
    m < ks.length → m < outs.length → (kidAt ks prev outs m).taken = true →
    RegionL (outs.getD m ([], [])).2 x → outRegion (kidsAt ks prev outs) outs x
  | [], _, _, m, hm, _, _, _ => absurd hm (by simp)
  | _ :: _, _, [], m, _, hm, _, _ => absurd hm (by simp)
  | k :: ks, prev, o :: os, m, hm, ho, ht, hx => by
    simp only [kidsAt, outRegion]
    rcases m with _ | m
    · rw [kidAt_zero] at ht
      exact Or.inl ⟨ht, by simpa using hx⟩
    · rw [kidAt_succ] at ht
      exact Or.inr (outRegion_at m (by simp at hm; omega) (by simp at ho; omega) ht (by simpa using hx))

/-- A word of a layout's entry is in its region. -/
theorem regionL_of_memV {L : Main.Layout} {q : ℕ} {ws : List E} (h : (q, ws) ∈ L) {k : ℕ} (hk : k < ws.length) :
    RegionL L (q + k) :=
  ⟨(q, ws), h, by simp, by simpa using hk⟩

/-- An own buffer's words at its base. -/
theorem vs_own_memV {b : ℕ} {own : List (List E)} (hl : own.length = 17) {i : ℕ} (hi : i < 17) :
    ((bases b vsSizes).getD i 0, own.getD i []) ∈ bufL b vsSizes own := by
  have hb : (bases b vsSizes).length = 17 := length_bases
  rw [bufL, List.mem_iff_getElem]
  refine ⟨i, by simp [hb, hl, hi], ?_⟩
  rw [List.getElem_zip, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]

namespace ChildSegs
variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- The own buffers' words' lengths the loads need. -/
theorem ownW_lengths (hbl : bytecode.length = 2 ^ 23) :
    lit% Tables.nClaims ≤ (S.ownW.getD 0 []).length ∧ 6 ≤ (S.ownW.getD 2 []).length ∧ 7 ≤ (S.ownW.getD 3 []).length ∧
      8 ≤ (S.ownW.getD 4 []).length ∧ 19 ≤ (S.ownW.getD 5 []).length ∧ 4 ≤ (S.ownW.getD 7 []).length ∧
      30 ≤ (S.ownW.getD 8 []).length ∧ 34 ≤ (S.ownW.getD 10 []).length ∧ 16 ≤ (S.ownW.getD 15 []).length ∧
      64 ≤ (S.ownW.getD 16 []).length := by
  have O := S.vsOwnShape hbl
  have F := S.vsSigFacts hbl
  have H := S.vsRunFacts hbl
  have hr : S.rchs.length = 16 := S.rchs_length
  refine ⟨O.pool.ge, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr.ge, ?_⟩
  · show 6 ≤ (S.rowsN.map eOfNat).length; simp [S.hrowsL]
  · show 7 ≤ (vsDimsW S.logMem S.hs).length; simp [vsDimsW, S.hs_length]
  · show 8 ≤ (vsKbW S.logMem S.hs).length; simp [vsKbW, S.hs_length]
  · show 19 ≤ S.rG.2.1.length; rw [F.hzl]; have := H.hd.1; omega
  · show 4 ≤ S.wb.1.length; rw [S.wb_length]; rfl
  · show 30 ≤ (vsTreeW S.wb.1).length; rw [vsTreeW_length S.wb_length]; decide
  · show 34 ≤ Tables.vtIdxcW.length; simp [Tables.vtIdxcW]
  · show 64 ≤ (ringCoefficients (S.rchs.take ringMapWidth) (S.rchs.drop ringMapWidth)).length
    rw [ringCoefficients_eq (by simp [hr, ringMapWidth])]
    simp [List.length_flatMap, hr, ringMapWidth]

/-- The stream buffer's honest words: the tables' evaluations' words lie in it. -/
theorem streamW_len (hbl : bytecode.length = 2 ^ 23) :
    11 + S.xsG.length + S.xsT.length ≤ (S.ownW.getD 1 []).length := by
  have F := S.vsSigFacts hbl
  have h := S.streamW_length
  have := F.hxsO; have := F.hxsB
  show _ ≤ (vsStreamW (Coverage.childStream bytecode iv c)).length
  omega

end ChildSegs

/-- **The honest loads' regions**: on an honest child, its own buffers at `b`, the callees' results `outs` at
any slots `Q`, the caller's words `Lin` holding the exponent tables and, at `args[5]`, 24 words, and
`verify_tables`' evaluations' cursor `cE`, every load of the body reads the caller's words, the frame's
(`L0`, then the own buffers) or a callee's returned words. -/
theorem vs_readsInHon {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) {iv : Digest256} {c : Child}
    (S : ChildSegs bytecode iv c) {b sqE : ℕ} {ra : ℕ × ℕ × ℕ} {Q : VsKidSlots} {outs : List (List E × Main.Layout)}
    (ho : OutsOk (kidsAt (S.kids (bases b vsSizes) sqE ra Q) [] outs) outs) (hlen : outs.length = 14)
    {Lin L0 : Main.Layout} (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) {args : List E} (hl : args.length = 6)
    (ha4 : args.getD 4 0 = ptr sqE) (hout : ∃ x ws, args.getD 5 0 = ptr x ∧ (x, ws) ∈ Lin ∧ 24 ≤ ws.length)
    (hvt5 : (outs.getD 7 ([], [])).1.getD 5 0 = ptr (ChildSegs.cE S (bases b vsSizes))) :
    VsReadsIn (vsWo 0 (bases b vsSizes) ra outs) args (S.hs.map Hints.count)
      (fun i ↦ RegionL Lin i ∨ RegionL (L0 ++ bufL b vsSizes S.ownW) i ∨
        outRegion (kidsAt (S.kids (bases b vsSizes) sqE ra Q) [] outs) outs i) := by
  set bs := bases b vsSizes with hbs
  have F := S.vsSigFacts hbl
  have hol : S.ownW.length = 17 := rfl
  -- the own buffers
  have own : ∀ i < 17, ∀ k < (S.ownW.getD i []).length,
      RegionL (L0 ++ bufL b vsSizes S.ownW) (bs.getD i 0 + k) := fun i hi k hk ↦
    regionL_of_memV (List.mem_append_right _ (vs_own_memV hol hi)) hk
  have al : ∀ {i n m : ℕ}, i < 17 → vsAllocVars.getD i 0 = n → m ≤ (S.ownW.getD i []).length →
      ∃ x, vsWo 0 bs ra outs n = ptr x ∧ ∀ k < m, RegionL (L0 ++ bufL b vsSizes S.ownW) (x + k) :=
    fun hi hn hm ↦ ⟨_, vsWo_alloc _ _ _ _ hi hn, fun k hk ↦ own _ hi k (by omega)⟩
  have wr : ∀ {j k n : ℕ}, j < 14 → k < (vsRetVarsV.getD j []).length → (vsRetVarsV.getD j []).getD k 0 = n →
      vsWo 0 bs ra outs n = (outs.getD j ([], [])).1.getD k 0 :=
    fun hj hk hn ↦ vsWo_ret (rd := fun _ ↦ none) hl _ _ _ _ hj hk hn
  have ek : ∀ j, kidAt (S.kids bs sqE ra Q) [] outs j = (S.kids bs sqE ra Q).getD j noKid (outs.take j) :=
    fun j ↦ vs_kidAt_take _ _ _
  have hO : ∀ j < 14, (kidAt (S.kids bs sqE ra Q) [] outs j).taken = true →
      (kidAt (S.kids bs sqE ra Q) [] outs j).Out (outs.getD j ([], [])).1 (outs.getD j ([], [])).2 :=
    fun j hj ht ↦ vs_outAt S ho hlen hj ht
  have oR : ∀ j < 14, (kidAt (S.kids bs sqE ra Q) [] outs j).taken = true → ∀ {x}, RegionL (outs.getD j ([], [])).2 x →
      outRegion (kidsAt (S.kids bs sqE ra Q) [] outs) outs x :=
    fun j hj ht _ hx ↦ outRegion_at j (by rw [S.kids_length]; exact hj) (by omega) ht hx
  obtain ⟨l0, l2, l3, l4, l5, l7, l8, l10, l15, l16⟩ := S.ownW_lengths hbl
  have lS := S.streamW_len hbl
  have ob : ∀ {i n m : ℕ}, i < 17 → vsAllocVars.getD i 0 = n → m ≤ (S.ownW.getD i []).length →
      ∃ x, vsWo 0 bs ra outs n = ptr x ∧ ∀ k < m, RegionL Lin (x + k) ∨
        RegionL (L0 ++ bufL b vsSizes S.ownW) (x + k) ∨
        outRegion (kidsAt (S.kids (bases b vsSizes) sqE ra Q) [] outs) outs (x + k) := fun hi hn hm ↦ by
    obtain ⟨x, hx, hR⟩ := al hi hn hm
    exact ⟨x, hx, fun k hk ↦ Or.inr (Or.inl (hR k hk))⟩
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    simp only [vsReadPtrs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ob (i := 1) (n := v% "stream") (m := 11) (by norm_num) rfl (by omega)
    · exact ob (i := 2) (n := v% "table_rows") (m := 6) (by norm_num) rfl l2
    · exact ob (i := 3) (n := v% "dims_g") (m := 7) (by norm_num) rfl l3
    · exact ob (i := 4) (n := v% "kappa_base") (m := 8) (by norm_num) rfl l4
    · exact ob (i := 7) (n := v% "bc_point") (m := 4) (by norm_num) rfl l7
    · exact ob (i := 8) (n := v% "fp_tree") (m := 30) (by norm_num) rfl l8
    · -- the state `squeeze_point_from` returns
      have h5 : RunOut S.spfFs.state [] [] (outs.getD 5 ([], [])).1 (outs.getD 5 ([], [])).2 := by
        have h := hO 5 (by norm_num) (by rw [ek]; rfl); rw [ek] at h; exact h
      obtain ⟨q, hq, hL⟩ := h5
      refine ⟨q, by rw [wr (j := 5) (k := 0) (n := v% "fs0@1") (by norm_num) (by decide) rfl, hq]; rfl, fun k hk ↦ ?_⟩
      refine Or.inr (Or.inr (oR 5 (by norm_num) (by rw [ek]; rfl) ?_))
      rw [hL]
      exact regionL_of_memV (List.mem_singleton_self _) (by simp [cellsList]; omega)
    · exact ob (i := 10) (n := v% "idx_tab") (m := 34) (by norm_num) rfl l10
    · -- the state `verify_keccak` returns
      have h10 : StOut S.s6.perm [] [ptr (ChildSegs.cK S bs) * gen ^ S.xsKk.length, S.s6.squeeze.1]
          (outs.getD 10 ([], [])).1 (outs.getD 10 ([], [])).2 := by
        have h := hO 10 (by norm_num) (by rw [ek]; rfl); rw [ek] at h; exact h
      obtain ⟨q, S', -, hq, hL⟩ := h10
      refine ⟨q, by rw [wr (j := 10) (k := 0) (n := v% "sp") (by norm_num) (by decide) rfl, hq]; rfl, fun k hk ↦ ?_⟩
      exact Or.inr (Or.inr (oR 10 (by norm_num) (by rw [ek]; rfl)
        (regionL_of_memV hL (by simp [cellsList]; omega))))
    · exact ob (i := 15) (n := v% "map_challenges") (m := 16) (by norm_num) rfl l15
    · exact ob (i := 16) (n := v% "c_table") (m := 64) (by norm_num) rfl l16
    · exact ob (i := 0) (n := 6) (m := lit% Tables.nClaims) (by norm_num) rfl l0
    · -- the tables' evaluations, in the stream
      refine ⟨ChildSegs.cE S bs, by rw [wr (j := 7) (k := 5) (n := v% "col_eval_words") (by norm_num) (by decide) rfl,
          hvt5],
        fun k hk ↦ Or.inr (Or.inl ?_)⟩
      have hevals : lit% Tables.nColEvals ≤ Tables.nColEvals := by decide
      have := F.hxsT
      have e : ChildSegs.cE S bs + k = bs.getD 1 0 + (11 + S.xsG.length + S.xsT.length - Tables.nColEvals + k) := by
        unfold ChildSegs.cE ChildSegs.cT ChildSegs.cG vb
        generalize Tables.nColEvals = N at *
        omega
      rw [e]
      generalize Tables.nColEvals = N at *
      exact own 1 (by norm_num) _ (by omega)
    · exact ob (i := 5) (n := v% "zeta") (m := 19) (by norm_num) rfl l5
  · obtain ⟨x, ws, hx, hm, hw⟩ := hout
    exact ⟨x, hx, fun k hk ↦ Or.inl (regionL_of_memV hm (by omega))⟩
  · intro bk hbk
    have hm : (sqE, expTabAllWords) ∈ Lin := hexp _ List.mem_cons_self
    have hsrc := blockKappaSrc_lt bk hbk
    have hk := pushKappa_lt (logMem := S.logMem) (hs := S.hs)
      (fun x hx ↦ by have := F.hs31 x hx; omega) (by have := S.h30; omega) (b := bk) hbk
    have h120 : vsWo 0 bs ra outs v% "g_log_mem" = gen ^ S.logMem := by
      have h1 : Returns [gen ^ S.logMem] (outs.getD 1 ([], [])).1 (outs.getD 1 ([], [])).2 := by
        have h := hO 1 (by norm_num) (by rw [ek]; rfl); rw [ek] at h; exact h
      rw [wr (j := 1) (k := 0) (n := v% "g_log_mem") (by norm_num) (by decide) rfl, h1.1]; rfl
    refine ⟨sqE + pushKappa S.logMem S.hs bk, ?_, Or.inl (regionL_of_memV hm ?_)⟩
    · rw [ha4, h120, S.kb_pow F hsrc, ← ptr_add, Main.addr_ofK, pushKappa, Nat.add_assoc]
    · have : 34 ≤ expTabAllWords.length := by rw [length_expTabAllWords]; decide
      omega

end
end LeanVM.Guest.B1.VerifySub
