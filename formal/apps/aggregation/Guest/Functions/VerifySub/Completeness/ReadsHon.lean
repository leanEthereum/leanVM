/-
  Guest.Functions.VerifySub.Completeness.ReadsHon

  On an honest child, `verify_sub`'s loads on the oracle `vsWo S.kw` read its own buffers, the states and the
  cursor its callees return, the caller's deferred claim and the exponent tables.
-/

module

public import Guest.Functions.VerifySub.CSig
public import Guest.Functions.VerifySub.CLoads
public import Guest.Functions.VerifySub.Honest.Defs
import Guest.Functions.VerifySub.Honest.Facts
import Guest.Functions.VerifySub.Completeness.SlotsHon
import Guest.Functions.VerifySub.Completeness.OblHon
import Guest.Functions.VerifySub.Honest.Runs
import Guest.Functions.VerifySub.Ctab
import Guest.Functions.VerifySub.Mid
import Mathlib.Data.List.GetD

/-!
# The loads' regions, honestly

`vs_readsInHon`: `VsReadsIn` on the oracle `vsWo S.kw` with the own buffers `S.ownW`: the buffers' pointers
read their contents, `opening_message`'s and `verify_keccak`'s states their returned runs, the ring map's nonce
and the tables' evaluations the stream buffer, `args[5]` the caller's 24 words, the window tables and the push
blocks' squares the exponent tables.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory
open LeanVM.Guest.Functions.Main (MemL RegionL)
open Common.Transcript
open Common Common.Parameters Pcs.Verifier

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

namespace ChildSegs
variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- The own buffers' words' lengths the loads need. -/
theorem ownW_lengths (hbl : bytecode.length = 2 ^ 23) :
    195 ≤ (S.ownW.getD 0 []).length ∧ 6 ≤ (S.ownW.getD 2 []).length ∧ 7 ≤ (S.ownW.getD 3 []).length ∧
      8 ≤ (S.ownW.getD 4 []).length ∧ 19 ≤ (S.ownW.getD 5 []).length ∧ 1 ≤ (S.ownW.getD 7 []).length ∧
      16 ≤ (S.ownW.getD 8 []).length ∧ 34 ≤ (S.ownW.getD 10 []).length ∧ 4 ≤ (S.ownW.getD 11 []).length ∧
      16 ≤ (S.ownW.getD 16 []).length ∧ 64 ≤ (S.ownW.getD 17 []).length := by
  have O := S.vsOwnShape hbl
  have F := S.vsSigFacts hbl
  have H := S.vsRunFacts hbl
  have hr : S.rchs.length = 16 := S.rchs_length
  refine ⟨O.pool.ge, ?_, ?_, ?_, ?_, le_refl _, ?_, ?_, O.slots.ge, hr.ge, ?_⟩
  · show 6 ≤ (S.rowsN.map eOfNat).length; simp [S.hrowsL]
  · show 7 ≤ (vsDimsW S.logMem S.hs).length; simp [vsDimsW, S.hs_length]
  · show 8 ≤ (vsKbW S.logMem S.hs).length; simp [vsKbW, S.hs_length]
  · show 19 ≤ S.rG.2.1.length; rw [F.hzl]; have := H.hd.1; omega
  · show 16 ≤ S.wb.1.length; rw [S.wb_length hbl]
  · show 34 ≤ Tables.vtIdxcW.length; simp [Tables.vtIdxcW]
  · show 64 ≤ (ringCoefficients (S.rchs.take ringMapWidth) (S.rchs.drop ringMapWidth)).length
    rw [ringCoefficients_eq (by simp [hr, ringMapWidth])]
    simp [List.length_flatMap, hr, ringMapWidth]

/-- The stream buffer's honest words: the tables' evaluations' words and the ring map's nonce lie in it. -/
theorem streamW_len (hbl : bytecode.length = 2 ^ 23) :
    13 + S.xsG.length + S.xsT.length + S.xsKk.length + 1 ≤ (S.ownW.getD 1 []).length := by
  have F := S.vsSigFacts hbl
  have h := S.stream_length
  have hK : S.xsK.length = S.xsKk.length := by rw [S.hxsK, S.xsKc_nil, List.nil_append]
  have := F.hxsO; have := F.hxsB; have := F.hxsR
  show _ ≤ (vsStreamW (Coverage.childStream bytecode iv c)).length
  omega

end ChildSegs

/-- **The honest loads' regions**: on an honest child, its own buffers at `b`, the callees' results `outs` at
any slots `Q`, the caller's words `Lin` holding the exponent tables and, at `args[5]`, 24 words, and
`verify_tables`' evaluations' cursor `cE`, every load of the body reads the caller's words, the frame's
(`L0`, then the own buffers) or a callee's returned words. -/
theorem vs_readsInHon {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) {iv : Digest256} {c : Child}
    (S : ChildSegs bytecode iv c) {b sqE : ℕ} {ra : ℕ × ℕ × ℕ} {Q : VsKidSlots} {outs : List (List E × Main.Layout)}
    (ho : OutsOk (kidsAt (S.kids (bases b vsSizes) sqE ra Q) [] outs) outs) (hlen : outs.length = 16)
    {Lin L0 : Main.Layout} (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) {args : List E} (hl : args.length = 6)
    (ha4 : args.getD 4 0 = ptr sqE) (hout : ∃ x ws, args.getD 5 0 = ptr x ∧ (x, ws) ∈ Lin ∧ 24 ≤ ws.length)
    (hvt5 : (outs.getD 9 ([], [])).1.getD 5 0 = ptr (ChildSegs.cE S (bases b vsSizes))) :
    VsReadsIn (vsWo S.kw (bases b vsSizes) ra outs) args (S.hs.map Hints.count)
      (fun i ↦ RegionL Lin i ∨ RegionL (L0 ++ bufL b vsSizes S.ownW) i ∨
        outRegion (kidsAt (S.kids (bases b vsSizes) sqE ra Q) [] outs) outs i) := by
  set bs := bases b vsSizes with hbs
  have F := S.vsSigFacts hbl
  have hbl18 : bs.length = 18 := length_bases
  have hol : S.ownW.length = 18 := rfl
  -- the own buffers
  have own : ∀ i < 18, ∀ k < (S.ownW.getD i []).length,
      RegionL (L0 ++ bufL b vsSizes S.ownW) (bs.getD i 0 + k) := fun i hi k hk ↦
    regionL_of_memV (List.mem_append_right _ (vs_own_memV hol hi)) hk
  have al : ∀ {i n m : ℕ}, i < 18 → vsAllocVars.getD i 0 = n → m ≤ (S.ownW.getD i []).length →
      ∃ x, vsWo S.kw bs ra outs n = ptr x ∧ ∀ k < m, RegionL (L0 ++ bufL b vsSizes S.ownW) (x + k) :=
    fun hi hn hm ↦ ⟨_, vsWo_alloc _ _ _ _ hi hn, fun k hk ↦ own _ hi k (by omega)⟩
  have wr : ∀ {j k n : ℕ}, j < 16 → k < (vsRetVarsV.getD j []).length → (vsRetVarsV.getD j []).getD k 0 = n →
      vsWo S.kw bs ra outs n = (outs.getD j ([], [])).1.getD k 0 :=
    fun hj hk hn ↦ vsWo_ret (rd := fun _ ↦ none) hl _ _ _ _ hj hk hn
  have ek : ∀ j, kidAt (S.kids bs sqE ra Q) [] outs j = (S.kids bs sqE ra Q).getD j noKid (outs.take j) :=
    fun j ↦ vs_kidAt_take _ _ _
  have hO : ∀ j < 16, (kidAt (S.kids bs sqE ra Q) [] outs j).taken = true →
      (kidAt (S.kids bs sqE ra Q) [] outs j).Out (outs.getD j ([], [])).1 (outs.getD j ([], [])).2 :=
    fun j hj ht ↦ vs_outAt S ho hlen hj ht
  have oR : ∀ j < 16, (kidAt (S.kids bs sqE ra Q) [] outs j).taken = true → ∀ {x}, RegionL (outs.getD j ([], [])).2 x →
      outRegion (kidsAt (S.kids bs sqE ra Q) [] outs) outs x :=
    fun j hj ht _ hx ↦ outRegion_at j (by rw [S.kids_length]; exact hj) (by omega) ht hx
  obtain ⟨l0, l2, l3, l4, l5, l7, l8, l10, l11, l16, l17⟩ := S.ownW_lengths hbl
  have lS := S.streamW_len hbl
  -- the stream buffer's words from `cG`
  have hst : ∀ k, 13 + k ≤ (S.ownW.getD 1 []).length →
      ∀ j < k, RegionL (L0 ++ bufL b vsSizes S.ownW) (bs.getD 1 0 + 13 + j) := fun k hk j hj ↦ by
    rw [Nat.add_assoc]; exact own 1 (by norm_num) _ (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [vsReadPtrs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨x, hx, hR⟩ := al (i := 1) (n := 25) (m := 11) (by norm_num) rfl (by omega)
      exact ⟨x, hx, fun k hk ↦ Or.inr (Or.inl (hR k hk))⟩
    · obtain ⟨x, hx, hR⟩ := al (i := 2) (n := 26) (m := 6) (by norm_num) rfl l2
      exact ⟨x, hx, fun k hk ↦ Or.inr (Or.inl (hR k hk))⟩
    · obtain ⟨x, hx, hR⟩ := al (i := 3) (n := 71) (m := 7) (by norm_num) rfl l3
      exact ⟨x, hx, fun k hk ↦ Or.inr (Or.inl (hR k hk))⟩
    · obtain ⟨x, hx, hR⟩ := al (i := 4) (n := 83) (m := 8) (by norm_num) rfl l4
      exact ⟨x, hx, fun k hk ↦ Or.inr (Or.inl (hR k hk))⟩
    · obtain ⟨x, hx, hR⟩ := al (i := 8) (n := 388) (m := 16) (by norm_num) rfl l8
      exact ⟨x, hx, fun k hk ↦ Or.inr (Or.inl (hR k hk))⟩
    · -- the state `opening_message` returns
      have h6 : RunOut S.busSt [challengeOf S.busSt, powCell S.busSt] [ptr (ChildSegs.cG bs)]
          (outs.getD 6 ([], [])).1 (outs.getD 6 ([], [])).2 := by
        have h := hO 6 (by norm_num) (by rw [ek]; rfl); rw [ek] at h; exact h
      obtain ⟨q, hq, hL⟩ := h6
      refine ⟨q, by rw [wr (j := 6) (k := 2) (n := 377) (by norm_num) (by decide) rfl, hq]; rfl, fun k hk ↦ ?_⟩
      refine Or.inr (Or.inr (oR 6 (by norm_num) (by rw [ek]; rfl) ?_))
      rw [hL]
      exact regionL_of_memV (List.mem_singleton_self _) (by simp [cellsList]; omega)
    · obtain ⟨x, hx, hR⟩ := al (i := 10) (n := 609) (m := 34) (by norm_num) rfl l10
      exact ⟨x, hx, fun k hk ↦ Or.inr (Or.inl (hR k hk))⟩
    · -- the ring map's nonce, in the stream
      have h12 : StOut S.s6.perm [] [ptr (ChildSegs.cK S bs) * gen ^ S.xsKk.length]
          (outs.getD 12 ([], [])).1 (outs.getD 12 ([], [])).2 := by
        have h := hO 12 (by norm_num) (by rw [ek]; rfl); rw [ek] at h; exact h
      obtain ⟨q, S', -, hq, -⟩ := h12
      refine ⟨ChildSegs.cK S bs + S.xsKk.length, ?_, fun k hk ↦ Or.inr (Or.inl ?_)⟩
      · rw [wr (j := 12) (k := 1) (n := 669) (by norm_num) (by decide) rfl, hq, vs_ptr_add]; rfl
      · have e : ChildSegs.cK S bs + S.xsKk.length + k =
            bs.getD 1 0 + 13 + (S.xsG.length + S.xsT.length + S.xsKk.length + k) := by
          simp only [ChildSegs.cK, ChildSegs.cT, ChildSegs.cG, vb]; omega
        rw [e]; exact hst (S.xsG.length + S.xsT.length + S.xsKk.length + 1) (by omega) _ (by omega)
    · -- the state `verify_keccak` returns
      have h12 : StOut S.s6.perm [] [ptr (ChildSegs.cK S bs) * gen ^ S.xsKk.length]
          (outs.getD 12 ([], [])).1 (outs.getD 12 ([], [])).2 := by
        have h := hO 12 (by norm_num) (by rw [ek]; rfl); rw [ek] at h; exact h
      obtain ⟨q, S', -, hq, hL⟩ := h12
      refine ⟨q, by rw [wr (j := 12) (k := 0) (n := 668) (by norm_num) (by decide) rfl, hq]; rfl, fun k hk ↦ ?_⟩
      exact Or.inr (Or.inr (oR 12 (by norm_num) (by rw [ek]; rfl)
        (regionL_of_memV hL (by simp [cellsList]; omega))))
    · obtain ⟨x, hx, hR⟩ := al (i := 16) (n := 956) (m := 16) (by norm_num) rfl l16
      exact ⟨x, hx, fun k hk ↦ Or.inr (Or.inl (hR k hk))⟩
    · obtain ⟨x, hx, hR⟩ := al (i := 17) (n := 957) (m := 64) (by norm_num) rfl l17
      exact ⟨x, hx, fun k hk ↦ Or.inr (Or.inl (hR k hk))⟩
    · obtain ⟨x, hx, hR⟩ := al (i := 0) (n := 6) (m := 195) (by norm_num) rfl l0
      exact ⟨x, hx, fun k hk ↦ Or.inr (Or.inl (hR k hk))⟩
    · -- the tables' evaluations, in the stream
      refine ⟨ChildSegs.cE S bs, by rw [wr (j := 9) (k := 5) (n := 652) (by norm_num) (by decide) rfl, hvt5],
        fun k hk ↦ Or.inr (Or.inl ?_)⟩
      have h189 : 189 ≤ Tables.nColEvals := by decide
      have := F.hxsT
      have e : ChildSegs.cE S bs + k = bs.getD 1 0 + 13 + (S.xsG.length + S.xsT.length - Tables.nColEvals + k) := by
        unfold ChildSegs.cE ChildSegs.cT ChildSegs.cG vb
        generalize Tables.nColEvals = N at *
        omega
      rw [e]; exact hst (S.xsG.length + S.xsT.length) (by omega) _ (by omega)
    · obtain ⟨x, hx, hR⟩ := al (i := 7) (n := 372) (m := 1) (by norm_num) rfl l7
      exact ⟨x, hx, fun k hk ↦ Or.inr (Or.inl (hR k hk))⟩
    · obtain ⟨x, hx, hR⟩ := al (i := 5) (n := 266) (m := 19) (by norm_num) rfl l5
      exact ⟨x, hx, fun k hk ↦ Or.inr (Or.inl (hR k hk))⟩
    · obtain ⟨x, hx, hR⟩ := al (i := 11) (n := 644) (m := 4) (by norm_num) rfl l11
      exact ⟨x, hx, fun k hk ↦ Or.inr (Or.inl (hR k hk))⟩
  · obtain ⟨x, ws, hx, hm, hw⟩ := hout
    exact ⟨x, hx, fun k hk ↦ Or.inl (regionL_of_memV hm (by omega))⟩
  · have hm : (sqE, expTabAllWords) ∈ Lin := hexp _ List.mem_cons_self
    have hw : winTabAt + 2 ^ 11 ≤ expTabAllWords.length := by rw [length_expTabAllWords]; decide
    refine ⟨sqE, ha4, fun e he ↦ Or.inl ?_⟩
    rw [Nat.add_assoc]
    exact regionL_of_memV hm (by omega)
  · intro bk hbk
    have hm : (sqE, expTabAllWords) ∈ Lin := hexp _ List.mem_cons_self
    have hsrc := blockKappaSrc_lt bk hbk
    have hk := pushKappa_lt (logMem := S.logMem) (hs := S.hs)
      (fun x hx ↦ by have := F.hs31 x hx; omega) (by have := S.h30; omega) (b := bk) (by rw [← nPush_eq]; exact hbk)
    have h72 : vsWo S.kw bs ra outs 72 = gen ^ S.logMem := by
      have h1 : Returns [gen ^ S.logMem] (outs.getD 1 ([], [])).1 (outs.getD 1 ([], [])).2 := by
        have h := hO 1 (by norm_num) (by rw [ek]; rfl); rw [ek] at h; exact h
      rw [wr (j := 1) (k := 0) (n := 72) (by norm_num) (by decide) rfl, h1.1]; rfl
    refine ⟨sqE + pushKappa S.logMem S.hs bk, ?_, Or.inl (regionL_of_memV hm ?_)⟩
    · rw [ha4, h72, S.kb_pow F hsrc, ← vs_ptr_add, Main.addr_ofK, pushKappa, Nat.add_assoc]
    · have : 34 ≤ expTabAllWords.length := by rw [length_expTabAllWords]; decide
      omega

end
end LeanVM.Guest.Functions.VerifySub
