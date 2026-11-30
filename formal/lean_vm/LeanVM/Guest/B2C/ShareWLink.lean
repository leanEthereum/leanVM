/-
  LeanVM.Guest.B2C.ShareWLink

  A compiled function passes the sharing check (`ShareOk`) when the sharing walk accepts its data.
-/

module

public import LeanVM.Guest.B2C.ShareWSound
public import LeanVM.Guest.B2C.ShareOk
public import LeanVM.Guest.CheckWinC

/-!
# The sharing check of a compiled function

`ShareWChecked j`: function `j`'s core IR and certificate (a `Check.Link`), its completeness data
and frame size pass the sharing walk (`ShareW.check`). The generated glue (`B2C/Shared/Fn*`) proves
it from the packs' kernel checks (`shareWChecked_of_link`); `shareOk_of_walk` gives what the
proofs read, `ShareOk j`: the path conclusion from `ShareW.path_of_walk`, the values' cells and the
lists from the walk's checks of every value it meets (`ShareW.stat_blk`) and the function's lists.
-/

namespace LeanVM.Guest.B2C

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Exec LeanVM.Guest.Check

@[expose] public section

/-- **Function `j` passes the sharing walk**: over a link's core IR `cf` and certificate `C`,
`main` saying whether `j` is `main`, `mc` its bound on the cells. -/
def ShareWChecked (j : ℕ) : Prop :=
  ∃ (G : Glob) (f : CompiledFunction) (cf : Core.Fn) (C : Cert) (main : Bool) (mc : ℕ),
    Link j G f cf C ∧ Nat.beq j 1 = main ∧ (main = true → Data.mainCells = mc) ∧
      ShareW.check cf C (plumbOf j) (fsN j) main mc = true

theorem shareWChecked_of_link {j : ℕ} {G : Glob} {f : CompiledFunction} {cf : Core.Fn} {C : Cert} {P : Plumb}
    {fs : ℕ} {main : Bool} {mc : ℕ} (h : Link j G f cf C) (hP : plumbOf j = P)
    (hfs : fsN j = fs) (hm : Nat.beq j 1 = main) (hmc : main = true → Data.mainCells = mc)
    (ok : ShareW.check cf C P fs main mc = true) : ShareWChecked j :=
  ⟨G, f, cf, C, main, mc, h, hm, hmc, hP ▸ hfs ▸ ok⟩

/-- The cells apart, from the lists, no value in a call site's or a table target's cell, and in
`main` every value's cell below `mc`. -/
theorem apart_of_walk {j : ℕ} {main : Bool} {mc : ℕ} (hm : Nat.beq j 1 = main) (hmc : main = true → Data.mainCells = mc)
    (h : apartOkL (certOf j) (plumbOf j) main mc = true)
    (hsites : ∀ c ∈ siteCells (plumbOf j), c ∉ (certOf j).locs)
    (harms : ∀ a ∈ (plumbOf j).arms, a.2.1 ∉ (certOf j).locs)
    (hmain : main = true → ∀ c ∈ (certOf j).locs, c < mc) : Apart j := by
  unfold apartOkL at h
  simp only [natSeq_eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, h4⟩, h5⟩, h6⟩, h8⟩, h7⟩ := h
  have tc : ∀ p ∈ (plumbOf j).tmps, (tmpCells (plumbOf j)).testBit p.2 = true := fun p hp ↦
    mem_bitsOf (List.mem_map_of_mem hp)
  have rc : ∀ p ∈ (plumbOf j).runs, (bitsOf ((plumbOf j).runs.map Prod.snd)).testBit p.2 = true :=
    fun p hp ↦ mem_bitsOf (List.mem_map_of_mem hp)
  have stc : ∀ q ∈ (plumbOf j).stat, (bitsOf ((plumbOf j).stat.map Prod.fst)).testBit q.1 = true :=
    fun q hq ↦ mem_bitsOf (List.mem_map_of_mem hq)
  have scc : ∀ c ∈ siteCells (plumbOf j), (bitsOf (siteCells (plumbOf j))).testBit c = true :=
    fun c hc ↦ mem_bitsOf hc
  have acc : ∀ a ∈ (plumbOf j).arms, (bitsOf ((plumbOf j).arms.map fun a ↦ a.2.1)).testBit a.2.1 = true :=
    fun a ha ↦ mem_bitsOf (List.mem_map_of_mem (f := fun a : ℕ × ℕ × ℕ ↦ a.2.1) ha)
  refine ⟨fun q hq p hp he ↦ ?_, fun c hc ↦ ?_, fun a ha ↦ ?_, (bitsNodup_spec _ _ h4).1,
    (bitsNodup_spec _ _ h5).1, (bitsNodup_spec _ _ h6).1, fun p hp ↦ ?_, fun hj ↦ ?_⟩
  · have := apart_spec ha (stc q hq)
    rw [← he, tc p hp] at this; cases this
  · have hs := apart_spec hb (scc c hc)
    simp only [testBit_lor', Bool.or_eq_false_iff] at hs
    obtain ⟨⟨ht, hr⟩, hst⟩ := hs
    refine ⟨fun p hp he ↦ ?_, fun p hp he ↦ ?_, fun q hq he ↦ ?_, hsites c hc⟩
    · rw [← he, tc p hp] at ht; cases ht
    · rw [← he, rc p hp] at hr; cases hr
    · rw [← he, stc q hq] at hst; cases hst
  · have hs := apart_spec hc (acc a ha)
    simp only [testBit_lor', Bool.or_eq_false_iff] at hs
    obtain ⟨⟨⟨ht, hr⟩, hst⟩, hsc⟩ := hs
    refine ⟨fun p hp he ↦ ?_, fun p hp he ↦ ?_, fun q hq he ↦ ?_, harms a ha, fun hl ↦ ?_⟩
    · rw [← he, tc p hp] at ht; cases ht
    · rw [← he, rc p hp] at hr; cases hr
    · rw [← he, stc q hq] at hst; cases hst
    · rw [scc _ hl] at hsc; cases hsc
  · simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, nbeq_iff, beq_iff_eq] at h8
    obtain ⟨q, hq, h1, h2⟩ := h8 p hp
    rw [← h1, ← h2]; exact hq
  · subst hj
    have hmain : main = true := by rw [← hm]; rfl
    subst hmain
    rw [← hmc rfl] at h7 hmain
    simp only [Bool.cond_true, Nat.blt_eq] at h7
    have hlt : ∀ c, (Nat.lor (Nat.lor (Nat.lor (tmpCells (plumbOf 1)) (bitsOf ((plumbOf 1).runs.map Prod.snd)))
        (bitsOf ((plumbOf 1).stat.map Prod.fst))) (Nat.lor (bitsOf (siteCells (plumbOf 1)))
          (bitsOf ((plumbOf 1).arms.map fun a ↦ a.2.1)))).testBit c = true → c < Data.mainCells :=
      fun c hc ↦ lt_of_testBit_lt h7 hc
    refine ⟨fun p hp ↦ hlt _ ?_, fun p hp ↦ hlt _ ?_, fun q hq ↦ hlt _ ?_,
      fun c hc ↦ hmain rfl c hc, fun c hc ↦ hlt _ ?_, fun a ha ↦ hlt _ ?_⟩
    · exact testBit_lor_l (testBit_lor_l (testBit_lor_l (tc p hp)))
    · exact testBit_lor_l (testBit_lor_l (testBit_lor_r (rc p hp)))
    · exact testBit_lor_l (testBit_lor_r (stc q hq))
    · exact testBit_lor_r (testBit_lor_l (scc c hc))
    · exact testBit_lor_r (testBit_lor_r (acc a ha))

/-- The walk's cells, read through the lazy trie, are the certificate's. -/
theorem cl_eq {locs : List ℕ} (h : locs.length < 1048576) (i : ℕ) :
    (getF (Emit.mkT indexDepth locs) i).getD 0 = locs.getD i 0 := by
  have hd : locs.length < 2 ^ indexDepth := by
    have : (2 : ℕ) ^ indexDepth = 1048576 := by norm_num [indexDepth]
    omega
  rw [getF_eq, Emit.get_mkT _ _ hd, List.getD_eq_getElem?_getD]

/-- **A function's sharing facts from its walk**, over its data: the path from
`ShareW.path_of_walk`, each value's cell from the walk's occurrence checks (`ShareW.stat_blk`), the
temporaries and runs from its listing checks, the cells apart and the lists from `statics`. -/
theorem shareOk_of_walk {j : ℕ} (hc : ShareWChecked j) (ht : tailArgs (coreOf j) = tailArgsL (coreOf j)) :
    ShareOk j := by
  obtain ⟨G, f, cf, C, main, mc, h, hm, hmc, ok⟩ := hc
  rw [← h.core, ← h.cert] at ok
  simp only [ShareW.check, Bool.and_eq_true] at ok
  obtain ⟨hs, hpar, hwalk⟩ := ok
  simp only [ShareW.statics, natSeq_eq, Bool.and_eq_true, Nat.blt_eq, Core.flatR_eq] at hs
  obtain ⟨⟨⟨hlen, hlists⟩, hapart⟩, hall⟩ := hs
  rw [Core.flatR_eq] at hpar hwalk
  have hlocs : (certOf j).cells.flatten = (certOf j).locs := rfl
  rw [hlocs] at hlen hall hpar hwalk
  set cl : ℕ → ℕ := fun i ↦ (getF (Emit.mkT indexDepth (certOf j).locs) i).getD 0 with hclDef
  have hcl : ∀ v : V, cl v.idx = cellJ j v := fun v ↦ cl_eq hlen v.idx
  set F := ShareW.fx (coreOf j) (plumbOf j) (fsN j) cl with hF
  have hFcl : ∀ v : V, F.cl v.idx = cellJ j v := hcl
  rw [Option.isSome_iff_exists] at hwalk
  obtain ⟨st', hw⟩ := hwalk
  obtain ⟨st0, hp, hb⟩ := ShareW.obind_some hw
  have hnx : F.nx = nextCells (certOf j).locs (fsN j) (tailArgs (coreOf j)) := by
    simp only [hF, ShareW.fx, nextCells, ht]
    exact List.filterMap_congr fun p _ ↦ by rw [show cl p.1.idx = _ from hcl p.1]; rfl
  /- the walk's occurrence checks, the parameters' first -/
  have hv0 : ShareW.VnOk F (ShareW.init (plumbOf j)) := ShareW.vnOk_init F _
  obtain ⟨hv1, hP⟩ := ShareW.names_valOk hp hv0
  obtain ⟨-, HS⟩ := ShareW.stat_blk (coreOf j).body st0 st' hb hv1
  /- an occurrence's static facts -/
  have hval : ∀ v, ShareW.valOk F v (F.cl v.idx) = true →
      v = V.n v.idx ∧ (cellJ j v < fsN j ∨ cellJ j v ∈ nextCells (certOf j).locs (fsN j) (tailArgs (coreOf j))) ∧
      bitN (fpgCells (plumbOf j)) (cellJ j v) = false ∧
      (bitN (tmpCells (plumbOf j)) (cellJ j v) = false ∨ (v.idx, cellJ j v) ∈ (plumbOf j).tmps) := fun v hv ↦ by
    simp only [ShareW.valOk, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hv
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hv
    rw [hFcl] at h2 h3 h4
    refine ⟨ShareW.vn_of_ok h1, ?_, h3, ?_⟩
    · rcases h2 with h2 | h2
      · exact .inl h2
      · exact .inr (hnx ▸ ShareW.memN_spec h2)
    · rcases h4 with h4 | h4
      · exact .inl h4
      · exact .inr (listedT_spec h4).2
  /- no value in a call site's or a table target's cell -/
  have hfree : ∀ c, c ∈ siteCells (plumbOf j) ++ (plumbOf j).arms.map (fun a ↦ a.2.1) → c ∉ (certOf j).locs :=
    fun c hc hl ↦ by
      have := (List.all_eq_true.mp hall c hl)
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      rw [bitN_eq, mem_bitsOf hc] at this
      cases this.1
  have hlists' := hlists
  simp only [listsOk, Exec.Trie.seq_eq, natSeq_eq, Bool.and_eq_true, List.all_eq_true] at hlists'
  obtain ⟨⟨⟨⟨⟨-, htl⟩, hrl⟩, hrt⟩, -⟩, -⟩ := hlists'
  obtain ⟨htIn, htFun⟩ := pairsOk_spec htl
  obtain ⟨hrIn, hrFun⟩ := pairsOk_spec hrl
  refine ⟨fun hw' he ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_, ⟨fun t ht' ↦ ?_, htIn, htFun, fun p r rs ha k hk ↦ ?_,
    hrIn, hrFun, fun p hp q hq he ↦ ?_⟩, ?_, hlists⟩
  · obtain ⟨Ψ, h1, h2⟩ := ShareW.path_of_walk hlists hp hb hw' he
    exact ⟨Ψ, fun v hv h2' ↦ by rw [← hFcl] at h2' ⊢; exact h1 v hv h2', h2⟩
  · simp only [List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · exact hval v (hP v hv)
    · exact hval v (HS.1 v (List.mem_append_left _ hv))
    · exact hval v (HS.1 v (List.mem_append_right _ hv))
  · have := List.all_eq_true.mp hpar v hv
    rw [Nat.blt_eq, cl_eq hlen] at this
    exact this
  · have := listedT_spec (HS.2.1 t ht')
    rw [hFcl] at this; exact this
  · have hl := HS.2.2 _ ha
    simp only [ShareW.listedA] at hl
    obtain ⟨e, hc, hm⟩ := ShareW.runOk_spec hl k hk
    rw [Nat.zero_add] at hc hm
    rw [hFcl, hFcl] at hc
    rw [hFcl] at hm
    exact ⟨e, hc, hm⟩
  · have := hrt p hp
    simp only [Bool.not_eq_true', bitN_eq, tmpCells] at this
    have hin : (bitsOf ((plumbOf j).tmps.map Prod.snd)).testBit p.2 = true :=
      (testBit_bitsOf _ _).mpr (List.mem_map.mpr ⟨q, hq, he⟩)
    rw [this] at hin; cases hin
  · refine apart_of_walk hm hmc hapart (fun c hc ↦ hfree c (List.mem_append_left _ hc))
      (fun a ha ↦ hfree _ (List.mem_append_right _ (List.mem_map_of_mem ha))) fun hmn c hc ↦ ?_
    have := List.all_eq_true.mp hall c hc
    rw [hmn] at this
    simp only [Bool.and_eq_true, Bool.cond_true, Nat.blt_eq] at this
    exact this.2

end
end LeanVM.Guest.B2C
