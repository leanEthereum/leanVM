/-
  Guest.Functions.Tables.VerifyTablesComplete.APBounds

  `verify_tables`' calls' bounds after its prefix, and the tail rounds' frames within theirs.
-/

module

public import Guest.Functions.Tables.VerifyTablesComplete.AObl
import Guest.Functions.FiatShamir.TailRound
import Guest.Memory.GuestWf
import Mathlib.Data.List.GetD

/-!
# The bounds after the prefix

`vtBsW_tail`: `vtBsW`'s entries `122 ..< 127` are `Kf` of the tail rounds, the rounds loop's run, `Kf` of
`eq_prefix_chain_rev` (`vt_tags`, by the kernel). `otr_fs_le`: a words bound of `opening_tail_round`'s trees is at
least its frame: a memory holding a zero state's cells and the state after it holds one of its runs
(`opening_tail_round_holds`, `Rel.tree`). `vt_otrB'`: the tail rounds' frames within their bounds.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Guest.Functions.Main (MemL RegionL)
open LeanVM.Guest.Functions.VerifySub (ptr)
open Common.Transcript
open Common Common.Parameters

@[expose] public section

/-- A call statement's kind and callee. -/
def callTag : Stmt → ℕ × FnId
  | .call f _ _ => (0, f)
  | .dispatch .. => (1, 0)
  | .callIf _ f _ => (2, f)
  | _ => (3, 0)

theorem vt_tags : ((vtPre.filter callB).drop 122).map callTag =
    [(0, fn_idx% «opening_tail_round»), (0, fn_idx% «opening_tail_round»), (0, fn_idx% «opening_tail_round»),
      (2, fn_idx% «verify_tables_loop0»), (0, fn_idx% «eq_prefix_chain_rev»)] := by decide +kernel

variable {fs : FnId → ℕ}

theorem vtBsW_getD (W : VtWords fs) (n i : ℕ) :
    (vtBsW W n).getD i 0 = ((vtPre.filter callB)[i]?.map (vtCallBnd W.Kf W.Ksh (vtRunB fs W.K10 n))).getD 0 := by
  rw [vtBsW, vtBs, List.getD_eq_getElem?_getD, List.getElem?_map]

theorem vt_tag_at {k : ℕ} (hk : k < 5) : ∃ s, (vtPre.filter callB)[122 + k]? = some s ∧
    callTag s = ([(0, fn_idx% «opening_tail_round»), (0, fn_idx% «opening_tail_round»),
      (0, fn_idx% «opening_tail_round»), (2, fn_idx% «verify_tables_loop0»),
      (0, fn_idx% «eq_prefix_chain_rev»)] : List (ℕ × FnId)).getD k (3, 0) := by
  have hl : ((vtPre.filter callB).drop 122).length = 5 := by
    have := congrArg List.length vt_tags; simpa using this
  have hlt : 122 + k < (vtPre.filter callB).length := by rw [List.length_drop] at hl; omega
  refine ⟨_, List.getElem?_eq_getElem hlt, ?_⟩
  have e := congrArg (fun l ↦ l.getD k (3, 0)) vt_tags
  rw [← e, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_drop]

theorem callBnd_of_tag0 {Kf : FnId → ℕ} {Ksh K10n : ℕ} {s : Stmt} {f : FnId} (h : callTag s = (0, f))
    (hf : f ≠ fn_idx% «shared_selector_tables») : vtCallBnd Kf Ksh K10n s = Kf f := by
  cases s with
  | call g a r =>
    simp only [callTag, Prod.mk.injEq, true_and] at h
    subst h
    simp [vtCallBnd, hf]
  | _ => simp [callTag] at h

theorem callBnd_of_tag2 {Kf : FnId → ℕ} {Ksh K10n : ℕ} {s : Stmt} {f : FnId} (h : callTag s = (2, f)) :
    vtCallBnd Kf Ksh K10n s = K10n := by
  cases s with
  | callIf c g a => rfl
  | _ => simp [callTag] at h

/-- **`vtBsW`'s tail entries**: the tail rounds', the rounds loop's run, `eq_prefix_chain_rev`'s. -/
theorem vtBsW_tail (W : VtWords fs) (n : ℕ) :
    (∀ k < 3, (vtBsW W n).getD (122 + k) 0 = W.Kf fn_idx% «opening_tail_round») ∧
      (vtBsW W n).getD 125 0 = vtRunB fs W.K10 n ∧
      (vtBsW W n).getD 126 0 = W.Kf fn_idx% «eq_prefix_chain_rev» := by
  refine ⟨fun k hk ↦ ?_, ?_, ?_⟩
  · obtain ⟨s, hs, ht⟩ := vt_tag_at (k := k) (by omega)
    have ht' : callTag s = (0, fn_idx% «opening_tail_round») := by
      rw [ht]; interval_cases k <;> rfl
    rw [vtBsW_getD, hs, Option.map_some, Option.getD_some, callBnd_of_tag0 ht' (by decide)]
  · obtain ⟨s, hs, ht⟩ := vt_tag_at (k := 3) (by omega)
    rw [vtBsW_getD, hs, Option.map_some, Option.getD_some, callBnd_of_tag2 ht]
  · obtain ⟨s, hs, ht⟩ := vt_tag_at (k := 4) (by omega)
    rw [vtBsW_getD, hs, Option.map_some, Option.getD_some, callBnd_of_tag0 ht (by decide)]

/-- A valid tree of `g` takes at least `g`'s frame. -/
theorem fs_le_total {rd : Reader} {g : FnId} {t : Tree} {args rets : List E} (hn : t.name = g)
    (hv : t.Valid coreProgram rd args rets) : fs g ≤ t.total fs := by
  cases t with
  | node f σ bufs ks =>
    simp only [Tree.name] at hn
    subst hn
    simp only [Tree.total]
    omega
  | phantom f σ => exact hv.elim

/-! ## `opening_tail_round`'s frame -/

/-- The state an `opening_tail_round` from a zero sponge returns. -/
noncomputable def otrX : E × Fs := ((Fs.ofWords [0, 0, 0, 0, 0]).absorbAll [0, 0] dsObserve).squeeze

/-- A memory: the state `S`'s run at `g^0`, thirteen zeros at `g^100`, two at `g^200`. -/
noncomputable def otrL (S : KeccakState) : TLay := [(0, cellsList S), (100, List.replicate 13 0), (200, [0, 0])]

theorem otrL_mem (S : KeccakState) : MemLay (layRd (otrL S)) (otrL S) :=
  memLay_layRd (by simp [DisjLay, otrL, VerifySub.cellsList_length]) (by simp [LowLay, otrL, VerifySub.cellsList_length])

/-- **`opening_tail_round` has a valid tree.** -/
theorem otr_tree : ∃ (rd : Reader) (t : Tree) (args rets : List E), t.name = fn_idx% «opening_tail_round» ∧
    t.Valid coreProgram rd args rets ∧ t.BufsOk coreProgram := by
  have hm := otrL_mem otrX.2.state
  have h0 : ReadsAt (layRd (otrL otrX.2.state)) (ptr 0) (cellsList otrX.2.state) := hm _ List.mem_cons_self
  have h1 : ReadsAt (layRd (otrL otrX.2.state)) (ptr 100) (List.replicate 13 0) := hm _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have h2 : ReadsAt (layRd (otrL otrX.2.state)) (ptr 200) [0, 0] := hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hcap : CapAt (layRd (otrL otrX.2.state)) (ptr 100) [0, 0, 0, 0, 0] :=
    capAt_iff.mpr ⟨0, 0, 0, 0, 0, rfl, by simpa using h1 8 (by simp), by simpa using h1 9 (by simp),
      by simpa using h1 10 (by simp), by simpa using h1 11 (by simp), by simpa using h1 12 (by simp)⟩
  have hst : StateAt (layRd (otrL otrX.2.state)) (ptr 0) otrX.2.state := by
    refine stateAt_iff.mpr ⟨tb_isInK_ofK _, fun k hk w hw ↦ ?_⟩
    have := h0 k (by rw [VerifySub.cellsList_length]; exact hk)
    rw [← List.getD_eq_getElem _ 0] at this
    have e := this.2
    rw [hw] at e
    exact Option.some.inj e
  have hmean : Functions.MeaningOpeningTailRound (layRd (otrL otrX.2.state)) [ptr 100, ptr 200, 0, 0]
      [ptr 0, ptr 200 * gen ^ 2, 0 + otrX.1 * (0 + (1 + otrX.1) * 0), otrX.1] :=
    ⟨0, 0, h2, [0, 0, 0, 0, 0], hcap, ptr 0, hst, rfl⟩
  obtain ⟨t, hn, hv, hb⟩ := Program.Rel.tree coreProgram_wf ((opening_tail_round_holds _ _ _).mpr hmean)
  exact ⟨_, t, _, _, hn, hv, hb⟩

/-- **A words bound of `opening_tail_round`'s trees is at least its frame.** -/
theorem otr_fs_le (W : VtWords fs) : fs fn_idx% «opening_tail_round» ≤ W.Kf fn_idx% «opening_tail_round» := by
  obtain ⟨rd, t, args, rets, hn, hv, hb⟩ := otr_tree
  exact (fs_le_total hn hv).trans (W.hKf _ (by decide) (by decide) (by decide) (by decide) rd t args rets hn hv hb)

/-- **The tail rounds' frames within their bounds.** -/
theorem vt_otrB' (W : VtWords fs) (n : ℕ) :
    fs fn_idx% «opening_tail_round» ≤ (vtBsW W n).getD 122 0 ∧
      fs fn_idx% «opening_tail_round» ≤ (vtBsW W n).getD 123 0 ∧
      fs fn_idx% «opening_tail_round» ≤ (vtBsW W n).getD 124 0 := by
  have h := (vtBsW_tail W n).1
  exact ⟨by rw [h 0 (by norm_num)]; exact otr_fs_le W, by rw [h 1 (by norm_num)]; exact otr_fs_le W,
    by rw [h 2 (by norm_num)]; exact otr_fs_le W⟩

end
end LeanVM.Guest.Functions.Tables
