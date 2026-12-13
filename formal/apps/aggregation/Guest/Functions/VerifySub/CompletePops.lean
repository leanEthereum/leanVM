/-
  Guest.Functions.VerifySub.CompletePops

  `verify_sub`'s `certify_placement` slot: its honest node pops its group order, exact at every node.
-/

module

import Guest.ValRef
import Guest.Data.ValNames.certify_placement
public import Guest.Data.NameStrings
public import Guest.Functions.VerifySub.NodePops
public import Guest.Functions.VerifySub.KidsV
public import Guest.Functions.VerifySub.Honest.Slots
import Guest.Functions.VerifySub.Honest.Runs
import Guest.Functions.Exact.FlatShape

/-!
# `certify_placement`'s entry

`vsPcp`: `certify_placement`'s entry, its group order. `cp_honest_pops`: its honest node (`Tables.cpQn`: the honest
valuation, its own buffers held) pops it. `ChildSegs.cp_kidOkP`: the slot `(S.honQ bs sqE a).cp` on an honest child is
`KidOk` by trees popping it and exact at every node, from `certify_placement_completeAtBR`.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory
open Common.Parameters
open Common

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- `certify_placement`'s entry: its group order. -/
def vsPcp (lm : ℕ) (hs : List ℕ) (rd : Reader) (t : Memory.Tree) : Prop :=
  t.pops coreProgram rd = [("col_group_order", (Tables.cpGOrd lm hs).map (gen ^ ·))]

theorem cpσ_136 {lm : ℕ} {hs : List ℕ} {ekb esq e10 e11 e136 e137 e293 : ℕ} {rd : Reader} :
    Tables.cpσ lm hs ekb esq e10 e11 e136 e137 e293 rd (.n (val% «certify_placement» "group_order")) =
      ofK (addressOfIndex e136) := by
  show Tables.cpF lm hs ekb esq e10 e11 e136 e137 e293 rd (val% «certify_placement» "group_order") = _
  unfold Tables.cpF
  rw [Tables.tb_ite_neg (by omega), Tables.tb_ite_neg (by omega), Tables.tb_ite_neg (by omega),
    Tables.tb_ite_neg (by omega), Tables.tb_ite_neg (by omega), Tables.tb_ite_neg (by omega), Tables.tb_ite_pos rfl]

/-- **`certify_placement`'s honest node pops its group order**, which its buffer holds. -/
theorem cp_honest_pops {lm : ℕ} {hs : List ℕ} {ekb esq : ℕ} {rd : Reader} {t : Memory.Tree} {args rets : List E}
    (ht : Budget.NodeHonest coreProgram fn_idx% «certify_placement» (Tables.cpQn lm hs ekb esq rd)
      (flatCalls Tables.cpPre) (fun _ ↦ Tables.cpSizes) [] t) (hv : t.Valid coreProgram rd args rets) :
    vsPcp lm hs rd t := by
  obtain ⟨σ, ks, rfl, ⟨b, rfl, hB⟩, -⟩ := ht
  have hm : (b + 9 + 9, (Tables.cpGOrd lm hs).map (gen ^ ·)) ∈ bufL b Tables.cpSizes (Tables.cpOwnL lm hs) :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hr : ReadsAt rd (Tables.cpσ lm hs ekb esq b (b + 9) (b + 9 + 9) (b + 9 + 9 + 9) (b + 9 + 9 + 9 + 9) rd
      (.n (val% «certify_placement» "group_order"))) ((Tables.cpGOrd lm hs).map (gen ^ ·)) := by
    rw [cpσ_136]; exact hB _ hm
  have hl : ((Tables.cpGOrd lm hs).map (gen ^ ·)).length = 9 := by rw [List.length_map, Tables.cpGOrd_length]
  rw [vsPcp, cp_pops hv, cpPop, heap_words hr (by rw [hl]), List.drop_zero,
    List.take_of_length_le (by rw [hl])]

theorem cp_exactFree : ExactFreeG fn_idx% «certify_placement» :=
  exactFreeG_of (j := idx% «certify_placement») (by decide +kernel)

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- **`certify_placement`'s slot on the honest child, by trees popping its group order and exact at every node.** -/
theorem cp_kidOkP (hbl : bytecode.length = 2 ^ 23) {κ : ℕ} (hκ : 14 ≤ κ) (bs : List ℕ) (sqE : ℕ) (a : ℕ × ℕ × ℕ) :
    KidOk fs cert κ (S.honQ bs sqE a).cp (fs fn_idx% «certify_placement» + Tables.cpSizes.sum)
      (fun rd t ↦ vsPcp S.logMem S.hs rd t ∧ ExE rd t) := by
  have hd := S.d_bounds hbl
  obtain ⟨hhs, h5⟩ := S.hs_bounds hbl
  refine fun _ ↦ ⟨fun _ ↦ ?_, fun h ↦ nomatch h⟩
  exact ((Tables.certify_placement_completeAtBR fs cert hκ (heights_length6 S.rowsN S.hrowsL)
    (S.h30.trans (by norm_num)) (S.hs_lt33 hbl) (show S.hs.getD 5 0 ≤ 27 by omega) (vb bs 4) sqE).monoV le_rfl
    fun _ _ _ hv ht ↦ cp_honest_pops ht hv).andEvery (everyOn_exactOk (.free cp_exactFree))

end ChildSegs

end
end LeanVM.Guest.Functions.VerifySub
