/-
  Rv64mc.Proof.Bus.TableSumcheckBL.Fn

  `table_sumcheck`'s rows' points and values by length (`RowsPt`), from its functional contract
  (`TableSumcheckW.FnTB`) combined with the no-abort one with the rows' shape (`combineL`, by
  `HoldsT.of_holds_lower`: the no-abort contract at `e₀.lowerHeap h`, the functional one at `e₀`).

  The mirror's rows are one per table zipped with its height, row `j` the point's first `heights[j]` coordinates and
  `tables[j].width` scalars (`rows_returns`): the point has `max(heights)` coordinates (`sumcheck`'s rounds), at least
  every height (`le_foldl_max`), and `next_scalars(width)` returns `width` scalars. The functional postcondition puts
  them at `sret` (`ResultEvaluationsAt`), so unless `Err`, the result's length and each row's two vectors' lengths
  are those (`rowsPt_of_post`).

  ## Main definitions

  * `RowsPt`, `specLF`

  ## Main results

  * `le_foldl_max`, `returns_mapM`, `rows_returns`, `rowsPt_of_post`, `combineL`
-/

import Rv64mc.Proof.Bus.TableSumcheckBL
import Rv64mc.Proof.Bus.TableSumcheckW
import Rv64mc.Proof.Keccak.VerifyLayerW.RunB
import Rv64mc.Proof.Runtime.RaiseB

namespace Rv64mc.Proof.Bus.TableSumcheckB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open LeanVM.Protocol.Verifier
open Rv64mc.Proof.Bus.TableSumcheckT (Out)
open Rv64mc.Model (Returns TableRust)

/-- **The rows' points and values by length**: unless `sret` holds `Err`, the rows are `min(tables, heights)`, row
    `j`'s point (its first 24 bytes) has `heights[j]` coordinates and its values (the next 24) `tables[j].width`. -/
def RowsPt (tables : List TableRust) (heights : List Nat) (regs : Reg → Word) (m' : MachineState) : Prop :=
  m'.getMem (regs .x10) ≠ 18446744073709551615#64 →
    (vecLen m' (regs .x10)).toNat = min tables.length heights.length ∧
      ∀ j, j < min tables.length heights.length →
        (vecLen m' (vecPtr m' (regs .x10) + BitVec.ofNat 64 (48 * j))).toNat = heights.getD j 0 ∧
          (vecLen m' (vecPtr m' (regs .x10) + BitVec.ofNat 64 (48 * j) + 24#64)).toNat =
            (tables.getD j default).width

/-! ### The mirror's rows -/

/-- A `max` fold is at least its start and every element. -/
theorem le_foldl_max : ∀ (l : List Nat) (acc : Nat), acc ≤ l.foldl max acc ∧ ∀ h ∈ l, h ≤ l.foldl max acc
  | [], _ => ⟨Nat.le_refl _, by simp⟩
  | x :: l, acc => by
    obtain ⟨h1, h2⟩ := le_foldl_max l (max acc x)
    rw [List.foldl_cons]
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun h hm => ?_⟩
    rcases List.mem_cons.1 hm with rfl | hm
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 h hm

/-- **`mapM` relates its results to its inputs** element by element. -/
theorem returns_mapM {α β : Type} (f : α → Model.TM β) (R : β → α → Prop) :
    ∀ l : List α, (∀ a ∈ l, Returns (f a) (R · a)) → Returns (l.mapM f) fun r => List.Forall₂ R r l
  | [], _ => Returns.pure .nil
  | a :: l, h => by
    rw [List.mapM_cons]
    exact Returns.bind (h a List.mem_cons_self) fun b hb =>
      Returns.bind (returns_mapM f R l fun x hx => h x (List.mem_cons_of_mem a hx)) fun r hr =>
        Returns.pure (.cons hb hr)

/-- **The mirror's rows**: one per table zipped with its height, its point of the height's length and its values of
    the table's width. -/
theorem rows_returns (tables : List TableRust) (heights : List Nat) (forms : List (List Form))
    (cps fps eqp : List E) (target : E) :
    Returns (Model.tableSumcheckRust tables heights forms cps fps eqp target) fun rows =>
      List.Forall₂ (fun (r : List E × List E) (th : TableRust × Nat) =>
        r.1.length = th.2 ∧ r.2.length = th.1.width) rows (tables.zip heights) := by
  unfold Model.tableSumcheckRust
  refine Returns.bind (Keccak.VerifyLayerW.sumcheck_length _ _ _) fun r hr => ?_
  obtain ⟨challenges, claim⟩ := r
  simp only [List.length_replicate] at hr
  refine Returns.bind (returns_mapM _ _ _ fun th hth => ?_) fun rows hrows =>
    Returns.bindAll fun _ => Returns.pure hrows
  obtain ⟨table, height⟩ := th
  have hle : height ≤ challenges.length := by
    rw [hr]; exact (le_foldl_max heights 0).2 height (List.of_mem_zip hth).2
  exact Returns.bind (Model.Returns.nextScalars table.width) fun ev hev =>
    Returns.pure ⟨by rw [List.length_take, List.length_reverse]; omega, hev⟩

/-! ### At `sret` -/

/-- A `Vec<E>`'s length word, as a number. -/
theorem evec_len {env : Env} {m : MachineState} {a : Word} {xs : List E}
    (h : Spec.Bus.EVecAt env m a xs) : (vecLen m a).toNat = xs.length := by
  obtain ⟨ptr, cap, hv, -⟩ := h
  rw [hv.len_eq, List.length_map, BitVec.toNat_ofNat]
  have := hv.len_le; have := hv.cap_lt; rw [List.length_map] at *
  exact Nat.mod_eq_of_lt (by omega)

/-- **`RowsPt` from the functional postcondition.** -/
theorem rowsPt_of_post {env : Env} {tables : List TableRust} {heights : List Nat}
    {forms : List (List Form)} {cps fps eqp : List E} {target : E} {t : Model.TState}
    {regs r' : Reg → Word} {m m' : MachineState}
    (h : Spec.Bus.TableSumcheck.Post env tables heights forms cps fps eqp target t regs m r' m') :
    RowsPt tables heights regs m' := by
  intro hne
  unfold Spec.Bus.TableSumcheck.Post at h
  split at h
  · rename_i rows t' hrun
    obtain ⟨⟨-, ptr, cap, hv, -⟩, -⟩ := h
    have hR := rows_returns tables heights forms cps fps eqp target t rows t' hrun
    have hl := hR.length_eq
    rw [List.length_zip] at hl
    simp only [Layouts.ResultTableEvaluations.Ok.f0, BitVec.add_zero] at hv
    have hcap := hv.cap_lt
    have hle := hv.len_le
    refine ⟨by rw [hv.len_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hl], fun j hj => ?_⟩
    have hjr : j < rows.length := by omega
    have hjz : j < (tables.zip heights).length := by rw [List.length_zip]; omega
    have hE := hv.elems j hjr
    obtain ⟨hp, hq⟩ := List.forall₂_iff_get.1 hR |>.2 j hjr hjz
    simp only [List.get_eq_getElem, List.getElem_zip] at hp hq
    rw [hv.ptr_eq]
    refine ⟨?_, ?_⟩
    · have := evec_len hE.1
      simp only [Layouts.VecEVecE.f0, BitVec.add_zero] at this
      rw [this, hp, List.getD_eq_getElem _ _ (by omega)]
    · have := evec_len hE.2
      rw [this, hq, List.getD_eq_getElem _ _ (by omega)]
  · simp only [Spec.Bus.ResultEvaluationsAt, Layouts.ResultTableEvaluations.tagOffset,
      Layouts.ResultTableEvaluations.Err.tag, BitVec.add_zero] at h
    exact absurd h hne

/-! ### The combination -/

/-- **`table_sumcheck` with no abort, its heap use, the rows' shape and the functional postcondition** at a heap end
    `e₀.lowerHeap h`, the functional precondition read at `e₀`. -/
def specLF (e₀ : Env) (h : Word) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ tables heights forms cps fps eqp target t,
    HoldsT (e₀.lowerHeap h) p i need
      (fun regs m => PreB (e₀.lowerHeap h) regs m ∧
        TableSumcheckW.PreB e₀ tables heights forms cps fps eqp target t regs m)
      (fun regs m r' m' => (PostL (e₀.lowerHeap h) regs m r' m' ∧
          ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + tsBudget regs m) ∧
        TableSumcheckW.PostF e₀ tables heights forms cps fps eqp target t regs m r' m' ∧
        RowsPt tables heights regs m')
      Out

/-- **The combination**: the no-abort contract with its heap use at `e₀.lowerHeap h` and the functional total one at
    `e₀` (`HoldsT.of_holds_lower`), `RowsPt` read off the functional postcondition. -/
theorem combineL {e₀ : Env} {h : Word} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (hb : HoldsT (e₀.lowerHeap h) p i need (PreB (e₀.lowerHeap h))
      (fun regs m r' m' => PostL (e₀.lowerHeap h) regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + tsBudget regs m) Out)
    (hf : TableSumcheckW.FnTB e₀ p i need) (he : e₀.heapEnd.toNat ≤ 0x78000000) : specLF e₀ h p i need :=
  fun tables heights forms cps fps eqp target t =>
    have hb' : HoldsT (e₀.lowerHeap h) p i need
        (fun regs m => PreB (e₀.lowerHeap h) regs m ∧
          TableSumcheckW.PreB e₀ tables heights forms cps fps eqp target t regs m)
        (fun regs m r' m' => PostL (e₀.lowerHeap h) regs m r' m' ∧
          ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + tsBudget regs m) Out :=
      Isa.TContract.mono hb (fun _ _ _ _ ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hn, hP.1, hal⟩, hw⟩)
        (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h
    Isa.TContract.mono
      (hb'.of_holds_lower (hf tables heights forms cps fps eqp target t).holds_abort
        fun _ _ hP hW => ⟨hP.2, hW.raise he⟩)
      (fun _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hq, hF⟩, hc⟩ => ⟨⟨ha, hf, hs, hq, hF, rowsPt_of_post hF.2⟩, hc⟩)
      fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Bus.TableSumcheckB

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.rowsPt_of_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.rowsPt_of_post

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.combineL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.combineL
