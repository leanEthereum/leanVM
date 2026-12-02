module

public import LeanVM.Guest.Complete.Agg.SumcheckA
public import LeanVM.Guest.Complete.Agg.Calls
public import LeanVM.Guest.B1.VsC.SlowA
import LeanVM.Guest.CoreRef

/-!
# `batch_sumcheck__L25` in its arrays

`agg_bs_atEveryB`: the batching sumcheck placed (`bs_placed`) loads from its arrays' indices
themselves (`bsReg`): its rounds' words, its point and the window table.
-/

namespace LeanVM.Guest.Complete.Agg

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Guest.B1.VsC LeanVM.Guest.Complete

@[expose] public section

/-- The batching sumcheck's arrays: its rounds' `75` cells from `bm`, its point's `25` from `bp`, the
window table's `2^11` from `bt`. -/
def bsReg (bm bp bt : ℕ) (i : ℕ) : Prop :=
  (bm ≤ i ∧ i < bm + 75) ∨ (bp ≤ i ∧ i < bp + 25) ∨ (bt ≤ i ∧ i < bt + 2 ^ 11)

/-- **The batching sumcheck placed at every position, loading from its arrays**, its block its
frame, ending at its cursor, on a memory defined on its first `2^11` words at least. -/
theorem agg_bs_atEveryB {al : String → Bool} {k : ℕ} (hk : 11 ≤ k) {Pre : Reader → Prop}
    {args rets : List E} (hlen : args.length = 9) {bm bp bt : ℕ} (hm : args.getD 5 0 = ptrAt bm)
    (hp : args.getD 7 0 = ptrAt bp) (ht : args.getD 8 0 = ptrAt bt)
    (hpre : ∀ rd, Pre rd → MeaningBatchSumcheck 25 rd args rets ∧ WinTabs rd (ptrAt bt)) {T β : ℕ} :
    AtEveryB al k "batch_sumcheck__L25" args rets (bsReg bm bp bt) Pre FreePost
      (B2C.fs "batch_sumcheck__L25") 0 T β := by
  match args, hlen with
  | [f0, f1, f2, f3, f4, msgs, running, point, tabs], _ =>
    simp only [List.getD_cons_succ, List.getD_cons_zero] at hm hp ht hpre
    subst hm hp ht
    refine atEveryB_of_le fun fp c _ _ => ⟨c, le_rfl, (bs_placed hk (R := bsReg bm bp bt)
      (fun off h => ⟨bm + off, addr_ptrAt bm off, Or.inl ⟨by omega, by omega⟩⟩)
      (fun off h => ⟨bp + off, addr_ptrAt bp off, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)
      (fun t h => ⟨bt + t, addr_ptrAt bt t, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩) fp c).mono
      (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun rd h => hpre rd h) (fun _ _ _ h => h)⟩

end
end LeanVM.Guest.Complete.Agg
