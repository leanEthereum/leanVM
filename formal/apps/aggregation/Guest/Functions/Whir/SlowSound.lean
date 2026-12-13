/-
  Guest.Functions.Whir.SlowSound

  `level_residual_slow` is sound at each of its specializations.
-/

module

public import Guest.Functions.Whir.SlowLevel
import Guest.Functions.Whir.HelperAll
import Guest.Functions.Common.Vc
public import Guest.Functions.Whir.HelperTables
public import Guest.CoreData

/-!
# `level_residual_slow`, every specialization

`lrsTable_sound`: each entry of `lrsTable` (`level_residual_slow__L{pre}_L{yr}_L{vo}`), at any `Q` queries, returns
`slowVal` at the positions and challenges it reads: its body and its loop are their templates
(`lrsTable_ok`), its `residual_query_slow` is in `rqsTable` and its template (`rqsTable_ok`), and the
shapes meet `rqs_sound`'s and `lrs_sound`'s conditions (`lrsTable_shapes`, `rqsTable_shapes`, by
the kernel).
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Guest.Value LeanVM.Protocol.Verifier

@[expose] public section

/-- Every `residual_query_slow` reads a fold challenge and has a first inverse `1`. -/
theorem rqsTable_shapes : ∀ e ∈ rqsTable, 1 ≤ e.2.1 ∧ vanishInv e.2.2.2 = 1 := by decide +kernel

/-- Every `level_residual_slow`'s sum calls a `residual_query_slow` of its own shape. -/
theorem lrsTable_shapes : ∀ e ∈ lrsTable, (e.2.2.2.2.2.2.2, e.2.1, e.2.2.1, e.2.2.2.1) ∈ rqsTable := by
  decide +kernel

theorem osParams_three : osParams 3 = [.n 0, .n 1, .n 2] := rfl

/-- **`residual_query_slow`, every specialization**: at a call of depth `d`, the query weight. -/
theorem rqsTable_sound {rd : Reader} {e : FnId × ℕ × ℕ × ℕ} (he : e ∈ rqsTable) {fc tc : E}
    {cs : ℕ → E} (hf : ∀ t < e.2.1, LoadHolds rd fc t (cs t))
    (hy : ∀ j < e.2.2.1, LoadHolds rd tc j (cs (e.2.1 + j))) (d : ℕ) :
    RqOk (coreProgram.relN rd d) e.1 (e.2.1 + e.2.2.1) e.2.2.2 fc tc cs := by
  intro x r h
  obtain ⟨fn, hfn, hp, hb⟩ := rqsTable_ok e he
  obtain ⟨hpre, hinv⟩ := rqsTable_shapes e he
  cases d with
  | zero => exact h.elim
  | succ d =>
    rw [Functions.relN_succ_iff_fnSem hfn] at h
    have := rqs_sound hpre hinv (hp.trans osParams_three) hb h hf hy
    simpa using this

/-- **`level_residual_slow`, every specialization**: at `Q` queries, `resBatch ≤ Q < ord g`, a call returns `slowVal`
at the `Q` positions at `positions`, the `pre` fold challenges at `fold_cs` and the `yr` tail challenges at `tail_cs`
it reads (`SlowRet`). -/
theorem lrsTable_sound (rd : Reader) {e : FnId × ℕ × ℕ × ℕ × FnId × FnId × FnId × FnId}
    (he : e ∈ lrsTable) {a r : List E} (h : coreProgram.Rel rd e.1 a r) {Q : ℕ} (hQ8 : resBatch ≤ Q)
    (hQo : Q < ordG) : SlowRet Q e.2.1 e.2.2.1 e.2.2.2.1 rd a r := by
  intro h5 h6 pos cs hpos hf hy
  obtain ⟨⟨fo, hfo, hpo, hbo⟩, hsum, hl1, hl2⟩ := lrsTable_ok e he
  have hrq := lrsTable_shapes e he
  obtain ⟨d, hd⟩ := h
  cases d with
  | zero => exact hd.elim
  | succ d =>
    rw [Functions.relN_succ_iff_fnSem hfo] at hd
    refine lrs_sound hpo hbo hd fun r hs ↦ ?_
    have hR : RqOk (coreProgram.Rel rd) e.2.2.2.2.2.2.2 (e.2.1 + e.2.2.1) e.2.2.2.1 (a.getD 1 0) (a.getD 2 0) cs :=
      fun x w ⟨d', hw⟩ ↦ rqsTable_sound hrq hf hy d' x w hw
    have := lsum_sound (P := coreProgram) hsum hl1 hl2 hQ8 hQo (a := [a.getD 0 0, a.getD 1 0, a.getD 2 0,
      a.getD 3 0, a.getD 5 0, a.getD 6 0]) ⟨d, hs⟩ (pos := pos) (by simpa using hR) (by simpa using h5)
      (by simpa using h6) (by simpa using hpos)
    simpa using this

end
end LeanVM.Guest.Functions.Whir
