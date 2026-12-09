/-
  LeanVM.Guest.B1.Whir.OsKNodeG

  `open_stacked`'s node `KNode` at the guest's token values, its decoration's clauses local to the node, and the
  tree predicate its completeness carries.
-/

module

public import LeanVM.Guest.B1.Whir.OsKNode
public import LeanVM.Guest.B1.Whir.OsKeccakRun
public import LeanVM.Guest.CoreMode.Fam.RefKinds

/-!
# At the guest's token values

At every size, `open_stacked__L{m}`'s token parameter is `1` alone, its signature returns no token, and no atom of
its body reads a token value as data or writes one by a copy or a load (`OsKinds`): one kernel check over the sizes'
bodies (`osKinds_check`). Then `open_stacked_knodeG` and `open_stacked_kspec_localG` are `open_stacked_knode` and
`open_stacked_kspec_local` at the guest's token values and return kinds.

`OsKNodeT`: on an accepting run of the stacked opening from `S`, every node of `open_stacked__L{μ - 20}` in a tree is
`KNode` at the guest's token values on every decoration naming the run's sponges (`OsSp`, at `lvSp`): what
`open_stacked`'s completeness carries (`Whir/CRecHosOs`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.EndExec

@[expose] public section

/-- **The sizes' token facts**: parameter `1` the only token one, no token returned, no atom reading one as data or
writing one by a copy or a load. -/
theorem osKinds_check : ((List.range 11).all fun m ↦
    ((List.range 9).all fun i ↦ !guestTk (openStackedName m) (.n i) || i == 1) &&
      sgR (EndExec.sigOf (openStackedName m)) == 0 &&
      (coreProgram.find? (openStackedName m)).all fun fn ↦
        Stmt.atomsAll (osAtomOk (guestTk (openStackedName m))) fn.body) = true := by
  decide +kernel

/-- **`open_stacked__L{m}`'s static token facts** at the guest's token values and return kinds. -/
theorem osKinds_guest {m : ℕ} (hm : m < ligNSizes) : OsKinds guestTk guestTr m := by
  have h := List.all_eq_true.mp osKinds_check m (List.mem_range.mpr hm)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hp, hr⟩, hb⟩ := h
  refine ⟨fun i hi ht ↦ ?_, fun i ↦ ?_, fun fn hf ↦ ?_⟩
  · have := List.all_eq_true.mp hp i (List.mem_range.mpr hi)
    simpa [ht] using this
  · simp only [guestTr, trOf, trS, hr, Nat.zero_testBit]
  · rw [hf] at hb
    exact hb

/-- **`open_stacked__L{m}` is `KNode` at the guest's token values** on a decoration naming the sponges of its sites
at the rate `ri`'s levels, its sites' words their sponges'. -/
theorem open_stacked_knodeG {m ri : ℕ} (hm : m < ligNSizes) {A0 : KeccakState} {D : ℕ → OsLvSp} {σ : Val}
    {sp : V → KeccakState} (hd : ∀ x ∈ osSites (osCfgR m ri) A0 D, PermD σ x)
    (hsp : OsSp sp (osCfgR m ri) A0 D) :
    KNode coreProgram guestTk (openStackedName m) σ sp [] :=
  open_stacked_knode coreProgram_keccakKinds hm (osKinds_guest hm).2.2 hd hsp

/-- **`open_stacked`'s clauses of `Tree.KSpec` local to its node**, at the guest's token values. -/
theorem open_stacked_kspec_localG {m : ℕ} (hm : m < ligNSizes) {c : OsCfg} {A0 : KeccakState} {D : ℕ → OsLvSp}
    {sp : V → KeccakState} (hsp : OsSp sp c A0 D) {H : K → KeccakState} {ins outs : ℕ → KeccakState}
    (hins : ins 1 = A0) {σ : Val} {fn : Fn} {es : List Ev} {vs : List V}
    (hf : coreProgram.find? (openStackedName m) = some fn) (hw : walk σ fn.body = .ret es vs) :
    (∀ i p, fn.params[i]? = some p → guestTk (openStackedName m) p = true → sp p = ins i) ∧
      (∀ i p, vs[i]? = some p → guestTk (openStackedName m) p = true → sp p = outs i) ∧
      (∀ x y, Ev.atom (.copy x y) ∈ es → guestTk (openStackedName m) x = true → sp x = sp y) ∧
      (∀ x p off, Ev.atom (.load x p off) ∈ es → guestTk (openStackedName m) x = true →
        sp x = H ((σ p).limb 0 * addressOfIndex off)) :=
  open_stacked_kspec_local coreProgram_tokTyped hm (osKinds_guest hm) hsp hins hf hw

/-- **`open_stacked`'s nodes `KNode`**, on an accepting run of the stacked opening from `S`: every node of
`open_stacked__L{μ - 20}` in `t` is `KNode` at the guest's token values on every decoration naming the run's sponges
at its sites. -/
def OsKNodeT (μ r lanes : ℕ) (target : E) (S : KeccakState) (root : Digest256) (xs : List E)
    (os : List (List Compile.Opening)) (w : WhirEnd) (t : Memory.Tree) : Prop :=
  ∃ cfg Ls, HonRun μ r lanes target S root xs os w cfg Ls ∧
    t.Every fun f σ ↦ f = openName μ → ∀ sp, OsSp sp (osCfgR (μ - minOpenLog) (r - 1)) S (lvSp μ Ls) →
      KNode coreProgram guestTk f σ sp []

end
end LeanVM.Guest.B1.Whir
