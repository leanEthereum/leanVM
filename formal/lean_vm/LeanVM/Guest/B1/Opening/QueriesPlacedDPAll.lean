/-
  LeanVM.Guest.B1.Opening.QueriesPlacedDPAll

  Every deployed specialization of `opening_queries` is complete, placed, popping its positions'
  entries by a tree of exactly its words.
-/

module

import LeanVM.Guest.B1.Opening.QueriesPlacedDP
import LeanVM.Guest.B1.Opening.QueriesFns
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Opening.QueriesPlacedD1
public import LeanVM.Guest.B1.Opening.QueriesPlacedP

/-!
# `opening_queries`, `CompleteAtEP`, every specialization

`opening_queries_completeAtEPE`: every entry of `openingQueriesLoops` meets `OqCompleteDEPE` for a node predicate
holding at its nodes (`OqQ`), `opening_queries_completeAtEP`: `OqCompleteDEP`, the
certificates' frame runs fitting their frames (`Lift.RunsFit`) and holding one value a cell
(`RunsInj`). `oqLoop_true`, `oqMain_loop`, `oqFirst_loop`: its loop helper is a loop, the function
and `opening_first` are none.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-- A loop helper is a loop. -/
theorem oqLoop_true {loop : FnId} {fl : Fn} (hfl : coreProgram.find? loop = some fl) {A : List Stmt}
    {g : ℕ} (hbl : fl.body = A ⧺ oqNextT g loop) : coreProgram.loop loop = true := by
  rw [Program.loop_of_find? hfl, Fn.loop, hbl, Program.id_of_find? hfl]
  simp [oqNextT]

/-- The function, whose loop helper is another function, is no loop. -/
theorem oqMain_loop {s : Oq} {name loop first : FnId} {fm : Fn}
    (hfm : coreProgram.find? name = some fm) (hbm : fm.body = oqMainT s first loop)
    (hne : loop ≠ name) : coreProgram.loop name = false := by
  rw [Program.loop_of_find? hfm, Fn.loop, hbm, Program.id_of_find? hfm]
  simp [oqMainT, hne]

/-- `opening_first` is no loop. -/
theorem oqFirst_loop {s : Oq} {first : FnId} {row : List FnId} {ff : Fn}
    (hff : coreProgram.find? first = some ff) (hbf : ff.body = oqFirstT s row) :
    coreProgram.loop first = false := by
  rw [Program.loop_of_find? hff, Fn.loop, hbf]
  simp [oqFirstT, oqWalkT]

/-- No specialization is its own loop helper. -/
theorem oqLoop_ne : ∀ p ∈ openingQueriesLoops, p.2.1 ≠ p.1 := by decide

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **Every deployed `opening_queries` is `CompleteAtEPE`** for a node predicate holding at its nodes. -/
theorem opening_queries_completeAtEPE (fs : FnId → ℕ) (cert : FnId → V → ℕ)
    (hfit : Lift.RunsFit fs cert) (hinj : RunsInj cert) {Qn : FnId → Val → Prop}
    (hQn : ∀ p ∈ openingQueriesLoops, OqQ Qn p.2.2.2.oq p.1 p.2.1 p.2.2.1) :
    ∀ p ∈ openingQueriesLoops, OqCompleteDEPE fs cert p.1 p.2.1 p.2.2.1 p.2.2.2.oq Qn := by
  intro p hp
  obtain ⟨fm, fl, hfm, hpm, hbm, hfl, hpl, htail⟩ := oqFns_all p hp
  obtain ⟨hs, hb, hpd6, -, hpd24⟩ := oqSide_all p hp
  have hlm := oqMain_loop hfm hbm (oqLoop_ne p hp)
  have hpd : p.2.2.2.oq.pd = 6 * oqNpw p.2.2.2.oq := hpd6
  intro κ Lin N cd n odd z ecap eflags ecoefs equeries etabs zeros rounds slot tie qs eb rows sibs
    hκ _ hn hcd hodd hN hrl hzz hst hreg hmem
  rcases hb with hb0 | hb1
  · have hb0' : p.2.2.2.oq.base = 0 := hb0
    have hbl : fl.body = oqLoop0T p.2.2.2.oq p.2.1 := by
      unfold OqTail at htail
      rw [hb0] at htail
      exact htail
    obtain rfl : odd = 0 := by omega
    have hQ : oqCount 0 p.2.2.2.oq.base N = N := by rw [oqCount, hb0']; rfl
    rw [hQ] at hst hreg hmem
    have hB : oqBound fs p.1 p.2.1 p.2.2.2.oq.base N + oqRowsB fs p.2.2.1 p.2.2.2.oq.base z 0 N =
        fs p.1 + (N + 2) + (N * fs p.2.1 + fs (tailKey p.2.1)) := by
      rw [oqBound, oqRowsB, hb0']; rfl
    have hP : (fun _ : Reader ↦ oqPops p.2.2.2.oq z slot tie (oqQW qs rows sibs) 0 N) =
        fun _ ↦ (List.range N).flatMap (oqPosE p.2.2.2.oq slot tie (oqQW qs rows sibs)) := by
      funext _
      rw [oqPops, hb0']
      rfl
    rw [hB, hP]
    exact oqMain0_completeAtEP fs cert hfit hs hb0' hpd hpd24 hfm hpm hbm hlm hfl hpl hbl
      (oqLoop_true hfl hbl) (hQn p hp) hκ hn hcd hN hrl hst hreg hmem
  · have hb1' : p.2.2.2.oq.base = 1 := hb1
    obtain ⟨hbl, ff, hff, hpf, hbf⟩ : fl.body = oqLoop1T p.2.2.2.oq level0RowsFns p.2.1 ∧
        ∃ ff : Fn, coreProgram.find? p.2.2.1 = some ff ∧ ff.params = oqFirstParams ∧
          ff.body = oqFirstT p.2.2.2.oq level0RowFns := by
      unfold OqTail at htail
      rw [hb1] at htail
      exact htail
    have hf6 : p.2.2.2.oq.folds = 6 := by
      rcases hs with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · omega
    obtain ⟨hz, rfl, hzr⟩ := hzz hb1'
    have hQ : oqCount odd p.2.2.2.oq.base N = odd + 2 * N := by rw [oqCount, hb1']; rfl
    rw [hQ] at hst hreg hmem hzr
    have hB : oqBound fs p.1 p.2.1 p.2.2.2.oq.base N +
        oqRowsB fs p.2.2.1 p.2.2.2.oq.base z odd N =
        fs p.1 + (2 * N + 2) + (odd * (fs p.2.2.1 + fs (level0RowFns.getD z 1)) +
          (N * fs p.2.1 + fs (tailKey p.2.1) + N * fs (level0RowsFns.getD z 1))) := by
      rw [oqBound, oqRowsB, hb1']
      simp only [↓reduceIte]
      omega
    rw [hB]
    exact oqMain1_completeAtEP fs cert hfit hinj hb1' hf6 hpd hpd24 hfm hpm hbm hlm hfl hpl hbl
      (oqLoop_true hfl hbl) hff hpf hbf (oqFirst_loop hff hbf) (hQn p hp) hκ hn hcd (by omega) hN hrl hz hzr
      hst hreg hmem

/-- **Every deployed `opening_queries` is `CompleteAtEP`.** -/
theorem opening_queries_completeAtEP (fs : FnId → ℕ) (cert : FnId → V → ℕ)
    (hfit : Lift.RunsFit fs cert) (hinj : RunsInj cert) :
    ∀ p ∈ openingQueriesLoops, OqCompleteDEP fs cert p.1 p.2.1 p.2.2.1 p.2.2.2.oq := fun p hp ↦
  (opening_queries_completeAtEPE fs cert hfit hinj (fun _ _ ↦ oqQ_true) p hp).toDEP

end
end LeanVM.Guest.B1
