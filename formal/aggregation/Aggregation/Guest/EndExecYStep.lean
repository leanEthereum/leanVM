/-
  Aggregation.Guest.EndExecYStep

  The tree track's step rule with the entries it pops: the entries done after a step are those
  before and those of the atoms the offset's hints consume.
-/

module

public import Aggregation.Guest.Bridge.StepRule

/-!
# The step rule with its entries

`stepD_of` is `Bridge.stepRule_at` without the move's kind, saying which entries the step pops: every
move past the atoms the offset's hints consume (`atPc_step`) is followed only by moves that pop
nothing, so the new state's entries done are the old ones and those atoms'. The hint track's cursor
(`EndExecY`) reads it.
-/

namespace LeanVM.Guest.Bridge

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Check (getF)

public section

variable {P : Core.Program} {rd : Reader} {Is : List Inst}
variable {prog : LeanIsaProgram} {κ : ℕ} {img : MemoryImage κ} {A : FnId → FnAl} {T : Tree}

/-- **The step rule with the entries it pops**: from a state of the track at `(pc, fp)`, its top
frame's jumps' cells read, a step to registers short of the final ones lands at registers of a
state of the track, reached by moves, whose entries done are the old ones and those of the atoms
the offset's hints consume, the flow ones compiling the flow hints at `pc` one for one. -/
theorem stepD_of (hP : ProgAl prog P A)
    (hIs : ∀ I ∈ Is, ∀ (i : ℕ) (k : Tree), I.t.kids[i]? = some k → ∃ J ∈ Is, J.t = k ∧ I.kidFps[i]? = some J.fp)
    {pc fp : ℕ} {done : List Pop} {e : Ent} {st : List Ent} {r' : Registers K}
    (h : RefOk P rd Is T (memOf img) (entOf A) (alOf A) pc fp (done, e :: st)) (hc : JumpCells img A e pc)
    (hstep : step prog img (regs pc fp) = some r') (hne' : r' ≠ Registers.final prog) :
    ∃ as : List Atom, List.Forall₂ (Pairs (A e.I.t.name).X) (as.filter flowAtom)
        ((((A e.I.t.name).d.2.2.lookup pc).getD []).filter isaFlowHint) ∧
      ∃ pc' fp' s', r' = regs pc' fp' ∧ Relation.ReflTransGen (Move P rd Is) (done, e :: st) s' ∧
        RefOk P rd Is T (memOf img) (entOf A) (alOf A) pc' fp' s' ∧
        s'.1 = done ++ as.flatMap (fun a ↦ a.pops rd e.σ) := by
  obtain ⟨as, hpair, pc', fp', s', hr, hm, hs', hd, -⟩ := stepRule_at hP hIs h hc hstep hne'
  exact ⟨as, hpair, pc', fp', s', hr, hm, hs', hd⟩

end

end LeanVM.Guest.Bridge
