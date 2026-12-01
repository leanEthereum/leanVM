/-
  Rv64mc.Proof.Layout.CloneFormsBudB

  `<Vec<Form> as Clone>::clone`'s budget (`FormSizeB.cloneFormsBudget`, read from memory) at a memory holding the
  Model's `Form`s is `BuildLayoutBudB.vfCost` of them: per `Form` its terms' block `40 len + 7` and per term its
  monomial's `8 len + 7`, and the result's block `24 n + 7`. So a caller that knows which `Form`s it clones (as
  `build_layout` does, from `Model.tablesRust`) bounds the budget by the Model's numbers (`BoolB1eFits`); so does
  `extend_trusted`'s per-source charge (`srcB_eq`) and their sum (`srcsB_eq`). `capStep_capB` is `capB_step` at
  `extend_trusted`'s post.

  ## Main results

  * `termsBudget_eq`, `formBudget_eq`, `formsBudget_eq`, `budget_eq`, `srcB_eq`, `srcsB_eq`, `capStep_capB`
-/

import Rv64mc.Proof.Layout.FormSizeB
import Rv64mc.Proof.Layout.SpecExtendFormVals
import Rv64mc.Proof.Layout.BuildLayoutBudB
import Rv64mc.Proof.Layout.ExtendTrustedBParts

namespace Rv64mc.Proof.Layout.CloneFormsBudB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Layout
open Rv64mc.Proof.Layout.FormSizeB
open Rv64mc.Proof.Layout.BuildLayoutBudB (formCost vfCost)
open Rv64mc.Proof.Layout.SpecExtendFormVals (formIn_parts)
open LeanVM.Protocol.Verifier (Form)
open LeanVM.Parameters (E)

/-- A sum over `range n` is a sum over a list of `n` elements whose terms agree. -/
theorem sum_range_eq {α : Type} {n : Nat} {g : Nat → Nat} {l : List α} {h : α → Nat} (hl : l.length = n)
    (hg : ∀ s (hs : s < l.length), g s = h l[s]) : ((List.range n).map g).sum = (l.map h).sum := by
  congr 1
  apply List.ext_getElem (by simp [hl])
  intro s h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact hg s (by simpa using h2)

/-- **The monomials' clones of a `Form`'s terms** are their Model lengths'. -/
theorem termsBudget_eq {lo hi a : Word} {m : MachineState} {f : Form} (h : FormIn lo hi m a f) :
    termsBudget m (vecPtr m a) (vecLen m a).toNat = (f.terms.map fun t => 8 * t.1.length + 7).sum := by
  obtain ⟨hl, -, hparts⟩ := formIn_parts h
  refine sum_range_eq hl.symm fun s hs => ?_
  obtain ⟨⟨q, cap, hv, -, -⟩, -⟩ := hparts s hs
  have := hv.len_le
  have := hv.cap_lt
  unfold monoBudget
  rw [hv.len_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **A `Form`'s clone** is its Model `formCost`. -/
theorem formBudget_eq {lo hi a : Word} {m : MachineState} {f : Form} (h : FormIn lo hi m a f) :
    formBudget m a = formCost f := by
  unfold formBudget formCost
  rw [termsBudget_eq h, (formIn_parts h).1]

/-- **The clones of `fs`, 24 bytes apart from `q`**, are their Model `formCost`s. -/
theorem formsBudget_eq {lo hi q : Word} {m : MachineState} {fs : List Form}
    (h : ElemsAt 24 (FormIn lo hi) m q fs) : formsBudget m q fs.length = (fs.map formCost).sum :=
  sum_range_eq rfl fun s hs => formBudget_eq (h.2 s hs)

/-- **`clone`'s budget** at a memory holding `fs` at `a1`, `a2 = fs.length`, is `vfCost fs`. -/
theorem budget_eq {lo hi : Word} {regs : Reg → Word} {m : MachineState} {fs : List Form}
    (h : ElemsAt 24 (FormIn lo hi) m (regs .x11) fs) (hn : (regs .x12).toNat = fs.length) :
    cloneFormsBudget regs m = vfCost fs := by
  unfold cloneFormsBudget vfCost
  rw [hn, formsBudget_eq h]

/-- **`extend_trusted`'s charge for one source** (`ExtendTrustedBParts.srcB`) at a memory holding `fs` in its
    buffer is `vfCost fs`. -/
theorem srcB_eq {lo hi s : Word} {m : MachineState} {fs : List Form}
    (h : ElemsAt 24 (FormIn lo hi) m (vecPtr m s) fs) (hn : (vecLen m s).toNat = fs.length) :
    ExtendTrustedBParts.srcB m s = vfCost fs := by
  unfold ExtendTrustedBParts.srcB vfCost
  rw [hn, formsBudget_eq h]

/-- **`extend_trusted`'s clones of all its sources** (`ExtendTrustedBParts.srcsB`), each source `i` a `Vec<Form>`
    holding `vs[i]`, are `Σ vfCost` of them. -/
theorem srcsB_eq {lo hi b : Word} {m : MachineState} {vs : List (List Form)}
    (h : ∀ i (hv : i < vs.length), ElemsAt 24 (FormIn lo hi) m (vecPtr m (b + BitVec.ofNat 64 (24 * i))) vs[i] ∧
      (vecLen m (b + BitVec.ofNat 64 (24 * i))).toNat = vs[i].length) :
    ExtendTrustedBParts.srcsB m b vs.length = (vs.map vfCost).sum :=
  sum_range_eq rfl fun s hs => srcB_eq (h s hs).1 (h s hs).2

/-- **`reserve`'s capacity step in `extend_trusted`'s post keeps `capB`** (`BuildLayoutBudB.capB_step`): from a
    capacity at most `capB k`, with the length and the count at most `56`, the capacity at return is at most
    `capB (k + 1)`. -/
theorem capStep_capB {regs : Reg → Word} {m : MachineState} {c : Word} {k : Nat}
    (hs : ExtendTrustedBParts.CapStep regs m c) (hc : (vecCap m (regs .x10)).toNat ≤ BuildLayoutBudB.capB k)
    (hl : (vecLen m (regs .x10)).toNat + ExtendTrustedT.cnt regs m ≤ 56) : c.toNat ≤ BuildLayoutBudB.capB (k + 1) := by
  unfold ExtendTrustedBParts.CapStep at hs
  exact BuildLayoutBudB.capB_step hs hc hl

end Rv64mc.Proof.Layout.CloneFormsBudB

/-- info: 'Rv64mc.Proof.Layout.CloneFormsBudB.budget_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.CloneFormsBudB.budget_eq
