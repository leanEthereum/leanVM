module

public import X86.Pilot.PolyEval
public import X86.Spec.CallFrame

/-!
# `multilinear::poly_eval` with its frame

`PolyEval`'s contract with what a caller needs besides the result: memory unchanged and `Saved` (`PostS`). The same
blocks and lemmas, the invariants carrying the callee-saved registers and DF.
-/

namespace X86.Pilot.PolyEvalFrame

open X86.Sym X86.Model X86.Code.F.Multilinear_poly_eval_b6010970
open X86.Pilot.PolyEval

@[expose] public section

section
variable [XHostV]

/-- The postcondition: `PolyEval.Post`, memory unchanged, the callee-saved registers kept. -/
def PostS (m m' : MachineData) : Prop := PolyEval.Post m m' ∧ m'.dmem = m.dmem ∧ Saved m m'

def InvS (k : Nat) (m : MachineData) (j : Nat) (st : MachineState) : Prop :=
  Inv k m j st ∧ (∀ r, calleeSaved r = true → st.data.regs.get64 r = m.regs.get64 r) ∧ st.data.df = m.df

omit [XHostV] in
/-- The callee-saved registers, from each of the six kept by a step. -/
theorem cs_of {d d' m : MachineData}
    (h : d'.regs.get64 .rbx = d.regs.get64 .rbx ∧ d'.regs.get64 .rbp = d.regs.get64 .rbp ∧
      d'.regs.get64 .r12 = d.regs.get64 .r12 ∧ d'.regs.get64 .r13 = d.regs.get64 .r13 ∧
      d'.regs.get64 .r14 = d.regs.get64 .r14 ∧ d'.regs.get64 .r15 = d.regs.get64 .r15)
    (hcs : ∀ r, calleeSaved r = true → d.regs.get64 r = m.regs.get64 r) :
    ∀ r, calleeSaved r = true → d'.regs.get64 r = m.regs.get64 r := by
  intro r hr
  have hm := calleeSaved_mem hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1.trans (hcs _ hr)
  · exact h2.trans (hcs _ hr)
  · exact h3.trans (hcs _ hr)
  · exact h4.trans (hcs _ hr)
  · exact h5.trans (hcs _ hr)
  · exact h6.trans (hcs _ hr)

def AtRetS (k : Nat) (m : MachineData) (st : MachineState) : Prop :=
  AtRet k m st ∧ (∀ r, calleeSaved r = true → st.data.regs.get64 r = m.regs.get64 r) ∧ st.data.df = m.df

end

end

end X86.Pilot.PolyEvalFrame
