module

public import ProverX64V3Clmul.BlockAcc
public import ProverX64V3Clmul.Pool.MleEvalPar.Tail
public import ProverAsm.FieldLanes64.Sites.E_313946
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics
import all ProverX64V3Clmul.BlockAcc

/-! # The row evaluation's reductions and product access no memory (x86-64) -/

namespace ProverX64V3Clmul.Pool.MleEvalPar

open NativeRustcX64

/-- An instruction on registers alone: its effects are its successor's. -/
local macro "no_mem" : tactic => `(tactic| (intro _ _ _ _ _ _ _ _ _ _ hk h; first | exact hk _ h | exact fun v ↦ hk _ (h v)))

public section

theorem tail_noMem [Kraken.Labels] : ∀ d ∈ tailProg, NoMem d := by
  intro d hd
  simp only [tailProg, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> no_mem

theorem e313946_noMem [Kraken.Labels] : ∀ d ∈ ProverAsm.FieldLanes64.Sites.E_313946.e313946Prog, NoMem d := by
  intro d hd
  simp only [ProverAsm.FieldLanes64.Sites.E_313946.e313946Prog, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> no_mem

end

end ProverX64V3Clmul.Pool.MleEvalPar
