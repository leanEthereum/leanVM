/-
  Rv64mcFaithful.ProofF.Walk.Obligations.Complete

  **What `CompleteVerdict` needs of `main` beyond its contract**: a rejecting return is the Model's rejection
  (`MainC.reject`, from `MainPostC`'s two-sided verdict), and on a decodable input below `2^24` words `main` does not
  stop (`mainStopC_decodable`, from `Bool.lean`'s obligations, `not_heapStop` and `not_inputStop`), so it returns
  `mainVerdictRust`'s verdict.

  ## Main results

  * `MainC.reject`, `mainStopC_decodable`
-/

import Rv64mcFaithful.ProofF.Walk.Obligations.Bool

namespace Rv64mc.ProofF.Walk.Obligations

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters LeanVM.Protocol
  LeanVM.Protocol.Compile Rv64mc.ProofF.Main Rv64mc.MainDecode

/-- **A rejecting return is the Model's rejection** of the decoded input. -/
theorem MainC.reject {words : List Word} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word}
    {m' : MachineState} (hp : MainPostC words regs m r' m') (h1 : r' .x10 = 1) {bc : List K} {pi : Digest}
    {pf : Proof} (hd : decodeInput words = some (bc, pi, pf)) :
    Model.mainVerdictRust (bc.map BF64.toBitVec) (Model.digestBits pi) pf = false := by
  cases hv : Model.mainVerdictRust (bc.map BF64.toBitVec) (Model.digestBits pi) pf
  · rfl
  · have := hp.2.2 ⟨bc, pi, pf, hd, hv⟩
    rw [h1] at this
    exact absurd this (by decide)

/-- **`main` does not stop on a decodable input** below `2^24` words, under `Bool.lean`'s obligations. -/
theorem mainStopC_decodable (hnf : WalkNoFailObligation) (hb : WalkBudgetObligation) {env : EnvH}
    (hg : AllocEnv.Guest env.alloc) {words : List Word} {v : List K × Digest × Proof}
    (hd : decodeInput words = some v) (hlen : words.length < maxDecodeWords) {regs : Reg → Word} {m : MachineState}
    {r' : Reg → Word} {m' : MachineState} : ¬ MainStopC env words regs m r' m' := by
  rintro ((hs | hs) | hs)
  · exact not_heapStop hg hd hlen hs
  · exact not_inputStop hd hs
  · exact not_walkStopAt hnf hb hlen hs

/--
info: 'Rv64mc.ProofF.Walk.Obligations.MainC.reject' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms MainC.reject

end Rv64mc.ProofF.Walk.Obligations
