/-
  Rv64mcFaithful.ProofF.Bus.Obligations.NewLen

  **`Bytecode::new`'s `len` is below `2^64`**, the conjunct `bc.len < 2 ^ 64` that `EvaluatePre` and
  `VerifyBusBalancePre` ask: `BytecodeAtH` gives only the word `len mod 2^64`, which `evaluate`'s size check (label
  19) compares with `1 << point.len()`. `newRust` keeps a word count, at most `16 * 2^30` by its own shape check, so
  `walk` gets the conjunct from `Bytecode::new`'s `some` arm and this lemma, with no memory reasoning.

  Why the conjunct is needed (`evaluate_len_cex`, a statement-level check, not a run): at `len = 2^64 + 1` and the
  empty point the header word is `1 = 1 << 0`, so by labels 14 to 19 the code takes the `Ok` path; `evaluateRust` is
  `none`, so `EvaluatePost` refuses every final state whose slot holds the `Ok` tag (the hypothesis `hok`); and this
  `bc` fails the new conjunct.

  ## Main results

  * `newRust_len_lt`
  * `evaluate_len_cex`
-/

import Rv64mcFaithful.ProofF.Bytecode.Evaluate.Defs

namespace Rv64mc.ProofF.Bus.Obligations

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open LeanVM.Parameters

/-- **A bytecode `Bytecode::new` built has `len < 2^64`**: its word count, `16 n` with `n ≤ 2^30`. -/
theorem newRust_len_lt {words : List (BitVec 64)} {bc : Model.BytecodeRust} (h : Model.newRust words = some bc) :
    bc.len < 2 ^ 64 := by
  unfold Model.newRust at h
  split at h
  · rename_i hv
    cases h
    simp only [Model.validEncodingRust, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨-, hl⟩, hn⟩, -⟩ := hv
    show words.length < 2 ^ 64
    rw [hl, Nat.shiftLeft_eq]
    omega
  · cases h

/-- **What `bc.len < 2 ^ 64` excludes**, checked on the statements (conditional on `hok`, not a machine run): at
`len = 2^64 + 1` and the empty point, the header word the size check reads is `1 << 0`, `evaluateRust` is `none`,
so `EvaluatePost` refuses every final state whose slot holds the `Ok` tag; and this `bc` fails the new conjunct. -/
theorem evaluate_len_cex (live : List Hole) (τ : Nat) (regs r' : Reg → Word) (m m' : MachineState)
    (hok : m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultE.tagOffset) =
      BitVec.ofNat 64 GenF.Layouts.ResultE.Ok.tag) :
    let bc : Model.BytecodeRust := ⟨2 ^ 64 + 1, [], []⟩
    BitVec.ofNat 64 bc.len = 1#64 <<< (BitVec.ofNat 64 ([] : List E).length &&& 63#64) ∧
      Model.evaluateRust bc [] = none ∧
      ¬ Bytecode.Evaluate.EvaluatePost bc [] live τ regs m r' m' ∧ ¬ bc.len < 2 ^ 64 := by
  refine ⟨by decide, by simp [Model.evaluateRust], ?_, by decide⟩
  rintro ⟨-, hr, -⟩
  have hn : Model.evaluateRust ⟨2 ^ 64 + 1, [], []⟩ [] = none := by simp [Model.evaluateRust]
  rw [hn] at hr
  obtain ⟨he, -⟩ := hr
  rw [he] at hok
  exact absurd hok (by decide)

/-- info: 'Rv64mc.ProofF.Bus.Obligations.newRust_len_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms newRust_len_lt

/-- info: 'Rv64mc.ProofF.Bus.Obligations.evaluate_len_cex' depends on axioms: [propext, Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms evaluate_len_cex

end Rv64mc.ProofF.Bus.Obligations
