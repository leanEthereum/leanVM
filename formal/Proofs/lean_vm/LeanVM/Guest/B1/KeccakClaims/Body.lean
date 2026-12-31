/-
  LeanVM.Guest.B1.KeccakClaims.Body

  `keccak_claims`' body as `vc` computes it.
-/

module

public import LeanVM.Guest.B1.Fs.Steps
public import LeanVM.Guest.B1.KeccakClaims.Weights
public import LeanVM.Core.Find
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.Pack.P13.Core
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.KernelRfl
import LeanVM.Core.Vc
import LeanVM.Facts.LayoutNumbers

/-!
# `keccak_claims`' condition

`keccak_claims(r_word, words, weights)` (`LeanVM/Guest/Program/`): per word place `p` it writes the
weight `kcPw rWord p` at `weights[p]` and reads the word at `words[p]`; it returns the input words'
sum `kcIn` and the output words' `kcOut`.

`vc` computes its condition; `KcCond` is that condition written with a recursive piece (`KcW` the
weights and words), which the kernel compares with the computed one (`kernel_rfl`,
`keccak_claims_cond`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- `n` word places from `p`: the weight `kcPw rWord p` written at `weights`, the word read at
`words`, after `acc`; then `k` of the words. -/
def KcW (rd : Reader) (words weights rWord : E) (k : List E → Prop) : ℕ → ℕ → List E → Prop
  | _, 0, acc => k acc
  | p, n + 1, acc => LoadHolds rd weights p (kcPw rWord p) ∧
      ∃ x, LoadHolds rd words p x ∧ KcW rd words weights rWord k (p + 1) n (acc ++ [x])

/-- **`keccak_claims`' condition**: the `nVirtualCols` word places under the challenge, then the input sum and
the output sum. -/
def KcCond (rd : Reader) (rWord words weights : E) (rets : List E) : Prop :=
  KcW rd words weights rWord (fun xs ↦ [kcIn rWord xs, kcOut rWord xs] = rets) 0 lit% nVirtualCols []

/-- **`keccak_claims`' relation is its condition.** -/
theorem keccak_claims_cond (rd : Reader) (rWord words weights : E) (rets : List E) :
    coreProgram.Rel rd fn_idx% «keccak_claims» [rWord, words, weights] rets ↔
      KcCond rd rWord words weights rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (j := idx% «keccak_claims») rfl)]
  vc [word_zero, word_one, word_y_sq]
  kernel_rfl

end
end LeanVM.Guest.B1.VerifySub
