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

`keccak_claims(fs0, words, weights)` (`LeanVM/Guest/Program/`) squeezes one challenge `rWord`, a
permutation over the zero rate (`squeeze(sp, no_rate, 0)`, from the five words loaded through
`fs0`), `challenge_from_state` of its output; per word place `p` it writes the weight `kcPw rWord p` at
`weights[p]` and reads the word at `words[p]`; it returns the permutation's run, the input words'
sum `kcIn` and the output words' `kcOut`.

`vc` computes its condition; `KcCond` is that condition written with a recursive piece (`KcW` the
weights and words), which the kernel compares with the computed one (`kernel_rfl`,
`keccak_claims_cond`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- A state's challenge as `vc` computes `challenge_from_state`: cell `0` plus `y²` times cell `1`
(`Keccak.challengeOf_cells`). -/
abbrev kcCh (S : KeccakState) : E := cellsOfState S false 0 + y * y * cellsOfState S false 1

/-- `n` word places from `p`: the weight `kcPw rWord p` written at `weights`, the word read at
`words`, after `acc`; then `k` of the words. -/
def KcW (rd : Reader) (words weights rWord : E) (k : List E → Prop) : ℕ → ℕ → List E → Prop
  | _, 0, acc => k acc
  | p, n + 1, acc => LoadHolds rd weights p (kcPw rWord p) ∧
      ∃ x, LoadHolds rd words p x ∧ KcW rd words weights rWord k (p + 1) n (acc ++ [x])

/-- **`keccak_claims`' condition**: the squeeze from the words loaded through `fs0`, the `nVirtualCols`
word places under its challenge, then the returned run, the input sum and the output sum. -/
def KcCond (rd : Reader) (fs0 words weights : E) (rets : List E) : Prop :=
  PermFrom rd fs0 (tagRate []) none fun S ↦ KcW rd words weights (kcCh S)
    (fun xs ↦ RetRun rd S fun x ↦ [x, kcIn (kcCh S) xs, kcOut (kcCh S) xs] = rets)
    0 lit% nVirtualCols []

/-- **`keccak_claims`' relation is its condition.** -/
theorem keccak_claims_cond (rd : Reader) (fs0 words weights : E) (rets : List E) :
    coreProgram.Rel rd fn_idx% «keccak_claims» [fs0, words, weights] rets ↔
      KcCond rd fs0 words weights rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (j := idx% «keccak_claims») rfl)]
  vc [word_zero, word_one, word_y_sq]
  kernel_rfl

end
end LeanVM.Guest.B1.VerifySub
