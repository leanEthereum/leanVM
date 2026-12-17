/-
  LeanVM.Guest.B1.KeccakClaims.Body

  `keccak_claims`' body as `vc` computes it.
-/

module

public import LeanVM.Guest.B1.Fs.Steps
public import LeanVM.Guest.B1.KeccakClaims.Weights
public import LeanVM.Guest.CoreFind
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.Pack.P13.Core
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.KernelRfl
import LeanVM.Guest.Vc

/-!
# `keccak_claims`' condition

`keccak_claims(fs0, words, weights)` (`guests/lean_ethereum.py`) squeezes `keccakWordBits`
challenges, each a permutation over the zero rate (`squeeze(sp, no_rate, 0)`, the first from the
five words loaded through `fs0`), each `challenge_from_state` of its output, stores them in its `HeapBuf` `r_w` and reads them back; per word
place `p` it writes the weight `kcWt` at `weights[p]` and reads the word at `words[p]`; it returns
the last permutation's run, the input words' sum `kcIn` and the output words' `kcOut`.

`vc` computes its condition; `KcCond` is that condition written with recursive pieces (`KcSq` the
squeezes, `KcLd` the challenges read back, `KcW` the weights and words), which the kernel compares
with the computed one (`kernel_rfl`, `keccak_claims_cond`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- A state's challenge as `vc` computes `challenge_from_state`: cell `0` plus `y²` times cell `1`
(`Keccak.challengeOf_cells`). -/
abbrev kcCh (S : KeccakState) : E := cellsOfState S false 0 + y * y * cellsOfState S false 1

/-- `n` squeezes from the state `S`, the challenges stored at `rw` from offset `i`: each a
permutation over the zero rate, its challenge stored; then `k` of the last state. -/
def KcSq (rd : Reader) (fs0 rw : E) (k : KeccakState → Prop) : ℕ → ℕ → KeccakState → Prop
  | _, 0, S => k S
  | i, n + 1, S => PermFrom rd fs0 (tagRate []) (some S) fun S' ↦
      LoadHolds rd rw i (kcCh S') ∧ KcSq rd fs0 rw k (i + 1) n S'

/-- `n` loads through `p` from offset `i`, their words after `acc`; then `k` of them all. -/
def KcLd (rd : Reader) (p : E) (k : List E → Prop) : ℕ → ℕ → List E → Prop
  | _, 0, acc => k acc
  | i, n + 1, acc => ∃ x, LoadHolds rd p i x ∧ KcLd rd p k (i + 1) n (acc ++ [x])

/-- `n` word places from `p`: the weight `kcWt rs` written at `weights`, the word read at `words`,
after `acc`; then `k` of the words. -/
def KcW (rd : Reader) (words weights : E) (rs : List E) (k : List E → Prop) : ℕ → ℕ → List E → Prop
  | _, 0, acc => k acc
  | p, n + 1, acc => LoadHolds rd weights p (kcWt rs p) ∧
      ∃ x, LoadHolds rd words p x ∧ KcW rd words weights rs k (p + 1) n (acc ++ [x])

/-- **`keccak_claims`' condition**: the first squeeze from the words loaded through `fs0`, the
`HeapBuf` `rw` its challenge's place, the six squeezes after it, the challenges read back, the
`63` word places, then the returned run, the input sum and the output sum. -/
def KcCond (rd : Reader) (fs0 words weights : E) (rets : List E) : Prop :=
  PermFrom rd fs0 (tagRate []) none fun S1 ↦ ∃ rw, LoadHolds rd rw 0 (kcCh S1) ∧
    KcSq rd fs0 rw (fun S ↦ KcLd rd rw (fun rs ↦ KcW rd words weights rs
      (fun xs ↦ RetRun rd S fun x ↦ [x, kcIn rs xs, kcOut rs xs] = rets) 0 63 []) 0 7 []) 1 6 S1

/-- **`keccak_claims`' relation is its condition.** -/
theorem keccak_claims_cond (rd : Reader) (fs0 words weights : E) (rets : List E) :
    coreProgram.Rel rd fn_idx% «keccak_claims» [fs0, words, weights] rets ↔
      KcCond rd fs0 words weights rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (j := idx% «keccak_claims») rfl)]
  vc [word_zero, word_one, word_y_sq]
  kernel_rfl

end
end LeanVM.Guest.B1.VerifySub
