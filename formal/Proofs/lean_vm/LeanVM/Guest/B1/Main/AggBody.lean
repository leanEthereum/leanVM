/-
  LeanVM.Guest.B1.Main.AggBody

  `aggregate_claims`' body as `vc` computes it, its hints' cells named, and the facts its seed
  gives.
-/

module

public import LeanVM.Guest.B1.Main.AggAbsorb
public import LeanVM.Guest.B1.Sumcheck.MeaningP
public import LeanVM.Guest.Batch.Def
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.aggregate_claims
import LeanVM.Guest.Value.KeccakConst
import LeanVM.Core.Value.Tower
import LeanVM.Guest.B1.Common.MemSize
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.B1.Common.Find
import LeanVM.Core.Vc
import LeanVM.KernelRfl
import Mathlib.Tactic.FinCases

/-!
# `aggregate_claims`' body

`aggregate_claims(n_children_g, child_pi, child_fresh, child_carried, defer_stmt)`
(`LeanVM/Guest/Program/`). `aggFn` is the function with its two hints' cells, the buffer
`bc_sumcheck_msgs` and `bc_star_hint`, as two more parameters, so that its condition names them:
`agg_iff` (`vc`, then the kernel compares the computed condition with `AggV`):

* the seed: the permutation of the label digest's two cells, then zeros, its state written whole
  (`seedState`), the address of its run stored in row `0` of the absorbing table (`fs_store`);
  `seedState_eq`: it is `Batch.batchSeed`;
* row `0`'s rate cells (the count and three zeros, `fs_pack_cell`) and the guarded loop
  `aggregate_claims_loop0`;
* the last row (`AggRowV`): its waiting cells permuted over the five words loaded through its
  pointer;
* `λ = cell₀ + y²·cell₁` of that permutation (`challenge_from_state`), record `0` of `bc_chain`,
  the guarded loop `aggregate_claims_loop1`, `batch_sumcheck__L23` from the address of that
  permutation's run on the rounds at `bc_sumcheck_msgs` (`AggTailV`), `1 +` each coordinate of the
  point (`PtV`), the guarded loop `aggregate_claims_loop2`, the check that the final claim is the
  hint times the weight, and the claim written at `defer_stmt` (`AggWV`, `DstV`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest
open LeanVM.Core.Value.Keccak (cellsOfState stateOfCells)

@[expose] public section

/-- `aggregate_claims` with its hints' cells `bc_sumcheck_msgs` and `bc_star_hint` as two more
parameters. -/
noncomputable def aggFn : Fn :=
  { fn% «aggregate_claims» with
    params := (fn% «aggregate_claims»).params ++
      [.n (val% «aggregate_claims» "bc_msgs"), .n (val% «aggregate_claims» "bytecode_star")] }

/-- The seed's thirteen cells: the batching label digest's two cells, then zeros. -/
def seedWords : List E :=
  [word 3225554803577962359 10440387594429029835, word 3141269080130101615 2858618447650156248,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The state the seed's permutation writes (`keccak_cells(..., final=0)`, the state written
whole). -/
def seedState : KeccakState := keccakF1600 (stateOfCells (cellsOf seedWords) false)

/-- The last absorbing row at `P` permuted (its pointer, its eight cells, the five words loaded
through the pointer), its state given to `K`. -/
def AggRowV (rd : Reader) (P : E) (K : KeccakState → Prop) : Prop :=
  ∃ q, LoadHolds rd P 0 q ∧
  ∃ r0, LoadHolds rd P 1 r0 ∧ ∃ r1, LoadHolds rd P 2 r1 ∧
  ∃ r2, LoadHolds rd P 3 r2 ∧ ∃ r3, LoadHolds rd P 4 r3 ∧
  ∃ r4, LoadHolds rd P 5 r4 ∧ ∃ r5, LoadHolds rd P 6 r5 ∧
  ∃ r6, LoadHolds rd P 7 r6 ∧ ∃ r7, LoadHolds rd P 8 r7 ∧
  PermFrom rd q [r0, r1, r2, r3, r4, r5, r6, r7] none K

/-- The challenge `challenge_from_state` reads off a state: `cell₀ + y²·cell₁`. -/
def lamOf (N : KeccakState) : E := cellsOfState N false 0 + y * y * cellsOfState N false 1

/-- `n` coordinates from `k`: the point's word at `pt` and `1 +` it at `pt1`, then `K`. -/
def PtV (rd : Reader) (pt pt1 : E) (K : Prop) : ℕ → ℕ → Prop
  | _, 0 => K
  | k, n + 1 => ∃ a, LoadHolds rd pt k a ∧ LoadHolds rd pt1 k (1 + a) ∧ PtV rd pt pt1 K (k + 1) n

/-- `n` words from `k` copied from `pt` to `dst`, then `K`. -/
def DstV (rd : Reader) (pt dst : E) (K : Prop) : ℕ → ℕ → Prop
  | _, 0 => K
  | k, n + 1 => ∃ a, LoadHolds rd pt k a ∧ LoadHolds rd dst k a ∧ DstV rd pt dst K (k + 1) n

/-- The weights: `w[0] = 0`, the guarded loop `aggregate_claims_loop2`, the final claim `fin` the
hint `s` times `w` at `ncg`, then the claim written at `dst`. -/
def AggWV (rd : Reader) (ncg dst pt pt1 ch lf lc lam s fin : E) (rets : List E) : Prop :=
  ∃ w, LoadHolds rd w 0 0 ∧ IsInK (1 + ncg) ∧
    (1 + ncg ≠ 0 → coreProgram.Rel rd fn_idx% «aggregate_claims_loop2» [1, ncg, lf, lc, pt1, ch, w, lam] []) ∧
    ∃ x, LoadHolds rd (w * ncg) 0 x ∧ fin + s * x = 0 ∧
      DstV rd pt dst (LoadHolds rd dst 23 s ∧ [] = rets) 0 23

/-- After the last row's permutation `N`: record `0` of `bc_chain` (`ch`), the guarded loop
`aggregate_claims_loop1` on `λ = lamOf N`, `batch_sumcheck__L23` from the address of `N`'s run
(`fs_ptr`) on the rounds at `msgs`, the point plus one, the weights. -/
def AggTailV (rd : Reader) (ncg dst msgs s lf lc : E) (N : KeccakState) (rets : List E) : Prop :=
  ∃ ch, LoadHolds rd ch 0 1 ∧ LoadHolds rd ch 1 0 ∧ IsInK (1 + ncg) ∧
    (1 + ncg ≠ 0 → coreProgram.Rel rd fn_idx% «aggregate_claims_loop1» [1, ncg, ch, lf, lc,
      lamOf N * lamOf N, lamOf N] []) ∧
    ∃ run, LoadHolds rd (ch * (ncg * ncg)) 1 run ∧ RetRun rd N fun p ↦
    ∃ pt t' fin, coreProgram.Rel rd fn_idx% «batch_sumcheck__L23» [p, msgs, run, pt] [t', fin] ∧
    ∃ a, LoadHolds rd pt 0 a ∧ ∃ pt1, LoadHolds rd pt1 0 (1 + a) ∧
      PtV rd pt pt1 (AggWV rd ncg dst pt pt1 ch lf lc (lamOf N) s fin rets) 1 22

/-- **`aggregate_claims`' condition**, its hints' cells `msgs` and `s`: the seed's cells' top limbs
zero, its run's address (`fs_store`), row `0` of the absorbing table, the guarded loop `aggregate_claims_loop0`, the last
row's permutation, the tail. -/
def AggV (rd : Reader) (ncg cpi cf cc dst msgs s : E) (rets : List E) : Prop :=
  readsEven (seedWords.take 8) (seedWords.drop 8) <| RetRun rd seedState fun q ↦
  ∃ ab, LoadHolds rd ab 0 q ∧ LoadHolds rd ab 1 ncg ∧ LoadHolds rd ab 2 (word 0 1) ∧
    LoadHolds rd ab 3 0 ∧ LoadHolds rd ab 4 (word 0 1) ∧ LoadHolds rd ab 5 0 ∧
    LoadHolds rd ab 6 (word 0 1) ∧ LoadHolds rd ab 7 0 ∧ LoadHolds rd ab 8 (word 0 1) ∧
    IsInK (1 + ncg) ∧ ∃ lf lc,
      (1 + ncg ≠ 0 → coreProgram.Rel rd fn_idx% «aggregate_claims_loop0» [1, ncg, ab, cf, lf, cc, lc, cpi] []) ∧
      AggRowV rd (ab * p9 ncg) fun N ↦ AggTailV rd ncg dst msgs s lf lc N rets

/-- **`aggregate_claims`' body is its condition.** -/
theorem agg_iff (rd : Reader) (ncg cpi cf cc dst msgs s : E) (rets : List E) :
    aggFn.Sem (coreProgram.Rel rd) rd [ncg, cpi, cf, cc, dst, msgs, s] rets ↔
      AggV rd ncg cpi cf cc dst msgs s rets := by
  unfold aggFn
  vc [B1.word_gen, word_zero, word_one, word_y_sq]
  kernel_rfl

/-! ## The seed -/

variable {rd : Reader}

/-- **The seed's permutation writes the batching seed**: the label digest's two cells, then
zeros, hold `seedInput` of the digest and a zero public input. -/
theorem seedState_eq : seedState = Batch.batchSeed := by
  rw [Batch.batchSeed, Keccak.keccak256_batchLabel, seedState]
  congr 1

/-! ## The point and the claim written -/

/-- **The point plus one**: from `k`, each coordinate's word at `pt` and `1 +` it at `pt1`. -/
theorem ptV_sound {pt pt1 : E} {Q : Prop} : ∀ {k n : ℕ}, PtV rd pt pt1 Q k n →
    (∀ i < n, ∃ a, LoadHolds rd pt (k + i) a ∧ LoadHolds rd pt1 (k + i) (1 + a)) ∧ Q
  | _, 0, h => ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), h⟩
  | k, n + 1, ⟨a, h1, h2, h⟩ => by
    obtain ⟨hs, hQ⟩ := ptV_sound h
    refine ⟨fun i hi ↦ ?_, hQ⟩
    rcases i with _ | i
    · exact ⟨a, h1, h2⟩
    · obtain ⟨b, hb1, hb2⟩ := hs i (by omega)
      rw [show k + (i + 1) = k + 1 + i by omega]
      exact ⟨b, hb1, hb2⟩

/-- **The words copied**: from `k`, each word at `pt` is the one at `dst`. -/
theorem dstV_sound {pt dst : E} {Q : Prop} : ∀ {k n : ℕ}, DstV rd pt dst Q k n →
    (∀ i < n, ∃ a, LoadHolds rd pt (k + i) a ∧ LoadHolds rd dst (k + i) a) ∧ Q
  | _, 0, h => ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), h⟩
  | k, n + 1, ⟨a, h1, h2, h⟩ => by
    obtain ⟨hs, hQ⟩ := dstV_sound h
    refine ⟨fun i hi ↦ ?_, hQ⟩
    rcases i with _ | i
    · exact ⟨a, h1, h2⟩
    · obtain ⟨b, hb1, hb2⟩ := hs i (by omega)
      rw [show k + (i + 1) = k + 1 + i by omega]
      exact ⟨b, hb1, hb2⟩

end
end LeanVM.Guest.B1.Main
