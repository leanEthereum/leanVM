/-
  Guest.Functions.Eq.MeaningP

  The interface of the function level's multilinear primitives: what each computes, and the statement that its
  core IR computes it.
-/

module

public import Guest.Functions.Common.Basic
public import Guest.Data.NameStrings

/-!
# Multilinear primitives: meanings (TRIAGE G #25-29)

For each function of the guest (`lean_ethereum.py`, G below) its meaning
on its argument and return words, and `…_Spec`, the statement that its core IR relation is that
meaning (proved as `…_holds`). The inline helpers `eqtree`, `eqtree_frame`
 have no core function of their own; their expansions are templates (`eqtreeT` in
`Functions/Eq/EqTree.lean`, `eqfT` in `Functions/KeccakGkr/EqFrame.lean`).

| function | meaning |
| --- | --- |
| `eq_prefix_run__L{n}` | `chain[j] = seed · Π_{k<j} (a_k + b1_k)`, `j ≤ n` |
| `eq_prefix_chain` | `count = g^n`, `n < 41`, and `eq_prefix_run__L{n}` |
| `plus_one_run__L{n}` | `out[k] = 1 + src[k]`, `k < n` |
| `rs_eq_rows__L{n}` | one row of `ringWeight`'s products over `n ≤ 8` coordinates |
| `rs_eq_run` | the rows of `ringWeight`'s products, eight coordinates a row |
| `fold_final_msg__L{n}` | `multilinearEval` |

With `b1_k = 1 + b_k`, `a_k + b1_k` is the factor `1 + a_k + b_k` of `eqEval`.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
  Common.Parameters

@[expose] public section

/-! ## `eq_prefix_run`, `eq_prefix_chain` (TRIAGE #25, #26) -/

/-- The prefix product `seed · Π_{k<j} (as[k] + bs[k])`, left to right. -/
def prefixProd (seed : E) (as bs : List E) (j : ℕ) : E :=
  (List.zipWith (· + ·) (as.take j) (bs.take j)).foldl (· * ·) seed

/-- The words at `a`, `b1` below `n` and the prefix products at `chain`, `j ≤ n`. -/
def EqPrefix (rd : Reader) (chain seed a b1 : E) (n : ℕ) : Prop :=
  ∃ as bs : List E, as.length = n ∧ bs.length = n ∧ ReadsAt rd a as ∧ ReadsAt rd b1 bs ∧
    ∀ j ≤ n, LoadHolds rd chain j (prefixProd seed as bs j)

/-- **`eq_prefix_run(chain, seed, a, b1, n)`**: the prefix products; it returns `0`. -/
def MeaningEqPrefixRun (n : ℕ) (rd : Reader) : List E → List E → Prop
  | [chain, seed, a, b1], rets => EqPrefix rd chain seed a b1 n ∧ rets = [0]
  | _, _ => False

/-- The specializations' indices, `eq_prefix_run__L{n}`, `n ≤ 40` (`eq_prefix_chain`'s dispatch
list). -/
def eqPrefixRunNames : List FnId :=
    [fn_idx% «eq_prefix_run__L0», fn_idx% «eq_prefix_run__L1», fn_idx% «eq_prefix_run__L2», fn_idx% «eq_prefix_run__L3»,
      fn_idx% «eq_prefix_run__L4», fn_idx% «eq_prefix_run__L5», fn_idx% «eq_prefix_run__L6», fn_idx% «eq_prefix_run__L7»,
      fn_idx% «eq_prefix_run__L8», fn_idx% «eq_prefix_run__L9», fn_idx% «eq_prefix_run__L10», fn_idx% «eq_prefix_run__L11»,
      fn_idx% «eq_prefix_run__L12», fn_idx% «eq_prefix_run__L13», fn_idx% «eq_prefix_run__L14», fn_idx% «eq_prefix_run__L15»,
      fn_idx% «eq_prefix_run__L16», fn_idx% «eq_prefix_run__L17», fn_idx% «eq_prefix_run__L18», fn_idx% «eq_prefix_run__L19»,
      fn_idx% «eq_prefix_run__L20», fn_idx% «eq_prefix_run__L21», fn_idx% «eq_prefix_run__L22», fn_idx% «eq_prefix_run__L23»,
      fn_idx% «eq_prefix_run__L24», fn_idx% «eq_prefix_run__L25», fn_idx% «eq_prefix_run__L26», fn_idx% «eq_prefix_run__L27»,
      fn_idx% «eq_prefix_run__L28», fn_idx% «eq_prefix_run__L29», fn_idx% «eq_prefix_run__L30», fn_idx% «eq_prefix_run__L31»,
      fn_idx% «eq_prefix_run__L32», fn_idx% «eq_prefix_run__L33», fn_idx% «eq_prefix_run__L34», fn_idx% «eq_prefix_run__L35»,
      fn_idx% «eq_prefix_run__L36», fn_idx% «eq_prefix_run__L37», fn_idx% «eq_prefix_run__L38», fn_idx% «eq_prefix_run__L39»,
      fn_idx% «eq_prefix_run__L40»]

/-- `eq_prefix_run__L{n}`'s core IR is its meaning, `n ≤ 40`. -/
def eq_prefix_run_SpecP (P : Program) : Prop :=
  ∀ n ≤ 40, ∀ (rd : Reader) (args rets : List E),
    P.Rel rd (eqPrefixRunNames.getD n 0) args rets ↔
      MeaningEqPrefixRun n rd args rets

/-- **`eq_prefix_chain(chain, seed, a, b1, count_g)`**: `count_g = g^n` with `n < 41`
(`assert log(count_g) < EQ_CHAIN_ARMS`, its range check's memory facts kept), and the prefix
products up to `n`. -/
def MeaningEqPrefixChain (rd : Reader) : List E → List E → Prop
  | [chain, seed, a, b1, cg], rets =>
      rets = [] ∧ RangeChecked rd cg (gen ^ 40) ∧ ∃ n < 41, cg = gen ^ n ∧ EqPrefix rd chain seed a b1 n
  | _, _ => False

/-- `eq_prefix_chain`'s core IR is its meaning. -/
def eq_prefix_chain_SpecP (P : Program) : Prop :=
  ∀ (rd : Reader) (args rets : List E),
    P.Rel rd fn_idx% «eq_prefix_chain» args rets ↔ MeaningEqPrefixChain rd args rets

/-! ## `plus_one_run` (TRIAGE #27) -/

/-- **`plus_one_run(out, src, n)`**: `out[k] = 1 + src[k]`, `k < n`; it returns `0`. -/
def MeaningPlusOneRun (n : ℕ) (rd : Reader) : List E → List E → Prop
  | [out, src], rets => (∃ xs : List E, xs.length = n ∧ ReadsAt rd src xs ∧
      ReadsAt rd out (xs.map (1 + ·))) ∧ rets = [0]
  | _, _ => False

/-- The specializations' names, `plus_one_run__L{n}`, `n ≤ 33`. -/
def plusOneRunNames : List FnId :=
    [fn_idx% «plus_one_run__L0», fn_idx% «plus_one_run__L1», fn_idx% «plus_one_run__L2», fn_idx% «plus_one_run__L3»,
      fn_idx% «plus_one_run__L4», fn_idx% «plus_one_run__L5», fn_idx% «plus_one_run__L6», fn_idx% «plus_one_run__L7»,
      fn_idx% «plus_one_run__L8», fn_idx% «plus_one_run__L9», fn_idx% «plus_one_run__L10», fn_idx% «plus_one_run__L11»,
      fn_idx% «plus_one_run__L12», fn_idx% «plus_one_run__L13», fn_idx% «plus_one_run__L14», fn_idx% «plus_one_run__L15»,
      fn_idx% «plus_one_run__L16», fn_idx% «plus_one_run__L17», fn_idx% «plus_one_run__L18», fn_idx% «plus_one_run__L19»,
      fn_idx% «plus_one_run__L20», fn_idx% «plus_one_run__L21», fn_idx% «plus_one_run__L22», fn_idx% «plus_one_run__L23»,
      fn_idx% «plus_one_run__L24», fn_idx% «plus_one_run__L25», fn_idx% «plus_one_run__L26», fn_idx% «plus_one_run__L27»,
      fn_idx% «plus_one_run__L28», fn_idx% «plus_one_run__L29», fn_idx% «plus_one_run__L30», fn_idx% «plus_one_run__L31»,
      fn_idx% «plus_one_run__L32», fn_idx% «plus_one_run__L33»]

/-- `plus_one_run__L{n}`'s core IR is its meaning, `n ≤ 33`. -/
def plus_one_run_SpecP (P : Program) : Prop :=
  ∀ n ≤ 33, ∀ (rd : Reader) (args rets : List E),
    P.Rel rd (plusOneRunNames.getD n 0) args rets ↔
      MeaningPlusOneRun n rd args rets

/-! ## `rs_eq_run` (TRIAGE #28) -/

/-- Row entry `k` after the coordinates `i < j`: `c · Π_{i<j} (z_i^(2^k) + p_i)`, left to right
(`p_i = 1 + r'_i`, the factor `1 + r_i^(2^k) + r'_i` of `ringWeight`). -/
def ringRow (c : E) (zs ps : List E) (k : ℕ) : E :=
  (List.zipWith (fun z p ↦ z ^ 2 ^ k + p) zs ps).foldl (· * ·) c

/-- **`rs_eq_rows(row, zs, ps, n)`**: at `n = 0` it
returns `row`; otherwise the `n` words `zs`, `ps` at `zs`, `ps` and the 64 words `c` at `row`; the
next row, from `row·g^64`, holds `ringRow c[k] zs ps k` at `k < 64`, and it returns `row·g^64`. -/
def MeaningRsEqRows (n : ℕ) (rd : Reader) : List E → List E → Prop
  | [row, z, p], rets => (n = 0 ∧ rets = [row]) ∨
      (0 < n ∧ ∃ zs ps c : List E, zs.length = n ∧ ps.length = n ∧ c.length = 64 ∧
        ReadsAt rd z zs ∧ ReadsAt rd p ps ∧ ReadsAt rd row c ∧
        (∀ k < 64, LoadHolds rd row (64 + k) (ringRow (c.getD k 0) zs ps k)) ∧
        rets = [row * gen ^ 64])
  | _, _ => False

/-- The specializations' names, `rs_eq_rows__L{n}`, `n ≤ 8` (`RS_CHUNK = 8`). -/
def rsEqRowsNames : List FnId :=
  [fn_idx% «rs_eq_rows__L0», fn_idx% «rs_eq_rows__L1», fn_idx% «rs_eq_rows__L2», fn_idx% «rs_eq_rows__L3», fn_idx% «rs_eq_rows__L4»,
    fn_idx% «rs_eq_rows__L5», fn_idx% «rs_eq_rows__L6», fn_idx% «rs_eq_rows__L7», fn_idx% «rs_eq_rows__L8»]

/-- `rs_eq_rows__L{n}`'s core IR is its meaning, `n ≤ 8`. -/
def rs_eq_rows_SpecP (P : Program) : Prop :=
  ∀ n ≤ 8, ∀ (rd : Reader) (args rets : List E),
    P.Rel rd (rsEqRowsNames.getD n 0) args rets ↔ MeaningRsEqRows n rd args rets

/-- **`rs_eq_run(z_vals, point1, count_g)`**:
`count_g = g^count`, `count < 64`; the words `zs`, `ps` at `z_vals`, `point1` below `count`; its own
chain, a `HeapBuf` `chain` whose row `0` (64 words) is ones, and whose row `h` (64 words from
`chain·g^(64·h)`), `1 ≤ h ≤ ⌈count/8⌉`, is the products over the first `min(8h, count)` coordinates
(`RS_CHUNK = 8` coordinates a row, the last row the remainder's); it returns the last row,
`chain·g^(64·⌈count/8⌉)`. -/
def MeaningRsEqRun (rd : Reader) : List E → List E → Prop
  | [z, p1, cg], rets =>
      ∃ count < 64, cg = gen ^ count ∧ ∃ chain : E, ∃ zs ps : List E, zs.length = count ∧
        ps.length = count ∧ ReadsAt rd z zs ∧ ReadsAt rd p1 ps ∧
        (∀ k < 64, LoadHolds rd chain k 1) ∧
        (∀ h, 1 ≤ h → h ≤ (count + 7) / 8 → ∀ k < 64,
          LoadHolds rd chain (64 * h + k)
            (ringRow 1 (zs.take (min (8 * h) count)) (ps.take (min (8 * h) count)) k)) ∧
        rets = [chain * gen ^ (64 * ((count + 7) / 8))]
  | _, _ => False

/-! ## `fold_final_msg` (TRIAGE #29) -/

/-- **`fold_final_msg(msg, point, n)`**: the `2^n` words at `msg` folded at the `n` words at
`point`: `multilinearEval`. -/
def MeaningFoldFinalMsg (n : ℕ) (rd : Reader) : List E → List E → Prop
  | [msg, point], rets => ∃ m ps : List E, m.length = 2 ^ n ∧ ps.length = n ∧ ReadsAt rd msg m ∧
      ReadsAt rd point ps ∧ rets = [multilinearEval m ps]
  | _, _ => False

/-- The specializations' names, `fold_final_msg__L{n}`, `2 ≤ n ≤ 5`. -/
def foldFinalMsgNames : List (FnId × ℕ) :=
  [(fn_idx% «fold_final_msg__L2», 2), (fn_idx% «fold_final_msg__L3», 3), (fn_idx% «fold_final_msg__L4», 4),
    (fn_idx% «fold_final_msg__L5», 5)]

/-- `fold_final_msg__L{n}`'s core IR is its meaning, `2 ≤ n ≤ 5`. -/
def fold_final_msg_SpecP (P : Program) : Prop :=
  ∀ p ∈ foldFinalMsgNames, ∀ (rd : Reader) (args rets : List E),
    P.Rel rd p.1 args rets ↔ MeaningFoldFinalMsg p.2 rd args rets

end
end LeanVM.Guest.Functions
