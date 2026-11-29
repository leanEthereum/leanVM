/-
  Aggregation.Guest.B1.Whir.SlowT

  The templates of `residual_query_slow`, `level_residual_slow`, `level_residual_sum` and its loop.
-/

module

public import Aggregation.Guest.B1.Whir.HelperT
import Aggregation.Guest.StmtsAppend

/-!
# The slow residual's templates

`rqsBody pre yr vo` (`residual_query_slow__L{pre}_L{yr}_L{vo}`): coordinate `0`, its inverse `1`
folded away (`rqsHead`), then eleven values a coordinate `t` from `11 t` (`rqsStep`), the product
copied and returned. `lrsBody sum` (`level_residual_slow__L{pre}_L{yr}_L{vo}`): at a zero flag the
flag, else its `level_residual_sum` of the same shape, `sum`, at the query counts `g^b`, `g^r`.
`lsumBody loop1 loop2`: `level_residual`'s body (`resBodyA`), its chains the sum and `λ`'s powers
from `0, λ²`, the sum returned; its loops `lrsLoop1Body`, `lrsLoop2Body` are `level_residual`'s frames
(`resLoop1Body`, `resLoop2Body`) around steps `acc ← acc + pw·w`, `pw ← pw·λ`, `w` the query's weight
by `residual_query_slow`. `scripts/whir-data` checks every specialization against them
(`Whir/HelperAll.lean`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Guest.Core LeanVM.Guest

@[expose] public section

/-- Coordinate `0`: its challenge at `fold_cs`, its factor `1 + c + c·x` (the inverse `1`), and the
chain's first step. -/
def rqsHead (vo : ℕ) : List Stmt :=
  [.atom (.load (.n 3) (.n 1) 0), .atom (.const (.n 4) (word 1 0)), .atom (.add (.n 5) (.n 4) (.n 3)),
    .atom (.mul (.n 6) (.n 3) (.n 0)), .atom (.add (.n 7) (.n 5) (.n 6)),
    .atom (.const (.n 8) (word (vanishVal vo) 0)), .atom (.add (.n 9) (.n 0) (.n 8)),
    .atom (.mul (.n 10) (.n 0) (.n 9))]

/-- Coordinate `t ≥ 1`, its values from `11 t`: the challenge, the factor times the product so
far (value `11 t - 4`), the chain's step from `11 t - 1`. -/
def rqsStep (pre vo t : ℕ) : List Stmt :=
  [.atom (.load (.n (11 * t)) (.n (if t < pre then 1 else 2)) (if t < pre then t else t - pre)),
    .atom (.const (.n (11 * t + 1)) (word 1 0)),
    .atom (.add (.n (11 * t + 2)) (.n (11 * t + 1)) (.n (11 * t))),
    .atom (.const (.n (11 * t + 3)) (word (vanishInv (vo + t)) 0)),
    .atom (.mul (.n (11 * t + 4)) (.n (11 * t)) (.n (11 * t + 3))),
    .atom (.mul (.n (11 * t + 5)) (.n (11 * t + 4)) (.n (11 * t - 1))),
    .atom (.add (.n (11 * t + 6)) (.n (11 * t + 2)) (.n (11 * t + 5))),
    .atom (.mul (.n (11 * t + 7)) (.n (11 * t - 4)) (.n (11 * t + 6))),
    .atom (.const (.n (11 * t + 8)) (word (vanishVal (vo + t)) 0)),
    .atom (.add (.n (11 * t + 9)) (.n (11 * t - 1)) (.n (11 * t + 8))),
    .atom (.mul (.n (11 * t + 10)) (.n (11 * t - 1)) (.n (11 * t + 9)))]

/-- Coordinates `t .. t + f - 1`. -/
def rqsSteps (pre vo : ℕ) : ℕ → ℕ → List Stmt
  | _, 0 => []
  | t, f + 1 => rqsStep pre vo t ++ rqsSteps pre vo (t + 1) f

/-- The body before its `ret`: every coordinate, then the product copied. -/
def rqsPre (pre yr vo : ℕ) : List Stmt :=
  rqsHead vo ⧺ rqsSteps pre vo 1 (pre + yr - 1) ⧺
    [.atom (.copy (.n (11 * (pre + yr))) (.n (11 * (pre + yr) - 4)))]

/-- **`residual_query_slow__L{pre}_L{yr}_L{vo}`'s body.** -/
def rqsBody (pre yr vo : ℕ) : List Stmt := rqsPre pre yr vo ⧺ [.ret [.n (11 * (pre + yr))]]

/-- The slow sum's steps from `k`, the positions at `y`, the challenges at `4, 5`, `λ` at `6`: query `j`'s weight
`w` by `rq`, `acc ← acc + pw·w`, `pw ← pw·λ`, from `acc` at `a` and `pw` at `p`. The statements, the last `acc`, `pw`
and the next free value. -/
def lrsSteps (rq : FnId) (y : ℕ) : List ℕ → ℕ → ℕ → ℕ → List Stmt × ℕ × ℕ × ℕ
  | [], a, p, k => ([], a, p, k)
  | j :: js, a, p, k =>
    let r := lrsSteps rq y js (k + 3) (k + 4) (k + 5)
    ([osLd k y j, .call rq [.n k, .n 4, .n 5] [.n (k + 1)], osMul (k + 2) p (k + 1), osAdd (k + 3) a (k + 2),
      osMul (k + 4) p 6] ++ r.1, r.2)

/-- **The batches' loop** (`xr, g^b, positions, st, fold_cs, tail_cs, λ`): `resLoop1Body`, `resBatch` steps
(`lrsSteps`), `rq` the level's `residual_query_slow`. -/
def lrsLoop1Body (rq name : FnId) : List Stmt :=
  resLoop1Body (lrsSteps rq (7 + batchLen) (List.range resBatch) (7 + batchLen + 3) (7 + batchLen + 4)
    (7 + batchLen + 5)) name

/-- The rest's step: the weight `w` of the position at `10` by `rq`, `rest[x·g] = acc + pw·w, pw·λ`. -/
def lrsBlk2 (rq : FnId) : List Stmt :=
  [.call rq [.n 10, .n 4, .n 5] [.n 11], osLd 12 8 0, osLd 13 8 1, osMul 14 13 11, osAdd 15 12 14, osLd 15 8 2,
    osLd 16 8 1, osMul 17 16 6, osLd 17 8 3]

/-- **The rest's loop** (`xq, g^r, rest, tail, fold_cs, tail_cs, λ`): `resLoop2Body`, its step `lrsBlk2`. -/
def lrsLoop2Body (rq name : FnId) : List Stmt := resLoop2Body (lrsBlk2 rq) 18 name

/-- **`level_residual_sum`'s body** (`positions, fold_cs, tail_cs, λ, batches_g, rest_g`), its loops `loop1`,
`loop2`: `resBodyA` from `0, λ²`, the sum returned. -/
def lsumBody (loop1 loop2 : FnId) : List Stmt :=
  resBodyA (osMul 12 3 3) loop1 loop2 ⧺ [.ret [.n (18 + osPowLen resBatch + 6)]]

/-- **`level_residual_slow`'s body**, its sum `sum`: at a zero flag the flag, else the sum at its query counts. -/
def lrsBody (sum : FnId) : List Stmt :=
  [.ite (.n 4) [.atom (.copy (.n 7) (.n 4))] [.call sum [.n 0, .n 1, .n 2, .n 3, .n 5, .n 6] [.n 7]],
    .atom (.copy (.n 8) (.n 7)), .ret [.n 8]]

end
end LeanVM.Guest.B1.Whir
