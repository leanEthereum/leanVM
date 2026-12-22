module

public import Spec.Prover.Whir

/-!
# Level 0's fold rounds on the lanes' projections

`LaneRounds` (`crates/prover/pcs/src/whir_lanes.rs`): the opening's level 0 never writes its weight
over the stack. The weight is `b(l, x) = Σ_t A(l, t)·K_t(x)`, lane `l` of the stack's `2^k0`
lanes of `2^lv` words, and a round's message is the rows of `A` against the projections
`P(l, t) = Σ_x lane(l, x)·K_t(x)` of the lanes that carry data (`message`). A round folds lanes `2m`
and `2m + 1` (`foldRows`, rows of `A` and of `P` alike, a row without a partner against zero).
After the rounds the weight is lifted from the last row of `A` (`lift`), and the folded lane is
`Σ_l eq(rs, l)·lane_l` (`foldLanes`).

The terms (`stack_open::Terms`: `n_terms`, `project`, `lift`) are the stack opening's, modeled
with it (`ProverAsm.Model.Whir.StackOpen`); here the projections are an argument and `lift` a
function. Field arithmetic is the specification's: `dot`'s eight-wide unreduced accumulation
(`msg_lone8_ext`, `Acc8`) and `fold_lanes`' (`mul_base_splat8`, `Prod8`), reduced once, are their
exact sums, which is the field library's contract; `eq_table` is the specification's `eqTable`, the
multilinear library's contract.

`fold_lanes`' `parallel::chunks_mut` over chunks of `8·CHUNK` outputs is the loop over the chunks
in order: chunk `c` writes only its outputs, from the stack and the weights it only reads.
-/

@[expose] public section

namespace ProverAsm.Model.Whir.Induce

open LeanVM.Parameters LeanVM.Prover

/-- `CHUNK`: output vectors of eight a task of `fold_lanes` accumulates. -/
def laneChunk : Nat := 64

/-- `LaneRounds`: the committed lanes, the lane block, the number of terms, the rows of `A` (one per
lane) and of `P` (one per lane that carries data) folded by the rounds so far, and the rounds'
challenges. -/
structure LaneRounds where
  stack : Array K
  laneBlock : Nat
  nTerms : Nat
  a : Array E
  p : Array E
  rs : List E

namespace LaneRounds

/-- `LaneRounds::new(stack, basis, lane_block)`, the projections `p = terms.project(stack)`
given. -/
def new (stack : Array K) (laneBlock nTerms : Nat) (a p : Array E) : LaneRounds :=
  ⟨stack, laneBlock, nTerms, a, p, []⟩

/-- `message`: over the pairs of rows `2m`, `2m + 1` of `A` and of `P` (the shorter list of pairs),
`u_0 = Σ_m ⟨P_2m, A_2m⟩` and `u_2 = Σ_m ⟨P_2m + P_2m+1, A_2m + A_2m+1⟩`, a missing row of `P`
zero. -/
def message (lr : LaneRounds) : E × E :=
  let n := lr.nTerms
  let pairs := min (lr.a.size / (2 * n)) ((lr.p.size + 2 * n - 1) / (2 * n))
  (List.range pairs).foldl (fun (acc : E × E) m ↦
    let u0 := (List.range n).foldl (fun s t ↦ s + lr.p.getD (2 * m * n + t) 0 * lr.a.getD (2 * m * n + t) 0) 0
    let u2 := (List.range n).foldl (fun s t ↦
      s + (lr.p.getD (2 * m * n + t) 0 + lr.p.getD (2 * m * n + n + t) 0) *
        (lr.a.getD (2 * m * n + t) 0 + lr.a.getD (2 * m * n + n + t) 0)) 0
    (acc.1 + u0, acc.2 + u2)) (0, 0)

end LaneRounds

/-- `fold_rows(rows, width, r)`: pair `m` of rows of `width` becomes `interp(lo, hi, r)`,
`lo + r·(lo + hi)`, a row without a partner against zero. -/
def foldRows (rows : Array E) (width : Nat) (r : E) : Array E :=
  Array.ofFn (n := (rows.size + 2 * width - 1) / (2 * width) * width) fun i ↦
    let lo := rows.getD (2 * (i.val / width) * width + i.val % width) 0
    let hi := rows.getD (2 * (i.val / width) * width + width + i.val % width) 0
    lo + r * (lo + hi)

namespace LaneRounds

/-- `fold(r)`: fold lanes `2m` and `2m + 1` of `A` and `P` at `r`. -/
def fold (lr : LaneRounds) (r : E) : LaneRounds :=
  { lr with a := foldRows lr.a lr.nTerms r, p := foldRows lr.p lr.nTerms r, rs := lr.rs ++ [r] }

end LaneRounds

/-- `fold_lanes(stack, lane_block, weights)`: `Σ_l weights[l]·lane_l` over the lanes that have a
weight, chunk by chunk of `8·CHUNK` outputs, each chunk accumulating the lanes in order. -/
def foldLanes (stack : Array K) (laneBlock : Nat) (weights : Array E) : Array E :=
  let nL := min (stack.size / laneBlock) weights.size
  let chunk := 8 * laneChunk
  (List.range ((laneBlock + chunk - 1) / chunk)).foldl (fun out c ↦
    let len := min chunk (laneBlock - c * chunk)
    let acc := (List.range nL).foldl (fun (acc : Array E) l ↦
      Array.ofFn (n := len) fun i ↦
        acc.getD i.val 0 + weights.getD l 0 * ofK (stack.getD (l * laneBlock + c * chunk + i.val) 0))
      (Array.replicate len 0)
    (List.range len).foldl (fun out i ↦ out.set! (c * chunk + i) (acc.getD i 0)) out)
    (Array.replicate laneBlock 0)

namespace LaneRounds

/-- `finish`: the weight lifted from the last row of `A`, and the folded lane `Σ_l eq(rs, l)·lane_l`;
in the specification's order, the weight first. -/
def finish (lift : Array E → Array E) (lr : LaneRounds) : Array E × Array E :=
  (lift lr.a, foldLanes lr.stack lr.laneBlock (eqTable lr.rs))

/-- Level 0's `k` rounds as `recursive_prover_with_prepared_basis` runs them: per round the message
on the wire (`send_msg`: `add_round_poly(&[u_0, 0, u_2], false)`, every coefficient but the linear
one), the challenge, the fold; then `finish`. -/
def rounds (lift : Array E → Array E) : Nat → LaneRounds → Script (Array E × Array E)
  | 0, lr => .ret (lr.finish lift)
  | n + 1, lr =>
    (Script.sendList (wire none [lr.message.1, 0, lr.message.2])).bind fun _ ↦
      Script.sampleE.bind fun r ↦ rounds lift n (lr.fold r)

end LaneRounds

end ProverAsm.Model.Whir.Induce

end
