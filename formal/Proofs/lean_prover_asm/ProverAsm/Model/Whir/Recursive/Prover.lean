module

public import ProverAsm.Model.Whir.Recursive.Level
public import ProverAsm.Model.Whir.Recursive.Queries
public import ProverAsm.Model.Whir.Recursive.Commit

/-!
# The WHIR recursive prover, as the Rust runs it

`recursive_prover_with_prepared_basis` (`crates/prover/pcs/src/whir.rs`) as a script of the
prover's moves (`Script`), the transcript's methods as the moves they make
(`ProverAsm.Model.Transcript.proveFrom` drives the prover's state along them): `send_msg` is
`add_round_poly(&[u_0, 0, u_2], false)`, which sends `u_0` and `u_2`; `sample` and `sample_vec`
receive challenges; `add_scalar(s)` sends; `grind` passes a proof of work; `add_root` of a
commitment is the commit move of its rows; `add_merkle_opening` of an opening is the query move.

- Level `0`'s rounds run on the weight's terms and the lanes (`whir_lanes::LaneRounds`), a callee
  this model takes abstractly (`LaneRounds`): a state with its round message, its fold and the
  tables it finishes with.
- Each later level's rounds are `fold_rounds` (`foldRounds`): the first message from
  `round_msg_lsb`, then per round the message sent, the challenge, and `fold_and_msg_lsb`, the
  last round `fold_lsb` alone (the level glues its claims before the next message).
- After its rounds a level (`levelBody`): the final one sends the folded polynomial, grinds, draws
  its queries, opens them and runs the tail sumcheck (`tail_sumcheck`, `tailSumcheck`); another
  commits the folded polynomial (`ligero_commit_ext`), draws the out-of-domain point, sends the
  value, grinds, draws its queries and `λ`, opens the queries, and glues the claims into the
  weight (`induce_basis_auto`, a callee with the specification's meaning `queryTableA`).
- `recursiveProver`: level `0`'s rounds, then the levels (`levelLoop`).

The configuration is the specification's ladder (`Whir.Level`: fold, rate exponent, queries); the
chunk size of `glue`'s pool call is a parameter `chunkOf` of the weight's length. The running
claim, the opened rows' values and the challenges kept per level are the Rust's, which no move
reads. Panics (the asserts, `expect`) are not modeled.

`recursiveProver_eq` proves the script the specification's `levelsA` from the level-`0` tables,
for any lanes whose messages, folds and finish are the specification's on their tables, and
`Fits` holds of the ladder (each level folds no more variables than remain, and a query's depth is
at most `64` bits); `fits_of_ladder` proves `Fits` of `Whir.ladder`'s levels.
-/

@[expose] public section

namespace ProverAsm.Model.Whir.Recursive

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier LeanVM.Protocol.Compile

/-- `send_msg`: `add_round_poly(&[u_0, 0, u_2], false)`, every coefficient but the linear one. -/
def sendMsg (m : SumcheckMessage) : Script Unit := Script.sendList ([m.u0, 0, m.u2].eraseIdx 1)

/-- The loop of `fold_rounds`, `left` rounds to go from the tables `p`, `w`, the message `msg`,
the claim and the challenges so far: the message sent, the challenge, the claim; then both tables
folded with the next message (`fold_and_msg_lsb`), the last round folding them alone
(`fold_lsb`). -/
def foldLoop : Nat → Array E → Array E → SumcheckMessage → E → List E →
    Script (Array E × Array E × List E × E)
  | 0, p, w, _, claim, rs => .ret (p, w, rs, claim)
  | left + 1, p, w, msg, claim, rs =>
    (sendMsg msg).bind fun _ ↦ Script.sampleE.bind fun r ↦
      if left = 0 then .ret (foldLsb p r, foldLsb w r, rs ++ [r], roundQuadEval msg claim r)
      else
        let t := foldAndMsgLsb p w r
        foldLoop left t.1 t.2.1 t.2.2 (roundQuadEval msg claim r) (rs ++ [r])

/-- `fold_rounds`: `k` rounds on `p` and `w` from the claim; the tables, the level's challenges
and the claim. -/
def foldRounds (p w : Array E) (claim : E) (k : Nat) : Script (Array E × Array E × List E × E) :=
  foldLoop k p w (roundMsgLsb p w) claim []

/-- The loop of `tail_sumcheck`, `j` rounds to go: the message sent, the challenge, the claim;
then `fold_and_msg_lsb` while more than two elements remain, the last two folded by `interp`. -/
def tailLoop : Nat → Array E → Array E → SumcheckMessage → E → Script (E × E × E)
  | 0, f, w, _, claim => .ret (claim, f.getD 0 0, w.getD 0 0)
  | j + 1, f, w, msg, claim =>
    (sendMsg msg).bind fun _ ↦ Script.sampleE.bind fun r ↦
      if 2 < f.size then
        let t := foldAndMsgLsb f w r
        tailLoop j t.1 t.2.1 t.2.2 (roundQuadEval msg claim r)
      else
        tailLoop j #[interp (f.getD 0 0) (f.getD 1 0) r] #[interp (w.getD 0 0) (w.getD 1 0) r] msg
          (roundQuadEval msg claim r)

/-- `tail_sumcheck`: `log2 |f|` rounds on `f` and `w` from the claim; the claim it ends on and
`f`, `w` folded to one value each. -/
def tailSumcheck (f w : Array E) (claim : E) : Script (E × E × E) :=
  tailLoop f.size.log2 f w (roundMsgLsb f w) claim

/-- `whir_lanes::LaneRounds`, the level-`0` rounds' state: its round message, its fold at a
challenge, and the tables it finishes with, the folded polynomial then the weight. -/
structure LaneRounds (σ : Type) where
  message : σ → SumcheckMessage
  fold : σ → E → σ
  finish : σ → Array E × Array E

/-- Level `0`'s rounds on the lanes, `j` to go: the message sent, the challenge, the claim, the
fold. -/
def level0Loop {σ : Type} (L : LaneRounds σ) : Nat → σ → E → List E → Script (σ × E × List E)
  | 0, st, claim, rs => .ret (st, claim, rs)
  | j + 1, st, claim, rs =>
    (sendMsg (L.message st)).bind fun _ ↦ Script.sampleE.bind fun r ↦
      level0Loop L j (L.fold st r) (roundQuadEval (L.message st) claim r) (rs ++ [r])

/-- A level after its rounds, `p` and `w` its folded polynomial and weight, `rs` its challenges,
`blockLen` its codeword's length; `first` at level `0`, whose rows are the stack's. The final level
sends `p`, grinds, draws its queries, opens them and runs the tail sumcheck. Another commits `p` as
the next level's message, draws the out-of-domain point and sends the value, grinds, draws its
queries and `λ`, opens the queries, folds the rows to their values, and glues its two claims into
the weight; `next` runs the next level. -/
def levelBody (chunkOf : Nat → Nat) (nLanes : Nat) (first : Bool) (level : Whir.Level)
    (rest : List Whir.Level) (p w : Array E) (rs : List E) (claim : E) (blockLen : Nat)
    (next : Array E → Array E → List E → E → Nat → Script Unit) : Script Unit :=
  let mu := p.size.log2
  match rest with
  | [] => do
    Script.sendList p.toList
    Script.grindBits Whir.queryGrindingBits
    let _ ← sampleQueriesOrdered blockLen level.queries
    let _ ← Script.queryS
    let _ ← tailSumcheck p w claim
    pure ()
  | nextLevel :: _ => do
    Script.commitS (ligeroCommitExt p (mu - nextLevel.fold) nextLevel.fold nextLevel.logInvRate)
    let eq := eqTable (← Script.sampleN mu)
    let y := oodValue p eq
    Script.sendE y
    Script.grindBits Whir.queryGrindingBits
    let queries ← sampleQueriesOrdered blockLen level.queries
    let lambda ← Script.sampleE
    let weights := powers lambda queries.length
    let rows ← Script.queryS
    let lanes := if first then rows.map (rowLanes0 nLanes (2 ^ level.fold)) else rows.map extRow
    let values := lanes.map (foldRow · rs)
    let enforced := (values.zip weights).foldl (fun s vw ↦ s + vw.1 * vw.2) 0
    let basis := queryTableA mu queries weights
    let (w, claim) := glue w claim [(eq, y), (basis, enforced)] lambda (chunkOf w.size)
    next p w rs claim (2 ^ (mu - nextLevel.fold + nextLevel.logInvRate))

/-- The levels' loop: a level's rounds (at level `0` already run on the lanes), then its body,
the next level with its codeword's length. -/
def levelLoop (chunkOf : Nat → Nat) (nLanes : Nat) :
    List Whir.Level → Bool → Array E → Array E → List E → E → Nat → Script Unit
  | [], _, _, _, _, _, _ => pure ()
  | level :: rest, first, p, w, rs, claim, blockLen => do
    let (p, w, rs, claim) ← if first then pure (p, w, rs, claim) else foldRounds p w claim level.fold
    levelBody chunkOf nLanes first level rest p w rs claim blockLen (levelLoop chunkOf nLanes rest false)

/-- **`recursive_prover_with_prepared_basis`** on a stack of `2^log_n` cells with `n_lanes`
committed lanes: level `0`'s rounds on the lanes from their state `st0` and the target, the tables
the lanes finish with, then the levels, level `0`'s codeword `2^(log_n - k_0 + ν_0)` rows. -/
def recursiveProver {σ : Type} (config : List Whir.Level) (logN : Nat) (L : LaneRounds σ) (st0 : σ)
    (target : E) (nLanes : Nat) (chunkOf : Nat → Nat) : Script Unit :=
  match config with
  | [] => pure ()
  | level0 :: _ => do
    let (st, claim, rs) ← level0Loop L level0.fold st0 target []
    let (p, w) := L.finish st
    levelLoop chunkOf nLanes config true p w rs claim (2 ^ (logN - level0.fold + level0.logInvRate))

end ProverAsm.Model.Whir.Recursive

end
