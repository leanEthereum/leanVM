module

public import LeanVM.Pcs.Zk.Hybrids
public import LeanVM.Pcs.Zk.Linear
public import LeanVM.Pcs.Ladder

/-!
# The honest prover's moves along a history

The IOP view of leanPCS's honest prover (`inputStrategy`) asks its moves in an order that the
levels alone fix. Two facts on it, which `fixedAnswer_equiv_proved` uses:

* `exists_nonzeroBetas_ext`: challenges on which no code switch has received all-zero pad
  weights extend to a stream in which every code switch has a nonzero pad weight;
* `follows_congr`: two inputs of the levels' lengths that send the same messages against the
  answers of a stream that extends the challenges of a history with no bad prefix follow that
  history to the same results and reach the same moves after it.
-/

-- TODO(follows): remove with the two `sorry`s below.
set_option warningAsError false

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

/-- **The honest prover's strategy on an input**: the IOP view of `proveWhir` on the lanes of
level `0`, the oracle of level `0` its first matrix (`iopStrategy`, on a `ProverInput`). -/
def inputStrategy {n : Nat} (levels : List Level) (first : Level) (claims : List (List E × E))
    (input : ProverInput n) : Rpm.Free (Move Unit) Move.Answer Unit :=
  (Prover.proveWhir levels (Prover.levelLanes first input.words.toArray input.randomness) claims
    input.coins).toIop
      [Prover.encodeFirst first (Prover.levelLanes first input.words.toArray input.randomness)]

/-- **Challenges with no all-zero pad weights extend to a stream with a nonzero pad weight at
every code switch**, at a valid shape: a code switch whose pad weights are not all received gets
a nonzero one from the extension, as every level before the last has a pad. -/
theorem exists_nonzeroBetas_ext {shape : Shape} (hvalid : shape.Valid) {levels : List Level}
    (hlevels : ladder shape.n shape.logInvRate = some levels) (challenges : List E)
    (h : zeroBeta levels challenges = false) :
    ∃ ext : List E, NonzeroBetas levels (challenges ++ ext) := by
  sorry -- TODO(follows)

/-- **Inputs that send the same messages follow the same histories.** At a valid shape, take two
inputs of the levels' lengths, a history with no bad prefix (`BadHistory`), and a stream of
challenges that extends the history's. If the two inputs send the same messages against the
answers of that stream (`whirAnswers`), their strategies follow the history to the same results
and reach the same moves after it: the honest prover asks its moves in an order that the levels
fix, and asks each opening once it has received the challenges that the opening is read from. -/
theorem follows_congr {shape : Shape} (hvalid : shape.Valid) {first : Level} {rest : List Level}
    (hlevels : ladder shape.n shape.logInvRate = some (first :: rest))
    (claims : List (List E × E)) {a b : ProverInput shape.n}
    (ha : a.WellFormed (first :: rest)) (hb : b.WellFormed (first :: rest)) (history : History)
    (hgood : ¬Rpm.Free.EverBad (BadHistory (first :: rest)) history) (ext : List E)
    (hmessages :
      iopMessages (first :: rest) claims
          (whirAnswers (first :: rest) (challengesOf history ++ ext)) a =
        iopMessages (first :: rest) claims
          (whirAnswers (first :: rest) (challengesOf history ++ ext)) b) :
    (∀ result, (inputStrategy (first :: rest) first claims a).Follows history result ↔
        (inputStrategy (first :: rest) first claims b).Follows history result) ∧
      ∀ move, (inputStrategy (first :: rest) first claims a).Reaches history move ↔
        (inputStrategy (first :: rest) first claims b).Reaches history move := by
  sorry -- TODO(follows)

end LeanPcs.Zk

end
