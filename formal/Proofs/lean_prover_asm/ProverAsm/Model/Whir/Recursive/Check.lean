import ProverAsm.Model.Whir.Recursive.Prover
import Fast.FieldCopy
import Fast.Copy

/-!
# The WHIR recursive prover's model on concrete inputs

The fold kernels on tables of `2^5` and `2^3` elements (a whole sixteen and a remainder) against
`foldPairsA` and `prodRound`; the query windows against `sampleQueries`' chunks; and the whole
prover from level-`0` tables of `2^6` entries over a ladder of three levels against `levelsA`, both scripts run beside one stream of challenges, their sends, grinds, commits
(the committed words' first rows) and queries compared. The checks run on the copies of the
specification's and the model's definitions compiled with the fields' fast forms.
-/

fast_copy_modules_complete Spec.Prover ProverAsm.Model.Whir.Recursive

namespace ProverAsm.Model.Whir.Recursive.Check

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier LeanVM.Protocol.Compile

def elt (k : Nat) : E :=
  E.ofLimbs (K.ofBits (k * 0x9e3779b97f4a7c15 + 1)) (K.ofBits (k * 31 + 7)) (K.ofBits (k ^ 3 + 5))

def table (seed n : Nat) : Array E := Array.ofFn (n := n) fun i ↦ elt (seed * 100003 + i.val)

/-- A script's moves, its challenges `elt (5000 + i)` in order and every query answered with two
rows of six words. -/
inductive Ev where
  | send (x : E)
  | sample
  | grind
  | commit (rows : List (List K))
  | query
  deriving DecidableEq

def run {α : Type} : Nat → Nat → Script α → List Ev
  | 0, _, _ => []
  | _ + 1, _, .ret _ => []
  | fuel + 1, n, .send x k => .send x :: run fuel n k
  | fuel + 1, n, .sample k => .sample :: run fuel (n + 1) (k (elt (5000 + n)))
  | fuel + 1, n, .grind k => .grind :: run fuel n k
  | fuel + 1, n, .commit w k => .commit ((List.range 3).map w) :: run fuel n k
  | fuel + 1, n, .query k =>
    .query :: run fuel n (k [(List.range 6).map K.ofBits, (List.range 6).map (K.ofBits ∘ (· + 9))])

/-- The fused fold and message, the fold alone and the message against the specification, on
`n` elements. -/
def kernels (n : Nat) : Bool :=
  let f := table 1 n
  let b := table 2 n
  let r := elt 77
  let (nf, nb, m) := foldAndMsgLsb f b r
  let m0 := roundMsgLsb f b
  nf.toList == (foldPairsA r f).toList && nb.toList == (foldPairsA r b).toList &&
    (foldLsb f r).toList == (foldPairsA r f).toList &&
    [m0.u0, m0.u2] == wire none (prodRound (b, f)) &&
    [m.u0, m.u2] == wire none (prodRound (foldPairsA r b, foldPairsA r f))

#guard kernels (2 ^ 5) && kernels (2 ^ 3)

-- The windows of a challenge, for every depth from `1` to `64`, against the chunks.
#guard (List.range 64).all fun d0 ↦
  let d := d0 + 1
  [0, 192 / d - 1].all fun j ↦ window (elt 3) d (2 ^ d) j == (eToNat (elt 3) >>> (j * d)) % 2 ^ d

/-- The lanes of the check: the tables themselves, the specification's rounds. -/
def lanes : LaneRounds (Array E × Array E) where
  message st :=
    let c := wire none (prodRound st)
    ⟨c.getD 0 0, c.getD 1 0⟩
  fold := prodFold
  finish st := (st.2, st.1)

def config : List Whir.Level := [⟨2, 1, 2⟩, ⟨2, 1, 1⟩, ⟨1, 1, 1⟩]

/-- The prover from `2^6`-entry tables against `levelsA`, the glue chunk `3` and `2^20`. -/
def whole (chunk : Nat) : Bool :=
  let w := table 3 (2 ^ 6)
  let p := table 4 (2 ^ 6)
  run 1000 0 (recursiveProver config 6 lanes (w, p) 0 5 fun _ ↦ chunk) ==
    run 1000 0 (levelsA 6 config w p)

#guard whole 3 && whole (2 ^ 20)

end ProverAsm.Model.Whir.Recursive.Check
