import ProverAsm.Model.Merkle.Ood.Commit
import ProverAsm.Model.Merkle.Ood.Sample
import ProverAsm.Fast

/-!
# The level-0 commitment and its OOD sample on concrete stacks

`commitKeeping` against `buildTreeM`'s root of `stackWordFast`: messages of a few lanes (padded
rows of `8` and `16` words), blocks absorbed out of order. The codeword is the NTT model's buffer,
a function that each layer evaluates twice per entry, so the trees stay small; cut trees are
`Merkle.Check`'s. Then
`oodSample`, with the zero-padded stack's multilinear extension as its evaluation, against `oodFast`
on the whole stack, both run on fixed challenges.
-/

namespace ProverAsm.Model.Merkle.Check.Ood

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover

/-- A message of `n` words. -/
def message (n : Nat) : Array K := Array.ofFn (n := n) fun i ↦ K.ofBits (i.val * 0x9e3779b97f4a7c15 + 3)

/-- The tree of `message (nLanes·2^(logN-6))` committed at the rate `2^-R`, blocks of `2^b` in
`order`: whether it finishes with `buildTreeM`'s root of the stack's word. -/
def checkCommit (logN R nLanes b : Nat) (order : List Nat) : Bool :=
  let msg := message (nLanes * 2 ^ (logN - 6))
  -- `stackWordFast logN R msg`, its lanes' codewords computed once.
  let codes := stackCodes logN R msg
  match commitKeeping keccakF1600 msg logN R 4 b order with
  | none => false
  | some t => t.root ==
    (Id.run (buildTreeM (m := Id) keccakF1600 (logN - 6 + R) (stackWordFast.stackWordOf codes))).root

#guard checkCommit 8 1 3 1 [2, 0, 3, 1]
#guard checkCommit 7 2 9 0 [5, 3, 7, 1, 0, 2, 4, 6]

/-- A script run on the challenges `cs`: the scalars it sends and its result. -/
def feed {α : Type} : Script α → List E → List E × Option α
  | .ret a, _ => ([], some a)
  | .send x k, cs => let r := feed k cs; (x :: r.1, r.2)
  | .sample k, c :: cs => feed (k c) cs
  | _, _ => ([], none)

/-- `oodSample` of the first `n` words of a stack of `2^μ`, zero past them, against `oodFast` on
the whole stack, on the challenges `cs`. -/
def checkOod (μ n : Nat) (cs : List E) : Bool :=
  let stack := message n
  let full := Array.ofFn (n := 2 ^ μ) fun i ↦ stack.getD i 0
  let mle := fun (t : Array K) (z : List E) ↦ mleK (Array.ofFn (n := 2 ^ z.length) fun i ↦ t.getD i 0) z
  let model := feed (oodSample mle stack μ) cs
  let spec := feed (oodFast μ full) cs
  model.1 == spec.1 && (model.2.map fun c ↦ (c.offset, c.lowPoint, c.value)) == (spec.2.map fun r ↦ (0, r.1, r.2))

def challenges : List E := (List.range 6).map fun i ↦ E.ofLimbs (K.ofBits (i + 7)) (K.ofBits (3 * i)) (K.ofBits 11)

#guard checkOod 5 24 challenges
#guard checkOod 6 64 challenges
#guard checkOod 4 0 challenges
-- The sample sends one scalar, the value.
#guard (feed (oodSample (fun _ _ ↦ 0) (message 4) 3) challenges).1 == [0]

end ProverAsm.Model.Merkle.Check.Ood
