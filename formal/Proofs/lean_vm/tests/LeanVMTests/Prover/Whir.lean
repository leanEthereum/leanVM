import LeanVM.Prover.Fast.Prover
import Spec.Prover.Keccak
import LeanVMTests.Runs
import Spec.Prover.Whir
import LeanVM.Protocol.Whir.Complete.Encoding

/-!
# Tests: the executable Keccak and WHIR provers

The parts, in order:

* The executable Keccak prover against the verifier
* Whir
-/

/-!
## The executable Keccak prover against the verifier

A toy `q_keccak` of `2^4` steps (`P = 0`, two packs): pseudo-random inputs (slots `0 .. 24`), the
middle state twelve rounds further (slots `25 .. 49`), every flag bit set (slot `flagSlot`), the two
partial fills (slots `partBSlot` and `partASlot`), zeros elsewhere; the output's claim (the output
words weighed by `wordW`, as bit weights) and the input words' claim (weighed by `rho`) at a point
are the true ones. The verifier's own program `verifyKeccak` is run against the prover's script with
fixed challenges (`drive`): every read meets a scalar sent, every challenge is given to both, and
every check passes. Then the same with a wrong output claim and a wrong input claim: the verifier
rejects. The three are runs, compiled (`lake exe test-runs`).
-/

namespace LeanVMTests.Prover.Keccak

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover LeanVM.Prover.KeccakGkr

/-- The verifier program run against a prover script, the `n`-th challenge `chal n`: the
program's result if every read meets a send, every sample a sample and every grind a grind. -/
def drive {α β : Type} (chal : ℕ → E) : VerifierProgram α → Script β → ℕ → Option α
  | .ret a, _, _ => some a
  | .read k, .send x s, n => drive chal (k x) s n
  | .sample k, .sample s, n => drive chal (k (chal n)) (s (chal n)) (n + 1)
  | .grind _ k, .grind s, n => drive chal k s n
  | _, _, _ => none

/-- A pseudo-random element of `E`. -/
def el (n : ℕ) : E :=
  E.ofLimbs (K.ofBits (n * 2654435761 + 1)) (K.ofBits (n * 40503 + 5)) (K.ofBits (n * 97 + 11))

def chal (n : ℕ) : E := el (1000 + n)

/-- Step `x`'s input state. -/
def input (x : ℕ) : KeccakState :=
  Vector.ofFn fun l : Fin 25 ↦ (x * 6364136223846793005 + l.val * 1442695040888963407 + 3).toUInt64

/-- Every step's flag word: every one of the `keccakFlagCount` flag bits set. -/
def flags : UInt64 := 2 ^ keccakFlagCount - 1

/-- Every step's partial fills. -/
def partB : UInt64 := 0x0123456789ABCDEF
def partA : UInt64 := 0xFEDCBA9876543210

/-- The column: inputs, the middle state, the flag word, the two partial fills, zeros. -/
def qk : Array K := Array.ofFn (n := 2 ^ 10) fun n ↦
  let x := n.val % 16
  let o := n.val / 16
  if o < 25 then K.ofLane (Keccak.lane (input x) o)
  else if o < 50 then K.ofLane (Keccak.lane (roundsOf 0 12 (input x)) (o - 25))
  else if o = flagSlot then K.ofLane flags
  else if o = partBSlot then K.ofLane partB
  else if o = partASlot then K.ofLane partA else 0

def col (n : ℕ) : K := qk.getD n 0

def inst : List E := [el 1, el 2, el 3, el 4]

/-- The output words' true claims at `inst`. -/
def output : List E := (List.range keccakOutputWords).map fun w ↦
  sumRange 16 fun x ↦ (eqKernel inst).getD x 0 *
    ofK (K.ofLane ((outputWords (keccakF1600 (input x))).getD w 0))

/-- Input word `v` at step `x`: a run word of the row, or a whole slot of the column. -/
def inputWord (x v : ℕ) : K :=
  if v < keccakRunWords then K.ofLane ((runWords (input x) flags partB partA).getD v 0)
  else col (x + 16 * wholeSlot v)

/-- The input words' true claims at `inst`. -/
def inputValues : List E := (List.range keccakInputWords).map fun v ↦
  sumRange 16 fun x ↦ (eqKernel inst).getD x 0 * ofK (inputWord x v)

/-- The output words' weights. -/
def wordW : List E := (List.range keccakOutputWords).map fun w ↦ el (50 + w)

/-- The input words' weights. -/
def rho : List E := (List.range keccakInputWords).map fun v ↦ el (100 + v)

/-- The output's claim from the words' claims: a weight per bit, its value. -/
def outClaim (o : List E) : List E × E := (keccakOutputWeights wordW, dot wordW o)

/-- The input words' claim from their claims: a weight per word, its value. -/
def inClaim (i : List E) : List E × E := (rho, dot rho i)

test_runs runs := [
  ("the verifier accepts the honest prover's proof", fun _ ↦
    (drive chal (verifyKeccak 4 inst (outClaim output) (inClaim inputValues))
      (keccakProve col 0 inst (outClaim output) (inClaim inputValues)) 0).isSome),
  ("the verifier rejects a wrong output claim", fun _ ↦
    (drive chal (verifyKeccak 4 inst (outClaim (output.set 3 0)) (inClaim inputValues))
      (keccakProve col 0 inst (outClaim (output.set 3 0)) (inClaim inputValues)) 0).isNone),
  ("the verifier rejects a wrong input claim", fun _ ↦
    (drive chal (verifyKeccak 4 inst (outClaim output) (inClaim (inputValues.set 3 0)))
      (keccakProve col 0 inst (outClaim output) (inClaim (inputValues.set 3 0))) 0).isNone)]

end LeanVMTests.Prover.Keccak

/-! ## Whir -/

namespace LeanVMTests.Prover.Whir

open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Complete LeanVM.Prover
open LeanVM.Protocol.Verifier

/-- A message of eight words. -/
def msg8 : Array K := ((List.range 8).map fun i ↦ K.ofBits (3 * i + 5)).toArray

/-- A table of `E` entries. -/
def tab8 : Array E :=
  ((List.range 8).map fun i ↦ E.ofLimbs (K.ofBits (i + 1)) (K.ofBits (7 * i)) (K.ofBits (3 * i))).toArray

test_runs runs := [
  ("the additive NTT at κ = 3, R = 1 is the encoder's formula at every one of the 16 positions",
    fun _ ↦ (List.range 16).all fun p ↦
      (ntt (nttTwiddles 4 3) 3 1 msg8).getD p 0 == encKAt 3 (fun u ↦ msg8.getD (bitsToNat u) 0) p),
  ("and at κ = 2, R = 2", fun _ ↦ (List.range 16).all fun p ↦
    (ntt (nttTwiddles 4 2) 2 2 (msg8.extract 0 4)).getD p 0 ==
      encKAt 2 (fun u ↦ msg8.getD (bitsToNat u) 0) p),
  ("Ŵ_c(x_n) from the table is the product formula", fun _ ↦
    (List.range 4).all fun c ↦ (List.range 20).all fun n ↦ hatAt c n == normVanishingAt c (K.ofBits n)),
  ("the level word at κ = 2, k = 1, R = 1 is the specification's, above the computed range too",
    fun _ ↦
    (List.range 10).all fun p ↦ levelWordFast 2 1 1 tab8 p == levelWord 2 1 1 tab8.toList p),
  ("the query table: entry i is Σ_q w_q·X_i(x_q)", fun _ ↦
    let qs := [3, 9, 14]
    let ws := [E.ofLimbs (K.ofBits 2) 0 0, E.ofLimbs (K.ofBits 5) (K.ofBits 1) (K.ofBits 4),
      ofK (K.ofBits 9)]
    (List.range 8).all fun i ↦ (queryTableA 3 qs ws).getD i 0 ==
      ((List.zip ws qs).map fun wq ↦ wq.1 * ofK (novelAt i (K.ofBits wq.2))).sum),
  ("the equality kernel and the folds against the verifier's lists", fun _ ↦
    let z := [E.ofLimbs (K.ofBits 2) 0 0, E.ofLimbs (K.ofBits 5) (K.ofBits 1) (K.ofBits 4),
      ofK (K.ofBits 9)]
    (eqTable z).toList == eqKernel z && mleA tab8 z == multilinearEval tab8.toList z &&
      (foldPairsA (z.headD 0) tab8).toList == foldPairs (z.headD 0) tab8.toList)]

end LeanVMTests.Prover.Whir
