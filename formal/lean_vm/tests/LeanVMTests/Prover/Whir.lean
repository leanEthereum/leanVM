import Statement.Prover.Keccak
import LeanVMTests.Runs
import Statement.Prover.Whir
import LeanVM.Protocol.Whir.Complete.Encoding

/-!
# Tests: the executable Keccak and WHIR provers

The parts, in order:

* The executable Keccak prover against the verifier
* Whir
-/

/-!
## The executable Keccak prover against the verifier

A toy `q_keccak` of `2^4` steps (`P = 0`, one pack): pseudo-random inputs (slots `0 .. 24`), zeros
above; the output words' claims at a point (the lanes, then the pieces) are the true ones. The
verifier's own program `verifyKeccak` is run against the prover's script with fixed challenges
(`drive`): every read meets a scalar sent, every challenge is given to both, and every check
passes. Then the same with a wrong lane claim and with wrong piece claims, of the first value and
of the last: the verifier rejects.
All are runs, compiled (`lake exe test-runs`).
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
  | .grind _ k, .grind _ s, n => drive chal k s n
  | _, _, _ => none

/-- A pseudo-random element of `E`. -/
def el (n : ℕ) : E :=
  E.ofLimbs (K.ofBits (n * 2654435761 + 1)) (K.ofBits (n * 40503 + 5))

def chal (n : ℕ) : E := el (1000 + n)

/-- Step `x`'s input state. -/
def input (x : ℕ) : KeccakState :=
  Vector.ofFn fun l : Fin 25 ↦ (x * 6364136223846793005 + l.val * 1442695040888963407 + 3).toUInt64

/-- The column: inputs, zeros. -/
def qk : Array K := Array.ofFn (n := 2 ^ 9) fun n ↦
  let x := n.val % 16
  let o := n.val / 16
  if o < 25 then K.ofLane (Keccak.lane (input x) o) else 0

def col (n : ℕ) : K := qk.getD n 0

def inst : List E := [el 1, el 2, el 3, el 4]

/-- The output words' true claims at `inst`. -/
def output : List E := (List.range keccakOutputWords).map fun w ↦
  sumRange 16 fun x ↦ (eqKernel inst).getD x 0 * ofK (K.ofBits (keccakOutputWord (keccakF1600 (input x)) w))

test_runs runs := [
  ("the verifier accepts the honest prover's proof", fun _ ↦
    (drive chal (verifyKeccak inst output) (keccakProve col 0 inst output) 0).isSome),
  ("the verifier rejects a wrong lane claim", fun _ ↦
    (drive chal (verifyKeccak inst (output.set 3 0)) (keccakProve col 0 inst (output.set 3 0))
      0).isNone),
  ("the verifier rejects a wrong piece claim", fun _ ↦
    (drive chal (verifyKeccak inst (output.set 30 0)) (keccakProve col 0 inst (output.set 30 0))
      0).isNone),
  ("the verifier rejects a wrong claim on the last value's piece", fun _ ↦
    (drive chal (verifyKeccak inst (output.set 75 0)) (keccakProve col 0 inst (output.set 75 0))
      0).isNone)]

end LeanVMTests.Prover.Keccak

/-! ## Whir -/

namespace LeanVMTests.Prover.Whir

open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Complete LeanVM.Prover
open LeanVM.Protocol.Verifier

/-- A message of eight words. -/
def msg8 : Array K := ((List.range 8).map fun i ↦ K.ofBits (3 * i + 5)).toArray

/-- A table of `E` entries. -/
def tab8 : Array E :=
  ((List.range 8).map fun i ↦ E.ofLimbs (K.ofBits (i + 1)) (K.ofBits (7 * i))).toArray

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
    let ws := [E.ofLimbs (K.ofBits 2) 0, E.ofLimbs (K.ofBits 5) (K.ofBits 1), ofK (K.ofBits 9)]
    (List.range 8).all fun i ↦ (queryTableA 3 qs ws).getD i 0 ==
      ((List.zip ws qs).map fun wq ↦ wq.1 * ofK (novelAt i (K.ofBits wq.2))).sum),
  ("the equality kernel and the folds against the verifier's lists", fun _ ↦
    let z := [E.ofLimbs (K.ofBits 2) 0, E.ofLimbs (K.ofBits 5) (K.ofBits 1), ofK (K.ofBits 9)]
    (eqTable z).toList == eqKernel z && mleA tab8 z == multilinearEval tab8.toList z &&
      (foldPairsA (z.headD 0) tab8).toList == foldPairs (z.headD 0) tab8.toList)]

end LeanVMTests.Prover.Whir
