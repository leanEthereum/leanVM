import ProverAsm.Model.Whir.Induce.Lanes
import Fast.FieldCopy
import Fast.Copy

/-!
# Level 0's lane rounds on concrete inputs

The lane rounds (`LaneRounds.rounds`) against the specification's `foldRoundsA` on the weight and
stack tables they stand for, run against one stream of challenges: the same scalars on the wire and
the same tables at the end. Random terms `K_t(x)`, a table `A` with a row per lane, and a stack with
fewer lanes than rows, an odd number of them, so that rows of `P` go without a partner.
-/

fast_copy_modules_complete Spec.Prover ProverAsm.Model.Whir.Induce

namespace ProverAsm.Model.Whir.Induce.LanesCheck

open LeanVM.Parameters LeanVM.Prover

def eOf (a : Nat) : E := E.ofLimbs (K.ofBits (a * 0x9e3779b97f4a7c15 + 1)) (K.ofBits (a * 31 + 7)) (K.ofBits (a ^^^ 0x5555))

/-- A script run against the challenges `chal 0, chal 1, …`: the scalars sent and the result. -/
def runS {α : Type} (chal : Nat → E) : Nat → Nat → Script α → List E × Option α
  | 0, _, _ => ([], none)
  | _ + 1, _, .ret a => ([], some a)
  | f + 1, i, .send x k => let r := runS chal f i k; (x :: r.1, r.2)
  | f + 1, i, .sample k => runS chal f (i + 1) (k (chal i))
  | _ + 1, _, _ => ([], none)

/-- `k0` lane bits, `lv` bits a lane, `nT` terms, `nL` lanes of data. -/
def check (k0 lv nT nL : Nat) : Bool :=
  let kern := fun t x ↦ eOf (t * 1000 + x + 17)
  let a : Array E := Array.ofFn (n := 2 ^ k0 * nT) fun i ↦ eOf (i.val + 5000)
  let stack : Array K := Array.ofFn (n := nL * 2 ^ lv) fun i ↦ K.ofBits (i.val * 0x2545f4914f6cdd1d + 3)
  let P : Array E := Array.ofFn (n := nL * nT) fun i ↦
    (List.range (2 ^ lv)).foldl (fun s x ↦ s + ofK (stack.getD (i.val / nT * 2 ^ lv + x) 0) * kern (i.val % nT) x) 0
  let lift := fun (a' : Array E) ↦ Array.ofFn (n := 2 ^ lv) fun x ↦
    (List.range nT).foldl (fun s t ↦ s + a'.getD t 0 * kern t x.val) 0
  let w : Array E := Array.ofFn (n := 2 ^ (k0 + lv)) fun i ↦
    (List.range nT).foldl (fun s t ↦ s + a.getD (i.val % 2 ^ k0 * nT + t) 0 * kern t (i.val / 2 ^ k0)) 0
  let p : Array E := Array.ofFn (n := 2 ^ (k0 + lv)) fun i ↦
    if i.val % 2 ^ k0 < nL then ofK (stack.getD (i.val % 2 ^ k0 * 2 ^ lv + i.val / 2 ^ k0) 0) else 0
  let chal := fun i ↦ eOf (i * 7 + 99)
  let spec := runS chal 100 0 (foldRoundsA k0 w p)
  let model := runS chal 100 0 (LaneRounds.rounds lift k0 (LaneRounds.new stack (2 ^ lv) nT a P))
  spec.1 == model.1 && (spec.2.map fun r ↦ (r.1.toList, r.2.toList)) == (model.2.map fun r ↦ (r.1.toList, r.2.toList))

#guard check 3 2 3 5 && check 3 2 2 8 && check 2 3 4 1 && check 4 1 1 3

end ProverAsm.Model.Whir.Induce.LanesCheck
