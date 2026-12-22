import ProverAsm.Model.Ntt.Fused
import ProverAsm.Model.Ntt.HatFast
import ProverAsm.Fast

/-!
# The NTT model on concrete inputs

The twiddles of `standard(6)` against `hatAt` (`hatAtFast`, which reads the table as a literal), `radix8` against its seven twiddles, and
`run_layers` (fused sweeps) and the layers one at a time against the specification's `ntt`. Each
check takes `standard(6)` as an argument, computed once where the check is run, and runs on the
copies of the specification's NTT and of the model compiled with the fields' fast forms.
-/

fast_copy_modules_complete ProverAsm.Model.Ntt

namespace ProverAsm.Model.Ntt.Check

open LeanVM.Parameters LeanVM.Prover

/-- Three lanes of messages of `2^4` words. -/
def msg (l : Nat) : Array K :=
  Array.ofFn (n := 2 ^ 4) fun v ↦ K.ofBits (v.val * 0x9e3779b97f4a7c15 + l * 77 + 1)

def buf : Buf := fun p l ↦ (msg l).getD (p % 2 ^ 4) 0

/-- Two lanes of messages of `2^5` words. -/
def msg5 (l : Nat) : Array K := Array.ofFn (n := 2 ^ 5) fun v ↦ K.ofBits (v.val * 3 + l + 5)

def buf5 : Buf := fun p l ↦ (msg5 l).getD (p % 2 ^ 5) 0

def twiddles (t : AdditiveNtt) : Bool :=
  (List.range 6).all fun layer ↦ (List.range (2 ^ layer)).all fun b ↦
    t.twiddle layer b == hatAtFast (6 - layer - 1) (b * 2 ^ (6 - layer - 1 + 1))

def radix8s (t : AdditiveNtt) : Bool :=
  (List.range 4).all fun layer ↦ (List.range (2 ^ layer)).all fun b ↦
    (t.radix8 layer b).toList == [t.twiddle layer b, t.twiddle (layer + 1) (2 * b),
      t.twiddle (layer + 1) (2 * b + 1), t.twiddle (layer + 2) (4 * b),
      t.twiddle (layer + 2) (4 * b + 1), t.twiddle (layer + 2) (4 * b + 2),
      t.twiddle (layer + 2) (4 * b + 3)]

/-- `run_layers` from layer `2` on `2^6` rows (two radix-4 sweeps) and the layers one at a time. -/
def transforms (t : AdditiveNtt) : Bool :=
  let tws := nttTwiddlesFast 6 4
  (List.range 3).all fun l ↦
    let spec := (ntt tws 4 2 (msg l)).toList
    (col 6 (runLayers t 6 2 buf) l).toList == spec && (col 6 (transformFrom t 6 2 buf) l).toList == spec

/-- `run_layers` from layer `1` (a radix-8 sweep, then a radix-4 one). -/
def transforms5 (t : AdditiveNtt) : Bool :=
  let tws := nttTwiddlesFast 6 5
  (List.range 2).all fun l ↦ (col 6 (runLayers t 6 1 buf5) l).toList == (ntt tws 5 1 (msg5 l)).toList

#guard let t := AdditiveNtt.standard 6; twiddles t && radix8s t && transforms t && transforms5 t

end ProverAsm.Model.Ntt.Check
