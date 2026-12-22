import ProverAsm.Model.Gkr.Vertical.Model
import ProverAsm.Fast

/-!
# The vertical kernels on concrete layers

`message`, two rounds of `fold` (from rows, then from the groups the first wrote) and `toRows`
against the specification's round polynomial (`gkrRound 2` of the one tree, `spec`) and fold
(`foldStride 2`), on three trees stored as prefixes of different lengths with runs of identity
rows, whole groups of them skipped; and `productsInto` against the four-tuples' products. The
checks run on the copies compiled with the fields' fast forms: the specification's
(`ProverAsm.Fast`) and the model's (the products' checks copy `Base` with the rest of
`ProverAsm.Model.Gkr`).
-/

fast_copy_modules_complete ProverAsm.Model.Gkr.Vertical.Model

namespace ProverAsm.Model.Gkr.Vertical.Check

open LeanVM.Parameters LeanVM.Prover

def elt (k : Nat) : E := E.ofLimbs (K.ofBits (k * 0x9e3779b97f4a7c15 + 1)) (K.ofBits (k * 31 + 7)) (K.ofBits (k ^ 3))

/-- A stored prefix of `len` entries, its rows in `ones` the identity. -/
def stored (len salt : Nat) (ones : List (Nat × Nat)) : Array E :=
  Array.ofFn (n := len) fun i ↦
    if ones.any fun r ↦ r.1 ≤ i.1 / 4 && i.1 / 4 < r.2 then 1 else elt (i.1 + 1000 * salt)

/-- The specification's round polynomial of one tree's round: `gkrRound 2` with the combiner `0`,
whose message is `msg4`. -/
def spec (T : Array E) (rest : List E) : List E := gkrRound 2 0 ⟨T, #[], #[], rest⟩

def vars (n : Nat) : List E := (List.range n).map fun i ↦ elt (77 * i + 5)

/-- `message` of a row table of `2^(n+1)` rows against the round polynomial. -/
def messageOk (n len : Nat) (ones : List (Nat × Nat)) : Bool :=
  let v := stored len 1 ones
  let rest := elt 3 :: vars n
  let p := spec (fullT v (2 ^ (n + 1))) rest
  (List.finRange 4).all fun i ↦ message v ones (SplitEq.new (vars n)) i == msg4 p i

/-- Two rounds of `fold` on three trees of `2^(n+2)` rows: the rows written and the messages. -/
def foldOk (n : Nat) (lens : Fin 3 → Nat) (ones : Fin 3 → List (Nat × Nat)) : Bool :=
  let rows := 2 ^ (n + 2)
  -- Each tree's rows built once: the folds' lazy groups read them on every access.
  let rowsOf := (List.finRange 3).map fun t ↦ stored (lens t) t.1 (ones t)
  let v := fun t : Fin 3 ↦ rowsOf.getD t.1 #[]
  let r₁ := elt 11
  let r₂ := elt 12
  let (outs, msgs) := fold (fun t ↦ ⟨.rows (v t), ones t⟩) r₁ (SplitEq.new (vars n))
  let ones₁ := fun t ↦ coarsen (ones t) 1
  let T₁ := fun t ↦ foldStride 2 r₁ (fullT (v t) rows)
  let (outs₂, msgs₂) := fold (fun t ↦ ⟨.groups (outs t), ones₁ t⟩) r₂ (SplitEq.new ((vars n).drop 1))
  let T₂ := fun t ↦ foldStride 2 r₂ (T₁ t)
  (List.finRange 3).all fun t ↦
    let p₁ := spec (T₁ t) (elt 3 :: vars n)
    let p₂ := spec (T₂ t) (elt 3 :: (vars n).drop 1)
    (fullT (toRows (outs t) (ones₁ t)) (rows / 2)).toList == (T₁ t).toList &&
    (fullT (toRows (outs₂ t) (coarsen (ones₁ t) 1)) (rows / 4)).toList == (T₂ t).toList &&
    (List.finRange 4).all fun i ↦ msgs t i == msg4 p₁ i && msgs₂ t i == msg4 p₂ i

def productsOk (len : Nat) : Bool :=
  let c := stored len 2 []
  let p := productsInto c
  p.size == 16 * (len / 64) &&
    (List.range p.size).all fun i ↦
      p.getD i 0 == (c.getD (4 * i) 0 * c.getD (4 * i + 1) 0) * (c.getD (4 * i + 2) 0 * c.getD (4 * i + 3) 0)

#guard messageOk 3 64 []
#guard messageOk 4 100 [(0, 16), (20, 22)]
#guard productsOk 200
#guard foldOk 3 ![128, 70, 33] ![[(2, 7)], [(0, 32)], [(0, 3), (5, 12)]]

end ProverAsm.Model.Gkr.Vertical.Check
