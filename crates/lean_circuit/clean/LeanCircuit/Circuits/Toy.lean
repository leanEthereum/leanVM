/-
  LeanCircuit.Circuits.Toy

  A multi-table Clean circuit compiled to leanCircuit:
  - `clean_mul`: 4 rows constraining `a * b + c = 0` in `K` and pushing `(g^i, c)` on a Clean channel.
  - `clean_hash`: 1 row pulling the 4 products, calling Keccak-f[1600] over the standard Keccak channels,
    and pulling the 32-byte digest from the public channel.

  Includes a Lean 4 soundness proof (`cleanMul_sound`) for the Clean multiplication component.
-/

module

public import LeanCircuit.Compile
public import LeanCircuit.Keccak

@[expose] public section

namespace LeanCircuit.Circuits.Toy

open LeanCircuit.Compile

/-- Clean channel carrying `(row_id, product)` from `clean_mul` to `clean_hash`. -/
def wireChan : Channel K (fields 2) :=
  vecChannel "wire_prod" 2

/-- Row body of `clean_mul` in the Clean `Circuit K` monad:
    columns: 0 = idx (structure), 1 = a, 2 = b, 3 = c. -/
def cleanMulBody : Circuit K Unit := do
  let idx := colVar 0
  let a := colVar 1
  let b := colVar 2
  let c := colVar 3
  assertZero (a * b + c)
  Channel.push wireChan #v[idx, c]

/-- Soundness of `cleanMulBody`: any row environment satisfying Clean's constraints satisfies `c = a * b` in `K`. -/
theorem cleanMul_sound (env : Environment K)
    (h : Operations.ConstraintsHold env (cleanMulBody.operations 4)) :
    env.get 3 = env.get 1 * env.get 2 := by
  have h0 : env.get 1 * env.get 2 + env.get 3 = 0 := by
    simp only [cleanMulBody, colVar, circuit_norm] at h
    exact h
  have hadd := congrArg (fun x => x + env.get 3) h0
  simp only [add_assoc, zero_add] at hadd
  have hself : env.get 3 + env.get 3 = 0 := CharTwo.add_self_eq_zero (env.get 3)
  rw [hself, add_zero] at hadd
  exact hadd.symm

/-- Row body of `clean_hash` in the Clean `Circuit K` monad:
    columns: 0 = req (structure), 1..4 = vals, 5..20 = out[0..16]. -/
def cleanHashBody : Circuit K Unit := do
  let req := colVar 0
  let vals : Vector (Expression K) 4 := Vector.ofFn fun i => colVar (1 + i.val)
  let out : Vector (Expression K) 16 := Vector.ofFn fun i => colVar (5 + i.val)
  for i in [:4] do
    Channel.pull wireChan #v[constWord (gpowWord i.toUInt64), vals[i]!]
  let input : Vector (Expression K) 25 := Vector.ofFn fun i =>
    if h : i.val < 4 then vals[i.val]
    else if i.val = 4 then constWord 0x01
    else if i.val = 16 then constWord 0x8000000000000000
    else constWord 0
  keccakCallWide req input out
  Channel.pull publicChan #v[out[0], out[1], out[2], out[3]]

/-- Build the compiled `LCIR1` circuit from Clean. -/
def buildCircuit : Except String Ir.Circuit := do
  let c0 : Ir.Channels := {}
  let (pubId, c1) := c0.fresh
  let (wireId, c2) := c1.fresh
  let (kc, _) := c2.freshKeccak
  let cmap := ("wire_prod", wireId) :: standardChannelMap pubId kc

  let mulCols : Array Ir.Column :=
    #[ { name := "idx", kind := .structure (Ir.Structure.gpowIndex 0 1 2) }
     , { name := "a", kind := .committed 0 }
     , { name := "b", kind := .committed 0 }
     , { name := "c", kind := .committed 0 } ]
  let mulTable ← compileCleanTable "clean_mul" 4 2 mulCols cmap cleanMulBody

  let mut hashCols : Array Ir.Column :=
    #[ { name := "req", kind := .structure (Ir.Structure.constant (gpowWord 1)) } ]
  for i in [:4] do
    hashCols := hashCols.push { name := s!"v_{i}", kind := .committed 0 }
  for i in [:16] do
    hashCols := hashCols.push { name := s!"out_{i}", kind := .committed 0 }
  let hashTable ← compileCleanTable "clean_hash" 1 0 hashCols cmap cleanHashBody

  return {
    name := "clean_toy"
    publicChannel := pubId
    keccakChannels := kc
    keccakRows := 1
    tables := #[mulTable, hashTable]
  }

/-- Generate a matching `LCWT1` witness for the default sample inputs. -/
def buildWitness : Ir.Witness := Id.run do
  let pairs : Array (UInt64 × UInt64) := #[(3, 5), (7, 11), (13, 17), (19, 23)]
  let mut colA : Array UInt64 := #[]
  let mut colB : Array UInt64 := #[]
  let mut colC : Array UInt64 := #[]
  for (x, y) in pairs do
    colA := colA.push x
    colB := colB.push y
    colC := colC.push (mulKWord x y)

  let mut kIn : Array UInt64 := Array.replicate 25 0
  for i in [:4] do
    kIn := kIn.set! i colC[i]!
  kIn := kIn.set! 4 0x01
  kIn := kIn.set! 16 0x8000000000000000
  let kOut := Keccak.keccakF kIn

  let mut hashCols : Array (Array UInt64) := #[]
  for i in [:4] do
    hashCols := hashCols.push #[colC[i]!]
  for i in [:16] do
    hashCols := hashCols.push #[kOut[i]!]

  return {
    publicInput := Keccak.digestBytes kOut
    tables := #[#[colA, colB, colC], hashCols]
    keccak := #[{ req := gpowWord 1, wide := true, full := false, input := kIn }]
  }

end LeanCircuit.Circuits.Toy
