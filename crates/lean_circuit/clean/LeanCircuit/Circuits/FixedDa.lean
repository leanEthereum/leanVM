/-
  LeanCircuit.Circuits.FixedDa

  Full Clean circuit for fixed-key LeanDA (1..=32 blobs under one circuit key), compiling directly
  to `LCIR1` (`verifier::circuit::Circuit`), with Lean 4 soundness proofs for extension-field
  multiplication, Reed-Solomon weight factors, and blob-count / padding-root enforcement
  (`eMul_sound`, `daFactor_sound`, `daBlobsRow_sound`).
-/

module

public import LeanCircuit.Circuits.Common

@[expose] public section

namespace LeanCircuit.Circuits.FixedDa

open LeanCircuit.Compile
open LeanCircuit.Circuits.Common

def POSITION_BITS : Nat := 14
def FACTORS : Nat := 13
def CELL_ROWS : Nat := 8
def ROW_SYMBOLS : Nat := 17
def CELL_SYMBOLS : Nat := 128
def CELLS_PER_ROW : Nat := 128
def DA_MAX_ROWS : Nat := 32
def LEAVES : Nat := DA_MAX_ROWS * CELLS_PER_ROW
def CODEWORD_SYMBOLS : Nat := 1 <<< POSITION_BITS

/-- Signed exponent modulo `2^64 - 1`, matching `da.rs::exponent`. -/
def signedExp (e : Int) : UInt64 :=
  let m : Int := (0xFFFFFFFFFFFFFFFF : UInt64).toNat
  let r := ((e % m) + m) % m
  r.toNat.toUInt64

/-- Standard additive NTT over `K`, matching `pcs::ntt::AdditiveNttF64::standard`. -/
structure AdditiveNtt where
  rows : Array UInt64
  dim : Nat

def AdditiveNtt.standard (dim : Nat) : AdditiveNtt := Id.run do
  let mut rows : Array UInt64 := #[]
  let mut s : Array UInt64 := (Array.range dim).map fun j => (1 : UInt64) <<< j.toUInt64
  for _ in [:dim] do
    let first := s[0]!
    let rest := s.extract 1 s.size
    let inv := invKWord first
    for v in rest do
      rows := rows.push (mulKWord v inv)
    let mut next : Array UInt64 := Array.mkEmpty rest.size
    for v in rest do
      next := next.push (mulKWord v (v ^^^ first))
    s := next
  return { rows := rows, dim := dim }

def AdditiveNtt.twiddle (ntt : AdditiveNtt) (layer block : Nat) : UInt64 := Id.run do
  let i := ntt.dim - layer - 1
  let start := i * ntt.dim - i * (i + 1) / 2
  let mut acc : UInt64 := 0
  for j in [:layer] do
    if (block >>> j) &&& 1 == 1 then
      acc := acc ^^^ ntt.rows[start + j]!
  return acc

def vhatBasis (ntt : AdditiveNtt) (j : Nat) : Array (Nat × UInt64) := Id.run do
  let mut terms : Array (Nat × UInt64) := #[(j, 1)]
  for k in [j + 1 : POSITION_BITS] do
    terms := terms.push (k, ntt.twiddle (FACTORS - j) (1 <<< (k - j - 1)))
  return terms

def strideSteps (stride : UInt64) (bits : Nat) : Array UInt64 :=
  (Array.range bits).map fun i => stride <<< i.toUInt64

/-- Merkle root (4 little-endian `UInt64` lanes) of a padding blob (128 identical zero cells),
    matching `lean_da::root_of_padding_blob()`. -/
def padBlobRoot : Array UInt64 := Id.run do
  let mut node := Keccak.keccak256Lanes (ByteArray.mk (Array.replicate (CELL_SYMBOLS * 16) 0))
  for _ in [:7] do
    let bytes := Keccak.digestBytes node
    node := Keccak.keccak256Lanes (bytes ++ bytes)
  return node

/-! ## Lean 4 soundness proofs for `E` multiplication, DA weight factor, and blob count / padding -/

/-- Clean subcircuit enforcing `(c0, c1) = (a0, a1) * (b0, b1)` in `E = K[y]/(y^2 + x*y + 1)`. -/
def eMulBody : Circuit K Unit := do
  let a0 := colVar 0; let a1 := colVar 1
  let b0 := colVar 2; let b1 := colVar 3
  let c0 := colVar 4; let c1 := colVar 5
  let (p0, p1) := eMulExpr a0 a1 b0 b1
  assertZero (c0 + p0)
  assertZero (c1 + p1)

theorem eMul_sound (env : Environment K)
    (h : Operations.ConstraintsHold env (eMulBody.operations 6)) :
    env.get 4 = env.get 0 * env.get 2 + env.get 1 * env.get 3 ∧
    env.get 5 = env.get 0 * env.get 3 + env.get 1 * env.get 2 + env.get 1 * env.get 3 * G := by
  simp only [eMulBody, eMulExpr, colVar, constWord, circuit_norm, forall_eq_or_imp, forall_eq] at h
  rcases h with ⟨h0, h1⟩
  have h2 : K.ofUInt64 2 = G := rfl
  rw [h2] at h1
  constructor
  · have := congrArg (fun t => t + (env.get 0 * env.get 2 + env.get 1 * env.get 3)) h0
    simp only [zero_add] at this
    calc env.get 4
        = env.get 4 + ((env.get 0 * env.get 2 + env.get 1 * env.get 3)
            + (env.get 0 * env.get 2 + env.get 1 * env.get 3)) := by rw [CharTwo.add_self_eq_zero, add_zero]
      _ = env.get 4 + (env.get 0 * env.get 2 + env.get 1 * env.get 3)
            + (env.get 0 * env.get 2 + env.get 1 * env.get 3) := by ring
      _ = env.get 0 * env.get 2 + env.get 1 * env.get 3 := this
  · have := congrArg (fun t => t + (env.get 0 * env.get 3 + env.get 1 * env.get 2 + env.get 1 * env.get 3 * G)) h1
    simp only [zero_add] at this
    calc env.get 5
        = env.get 5 + ((env.get 0 * env.get 3 + env.get 1 * env.get 2 + env.get 1 * env.get 3 * G)
            + (env.get 0 * env.get 3 + env.get 1 * env.get 2 + env.get 1 * env.get 3 * G)) := by
              rw [CharTwo.add_self_eq_zero, add_zero]
      _ = env.get 5 + (env.get 0 * env.get 3 + env.get 1 * env.get 2 + env.get 1 * env.get 3 * G)
            + (env.get 0 * env.get 3 + env.get 1 * env.get 2 + env.get 1 * env.get 3 * G) := by ring
      _ = env.get 0 * env.get 3 + env.get 1 * env.get 2 + env.get 1 * env.get 3 * G := this

/-- Clean subcircuit enforcing `factor = 1 + z_j * vhat_j` in `E` (`vhat_j ∈ K`). -/
def daFactorBody : Circuit K Unit := do
  let z0 := colVar 0; let z1 := colVar 1
  let vhat := colVar 2
  let f0 := colVar 3; let f1 := colVar 4
  assertZero (f0 + (z0 * vhat + constWord 1))
  assertZero (f1 + z1 * vhat)

theorem daFactor_sound (env : Environment K)
    (h : Operations.ConstraintsHold env (daFactorBody.operations 5)) :
    env.get 3 = env.get 0 * env.get 2 + 1 ∧ env.get 4 = env.get 1 * env.get 2 := by
  simp only [daFactorBody, colVar, constWord, circuit_norm, forall_eq_or_imp, forall_eq] at h
  rcases h with ⟨h0, h1⟩
  have hOne : K.ofUInt64 1 = 1 := rfl
  rw [hOne] at h0
  constructor
  · have := congrArg (fun t => t + (env.get 0 * env.get 2 + 1)) h0
    simp only [zero_add] at this
    calc env.get 3
        = env.get 3 + ((env.get 0 * env.get 2 + 1) + (env.get 0 * env.get 2 + 1)) := by
            rw [CharTwo.add_self_eq_zero, add_zero]
      _ = env.get 3 + (env.get 0 * env.get 2 + 1) + (env.get 0 * env.get 2 + 1) := by ring
      _ = env.get 0 * env.get 2 + 1 := this
  · have := congrArg (fun t => t + env.get 1 * env.get 2) h1
    simp only [zero_add] at this
    calc env.get 4
        = env.get 4 + (env.get 1 * env.get 2 + env.get 1 * env.get 2) := by
            rw [CharTwo.add_self_eq_zero, add_zero]
      _ = env.get 4 + env.get 1 * env.get 2 + env.get 1 * env.get 2 := by ring
      _ = env.get 1 * env.get 2 := this

/-- Clean subcircuit for one row of `da blobs`: enforces booleanity of `(isActive, nextActive, isLastActive)`,
    monotonicity (`isActive = 0 → nextActive = 0`), transition (`isLastActive = 1 ↔ isActive = 1 ∧ nextActive = 0`),
    and pins `blobRoot[0..4]` to `pad` whenever `isActive = 0`. -/
def daBlobsRowBody (pad : Vector UInt64 4) : Circuit K Unit := do
  let r0 := colVar 0; let r1 := colVar 1; let r2 := colVar 2; let r3 := colVar 3
  let isActive := colVar 4
  let nextActive := colVar 5
  let isLastActive := colVar 6
  assertZero (isActive * isActive + isActive)
  assertZero (nextActive * nextActive + nextActive)
  assertZero (isLastActive * isLastActive + isLastActive)
  assertZero (nextActive * (isActive + constWord 1))
  assertZero (isLastActive + isActive + nextActive)
  assertZero ((isActive + constWord 1) * (r0 + constWord pad[0]))
  assertZero ((isActive + constWord 1) * (r1 + constWord pad[1]))
  assertZero ((isActive + constWord 1) * (r2 + constWord pad[2]))
  assertZero ((isActive + constWord 1) * (r3 + constWord pad[3]))

private theorem char2_eq_of_add_zero {x y : K} (h : x + y = 0) : x = y := by
  have := congrArg (· + y) h
  simpa [add_assoc, CharTwo.add_self_eq_zero] using this

private theorem char2_bool_of_sq_add_self {x : K} (h : x * x + x = 0) : x = 0 ∨ x = 1 := by
  have hmul : x * (x + 1) = 0 := by
    calc x * (x + 1) = x * x + x := by ring
      _ = 0 := h
  rcases mul_eq_zero.mp hmul with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (char2_eq_of_add_zero h1)

theorem daBlobsRow_sound (pad : Vector UInt64 4) (env : Environment K)
    (h : Operations.ConstraintsHold env ((daBlobsRowBody pad).operations 7)) :
    (env.get 4 = 0 ∨ env.get 4 = 1) ∧
    (env.get 5 = 0 ∨ env.get 5 = 1) ∧
    (env.get 6 = 0 ∨ env.get 6 = 1) ∧
    (env.get 4 = 0 → env.get 5 = 0) ∧
    (env.get 6 = 1 ↔ env.get 4 = 1 ∧ env.get 5 = 0) ∧
    (env.get 4 = 0 →
      env.get 0 = K.ofUInt64 pad[0] ∧
      env.get 1 = K.ofUInt64 pad[1] ∧
      env.get 2 = K.ofUInt64 pad[2] ∧
      env.get 3 = K.ofUInt64 pad[3]) := by
  simp only [daBlobsRowBody, colVar, constWord, circuit_norm, forall_eq_or_imp, forall_eq] at h
  rcases h with ⟨hb4, hb5, hb6, hmono, htr, hp0, hp1, hp2, hp3⟩
  have hOne : K.ofUInt64 1 = 1 := rfl
  rw [hOne] at hmono hp0 hp1 hp2 hp3
  have h4 := char2_bool_of_sq_add_self hb4
  have h5 := char2_bool_of_sq_add_self hb5
  have h6 := char2_bool_of_sq_add_self hb6
  have hMonoImpl : env.get 4 = 0 → env.get 5 = 0 := by
    intro h0
    rw [h0, zero_add, mul_one] at hmono
    exact hmono
  refine ⟨h4, h5, h6, hMonoImpl, ?_, ?_⟩
  · constructor
    · intro h6_1
      rcases h4 with h4_0 | h4_1
      · have h5_0 := hMonoImpl h4_0
        rw [h6_1, h4_0, h5_0, add_zero, add_zero] at htr
        exact absurd htr one_ne_zero
      · rcases h5 with h5_0 | h5_1
        · exact ⟨h4_1, h5_0⟩
        · rw [h6_1, h4_1, h5_1, CharTwo.add_self_eq_zero, zero_add] at htr
          exact absurd htr one_ne_zero
    · rintro ⟨h4_1, h5_0⟩
      rw [h4_1, h5_0, add_zero] at htr
      exact char2_eq_of_add_zero htr
  · intro h4_0
    rw [h4_0, zero_add, one_mul] at hp0 hp1 hp2 hp3
    exact ⟨char2_eq_of_add_zero hp0, char2_eq_of_add_zero hp1,
           char2_eq_of_add_zero hp2, char2_eq_of_add_zero hp3⟩

/-! ## Table bodies of FixedDaCircuit -/

def daCellsExtend (weightCh accCh : UInt64) (message : Array (Expression K)) (bits : Nat) : TB Unit := do
  let mut weights : Array (Array (Expression K)) := Array.mkEmpty ROW_SYMBOLS
  for s in [:ROW_SYMBOLS] do
    weights := weights.push (← TB.committedArray s!"weight {s}" 2)
  let acc ← TB.committedArray "acc" 2
  let mut sum0 := acc[0]!
  let mut sum1 := acc[1]!
  for s in [:ROW_SYMBOLS] do
    let w := weights[s]!
    let valid := (Array.range CELL_ROWS).map fun r =>
      if ROW_SYMBOLS * r + s < CELL_SYMBOLS then (1 : UInt64) else 0
    let stepsS := (Array.range bits).map fun i =>
      if i < 3 then (17 : UInt64) <<< i.toUInt64 else (128 : UInt64) <<< (i - 3).toUInt64
    let id ← TB.structureCol s!"weight id {s}" (Ir.Structure.gpowAffine s.toUInt64 stepsS)
    let tuple := #[constWord weightCh, id, w[0]!, w[1]!]
    if valid.all (· == 1) then
      TB.flush .pull tuple none
    else
      let gate ← TB.structureCol s!"weight gate {s}" (Ir.Structure.byLowBits valid)
      TB.constrain ((gate + constWord 1) * w[0]!)
      TB.constrain ((gate + constWord 1) * w[1]!)
      TB.flush .pull tuple (some gate)
    let (p0, p1) := eMulExpr w[0]! w[1]! message[2 * s]! message[2 * s + 1]!
    sum0 := sum0 + p0
    sum1 := sum1 + p1
  let skip := (Array.range bits).map fun i =>
    ((1 : UInt64) <<< i.toUInt64) + (if i >= 10 then ((1 : UInt64) <<< (i - 10).toUInt64) else 0)
  let id ← TB.structureCol "sum id" (Ir.Structure.gpowAffine 0 skip)
  let next ← TB.structureCol "next sum id" (Ir.Structure.gpowAffine 1 skip)
  TB.pull #[constWord accCh, id, acc[0]!, acc[1]!]
  TB.push #[constWord accCh, next, sum0, sum1]

def daWeightsBody (ntt : AdditiveNtt) (zCh weightCh : UInt64) : TB Unit := do
  let zInId ← TB.structureCol "z in id" (rowIds 0 1 POSITION_BITS)
  let zOutId ← TB.structureCol "z out id" (rowIds 1 1 POSITION_BITS)
  let mut zPows : Array (Array (Expression K)) := Array.mkEmpty FACTORS
  for j in [:FACTORS] do
    zPows := zPows.push (← TB.committedArray s!"z {j}" 2)
  let zp0 := zPows[0]!
  TB.pull #[constWord zCh, zInId, zp0[0]!, zp0[1]!]
  TB.push #[constWord zCh, zOutId, zp0[0]!, zp0[1]!]
  for j in [1 : FACTORS] do
    let prevZp := zPows[j - 1]!
    let curZp := zPows[j]!
    let (sq0, sq1) := eSquareExpr prevZp[0]! prevZp[1]!
    TB.assertEq curZp[0]! sq0
    TB.assertEq curZp[1]! sq1
  let mut factors : Array (Array (Expression K)) := Array.mkEmpty FACTORS
  for j in [:FACTORS] do
    let mut vhat := Ir.Structure.empty
    for (bit, v) in vhatBasis ntt j do
      vhat := Ir.Structure.add vhat (Ir.Structure.scaled (Ir.Structure.bitIndicator bit) v)
    let vhatCol ← TB.structureCol s!"vhat {j}" vhat
    let f ← TB.committedArray s!"factor {j}" 2
    let curZp := zPows[j]!
    TB.assertEq f[0]! (curZp[0]! * vhatCol + constWord 1)
    TB.assertEq f[1]! (curZp[1]! * vhatCol)
    factors := factors.push f
  let mut products : Array (Array (Expression K)) := Array.mkEmpty (FACTORS - 1)
  for j in [1 : FACTORS] do
    products := products.push (← TB.committedArray s!"product {j}" 2)
  let mut prev := factors[0]!
  for j in [:FACTORS - 1] do
    let prod := products[j]!
    let nxt := factors[j + 1]!
    let (q0, q1) := eMulExpr prev[0]! prev[1]! nxt[0]! nxt[1]!
    TB.assertEq prod[0]! q0
    TB.assertEq prod[1]! q1
    prev := prod
  let weight := prev
  for b in [:DA_MAX_ROWS] do
    let id ← TB.structureCol s!"weight id {b}" (rowIds (CODEWORD_SYMBOLS.toUInt64 * b.toUInt64) 1 POSITION_BITS)
    TB.push #[constWord weightCh, id, weight[0]!, weight[1]!]

def daMerkleBody (merkleReqs cellBase cellStride blobRootCh : UInt64) : TB Unit := do
  let bits := Ir.log2Ceil (LEAVES.toUInt64 - 1)
  let leftChild ← TB.committedArray "left" 16
  let rightChild ← TB.committedArray "right" 16
  let children := #[leftChild, rightChild]
  let inner := Ir.Structure.lessThan (LEAVES.toUInt64 / 2 - 1) bits
  let leaf := Ir.Structure.add (Ir.Structure.constant 1) inner
  for side in [:2] do
    let node := Ir.Structure.gpowAffine (merkleReqs + 1 + side.toUInt64) (strideSteps 2 bits)
    let cellExp := signedExp ((cellBase.toNat : Int) + (cellStride.toNat : Int) * (2 + (side : Int) - (LEAVES : Int)))
    let cell := Ir.Structure.gpowAffine cellExp (strideSteps (2 * cellStride) bits)
    let reqSt := Ir.Structure.add (Ir.Structure.times inner node) (Ir.Structure.times leaf cell)
    let reqCol ← TB.structureCol s!"child req {side}" reqSt
    TB.emit (keccakOutputs reqCol (.wide children[side]!) none)
  let req ← TB.structureCol "req" (rowIds merkleReqs 1 bits)
  let message := leftChild.extract 0 4 ++ rightChild.extract 0 4
  TB.emit (keccakInputs req (oneBlockExpr message) none)
  let isBlobParent ← TB.structureCol "is blob parent"
    (Ir.Structure.add (Ir.Structure.lessThan 31 bits) (Ir.Structure.lessThan 15 bits))
  let blobIdLeft ← TB.structureCol "blob id left"
    (Ir.Structure.gpowAffine (signedExp (-30)) (strideSteps 2 bits))
  let blobIdRight ← TB.structureCol "blob id right"
    (Ir.Structure.gpowAffine (signedExp (-29)) (strideSteps 2 bits))
  TB.flush .push (#[constWord blobRootCh, blobIdLeft] ++ leftChild.extract 0 4) (some isBlobParent)
  TB.flush .push (#[constWord blobRootCh, blobIdRight] ++ rightChild.extract 0 4) (some isBlobParent)

def daBlobsBody (blobRootCh activeCh countCh : UInt64) : TB Unit := do
  let bits := Ir.log2Ceil DA_MAX_ROWS.toUInt64
  let pad := padBlobRoot
  let blobRoot ← TB.committedArray "blob root" 4
  let isActive ← TB.boolean "is active"
  let nextActive ← TB.boolean "next active"
  let isLastActive ← TB.boolean "is last active"
  let id ← TB.structureCol "id" (rowIds 0 1 bits)
  let nextId ← TB.structureCol "next id" (rowIds 1 1 bits)
  let counts := (Array.range DA_MAX_ROWS).map fun b => (b + 1).toUInt64
  let count ← TB.structureCol "count" (Ir.Structure.byLowBits counts)
  TB.constrain (nextActive * (isActive + constWord 1))
  TB.constrain (isLastActive + isActive + nextActive)
  for l in [:4] do
    TB.constrain ((isActive + constWord 1) * (blobRoot[l]! + constWord pad[l]!))
  TB.pull (#[constWord blobRootCh, id] ++ blobRoot)
  TB.pull #[constWord activeCh, id, isActive]
  TB.push #[constWord activeCh, nextId, nextActive]
  TB.flush .push #[constWord countCh, count] (some isLastActive)

def daHeadBody (merkleReqs headReqs zCh accCh activeCh countCh : UInt64) : TB Unit := do
  let blobs := DA_MAX_ROWS.toUInt64
  let root ← TB.committedArray "root" 16
  let nBlobs ← TB.committed "n_blobs"
  let commitment ← TB.committedArray "commitment" 16
  let z ← TB.committedArray "z" 2
  TB.emit (keccakOutputs (constWord (gpowWord merkleReqs)) (.wide root) none)
  let countMsg := root.extract 0 4 ++ #[nBlobs, constWord 0, constWord 0, constWord 0]
  TB.emit (keccakCall (constWord (gpowWord headReqs)) (oneBlockExpr countMsg) (.wide commitment) none)
  let digestMsg := commitment.extract 0 4 ++ #[z[0]!, z[1]!, constWord 0, constWord 0]
  TB.emit (keccakInputs (constWord (gpowWord (headReqs + 1))) (oneBlockExpr digestMsg) none)
  TB.push #[constWord zCh, constWord (gpowWord 0), z[0]!, z[1]!]
  TB.pull #[constWord zCh, constWord (gpowWord CODEWORD_SYMBOLS.toUInt64), z[0]!, z[1]!]
  let blobRows := (CELL_ROWS * CELLS_PER_ROW).toUInt64
  for b in [:blobs.toNat] do
    let b64 := b.toUInt64
    let start := gpowWord (b64 * (blobRows + 1))
    let stop := gpowWord (b64 * (blobRows + 1) + blobRows)
    TB.push #[constWord accCh, constWord start, constWord 0, constWord 0]
    TB.pull #[constWord accCh, constWord stop, constWord 0, constWord 0]
  TB.push #[constWord activeCh, constWord (gpowWord 0), constWord 1]
  TB.pull #[constWord activeCh, constWord (gpowWord blobs), constWord 0]
  TB.pull #[constWord countCh, nBlobs]

/-! ## Full FixedDaCircuit (1..=32 blobs) -/

def buildFixedDaCircuit : Except String Ir.Circuit := do
  let blobs := DA_MAX_ROWS.toUInt64
  let ch0 : Ir.Channels := {}
  let (shared, ch) := SharedChannels.fresh ch0
  let (weightCh, ch) := ch.fresh
  let (accCh, ch) := ch.fresh
  let (zCh, ch) := ch.fresh
  let (blobRootCh, ch) := ch.fresh
  let (activeCh, ch) := ch.fresh
  let (countCh, ch) := ch.fresh
  let reqs0 : Requests := {}
  let (merkleReqs, reqs) := reqs0.take (LEAVES.toUInt64 - 1)
  let (headReqs, reqs) := reqs.take 2
  let mut tables : Array Ir.Table := #[]
  let ntt := AdditiveNtt.standard POSITION_BITS

  let (cells, cellsTbl, _ch, reqs) ← buildSponge shared ch reqs {
    name := "da cells"
    groups := LEAVES.toUInt64
    header := #[]
    items := 0
    itemChannel := 0
    itemStride := 0
    itemOffset := fun _ => 0
    free := 2 * CELL_SYMBOLS
    wideDigest := true
    extend := some (daCellsExtend weightCh accCh)
  }
  tables := tables.push cellsTbl

  let (_, weightsTbl) ← TB.run "da weights" CODEWORD_SYMBOLS.toUInt64 shared.cmap (daWeightsBody ntt zCh weightCh)
  tables := tables.push weightsTbl

  let (cellBase, cellStride) := cells.digestRequests
  let (_, merkleTbl) ← TB.run "da merkle" (LEAVES.toUInt64 - 1) shared.cmap
    (daMerkleBody merkleReqs cellBase cellStride blobRootCh)
  tables := tables.push merkleTbl

  let (_, blobsTbl) ← TB.run "da blobs" blobs shared.cmap (daBlobsBody blobRootCh activeCh countCh)
  tables := tables.push blobsTbl

  let (_, headTbl) ← TB.run "da head" 1 shared.cmap
    (daHeadBody merkleReqs headReqs zCh accCh activeCh countCh)
  tables := tables.push headTbl

  let parts := #[.constant emptyListDigest, .constant emptyListDigest, .list (headReqs + 1)]
  let (_, stmtTbl, _reqs) ← buildStatement shared reqs parts
  tables := tables.push stmtTbl

  let calls := LEAVES.toUInt64 * 2 * CELL_ROWS.toUInt64 + (LEAVES.toUInt64 - 1) + 2 + 1
  return {
    name := "leanDA fixed"
    publicChannel := shared.publicId
    keccakChannels := shared.keccak
    keccakRows := calls
    tables := tables
  }

end LeanCircuit.Circuits.FixedDa
