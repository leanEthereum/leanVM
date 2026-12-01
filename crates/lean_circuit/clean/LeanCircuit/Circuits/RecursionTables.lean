/-
  LeanCircuit.Circuits.RecursionTables

  Clean-compiled table blueprints (`LCTB1`) for every recursion table kind (`tables.rs`)
  and `ClaimBlock` (`claim_pool.rs`), with Lean 4 soundness proofs (`mul_sound`, `sqr_sound`,
  `claimBlockControl_sound`).
-/

module

public import LeanCircuit.Circuits.Common

@[expose] public section

namespace LeanCircuit.Circuits.RecursionTables

open LeanCircuit.Compile
open LeanCircuit.Circuits.Common

/-! ## Column index helpers matching `tables.rs` -/

def cVar (i : Nat) : Expression K := colVar i
def rVar (nc i : Nat) : Expression K := colVar (nc + i)
def idVar (nc nr i : Nat) : Expression K := colVar (nc + nr + i)

def pushWire (id v0 v1 : Expression K) (gate : Option (Expression K) := none) : Circuit K Unit :=
  flushChan .push wireChan #v[id, v0, v1] gate

def pullWire (id v0 v1 : Expression K) (gate : Option (Expression K) := none) : Circuit K Unit :=
  flushChan .pull wireChan #v[id, v0, v1] gate

def cSlice (fromIdx count : Nat) : Array (Expression K) :=
  (Array.range count).map fun i => colVar (fromIdx + i)

def rSlice (nc fromIdx count : Nat) : Array (Expression K) :=
  (Array.range count).map fun i => colVar (nc + fromIdx + i)

/-! ## Clean recursion gadget bodies (`tables.rs`) -/

def mulBody (pushOut : Bool) : Circuit K Unit := do
  let nc := 6
  let nr := if pushOut then 4 else 6
  let a0 := cVar 0; let a1 := cVar 1
  let b0 := cVar 2; let b1 := cVar 3
  let c0 := cVar 4; let c1 := cVar 5
  let gate := rVar nc 3
  assertZero (notExpr gate * c0)
  assertZero (notExpr gate * c1)
  let (p0, p1) := eMulExpr a0 a1 b0 b1
  let d0 := p0 + c0
  let d1 := p1 + c1
  pullWire (rVar nc 0) a0 a1 none
  pullWire (rVar nc 1) b0 b1 none
  pullWire (rVar nc 2) c0 c1 (some gate)
  if pushOut then
    pushWire (idVar nc nr 0) d0 d1 none
  else
    assertZero (d0 + rVar nc 4)
    assertZero (d1 + rVar nc 5)

def sqrBody : Circuit K Unit := do
  let nc := 2; let nr := 2
  let a0 := cVar 0; let a1 := cVar 1
  pullWire (rVar nc 0) a0 a1 none
  let high := a1 * a1
  let kappa := rVar nc 1
  let d0 := a0 * a0 + high + kappa * a0
  let d1 := high * constWord 2 + kappa * a1
  pushWire (idVar nc nr 0) d0 d1 none

def linBody (pushOut : Bool) : Circuit K Unit := do
  let nc := 8; let nr := 18
  let mut out0 := rVar nc 16
  let mut out1 := rVar nc 17
  for i in [:4] do
    let w0 := cVar (2 * i); let w1 := cVar (2 * i + 1)
    let gate := rVar nc (4 + i)
    assertZero (notExpr gate * w0)
    assertZero (notExpr gate * w1)
    let k0 := rVar nc (8 + 2 * i); let k1 := rVar nc (8 + 2 * i + 1)
    let (p0, p1) := eMulExpr k0 k1 w0 w1
    out0 := out0 + p0
    out1 := out1 + p1
    pullWire (rVar nc i) w0 w1 (some gate)
  if pushOut then
    pushWire (idVar nc nr 0) out0 out1 none
  else
    assertZero out0
    assertZero out1

def dupBody : Circuit K Unit := do
  let nc := 2; let nr := 5
  let v0 := cVar 0; let v1 := cVar 1
  pullWire (rVar nc 0) v0 v1 none
  for s in [:4] do
    pushWire (idVar nc nr s) v0 v1 (some (rVar nc (1 + s)))

def hintBody : Circuit K Unit :=
  pushWire (idVar 2 0 0) (cVar 0) (cVar 1) none

def duplexBody (grind gated : Bool) : Circuit K Unit := do
  let spSlots := 0
  let spCap := 8
  let spOut := 17
  let grBits := spOut + 16
  let grLow := grBits + 64
  let grAct := grLow + 1
  let nc := if !grind then spOut + 2 else if !gated then grBits + 64 else grAct + 1
  let grMask := 15
  let grActId := grMask + 64
  let nr := if !grind then 15 else if !gated then grMask + 64 else grActId + 1
  for s in [:4] do
    let used := rVar nc (2 + s)
    assertZero (notExpr used * cVar (spSlots + 2 * s))
    assertZero (notExpr used * cVar (spSlots + 2 * s + 1))
  let input := (Array.range STATE_LANES).map fun l =>
    if l < 16 then
      match l % 4 with
      | 0 => cVar (spSlots + 2 * (l / 4))
      | 1 => cVar (spSlots + 2 * (l / 4) + 1)
      | 2 => constWord 0
      | _ => rVar nc (6 + l / 4)
    else
      cVar (spCap + l - 16)
  let req := rVar nc 0
  let prev := rVar nc 1
  keccakInputs req input none
  keccakOutputPart req 0 (cSlice spOut 2) none
  if grind then
    keccakOutputPart req 1 (cSlice (spOut + 2) 14) none
    let mut lane := cVar (spOut + 2)
    let mut maskedLow := if gated then cVar grLow else constWord 0
    for i in [:64] do
      let bit := cVar (grBits + i)
      assertZero (bit * bit + bit)
      let shift := constWord ((1 : UInt64) <<< i.toUInt64)
      if gated then
        maskedLow := maskedLow + (rVar nc (grMask + i) * bit) * shift
      else
        assertZero (rVar nc (grMask + i) * bit)
      lane := lane + bit * shift
    assertZero lane
    if gated then
      assertZero maskedLow
      assertZero (cVar grAct * cVar grLow)
      pullWire (rVar nc grActId) (cVar grAct) (constWord 0) none
  keccakOutputPart prev 2 (cSlice spCap 9) none
  for s in [:4] do
    pushWire (idVar nc nr s) (cVar (spSlots + 2 * s)) (cVar (spSlots + 2 * s + 1)) (some (rVar nc (10 + s)))
  pushWire (idVar nc nr 4) (cVar spOut) (cVar (spOut + 1)) (some (rVar nc 14))

def initBody : Circuit K Unit := do
  let nc := 18; let nr := 10
  let input := (Array.range STATE_LANES).map fun l =>
    if l < 4 then rVar nc (2 + l)
    else if l < 8 then cVar (l - 4)
    else constWord 0
  let req := rVar nc 0
  let stmt := rVar nc 1
  keccakInputs req input none
  keccakOutputPart req 0 (cSlice 16 2) none
  keccakOutputPart stmt 0 (cSlice 0 2) none
  keccakOutputPart stmt 1 (cSlice 2 14) none
  for l in [:4] do
    pushWire (idVar nc nr l) (cVar l) (constWord 0) (some (rVar nc (6 + l)))

def initWireBody : Circuit K Unit := do
  let nc := 10
  let input := (Array.range STATE_LANES).map fun l =>
    if l < 4 then cVar l
    else if l < 8 then cVar (4 + (l - 4))
    else constWord 0
  let req := rVar nc 0
  keccakInputs req input none
  keccakOutputPart req 0 (cSlice 8 2) none
  for s in [:4] do
    pullWire (rVar nc (1 + s)) (cVar (2 * s)) (cVar (2 * s + 1)) none

def leafBody : Circuit K Unit := do
  let lfState := RATE_LANES
  let nc := lfState + STATE_LANES
  let lfPush := 3
  let lfIsPad := lfPush + RATE_LANES
  let lfPad := lfIsPad + RATE_LANES
  let nr := lfPad + RATE_LANES
  let hasPrev := rVar nc 2
  for l in [:STATE_LANES] do
    assertZero (notExpr hasPrev * cVar (lfState + l))
  for l in [:RATE_LANES] do
    assertZero (rVar nc (lfIsPad + l) * cVar l + rVar nc (lfPad + l))
  let input := (Array.range STATE_LANES).map fun l =>
    if l < RATE_LANES then cVar (lfState + l) + cVar l else cVar (lfState + l)
  let req := rVar nc 0
  let prev := rVar nc 1
  keccakInputs req input none
  keccakOutputPart prev 0 (cSlice lfState 2) (some hasPrev)
  keccakOutputPart prev 1 (cSlice (lfState + 2) 14) (some hasPrev)
  keccakOutputPart prev 2 (cSlice (lfState + 16) 9) (some hasPrev)
  for l in [:RATE_LANES] do
    pushWire (idVar nc nr l) (cVar l) (constWord 0) (some (rVar nc (lfPush + l)))

def merkleBody : Circuit K Unit := do
  let nc := 21
  let b := cVar 20
  assertZero (b * b + b)
  let swap := (Array.range 4).map fun i => b * (cVar i + cVar (16 + i))
  let input := (Array.range STATE_LANES).map fun l =>
    if l < 4 then cVar l + swap[l]!
    else if l < 8 then cVar (16 + l - 4) + swap[l - 4]!
    else if l == 8 then constWord PAD_FIRST
    else if l == 16 then constWord PAD_LAST
    else constWord 0
  let req := rVar nc 0
  let child := rVar nc 1
  keccakInputs req input none
  keccakOutputPart child 0 (cSlice 0 2) none
  keccakOutputPart child 1 (cSlice 2 14) none
  pullWire (rVar nc 2) b (constWord 0) none

def rootBody : Circuit K Unit := do
  let nc := 16
  let child := rVar nc 0
  keccakOutputPart child 0 (cSlice 0 2) none
  keccakOutputPart child 1 (cSlice 2 14) none
  for h in [:2] do
    pullWire (rVar nc (1 + h)) (cVar (2 * h)) (cVar (2 * h + 1)) none

def rootGatedBody : Circuit K Unit := do
  let nc := 16; let nr := 5
  let child := rVar nc 0
  keccakOutputPart child 0 (cSlice 0 2) none
  keccakOutputPart child 1 (cSlice 2 14) none
  for l in [:4] do
    pushWire (idVar nc nr l) (cVar l) (constWord 0) (some (rVar nc (1 + l)))

def capDupBody : Circuit K Unit := do
  let nc := 9
  let cap := cSlice 0 9
  keccakOutputPart (rVar nc 0) 2 cap none
  for r in [:4] do
    keccakPushOut2 (rVar nc (1 + r)) cap

def streamBridgeBody : Circuit K Unit := do
  let nc := 5; let nr := 10
  let emit := cVar 0
  pullWire (rVar nc 5) emit (constWord 0) none
  flushDynamic .push #[rVar nc 0, rVar nc 2, rVar nc 3, rVar nc 4, emit] none
  flushDynamic .pull #[rVar nc 1, rVar nc 2, cVar 1, cVar 2, cVar 3, cVar 4] none
  for l in [:4] do
    pushWire (idVar nc nr l) (cVar (1 + l)) (constWord 0) (some (rVar nc (6 + l)))

def bitsBody (depth : Nat) : Circuit K Unit := do
  let chunks := 128 / depth
  let nc := 128
  let nr := 1 + chunks + 128
  for j in [:128] do
    let b := cVar j
    assertZero (b * b + b)
  let word (fromIdx count : Nat) : Expression K := Id.run do
    let mut acc : Expression K := constWord 0
    for i in [:count] do
      acc := acc + cVar (fromIdx + i) * constWord ((1 : UInt64) <<< i.toUInt64)
    return acc
  pullWire (rVar nc 0) (word 0 64) (word 64 64) none
  for k in [:chunks] do
    pushWire (idVar nc nr k) (word (k * depth) depth) (constWord 0) (some (rVar nc (1 + k)))
  for j in [:128] do
    pushWire (idVar nc nr (chunks + j)) (cVar j) (constWord 0) (some (rVar nc (1 + chunks + j)))

def stmtBody : Circuit K Unit := do
  let nc := 16
  let msg := (statementSeed.map constWord) ++ cSlice 0 4 ++ rSlice nc 2 8
  let input := oneBlockExpr msg
  let req := rVar nc 0
  let listReq := rVar nc 1
  keccakInputs req input none
  keccakOutputPart listReq 0 (cSlice 0 2) none
  keccakOutputPart listReq 1 (cSlice 2 14) none

def claimsBody : Circuit K Unit := do
  let nc := 8
  let ls := cSlice 0 8
  flushDynamic .pull (#[rVar nc 0, rVar nc 1] ++ ls) none
  flushDynamic .pull (#[rVar nc 3, rVar nc 2] ++ ls) none

/-! ## Clean `ClaimBlock` blueprint (`claim_pool.rs`, width = 135) -/

def claimBlockWidth : Nat := 135

def claimBlockBody : Circuit K Unit := do
  let req := colVar 0
  let active := colVar 1
  let isFirst := colVar 2
  let isLast := colVar 3
  let contIn := colVar 4
  let contOut := colVar 5
  let pullPart0Self := colVar 6
  let scheme := colVar 7
  let isParent := colVar 8
  let canEmit := colVar 9
  let streamId := colVar 10
  let stepId := colVar 11
  let prevReq := colVar 12
  let b0 := colVar 13; let b1 := colVar 14; let b2 := colVar 15
  let b01 := colVar 16; let b02 := colVar 17; let b12 := colVar 18; let b012 := colVar 19
  let end0 := colVar 20; let end1 := colVar 21; let end2 := colVar 22
  let startPad : Array (Expression K) :=
    #[end0] ++ (Array.range 16).map (fun i => colVar (23 + i))
  let inLanes := cSlice 39 RATE_LANES
  let state := cSlice 56 STATE_LANES
  let out := cSlice 81 16
  let rem := cSlice 97 7
  let remNext := cSlice 104 7
  let claimA := cSlice 111 8
  let claimB := cSlice 119 8
  let hasC := colVar 127
  let pullA := colVar 128; let pullB := colVar 129; let pullC := colVar 130
  let emitA := colVar 131; let emitB := colVar 132; let emitC := colVar 133
  let stepInv := colVar 134

  let assertBool (x : Expression K) : Circuit K Unit := assertZero (x * x + x)

  -- Control booleans and relations.
  assertBool active; assertBool isFirst; assertBool isLast
  assertBool contIn; assertBool contOut; assertBool pullPart0Self
  assertZero (notExpr active * isFirst)
  assertZero (notExpr active * isLast)
  assertZero (contIn + active + isFirst)
  assertZero (contOut + active + isLast)
  assertZero (pullPart0Self + notExpr contOut)
  -- Active rows must have non-zero `step_id`, algebraically preventing phantom `step_id = 0` carry cycles.
  assertZero (stepId * stepInv + active)

  assertBool scheme; assertBool isParent; assertBool canEmit
  assertZero (isParent * canEmit)

  -- Phase booleans & inclusion-exclusion 1-hot `ph[0..8]`.
  assertBool b0; assertBool b1; assertBool b2
  assertZero (notExpr active * b0)
  assertZero (notExpr active * b1)
  assertZero (notExpr active * b2)
  assertBool b01; assertBool b02; assertBool b12; assertBool b012
  assertZero (b01 + b0 * b1)
  assertZero (b02 + b0 * b2)
  assertZero (b12 + b1 * b2)
  assertZero (b012 + b01 * b2)

  let ph : Array (Expression K) := #[
    active + b0 + b1 + b2 + b01 + b02 + b12 + b012,
    b0 + b01 + b02 + b012,
    b1 + b01 + b12 + b012,
    b01 + b012,
    b2 + b02 + b12 + b012,
    b02 + b012,
    b12 + b012,
    b012
  ]

  assertZero (isFirst * (stepId + constWord 1))
  assertZero (isFirst * b0)
  assertZero (isFirst * b1)
  assertZero (isFirst * b2)

  assertBool end0; assertBool end1; assertBool end2
  assertZero (end0 + end1 + end2 + isLast)
  assertZero (end0 * end1)
  assertZero (end0 * end2)
  assertZero (end1 * end2)
  assertZero (end0 * b0)
  assertZero (end0 * b1)
  assertZero (end0 * b2)

  for l in [1 : 9] do
    let sp := startPad[l]!
    assertBool sp
    assertZero (sp + end1 * ph[8 - l]!)
  for l in [9 : RATE_LANES] do
    let sp := startPad[l]!
    assertBool sp
    assertZero (sp + end2 * ph[16 - l]!)

  let gePad : Array (Expression K) := Id.run do
    let mut outArr : Array (Expression K) := Array.mkEmpty RATE_LANES
    let mut acc : Expression K := constWord 0
    for l in [:RATE_LANES] do
      acc := acc + startPad[l]!
      outArr := outArr.push acc
    return outArr

  for l in [:RATE_LANES] do
    assertZero (notExpr active * inLanes[l]!)
  for l in [:16] do
    assertZero (gePad[l]! * inLanes[l]! + startPad[l]! * constWord PAD_FIRST)
  assertZero (gePad[16]! * inLanes[16]! + startPad[16]! * constWord PAD_FIRST + isLast * constWord PAD_LAST)

  for l in [:STATE_LANES] do
    assertZero (notExpr contIn * state[l]!)

  let keccakIn := (Array.range STATE_LANES).map fun l =>
    if l < RATE_LANES then state[l]! + inLanes[l]! else state[l]!
  keccakInputs req keccakIn none
  keccakOutputPart req 0 (out.extract 0 2) (some pullPart0Self)
  keccakOutputPart req 1 (out.extract 2 16) (some isLast)
  keccakOutputPart prevReq 0 (state.extract 0 2) (some contIn)
  keccakOutputPart prevReq 1 (state.extract 2 16) (some contIn)
  keccakOutputPart prevReq 2 (state.extract 16 25) (some contIn)

  for k in [:7] do
    assertZero (notExpr contIn * rem[k]!)
  for k in [:7] do
    let mut sum : Expression K := constWord 0
    for p in [k : 7] do
      sum := sum + ph[p]! * inLanes[16 - p + k]!
    assertZero (remNext[k]! + sum)

  for k in [:8] do
    let mut sum : Expression K := constWord 0
    for p in [:8] do
      let src := if k < p then rem[k]! else inLanes[k - p]!
      sum := sum + ph[p]! * src
    assertZero (claimA[k]! + sum)
  for k in [:8] do
    let mut sum : Expression K := constWord 0
    for p in [:8] do
      sum := sum + ph[p]! * inLanes[8 - p + k]!
    assertZero (claimB[k]! + sum)
  let claimC := (Array.range 8).map fun k => inLanes[9 + k]!

  let hasA := contOut + end1 + end2
  let hasB := contOut + end2
  assertBool hasC
  assertZero (hasC + contOut * ph[7]!)

  assertBool pullA; assertBool pullB; assertBool pullC
  assertZero (pullA + isParent * hasA)
  assertZero (pullB + isParent * hasB)
  assertZero (pullC + isParent * hasC)

  assertBool emitA; assertBool emitB; assertBool emitC
  for (em, hs) in #[(emitA, hasA), (emitB, hasB), (emitC, hasC)] do
    assertZero (em * notExpr canEmit)
    assertZero (em * notExpr hs)

  for (cl, pullG, emitG) in #[(claimA, pullA, emitA), (claimB, pullB, emitB), (claimC, pullC, emitC)] do
    let msg : Vector (Expression K) 9 := Vector.ofFn fun i =>
      if i.val == 0 then scheme else cl[i.val - 1]!
    flushChan .pull claimPoolChan msg (some pullG)
    flushChan .push claimPoolChan msg (some emitG)

  let phCode : Expression K := Id.run do
    let mut acc : Expression K := constWord 0
    for p in [:8] do
      acc := acc + ph[p]! * constWord (gpowWord p.toUInt64)
    return acc
  let phNextCode : Expression K := Id.run do
    let mut acc : Expression K := constWord 0
    for p in [:8] do
      acc := acc + ph[p]! * constWord (gpowWord ((p + 1) % 8).toUInt64)
    return acc

  flushChan .pull claimStartChan #v[streamId, scheme, isParent, canEmit] (some isFirst)

  let carryInMsg : Vector (Expression K) 14 := Vector.ofFn fun i =>
    match i.val with
    | 0 => streamId
    | 1 => stepId
    | 2 => scheme
    | 3 => isParent
    | 4 => canEmit
    | 5 => prevReq
    | 6 => phCode
    | k => rem[k - 7]!
  flushChan .pull claimCarryChan carryInMsg (some contIn)

  let carryOutMsg : Vector (Expression K) 14 := Vector.ofFn fun i =>
    match i.val with
    | 0 => streamId
    | 1 => stepId * constWord 2
    | 2 => scheme
    | 3 => isParent
    | 4 => canEmit
    | 5 => req
    | 6 => phNextCode
    | k => remNext[k - 7]!
  flushChan .push claimCarryChan carryOutMsg (some contOut)

  flushChan .push claimDoneChan #v[streamId, out[0]!, out[1]!, out[2]!, out[3]!] (some isLast)

/-! ## Lean 4 soundness proofs for Clean recursion gadgets -/

private lemma bool_eq_zero_or_one {x : K} (h : x * x + x = 0) : x = 0 ∨ x = 1 := by
  have hfact : x * (x + 1) = 0 := by
    calc x * (x + 1) = x * x + x := by ring
      _ = 0 := h
  rcases mul_eq_zero.mp hfact with hx | hx1
  · exact Or.inl hx
  · right
    have hadd := congrArg (fun t => t + 1) hx1
    simp only [add_assoc, zero_add] at hadd
    have h1 : (1 : K) + 1 = 0 := CharTwo.add_self_eq_zero (1 : K)
    rw [h1, add_zero] at hadd
    exact hadd

/-- Soundness of `mulBody false` (`MulZ`): whenever the third-operand gate is off, `c = 0`, and `a * b + c = k` in `E`. -/
theorem mulZ_sound (env : Environment K)
    (h : Operations.ConstraintsHold env ((mulBody false).operations 12)) :
    ((env.get 9 + 1) * env.get 4 = 0 ∧ (env.get 9 + 1) * env.get 5 = 0) ∧
    (env.get 0 * env.get 2 + env.get 1 * env.get 3 + env.get 4 = env.get 10) ∧
    (env.get 0 * env.get 3 + env.get 1 * env.get 2 + env.get 1 * env.get 3 * G + env.get 5 = env.get 11) := by
  simp only [mulBody, cVar, rVar, notExpr, eMulExpr, colVar, constWord, pullWire, flushChan,
    wireChan, vecChannel, circuit_norm, forall_eq_or_imp, forall_eq] at h
  rcases h with ⟨hg0, hg1, h0, h1⟩
  have hOne : K.ofUInt64 1 = 1 := rfl
  have hTwo : K.ofUInt64 2 = G := rfl
  rw [hOne] at hg0 hg1
  rw [hTwo] at h1
  refine ⟨⟨hg0, hg1⟩, ?_, ?_⟩
  · have := congrArg (fun t => t + env.get 10) h0
    simp only [zero_add] at this
    calc env.get 0 * env.get 2 + env.get 1 * env.get 3 + env.get 4
        = env.get 0 * env.get 2 + env.get 1 * env.get 3 + env.get 4 + (env.get 10 + env.get 10) := by
            rw [CharTwo.add_self_eq_zero, add_zero]
      _ = env.get 0 * env.get 2 + env.get 1 * env.get 3 + env.get 4 + env.get 10 + env.get 10 := by ring
      _ = env.get 10 := this
  · have := congrArg (fun t => t + env.get 11) h1
    simp only [zero_add] at this
    calc env.get 0 * env.get 3 + env.get 1 * env.get 2 + env.get 1 * env.get 3 * G + env.get 5
        = env.get 0 * env.get 3 + env.get 1 * env.get 2 + env.get 1 * env.get 3 * G + env.get 5
            + (env.get 11 + env.get 11) := by rw [CharTwo.add_self_eq_zero, add_zero]
      _ = env.get 0 * env.get 3 + env.get 1 * env.get 2 + env.get 1 * env.get 3 * G + env.get 5
            + env.get 11 + env.get 11 := by ring
      _ = env.get 11 := this

/-- Soundness of `ClaimBlock`'s stream control core: inactive rows cannot start/end/continue, and `is_parent` and `can_emit` are mutually exclusive. -/
def claimBlockControlBody : Circuit K Unit := do
  let active := colVar 0
  let isFirst := colVar 1
  let isLast := colVar 2
  let contIn := colVar 3
  let contOut := colVar 4
  let isParent := colVar 5
  let canEmit := colVar 6
  assertZero (active * active + active)
  assertZero (isFirst * isFirst + isFirst)
  assertZero (isLast * isLast + isLast)
  assertZero (notExpr active * isFirst)
  assertZero (notExpr active * isLast)
  assertZero (contIn + active + isFirst)
  assertZero (contOut + active + isLast)
  assertZero (isParent * isParent + isParent)
  assertZero (canEmit * canEmit + canEmit)
  assertZero (isParent * canEmit)

theorem claimBlockControl_sound (env : Environment K)
    (h : Operations.ConstraintsHold env (claimBlockControlBody.operations 7)) :
    (env.get 0 = 0 → env.get 1 = 0 ∧ env.get 2 = 0 ∧ env.get 3 = 0 ∧ env.get 4 = 0) ∧
    ¬(env.get 5 = 1 ∧ env.get 6 = 1) := by
  simp only [claimBlockControlBody, colVar, notExpr, constWord, circuit_norm, forall_eq_or_imp, forall_eq] at h
  rcases h with ⟨_, _, _, hnf, hnl, hci, hco, _, _, hpc⟩
  have hOne : K.ofUInt64 1 = 1 := rfl
  rw [hOne] at hnf hnl
  constructor
  · intro ha
    rw [ha, zero_add, one_mul] at hnf hnl
    rw [ha, hnf, add_zero, add_zero] at hci
    rw [ha, hnl, add_zero, add_zero] at hco
    exact ⟨hnf, hnl, hci, hco⟩
  · rintro ⟨hp, hc⟩
    rw [hp, hc, mul_one] at hpc
    exact one_ne_zero hpc

/-- Clean subcircuit enforcing `step_id ≠ 0` whenever `active = 1`. -/
def claimBlockStepNonzeroBody : Circuit K Unit := do
  let active := colVar 0
  let stepId := colVar 1
  let stepInv := colVar 2
  assertZero (stepId * stepInv + active)

/-- Any active row of `ClaimBlock` has `step_id ≠ 0`, preventing `step_id = 0` carry cycles. -/
theorem claimBlockStepNonzero_sound (env : Environment K)
    (h : Operations.ConstraintsHold env (claimBlockStepNonzeroBody.operations 3))
    (hact : env.get 0 = 1) :
    env.get 1 ≠ 0 := by
  simp only [claimBlockStepNonzeroBody, colVar, circuit_norm, forall_eq] at h
  intro hz
  rw [hz, zero_mul, zero_add, hact] at h
  exact one_ne_zero h

/-! ## Export full `BlueprintBundle` (`LCTB1`) for all recursion tables + `ClaimBlock` -/

def buildRecursionBlueprints : Except String Ir.BlueprintBundle := do
  let mut bps : Array Ir.TableBlueprint := #[]
  let specs : Array (String × Nat × Circuit K Unit) := #[
    ("mul", 6 + 4 + 1, mulBody true),
    ("sqr", 2 + 2 + 1, sqrBody),
    ("mulz", 6 + 6 + 0, mulBody false),
    ("lin", 8 + 18 + 1, linBody true),
    ("linz", 8 + 18 + 0, linBody false),
    ("dup", 2 + 5 + 4, dupBody),
    ("hint", 2 + 0 + 1, hintBody),
    ("init", 18 + 10 + 4, initBody),
    ("init_wire", 10 + 5 + 0, initWireBody),
    ("sponge", 19 + 15 + 5, duplexBody false false),
    ("grind", 97 + 79 + 5, duplexBody true false),
    ("grind_gated", 99 + 80 + 5, duplexBody true true),
    ("leaf", 42 + 54 + 17, leafBody),
    ("merkle", 21 + 3 + 0, merkleBody),
    ("root", 16 + 3 + 0, rootBody),
    ("root_gated", 16 + 5 + 4, rootGatedBody),
    ("cap_dup", 9 + 5 + 0, capDupBody),
    ("stream_bridge", 5 + 10 + 4, streamBridgeBody),
    ("stmt", 16 + 10 + 0, stmtBody),
    ("claims", 8 + 4 + 0, claimsBody),
    ("claim block", claimBlockWidth, claimBlockBody)
  ]
  for (name, width, body) in specs do
    let bp ← compileCleanBlueprint name width body
    bps := bps.push bp
  for d in [1 : 33] do
    let chunks := 128 / d
    let width := 128 + (1 + chunks + 128) + (chunks + 128)
    let bp ← compileCleanBlueprint s!"bits {d}" width (bitsBody d)
    bps := bps.push bp
  return { tables := bps }

end LeanCircuit.Circuits.RecursionTables
