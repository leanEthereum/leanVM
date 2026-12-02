/-
  LeanCircuit.Circuits.UniversalR

  Universal fixed-key recursion circuit `R` in Lean 4 Clean:
  - Compiles all tables from Clean `Circuit K Unit` definitions (`RecursionTables`, `ClaimBlock`, `PublicPull`).
  - Composes `rec0` (all rates 1..=4, shared `evaluateBasis`), `rec1` (fixed `rec1Rate`), three Clean leaf
    verifiers (`xmss_16`, `sphincs_4`, `fixed_da`), `ClaimBlock` + 8 `StreamBridge` rows, DA selection,
    deferred `RegisteredStack` batching, and statement hashing into one fixed-point `Ir.Circuit`.
  - Proves Clean soundness theorems for DA selection and 4-rate selection without axioms.
-/

module

public import Clean.Circuit.Basic
public import LeanCircuit.Compile
public import LeanCircuit.CircuitLayout
public import LeanCircuit.Circuits.Common
public import LeanCircuit.Circuits.Xmss
public import LeanCircuit.Circuits.Sphincs
public import LeanCircuit.Circuits.FixedDa
public import LeanCircuit.Circuits.RecursionTables
public import LeanCircuit.Recursion.Deferred

@[expose] public section

namespace LeanCircuit.Circuits.UniversalR

open LeanCircuit
open LeanCircuit.Ir
open LeanCircuit.Compile
open LeanCircuit.CircuitLayout
open LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.RecursionTables
open LeanCircuit.Recursion.Builder
open LeanCircuit.Recursion.Transcript
open LeanCircuit.Recursion.Verify
open LeanCircuit.Recursion.Deferred

/-! ## Clean `PublicPull` table and soundness -/

/-- Clean 1-row `PublicPull` table binding `parent_call`'s Keccak output lanes `0..16` to the public channel. -/
def publicPullBody (parentReqWord : UInt64) : Circuit K Unit := do
  let out : Array (Expression K) := (Array.range 16).map colVar
  let req := constWord parentReqWord
  keccakOutputPart req 0 (out.extract 0 2) none
  keccakOutputPart req 1 (out.extract 2 16) none
  Channel.pull publicChan #v[out[0]!, out[1]!, out[2]!, out[3]!]

def buildPublicPullTable (shared : SharedChannels) (parentCall : Call) : Except String Ir.Table := do
  let cols : Array Ir.Column := (Array.range 16).map fun i =>
    { name := s!"out {i}", kind := .committed 0 }
  compileCleanTable "public pull" 1 0 cols shared.cmap (publicPullBody (idWord parentCall.exponent))

/-- Clean subcircuit enforcing `R`'s DA-pick booleanity, active-gating, mutual exclusion, and lane mux. -/
def daSelectBody : Circuit K Unit := do
  let actR0 := colVar 0
  let actR1 := colVar 1
  let actD := colVar 2
  let pickR0 := colVar 3
  let pickR1 := colVar 4
  let pickDa := colVar 5
  let r0Da := colVar 6
  let r1Da := colVar 7
  let leafDa := colVar 8
  let parentDa := colVar 9
  -- Booleanity of picks
  assertZero (pickR0 * pickR0 + pickR0)
  assertZero (pickR1 * pickR1 + pickR1)
  assertZero (pickDa * pickDa + pickDa)
  -- Active gating: `pick_i * (act_i + 1) = 0`
  assertZero (pickR0 * (actR0 + 1))
  assertZero (pickR1 * (actR1 + 1))
  assertZero (pickDa * (actD + 1))
  -- Mutual exclusion
  assertZero (pickR0 * pickR1)
  assertZero (pickR0 * pickDa)
  assertZero (pickR1 * pickDa)
  -- Mux output lane
  assertZero (parentDa + pickR0 * r0Da + pickR1 * r1Da + pickDa * leafDa)

/-- Soundness of Universal `R`'s DA selection constraints in characteristic 2:
every pick is boolean, requires its backing slot to be active (`= 1`), picks are mutually exclusive,
and `parent_da` equals the selected source's DA lane (or `0` when none is picked). -/
theorem daSelect_sound (env : Environment K)
    (h : Operations.ConstraintsHold env (daSelectBody.operations 10)) :
    (env.get 3 = 1 → env.get 0 = 1 ∧ env.get 4 = 0 ∧ env.get 5 = 0 ∧ env.get 9 = env.get 6) ∧
    (env.get 4 = 1 → env.get 1 = 1 ∧ env.get 3 = 0 ∧ env.get 5 = 0 ∧ env.get 9 = env.get 7) ∧
    (env.get 5 = 1 → env.get 2 = 1 ∧ env.get 3 = 0 ∧ env.get 4 = 0 ∧ env.get 9 = env.get 8) ∧
    (env.get 3 = 0 → env.get 4 = 0 → env.get 5 = 0 → env.get 9 = 0) := by
  simp only [daSelectBody, colVar, circuit_norm, or_imp, forall_and, forall_eq] at h
  rcases h with ⟨_, _, _, ha0, ha1, ha2, hx01, hx02, hx12, hmux⟩
  have hchar : ∀ x : K, x + x = 0 := fun x => by
    have := CharTwo.add_self_eq_zero x
    exact this
  have h_eq : ∀ a b : K, a + b = 0 → a = b := fun a b hab => by
    have h1 : a + b + b = 0 + b := congrArg (· + b) hab
    rw [add_assoc, hchar b, add_zero, zero_add] at h1
    exact h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hp0
    rw [hp0, one_mul] at ha0 hx01 hx02
    have hact := h_eq (env.get 0) 1 ha0
    rw [hp0, hx01, hx02, one_mul, zero_mul, zero_mul, add_zero, add_zero] at hmux
    exact ⟨hact, hx01, hx02, h_eq _ _ hmux⟩
  · intro hp1
    rw [hp1, one_mul] at ha1 hx12
    rw [hp1, mul_one] at hx01
    have hact := h_eq (env.get 1) 1 ha1
    rw [hx01, hp1, hx12, zero_mul, one_mul, zero_mul, add_zero, add_zero] at hmux
    exact ⟨hact, hx01, hx12, h_eq _ _ hmux⟩
  · intro hp2
    rw [hp2, one_mul] at ha2
    rw [hp2, mul_one] at hx02 hx12
    have hact := h_eq (env.get 2) 1 ha2
    rw [hx02, hx12, hp2, zero_mul, zero_mul, one_mul, add_zero, add_zero] at hmux
    exact ⟨hact, hx02, hx12, h_eq _ _ hmux⟩
  · intro h0 h1 h2
    rw [h0, h1, h2, zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero] at hmux
    exact hmux

/-- Clean subcircuit enforcing `rec0`'s 4-rate selector constraints (`verify_child_any_rate`). -/
def rateSelectBody : Circuit K Unit := do
  let active := colVar 0
  let rate := colVar 1
  let s0 := colVar 2
  let s1 := colVar 3
  let s2 := colVar 4
  let s3 := colVar 5
  -- Booleanity
  assertZero (s0 * s0 + s0)
  assertZero (s1 * s1 + s1)
  assertZero (s2 * s2 + s2)
  assertZero (s3 * s3 + s3)
  -- Pairwise mutual exclusion
  assertZero (s0 * s1)
  assertZero (s0 * s2)
  assertZero (s0 * s3)
  assertZero (s1 * s2)
  assertZero (s1 * s3)
  assertZero (s2 * s3)
  -- Sum equals active
  assertZero (s0 + s1 + s2 + s3 + active)
  -- Active rate binding: `active * (rate + 1*s0 + 2*s1 + 3*s2 + 4*s3) = 0`
  let expected := constWord 1 * s0 + constWord 2 * s1 + constWord 3 * s2 + constWord 4 * s3
  assertZero (active * (rate + expected))

/-- Soundness of `rec0`'s 4-rate selection: an inactive slot forces all four selectors to `0`,
and selecting rate branch `k ∈ {0,1,2,3}` forces `active = 1`, the other three selectors to `0`,
and binds `rate = k + 1` in `K`. -/
theorem rateSelect_sound (env : Environment K)
    (h : Operations.ConstraintsHold env (rateSelectBody.operations 6)) :
    (env.get 2 = 1 → env.get 0 = 1 ∧ env.get 3 = 0 ∧ env.get 4 = 0 ∧ env.get 5 = 0 ∧ env.get 1 = K.ofUInt64 1) ∧
    (env.get 3 = 1 → env.get 0 = 1 ∧ env.get 2 = 0 ∧ env.get 4 = 0 ∧ env.get 5 = 0 ∧ env.get 1 = K.ofUInt64 2) ∧
    (env.get 4 = 1 → env.get 0 = 1 ∧ env.get 2 = 0 ∧ env.get 3 = 0 ∧ env.get 5 = 0 ∧ env.get 1 = K.ofUInt64 3) ∧
    (env.get 5 = 1 → env.get 0 = 1 ∧ env.get 2 = 0 ∧ env.get 3 = 0 ∧ env.get 4 = 0 ∧ env.get 1 = K.ofUInt64 4) := by
  simp only [rateSelectBody, colVar, constWord, circuit_norm, or_imp, forall_and, forall_eq] at h
  rcases h with ⟨_, _, _, _, hx01, hx02, hx03, hx12, hx13, hx23, hsum, hrate⟩
  have hchar : ∀ x : K, x + x = 0 := CharTwo.add_self_eq_zero
  have h_eq : ∀ a b : K, a + b = 0 → a = b := fun a b hab => by
    have h1 : a + b + b = 0 + b := congrArg (· + b) hab
    rw [add_assoc, hchar b, add_zero, zero_add] at h1
    exact h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hs0
    rw [hs0, one_mul] at hx01 hx02 hx03
    rw [hs0, hx01, hx02, hx03, add_zero, add_zero, add_zero] at hsum
    have hact : env.get 0 = 1 := (h_eq 1 (env.get 0) hsum).symm
    rw [hact, hs0, hx01, hx02, hx03, one_mul, mul_one, mul_zero, mul_zero, mul_zero,
        add_zero, add_zero, add_zero] at hrate
    exact ⟨hact, hx01, hx02, hx03, h_eq _ _ hrate⟩
  · intro hs1
    rw [hs1, mul_one] at hx01
    rw [hs1, one_mul] at hx12 hx13
    rw [hx01, hs1, hx12, hx13, zero_add, add_zero, add_zero] at hsum
    have hact : env.get 0 = 1 := (h_eq 1 (env.get 0) hsum).symm
    rw [hact, hx01, hs1, hx12, hx13, one_mul, mul_zero, mul_one, mul_zero, mul_zero,
        zero_add, add_zero, add_zero] at hrate
    exact ⟨hact, hx01, hx12, hx13, h_eq _ _ hrate⟩
  · intro hs2
    rw [hs2, mul_one] at hx02 hx12
    rw [hs2, one_mul] at hx23
    rw [hx02, hx12, hs2, hx23, zero_add, zero_add, add_zero] at hsum
    have hact : env.get 0 = 1 := (h_eq 1 (env.get 0) hsum).symm
    rw [hact, hx02, hx12, hs2, hx23, one_mul, mul_zero, mul_zero, mul_one, mul_zero,
        zero_add, zero_add, add_zero] at hrate
    exact ⟨hact, hx02, hx12, hx23, h_eq _ _ hrate⟩
  · intro hs3
    rw [hs3, mul_one] at hx03 hx13 hx23
    rw [hx03, hx13, hx23, hs3, zero_add, zero_add, zero_add] at hsum
    have hact : env.get 0 = 1 := (h_eq 1 (env.get 0) hsum).symm
    rw [hact, hx03, hx13, hx23, hs3, one_mul, mul_zero, mul_zero, mul_zero, mul_one,
        zero_add, zero_add, zero_add] at hrate
    exact ⟨hact, hx03, hx13, hx23, h_eq _ _ hrate⟩

/-! ## Universal `R` profile, `ClaimBlock` table, and fixed-point circuit builder -/

def NUM_STREAMS : Nat := 8

structure UniversalProfile where
  xmssCap : Nat := 16
  sphincsCap : Nat := 4
  claimCapBlocks : Nat := 256
  leafRate : Nat := 3
  rec1Rate : Nat := 2
deriving Repr, DecidableEq, Inhabited

structure UniversalLeaves where
  xmss : Ir.Circuit
  sphincs : Ir.Circuit
  da : Ir.Circuit
  xmssIv : Array UInt64
  sphincsIv : Array UInt64
  daIv : Array UInt64
deriving Inhabited

def UniversalLeaves.build (profile : UniversalProfile) : Except String UniversalLeaves := do
  let xmss ← Xmss.buildXmssCircuit profile.xmssCap
  let sphincs ← Sphincs.buildSphincsCircuit profile.sphincsCap
  let da ← FixedDa.buildFixedDaCircuit
  return {
    xmss := xmss
    sphincs := sphincs
    da := da
    xmssIv := fiatShamirIv xmss
    sphincsIv := fiatShamirIv sphincs
    daIv := fiatShamirIv da
  }

structure ClaimPoolChannels where
  start : UInt64
  carry : UInt64
  done : UInt64
  pool : UInt64
deriving Repr, DecidableEq, Inhabited

def freshClaimPoolChannels : BuildM ClaimPoolChannels := do
  let start ← freshChannel
  let carry ← freshChannel
  let done ← freshChannel
  let pool ← freshChannel
  return { start, carry, done, pool }

/-- Build the fixed-capacity `ClaimBlock` table from its Clean blueprint (`RecursionTables.claimBlockBody`). -/
def buildClaimBlockTable (capBlocks : Nat) (cp : ClaimPoolChannels) (kc : Ir.KeccakChannels) :
    BuildM Ir.Table := do
  let logH := log2Ceil capBlocks.toUInt64
  let reqBase ← takeRequests capBlocks.toUInt64
  let bp := recursionBlueprintMap["claim block"]!
  let mut cols : Array Ir.Column := Array.mkEmpty claimBlockWidth
  cols := cols.push { name := "req", kind := .structure (rowIds reqBase 1 logH) }
  -- 134 committed columns matching `ClaimBlock::build` (total width 135 = `claimBlockWidth`).
  let scalarNames : Array String := #[
    "active", "is_first", "is_last", "cont_in", "cont_out", "pull_part0_self",
    "scheme", "is_parent", "can_emit", "stream_id", "step_id", "prev_req",
    "b0", "b1", "b2", "b01", "b02", "b12", "b012", "end0", "end1", "end2"
  ]
  for nm in scalarNames do
    cols := cols.push { name := nm, kind := .committed 0 }
  for l in [1 : Compile.RATE_LANES] do
    cols := cols.push { name := s!"start_pad {l}", kind := .committed 0 }
  for l in [:Compile.RATE_LANES] do
    cols := cols.push { name := s!"in {l}", kind := .committed 0 }
  for l in [:Compile.STATE_LANES] do
    cols := cols.push { name := s!"state {l}", kind := .committed 0 }
  for l in [:16] do
    cols := cols.push { name := s!"out {l}", kind := .committed 0 }
  for l in [:7] do
    cols := cols.push { name := s!"rem {l}", kind := .committed 0 }
  for l in [:7] do
    cols := cols.push { name := s!"rem_next {l}", kind := .committed 0 }
  for l in [:CLAIM_LANES] do
    cols := cols.push { name := s!"claim_a {l}", kind := .committed 0 }
  for l in [:CLAIM_LANES] do
    cols := cols.push { name := s!"claim_b {l}", kind := .committed 0 }
  for nm in #["has_c", "pull_a", "pull_b", "pull_c", "emit_a", "emit_b", "emit_c", "step_inv"] do
    cols := cols.push { name := nm, kind := .committed 0 }
  let resolveChan : Ir.ChannelTag → UInt64
    | .keccakIn0 => kc.in0
    | .keccakIn1 => kc.in1
    | .keccakOut0 => kc.out0
    | .keccakOut1 => kc.out1
    | .keccakOut2 => kc.out2
    | .claimStart => cp.start
    | .claimCarry => cp.carry
    | .claimDone => cp.done
    | .claimPool => cp.pool
    | _ => 0
  let flushes := bp.flushes.map fun fl => instantiateFlush fl resolveChan
  return {
    name := "claim block"
    rows := capBlocks.toUInt64
    logHeight := logH
    columns := cols
    constraints := bp.constraints
    flushes := flushes
  }

def bootstrapSkeleton : Ir.Circuit :=
  let ch : Ir.Channels := {}
  let (pubC, ch) := ch.fresh
  let (kc, _) := ch.freshKeccak
  let tbl : Ir.Table := {
    name := "bootstrap"
    rows := (1 : UInt64) <<< 16
    logHeight := 16
    columns := #[
      { name := "c", kind := .committed 0 },
      { name := "r", kind := .structure (.registered (Array.replicate (1 <<< 16) 0)) }
    ]
    constraints := #[]
    flushes := #[{
      direction := .push
      gate := none
      label := "p"
      coords := #[Ir.Expr.const pubC, Ir.Expr.col 0]
    }]
  }
  {
    name := "universal_bootstrap"
    publicChannel := pubC
    keccakChannels := kc
    keccakRows := (1 : UInt64) <<< 14
    tables := #[tbl]
  }

def roundUp (n step : Nat) : Nat :=
  if n == 0 then 0 else ((n + step - 1) / step) * step

def colSkeletonEq (a b : Ir.Column) : Bool :=
  match a.kind, b.kind with
  | .committed pa, .committed pb => pa == pb
  | .structure (.registered _), .structure (.registered _) => true
  | .structure (.separable ta), .structure (.separable tb) => ta == tb
  | _, _ => false

def tableSkeletonEq (a b : Ir.Table) : Bool := Id.run do
  if a.name != b.name || a.rows != b.rows || a.logHeight != b.logHeight
      || a.columns.size != b.columns.size
      || a.constraints != b.constraints
      || a.flushes != b.flushes then
    return false
  for i in [:a.columns.size] do
    if !colSkeletonEq a.columns[i]! b.columns[i]! then
      return false
  return true

/-- Compare two circuits' skeletons: everything except concrete values inside `Structure.registered`. -/
def skeletonEq (a b : Ir.Circuit) : Bool := Id.run do
  if a.tables.size != b.tables.size || a.keccakRows != b.keccakRows
      || a.keccakChannels != b.keccakChannels || a.publicChannel != b.publicChannel then
    return false
  for i in [:a.tables.size] do
    if !tableSkeletonEq a.tables[i]! b.tables[i]! then
      return false
  return true

def emitStreamBridge (cp : ClaimPoolChannels) (streamId : UInt64) (scheme : Nat)
    (isParent : Bool) (canEmit : Var) : BuildM (Array Var) := do
  let k ← kindIdx .streamBridge
  let row ← allocRow k
  setReg k row SB_START_CH cp.start
  setReg k row SB_DONE_CH cp.done
  setReg k row SB_STREAM streamId
  setReg k row SB_SCHEME scheme.toUInt64
  setReg k row SB_IS_PARENT (if isParent then 1 else 0)
  let w ← wireOf canEmit
  readWire w k row SB_EMIT_ID
  let mut out : Array Var := Array.mkEmpty 4
  for l in [:4] do
    let v ← produce k row l.toUInt64 (some (SB_PUSH + l))
    out := out.push v
  return out

def hashStatementCall (kLanes eScalars : Array Var) : BuildM Call := do
  let nWords := kLanes.size + 2 * eScalars.size
  let (leafVars, call) ← hashLeaf nWords
  for i in [:kLanes.size] do
    assertEq leafVars[i]! kLanes[i]!
  let base := kLanes.size
  for j in [:eScalars.size] do
    let lo := leafVars[base + 2 * j]!
    let hi := leafVars[base + 2 * j + 1]!
    let packed := Var.add lo (hi.scale E.y)
    assertEq packed eScalars[j]!
  return call

def hintBool : BuildM Var := do
  let v ← hint
  assertBool v
  return v

/-- One build pass of Universal `R` over skeleton `rSkeleton` and row targets `targets`. -/
def buildRInstance
    (profile : UniversalProfile)
    (leaves : UniversalLeaves)
    (rSkeleton : Ir.Circuit)
    (targets : Array (Kind × Nat)) : Ir.Circuit × Array (Kind × Nat) :=
  (buildM.run BuilderState.init).1
where
  buildM : BuildM (Ir.Circuit × Array (Kind × Nat)) := do
    let regStack := RegisteredStack.ofCircuit rSkeleton
    let kReg := regStack.vars
    let cp ← freshClaimPoolChannels
    let streamIds : Array UInt64 := (Array.range NUM_STREAMS).map fun i => gpowWord (100 + i.toUInt64)

    -- 1] Allocate `ClaimBlock` table (from Clean blueprint).
    let shared ← getShared
    let cbTable ← buildClaimBlockTable profile.claimCapBlocks cp shared.keccak

    -- 2] Witness slot active flags and parent's own IV wire.
    let actR0 ← hintBool
    let actR1 ← hintBool
    let actX ← hintBool
    let actS ← hintBool
    let actD ← hintBool

    let mut parentIvLanes : Array Var := Array.mkEmpty 4
    for _ in [:4] do
      let v ← hint
      parentIvLanes := parentIvLanes.push v
    let parentIvE : Array Var := #[
      Var.add parentIvLanes[0]! (parentIvLanes[1]!.scale E.y),
      Var.add parentIvLanes[2]! (parentIvLanes[3]!.scale E.y)
    ]

    -- 3] Bridge all 8 claim stream digests into builder wires.
    let r0Xmss ← emitStreamBridge cp streamIds[0]! 0 false actR0
    let r0Sphincs ← emitStreamBridge cp streamIds[1]! 1 false actR0
    let r1Xmss ← emitStreamBridge cp streamIds[2]! 0 false actR1
    let r1Sphincs ← emitStreamBridge cp streamIds[3]! 1 false actR1
    let leafXmss ← emitStreamBridge cp streamIds[4]! 0 false actX
    let leafSphincs ← emitStreamBridge cp streamIds[5]! 1 false actS
    let parentXmss ← emitStreamBridge cp streamIds[6]! 0 true Var.zero
    let parentSphincs ← emitStreamBridge cp streamIds[7]! 1 true Var.zero

    -- 4] Witness DA digests and select parent DA digest.
    let mut r0Da : Array Var := Array.mkEmpty 4
    let mut r1Da : Array Var := Array.mkEmpty 4
    let mut leafDa : Array Var := Array.mkEmpty 4
    for _ in [:4] do r0Da := r0Da.push (← hint)
    for _ in [:4] do r1Da := r1Da.push (← hint)
    for _ in [:4] do leafDa := leafDa.push (← hint)

    let pickR0 ← hintBool
    let pickR1 ← hintBool
    let pickDa ← hintBool
    assertMulAddZero pickR0 (actR0.addConst E.one) Var.zero
    assertMulAddZero pickR1 (actR1.addConst E.one) Var.zero
    assertMulAddZero pickDa (actD.addConst E.one) Var.zero
    assertMulAddZero pickR0 pickR1 Var.zero
    assertMulAddZero pickR0 pickDa Var.zero
    assertMulAddZero pickR1 pickDa Var.zero
    let mut parentDa : Array Var := Array.mkEmpty 4
    for l in [:4] do
      let t0 ← mul pickR0 r0Da[l]!
      let t1 ← mulAdd pickR1 r1Da[l]! t0
      let t2 ← mulAdd pickDa leafDa[l]! t1
      parentDa := parentDa.push t2

    -- 5] Verify the two recursive `R` children (`rec0` all rates 1..=4, `rec1` fixed `profile.rec1Rate`).
    let mut freshVars : Array FreshWiringVars := Array.mkEmpty 2
    let mut carriedVars : Array CarriedWiringVars := Array.mkEmpty 2
    let recSpecs : Array (Bool × Var × Array Var × Array Var × Array Var) := #[
      (true, actR0, r0Xmss, r0Sphincs, r0Da),
      (false, actR1, r1Xmss, r1Sphincs, r1Da)
    ]
    for (anyRate, act, cx, cs, cda) in recSpecs do
      let mut carriedPoint : Array Var := Array.mkEmpty kReg
      for _ in [:kReg] do
        carriedPoint := carriedPoint.push (← hint)
      let carriedVal ← hint
      let kLanes := parentIvLanes ++ cx ++ cs ++ cda
      let eScalars := carriedPoint.push carriedVal
      let stmtCall ← hashStatementCall kLanes eScalars
      let childPiLanes ← digestOfCall stmtCall
      let childPiE : Array Var := #[
        Var.add childPiLanes[0]! (childPiLanes[1]!.scale E.y),
        Var.add childPiLanes[2]! (childPiLanes[3]!.scale E.y)
      ]
      let fresh ←
        if anyRate then
          verifyChildAnyRate rSkeleton parentIvE childPiE childPiLanes act
        else
          verifyChildFixedRate rSkeleton parentIvE childPiE childPiLanes act profile.rec1Rate
      freshVars := freshVars.push { active := some act, fresh := fresh }
      carriedVars := carriedVars.push { active := some act, point := carriedPoint, value := carriedVal }

    -- 6] Verify the three fixed-key Clean leaf slots at `profile.leafRate`.
    let seedVars : Array Var := statementSeed.map fun w => Var.constantOf (E.ofK w)
    let emptyVars : Array Var := emptyListDigest.map fun w => Var.constantOf (E.ofK w)
    let zeroLanes : Array Var := Array.replicate 4 Var.zero

    let verifyLeafSlot (leafCircuit : Ir.Circuit) (leafIv : Array UInt64)
        (p0 p1 p2 : Array Var) (act : Var) : BuildM Unit := do
      let kLanes := seedVars ++ p0 ++ p1 ++ p2
      let stmtCall ← hashStatementCall kLanes #[]
      let piLanes ← digestOfCall stmtCall
      let piE : Array Var := #[
        Var.add piLanes[0]! (piLanes[1]!.scale E.y),
        Var.add piLanes[2]! (piLanes[3]!.scale E.y)
      ]
      let ivE := (digestLanesToScalars leafIv).map Var.constantOf
      let tx ← fromWires ivE piE
      let tx := setActive tx act
      let _ ← verifyChildWithTx leafCircuit profile.leafRate tx piLanes

    verifyLeafSlot leaves.xmss leaves.xmssIv leafXmss emptyVars zeroLanes actX
    verifyLeafSlot leaves.sphincs leaves.sphincsIv emptyVars leafSphincs zeroLanes actS
    verifyLeafSlot leaves.da leaves.daIv emptyVars emptyVars leafDa actD

    -- 7] Batch all recursive deferred wiring claims over `W = RegisteredStack(rSkeleton)`.
    let (batchPoint, batchVal) ← verifyDeferredBatch regStack freshVars carriedVars

    -- 8] Hash parent's own statement and bind it to the public tuple via Clean `PublicPull`.
    let parentKLanes := parentIvLanes ++ parentXmss ++ parentSphincs ++ parentDa
    let parentEScalars := batchPoint.push batchVal
    let parentCall ← hashStatementCall parentKLanes parentEScalars
    let pubTable := (buildPublicPullTable shared parentCall).toOption.get!

    -- 9] Record `ClaimBlock`'s fixed `capBlocks` Keccak calls and finish with fixed row targets.
    recordExtraKeccakCalls profile.claimCapBlocks
    let circuitName :=
      s!"universal recursion (xmss={profile.xmssCap}, sphincs={profile.sphincsCap}, claims={profile.claimCapBlocks})"
    finishPadded #[cbTable, pubTable] targets circuitName

structure UniversalResult where
  profile : UniversalProfile
  circuit : Ir.Circuit
  iv : Array UInt64
  layout : Layout
  regStack : RegisteredStack
  targets : Array (Kind × Nat)
deriving Inhabited

/-- Fixed-point solver compiling Universal `R` directly in Clean/Lean 4. -/
def buildUniversalR (profile : UniversalProfile := {}) : Except String UniversalResult := do
  let leaves ← UniversalLeaves.build profile
  let padKinds : Array Kind := #[.mul, .sqr, .mulZ, .lin, .linZ, .hint, .dup]
  let mut skeleton := bootstrapSkeleton
  let mut targets : Array (Kind × Nat) := #[]
  for iter in [:8] do
    let (circuit, counts) := buildRInstance profile leaves skeleton targets
    let mut nextTargets : Array (Kind × Nat) := Array.mkEmpty padKinds.size
    let mut grew := false
    for kind in padKinds do
      let mut used : Nat := 0
      for (k, n) in counts do
        if k == kind then used := n
      let mut prev : Nat := 0
      for (k, n) in targets do
        if k == kind then prev := n
      let want ←
        if used > prev then
          grew := true
          pure (roundUp (used + 64) 512)
        else
          pure prev
      nextTargets := nextTargets.push (kind, want)
    if !grew && iter > 0 && skeletonEq circuit skeleton then
      let iv := fiatShamirIv circuit
      let layout := Layout.ofCircuit circuit
      let regStack := RegisteredStack.ofCircuit circuit
      return {
        profile := profile
        circuit := circuit
        iv := iv
        layout := layout
        regStack := regStack
        targets := targets
      }
    targets := nextTargets
    skeleton := circuit
  throw "universal recursion fixed point did not converge within 8 iterations"

/-! ## Compact metadata artifact (`LURM1`) pinning Universal `R` under CI's 1 MiB file limit -/

/-- Kind tag matching Rust's `decode_universal_meta`. -/
def padKindTag : Kind → UInt8
  | .mul => 0
  | .sqr => 1
  | .mulZ => 2
  | .lin => 3
  | .linZ => 4
  | .hint => 5
  | .dup => 6
  | _ => 255

/-- Encode `UniversalResult` into the compact `LURM1` metadata format (~160 bytes) committed in `clean_artifacts/`. -/
def encodeUniversalMeta (r : UniversalResult) : ByteArray := Id.run do
  let mut out := "LURM1".toUTF8 ++ ByteArray.mk #[0, 0, 0]
  out := pushU32LE out r.profile.xmssCap.toUInt32
  out := pushU32LE out r.profile.sphincsCap.toUInt32
  out := pushU32LE out r.profile.claimCapBlocks.toUInt32
  out := pushU32LE out r.profile.leafRate.toUInt32
  out := pushU32LE out r.profile.rec1Rate.toUInt32
  for i in [:4] do
    out := pushU64LE out r.iv[i]!
  out := pushU32LE out (r.circuit.tables.size + 1).toUInt32 -- total tables incl. Keccak
  out := pushU32LE out r.layout.stackLog.toUInt32
  out := pushU32LE out r.regStack.vars.toUInt32
  out := pushU32LE out r.regStack.slots.size.toUInt32
  out := pushU64LE out r.circuit.keccakRows
  out := pushU32LE out r.targets.size.toUInt32
  for (kind, count) in r.targets do
    out := pushU8 out (padKindTag kind)
    out := pushU32LE out count.toUInt32
  return out

end LeanCircuit.Circuits.UniversalR
