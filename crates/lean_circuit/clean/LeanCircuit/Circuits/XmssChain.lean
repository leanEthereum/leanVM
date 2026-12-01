/-
  LeanCircuit.Circuits.XmssChain

  Clean component for leanXMSS WOTS+C (w = 2) chain digit thermometer encoding and target-sum
  power factor `g^d`, matching `crates/lean_circuit/src/programs/gadgets.rs`, with a Lean 4
  soundness proof (`xmssStep_sound`).
-/

module

public import LeanCircuit.Compile
public import LeanCircuit.Keccak

@[expose] public section

namespace LeanCircuit.Circuits.XmssChain

open LeanCircuit.Compile

/-- Channel carrying `(row_id, gpow_digit)` from the thermometer table to the public commitment table. -/
def digitChan : Channel K (fields 2) :=
  vecChannel "xmss_digit_pow" 2

/--
Clean row body for a WOTS+C `w = 2` thermometer-encoded digit `d ∈ {0, 1, 2, 3}`:
- columns: 0 = idx (structure), 1 = g0, 2 = g1, 3 = g2, 4 = g01, 5 = pow_d
- thermometer bits: `g_i ∈ {0, 1}` with `g_0 >= g_1 >= g_2` (monotonicity)
- `g01 = g0 * g1`? No: since `g_0 >= g_1 >= g_2`, `d = g_0 + g_1 + g_2` has:
  - `d = 0`: `(0, 0, 0)` -> `g^0 = 1`
  - `d = 1`: `(1, 0, 0)` -> `g^1 = G`
  - `d = 2`: `(1, 1, 0)` -> `g^2 = G^2`
  - `d = 3`: `(1, 1, 1)` -> `g^3 = G^3`
  Hence `pow_d = 1 + g0 * (1 + G) + g1 * (G + G^2) + g2 * (G^2 + G^3)` (purely linear in `g0, g1, g2`!).
-/
def xmssStepBody : Circuit K Unit := do
  let idx := colVar 0
  let g0 := colVar 1
  let g1 := colVar 2
  let g2 := colVar 3
  let powD := colVar 4
  let one := constWord 1
  -- Boolean constraints: g_i * (g_i + 1) = 0
  assertZero (g0 * (g0 + one))
  assertZero (g1 * (g1 + one))
  assertZero (g2 * (g2 + one))
  -- Monotonicity: (g0 + 1) * g1 = 0 and (g1 + 1) * g2 = 0
  assertZero ((g0 + one) * g1)
  assertZero ((g1 + one) * g2)
  -- Exact power G^d = 1 + g0*(1 + G) + g1*(G + G^2) + g2*(G^2 + G^3)
  -- Since G = 0x2, G^2 = 0x4, G^3 = 0x8, the XOR differences are 0x3, 0x6, 0xC.
  let c0 := constWord 0x3
  let c1 := constWord 0x6
  let c2 := constWord 0xC
  assertZero (powD + one + g0 * c0 + g1 * c1 + g2 * c2)
  Channel.push digitChan #v[idx, powD]

private lemma bool_eq_zero_or_one {x : K} (h : x * (x + 1) = 0) : x = 0 ∨ x = 1 := by
  rcases mul_eq_zero.mp h with hx | hx1
  · exact Or.inl hx
  · right
    have hadd := congrArg (fun t => t + 1) hx1
    simp only [add_assoc, zero_add] at hadd
    have h1 : (1 : K) + 1 = 0 := CharTwo.add_self_eq_zero (1 : K)
    rw [h1, add_zero] at hadd
    exact hadd

/--
Soundness of `xmssStepBody`: any satisfying row encodes a valid WOTS+C digit `d ∈ {0, 1, 2, 3}`
whose `pow_d` column equals `G^d`.
-/
theorem xmssStep_sound (env : Environment K)
    (h : Operations.ConstraintsHold env (xmssStepBody.operations 5)) :
    ∃ d : Fin 4, env.get 4 = G ^ d.val := by
  simp only [xmssStepBody, colVar, constWord, circuit_norm, forall_eq_or_imp, forall_eq] at h
  rcases h with ⟨hb0, hb1, hb2, hm01, hm12, hpow⟩
  have h1 : K.ofUInt64 1 = 1 := rfl
  rw [h1] at hb0 hb1 hb2 hm01 hm12 hpow
  have h_eq : env.get 4 = 1 + env.get 1 * K.ofUInt64 0x3
      + env.get 2 * K.ofUInt64 0x6
      + env.get 3 * K.ofUInt64 0xC := by
    have hself : env.get 4 + env.get 4 = 0 := CharTwo.add_self_eq_zero (env.get 4)
    calc env.get 4
        = env.get 4 + (env.get 4 + 1 + env.get 1 * K.ofUInt64 0x3
            + env.get 2 * K.ofUInt64 0x6
            + env.get 3 * K.ofUInt64 0xC) := by rw [hpow, add_zero]
      _ = (env.get 4 + env.get 4) + 1 + env.get 1 * K.ofUInt64 0x3
            + env.get 2 * K.ofUInt64 0x6
            + env.get 3 * K.ofUInt64 0xC := by ring
      _ = 1 + env.get 1 * K.ofUInt64 0x3
            + env.get 2 * K.ofUInt64 0x6
            + env.get 3 * K.ofUInt64 0xC := by rw [hself, zero_add]
  have hc0 : K.ofUInt64 0x3 = 1 + G := BF64.toBitVec_injective (by decide +kernel)
  have hc1 : K.ofUInt64 0x6 = G + G ^ 2 := BF64.toBitVec_injective (by decide +kernel)
  have hc2 : K.ofUInt64 0xC = G ^ 2 + G ^ 3 := BF64.toBitVec_injective (by decide +kernel)
  rw [hc0, hc1, hc2] at h_eq
  rcases bool_eq_zero_or_one hb0 with hg0 | hg0 <;>
  rcases bool_eq_zero_or_one hb1 with hg1 | hg1 <;>
  rcases bool_eq_zero_or_one hb2 with hg2 | hg2
  · refine ⟨⟨0, by decide⟩, ?_⟩; rw [h_eq, hg0, hg1, hg2]; simp
  · rw [hg1, hg2] at hm12; simp at hm12
  · rw [hg0, hg1] at hm01; simp at hm01
  · rw [hg0, hg1] at hm01; simp at hm01
  · refine ⟨⟨1, by decide⟩, ?_⟩
    rw [h_eq, hg0, hg1, hg2]; simp [CharTwo.add_self_eq_zero, ← add_assoc]
  · rw [hg1, hg2] at hm12; simp at hm12
  · refine ⟨⟨2, by decide⟩, ?_⟩
    rw [h_eq, hg0, hg1, hg2]
    have h1 : (1 : K) + 1 = 0 := CharTwo.add_self_eq_zero 1
    have hG : G + G = 0 := CharTwo.add_self_eq_zero G
    calc 1 + 1 * (1 + G) + 1 * (G + G ^ 2) + 0 * (G ^ 2 + G ^ 3)
        = (1 + 1) + (G + G) + G ^ 2 := by ring
      _ = G ^ 2 := by rw [h1, hG]; simp
  · refine ⟨⟨3, by decide⟩, ?_⟩
    rw [h_eq, hg0, hg1, hg2]
    have h1 : (1 : K) + 1 = 0 := CharTwo.add_self_eq_zero 1
    have hG : G + G = 0 := CharTwo.add_self_eq_zero G
    have hG2 : G ^ 2 + G ^ 2 = 0 := CharTwo.add_self_eq_zero (G ^ 2)
    calc 1 + 1 * (1 + G) + 1 * (G + G ^ 2) + 1 * (G ^ 2 + G ^ 3)
        = (1 + 1) + (G + G) + (G ^ 2 + G ^ 2) + G ^ 3 := by ring
      _ = G ^ 3 := by rw [h1, hG, hG2]; simp

/-- Public aggregator row pulling all 4 digit powers `(d = 0, 1, 2, 3)` and hashing them via Keccak. -/
def xmssCommitBody : Circuit K Unit := do
  let req := colVar 0
  let vals : Vector (Expression K) 4 := Vector.ofFn fun i => colVar (1 + i.val)
  let out : Vector (Expression K) 16 := Vector.ofFn fun i => colVar (5 + i.val)
  for i in [:4] do
    Channel.pull digitChan #v[constWord (gpowWord i.toUInt64), vals[i]!]
  let input : Vector (Expression K) 25 := Vector.ofFn fun i =>
    if h : i.val < 4 then vals[i.val]
    else if i.val = 4 then constWord 0x01
    else if i.val = 16 then constWord 0x8000000000000000
    else constWord 0
  keccakCallWide req input out
  Channel.pull publicChan #v[out[0], out[1], out[2], out[3]]

def buildCircuit : Except String Ir.Circuit := do
  let c0 : Ir.Channels := {}
  let (pubId, c1) := c0.fresh
  let (digId, c2) := c1.fresh
  let (kc, _) := c2.freshKeccak
  let cmap := ("xmss_digit_pow", digId) :: standardChannelMap pubId kc

  let stepCols : Array Ir.Column :=
    #[ { name := "idx", kind := .structure (Ir.Structure.gpowIndex 0 1 2) }
     , { name := "g0", kind := .committed 0 }
     , { name := "g1", kind := .committed 0 }
     , { name := "g2", kind := .committed 0 }
     , { name := "pow_d", kind := .committed 1 } ]
  let stepTable ← compileCleanTable "xmss_chain_step" 4 2 stepCols cmap xmssStepBody

  let mut commitCols : Array Ir.Column :=
    #[ { name := "req", kind := .structure (Ir.Structure.constant (gpowWord 1)) } ]
  for i in [:4] do
    commitCols := commitCols.push { name := s!"d_{i}", kind := .committed 0 }
  for i in [:16] do
    commitCols := commitCols.push { name := s!"out_{i}", kind := .committed 0 }
  let commitTable ← compileCleanTable "xmss_commit" 1 0 commitCols cmap xmssCommitBody

  return {
    name := "clean_xmss_chain"
    publicChannel := pubId
    keccakChannels := kc
    keccakRows := 1
    tables := #[stepTable, commitTable]
  }

def buildWitness : Ir.Witness := Id.run do
  let digits : Array UInt64 := #[0, 1, 2, 3]
  let mut g0 : Array UInt64 := #[]
  let mut g1 : Array UInt64 := #[]
  let mut g2 : Array UInt64 := #[]
  let mut powD : Array UInt64 := #[]
  for d in digits do
    g0 := g0.push (if d >= 1 then 1 else 0)
    g1 := g1.push (if d >= 2 then 1 else 0)
    g2 := g2.push (if d >= 3 then 1 else 0)
    powD := powD.push (gpowWord d)

  let mut kIn : Array UInt64 := Array.replicate 25 0
  for i in [:4] do
    kIn := kIn.set! i powD[i]!
  kIn := kIn.set! 4 0x01
  kIn := kIn.set! 16 0x8000000000000000
  let kOut := Keccak.keccakF kIn

  let mut commitCols : Array (Array UInt64) := #[]
  for i in [:4] do
    commitCols := commitCols.push #[powD[i]!]
  for i in [:16] do
    commitCols := commitCols.push #[kOut[i]!]

  return {
    publicInput := Keccak.digestBytes kOut
    tables := #[#[g0, g1, g2, powD], commitCols]
    keccak := #[{ req := gpowWord 1, wide := true, full := false, input := kIn }]
  }

end LeanCircuit.Circuits.XmssChain
