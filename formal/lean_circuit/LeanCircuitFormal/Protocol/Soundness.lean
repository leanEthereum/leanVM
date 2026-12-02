module

public import LeanCircuitFormal.Protocol.KeccakRingWhir
public import LeanVM.Protocol.Verifier.Cost
public import LeanVM.Protocol.Compile.Rom.Sound
public import LeanVM.Protocol.EndToEnd.Sound.Statements
public import LeanVM.Protocol.EndToEnd.Sound.Extractor
public import LeanVM.Protocol.Rpm.Cost
public import LeanVM.Protocol.Rpm.Duplex
public import LeanVM.Protocol.Rpm.Game
public import LeanVM.Protocol.Rpm.ExtractF
public import LeanVM.Protocol.WithHashBridge
import LeanVM.Protocol.EndToEnd.Sound.Runs
import LeanVM.ToMathlib.List
import LeanVM.Protocol.Rpm.RpmRelabel
import LeanVM.Protocol.Rpm.RomRelabel
import Common.PiOnly
import Common.Linear

/-!
# Knowledge soundness of the leanCircuit verifier (ROM and RPM)

This module lifts the doom certificate `circuitCert` (`Protocol/KeccakRingWhir.lean`) to
end-to-end knowledge soundness of both `Verifier.verifyCircuitWithIv` (pre-hashed IV) and
`Verifier.verifyCircuitWith` (circuit IV hashed from the circuit) in the two-oracle random-oracle
model (`KeccakCalls`) and the random-permutation model (`Common.RandomPermutationOracles`).

* **Two-oracle verifier and cost/duplex discipline**: `verifyCircuitWithIvHash` and
  `verifyCircuitWithHash`, their bridges to `verifyCircuitWithIv` / `verifyCircuitWith`, query
  bounds (`circuitQueryBound`, `ivHashCount`), weight bounds (`circuitPermCalls`, `ivPermCalls`),
  and the duplex discipline (`duplexVm_circuitIv`, `duplexVm_circuitWith`).
* **Straight-line extractor**: `circuitExtractor c pi T proof` reads the rate scalar from
  `proof.stream[0]` and the stack commitment root from `(proof.stream[1], proof.stream[2])`,
  extracts the committed word from the Keccak-256 evaluations of the adversary's transcript `T`
  (with no sponge replay and no `F` queries), and returns a witness `w` satisfying
  `Satisfied c pi w` when a good candidate exists.
* **ROM soundness**: `circuitIv_knowledgeRom` and `circuit_knowledgeRom`, combining
  `romSound_logG`, `committedWord_eq`, and the fresh-root bound `prEvent_logged2_fresh_root_le`.
* **RPM soundness**: `circuitIv_knowledgeSoundnessRpm` and `circuit_knowledgeSoundnessRpm`, via
  derandomization (`exists_det_of`, `exists_det`), `Common.keccak256_transfer2`, and the
  transcript-hash equivalence `transcriptHashes_eq_of_mem_support_gen`.
-/

namespace LeanCircuitFormal.Protocol

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.Params
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Rom LeanVM.Rpm
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## Two-oracle verifier and bridges -/

section WithHash

variable {m : Type → Type} [Monad m]
  (H : Bytes → m Digest256) (F : KeccakState → m KeccakState)

/-- Two-oracle form of `Verifier.putColumnWith`. -/
def putColumnWithHash (column : Verifier.Column) (padding : UInt64) : m Bytes := do
  let kind ← match column with
    | .committed => pure (Verifier.putNat 0)
    | .structure s => do
      let registered ← match s.registered with
        | none => pure (Verifier.putNat 0)
        | some values => do
          let digest ← H (values.flatMap wordBytes)
          pure (Verifier.putNat (1 + values.length) ++ digestBytes digest)
      let terms := Verifier.putNat s.terms.length ++ s.terms.flatMap fun term ↦
        wordBytes term.coeff ++ Verifier.putNat term.factors.length ++
          term.factors.flatMap fun (a, b) ↦ wordBytes a ++ wordBytes b
      pure (Verifier.putNat 1 ++ registered ++ terms)
    | .keccakIn l => pure (Verifier.putNat (2 + 2 * l))
    | .keccakOut l => pure (Verifier.putNat (3 + 2 * l))
  pure (kind ++ wordBytes padding)

/-- Two-oracle form of `Verifier.putTableWith`. -/
def putTableWithHash (t : Verifier.Table) : m Bytes := do
  let columns ← (t.columns.zip t.padding).mapM fun (column, padding) ↦
    putColumnWithHash H column padding
  pure (Verifier.putString t.name ++ Verifier.putNat t.rows ++ Verifier.putNat t.logHeight ++
    Verifier.putNat t.columns.length ++ columns.flatten ++
    Verifier.putNat t.constraints.length ++ t.constraints.flatMap Verifier.putExpr ++
    Verifier.putNat t.flushes.length ++ t.flushes.flatMap fun f ↦
      Verifier.putNat (if f.direction = .push then 1 else 0) ++
        wordBytes ((f.gate.map Nat.toUInt64).getD 0xFFFFFFFFFFFFFFFF) ++
        Verifier.putNat f.coords.length ++ f.coords.flatMap Verifier.putExpr)

/-- Two-oracle form of `Verifier.ivPreimageWith`. -/
def ivPreimageWithHash (c' : Verifier.Circuit) : m Bytes := do
  let tables ← c'.tables.mapM (putTableWithHash H)
  pure (Verifier.circuitTag ++ Verifier.putString c'.name ++ Verifier.putNat c'.keccakTable ++
    wordBytes c'.publicChannel ++ Verifier.putNat c'.tables.length ++ tables.flatten)

/-- Two-oracle form of `Verifier.fiatShamirIvWith`. -/
def fiatShamirIvWithHash (c' : Verifier.Circuit) : m Digest256 := do
  H (← ivPreimageWithHash H c')

/-- Two-oracle form of `Verifier.verifyCircuitWithIv`. -/
def verifyCircuitWithIvHash (c' : Verifier.Circuit) (iv pi : Digest256) (proof : Proof) :
    m Bool := do
  let seed ← F (seedInput iv pi)
  runProofWithHash H F (Verifier.circuitVerifierProgram c' pi) seed proof

/-- Two-oracle form of `Verifier.verifyCircuitWith`. -/
def verifyCircuitWithHash (c' : Verifier.Circuit) (pi : Digest256) (proof : Proof) : m Bool := do
  verifyCircuitWithIvHash H F c' (← fiatShamirIvWithHash H c') pi proof

end WithHash

section WithHashBridge

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

private theorem putColumnWith_eq_withHash (column : Verifier.Column) (padding : UInt64) :
    Verifier.putColumnWith π column padding =
      putColumnWithHash (keccak256With π) column padding := by
  cases column <;> rfl

private theorem putTableWith_eq_withHash (t : Verifier.Table) :
    Verifier.putTableWith π t = putTableWithHash (keccak256With π) t := by
  unfold Verifier.putTableWith putTableWithHash
  congr 1

theorem ivPreimageWith_eq_withHash (c' : Verifier.Circuit) :
    Verifier.ivPreimageWith π c' = ivPreimageWithHash (keccak256With π) c' := by
  unfold Verifier.ivPreimageWith ivPreimageWithHash
  congr 1

theorem fiatShamirIvWith_eq_withHash (c' : Verifier.Circuit) :
    Verifier.fiatShamirIvWith π c' = fiatShamirIvWithHash (keccak256With π) c' := by
  simp only [Verifier.fiatShamirIvWith, fiatShamirIvWithHash, ivPreimageWith_eq_withHash]

theorem verifyCircuitWithIv_eq_withHash (c' : Verifier.Circuit) (iv pi : Digest256)
    (proof : Proof) :
    Verifier.verifyCircuitWithIv π c' iv pi proof =
      verifyCircuitWithIvHash (keccak256With π) π c' iv pi proof := by
  simp only [Verifier.verifyCircuitWithIv, verifyCircuitWithIvHash, runProof_eq_withHash]

theorem verifyCircuitWith_eq_withHash (c' : Verifier.Circuit) (pi : Digest256) (proof : Proof) :
    Verifier.verifyCircuitWith π c' pi proof =
      verifyCircuitWithHash (keccak256With π) π c' pi proof := by
  simp only [Verifier.verifyCircuitWith, verifyCircuitWithHash, fiatShamirIvWith_eq_withHash,
    verifyCircuitWithIv_eq_withHash]

end WithHashBridge

section SimulateQBridge

variable {r : Type → Type} [Monad r] [LawfulMonad r] (impl : QueryImpl KeccakCalls r)

private theorem simulateQ_mapM {α β : Type} (f : α → OracleComp KeccakCalls β) :
    ∀ l : List α, simulateQ impl (l.mapM f) = l.mapM (fun a ↦ simulateQ impl (f a))
  | [] => by simp
  | a :: l => by simp [List.mapM_cons, simulateQ_mapM f l]

/-- The two oracle calls answered over `π` in `Common.RandomPermutationOracles`: Keccak-256 as the
sponge over `π`, Keccak-f[1600] as `π`. -/
def circuitKeccakOverPerm : QueryImpl KeccakCalls (OracleComp Common.RandomPermutationOracles)
  | .inl x => keccak256With Common.queryPermutation x
  | .inr s => Common.queryPermutation s

theorem lazy_comp_circuitKeccakOverPerm :
    Common.lazyRandomPermutationOracles ∘ₛ circuitKeccakOverPerm =
      keccakCallsOverRandomPermutation := by
  funext t
  rcases t with x | s
  · show simulateQ Common.lazyRandomPermutationOracles
      (keccak256With Common.queryPermutation x) = keccak256With lazyPermutationForward x
    rw [Common.simulateQ_keccak256With]
    congr 1; funext s; simp only [Common.queryPermutation, simulateQ_spec_query]; rfl
  · simp only [QueryImpl.apply_compose, circuitKeccakOverPerm, Common.queryPermutation,
      simulateQ_spec_query]; rfl

theorem simulateQ_lazy_circuitKeccakOverPerm {α : Type} (oa : OracleComp KeccakCalls α) :
    simulateQ Common.lazyRandomPermutationOracles (simulateQ circuitKeccakOverPerm oa) =
      simulateQ keccakCallsOverRandomPermutation oa := by
  rw [← QueryImpl.simulateQ_compose, lazy_comp_circuitKeccakOverPerm]

private theorem simulateQ_putColumnWithHash (col : Verifier.Column) (pad : UInt64) :
    simulateQ impl (putColumnWithHash callKeccak256 col pad) =
      putColumnWithHash (implH impl) col pad := by
  cases col with
  | committed => simp [putColumnWithHash]
  | keccakIn l => simp [putColumnWithHash]
  | keccakOut l => simp [putColumnWithHash]
  | «structure» s =>
    cases hs : s.registered with
    | none => simp [putColumnWithHash, hs]
    | some vals =>
      simp only [putColumnWithHash, hs, simulateQ_bind, simulateQ_pure, callKeccak256,
        simulateQ_spec_query]
      rfl

private theorem simulateQ_putTableWithHash (t : Verifier.Table) :
    simulateQ impl (putTableWithHash callKeccak256 t) =
      putTableWithHash (implH impl) t := by
  simp only [putTableWithHash, simulateQ_bind, simulateQ_pure, simulateQ_mapM]
  congr 1; congr 1; funext ⟨col, pad⟩
  exact simulateQ_putColumnWithHash impl col pad

theorem simulateQ_ivPreimageWithHash (c' : Verifier.Circuit) :
    simulateQ impl (ivPreimageWithHash callKeccak256 c') =
      ivPreimageWithHash (implH impl) c' := by
  simp only [ivPreimageWithHash, simulateQ_bind, simulateQ_pure, simulateQ_mapM]
  congr 1; congr 1; funext t
  exact simulateQ_putTableWithHash impl t

theorem simulateQ_fiatShamirIvWithHash (c' : Verifier.Circuit) :
    simulateQ impl (fiatShamirIvWithHash callKeccak256 c') =
      fiatShamirIvWithHash (implH impl) c' := by
  simp only [fiatShamirIvWithHash, simulateQ_bind, simulateQ_ivPreimageWithHash]
  congr 1; funext bs
  simp [callKeccak256, implH]

theorem simulateQ_verifyCircuitWithIvHash (c' : Verifier.Circuit) (iv pi : Digest256)
    (proof : Proof) :
    simulateQ impl (verifyCircuitWithIvHash callKeccak256 callKeccakF1600 c' iv pi proof) =
      verifyCircuitWithIvHash (implH impl) (implF impl) c' iv pi proof := by
  simp only [verifyCircuitWithIvHash, simulateQ_bind, simulateQ_runProof, callKeccakF1600,
    simulateQ_spec_query, implF]

theorem simulateQ_verifyCircuitWithHash (c' : Verifier.Circuit) (pi : Digest256) (proof : Proof) :
    simulateQ impl (verifyCircuitWithHash callKeccak256 callKeccakF1600 c' pi proof) =
      verifyCircuitWithHash (implH impl) (implF impl) c' pi proof := by
  simp only [verifyCircuitWithHash, simulateQ_bind, simulateQ_fiatShamirIvWithHash,
    simulateQ_verifyCircuitWithIvHash]

theorem verifyCircuitWithIv_queryPermutation (c' : Verifier.Circuit) (iv pi : Digest256)
    (proof : Proof) :
    Verifier.verifyCircuitWithIv Common.queryPermutation c' iv pi proof =
      simulateQ circuitKeccakOverPerm
        (verifyCircuitWithIvHash callKeccak256 callKeccakF1600 c' iv pi proof) := by
  rw [verifyCircuitWithIv_eq_withHash, simulateQ_verifyCircuitWithIvHash]; rfl

theorem verifyCircuitWith_queryPermutation (c' : Verifier.Circuit) (pi : Digest256)
    (proof : Proof) :
    Verifier.verifyCircuitWith Common.queryPermutation c' pi proof =
      simulateQ circuitKeccakOverPerm
        (verifyCircuitWithHash callKeccak256 callKeccakF1600 c' pi proof) := by
  rw [verifyCircuitWith_eq_withHash, simulateQ_verifyCircuitWithHash]; rfl

end SimulateQBridge

/-! ## Verifier cost, widths, weight bounds, and duplex discipline -/

/-- Upper bound on the GKR walk cost for any bus depth `< 64`. -/
def circuitGkrBound : ℕ := max (gkrCost 62 0) (gkrCost 63 0)

theorem gkrCost_lt_64 : ∀ D < 64, gkrCost D 0 ≤ circuitGkrBound := by decide

/-- Fixed cost (in quarters of a query) of `circuitVerifierProgram` excluding table-width reads. -/
def circuitBaseCost : ℕ :=
  1 + 2 + oodCost + (5 + 4 * 2 ^ busBits + 4 + (2 + circuitGkrBound)) +
    (5 + 4 + 30 * roundCost 4) + keccakCost 27 + ringCost + (4 + whirBound)

/-- Total cost (in quarters of a query) of `circuitVerifierProgram c' pi`. -/
def circuitCost (c' : Verifier.Circuit) : ℕ := circuitBaseCost + totalWidth c'

/-- Total query bound (in oracle queries) of `verifyCircuitWithIvHash` on `c'`. -/
def circuitQueryBound (c' : Verifier.Circuit) : ℕ := 1 + circuitCost c' / 4

/-- Total permutation-call bound of `verifyCircuitWithIvHash` on `c'`. -/
def circuitPermCalls (c' : Verifier.Circuit) : ℕ := circuitQueryBound c' * 2 ^ 30

section CostProofs

private theorem costs_readTables {height : ℕ} :
    ∀ (ts : List Verifier.Table),
      VerifierProgram.Costs height (ts.mapM fun t ↦ VerifierProgram.readScalars t.width)
        (ts.map Verifier.Table.width).sum fun _ ↦ True
  | [] => by simp [List.mapM_nil]; trivial
  | t :: ts => by
    rw [List.mapM_cons]
    refine VerifierProgram.Costs.seq (VerifierProgram.Costs.readN t.width) (fun _ _ ↦
      VerifierProgram.Costs.seq (costs_readTables ts) (fun _ _ ↦ trivial) (by simp)) (by simp)

private theorem costs_commitPhase (layout : Verifier.CircuitLayout)
    (hmax : layout.stackLog ≤ Whir.maxLogStack) :
    VerifierProgram.Costs costHeight (Verifier.commitPhase layout) (1 + 2 + oodCost)
      fun p ↦ 1 ≤ p.1 ∧ p.1 ≤ 4 := by
  unfold Verifier.commitPhase
  refine VerifierProgram.Costs.seq VerifierProgram.Costs.readE (fun rate _ ↦
    VerifierProgram.Costs.seq (VerifierProgram.Costs.require (n := 0) _) (fun _ _ ↦
      VerifierProgram.Costs.seq (VerifierProgram.Costs.require (n := 0) _) (fun _ hr ↦
        VerifierProgram.Costs.seq
          (costs_commitStack layout.stackLog (kToNat (rate.limb 0))
            fun levels h ↦ (ladder_cost _ _ levels h).2.1) (fun _ _ ↦
          VerifierProgram.Costs.seq (costs_readOod layout.stackLog hmax)
            (fun _ _ ↦ hr) (by omega))
          (by omega))
        (by omega))
      (by omega))
    (by omega)

private theorem costs_busPhase (c' : Verifier.Circuit) (pi : Digest256) :
    VerifierProgram.Costs costHeight (Verifier.busPhase c' pi)
      (5 + 4 * 2 ^ busBits + 4 + (2 + circuitGkrBound)) fun _ ↦ True := by
  unfold Verifier.busPhase
  refine VerifierProgram.Costs.seq (VerifierProgram.Costs.require (n := 0) _) (fun _ hd ↦
    VerifierProgram.Costs.seq (VerifierProgram.Costs.grindP _) (fun _ _ ↦
      VerifierProgram.Costs.seq (VerifierProgram.Costs.sampleN _) (fun _ _ ↦
        VerifierProgram.Costs.seq VerifierProgram.Costs.sampleE (fun _ _ ↦
          VerifierProgram.Costs.seq
            ((costs_verifyGkrGrandProducts (Verifier.busDepth c')).mono
              (m := 2 + circuitGkrBound) (by have := gkrCost_lt_64 _ hd; omega) fun _ h ↦ h)
            (fun _ _ ↦
              VerifierProgram.Costs.seq (VerifierProgram.Costs.require (n := 0) _)
                (fun _ _ ↦ trivial) (Nat.zero_le _))
            (by omega))
          (by omega))
        (by omega))
      (by omega))
    (by omega)

private theorem table_wellFormed_of_validate' {c' : Verifier.Circuit} (hval : c'.validate = true)
    (i : ℕ) (hi : i < c'.tables.length) :
    c'.tables[i].wellFormed (i == c'.keccakTable) = true := by
  unfold Verifier.Circuit.validate at hval
  simp only [Bool.and_eq_true, List.all_eq_true] at hval
  have hmem : (c'.tables[i], i) ∈ c'.tables.zipIdx :=
    List.mem_iff_getElem.mpr ⟨i, by simp [hi], by simp⟩
  exact hval.1.1 (c'.tables[i], i) hmem

private theorem costs_tablePhase (c' : Verifier.Circuit) (hval : c'.validate = true)
    (bus : Verifier.BusResult) :
    VerifierProgram.Costs costHeight (Verifier.tablePhase c' bus)
      (5 + 4 + 30 * roundCost 4 + totalWidth c') fun _ ↦ True := by
  have htau : tauMax c' ≤ 30 := by
    unfold tauMax
    refine List.foldl_max_le 30 _ 0 (Nat.zero_le _) fun h hh ↦ ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hh
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
    have hwf := table_wellFormed_of_validate' hval i hi
    simp only [Verifier.Table.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact hwf.1.1.1.1.1.2
  have hr4 : roundCost 4 = 12 := rfl
  have htw : (c'.tables.map Verifier.Table.width).sum = totalWidth c' := rfl
  rw [tablePhase_eq]
  refine VerifierProgram.Costs.seq (VerifierProgram.Costs.grindP _) (fun _ _ ↦
    VerifierProgram.Costs.seq VerifierProgram.Costs.sampleE (fun _ _ ↦
      VerifierProgram.Costs.seq (costs_sumcheck 4 _ _) (fun _ _ ↦
        VerifierProgram.Costs.seq (costs_readTables c'.tables) (fun _ _ ↦
          VerifierProgram.Costs.seq (VerifierProgram.Costs.require (n := 0) _) (fun _ _ ↦
            VerifierProgram.Costs.seq (VerifierProgram.Costs.require (n := 0) _)
              (fun _ _ ↦ trivial) (Nat.zero_le _))
            (Nat.zero_le _))
          (by simp only [List.length_replicate, hr4]; omega))
        (by simp only [List.length_replicate, hr4]; omega))
      (by omega))
    (by omega)

private theorem costs_ringSwitchWith (bits : ℕ) (point s : List E) :
    VerifierProgram.Costs costHeight (Verifier.ringSwitchWith bits point s) ringCost
      fun _ ↦ True := by
  unfold Verifier.ringSwitchWith
  exact VerifierProgram.Costs.seq (VerifierProgram.Costs.grindP _) (fun _ _ ↦
    VerifierProgram.Costs.seq (VerifierProgram.Costs.sampleN _) (fun _ _ ↦ trivial)
      (by simp [ringCost]))
    (by simp [ringCost])

private theorem keccakTable_lt_of_validate' {c' : Verifier.Circuit} (hval : c'.validate = true) :
    c'.keccakTable < c'.tables.length := by
  unfold Verifier.Circuit.validate at hval
  simp only [Bool.and_eq_true] at hval
  cases hget : c'.tables[c'.keccakTable]? with
  | none => simp [hget] at hval
  | some _ => exact (List.getElem?_eq_some_iff.mp hget).1

private theorem costs_keccakPhase (c' : Verifier.Circuit) (hval : c'.validate = true)
    (layout : Verifier.CircuitLayout) (point : List E) (evals : List (List E)) :
    VerifierProgram.Costs costHeight (Verifier.keccakPhase c' layout point evals)
      (keccakCost 27 + ringCost) fun _ ↦ True := by
  unfold Verifier.keccakPhase
  have hklt := keccakTable_lt_of_validate' hval
  have hwf := table_wellFormed_of_validate' hval c'.keccakTable hklt
  simp only [Verifier.Table.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
  have hlog : (c'.tables.getD c'.keccakTable default).logHeight ≤ 30 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt, Option.getD_some]
    exact hwf.1.1.1.1.1.2
  have hlen : (point.take (c'.tables.getD c'.keccakTable default).logHeight).length ≤ 30 := by
    rw [List.length_take]; omega
  refine VerifierProgram.Costs.seq (costs_verifyKeccak _ _ _ hlen) (fun _ _ ↦
    VerifierProgram.Costs.seq (costs_ringSwitchWith _ _ _) (fun _ _ ↦ trivial) (by omega))
    (by omega)

private theorem costs_verifyStackedOpeningWith (bits stackLog logInvRate : ℕ)
    (claims : List StackClaim) :
    VerifierProgram.Costs costHeight
      (Verifier.verifyStackedOpeningWith bits stackLog logInvRate claims) (4 + whirBound)
      fun _ ↦ True := by
  unfold Verifier.verifyStackedOpeningWith
  exact VerifierProgram.Costs.seq (VerifierProgram.Costs.require (n := 0) _) (fun _ _ ↦
    VerifierProgram.Costs.seq VerifierProgram.Costs.sampleE (fun _ _ ↦
      (costs_verifyWhir _ _ _ _ whirBound fun levels h ↦
        ⟨(ladder_cost _ _ levels h).1, (ladder_cost _ _ levels h).2.2.1,
          (ladder_cost _ _ levels h).2.2.2⟩).mono (by omega) fun _ h ↦ h) (by omega))
    (Nat.zero_le _)

/-- Every run of `Verifier.circuitVerifierProgram c' pi` costs at most `circuitCost c'` quarters,
with every commitment of height at most `costHeight`. -/
theorem costLE_circuitVerifierProgram (c' : Verifier.Circuit) (pi : Digest256) :
    (Verifier.circuitVerifierProgram c' pi).CostLE costHeight (circuitCost c') := by
  unfold Verifier.circuitVerifierProgram circuitCost circuitBaseCost
  refine VerifierProgram.Costs.seq (VerifierProgram.Costs.require (n := 0) _) (fun _ hval ↦
    VerifierProgram.Costs.seq (costs_liftOption _ 0) (fun layout hlay ↦ ?_) (Nat.zero_le _))
    (Nat.zero_le _)
  have hmax : layout.stackLog ≤ Whir.maxLogStack := (circuitLayout_valid hval hlay).2.2.2.2.1
  refine VerifierProgram.Costs.seq (costs_commitPhase layout hmax) (fun _ _ ↦
    VerifierProgram.Costs.seq (costs_busPhase c' pi) (fun _ _ ↦
      VerifierProgram.Costs.seq (costs_tablePhase c' hval _) (fun _ _ ↦
        VerifierProgram.Costs.seq (costs_keccakPhase c' hval layout _ _) (fun _ _ ↦
          VerifierProgram.Costs.seq (costs_verifyStackedOpeningWith _ _ _ _)
            (fun _ _ ↦ trivial) (by omega))
          (by omega))
        (by omega))
      (by omega))
    (by omega)

/-- The seeding for `verifyCircuitWithIv`: no hash step, just `seedInput iv pi`. -/
def circuitIvSeed (iv pi : Digest256) : Seed where
  hs := []
  fin _ := seedInput iv pi

theorem seedRun_circuitIvSeed {m : Type → Type} [Monad m] [LawfulMonad m]
    (H : Bytes → m Digest256) (F : KeccakState → m KeccakState) (iv pi : Digest256) :
    (circuitIvSeed iv pi).run H F = F (seedInput iv pi) := by
  simp [Seed.run, Seed.hsRun, circuitIvSeed]

theorem verifierComp_circuitIv (c' : Verifier.Circuit) (iv pi : Digest256) (proof : Proof) :
    verifierComp (circuitIvSeed iv pi) (Verifier.circuitVerifierProgram c' pi) proof =
      verifyCircuitWithIvHash callKeccak256 callKeccakF1600 c' iv pi proof := by
  simp only [verifierComp, Rom.verify, verifyCircuitWithIvHash, seedRun_circuitIvSeed]

/-- `verifyCircuitWithIvHash` makes at most `circuitQueryBound c'` oracle queries on every proof. -/
theorem isTotalQueryBound_circuitIv (c' : Verifier.Circuit) (iv pi : Digest256) (proof : Proof) :
    IsTotalQueryBound (verifyCircuitWithIvHash callKeccak256 callKeccakF1600 c' iv pi proof)
      (circuitQueryBound c') := by
  rw [← verifierComp_circuitIv]
  exact isTotalQueryBound_verifierComp (costLE_circuitVerifierProgram c' pi)
    (circuitIvSeed iv pi) proof

section Widths

attribute [local irreducible] WidthsLE Moves

private theorem widthsLE_commitPhase (layout : Verifier.CircuitLayout) :
    WidthsLE maxWidth (Verifier.commitPhase layout) := by
  unfold Verifier.commitPhase
  refine WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (G := fun _ ↦ False) Moves.readE)
    fun _ ↦ WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (G := fun _ ↦ False)
      (Moves.require _)) fun _ ↦
    WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (G := fun _ ↦ False)
      (Moves.require _)) fun _ ↦
    WidthsLE.seq (widthsLE_commitStack _ _) fun _ ↦
    WidthsLE.seq (widthsLE_readOod _) fun _ ↦
    WidthsLE.of_moves (g := fun _ ↦ True) (G := fun _ ↦ False) (Moves.pure (Q := fun _ ↦ True) trivial)

private theorem widthsLE_tablePhase (c' : Verifier.Circuit) (bus : Verifier.BusResult) :
    WidthsLE maxWidth (Verifier.tablePhase c' bus) := by
  refine WidthsLE.of_moves (g := fun _ ↦ True) (Q := fun _ ↦ True) (G := fun _ ↦ False) ?_
  rw [tablePhase_eq]
  exact Moves.bind (Moves.grindP fun _ ↦ trivial)
    (fun _ _ ↦ Moves.bind Moves.sampleE (fun _ _ ↦
      Moves.bind ((moves_sumcheck (by decide) _ _).mono (fun _ _ ↦ trivial) id
        (fun _ h ↦ h) (fun _ h ↦ h)) (fun _ _ ↦
        Moves.bind ((moves_readTables c'.tables).mono (fun _ _ ↦ trivial) id
          (fun _ h ↦ h) (fun _ h ↦ h)) (fun _ _ ↦
          Moves.bind (Moves.require _) (fun _ _ ↦
            Moves.bind (Moves.require _) (fun _ _ ↦ Moves.ret trivial)
              fun _ _ (h : False) ↦ h.elim)
            fun _ _ (h : False) ↦ h.elim)
          fun _ _ (h : False) ↦ h.elim)
        fun _ _ (h : False) ↦ h.elim)
      fun _ _ (h : False) ↦ h.elim)
    fun _ _ _ ↦ Moves.startsSample_sampleChallenge _

private theorem widthsLE_keccakPhase (c' : Verifier.Circuit) (layout : Verifier.CircuitLayout)
    (point : List E) (evals : List (List E)) :
    WidthsLE maxWidth (Verifier.keccakPhase c' layout point evals) := by
  unfold Verifier.keccakPhase
  refine WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (Q := fun _ ↦ True) (G := fun _ ↦ False)
    ((moves_verifyKeccak _ _ _).mono (fun _ _ ↦ trivial) id (fun _ h ↦ h) (fun _ h ↦ h))) fun _ ↦
    WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (Q := fun _ ↦ True) (G := fun _ ↦ False)
      ((moves_ringSwitchWith (g := fun _ ↦ True) (fun _ ↦ trivial) _ _).mono
        (fun _ _ ↦ trivial) id (fun _ h ↦ h) (fun _ h ↦ h))) fun _ ↦
    WidthsLE.of_moves (g := fun _ ↦ True) (G := fun _ ↦ False) (Moves.pure (Q := fun _ ↦ True) trivial)

private theorem widthsLE_verifyStackedOpeningWith (bits stackLog logInvRate : ℕ)
    (claims : List StackClaim) :
    WidthsLE maxWidth (Verifier.verifyStackedOpeningWith bits stackLog logInvRate claims) := by
  unfold Verifier.verifyStackedOpeningWith
  exact WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (G := fun _ ↦ False) (Moves.require _))
    fun _ ↦ WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (G := fun _ ↦ False) Moves.sampleE)
      fun _ ↦ widthsLE_verifyWhir _ _ _ _

/-- Every commitment in `Verifier.circuitVerifierProgram c' pi` has width at most `maxWidth`. -/
theorem widthsLE_circuitVerifierProgram (c' : Verifier.Circuit) (pi : Digest256) :
    WidthsLE maxWidth (Verifier.circuitVerifierProgram c' pi) := by
  unfold Verifier.circuitVerifierProgram
  refine WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (G := fun _ ↦ False)
    (Moves.require _)) fun _ ↦
    WidthsLE.liftOption_seq fun layout _ ↦
    WidthsLE.seq (widthsLE_commitPhase layout) fun _ ↦
    WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (Q := fun _ ↦ True) (G := fun _ ↦ False)
      ((moves_busPhase c' pi).mono (fun _ _ ↦ trivial) id (fun _ h ↦ h) (fun _ h ↦ h))) fun bus ↦
    WidthsLE.seq (widthsLE_tablePhase c' bus) fun _ ↦
    WidthsLE.seq (widthsLE_keccakPhase c' layout _ _) fun _ ↦
    WidthsLE.seq (widthsLE_verifyStackedOpeningWith _ _ _ _) fun _ ↦
    WidthsLE.of_moves (g := fun _ ↦ True) (G := fun _ ↦ False) (Moves.pure (Q := fun _ ↦ True) trivial)

end Widths

theorem allQ_circuitIv (c' : Verifier.Circuit) (iv pi : Digest256) (proof : Proof) :
    AllQueriesSatisfy (verifyCircuitWithIvHash callKeccak256 callKeccakF1600 c' iv pi proof)
      Short := by
  unfold verifyCircuitWithIvHash
  refine allQueriesSatisfy_bind (allQ_queryF _) fun seed ↦ ?_
  exact allQ_runProof _ seed proof (widthsLE_circuitVerifierProgram c' pi)

/-- `verifyCircuitWithIvHash` makes at most `circuitPermCalls c'` permutation calls. -/
theorem isWeightBound_circuitIv (c' : Verifier.Circuit) (iv pi : Digest256) (proof : Proof) :
    Common.QueryCostAtMost (verifyCircuitWithIvHash callKeccak256 callKeccakF1600 c' iv pi proof)
      hashBlocks (circuitPermCalls c') :=
  isWeightBound_of_isTotalQueryBound hashBlocks (2 ^ 30)
    (isTotalQueryBound_circuitIv c' iv pi proof)
    ((allQ_circuitIv c' iv pi proof).mono fun _ h ↦ hashBlocks_le_of_short h)

/-- `verifyCircuitWithIvHash` follows the duplex discipline. -/
theorem duplexVm_circuitIv (c' : Verifier.Circuit) (iv pi : Digest256) (proof : Proof) :
    DuplexVm (verifyCircuitWithIvHash callKeccak256 callKeccakF1600 c' iv pi proof) [] := by
  rw [duplexVm_iff_duplexP]
  unfold verifyCircuitWithIvHash
  exact (duplexP_queryF_bind _ _ _ _).mpr
    ⟨admissibleVm_seedInput [] iv pi, fun seed ↦
      duplexP_runProof (Verifier.circuitVerifierProgram c' pi) List.mem_cons_self proof⟩

/-! ## Cost and duplex discipline of `fiatShamirIvWithHash` -/

/-- Exact byte length of `putColumnWithHash H col pad`. -/
def putColumnLen : Verifier.Column → ℕ
  | .committed => 16
  | .structure s =>
    let regLen := match s.registered with
      | none => 8
      | some _ => 40
    let termsLen := 8 + (s.terms.map fun term ↦ 16 + term.factors.length * 16).sum
    8 + regLen + termsLen + 8
  | .keccakIn _ => 16
  | .keccakOut _ => 16

/-- Exact byte length of `putTableWithHash H t`. -/
def putTableLen (t : Verifier.Table) : ℕ :=
  (Verifier.putString t.name).length + 24 +
    ((t.columns.zip t.padding).map fun (c, _) ↦ putColumnLen c).sum +
    8 + (t.constraints.flatMap Verifier.putExpr).length +
    8 + (t.flushes.flatMap fun f ↦
      Verifier.putNat (if f.direction = .push then 1 else 0) ++
        wordBytes ((f.gate.map Nat.toUInt64).getD 0xFFFFFFFFFFFFFFFF) ++
        Verifier.putNat f.coords.length ++ f.coords.flatMap Verifier.putExpr).length

/-- Exact byte length of `ivPreimageWithHash H c'`. -/
def ivPreimageLen (c' : Verifier.Circuit) : ℕ :=
  Verifier.circuitTag.length + (Verifier.putString c'.name).length + 24 +
    (c'.tables.map putTableLen).sum

/-- Number of Keccak-256 queries made by `putColumnWithHash` (`1` for a registered structure column,
`0` otherwise). -/
def putColumnHashes : Verifier.Column → ℕ
  | .structure s => if s.registered.isSome then 1 else 0
  | _ => 0

/-- Permutation calls made by `putColumnWithHash`. -/
def putColumnPermCalls : Verifier.Column → ℕ
  | .structure s => match s.registered with
    | none => 0
    | some values => (values.flatMap wordBytes).length / 136 + 1
  | _ => 0

/-- Number of Keccak-256 queries made by `putTableWithHash`. -/
def putTableHashes (t : Verifier.Table) : ℕ :=
  ((t.columns.zip t.padding).map fun (c, _) ↦ putColumnHashes c).sum

/-- Permutation calls made by `putTableWithHash`. -/
def putTablePermCalls (t : Verifier.Table) : ℕ :=
  ((t.columns.zip t.padding).map fun (c, _) ↦ putColumnPermCalls c).sum

/-- Number of Keccak-256 queries made by `fiatShamirIvWithHash`. -/
def ivHashCount (c' : Verifier.Circuit) : ℕ :=
  (c'.tables.map putTableHashes).sum + 1

/-- Permutation calls made by `fiatShamirIvWithHash`. -/
def ivPermCalls (c' : Verifier.Circuit) : ℕ :=
  (c'.tables.map putTablePermCalls).sum + (ivPreimageLen c' / 136 + 1)

/-- Total query bound of `verifyCircuitWithHash`. -/
def circuitWithQueryBound (c' : Verifier.Circuit) : ℕ :=
  ivHashCount c' + circuitQueryBound c'

/-- Total permutation-call bound of `verifyCircuitWithHash`. -/
def circuitWithPermCalls (c' : Verifier.Circuit) : ℕ :=
  ivPermCalls c' + circuitPermCalls c'

private theorem wordBytes_length (w : UInt64) : (wordBytes w).length = 8 := by
  simp [wordBytes]

private theorem putNat_length (n : ℕ) : (Verifier.putNat n).length = 8 :=
  wordBytes_length _

private theorem flatMap_factors_length (fs : List (UInt64 × UInt64)) :
    (fs.flatMap fun (a, b) ↦ wordBytes a ++ wordBytes b).length = fs.length * 16 := by
  induction fs with
  | nil => rfl
  | cons p fs ih => simp [List.flatMap_cons, wordBytes_length, ih]; ring

private theorem flatMap_terms_length (ts : List Verifier.Separable) :
    (ts.flatMap fun term ↦
      wordBytes term.coeff ++ Verifier.putNat term.factors.length ++
        term.factors.flatMap fun (a, b) ↦ wordBytes a ++ wordBytes b).length =
      (ts.map fun term ↦ 16 + term.factors.length * 16).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.flatMap_cons, List.length_append, wordBytes_length, putNat_length,
      flatMap_factors_length, List.map_cons, List.sum_cons, ih]

private theorem isWeightBound_bind_support' {α β : Type}
    {X : OracleComp KeccakCalls α} {f : α → OracleComp KeccakCalls β} {n m : ℕ}
    (hX : Common.QueryCostAtMost X hashBlocks n)
    (hf : ∀ a ∈ support X, Common.QueryCostAtMost (f a) hashBlocks m) :
    Common.QueryCostAtMost (X >>= f) hashBlocks (n + m) := by
  induction X using OracleComp.inductionOn generalizing n with
  | pure a =>
    simp only [pure_bind]
    exact (hf a (by simp)).mono (by omega)
  | query_bind t k ih =>
    rw [Common.isWeightBound_query_bind_iff] at hX
    rw [bind_assoc, Common.isWeightBound_query_bind_iff]
    refine ⟨by omega, fun u ↦ ?_⟩
    have hsu : ∀ a ∈ support (k u), a ∈ support (liftM (KeccakCalls.query t) >>= k) := by
      intro a ha
      rw [mem_support_bind_iff]
      exact ⟨u, by simp, ha⟩
    have := ih u (hX.2 u) (fun a ha ↦ hf a (hsu a ha))
    exact this.mono (by omega)

/-- `putColumnWithHash` always returns bytes of exact length `putColumnLen col`. -/
private theorem putColumnWithHash_len (col : Verifier.Column) (pad : UInt64) :
    ∀ bs ∈ support (putColumnWithHash callKeccak256 col pad), bs.length = putColumnLen col := by
  cases col with
  | committed =>
    intro bs hbs
    simp only [putColumnWithHash, bind_pure_comp, map_pure, support_pure,
      Set.mem_singleton_iff] at hbs
    subst hbs; simp [putColumnLen, putNat_length, wordBytes_length]
  | keccakIn l =>
    intro bs hbs
    simp only [putColumnWithHash, bind_pure_comp, map_pure, support_pure,
      Set.mem_singleton_iff] at hbs
    subst hbs; simp [putColumnLen, putNat_length, wordBytes_length]
  | keccakOut l =>
    intro bs hbs
    simp only [putColumnWithHash, bind_pure_comp, map_pure, support_pure,
      Set.mem_singleton_iff] at hbs
    subst hbs; simp [putColumnLen, putNat_length, wordBytes_length]
  | «structure» s =>
    cases hs : s.registered with
    | none =>
      intro bs hbs
      simp only [putColumnWithHash, hs, pure_bind, support_pure, Set.mem_singleton_iff] at hbs
      subst hbs
      simp [putColumnLen, hs, putNat_length, wordBytes_length]
      omega
    | some vals =>
      intro bs hbs
      simp only [putColumnWithHash, hs, pure_bind, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff] at hbs
      obtain ⟨d, -, rfl⟩ := hbs
      simp [putColumnLen, hs, putNat_length, wordBytes_length, digestBytes_length]
      omega

private theorem mapM_support_len {α : Type} (f : α → OracleComp KeccakCalls Bytes) (len : α → ℕ)
    (hf : ∀ a, ∀ bs ∈ support (f a), bs.length = len a) :
    ∀ (l : List α), ∀ bss ∈ support (l.mapM f), bss.flatten.length = (l.map len).sum
  | [] => by intro bss h; simp at h; subst h; rfl
  | a :: l => by
    intro bss h
    rw [List.mapM_cons] at h
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
    obtain ⟨bs, hbs, rest, hrest, rfl⟩ := h
    simp only [List.flatten_cons, List.length_append, List.map_cons, List.sum_cons]
    rw [hf a bs hbs, mapM_support_len f len hf l rest hrest]

private theorem putTableWithHash_len (t : Verifier.Table) :
    ∀ bs ∈ support (putTableWithHash callKeccak256 t), bs.length = putTableLen t := by
  intro bs hbs
  simp only [putTableWithHash, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hbs
  obtain ⟨cols, hcols, rfl⟩ := hbs
  have hcl := mapM_support_len (fun p : Verifier.Column × UInt64 ↦ putColumnWithHash callKeccak256 p.1 p.2)
    (fun p ↦ putColumnLen p.1) (fun p ↦ putColumnWithHash_len p.1 p.2) (t.columns.zip t.padding) cols hcols
  simp only [putTableLen, List.length_append, putNat_length, hcl]

private theorem ivPreimageWithHash_len (c' : Verifier.Circuit) :
    ∀ bs ∈ support (ivPreimageWithHash callKeccak256 c'), bs.length = ivPreimageLen c' := by
  intro bs hbs
  simp only [ivPreimageWithHash, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hbs
  obtain ⟨tabs, htabs, rfl⟩ := hbs
  have htl := mapM_support_len (putTableWithHash callKeccak256) putTableLen putTableWithHash_len
    c'.tables tabs htabs
  simp only [ivPreimageLen, List.length_append, putNat_length, wordBytes_length, htl]

private theorem isTotalQueryBound_mapM {α β : Type} (f : α → OracleComp KeccakCalls β) (q : α → ℕ)
    (hf : ∀ a, IsTotalQueryBound (f a) (q a)) :
    ∀ l : List α, IsTotalQueryBound (l.mapM f) (l.map q).sum
  | [] => by simp [List.mapM_nil]; exact isTotalQueryBound_pure' _ _
  | a :: l => by
    rw [List.mapM_cons, List.map_cons, List.sum_cons]
    exact (isTotalQueryBound_bind (hf a) fun _ ↦
      isTotalQueryBound_bind (isTotalQueryBound_mapM f q hf l) fun _ ↦
        isTotalQueryBound_pure' _ 0).mono (by omega)

private theorem isWeightBound_mapM {α β : Type} (f : α → OracleComp KeccakCalls β) (q : α → ℕ)
    (hf : ∀ a, Common.QueryCostAtMost (f a) hashBlocks (q a)) :
    ∀ l : List α, Common.QueryCostAtMost (l.mapM f) hashBlocks (l.map q).sum
  | [] => by simp [List.mapM_nil]; trivial
  | a :: l => by
    rw [List.mapM_cons, List.map_cons, List.sum_cons]
    exact ((hf a).bind fun _ ↦ (isWeightBound_mapM f q hf l).bind fun _ ↦
      (by trivial : Common.QueryCostAtMost (pure _ : OracleComp KeccakCalls _) hashBlocks 0)).mono
      (by omega)

private theorem isTotalQueryBound_putColumnWithHash (col : Verifier.Column) (pad : UInt64) :
    IsTotalQueryBound (putColumnWithHash callKeccak256 col pad) (putColumnHashes col) := by
  cases col with
  | committed => exact isTotalQueryBound_pure' _ _
  | keccakIn l => exact isTotalQueryBound_pure' _ _
  | keccakOut l => exact isTotalQueryBound_pure' _ _
  | «structure» s =>
    cases hs : s.registered with
    | none => simp [putColumnWithHash, putColumnHashes, hs]; exact isTotalQueryBound_pure' _ _
    | some vals =>
      simp only [putColumnWithHash, putColumnHashes, hs, Option.isSome_some, ↓reduceIte,
        pure_bind]
      exact (isTotalQueryBound_queryH_bind (n := 0) _ fun _ ↦ isTotalQueryBound_pure' _ 0).mono
        (by omega)

private theorem isWeightBound_putColumnWithHash (col : Verifier.Column) (pad : UInt64) :
    Common.QueryCostAtMost (putColumnWithHash callKeccak256 col pad) hashBlocks
      (putColumnPermCalls col) := by
  cases col with
  | committed => simp [putColumnWithHash, putColumnPermCalls]; trivial
  | keccakIn l => simp [putColumnWithHash, putColumnPermCalls]; trivial
  | keccakOut l => simp [putColumnWithHash, putColumnPermCalls]; trivial
  | «structure» s =>
    cases hs : s.registered with
    | none => simp [putColumnWithHash, putColumnPermCalls, hs]; trivial
    | some vals =>
      simp only [putColumnWithHash, putColumnPermCalls, hs, pure_bind]
      exact ((Common.isWeightBound_query (spec := KeccakCalls) hashBlocks (.inl _)).bind fun _ ↦
        (by trivial : Common.QueryCostAtMost (pure _ : OracleComp KeccakCalls _) hashBlocks 0)).mono
        (by simp [hashBlocks])

/-- `fiatShamirIvWithHash` makes at most `ivHashCount c'` queries. -/
theorem isTotalQueryBound_fiatShamirIv (c' : Verifier.Circuit) :
    IsTotalQueryBound (fiatShamirIvWithHash callKeccak256 c') (ivHashCount c') := by
  unfold fiatShamirIvWithHash ivHashCount
  have hpre : IsTotalQueryBound (ivPreimageWithHash callKeccak256 c')
      (c'.tables.map putTableHashes).sum := by
    unfold ivPreimageWithHash
    refine (isTotalQueryBound_bind
      (isTotalQueryBound_mapM (putTableWithHash callKeccak256) putTableHashes (fun t ↦ ?_)
        c'.tables) fun _ ↦ isTotalQueryBound_pure' _ 0).mono (by omega)
    unfold putTableWithHash putTableHashes
    exact (isTotalQueryBound_bind
      (isTotalQueryBound_mapM
        (fun p : Verifier.Column × UInt64 ↦ putColumnWithHash callKeccak256 p.1 p.2)
        (fun p ↦ putColumnHashes p.1) (fun p ↦ isTotalQueryBound_putColumnWithHash p.1 p.2) _)
      fun _ ↦ isTotalQueryBound_pure' _ 0).mono (by
        have : (List.map (fun p : Verifier.Column × UInt64 ↦ putColumnHashes p.1) (t.columns.zip t.padding)) =
            List.map (fun (c, _) ↦ putColumnHashes c) (t.columns.zip t.padding) := rfl
        rw [this]; omega)
  exact isTotalQueryBound_bind hpre fun bs ↦ by
    simpa [callKeccak256] using
      (isTotalQueryBound_queryH_bind (n := 0) bs fun d ↦ isTotalQueryBound_pure' d 0)

/-- `fiatShamirIvWithHash` makes at most `ivPermCalls c'` permutation calls. -/
theorem isWeightBound_fiatShamirIv (c' : Verifier.Circuit) :
    Common.QueryCostAtMost (fiatShamirIvWithHash callKeccak256 c') hashBlocks (ivPermCalls c') := by
  unfold fiatShamirIvWithHash ivPermCalls
  have hpre : Common.QueryCostAtMost (ivPreimageWithHash callKeccak256 c') hashBlocks
      (c'.tables.map putTablePermCalls).sum := by
    unfold ivPreimageWithHash
    refine ((isWeightBound_mapM (putTableWithHash callKeccak256) putTablePermCalls (fun t ↦ ?_)
        c'.tables).bind fun _ ↦
      (by trivial : Common.QueryCostAtMost (pure _ : OracleComp KeccakCalls _) hashBlocks 0)).mono
      (by omega)
    unfold putTableWithHash putTablePermCalls
    exact ((isWeightBound_mapM
      (fun p : Verifier.Column × UInt64 ↦ putColumnWithHash callKeccak256 p.1 p.2)
      (fun p ↦ putColumnPermCalls p.1) (fun p ↦ isWeightBound_putColumnWithHash p.1 p.2) _).bind
      fun _ ↦ (by trivial : Common.QueryCostAtMost (pure _ : OracleComp KeccakCalls _) hashBlocks 0)).mono
      (by
        have : (List.map (fun p : Verifier.Column × UInt64 ↦ putColumnPermCalls p.1) (t.columns.zip t.padding)) =
            List.map (fun (c, _) ↦ putColumnPermCalls c) (t.columns.zip t.padding) := rfl
        rw [this]; omega)
  exact isWeightBound_bind_support' hpre fun bs hbs ↦ by
    have hlen := ivPreimageWithHash_len c' bs hbs
    exact (Common.isWeightBound_query (spec := KeccakCalls) hashBlocks (.inl bs)).mono
      (by simp [hashBlocks, hlen])

theorem hOnly_fiatShamirIv (c' : Verifier.Circuit) :
    HOnly (fiatShamirIvWithHash callKeccak256 c') := by
  unfold fiatShamirIvWithHash ivPreimageWithHash
  refine ((hOnly_mapM _ (fun t ↦ ?_) c'.tables).bind fun _ ↦ hOnly_pure _).bind fun _ ↦
    hOnly_queryH _
  unfold putTableWithHash
  refine (hOnly_mapM _ (fun ⟨col, pad⟩ ↦ ?_) _).bind fun _ ↦ hOnly_pure _
  cases col with
  | committed => exact hOnly_pure _
  | keccakIn _ => exact hOnly_pure _
  | keccakOut _ => exact hOnly_pure _
  | «structure» s =>
    cases hs : s.registered with
    | none => simp [putColumnWithHash, hs]; exact hOnly_pure _
    | some vals =>
      simp only [putColumnWithHash, hs, pure_bind]
      exact (hOnly_queryH _).bind fun _ ↦ hOnly_pure _

theorem isTotalQueryBound_circuitWith (c' : Verifier.Circuit) (pi : Digest256) (proof : Proof) :
    IsTotalQueryBound (verifyCircuitWithHash callKeccak256 callKeccakF1600 c' pi proof)
      (circuitWithQueryBound c') :=
  isTotalQueryBound_bind (isTotalQueryBound_fiatShamirIv c') fun iv ↦
    isTotalQueryBound_circuitIv c' iv pi proof

theorem isWeightBound_circuitWith (c' : Verifier.Circuit) (pi : Digest256) (proof : Proof) :
    Common.QueryCostAtMost (verifyCircuitWithHash callKeccak256 callKeccakF1600 c' pi proof)
      hashBlocks (circuitWithPermCalls c') :=
  (isWeightBound_fiatShamirIv c').bind fun iv ↦ isWeightBound_circuitIv c' iv pi proof

theorem duplexVm_circuitWith (c' : Verifier.Circuit) (pi : Digest256) (proof : Proof) :
    DuplexVm (verifyCircuitWithHash callKeccak256 callKeccakF1600 c' pi proof) [] := by
  rw [duplexVm_iff_duplexP]
  unfold verifyCircuitWithHash
  refine ((hOnly_fiatShamirIv c').duplexP []).bind fun iv h' hh ↦ ?_
  subst hh
  exact (duplexVm_iff_duplexP _ _).mp (duplexVm_circuitIv c' iv pi proof)

end CostProofs

/-! ## Straight-line extractor -/

/-- The stack commitment's Merkle root read directly from the proof stream (`stream[1..2]`). -/
def proofRoot (proof : Proof) : Digest256 :=
  digestFromHalves (proof.stream.getD 1 0, proof.stream.getD 2 0)

open Classical in
/-- **The straight-line extractor in the random-oracle model**: reads the rate from
`proof.stream[0]` and the stack root from `(proof.stream[1], proof.stream[2])`, extracts the
committed word from the hash answers `H`, and returns a witness `w` from a good candidate if one
exists. -/
noncomputable def circuitExtractorRom (c : LeanCircuit.Ir.Circuit) (pi : Digest256)
    (H : Bytes → Option Digest256) (proof : Proof) : Option Witness :=
  let c' := Verifier.Circuit.ofIr c
  match Verifier.CircuitLayout.new c', proof.stream[0]? with
  | some layout, some rate =>
    let ρ := kToNat (rate.limb 0)
    match Whir.ladder layout.stackLog ρ with
    | some (level :: _) =>
      let shape := levelShape layout.stackLog level (2 ^ level.fold)
      let W := extract H (proofRoot proof) shape.1 shape.2
      if hq : ∃ q ∈ Candidates layout.stackLog ρ (thr0Of layout.stackLog ρ) W,
          CircuitStackGood c' pi layout q then
        some (witnessOfStack c layout hq.choose)
      else none
    | _ => none
  | _, _ => none

/-- **The straight-line extractor on a permutation transcript**: runs `circuitExtractorRom` on
the Keccak-256 evaluations of the adversary's permutation transcript `T`. -/
noncomputable def circuitExtractorWithHash (c : LeanCircuit.Ir.Circuit) (pi : Digest256)
    (T : PermutationTranscript) (proof : Proof) : Option Witness :=
  circuitExtractorRom c pi (lookupEvaluation (keccakEvaluationsOfTranscript T)) proof

/-- **The straight-line extractor in the random-permutation model**, dropping coins from the
adversary's oracle query log. -/
noncomputable def circuitExtractor (c : LeanCircuit.Ir.Circuit) (pi : Digest256)
    (T : Common.OracleQueryLog) (proof : Proof) : Option Witness :=
  circuitExtractorWithHash c pi (LeanVM.permutationQueries T) proof

/-- Helper: unfolding `xrun` on `circuitVerifierProgram` exposes the rate scalar, the stack
commitment event with `extract H (proofRoot proof) shape.1 shape.2`, and the remaining history. -/
theorem circuitVerify_prefix {c' : Verifier.Circuit} {iv pi : Digest256} {proof : Proof}
    {H : Bytes → Option Digest256} {F : KeccakState → Option KeccakState}
    (hv : Rom.verify H F (circuitIvSeed iv pi) (Verifier.circuitVerifierProgram c' pi) proof =
      some true) :
    ∃ (layout : Verifier.CircuitLayout) (rate : E) (level : Whir.Level) (rest : List Whir.Level)
      (tail : List Ev),
      c'.validate = true ∧
      Verifier.CircuitLayout.new c' = some layout ∧
      proof.stream[0]? = some rate ∧
      rate.limb 1 = 0 ∧
      1 ≤ kToNat (rate.limb 0) ∧ kToNat (rate.limb 0) ≤ 4 ∧
      Whir.ladder layout.stackLog (kToNat (rate.limb 0)) = some (level :: rest) ∧
      extractedHistory H F (circuitIvSeed iv pi) (Verifier.circuitVerifierProgram c' pi) proof =
        [Ev.read rate,
          Ev.commit (levelShape layout.stackLog level (2 ^ level.fold)).1
            (levelShape layout.stackLog level (2 ^ level.fold)).2
            (extract H (proofRoot proof)
              (levelShape layout.stackLog level (2 ^ level.fold)).1
              (levelShape layout.stackLog level (2 ^ level.fold)).2)] ++ tail := by
  obtain ⟨seed, s', hseed, hx⟩ := xrun_of_verify hv
  set hist := extractedHistory H F (circuitIvSeed iv pi) (Verifier.circuitVerifierProgram c' pi)
    proof with hhist
  -- Peel `circuitVerifierProgram` via `xrun_bind`
  have hx' : xrun H F (Verifier.circuitVerifierProgram c' pi)
      ⟨⟨seed, [], none⟩, proof.stream, proof.openings, []⟩ [] = some (true, s', hist) := hx
  unfold Verifier.circuitVerifierProgram Verifier.commitPhase at hx'
  simp only [VerifierProgram.bind_eq, VerifierProgram.bind_assoc] at hx'
  -- Step 1: require c'.validate
  rw [xrun_bind] at hx'
  by_cases hval : c'.validate = true
  swap
  · simp [VerifierProgram.require, hval, xrun] at hx'
  simp only [VerifierProgram.require, hval, ↓reduceIte, xrun, Option.bind_some] at hx'
  -- Step 2: liftOption (CircuitLayout.new c')
  rw [xrun_bind] at hx'
  cases hlay : Verifier.CircuitLayout.new c' with
  | none => simp [Verifier.liftOption, hlay, xrun] at hx'
  | some layout =>
    simp only [Verifier.liftOption, hlay, xrun, Option.bind_some] at hx'
    -- Step 3: readScalar
    rw [xrun_bind] at hx'
    cases hst : proof.stream with
    | nil => simp [VerifierProgram.readScalar, xrun, hst] at hx'
    | cons rate xs =>
      simp only [VerifierProgram.readScalar, xrun, hst, Option.bind_eq_some_iff] at hx'
      obtain ⟨⟨_, s1, h1⟩, ⟨sp0, hsp0, hs1⟩, hx'⟩ := hx'
      simp only [Option.some.injEq, Prod.mk.injEq] at hs1
      obtain ⟨rfl, rfl, rfl⟩ := hs1
      -- Step 4: require rate.limb 1 = 0
      rw [xrun_bind] at hx'
      by_cases hlimb : rate.limb 1 = 0
      swap
      · simp [hlimb, xrun] at hx'
      simp only [hlimb, ↓reduceIte, xrun, Option.bind_some] at hx'
      -- Step 5: require 1 ≤ ρ ∧ ρ ≤ 4
      rw [xrun_bind] at hx'
      set ρ := kToNat (rate.limb 0)
      by_cases hρ : 1 ≤ ρ ∧ ρ ≤ 4
      swap
      · simp [hρ, xrun] at hx'
      simp only [hρ.1, hρ.2, and_self, ↓reduceIte, xrun, Option.bind_some] at hx'
      -- Step 6: commitStack
      rw [xrun_bind] at hx'
      rw [commitStack_eq] at hx'
      simp only [VerifierProgram.bind_eq] at hx'
      rw [xrun_bind] at hx'
      cases hsh : commitShapeOf layout.stackLog ρ with
      | none => simp [Verifier.liftOption, hsh, xrun] at hx'
      | some sh =>
        obtain ⟨level, rest, hlad, rfl⟩ := commitShapeOf_spec hsh
        simp only [Verifier.liftOption, hsh, xrun, Option.bind_some] at hx'
        cases hxs : xs with
        | nil => simp [VerifierProgram.readCommitment, xrun, hxs] at hx'
        | cons x0 xs1 =>
          cases hxs1 : xs1 with
          | nil => simp [VerifierProgram.readCommitment, xrun, hxs, hxs1] at hx'
          | cons x1 xs2 =>
            cases hg0 : sp0.ground with
            | some _ => simp [VerifierProgram.readCommitment, xrun, hxs, hxs1, hg0] at hx'
            | none =>
              simp only [VerifierProgram.readCommitment, xrun, hxs, hxs1, hg0,
                Option.bind_eq_some_iff] at hx'
              obtain ⟨⟨_, s2, h2⟩, ⟨sp1, _, sp2, _, hs2⟩, hx'⟩ := hx'
              simp only [Option.some.injEq, Prod.mk.injEq] at hs2
              obtain ⟨-, hs2_eq, rfl⟩ := hs2
              have hroot : digestFromHalves (x0, x1) = proofRoot proof := by
                simp [proofRoot, hst, hxs, hxs1]
              rw [hroot] at hx'
              -- Remaining program appends to `[Ev.read rate, Ev.commit ...]`
              dsimp only at hx'
              simp only [List.nil_append, List.cons_append] at hx'
              rw [show [Ev.read rate, Ev.commit (levelShape layout.stackLog level (2 ^ level.fold)).1
                    (levelShape layout.stackLog level (2 ^ level.fold)).2
                    (extract H (proofRoot proof)
                      (levelShape layout.stackLog level (2 ^ level.fold)).1
                      (levelShape layout.stackLog level (2 ^ level.fold)).2)] =
                  [Ev.read rate, Ev.commit (levelShape layout.stackLog level (2 ^ level.fold)).1
                    (levelShape layout.stackLog level (2 ^ level.fold)).2
                    (extract H (proofRoot proof)
                      (levelShape layout.stackLog level (2 ^ level.fold)).1
                      (levelShape layout.stackLog level (2 ^ level.fold)).2)] ++ [] from rfl,
                xrun_append_hist] at hx'
              obtain ⟨rtail, -, hhist_eq⟩ := Option.map_eq_some_iff.mp hx'
              simp only [Prod.mk.injEq] at hhist_eq
              refine ⟨layout, rate, level, rest, rtail.2.2, hval, rfl, by simp, hlimb, hρ.1, hρ.2,
                hlad, hhist_eq.2.2.symm⟩

/-- **Every accepted proof of `circuitVerifierProgram` is doomed right after `commitStack`.** -/
theorem doomedRun_of_circuitVerify {c' : Verifier.Circuit} {iv pi : Digest256} {proof : Proof}
    {c : KeccakCalls.QueryCache}
    (hv : Rom.verify (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s))
      (circuitIvSeed iv pi) (Verifier.circuitVerifierProgram c' pi) proof = some true) :
    DoomedRun (circuitCert c' pi) (circuitIvSeed iv pi) proof c := by
  set hist := extractedHistory (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s))
    (circuitIvSeed iv pi) (Verifier.circuitVerifierProgram c' pi) proof with hhist
  obtain ⟨hafter, hws⟩ := after_extractedHistory (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s)) hv
  rw [← hhist] at hafter hws
  obtain ⟨layout, rate, level, rest, tail, hval, hlay, -, hlimb, hρ1, hρ2, hlad, heq⟩ :=
    circuitVerify_prefix hv
  rw [← hhist] at heq
  set ρ := kToNat (rate.limb 0)
  set sh := levelShape layout.stackLog level (2 ^ level.fold)
  set W := extract (fun x ↦ c (.inl x)) (proofRoot proof) sh.1 sh.2
  set e := Ev.commit sh.1 sh.2 W
  have hcl := circuitLayout_valid hval hlay
  have hadm : Whir.Admissible layout.stackLog ρ := ⟨hcl.2.2.2.1, hcl.2.2.2.2.1, hρ1, hρ2⟩
  have hce : (commitStack layout.stackLog ρ).after [e] = some (.ret ()) := by
    rw [commitStack_eq]
    have hsh : commitShapeOf layout.stackLog ρ = some sh := by
      simp [commitShapeOf, hlad, sh]
    simp [Verifier.liftOption, hsh, VerifierProgram.readCommitment, VerifierProgram.after, e]
  have hwell : ∀ ht w W', e = Ev.commit ht w W' → WellShaped w W' := by
    intro ht w W' hw
    refine hws ht w W' ?_
    rw [heq, ← hw]
    simp
  have hcomm : commits [Ev.read rate, e] = commits [e] := by simp [commits]
  have hshape : ShapeOK₀ layout.stackLog ρ (commits [Ev.read rate, e]) := by
    rw [hcomm]
    exact openingIface.shape_commitStack hadm hwell hce
  have hdoom : CircuitRootDoom layout ρ (commits [Ev.read rate, e]) :=
    ⟨hshape, openingIface.word₀ (commits [Ev.read rate, e]), openingIface.shape_word hshape⟩
  refine ⟨[Ev.read rate, e], ⟨tail, heq.symm⟩, ?_, ?_⟩
  · exact boundary_append_commit [Ev.read rate] sh.1 sh.2 W
  · exact circuitSpec_D_commit c' pi hval hlay hlimb ⟨hρ1, hρ2⟩ hce hdoom

/-- **A good accepting run yields a satisfying witness via `circuitExtractorRom`**, provided
`H_adv` extracts the same word at `proofRoot proof` as `H`. -/
theorem circuitGoodRun_extract {c : LeanCircuit.Ir.Circuit} {iv pi : Digest256} {proof : Proof}
    {H H_adv : Bytes → Option Digest256} {F : KeccakState → Option KeccakState}
    (hv : Rom.verify H F (circuitIvSeed iv pi)
      (Verifier.circuitVerifierProgram (Verifier.Circuit.ofIr c) pi) proof = some true)
    (hG : CircuitGoodRun (Verifier.Circuit.ofIr c) pi
      (extractedHistory H F (circuitIvSeed iv pi)
        (Verifier.circuitVerifierProgram (Verifier.Circuit.ofIr c) pi) proof))
    (hW : ∀ ht w, extract H_adv (proofRoot proof) ht w = extract H (proofRoot proof) ht w) :
    ∃ w : Witness, circuitExtractorRom c pi H_adv proof = some w ∧ Satisfied c pi w := by
  set c' := Verifier.Circuit.ofIr c
  set hist := extractedHistory H F (circuitIvSeed iv pi)
    (Verifier.circuitVerifierProgram c' pi) proof with hhist
  obtain ⟨hafter, -⟩ := after_extractedHistory H F hv
  rw [← hhist] at hafter
  obtain ⟨layout, rate, level, rest, tail, hval, hlay, hrate0, -, hρ1, hρ2, hlad, heq⟩ :=
    circuitVerify_prefix hv
  rw [← hhist] at heq
  -- Extract `(true, (layout', ρ', tr))` from `circuitProgramG`
  rw [← circuitProgramG_eq] at hafter
  obtain ⟨r, m, m', hhist_m, hg, hret⟩ := after_bind_ret hafter
  obtain ⟨rfl, hr1⟩ := after_ret_eq hret
  rw [List.append_nil] at hhist_m
  rw [hhist_m] at hG heq
  obtain ⟨-, hlay', hadm', htr⟩ := hG r.2 (by
    have hrt : r = (true, r.2) := Prod.ext hr1 rfl
    rwa [← hrt])
  have hlay_eq : r.2.1 = layout := Option.some.inj (hlay'.symm.trans hlay)
  -- Determine `r.2.2.1 = kToNat (rate.limb 0)` from `heq`
  have hρ_eq : r.2.2.1 = kToNat (rate.limb 0) := by
    have hg' := hg
    unfold circuitProgramG at hg'
    rw [heq] at hg'
    have hreq1 : VerifierProgram.require c'.validate = .ret () := by simp [VerifierProgram.require, hval]
    have hlo : Verifier.liftOption (Verifier.CircuitLayout.new c') = .ret layout := by
      simp [Verifier.liftOption, hlay]
    rw [hreq1, VerifierProgram.ret_bind, hlo, VerifierProgram.ret_bind] at hg'
    have hread : VerifierProgram.readScalar.after [Ev.read rate] = some (.ret rate) := rfl
    rw [show [Ev.read rate, _] ++ tail = [Ev.read rate] ++ (_ :: tail) from rfl,
      VerifierProgram.after_bind_append _ hread] at hg'
    obtain ⟨_, _, _, _, -, hg2⟩ := after_bind_ret hg'
    obtain ⟨_, _, _, _, -, hg3⟩ := after_bind_ret hg2
    obtain ⟨tr', _, _, _, -, hret'⟩ := after_bind_ret hg3
    obtain ⟨-, hreq_val⟩ := after_ret_eq hret'
    exact (congrArg (fun p : Bool × (Verifier.CircuitLayout × ℕ × WhirTrace) ↦ p.2.2.1)
      hreq_val).symm
  -- Transport `r` before applying `traceGood_cands`
  rcases r with ⟨b, ⟨lay', ρ', tr'⟩⟩
  simp only at hlay_eq hρ_eq
  subst lay' ρ'
  -- Apply `traceGood_cands` to obtain a good candidate of `firstWordC (commits m)`
  obtain ⟨W₀, hW₀, q, hq_cand, hnb⟩ := openingIface.traceGood_cands hadm' _ tr' _ htr
  have hgood : CircuitStackGood c' pi layout q := not_not.mp hnb
  -- `W₀` is `extract H (proofRoot proof) shape.1 shape.2`
  have hfw : firstWordC (commits m) = some (extract H (proofRoot proof)
      (levelShape layout.stackLog level (2 ^ level.fold)).1
      (levelShape layout.stackLog level (2 ^ level.fold)).2) := by
    rw [heq]; simp [firstWordC, commits]
  rw [hfw, Option.some.injEq] at hW₀
  subst hW₀
  have hex : ∃ q ∈ Candidates layout.stackLog (kToNat (rate.limb 0))
      (thr0Of layout.stackLog (kToNat (rate.limb 0)))
      (extract H_adv (proofRoot proof)
        (levelShape layout.stackLog level (2 ^ level.fold)).1
        (levelShape layout.stackLog level (2 ^ level.fold)).2),
      CircuitStackGood c' pi layout q := by
    rw [hW]
    exact ⟨q, hq_cand, hgood⟩
  refine ⟨witnessOfStack c layout hex.choose, ?_, ?_⟩
  · simp only [circuitExtractorRom, show Verifier.Circuit.ofIr c = c' from rfl, hlay, hrate0, hlad,
      hex, ↓reduceDIte]
  · exact satisfied_of_stackGood hval hlay hex.choose_spec.2

/-! ## Statement family, doom certificate, and ROM soundness -/

/-- Scope hypothesis on a circuit for soundness: at most `2^66` constraints (so the `xi` grind
fits in 64 bits) and stacked claim count within `maxBatchedClaims` (so the ring-switch / batching
grind fits in 64 bits). -/
def CircuitInScope (c' : Verifier.Circuit) : Prop :=
  nConstraints c' ≤ 2 ^ 66 ∧
    ∀ layout, Verifier.CircuitLayout.new c' = some layout →
      Verifier.stackedClaims layout ≤ Verifier.maxBatchedClaims

theorem CircuitInScope.batchGrind_le_64 {c' : Verifier.Circuit} (h : CircuitInScope c')
    {layout : Verifier.CircuitLayout} (hlay : Verifier.CircuitLayout.new c' = some layout) :
    Verifier.batchGrindingBitsFor (Verifier.stackedClaims layout) ≤ 64 :=
  (batchGrindingBitsFor_le_of_le_maxBatched (h.2 layout hlay)).trans (by norm_num)

/-- An `(iv, publicInput)` statement for `verifyCircuitWithIv`. -/
abbrev CircuitIvStmt : Type := Digest256 × Digest256

/-- The 4 lanes of a digest as `K` words. -/
def digestKWords (d : Digest256) : List K :=
  (List.ofFn fun i : Fin 4 ↦ K.ofBits d[i].toNat)

private theorem digestKWords_length (d : Digest256) : (digestKWords d).length = 4 := by
  simp [digestKWords]

private theorem digestOfKWords (d : Digest256) :
    #v[(kNat ((digestKWords d).getD 0 0)).toUInt64,
       (kNat ((digestKWords d).getD 1 0)).toUInt64,
       (kNat ((digestKWords d).getD 2 0)).toUInt64,
       (kNat ((digestKWords d).getD 3 0)).toUInt64] = d := by
  ext i hi
  interval_cases i <;>
    simp [digestKWords, kNat_ofBits (UInt64.toNat_lt_size _)]

private theorem digestKWords_injective : Function.Injective digestKWords := by
  intro a b h
  rw [← digestOfKWords a, ← digestOfKWords b, h]

/-- The 8 scalars indexing `(iv, pi)`. -/
def ivPiScalars (x : CircuitIvStmt) : List E :=
  (digestKWords x.1).map wordE ++ (digestKWords x.2).map wordE

/-- The constant-length (`8`) read history indexing `(iv, pi)`. -/
def ivPiHistory (x : CircuitIvStmt) : List Ev :=
  (ivPiScalars x).map Ev.read

/-- The combined verifier program for all `(iv, pi)` statements of a fixed circuit `c'`. -/
def anyCircuitProgram (c' : Verifier.Circuit) : VerifierProgram Bool :=
  readWords 4 fun _ ↦ readWords 4 fun ls ↦
    Verifier.circuitVerifierProgram c'
      #v[(kNat (ls.getD 0 0)).toUInt64, (kNat (ls.getD 1 0)).toUInt64,
         (kNat (ls.getD 2 0)).toUInt64, (kNat (ls.getD 3 0)).toUInt64]

theorem after_ivPiHistory (c' : Verifier.Circuit) (x : CircuitIvStmt) :
    (anyCircuitProgram c').after (ivPiHistory x) =
      some (Verifier.circuitVerifierProgram c' x.2) := by
  simp only [ivPiHistory, ivPiScalars, List.map_append, anyCircuitProgram]
  rw [after_readWords' _ _ (digestKWords_length x.1)]
  rw [← List.append_nil ((digestKWords x.2).map wordE |>.map Ev.read),
    after_readWords' _ _ (digestKWords_length x.2)]
  rw [digestOfKWords]
  cases Verifier.circuitVerifierProgram c' x.2 <;> rfl

theorem nodeAt_ivPiHistory (c' : Verifier.Circuit) (x : CircuitIvStmt) :
    nodeAt (anyCircuitProgram c') (ivPiHistory x) = Verifier.circuitVerifierProgram c' x.2 := by
  simp [nodeAt, after_ivPiHistory]

theorem commits_ivPiHistory (x : CircuitIvStmt) : commits (ivPiHistory x) = [] :=
  commits_map_read _

theorem length_ivPiHistory (x : CircuitIvStmt) : (ivPiHistory x).length = 8 := by
  simp [ivPiHistory, ivPiScalars, digestKWords_length]

theorem rootOk_ivPiHistory (c' : Verifier.Circuit) (x : CircuitIvStmt) :
    RootOk (anyCircuitProgram c') (ivPiHistory x) := by
  have ha := after_ivPiHistory c' x
  exact ⟨reachable_of_after_reads _ ha,
    boundary_map_read (by simp [ivPiScalars, digestKWords]),
    grindBits_map_read _, commits_map_read _, by simp [ha]⟩

theorem ivPi_eq_of_prefix {x x' : CircuitIvStmt} {h : List Ev}
    (hx : ivPiHistory x <+: h) (hx' : ivPiHistory x' <+: h) : x = x' := by
  have heq : ivPiHistory x = ivPiHistory x' := by
    rcases List.prefix_or_prefix_of_prefix hx hx' with hp | hp
    · exact hp.eq_of_length (by rw [length_ivPiHistory, length_ivPiHistory])
    · exact (hp.eq_of_length (by rw [length_ivPiHistory, length_ivPiHistory])).symm
  have hs : ivPiScalars x = ivPiScalars x' :=
    List.map_injective_iff.mpr (fun _ _ h ↦ Ev.read.inj h) heq
  obtain ⟨h1, h2⟩ := List.append_inj hs (by simp [digestKWords_length])
  exact Prod.ext
    (digestKWords_injective (List.map_injective_iff.mpr wordE_injective h1))
    (digestKWords_injective (List.map_injective_iff.mpr wordE_injective h2))

/-- The seedings for all `(iv, pi)` statements: zero hash steps, `seedInput iv pi` directly. -/
def circuitIvSeeds : Seeds CircuitIvStmt where
  seed x := circuitIvSeed x.1 x.2
  root := ivPiHistory
  offs := []
  refs _ ds hds i hi := by
    have h0 : ds.length = 0 := hds
    omega
  cap0 x _ := capOf_seedInput x.1 x.2
  inj _ _ x x' _ _ _ _ he := by
    have hiv : x.1 = x'.1 := by
      have := congrArg laneDigest he
      simpa [circuitIvSeed, laneDigest_seedInput] using this
    have hpi : x.2 = x'.2 := by
      have := congrArg pdOf he
      simpa [circuitIvSeed, pdOf_seedInput] using this
    exact Prod.ext hiv hpi

/-- Combined doom predicate over all `(iv, pi)` statements for `c'`. -/
def anyCircuitD (c' : Verifier.Circuit) (h : List Ev) : Prop :=
  ∃ x, ivPiHistory x <+: h ∧ (circuitCert c' x.2).D (h.drop (ivPiHistory x).length)

open Classical in
noncomputable def anyCircuitε (c' : Verifier.Circuit) (h : List Ev) : ℝ≥0∞ :=
  if hx : ∃ x, ivPiHistory x <+: h then
    (circuitCert c' hx.choose.2).ε (h.drop (ivPiHistory hx.choose).length)
  else 0

theorem anyCircuitD_iff (c' : Verifier.Circuit) (x : CircuitIvStmt) (h' : List Ev) :
    anyCircuitD c' (ivPiHistory x ++ h') ↔ (circuitCert c' x.2).D h' := by
  constructor
  · rintro ⟨x', hx', hD⟩
    obtain rfl := ivPi_eq_of_prefix hx' (List.prefix_append _ _)
    simpa using hD
  · intro hD
    exact ⟨x, List.prefix_append _ _, by simpa using hD⟩

theorem anyCircuitε_eq (c' : Verifier.Circuit) (x : CircuitIvStmt) (h' : List Ev) :
    anyCircuitε c' (ivPiHistory x ++ h') = (circuitCert c' x.2).ε h' := by
  unfold anyCircuitε
  split
  · rename_i hx
    rw [ivPi_eq_of_prefix hx.choose_spec (List.prefix_append _ _)]
    simp
  · rename_i hx
    exact absurd ⟨x, List.prefix_append _ _⟩ hx

theorem anyCircuitD_split (c' : Verifier.Circuit) {h : List Ev} (hD : anyCircuitD c' h) :
    ∃ x h', h = ivPiHistory x ++ h' ∧ (circuitCert c' x.2).D h' := by
  obtain ⟨x, ⟨h', rfl⟩, hD⟩ := hD
  exact ⟨x, h', rfl, by simpa using hD⟩

def anyCircuitG (c' : Verifier.Circuit) (h : List Ev) : Prop :=
  ∃ x h', h = ivPiHistory x ++ h' ∧ CircuitGoodRun c' x.2 h'

/-- Combined doom certificate over all `(iv, pi)` statements of `c'`. -/
noncomputable def anyCircuitCert (c' : Verifier.Circuit) :
    CertG (anyCircuitProgram c') (anyCircuitG c') where
  D := anyCircuitD c'
  ε := anyCircuitε c'
  read := by
    intro h k e hr ha hD
    obtain ⟨x, h', rfl, hDx⟩ := anyCircuitD_split c' hD
    have hax := after_ivPiHistory c' x
    rw [List.append_assoc, anyCircuitD_iff]
    exact (circuitCert c' x.2).read e
      (reachable_drop hax (commits_ivPiHistory x) hr h' rfl) (by rwa [after_drop hax] at ha) hDx
  grind := by
    intro h b k hr ha hD
    obtain ⟨x, h', rfl, hDx⟩ := anyCircuitD_split c' hD
    have hax := after_ivPiHistory c' x
    rw [List.append_assoc, anyCircuitD_iff]
    exact (circuitCert c' x.2).grind
      (reachable_drop hax (commits_ivPiHistory x) hr h' rfl) (by rwa [after_drop hax] at ha) hDx
  commit := by
    intro h ht w k word hr ha hw hD
    obtain ⟨x, h', rfl, hDx⟩ := anyCircuitD_split c' hD
    have hax := after_ivPiHistory c' x
    rw [List.append_assoc, anyCircuitD_iff]
    exact (circuitCert c' x.2).commit word
      (reachable_drop hax (commits_ivPiHistory x) hr h' rfl) (by rwa [after_drop hax] at ha) hw hDx
  group := by
    intro h p hr hb ha hp hD
    obtain ⟨x, h', rfl, hDx⟩ := anyCircuitD_split c' hD
    have hax := after_ivPiHistory c' x
    rw [esc_drop (h₀ := ivPiHistory x) (commits_ivPiHistory x) (anyCircuitD_iff c' x), anyCircuitε_eq]
    exact (circuitCert c' x.2).group (reachable_drop hax (commits_ivPiHistory x) hr h' rfl)
      (boundary_drop hb) (by rwa [after_drop hax] at ha) hp hDx
  final := by
    intro h hr ha hD
    obtain ⟨x, h', rfl, hDx⟩ := anyCircuitD_split c' hD
    have hax := after_ivPiHistory c' x
    exact ⟨x, h', rfl, (circuitCert c' x.2).final
      (reachable_drop hax (commits_ivPiHistory x) hr h' rfl) (by rwa [after_drop hax] at ha) hDx⟩

private theorem grindBits_ivPi (x : CircuitIvStmt) (h' : List Ev) :
    grindBits (ivPiHistory x ++ h') = grindBits h' := by
  rcases List.eq_nil_or_concat h' with rfl | ⟨h'', e, rfl⟩
  · rw [List.append_nil]; exact grindBits_map_read _
  · rw [List.concat_eq_append, ← List.append_assoc]; simp [grindBits]

theorem anyCircuitCert_bound {c' : Verifier.Circuit} (hscope : CircuitInScope c') (h : List Ev) :
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (anyCircuitCert c').ε h ≤ circuitMsgErr c' := by
  by_cases hx : ∃ x, ivPiHistory x <+: h
  · obtain ⟨x, h', rfl⟩ : ∃ x h', h = ivPiHistory x ++ h' := by
      obtain ⟨x, h', he⟩ := hx; exact ⟨x, h', he.symm⟩
    show _ * anyCircuitε c' _ ≤ _
    rw [anyCircuitε_eq, grindBits_ivPi]
    exact circuitCert_bound c' x.2 hscope.1 (fun _ hlay ↦ hscope.batchGrind_le_64 hlay) h'
  · show _ * anyCircuitε c' _ ≤ _
    simp only [anyCircuitε, hx, ↓reduceDIte, mul_zero, zero_le]

theorem verifierFam_circuitIv (c' : Verifier.Circuit) (z : CircuitIvStmt × Proof) :
    verifierFam circuitIvSeeds (anyCircuitProgram c') z =
      verifyCircuitWithIvHash callKeccak256 callKeccakF1600 c' z.1.1 z.1.2 z.2 := by
  simp only [verifierFam, circuitIvSeeds, nodeAt_ivPiHistory, verifierComp_circuitIv]

theorem isTotalQueryBound_circuitIvFam (c' : Verifier.Circuit) (z : CircuitIvStmt × Proof) :
    IsTotalQueryBound (verifierFam circuitIvSeeds (anyCircuitProgram c') z)
      (circuitQueryBound c') := by
  rw [verifierFam_circuitIv]
  exact isTotalQueryBound_circuitIv c' z.1.1 z.1.2 z.2

theorem doomed_of_circuitDoomedRun {c' : Verifier.Circuit} {x : CircuitIvStmt} {proof : Proof}
    {c : KeccakCalls.QueryCache}
    (hv : Rom.verify (fun y ↦ c (.inl y)) (fun t ↦ c (.inr t))
      (circuitIvSeed x.1 x.2) (Verifier.circuitVerifierProgram c' x.2) proof = some true)
    (hd : DoomedRun (circuitCert c' x.2) (circuitIvSeed x.1 x.2) proof c) :
    Doomed (anyCircuitCert c') circuitIvSeeds (x, proof) c := by
  obtain ⟨h₀, hh₀, hb, hD⟩ := hd
  refine ⟨ivPiHistory x ++ h₀, ?_,
    by show (ivPiHistory x).length ≤ _; rw [List.length_append]; omega, ?_,
    (anyCircuitD_iff c' x h₀).mpr hD⟩
  · change ivPiHistory x ++ h₀ <+: extractedFrom (fun y ↦ c (.inl y)) (fun t ↦ c (.inr t))
      (circuitIvSeed x.1 x.2) (nodeAt (anyCircuitProgram c') (ivPiHistory x))
      (ivPiHistory x) proof
    rw [nodeAt_ivPiHistory, extractedFrom_eq _ _ _ _ _ _ hv]
    exact (List.prefix_append_right_inj _).mpr hh₀
  · rcases List.eq_nil_or_concat h₀ with rfl | ⟨h'', e, rfl⟩
    · rw [List.append_nil]; exact (rootOk_ivPiHistory c' x).2.1
    · rw [List.concat_eq_append] at hb ⊢
      rw [← List.append_assoc]
      exact boundary_append_of hb

theorem not_anyCircuitG_of {c' : Verifier.Circuit} {x : CircuitIvStmt} {proof : Proof}
    {c : KeccakCalls.QueryCache}
    (hv : Rom.verify (fun y ↦ c (.inl y)) (fun t ↦ c (.inr t))
      (circuitIvSeed x.1 x.2) (Verifier.circuitVerifierProgram c' x.2) proof = some true)
    (hg : ¬ CircuitGoodRun c' x.2 (extractedHistory (fun y ↦ c (.inl y)) (fun t ↦ c (.inr t))
      (circuitIvSeed x.1 x.2) (Verifier.circuitVerifierProgram c' x.2) proof)) :
    ¬ anyCircuitG c' (extractedFrom (fun y ↦ c (.inl y)) (fun t ↦ c (.inr t))
      (circuitIvSeed x.1 x.2) (nodeAt (anyCircuitProgram c') (ivPiHistory x))
      (ivPiHistory x) proof) := by
  rintro ⟨x', h', he, hG⟩
  rw [nodeAt_ivPiHistory, extractedFrom_eq _ _ _ _ _ _ hv] at he
  obtain rfl := ivPi_eq_of_prefix ⟨_, he.symm⟩ (List.prefix_append _ _)
  rw [List.append_cancel_left he] at hg
  exact hg hG

/-! ## Fresh root bound -/

/-- **A fresh hash answer of the verifier rarely hits a fixed target root**: at most `QV / 2^256`. -/
theorem prEvent_logged2_fresh_root_le {α : Type} (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls Bool) (QV : ℕ) (hV : ∀ a, IsTotalQueryBound (V a) QV)
    (target : α → Digest256) :
    Pr{let w ← logged2 A V}[¬ w.1.2 <+: w.2.2 ∨
      ∃ x, .inl (x, target w.1.1) ∈ w.2.2.drop w.1.2.length] ≤
      (QV : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  unfold logged2
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun p _ ↦ ?_
  rw [prEvent_map]
  set r := target p.1
  let Φ : Log → ℝ≥0∞ := fun ℓ ↦ ind (∃ x, .inl (x, r) ∈ ℓ.drop p.2.length)
  have hdrop : ∀ (ℓ : Log) (e : Entry),
      (ℓ ++ [e]).drop p.2.length ⊆ ℓ.drop p.2.length ++ [e] := by
    intro ℓ e x hx
    rw [List.drop_append] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (List.mem_of_mem_drop hx)
  have hΦ : LogFreshStepBound Φ ((2 ^ 256 : ℝ≥0∞)⁻¹) := by
    intro ℓ t _
    rcases t with x | s
    · calc (∑ u : Digest256, Φ (ℓ ++ [.inl (x, u)])) / Fintype.card Digest256
          ≤ (∑ u : Digest256, (Φ ℓ + ind (u = r))) / Fintype.card Digest256 := by
            gcongr with u
            by_cases h1 : ∃ x', .inl (x', r) ∈ ℓ.drop p.2.length
            · exact (ind_le_one _).trans (by simp [Φ, ind_of h1])
            · by_cases h2 : u = r
              · exact (ind_le_one _).trans (by simp [ind_of h2])
              · simp only [Φ, ind_of_not h1, ind_of_not h2, add_zero]
                refine le_of_eq (ind_of_not ?_)
                rintro ⟨x', hx'⟩
                rcases List.mem_append.mp (hdrop ℓ _ hx') with hm | hm
                · exact h1 ⟨x', hm⟩
                · simp only [List.mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at hm
                  exact h2 hm.2.symm
        _ = Φ ℓ + (∑ u : Digest256, ind (u = r)) / Fintype.card Digest256 := by
            rw [Finset.sum_add_distrib, ENNReal.add_div, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, mul_comm _ (Φ ℓ),
              ENNReal.mul_div_cancel_right (by simp [card_digest]) (by simp)]
        _ = Φ ℓ + (2 ^ 256 : ℝ≥0∞)⁻¹ := by
            congr 1
            have hsum : ∑ u : Digest256, ind (u = r) = 1 := by
              rw [Finset.sum_eq_single r (fun u _ hu ↦ ind_of_not hu) (fun h ↦ absurd (Finset.mem_univ r) h)]
              exact ind_of rfl
            rw [hsum, card_digest, Nat.cast_pow, Nat.cast_ofNat, one_div]
    · refine (avg_le_of_le fun u ↦ ind_mono fun ⟨x', hx'⟩ ↦ ?_).trans le_self_add
      rcases List.mem_append.mp (hdrop ℓ _ hx') with hm | hm
      · exact ⟨x', hm⟩
      · simp at hm
  dsimp only
  refine (prEvent_run_loggedRO_le_of_freshStepBound hΦ (V p.1) QV (hV p.1) p.2
    (fun _ ℓ ↦ ¬ p.2 <+: ℓ ∨ ∃ x, .inl (x, r) ∈ ℓ.drop p.2.length) ?_).trans ?_
  · intro z hz hev
    have hpre := (simulateQ_look_of_mem_support _ p.2 z hz).1
    rcases hev with hn | hr
    · exact absurd hpre hn
    · exact (ind_of hr).ge
  · have h0 : ¬ ∃ x, .inl (x, r) ∈ p.2.drop p.2.length := by simp
    simp only [Φ, ind_of_not h0, zero_add, le_refl]

/-! ## ROM soundness bounds and theorems -/

/-- ROM soundness error for `verifyCircuitWithIv` on circuit `c'` and adversary budget `Q`. -/
noncomputable def circuitIvRomError (c' : Verifier.Circuit) (Q : ℕ) : ℝ≥0∞ :=
  ((Q + circuitQueryBound c' : ℕ) : ℝ≥0∞) *
      (circuitMsgErr c' + ((5 * (Q + circuitQueryBound c') : ℕ) : ℝ≥0∞) / 2 ^ 256) +
    (circuitQueryBound c' : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹

/-- ROM soundness error for `verifyCircuitWith` on circuit `c'` and adversary budget `Q`. -/
noncomputable def circuitRomError (c' : Verifier.Circuit) (Q : ℕ) : ℝ≥0∞ :=
  ((Q + circuitWithQueryBound c' : ℕ) : ℝ≥0∞) *
      (circuitMsgErr c' + ((5 * (Q + circuitWithQueryBound c') : ℕ) : ℝ≥0∞) / 2 ^ 256) +
    (circuitWithQueryBound c' : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹

/-- ROM experiment returning `(output, verdict, finalCache, advCache)`. -/
noncomputable def romExp2 {α : Type} (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls Bool) :
    ProbComp ((α × Bool) × KeccakCalls.QueryCache × KeccakCalls.QueryCache) :=
  (simulateQ KeccakCalls.randomOracle A).run ∅ >>= fun p ↦
    (fun r ↦ ((p.1, r.1), r.2, p.2)) <$> (simulateQ KeccakCalls.randomOracle (V p.1)).run p.2

/-- Equivalence between `romExp2` and `logged2`. -/
theorem romExp2_eq_logged2 {α : Type} (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls Bool) :
    romExp2 A V =
      (fun w ↦ ((w.1.1, w.2.1), cacheOf w.2.2, cacheOf w.1.2)) <$> logged2 A V := by
  rw [romExp2, logged2, map_bind, ← map_run_simulateQ_loggedRO_nil A, bind_map_left]
  refine bind_congr fun p ↦ ?_
  rw [← map_run_simulateQ_loggedRO (V p.1) p.2, Functor.map_map, Functor.map_map]

/-- **ROM knowledge soundness for `verifyCircuitWithIv`**: an adversary of `Q` queries outputting
`(iv, pi, proof)` makes `verifyCircuitWithIvHash` accept while `circuitExtractorRom` on the
adversary's cached hash answers fails to return a satisfying witness with probability at most
`circuitIvRomError c' Q`. -/
theorem circuitIv_knowledgeRom {c : LeanCircuit.Ir.Circuit}
    (hscope : CircuitInScope (Verifier.Circuit.ofIr c))
    {A : OracleComp KeccakCalls (CircuitIvStmt × Proof)} {Q : ℕ} (hA : IsTotalQueryBound A Q) :
    Pr{let z ← romExp2 A (fun p ↦ verifyCircuitWithIvHash callKeccak256 callKeccakF1600
        (Verifier.Circuit.ofIr c) p.1.1 p.1.2 p.2)}[z.1.2 = true ∧
      ¬ ∃ w : Witness, circuitExtractorRom c z.1.1.1.2 (fun x ↦ z.2.2 (.inl x)) z.1.1.2 = some w ∧
        Satisfied c z.1.1.1.2 w] ≤
      circuitIvRomError (Verifier.Circuit.ofIr c) Q := by
  set c' := Verifier.Circuit.ofIr c
  have h1 := romSound_logG (anyCircuitProgram c') (anyCircuitCert c') circuitIvSeeds
    (rootOk_ivPiHistory c') (circuitMsgErr c') (anyCircuitCert_bound hscope) A Q hA
    (circuitQueryBound c') (isTotalQueryBound_circuitIvFam c')
    (fun z ℓ ↦ Fail circuitIvSeeds ℓ ∨
      Rom.verify (lookH ℓ) (lookF ℓ) (circuitIvSeed z.1.1 z.1.2)
        (Verifier.circuitVerifierProgram c' z.1.2) z.2 ≠ some true ∨
      ¬ CircuitGoodRun c' z.1.2 (extractedHistory (lookH ℓ) (lookF ℓ)
        (circuitIvSeed z.1.1 z.1.2) (Verifier.circuitVerifierProgram c' z.1.2) z.2))
    (fun z ℓ hf hv hb ↦ by
      simp only [circuitIvSeeds, nodeAt_ivPiHistory] at hv
      rcases hb with hb | hb | hb
      · exact absurd hb hf
      · exact absurd hv hb
      · exact ⟨doomed_of_circuitDoomedRun hv (doomedRun_of_circuitVerify hv),
          not_anyCircuitG_of (c := cacheOf ℓ) hv hb⟩)
  rw [logExperiment_eq_logged2, prEvent_map] at h1
  have h2 := prEvent_logged2_fresh_root_le A (verifierFam circuitIvSeeds (anyCircuitProgram c'))
    (circuitQueryBound c') (isTotalQueryBound_circuitIvFam c') (fun z ↦ proofRoot z.2)
  have hVf : (fun p : CircuitIvStmt × Proof ↦ verifyCircuitWithIvHash callKeccak256 callKeccakF1600
      c' p.1.1 p.1.2 p.2) = verifierFam circuitIvSeeds (anyCircuitProgram c') :=
    funext fun p ↦ (verifierFam_circuitIv c' p).symm
  rw [hVf, romExp2_eq_logged2, prEvent_map, circuitIvRomError]
  refine (prEvent_mono _ _ _ ?_).trans ((prEvent_or_le _ _ _).trans
    (add_le_add (h1.trans (le_of_eq (by rw [failBound]; rfl))) h2))
  rintro w ⟨hacc, hno⟩
  dsimp only at hacc hno ⊢
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨hn1, hn2, hn2'⟩ := hne
  have hf : ¬ Fail circuitIvSeeds w.2.2 := fun h ↦ hn1 ⟨hacc, Or.inl h⟩
  have hv : Rom.verify (lookH w.2.2) (lookF w.2.2) (circuitIvSeed w.1.1.1.1 w.1.1.1.2)
      (Verifier.circuitVerifierProgram c' w.1.1.1.2) w.1.1.2 = some true := by
    by_contra h; exact hn1 ⟨hacc, Or.inr (Or.inl h)⟩
  have hG : CircuitGoodRun c' w.1.1.1.2 (extractedHistory (lookH w.2.2) (lookF w.2.2)
      (circuitIvSeed w.1.1.1.1 w.1.1.1.2) (Verifier.circuitVerifierProgram c' w.1.1.1.2) w.1.1.2) := by
    by_contra h; exact hn1 ⟨hacc, Or.inr (Or.inr h)⟩
  have hpre : w.1.2 <+: w.2.2 := not_not.mp hn2
  have htake : w.2.2.take w.1.2.length = w.1.2 := by
    obtain ⟨t, ht⟩ := hpre
    rw [← ht, List.take_left]
  have hcache : (fun x ↦ cacheOf w.1.2 (.inl x)) = lookH w.1.2 := rfl
  have hW : ∀ ht w', extract (fun x ↦ cacheOf w.1.2 (.inl x)) (proofRoot w.1.1.2) ht w' =
      extract (lookH w.2.2) (proofRoot w.1.1.2) ht w' := fun ht w' ↦ by
    rw [hcache, ← htake]
    exact committedWord_eq hf (not_exists.mp hn2') ht w'
  exact hno (circuitGoodRun_extract hv hG hW)

/-- **ROM knowledge soundness for `verifyCircuitWith`**: folding `fiatShamirIvWithHash` into the
adversary reduces `verifyCircuitWith` directly to `circuitIvSeeds`, while `committedWord_eq` keeps
the extractor reading only the adversary's pre-verifier cache. -/
theorem circuit_knowledgeRom {c : LeanCircuit.Ir.Circuit}
    (hscope : CircuitInScope (Verifier.Circuit.ofIr c))
    {A : OracleComp KeccakCalls (Digest256 × Proof)} {Q : ℕ} (hA : IsTotalQueryBound A Q) :
    Pr{let z ← romExp2 A (fun p ↦ verifyCircuitWithHash callKeccak256 callKeccakF1600
        (Verifier.Circuit.ofIr c) p.1 p.2)}[z.1.2 = true ∧
      ¬ ∃ w : Witness, circuitExtractorRom c z.1.1.1 (fun x ↦ z.2.2 (.inl x)) z.1.1.2 = some w ∧
        Satisfied c z.1.1.1 w] ≤
      circuitRomError (Verifier.Circuit.ofIr c) Q := by
  set c' := Verifier.Circuit.ofIr c
  let A' : OracleComp KeccakCalls (CircuitIvStmt × Proof) := do
    let p ← A
    let iv ← fiatShamirIvWithHash callKeccak256 c'
    return ((iv, p.1), p.2)
  have hA' : IsTotalQueryBound A' (Q + ivHashCount c') :=
    (isTotalQueryBound_bind hA fun _ ↦
      isTotalQueryBound_bind (isTotalQueryBound_fiatShamirIv c') fun _ ↦
        isTotalQueryBound_pure' _ 0).mono (by omega)
  have h1 := romSound_logG (anyCircuitProgram c') (anyCircuitCert c') circuitIvSeeds
    (rootOk_ivPiHistory c') (circuitMsgErr c') (anyCircuitCert_bound hscope) A'
    (Q + ivHashCount c') hA' (circuitQueryBound c') (isTotalQueryBound_circuitIvFam c')
    (fun z ℓ ↦ Fail circuitIvSeeds ℓ ∨
      Rom.verify (lookH ℓ) (lookF ℓ) (circuitIvSeed z.1.1 z.1.2)
        (Verifier.circuitVerifierProgram c' z.1.2) z.2 ≠ some true ∨
      ¬ CircuitGoodRun c' z.1.2 (extractedHistory (lookH ℓ) (lookF ℓ)
        (circuitIvSeed z.1.1 z.1.2) (Verifier.circuitVerifierProgram c' z.1.2) z.2))
    (fun z ℓ hf hv hb ↦ by
      simp only [circuitIvSeeds, nodeAt_ivPiHistory] at hv
      rcases hb with hb | hb | hb
      · exact absurd hb hf
      · exact absurd hv hb
      · exact ⟨doomed_of_circuitDoomedRun hv (doomedRun_of_circuitVerify hv),
          not_anyCircuitG_of (c := cacheOf ℓ) hv hb⟩)
  -- Project `logExperiment A' V_iv` onto `logged2 A V_with`
  have hlog : (fun w ↦ (((w.1.1.1.2, w.1.1.2), w.1.2), w.2)) <$>
      logExperiment A' (verifierFam circuitIvSeeds (anyCircuitProgram c')) =
      logExperiment A (fun p ↦ verifyCircuitWithHash callKeccak256 callKeccakF1600 c' p.1 p.2) := by
    simp only [logExperiment, A', verifyCircuitWithHash, verifierFam_circuitIv,
      simulateQ_bind, StateT.run_bind, map_bind, bind_assoc, pure_bind]
    refine bind_congr fun p ↦ bind_congr fun q ↦ ?_
    simp only [simulateQ_map, StateT.run_map, Functor.map_map]
  -- Pull `h1` onto `logged2 A V_with` via existential over `iv`
  have h1' : Pr{let w ← logged2 A (fun p ↦ verifyCircuitWithHash callKeccak256 callKeccakF1600
      c' p.1 p.2)}[w.2.1 = true ∧
        ∀ iv : Digest256,
          Fail circuitIvSeeds w.2.2 ∨
          Rom.verify (lookH w.2.2) (lookF w.2.2) (circuitIvSeed iv w.1.1.1)
            (Verifier.circuitVerifierProgram c' w.1.1.1) w.1.1.2 ≠ some true ∨
          ¬ CircuitGoodRun c' w.1.1.1 (extractedHistory (lookH w.2.2) (lookF w.2.2)
            (circuitIvSeed iv w.1.1.1) (Verifier.circuitVerifierProgram c' w.1.1.1) w.1.1.2)] ≤
      ((Q + circuitWithQueryBound c' : ℕ) : ℝ≥0∞) *
        (circuitMsgErr c' + ((5 * (Q + circuitWithQueryBound c') : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
    let Qev : ((Digest256 × Proof) × Bool) × Log → Prop := fun x ↦
      x.1.2 = true ∧
      ∀ iv : Digest256,
        Fail circuitIvSeeds x.2 ∨
        Rom.verify (lookH x.2) (lookF x.2) (circuitIvSeed iv x.1.1.1)
          (Verifier.circuitVerifierProgram c' x.1.1.1) x.1.1.2 ≠ some true ∨
        ¬ CircuitGoodRun c' x.1.1.1 (extractedHistory (lookH x.2) (lookF x.2)
          (circuitIvSeed iv x.1.1.1) (Verifier.circuitVerifierProgram c' x.1.1.1) x.1.1.2)
    have hproj : Pr{let w ← logged2 A (fun p ↦ verifyCircuitWithHash callKeccak256 callKeccakF1600
        c' p.1 p.2)}[Qev ((w.1.1, w.2.1), w.2.2)] =
        Pr{let z ← logExperiment A' (verifierFam circuitIvSeeds (anyCircuitProgram c'))}[
          Qev (((z.1.1.1.2, z.1.1.2), z.1.2), z.2)] := by
      have hm := congrArg (fun d ↦ Pr{let x ← d}[Qev x]) hlog
      conv_lhs at hm => rw [prEvent_map]
      conv_rhs at hm => rw [logExperiment_eq_logged2, prEvent_map]
      exact hm.symm
    change Pr{let w ← logged2 A (fun p ↦ verifyCircuitWithHash callKeccak256 callKeccakF1600
        c' p.1 p.2)}[Qev ((w.1.1, w.2.1), w.2.2)] ≤ _
    rw [hproj]
    refine (prEvent_mono _ _ _ fun z (hz : Qev _) ↦ show z.1.2 = true ∧ _ from
      ⟨hz.1, hz.2 z.1.1.1.1⟩).trans ?_
    refine h1.trans (le_of_eq ?_)
    have hq : Q + ivHashCount c' + circuitQueryBound c' = Q + circuitWithQueryBound c' := by
      simp [circuitWithQueryBound]; omega
    rw [hq, failBound]; rfl
  have h2 := prEvent_logged2_fresh_root_le A
    (fun p ↦ verifyCircuitWithHash callKeccak256 callKeccakF1600 c' p.1 p.2)
    (circuitWithQueryBound c') (fun p ↦ isTotalQueryBound_circuitWith c' p.1 p.2)
    (fun z ↦ proofRoot z.2)
  rw [romExp2_eq_logged2, prEvent_map, circuitRomError]
  refine (prEvent_mono _ _ _ ?_).trans ((prEvent_or_le _ _ _).trans (add_le_add h1' h2))
  rintro w ⟨hacc, hno⟩
  dsimp only at hacc hno ⊢
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨hn1, hn2, hn2'⟩ := hne
  have hex : ∃ iv : Digest256, ¬ Fail circuitIvSeeds w.2.2 ∧
      Rom.verify (lookH w.2.2) (lookF w.2.2) (circuitIvSeed iv w.1.1.1)
        (Verifier.circuitVerifierProgram c' w.1.1.1) w.1.1.2 = some true ∧
      CircuitGoodRun c' w.1.1.1 (extractedHistory (lookH w.2.2) (lookF w.2.2)
        (circuitIvSeed iv w.1.1.1) (Verifier.circuitVerifierProgram c' w.1.1.1) w.1.1.2) := by
    by_contra hall
    push Not at hall
    refine hn1 ⟨hacc, fun iv ↦ ?_⟩
    by_cases hf : Fail circuitIvSeeds w.2.2
    · exact Or.inl hf
    · by_cases hv : Rom.verify (lookH w.2.2) (lookF w.2.2) (circuitIvSeed iv w.1.1.1)
          (Verifier.circuitVerifierProgram c' w.1.1.1) w.1.1.2 = some true
      · exact Or.inr (Or.inr (hall iv hf hv))
      · exact Or.inr (Or.inl hv)
  obtain ⟨iv, hf, hv, hG⟩ := hex
  have hpre : w.1.2 <+: w.2.2 := not_not.mp hn2
  have htake : w.2.2.take w.1.2.length = w.1.2 := by
    obtain ⟨t, ht⟩ := hpre
    rw [← ht, List.take_left]
  have hcache : (fun x ↦ cacheOf w.1.2 (.inl x)) = lookH w.1.2 := rfl
  have hW : ∀ ht w', extract (fun x ↦ cacheOf w.1.2 (.inl x)) (proofRoot w.1.1.2) ht w' =
      extract (lookH w.2.2) (proofRoot w.1.1.2) ht w' := fun ht w' ↦ by
    rw [hcache, ← htake]
    exact committedWord_eq hf (not_exists.mp hn2') ht w'
  exact hno (circuitGoodRun_extract hv hG hW)

/-! ## RPM transfer and knowledge soundness -/

/-- Polymorphic version of `LeanVM.Rpm.advS2_advR`. -/
private theorem advS2_advR_gen {α : Type}
    (A : OracleComp (Common.permutationOracleSpec KeccakState) α) :
    Common.advS2 Common.keccakPadding Common.KState.zero ((simulateQ logRel A).run []) =
      (fun y ↦ (y.1, y.2.2.map entryOfRpm)) <$>
        (simulateQ (Common.advImplLog2 Common.keccakPadding) (simulateQ relP A)).run
          (Common.SimState.init Common.KState.zero, []) := by
  have h := advImpl2_logRel A [] (Common.SimState.init Common.KState.zero)
  rw [List.map_nil] at h
  rw [← h, Functor.map_map, Common.advS2, StateT.run'_eq]
  congr 1
  funext x
  simp only [List.map_map]
  have e : entryOfRpm ∘ entryToRpm = id := funext entryOfRpm_toRpm
  rw [e, List.map_id]

/-- Polymorphic version of `LeanVM.Rpm.transcriptHashes_eq_of_mem_support`: on every reachable state
of the transfer's ROM adversary, the Keccak-256 evaluations of the adversary's transcript are the
random oracle's cached hash answers. -/
theorem transcriptHashes_eq_of_mem_support_gen {α : Type}
    (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    {z : (α × PermutationTranscript) ×
      (Common.hfSpec Bytes Common.DigestBytes Common.KState).QueryCache}
    (hz : z ∈ support ((simulateQ (Common.hfSpec Bytes Common.DigestBytes Common.KState).romImpl
      (Common.advS2 Common.keccakPadding Common.KState.zero ((simulateQ logRel A).run []))).run ∅)) :
    lookupEvaluation (keccakEvaluationsOfTranscript z.1.2) =
      fun m ↦ (z.2 (.inl m)).map Digest256.ofRpm := by
  rw [advS2_advR_gen, simulateQ_map, StateT.run_map, Common.run_simulateQ_foldRO, Functor.map_map,
    support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hfwd := Common.pathsOf_ideal2 Common.keccakPadding Common.KState.zero (simulateQ relP A) hw
  have hinv := cacheInv_run A _ (fun m d hd ↦ by simp at hd) w hw
  have hrep : w.2.1.1 = Common.replay Common.KState.zero w.2.1.2 := by
    have h1 := Common.run_simulateQ_foldRO
      (Common.advImplLog2 (Msg := Bytes) Common.keccakPadding) (simulateQ relP A)
      (Common.SimState.init Common.KState.zero, []) (∅ : HFS.QueryCache)
    have hz' : ((w.1, w.2.1), w.2.2) ∈ support ((simulateQ HFS.romImpl
        ((simulateQ (Common.advImplLog2 (Msg := Bytes) Common.keccakPadding)
          (simulateQ relP A)).run (Common.SimState.init Common.KState.zero, []))).run ∅) := by
      rw [h1, support_map]
      exact ⟨w, hw, rfl⟩
    exact Common.simulator2_state_eq_replay _ _ _
      (Common.fst_mem_support_of_mem_support_rom hz')
  have hrev : ∀ m d, w.2.2 (.inl m) = some d →
      (m, d) ∈ Common.pathsOf Common.keccakPadding Common.KState.zero w.2.1.2 := by
    intro m d hd
    rw [Common.pathsOf, ← hrep]
    exact hinv m d hd
  have eT : (w.2.1.2.map entryOfRpm).map (fun e ↦ (permQueryToRpm e.1, KState.toRpm e.2)) =
      w.2.1.2 := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id w.2.1.2]
    exact List.map_congr_left fun e _ ↦ entryToRpm_ofRpm e
  rw [hashesOf_transcriptPaths]
  funext m
  simp only [hashesOfB, transcriptPathsB, eT]
  rcases hc : w.2.2 (.inl m) with _ | d
  · have hn : (Common.pathsOf Common.keccakPadding Common.KState.zero w.2.1.2).find?
        (·.1 = m) = none := by
      refine List.find?_eq_none.mpr fun p hp hpm ↦ ?_
      have h' := hfwd p hp
      simp only [decide_eq_true_eq] at hpm
      rw [hpm, hc] at h'
      cases h'
    rw [hn]; rfl
  · obtain ⟨p, hp⟩ : ∃ p, (Common.pathsOf Common.keccakPadding Common.KState.zero
        w.2.1.2).find? (·.1 = m) = some p :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨(m, d), hrev m d hc, by simp⟩)
    have hp1 := List.find?_some hp
    have h' := hfwd p (List.mem_of_find?_eq_some hp)
    simp only [decide_eq_true_eq] at hp1
    rw [hp1, hc, Option.some_inj] at h'
    rw [hp, h']; rfl

/-! ## Self-contained RPM transfer helpers (without `LeanVM.Protocol.LeanVMRpm`) -/

private theorem permutationQueries_nil' : LeanVM.permutationQueries [] = [] := rfl

private theorem permutationQueries_append_coin' (log : Common.OracleQueryLog) (n : ℕ)
    (u : Fin (n + 1)) :
    LeanVM.permutationQueries (log ++ [⟨.inl n, u⟩]) = LeanVM.permutationQueries log := by
  simp [LeanVM.permutationQueries, List.filterMap_append]

private theorem permutationQueries_append_query' (log : Common.OracleQueryLog)
    (q : Common.PermutationQuery KeccakState) (y : KeccakState) :
    LeanVM.permutationQueries (log ++ [⟨.inr q, y⟩]) = LeanVM.permutationQueries log ++ [(q, y)] := by
  simp [LeanVM.permutationQueries, List.filterMap_append]

private theorem logged_run' {α : Type} (A : OracleComp Common.RandomPermutationOracles α) :
    ∀ (log₀ : Common.OracleQueryLog) (E : Common.PermutationEdges KeccakState),
      (fun p : (α × Common.OracleQueryLog) × Common.PermutationEdges KeccakState ↦
          (p.1.1, p.2, LeanVM.permutationQueries p.1.2)) <$>
        (simulateQ Common.lazyRandomPermutationOracles
          ((simulateQ Common.loggedOracles A).run log₀)).run E =
      (fun p : α × (Common.PermutationEdges KeccakState × PermutationTranscript) ↦
          (p.1, p.2.1, p.2.2)) <$>
        (simulateQ loggedRandomPermutationOracles A).run (E, LeanVM.permutationQueries log₀) := by
  induction A using OracleComp.inductionOn with
  | pure x => intro log₀ E; simp
  | query_bind t k ih =>
    intro log₀ E
    rcases t with n | q
    · simp [Common.loggedOracles, loggedRandomPermutationOracles,
        Common.lazyRandomPermutationOracles, permutationQueries_append_coin', ih]
    · simp [Common.loggedOracles, loggedRandomPermutationOracles,
        Common.lazyRandomPermutationOracles, permutationQueries_append_query', ih]

private theorem admissible_toRpm' {hist : List KeccakState} {x : KeccakState}
    (h : AdmissibleVm hist x) :
    Common.Admissible Common.KState.zero Common.keccakNF (hist.map KState.toRpm)
      (KState.toRpm x) := by
  rcases h with h | ⟨y, hy, h⟩
  · left
    have hk := keccakNF_of_keep x (Vector.replicate 25 0) fun i hi ↦ by simp [h i hi]
    rw [toRpm_zero] at hk
    exact hk
  · right
    exact ⟨KState.toRpm y, List.mem_map_of_mem hy, keccakNF_of_keep x y h⟩

theorem duplex_toRHF' {β : Type} (V : OracleComp KeccakCalls β) (hist : List KeccakState)
    (hV : DuplexVm V hist) :
    Common.Duplex Common.KState.zero Common.keccakNF (simulateQ toRHF V)
      (hist.map KState.toRpm) := by
  induction V using OracleComp.inductionOn generalizing hist with
  | pure a => trivial
  | query_bind t k ih =>
    rw [duplexVm_query_bind] at hV
    rcases t with m | x
    · simp only [simulateQ_query_bind, OracleQuery.input_query, monadLift_self, toRHF,
        bind_map_left]
      intro d; exact ih _ hist (hV _)
    · simp only [simulateQ_query_bind, OracleQuery.input_query, monadLift_self, toRHF,
        bind_map_left]
      refine ⟨admissible_toRpm' hV.1, fun y ↦ ?_⟩
      have := ih (KState.ofRpm y) (KState.ofRpm y :: hist) (hV.2 _)
      rw [List.map_cons, toRpm_ofRpm] at this
      exact this

theorem duplex_map' {α β : Type} (f : α → β) (X : OracleComp HFSpec α)
    (hist : List Common.KState)
    (hX : Common.Duplex Common.KState.zero Common.keccakNF X hist) :
    Common.Duplex Common.KState.zero Common.keccakNF (f <$> X) hist := by
  induction X using OracleComp.inductionOn generalizing hist with
  | pure a => trivial
  | query_bind t k ih =>
    rw [map_bind]
    rcases t with n | m | x
    · exact fun u ↦ ih u hist (hX u)
    · exact fun u ↦ ih u hist (hX u)
    · exact ⟨hX.1, fun y ↦ ih y (y :: hist) (hX.2 y)⟩

private theorem isWeightBound_simulateQ'' {ι ι' : Type} {spec : OracleSpec ι}
    {spec' : OracleSpec ι'} {α : Type} (impl : QueryImpl spec (OracleComp spec'))
    (w : ι → ℕ) (w' : ι' → ℕ) (h : ∀ t, Common.QueryCostAtMost (impl t) w' (w t))
    {X : OracleComp spec α} {n : ℕ} (hX : Common.QueryCostAtMost X w n) :
    Common.QueryCostAtMost (simulateQ impl X) w' n := by
  induction X using OracleComp.inductionOn generalizing n with
  | pure a => trivial
  | query_bind t k ih =>
    rw [Common.isWeightBound_query_bind_iff] at hX
    simp only [simulateQ_query_bind, OracleQuery.input_query, monadLift_self]
    exact ((h t).bind fun u ↦ ih u (hX.2 u)).mono (by omega)

abbrev circuitGameCost : D2Spec.Domain → ℕ :=
  Common.queryCost2 (Dg := Common.DigestBytes) Common.keccakPadding

abbrev circuitAdvCost : RSpec.Domain → ℕ :=
  Common.queryCost (Dg := Common.DigestBytes) (St := Common.KState) Common.keccakPadding

private theorem isWeightBound_advEmbed' {α : Type} {X : OracleComp RSpec α} {n : ℕ}
    (hX : Common.QueryCostAtMost X circuitAdvCost n) :
    Common.QueryCostAtMost (simulateQ Common.advEmbed X) circuitGameCost n := by
  refine isWeightBound_simulateQ'' _ _ _ (fun t ↦ ?_) hX
  rcases t with k | m | q
  · exact Common.isWeightBound_query (spec := D2Spec) circuitGameCost (.inl k)
  · exact Common.isWeightBound_query (spec := D2Spec) circuitGameCost (.inr (.inl m))
  · exact Common.isWeightBound_query (spec := D2Spec) circuitGameCost (.inr (.inr (.inl q)))

theorem isWeightBound_hfEmbed_toRHF' {β : Type} {V : OracleComp KeccakCalls β} {n : ℕ}
    (hV : Common.QueryCostAtMost V hashBlocks n) :
    Common.QueryCostAtMost (simulateQ Common.hfEmbed (simulateQ toRHF V)) circuitGameCost n := by
  rw [← QueryImpl.simulateQ_compose]
  refine isWeightBound_simulateQ'' _ _ _ (fun t ↦ ?_) hV
  rcases t with m | x
  · simp only [QueryImpl.apply_compose, toRHF, simulateQ_map]
    refine Common.isWeightBound_map _ ?_
    simp only [Common.hQuery, hq_eq, simulateQ_spec_query]
    have := Common.isWeightBound_query (spec := D2Spec) circuitGameCost (.inr (.inl m))
    rwa [show circuitGameCost (.inr (.inl m)) = hashBlocks (.inl m) from Common.keccakPad_length m]
      at this
  · simp only [QueryImpl.apply_compose, toRHF, simulateQ_map]
    refine Common.isWeightBound_map _ ?_
    simp only [Common.fQuery, hq_eq, simulateQ_spec_query]
    exact Common.isWeightBound_query (spec := D2Spec) circuitGameCost (.inr (.inr (.inr _)))

/-- Generic RPM-to-ROM soundness transfer for any output type `α`, verifier `V : α → OracleComp KeccakCalls Bool`
following the duplex discipline with weight bound `NV`, and event `P : α → (Bytes → Option Digest256) → Prop`
depending only on the output and the adversary's Keccak-256 evaluations. -/
theorem rpm_soundness_transfer {α : Type}
    (V : α → OracleComp KeccakCalls Bool) (NV : ℕ)
    (hdup : ∀ a, DuplexVm (V a) [])
    (hwt : ∀ a, Common.QueryCostAtMost (V a) hashBlocks NV)
    (P : α → (Bytes → Option Digest256) → Prop)
    {ε : ℝ≥0∞} {Q : ℕ}
    (hrom : ∀ (A : OracleComp KeccakCalls α), IsTotalQueryBound A Q →
      Pr{let z ← romExp2 A V}[z.1.2 = true ∧ P z.1.1 (fun x ↦ z.2.2 (.inl x))] ≤ ε)
    {B : OracleComp Common.RandomPermutationOracles α}
    (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let r ← Common.runWithRandomPermutation do
        let (a, T) ← (simulateQ Common.loggedOracles B).run []
        let ok ← simulateQ circuitKeccakOverPerm (V a)
        return (a, ok, T)}[r.2.1 = true ∧
      P r.1 (lookupEvaluation (keccakEvaluationsOfTranscript (LeanVM.permutationQueries r.2.2)))] ≤
      ε + rpmError (Q + NV) := by
  -- Step 1: Drop coins from transcript via `logged_run'` + `simulateQ_lazy_circuitKeccakOverPerm`
  have hdist : (fun r : α × Bool × Common.OracleQueryLog ↦
        (r.1, r.2.1, LeanVM.permutationQueries r.2.2)) <$>
      (Common.runWithRandomPermutation do
        let (a, T) ← (simulateQ Common.loggedOracles B).run []
        let ok ← simulateQ circuitKeccakOverPerm (V a)
        return (a, ok, T)) =
      ((simulateQ loggedRandomPermutationOracles B).run ([], []) >>= fun p ↦
          (fun ok ↦ (p.1, ok, p.2.2)) <$>
            (simulateQ keccakCallsOverRandomPermutation (V p.1)).run' p.2.1) := by
    have hA : (fun p : (α × Common.OracleQueryLog) × Common.PermutationEdges KeccakState ↦
          (p.1.1, p.2, LeanVM.permutationQueries p.1.2)) <$>
        (simulateQ Common.lazyRandomPermutationOracles
          ((simulateQ Common.loggedOracles B).run [])).run [] =
        (fun p : α × (Common.PermutationEdges KeccakState × PermutationTranscript) ↦
          (p.1, p.2.1, p.2.2)) <$>
        (simulateQ loggedRandomPermutationOracles B).run ([], []) := by
      simpa [permutationQueries_nil'] using logged_run' B [] []
    have h1 : (fun r : α × Bool × Common.OracleQueryLog ↦
          (r.1, r.2.1, LeanVM.permutationQueries r.2.2)) <$>
        (Common.runWithRandomPermutation do
          let (a, T) ← (simulateQ Common.loggedOracles B).run []
          let ok ← simulateQ circuitKeccakOverPerm (V a)
          return (a, ok, T)) =
        ((fun p : (α × Common.OracleQueryLog) × Common.PermutationEdges KeccakState ↦
            (p.1.1, p.2, LeanVM.permutationQueries p.1.2)) <$>
          (simulateQ Common.lazyRandomPermutationOracles
            ((simulateQ Common.loggedOracles B).run [])).run []) >>= fun p ↦
          (fun ok ↦ (p.1, ok, p.2.2)) <$>
            (simulateQ keccakCallsOverRandomPermutation (V p.1)).run' p.2.1 := by
      simp only [Common.runWithRandomPermutation, simulateQ_bind, StateT.run'_eq,
        StateT.run_bind, map_bind, bind_map_left, Functor.map_map, bind_pure_comp]
      refine bind_congr fun p ↦ ?_
      simp only [simulateQ_map, StateT.run_map, Functor.map_map,
        simulateQ_lazy_circuitKeccakOverPerm]
    rw [h1, hA, bind_map_left]
  have h1 : Pr{let r ← Common.runWithRandomPermutation do
        let (a, T) ← (simulateQ Common.loggedOracles B).run []
        let ok ← simulateQ circuitKeccakOverPerm (V a)
        return (a, ok, T)}[r.2.1 = true ∧
      P r.1 (lookupEvaluation (keccakEvaluationsOfTranscript (LeanVM.permutationQueries r.2.2)))] =
      Pr{let r ← (simulateQ loggedRandomPermutationOracles B).run ([], []) >>= fun p ↦
          (fun ok ↦ (p.1, ok, p.2.2)) <$>
            (simulateQ keccakCallsOverRandomPermutation (V p.1)).run' p.2.1}[r.2.1 = true ∧
      P r.1 (lookupEvaluation (keccakEvaluationsOfTranscript r.2.2))] := by
    rw [← hdist, prEvent_map]
  rw [h1]
  -- Step 2: Derandomize `B` via `exists_det_rpm`
  obtain ⟨A, hA, hdet⟩ := exists_det_rpm
    (fun p ↦ (fun ok ↦ (p.1, ok, p.2.2)) <$>
      (simulateQ keccakCallsOverRandomPermutation (V p.1)).run' p.2.1)
    (fun r ↦ r.2.1 = true ∧ P r.1 (lookupEvaluation (keccakEvaluationsOfTranscript r.2.2)))
    hB
  refine hdet.trans ?_
  -- Step 3: Relabel to `Common.realGame2` and apply `Common.keccak256_transfer2`
  let advR' : OracleComp RSpec (α × PermutationTranscript) := (simulateQ logRel A).run []
  let postR' : α × PermutationTranscript → OracleComp HFSpec (α × Bool × PermutationTranscript) :=
    fun z ↦ (fun ok ↦ (z.1, ok, z.2)) <$> simulateQ toRHF (V z.1)
  let G : OracleComp D2Spec (α × Bool × PermutationTranscript) :=
    Common.rpmGame2 (pure ()) (fun _ ↦ advR') (fun _ z ↦ postR' z)
  have hreal : (simulateQ loggedPermDet A).run ([], []) >>= (fun p ↦
        (fun ok ↦ (p.1, ok, p.2.2)) <$>
          (simulateQ keccakCallsOverRandomPermutation (V p.1)).run' p.2.1) =ᵈ
      Common.realGame2 Common.keccakPadding Common.KState.zero G := by
    rw [realGame2_eq, show G = Common.rpmGame2 (pure ()) (fun _ ↦ advR') (fun _ z ↦ postR' z) from rfl,
      Common.rpmGame2]
    simp only [simulateQ_pure, pure_bind, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
    simp only [postR', simulateQ_map, StateT.run_map, Functor.map_map, RR,
      QueryImpl.simulateQ_compose]
    have hadv := (adv_relabel A [] []).symm
    simp only [projLog, logMap, List.map_nil, QueryImpl.simulateQ_compose] at hadv
    refine EvalDistEq.trans (EvalDistEq.bind_left hadv _) ?_
    rw [bind_map_left]
    refine EvalDistEq.bind_right _ fun p ↦ ?_
    have hp := (post_relabel' (V p.1.1) p.2).symm.map fun ok ↦ (p.1.1, ok, p.1.2)
    simp only [StateT.run'_eq, Functor.map_map, QueryImpl.simulateQ_compose, projLog, logMap] at hp
    simpa [StateT.run'_eq, Functor.map_map] using hp
  have hGwt : Common.QueryCostAtMost G circuitGameCost (Q + NV) := by
    show Common.QueryCostAtMost (Common.rpmGame2 (pure ()) (fun _ ↦ advR') (fun _ z ↦ postR' z))
      circuitGameCost (Q + NV)
    rw [Common.rpmGame2, simulateQ_pure, pure_bind]
    have hadv_cost : Common.QueryCostAtMost advR' circuitAdvCost Q := by
      refine Common.isWeightBound_run_simulateQ logRel (fun _ ↦ 1) _ (fun q T ↦ ?_)
        (isWeightBound_one_of_total hA) []
      simp only [logRel, StateT.run_mk, relP]
      exact Common.isWeightBound_map _ (Common.isWeightBound_map _
        (Common.isWeightBound_query circuitAdvCost (.inr (.inr (permQueryToRpm q)))))
    refine (isWeightBound_advEmbed' hadv_cost).bind fun z ↦ ?_
    simp only [postR', simulateQ_map]
    exact Common.isWeightBound_map _ (isWeightBound_hfEmbed_toRHF' (hwt z.1))
  rw [hreal.prEvent_eq]
  obtain ⟨htrans, -⟩ := Common.keccak256_transfer2 (pure ()) (fun _ ↦ advR') (fun _ z ↦ postR' z)
    (fun _ z ↦ duplex_map' _ _ [] (duplex_toRHF' _ [] (hdup z.1))) (Q + NV) hGwt
    (fun r ↦ r.2.1 = true ∧ P r.1 (lookupEvaluation (keccakEvaluationsOfTranscript r.2.2)))
  refine htrans.trans (add_le_add ?_ le_rfl)
  -- Step 4: Transfer ROM world to `romExp2` + `exists_det` + `hrom`
  let X := Common.advS2 Common.keccakPadding Common.KState.zero advR'
  let romAdv' : OracleComp CSpec α := Prod.fst <$> simulateQ ofRHF X
  have hromAdv_wt : Common.QueryCostAtMost romAdv' hashCalls Q := by
    have hadv_wR : Common.QueryCostAtMost advR' wR Q := by
      refine Common.isWeightBound_run_simulateQ logRel (fun _ ↦ 1) _ (fun q T ↦ ?_)
        (isWeightBound_one_of_total hA) []
      simp only [logRel, StateT.run_mk, relP]
      exact Common.isWeightBound_map _ (Common.isWeightBound_map _
        (Common.isWeightBound_query wR (.inr (.inr (permQueryToRpm q)))))
    refine Common.isWeightBound_map _ (isWeightBound_simulateQ_ofRHF ?_)
    rw [show X = Common.advS2 Common.keccakPadding Common.KState.zero advR' from rfl,
      Common.advS2, StateT.run'_eq]
    exact Common.isWeightBound_map _ (Common.isWeightBound_run_simulateQ _ wR wHF
      isWeightBound_advImpl2 hadv_wR _)
  let romCoins : ProbComp ((α × Bool) × KeccakCalls.QueryCache × KeccakCalls.QueryCache) :=
    (simulateQ KeccakCalls.romImpl romAdv').run ∅ >>= fun p ↦
      (fun r ↦ ((p.1, r.1), r.2, p.2)) <$> (simulateQ KeccakCalls.randomOracle (V p.1)).run p.2
  have hle_coins : Pr{let a ← Common.romRun2 (simulateQ Common.hInF (pure ()) >>= fun x ↦
      Common.advS2 Common.keccakPadding Common.KState.zero ((fun _ ↦ advR') x) >>= fun a ↦
        (fun _ z ↦ postR' z) x a)}[a.2.1 = true ∧
      P a.1 (lookupEvaluation (keccakEvaluationsOfTranscript a.2.2))] ≤
      Pr{let z ← romCoins}[z.1.2 = true ∧ P z.1.1 (fun x ↦ z.2.2 (.inl x))] := by
    set J := (simulateQ HFS.romImpl X).run ∅ with hJ
    have e1 : Common.romRun2 (simulateQ Common.hInF (pure ()) >>= fun x ↦
        Common.advS2 Common.keccakPadding Common.KState.zero ((fun _ ↦ advR') x) >>= fun a ↦
          (fun _ z ↦ postR' z) x a) =
        J >>= fun p ↦ (simulateQ HFS.romImpl (postR' p.1)).run' p.2 := by
      simp only [Common.romRun2, simulateQ_pure, pure_bind, simulateQ_bind, StateT.run'_eq,
        StateT.run_bind, map_bind, hJ, X]
    rw [e1]
    have e2 : romCoins =ᵈ J >>= fun p ↦
        (fun r ↦ ((p.1.1, r.1), r.2, cmap p.2)) <$>
          (simulateQ KeccakCalls.randomOracle (V p.1.1)).run (cmap p.2) := by
      simp only [romCoins, romAdv', simulateQ_map, StateT.run_map, bind_map_left]
      have h := run_ofRHF X ∅
      rw [cmap_empty] at h
      exact (EvalDistEq.bind_left h _).trans (by rw [bind_map_left]; exact EvalDistEq.rfl)
    rw [e2.prEvent_eq]
    refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun p hp ↦ ?_
    have ht := transcriptHashes_eq_of_mem_support_gen A hp
    simp only [postR', simulateQ_map, StateT.run'_eq, StateT.run_map, prEvent_map]
    have h := (run'_toRHF (V p.1.1) p.2).prEvent_eq (fun ok ↦ ok = true ∧
      P p.1.1 (lookupEvaluation (keccakEvaluationsOfTranscript p.1.2)))
    rw [StateT.run'_eq, StateT.run'_eq, prEvent_map, prEvent_map] at h
    refine h.le.trans (prEvent_mono _ _ _ fun r hr ↦ ?_)
    have hH : lookupEvaluation (keccakEvaluationsOfTranscript p.1.2) =
        fun x ↦ cmap p.2 (.inl x) := by
      rw [ht]; funext m; rw [cmap_inl]
    rw [← hH]
    exact hr
  refine hle_coins.trans ?_
  obtain ⟨A_rom, hA_rom, hle_rom⟩ := exists_det
    (fun p ↦ (fun r ↦ ((p.1, r.1), r.2, p.2)) <$>
      (simulateQ KeccakCalls.randomOracle (V p.1)).run p.2)
    (fun z ↦ z.1.2 = true ∧ P z.1.1 (fun x ↦ z.2.2 (.inl x)))
    romAdv' Q hromAdv_wt ∅
  exact hle_rom.trans (hrom A_rom hA_rom)

/-! ## Random-permutation model experiments and soundness theorems -/

/-- RPM soundness error for `verifyCircuitWithIv`. -/
noncomputable def circuitIvRpmError (c' : Verifier.Circuit) (Q : ℕ) : ℝ≥0∞ :=
  circuitIvRomError c' Q + rpmError (Q + circuitPermCalls c')

/-- RPM soundness error for `verifyCircuitWith`. -/
noncomputable def circuitRpmError (c' : Verifier.Circuit) (Q : ℕ) : ℝ≥0∞ :=
  circuitRomError c' Q + rpmError (Q + circuitWithPermCalls c')

/-- The random-permutation knowledge-soundness experiment for `Verifier.verifyCircuitWithIv`:
an adversary `A` with access to coins, `π`, and `π⁻¹` outputs `(iv, publicInput, proof)`, and
`verifyCircuitWithIv` runs over the same random permutation `π`. -/
noncomputable def circuitIvSoundnessExperiment (c : LeanCircuit.Ir.Circuit)
    (A : OracleComp Common.RandomPermutationOracles (CircuitIvStmt × Proof)) :
    ProbComp ((CircuitIvStmt × Proof) × Bool × Common.OracleQueryLog) :=
  Common.runWithRandomPermutation do
    let (z, T) ← (simulateQ Common.loggedOracles A).run []
    let accepted ← Verifier.verifyCircuitWithIv Common.queryPermutation
      (Verifier.Circuit.ofIr c) z.1.1 z.1.2 z.2
    return (z, accepted, T)

/-- The random-permutation knowledge-soundness experiment for `Verifier.verifyCircuitWith`:
an adversary `A` with access to coins, `π`, and `π⁻¹` outputs `(publicInput, proof)`, and
`verifyCircuitWith` runs over the same random permutation `π`. -/
noncomputable def circuitSoundnessExperiment (c : LeanCircuit.Ir.Circuit)
    (A : OracleComp Common.RandomPermutationOracles (Digest256 × Proof)) :
    ProbComp ((Digest256 × Proof) × Bool × Common.OracleQueryLog) :=
  Common.runWithRandomPermutation do
    let (z, T) ← (simulateQ Common.loggedOracles A).run []
    let accepted ← Verifier.verifyCircuitWith Common.queryPermutation
      (Verifier.Circuit.ofIr c) z.1 z.2
    return (z, accepted, T)

/-- **Knowledge soundness of `Verifier.verifyCircuitWithIv` in the random-permutation model**:
for any circuit `c` in scope and any adversary `A` making at most `Q` queries to `π` and `π⁻¹`,
the verifier accepts while the straight-line extractor `circuitExtractor` fails to return a witness
satisfying `Satisfied c pi w` with probability at most `circuitIvRpmError (Circuit.ofIr c) Q`. -/
theorem circuitIv_knowledgeSoundnessRpm {c : LeanCircuit.Ir.Circuit}
    (hscope : CircuitInScope (Verifier.Circuit.ofIr c))
    {A : OracleComp Common.RandomPermutationOracles (CircuitIvStmt × Proof)} {Q : ℕ}
    (hA : Common.QueryCostAtMost A Common.permutationCallCost Q) :
    Pr{let r ← circuitIvSoundnessExperiment c A}[r.2.1 = true ∧
      ¬ ∃ w : Witness, circuitExtractor c r.1.1.2 r.2.2 r.1.2 = some w ∧
        Satisfied c r.1.1.2 w] ≤
      circuitIvRpmError (Verifier.Circuit.ofIr c) Q := by
  have heq : circuitIvSoundnessExperiment c A =
      Common.runWithRandomPermutation do
        let (z, T) ← (simulateQ Common.loggedOracles A).run []
        let ok ← simulateQ circuitKeccakOverPerm
          (verifyCircuitWithIvHash callKeccak256 callKeccakF1600
            (Verifier.Circuit.ofIr c) z.1.1 z.1.2 z.2)
        return (z, ok, T) := by
    simp only [circuitIvSoundnessExperiment, verifyCircuitWithIv_queryPermutation]
  rw [heq]
  exact rpm_soundness_transfer
    (fun z : CircuitIvStmt × Proof ↦
      verifyCircuitWithIvHash callKeccak256 callKeccakF1600
        (Verifier.Circuit.ofIr c) z.1.1 z.1.2 z.2)
    (circuitPermCalls (Verifier.Circuit.ofIr c))
    (fun z ↦ duplexVm_circuitIv _ z.1.1 z.1.2 z.2)
    (fun z ↦ isWeightBound_circuitIv _ z.1.1 z.1.2 z.2)
    (fun z H ↦ ¬ ∃ w : Witness, circuitExtractorRom c z.1.2 H z.2 = some w ∧
      Satisfied c z.1.2 w)
    (fun _ hA' ↦ circuitIv_knowledgeRom hscope hA')
    hA

/-- **Knowledge soundness of `Verifier.verifyCircuitWith` in the random-permutation model**:
for any circuit `c` in scope and any adversary `A` making at most `Q` queries to `π` and `π⁻¹`,
the verifier accepts while the straight-line extractor `circuitExtractor` fails to return a witness
satisfying `Satisfied c pi w` with probability at most `circuitRpmError (Circuit.ofIr c) Q`. -/
theorem circuit_knowledgeSoundnessRpm {c : LeanCircuit.Ir.Circuit}
    (hscope : CircuitInScope (Verifier.Circuit.ofIr c))
    {A : OracleComp Common.RandomPermutationOracles (Digest256 × Proof)} {Q : ℕ}
    (hA : Common.QueryCostAtMost A Common.permutationCallCost Q) :
    Pr{let r ← circuitSoundnessExperiment c A}[r.2.1 = true ∧
      ¬ ∃ w : Witness, circuitExtractor c r.1.1 r.2.2 r.1.2 = some w ∧
        Satisfied c r.1.1 w] ≤
      circuitRpmError (Verifier.Circuit.ofIr c) Q := by
  have heq : circuitSoundnessExperiment c A =
      Common.runWithRandomPermutation do
        let (z, T) ← (simulateQ Common.loggedOracles A).run []
        let ok ← simulateQ circuitKeccakOverPerm
          (verifyCircuitWithHash callKeccak256 callKeccakF1600
            (Verifier.Circuit.ofIr c) z.1 z.2)
        return (z, ok, T) := by
    simp only [circuitSoundnessExperiment, verifyCircuitWith_queryPermutation]
  rw [heq]
  exact rpm_soundness_transfer
    (fun z : Digest256 × Proof ↦
      verifyCircuitWithHash callKeccak256 callKeccakF1600
        (Verifier.Circuit.ofIr c) z.1 z.2)
    (circuitWithPermCalls (Verifier.Circuit.ofIr c))
    (fun z ↦ duplexVm_circuitWith _ z.1 z.2)
    (fun z ↦ isWeightBound_circuitWith _ z.1 z.2)
    (fun z H ↦ ¬ ∃ w : Witness, circuitExtractorRom c z.1 H z.2 = some w ∧
      Satisfied c z.1 w)
    (fun _ hA' ↦ circuit_knowledgeRom hscope hA')
    hA

end

end LeanCircuitFormal.Protocol
