module

public import ProverAsm.Model.Orch.UpTo

/-!
# The Keccak reduction's contract, from the Keccak GKR stage's

`Contracts.keccak` asks of `Reduction::prove` (the Keccak GKR's `Witness::from_committed` then
`Witness::prove`) that it make the Keccak phase's moves beside the verifier. This module reduces
it to the Keccak GKR stage's own end statement, `KeccakStageSpec`, which speaks of the stage alone:
its committed column, the `KECCAK` table's point and the table's claims, against the statement's
`verifyKeccak` and `keccakProve` (`keccak_of_stage`). What the orchestration adds:

* the claim it builds (`keccak_output_claim`) is the table's claims (`outputClaimOf_eq`);
* the column it passes (`q_keccak`'s window of the stack) is the witness's `qkeccak` column;
* the reduction's shape (`keccak::shape` of the `KECCAK` steps) has the table's log-height
  (`shape_nLog_eq`, `witness_keccak_nLog`).

The Keccak GKR models instantiate the two callees: `Callees.fromCommitted` by
`ProverAsm.Model.KeccakGkr.Witness.fromCommitted` and `Callees.witnessProve` by
`ProverAsm.Model.KeccakGkr.Witness.prove` with `ProverAsm.Model.KeccakGkr.Layer.proveLayer` per
layer, their `Shape`, `OutputClaim` and `Opening` being this model's field for field.

`KeccakStageUpTo` is the end statement up to the verifier's failure, which `Stages` asks: the
stage makes `keccakProve`'s moves, and follows `verifyKeccak` until it fails, ending in its opening;
`keccak_upTo_of_stage` gives `Stages.keccakMoves` and `Stages.keccakFollows` from it.
-/

namespace ProverAsm.Model.Orch

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Extraction
open LeanVM.Prover.Script (FollowsUpTo VReturns)

@[expose] public section

variable {T : Types} (C : Callees T)

/-- **The Keccak GKR stage's end statement** on `steps` steps whose committed column is `col`, at
the `KECCAK` table's point `point` and its claims `claims` (the output's bit weights and value, the
input words' weights and value): the reduction over the witness rebuilt from `col` makes the moves
of `keccakProve` beside `verifyKeccak`, at the log-height of `keccak::shape`, and opens where the
verifier's reduction does. -/
def KeccakStageSpec (steps : Nat) (col : Array K) (point : List E)
    (claims : (List E × E) × (List E × E)) : Prop :=
  let τ := (shape steps).nLog
  C.witnessProve (C.fromCommitted (shape steps) steps col) col
      ⟨point, claims.1.1, claims.1.2, C.inputWeights claims.2.1⟩ =
    (Script.alongside (verifyKeccak τ point claims.1 claims.2)
      (KeccakGkr.keccakProve (fun n ↦ col.getD n 0) (τ - 4) point claims.1 claims.2)).map openingOf

/-! ## The reduction's shape -/

/-- `keccak::shape`'s log-size is the `KECCAK` table's log-height for as many rows. -/
theorem shape_nLog_eq (n : Nat) :
    (shape n).nLog = max (LeanVM.log2Ceil n) (tableLogFloors.getD opKeccak 0) := rfl

/-- The `KECCAK` table's log-height in the layout of `buildLayout` is `keccak::shape`'s of its
rows. -/
theorem buildLayout_keccak_nLog {bytecode : List K} {logMemory : Nat} {rows : List Nat}
    {layout : LeanVM.Protocol.Verifier.Layout} (h : buildLayout bytecode logMemory rows = some layout) :
    layout.tableLogHeights.getD opKeccak 0 = (shape (rows.getD opKeccak 0)).nLog := by
  unfold buildLayout at h
  split at h
  · cases h
  · split at h
    · rename_i hc
      dsimp only at h
      cases h
      have hlen : rows.length = 6 := hc.2.2.2.2.2
      match rows, hlen with
      | [_, _, _, _, _, _], _ => rfl
    · cases h

/-- **The `KECCAK` table's log-height in a witness's layout is `keccak::shape`'s of its rows.** -/
theorem witness_keccak_nLog {prog : LeanIsaProgram} {input : PublicInput}
    {t : LeanVM.Semantics.Execution prog} {W : LeanVM.Prover.Witness}
    (h : witness? prog input t = some W) :
    W.layout.tableLogHeights.getD opKeccak 0 = (shape (W.rows.getD opKeccak 0)).nLog := by
  unfold witness? at h
  split at h
  · dsimp only at h
    split at h
    · split at h
      · obtain ⟨layout, hl, rfl⟩ := Option.map_eq_some_iff.1 h
        exact buildLayout_keccak_nLog hl
      · cases h
    · cases h
  · cases h

/-! ## The contract -/

/-- **`Contracts.keccak` from the Keccak GKR stage's end statement**: if the witness build passes
the witness's `qkeccak` column as `q_keccak`, and the reduction's data are `keccak::shape` of the
`KECCAK` table's rows, then the stage's end statement at the values the honest run reaches gives
the orchestration's contract on `Reduction::prove`. -/
theorem keccak_of_stage {W : LeanVM.Prover.Witness} {w : Witness T} {steps : Nat}
    (hq : qKeccakOf w = W.cols.getD qkeccak #[])
    (hr : w.keccakReduction = ⟨shape steps, steps⟩)
    (hτ : W.layout.tableLogHeights.getD opKeccak 0 = (shape steps).nLog)
    (hshape : ∀ b, (busPhase W).Returns b → ∀ xi ev, (tableRest W.layout W.cols b xi).Returns ev →
      TableShape W.layout ev)
    (hstage : ∀ b, (busPhase W).Returns b → ∀ xi ev, (tableRest W.layout W.cols b xi).Returns ev →
      ∀ zs, KeccakStageSpec C steps (W.cols.getD qkeccak #[]) (ev.getD opKeccak ([], [])).1
        (keccakClaimsAt ev zs)) :
    ∀ b, (busPhase W).Returns b → ∀ xi ev, (tableRest W.layout W.cols b xi).Returns ev →
      ∀ zs, w.keccakReduction.prove C (qKeccakOf w) (outputClaimOf C zs (claimsOf ev)) =
        (keccakRest W.layout W.cols ev zs).map openingOf := by
  intro b hb xi ev hev zs
  have hs := hstage b hb xi ev hev zs
  unfold KeccakStageSpec at hs
  rw [outputClaimOf_eq C W.layout ev (hshape b hb xi ev hev) zs, hr, hq]
  unfold keccakRest
  rw [hτ]
  exact hs

/-! ## Up to the verifier's failure -/

/-- **The Keccak GKR stage's end statement up to the verifier's failure**, on `steps` steps whose
committed column is `col`, at the `KECCAK` table's point `point` and its claims `claims`: the
reduction over the witness rebuilt from `col`, its result forgotten, is `keccakProve`, and it makes
the moves `verifyKeccak` reads until it fails, ending in the verifier's opening. -/
def KeccakStageUpTo (steps : Nat) (col : Array K) (point : List E)
    (claims : (List E × E) × (List E × E)) : Prop :=
  let τ := (shape steps).nLog
  let M := C.witnessProve (C.fromCommitted (shape steps) steps col) col
    ⟨point, claims.1.1, claims.1.2, C.inputWeights claims.2.1⟩
  M.map (fun _ ↦ ()) =
      KeccakGkr.keccakProve (fun n ↦ col.getD n 0) (τ - 4) point claims.1 claims.2 ∧
    FollowsUpTo (fun k o ↦ o = openingOf k) (verifyKeccak τ point claims.1 claims.2) M

/-- **`Stages.keccakMoves` and `Stages.keccakFollows` from the Keccak GKR stage's end statement**
up to the verifier's failure, as `keccak_of_stage`. -/
theorem keccak_upTo_of_stage {W : LeanVM.Prover.Witness} {w : Witness T} {steps : Nat}
    (hq : qKeccakOf w = W.cols.getD qkeccak #[])
    (hr : w.keccakReduction = ⟨shape steps, steps⟩)
    (hτ : W.layout.tableLogHeights.getD opKeccak 0 = (shape steps).nLog)
    (hshape : ∀ b, VReturns (verifyBusBalance W.layout) b → ∀ xi ev,
      VReturns (tableVerifier W.layout b xi) ev → TableShape W.layout ev)
    (hstage : ∀ b, VReturns (verifyBusBalance W.layout) b → ∀ xi ev,
      VReturns (tableVerifier W.layout b xi) ev →
      ∀ zs, KeccakStageUpTo C steps (W.cols.getD qkeccak #[]) (ev.getD opKeccak ([], [])).1
        (keccakClaimsAt ev zs)) :
    (∀ b, VReturns (verifyBusBalance W.layout) b → ∀ xi ev,
      VReturns (tableVerifier W.layout b xi) ev → ∀ zs,
        (w.keccakReduction.prove C (qKeccakOf w) (outputClaimOf C zs (claimsOf ev))).map
          (fun _ ↦ ()) = keccakHonest W.layout W.cols ev zs) ∧
    (∀ b, VReturns (verifyBusBalance W.layout) b → ∀ xi ev,
      VReturns (tableVerifier W.layout b xi) ev → ∀ zs,
        FollowsUpTo (fun k o ↦ o = openingOf k) (keccakVerifier W.layout ev zs)
          (w.keccakReduction.prove C (qKeccakOf w) (outputClaimOf C zs (claimsOf ev)))) := by
  constructor
  all_goals
    intro b hb xi ev hev zs
    obtain ⟨hm, hf⟩ := hstage b hb xi ev hev zs
    rw [outputClaimOf_eq C W.layout ev (hshape b hb xi ev hev) zs, hr, hq]
  · unfold keccakHonest
    rw [hτ]
    exact hm
  · unfold keccakVerifier
    rw [hτ]
    exact hf

end

end ProverAsm.Model.Orch
