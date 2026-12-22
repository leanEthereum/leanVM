module

public import Bridge.ProverAsm.Statement.Whir.Layout
public import Spec.Prover.Whir

/-!
# What the opening's entry points compute, on the specification

The opening's run as the specification's honest prover beside the verifier's program
(`Spec/Prover/Run.lean`'s `runFrom`, over Keccak-f[1600]):

- `pointOf μ d`: the point claim the opening receives for a column or out-of-domain claim `d`, its
  point at its block of a stack of `2^μ` cells; `ringBlock μ layout`: `q_keccak`'s block, the
  ring claim's offset.
- `openingProgram`: the verifier's ring switching then its stacked opening of the ring claim and
  the claims `rest` (`verifyExecution`'s step 7); `openingScript`: the specification's honest
  prover of the same, `ringFast` then `openingFast` (`honestScript`'s last two phases).
- `stackTree`: the stack's Merkle tree, the commitment `0` the opening's queries of level `0`
  open, of `stackWordFast`'s rows (`commit_keeping`'s, `Commit.X64.CommitPost`).
- `Follows P S sp cs`: the script `S` makes the moves of the program `P` along the run `runFrom`
  makes from the sponge `sp` and the trees `cs`, until `P` returns or rejects (`FollowsWith True`);
  `Accepts P S sp cs`: the same, and `P` never rejects (`FollowsWith False`). The deployed prover
  follows its script, not the program: where the script is accepted, it writes the bytes of the
  specification's run (the contracts state their bytes under `Accepts`). That the honest script is
  accepted is the protocol's completeness, which `lean_vm` proves and the end package discharges.
- `coordinateBasisE w`: the `w`-th `F_2`-coordinate basis element of `E`, `x^(w mod 64)` in limb
  `w / 64`, on which the ring switch tabulates its map.
-/

namespace ProverAsm.Statement.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Prover

@[expose] public section

/-! ## The claims -/

/-- **The point claim of a column or out-of-domain claim** on a stack of `2^μ` cells: a column
claim's point at its placement's block, the out-of-domain claim's point on the whole stack; the
ring claim, which the opening receives apart, has none. -/
def pointOf (μ : Nat) : ClaimDesc → StackPoint
  | .column layout c =>
    ⟨blockOff μ (layout.placement c.column).variableCount (layout.placement c.column).index,
      c.point, c.value⟩
  | .ood z v => ⟨0, z, v⟩
  | .ring .. => ⟨0, [], 0⟩

/-- `q_keccak`'s block on a stack of `2^μ` cells: the ring claim's offset. -/
def ringBlock (μ : Nat) (layout : Verifier.Layout) : Nat :=
  blockOff μ (layout.placement qkeccak).variableCount (layout.placement qkeccak).index

/-- A column or out-of-domain claim on whole blocks of a stack of `2^μ` cells, as the opening
receives them: a column claim's point of its placement's variables, at most `μ`, on a layout of
`2^μ` cells; the out-of-domain claim's point of `μ` coordinates. -/
def Sliced (μ : Nat) : ClaimDesc → Prop
  | .column layout c =>
    c.point.length = (layout.placement c.column).variableCount ∧
      (layout.placement c.column).variableCount ≤ μ ∧ layout.stackLog = μ
  | .ood z _ => z.length = μ
  | .ring .. => False

/-! ## The run -/

/-- **The verifier's ring switching and stacked opening**: ring switching on the Keccak reduction's
point and slices, then the stacked opening at the rate `2^-ρ` of the ring claim and `rest`. -/
def openingProgram (μ ρ : Nat) (layout : Verifier.Layout) (point slices : List E) (rest : List ClaimDesc) :
    VerifierProgram Unit :=
  (ringSwitch point slices).bind fun tw ↦
    verifyStackedOpening μ ρ (ringSwitchClaim layout tw.1 tw.2 :: rest.map ClaimDesc.denote)

/-- **The honest prover of the same**: `ringFast`, then `openingFast` of the ring claim and
`rest`. -/
def openingScript (μ ρ : Nat) (stack : Array K) (layout : Verifier.Layout) (point slices : List E)
    (rest : List ClaimDesc) : Script Unit :=
  (ringFast point slices).bind fun r ↦ openingFast μ ρ stack (r.claim layout :: rest)

/-- The stack's Merkle tree: the `2^(μ - 6 + ρ)` rows of `stackWordFast`. -/
def stackTree (μ ρ : Nat) (stack : List K) : Tree :=
  Id.run (buildTreeM (m := Id) keccakF1600 (μ - 6 + ρ) (Commit.X64.committedWord μ ρ stack))

/-- **The script `S` follows the program `P` up to a rejection** from the sponge `sp` and the
trees `cs`, over Keccak-f[1600], along the run `runFrom` makes: at each of `P`'s steps the script
makes the same kind of move, each query opens a tree committed so far, and the script ends where
`P` does; where `P` rejects, `onFail`. A proof-of-work search that finds no nonce ends the run. -/
def FollowsWith {α β : Type} (onFail : Prop) :
    VerifierProgram α → Option (Script β) → Sponge → List (Tree × Nat) → Prop
  | .ret _, S, _, _ => ∃ b, S = some (.ret b)
  | .fail, _, _, _ => onFail
  | .read k, S, sp, cs => (∃ x S', S = some (.send x S')) ∧
      FollowsWith onFail (k (Script.msgOf S)) (Script.afterSend S)
        (Transcript.observed sp (Script.msgOf S)) cs
  | .sample k, S, sp, cs => (∃ S', S = some (.sample S')) ∧
      FollowsWith onFail (k (Transcript.sampled sp).1) (Script.afterSample (Transcript.sampled sp).1 S)
        (Transcript.sampled sp).2 cs
  | .grind bits k, S, sp, cs => (∃ S', S = some (.grind S')) ∧
      ∀ n, Id.run (findNonceM (m := Id) keccakF1600 bits sp) = some n →
        FollowsWith onFail k (Script.afterGrind S) (Id.run (absorbNonce (m := Id) keccakF1600 sp n)).2 cs
  | .commit ht _ row k, S, sp, cs => (∃ w S', S = some (.commit w S')) ∧
      FollowsWith onFail k (Script.afterCommit S)
        (Transcript.observed (Transcript.observed sp
          (digestHalves (Id.run (buildTreeM (m := Id) keccakF1600 ht (Script.wordOf S))).root).1)
          (digestHalves (Id.run (buildTreeM (m := Id) keccakF1600 ht (Script.wordOf S))).root).2)
        (cs ++ [(Id.run (buildTreeM (m := Id) keccakF1600 ht (Script.wordOf S)), row)])
  | .query i ps k, S, sp, cs => (∃ S', S = some (.query S')) ∧ ∃ t, cs[i]? = some t ∧
      FollowsWith onFail (k (ps.map fun q ↦ t.1.word (q % 2 ^ t.1.height)))
        (Script.afterQuery (ps.map fun q ↦ t.1.word (q % 2 ^ t.1.height)) S) sp cs

/-- The script follows the program until the program returns or rejects. -/
abbrev Follows {α β : Type} : VerifierProgram α → Option (Script β) → Sponge → List (Tree × Nat) → Prop :=
  FollowsWith True

/-- **The program accepts along the script**: the script follows it and it never rejects. For the
honest script of a valid execution this is the protocol's completeness: `lean_vm` proves it
(`LeanVM.Protocol.Whir.Complete.openingComplete`, with `LeanVM.Prover.corr_ringFast` and
`corr_openingFast`, or `leanVmCompleteness`), joined by a bridging lemma of the shape: `lean_vm`'s
`Follows R H P cs` over `Commits`, each commitment the tree of its word (`buildTreeM keccakF1600`),
implies `Accepts P (some H) sp trees` for every sponge `sp`, by induction on `P`. The end package
discharges it; this package does not require `lean_vm`. -/
abbrev Accepts {α β : Type} : VerifierProgram α → Option (Script β) → Sponge → List (Tree × Nat) → Prop :=
  FollowsWith False

/-- The bytes the specification's run of `S` beside `P` writes from the sponge `sp` and the trees
`cs`, over Keccak-f[1600], or `none` if a proof-of-work search finds no nonce. -/
def runBytes {α β : Type} (P : VerifierProgram α) (S : Script β) (sp : Sponge)
    (cs : List (Tree × Nat)) : Option Bytes :=
  Id.run (runFrom (m := Id) keccakF1600 P (some S) sp cs)

/-! ## The ring switch's map -/

/-- The `w`-th `F_2`-coordinate basis element of `E`, `w < 192`: `x^(w mod 64)` in limb `w / 64`. -/
def coordinateBasisE (w : Nat) : E :=
  E.ofLimbs (if w / 64 = 0 then K.ofBits (2 ^ (w % 64)) else 0)
    (if w / 64 = 1 then K.ofBits (2 ^ (w % 64)) else 0)
    (if w / 64 = 2 then K.ofBits (2 ^ (w % 64)) else 0)

/-- The map's `192` coordinate weights: `Φ` of each coordinate basis element, `Φ` of the
challenges `f` (the first eight) and `g` (the last eight). -/
def coordinateWeights (challenges : List E) : List E :=
  (List.range 192).map fun w ↦
    ringPhi (challenges.take ringMapWidth) (challenges.drop ringMapWidth) (coordinateBasisE w)

end

end ProverAsm.Statement.Whir
