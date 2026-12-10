/-
  LeanVM.Guest.B1.Sig.SphincsSig

  What `verify_lean_sphincs`'s soundness reads off its names: the claim's cells, the signature, and
  the rows whose hinted values the signature takes, in the check and in its three `sp_layer` calls.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsRef
public import LeanVM.Guest.B1.Sig.Codeword
public import LeanVM.Guest.B1.Sig.InterfaceP

/-!
# The signature of `verify_lean_sphincs`

The check hashes its claim's eight hinted cells (`spCs`). A canonical claim's cells
(`Node.LeanSphincsClaim.cells`) carry the key and the message, so the soundness statement asks
nothing of the cells but that they be some key's and message's.

Every value of a signature is the hinted value of one `KECCAK` row (`SpSlot`, `CmdFits`): `R` the
digest's (`dig`); a FORS tree's secret its leaf's (`start`) and its siblings its nodes', in the
check's names; a layer's counter its encoding's (`enc`) and its chains' values their first steps'
(`start`), in the names of that layer's `sp_layer` call; a layer's path siblings its nodes', in the
check's names. A chain at its top digit has no row: its value is its end, the stream's window,
which the one-time key hashes. Soundness holds for every value that fits its row, and for every
valuation of a call's names that satisfies `sp_layer`'s reference function with the call's words
(`SpLayerAt`), so a decoder may take each value from the step its instruction ran at
(`Execution.keccakFreeAt`), and each call's names from its frame.

The signature is those values' bytes in the statement's layout (`spSigBytes`, `Sphincs.verifyBytes`):
`R`, per FORS tree its secret then its path, then per layer from the bottom up its counter (the
`enc` row's hinted value's first four bytes), its 36 chain values and its path.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-! ## Read off the names -/

/-- The claim's eight hinted cells. -/
def spCs (ρ : SphName → E) : List E := (List.range 8).map fun i => ρ (.c i)

/-- FORS window `i`'s arm: tree `i / 2`'s half `i mod 2`. -/
noncomputable def spFwArm (ρ : SphName → E) (i : ℕ) : ℕ := logG (ρ (.fw i)) spArms

/-- The index windows' arms: a byte, `32`, `8`, a byte, a byte. -/
def spWinArms (j : ℕ) : ℕ := if j = 1 then 32 else if j = 2 then 8 else 256

/-- Index window `j`'s arm. -/
noncomputable def spWinArm (ρ : SphName → E) (j : ℕ) : ℕ := logG (ρ (.win j)) (spWinArms j)

/-- In a layer's call, group `g`'s byte: the arm its dispatch takes. -/
noncomputable def spGrpArm (ρ' : LName → E) (g : ℕ) : ℕ := logG (ρ' (.grp g)) 256

/-- In a layer's call, chain `i`'s digit: its group's byte's high digit at `i` even, else its low. -/
noncomputable def spDigit (ρ' : LName → E) (i : ℕ) : ℕ :=
  if i % 2 = 0 then spGrpArm ρ' (i / 2) / 16 else spGrpArm ρ' (i / 2) % 16

/-- In a layer's call, chain `i`'s end: the stream's window at byte `40 + 18 i`. -/
def spEnd (ρ' : LName → E) (i : ℕ) : List UInt8 :=
  let m := (48 + 18 * i) / 16 - 3
  streamWindow ⟨i % 8, Nat.mod_lt _ (by decide)⟩ ((spSt m).eval ρ') ((spSt (m + 1)).eval ρ')

/-! ## A layer's call -/

/-- **`ρ'` is a valuation of layer `l`'s call**: of `sp_layer`'s names, satisfying its reference
function with the call's words. -/
def SpLayerAt (rd : Reader) (ρ : SphName → E) (l : ℕ) (ρ' : LName → E) : Prop :=
  spLayerRef.params.map ρ' = (spLayerArgs l).map (Tm.eval ρ) ∧ Cmd.SatList rd ρ' spLayerRef.body ∧
    spLayerRef.rets.map (Tm.eval ρ') = [ρ (.t l 0), ρ (.t l 1)]

/-! ## The rows of the hinted values -/

/-- A signature's values, each the hinted value of one `KECCAK` row but a chain's at its top digit. -/
inductive SpSlot where
  /-- `R`, the digest's. -/
  | rand
  /-- FORS tree `ch`'s secret. -/
  | forsSecret (ch : ℕ)
  /-- FORS tree `ch`'s sibling at height `z`. -/
  | forsSib (ch z : ℕ)
  /-- Layer `l`'s counter: the hinted value's first four bytes. -/
  | ctr (l : ℕ)
  /-- Layer `l`'s chain `i`. -/
  | chain (l i : ℕ)
  /-- Layer `l`'s sibling at height `z`. -/
  | sib (l z : ℕ)
  deriving DecidableEq

/-- No command: what a path past its rows names. -/
abbrev noCmd {X : Type} : Cmd X := .eq (kn 0) (kn 0)

/-- FORS tree `ch`'s leaf row, the `start` row over its secret, in its low window's arm. -/
noncomputable def spSecretCmd (ρ : SphName → E) (ch : ℕ) : Cmd SphName :=
  (spForsLow ch (spFwArm ρ (2 * ch))).headD noCmd

/-- FORS tree `ch`'s node at height `z + 1`, which takes the sibling at height `z`: in the low
window's arm below `SP_FORS_HALF`, else in the high window's. -/
noncomputable def spForsSibCmd (ρ : SphName → E) (ch z : ℕ) : Cmd SphName :=
  if z < spHalf then (spForsLow ch (spFwArm ρ (2 * ch))).getD (z + 1) noCmd
  else (spForsHigh ch (spFwArm ρ (2 * ch + 1))).getD (z - spHalf) noCmd

/-- The top layer's window holding its level `z + 1`. -/
def spTopWin (z : ℕ) : ℕ := if z < 3 then 0 else if z < 11 then 1 else 2

/-- Layer `l`'s node at height `z + 1`, which takes the sibling at height `z`, in its window's arm. -/
noncomputable def spPathCmd (ρ : SphName → E) (l z : ℕ) : Cmd SphName :=
  if l < 2 then (spWindow l (spLowCell l) 0 5 false (spWinArm ρ l % 32)).getD z noCmd
  else
    let w := spTopWin z
    (spWindow 2 (spTopCell w) (spTopLo w) (spTopN w) (w == 2) (spWinArm ρ (w + 2) % 2 ^ spTopN w)).getD
      (z - spTopLo w) noCmd

/-- In a layer's call, chain `i`'s first row in its group's arm: the `start` row taking its value. -/
noncomputable def spChainCmd (ρ' : LName → E) (i : ℕ) : Cmd LName :=
  (spChain i (spGrpArm ρ' (i / 2)) (spDigit ρ' i)).headD noCmd

/-- **A layer's values fit its call's rows**: the counter the encoding's, a chain below its top
digit its first row's, at it the chain's end. -/
def SpLayerFits (ρ' : LName → E) (l : ℕ) (vals : SpSlot → Vector UInt8 18) : Prop :=
  CmdFits ρ' spEncCmd (vals (.ctr l)) ∧
    ∀ i < Sphincs.chainCount, if spDigit ρ' i = 15 then (vals (.chain l i)).toList = spEnd ρ' i
      else CmdFits ρ' (spChainCmd ρ' i) (vals (.chain l i))

/-- **The values fit their rows**: `R`, each FORS secret and sibling, each layer's values in some
valuation of its call, each layer's path. -/
def SpFits (rd : Reader) (ρ : SphName → E) (vals : SpSlot → Vector UInt8 18) : Prop :=
  CmdFits ρ spDigCmd (vals .rand) ∧
    (∀ ch < spTrees, CmdFits ρ (spSecretCmd ρ ch) (vals (.forsSecret ch)) ∧
      ∀ z < spHeight, CmdFits ρ (spForsSibCmd ρ ch z) (vals (.forsSib ch z))) ∧
    (∀ l < 3, ∃ ρ', SpLayerAt rd ρ l ρ' ∧ SpLayerFits ρ' l vals) ∧
    ∀ l < 3, ∀ z < Sphincs.layerHeights.getD l 0, CmdFits ρ (spPathCmd ρ l z) (vals (.sib l z))

/-- **The signature's bytes**, in the statement's layout: `R`; per FORS tree its secret and its
path; per layer its counter, its chains and its path. -/
def spSigBytes (vals : SpSlot → Vector UInt8 18) : List UInt8 :=
  (vals .rand).toList ++
    (List.range spTrees).flatMap (fun ch => (vals (.forsSecret ch)).toList ++
      (List.range spHeight).flatMap fun z => (vals (.forsSib ch z)).toList) ++
    (List.range 3).flatMap fun l => (vals (.ctr l)).toList.take 4 ++
      (List.range Sphincs.chainCount).flatMap (fun i => (vals (.chain l i)).toList) ++
      (List.range (Sphincs.layerHeights.getD l 0)).flatMap fun z => (vals (.sib l z)).toList

/-- **The signature the check reads**, from the hinted values. -/
def spSigOf (vals : SpSlot → Vector UInt8 18) : Sphincs.Signature := .ofBytes (spSigBytes vals)

/-! ## What the check establishes -/

/-- **`verify_lean_sphincs(signer)` is sound, inline in its loop as the statements `seg`**: with its
calls of `sp_layer` in its reference function's relation, whenever `seg` holds of `σ` before `rest`,
`rest` holds, the claim at the pointer `σ signer` is the Keccak-256 of the eight cells `csOf σ`, and
when those cells are a key's and a message's (`Node.LeanSphincsClaim.cells`), every signature whose
values fit the check's rows (`Fits`) verifies the message under the key. -/
def verify_lean_sphincs_sound_Spec (seg : List Stmt) (signer : V) (csOf : Val → List E)
    (Fits : Reader → Val → (SpSlot → Vector UInt8 18) → Prop)
    (sigOf : (SpSlot → Vector UInt8 18) → Sphincs.Signature) : Prop :=
  ∀ (C : CallRel) (rd : Reader), (∀ args rets, C fn_idx% «sp_layer» args rets → spLayerR rd args rets) →
    ∀ (σ : Val) (rest : List Stmt) (next : Prop) (kret : List E → Prop),
      Stmt.HoldsList C rd σ (seg ++ rest) next kret →
      Stmt.HoldsList C rd σ rest next kret ∧ ClaimAt rd (σ signer) (Node.cellsDigest (csOf σ)) ∧
        ∀ (pk : Sphincs.PublicKey) (m : HashSig.Message), csOf σ = Node.LeanSphincsClaim.cells (pk, m) →
          ∀ vals, Fits rd σ vals → Sphincs.verifyWithKeccak pk m (sigOf vals) = true

end
end LeanVM.Guest.B1.Sig
