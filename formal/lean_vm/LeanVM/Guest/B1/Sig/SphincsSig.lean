/-
  LeanVM.Guest.B1.Sig.SphincsSig

  What `verify_lean_sphincs`'s soundness reads off its names: the claim's cells, the signature, and
  the rows whose hinted values the signature takes, in the check and in its three `sp_layer` calls.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsRef
public import LeanVM.Guest.B1.Sig.XmssSig
public import LeanVM.Guest.B1.Sig.InterfaceP

/-!
# The signature of `verify_lean_sphincs`

The check hashes its claim's eight hinted cells (`spCs`). A canonical claim's cells
(`Node.LeanSphincsClaim.cells`) carry the key and the message, so the soundness statement asks
nothing of the cells but that they be some key's and message's.

A signature's values that the guest takes as `KeccakFree` hints are in no cell: each is the hinted
value of one `KECCAK` row (`SpSlot`): a FORS tree's secret and its path, in the check's names; a
layer's counter, its chain starts below the top digit and its path's first eight siblings, in the
names of that layer's `sp_layer` call; the top layer's last two siblings, in the check's. A chain at
its top digit takes the stream's window, which the one-time key hashes. Soundness holds for every
value that fits its row (`SpFits`, `CmdFitsG`: some row of the table where the command holds with
that value), and for every valuation of a call's names that satisfies `sp_layer`'s reference
function with the call's words (`SpLayerAt`), so a decoder may take each value from the row its
instruction ran at, and each call's names from its frame.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## Read off the names -/

/-- The claim's eight hinted cells. -/
def spCs (ρ : SphName → E) : List E := (List.range 8).map fun i => ρ (.c i)

/-- Window `w`'s value in the exponent of a FORS tree's dispatch: `fw[w]`'s arm. -/
noncomputable def spFw (ρ : SphName → E) (w : ℕ) : ℕ := logG (ρ (.fw w)) spArms

/-- Byte `j` of the randomizer's tail: `rt[j]`'s arm. -/
noncomputable def spRt (ρ : SphName → E) (j : ℕ) : ℕ := logG (ρ (.rt j)) 256

/-- The top window's byte: `wins[3]`'s arm. -/
noncomputable def spTopH (ρ : SphName → E) : ℕ := logG (ρ (.win 3)) 256

/-- The randomizer's 18 bytes: the cell `r0`, then its last two bytes from the byte table. -/
noncomputable def spRBytes (ρ : SphName → E) : List UInt8 :=
  (ρ .r0).toBytes ++ [UInt8.ofNat (spRt ρ 0), UInt8.ofNat (spRt ρ 1)]

/-! ## A layer's call -/

/-- Layer `l`'s call's argument terms (`spLayers`). -/
def spLayerArgs (l : ℕ) : List (Tm SphName) :=
  if l = 0 then [.v (.c 0), .v (.c 1), .v (.hx spK0), spLayerCell spT0, .v (.fk 6), .v (.win 0)]
  else if l = 1 then [.v (.c 0), spC1, .v (.hx spK1), spLayerCell spT1, .v (.t 0), .v (.win 1)]
  else [.v (.c 0), spC2, .v (.hx spT1), .add (nc spTreeType) (.mul (yShl 8) (.v (.hx spH3))), .v (.t 1),
    .v (.win 2)]

/-- **`ρ'` is a valuation of layer `l`'s call**: of `sp_layer`'s names, satisfying its reference
function with the call's words. -/
def SpLayerAt (rd : Reader) (ρ : SphName → E) (l : ℕ) (ρ' : XName → E) : Prop :=
  spLayerRef.params.map ρ' = (spLayerArgs l).map (Tm.eval ρ) ∧ Cmd.SatList rd ρ' spLayerRef.body ∧
    spLayerRef.rets.map (Tm.eval ρ') = [ρ (.t l), ρ (.b l)]

/-! ## The rows of the hinted values -/

/-- The signature's values the guest takes as `KeccakFree` hints, and the chains at their top
digit, which take the stream's window. -/
inductive SpSlot where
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

/-- **The value `v` fits the row of the command `c`**: some row of the table where the command's
`KECCAK` holds with the hinted value `v`. -/
def CmdFitsG {X : Type} (rd : Reader) (ρ : X → E) (c : Cmd X) (v : List UInt8) : Prop :=
  match c with
  | .keccak msgs tok outs imm flags =>
    ∃ p, p < rd.rows ∧ KeccakAt rd p (msgs.map (Tm.eval ρ)) (tok.eval ρ) (outs.map (Tm.eval ρ)) imm flags ∧
      ∃ input, keccakInput flags (cellsOf flags (msgs.map (Tm.eval ρ))) (K.ofBits imm) (rd.prev p) v =
        some input ∧ rd.out p = keccakF1600 input
  | _ => False

/-- FORS tree `ch`'s leaf row, the `start` row over its secret, in its low window's arm. -/
noncomputable def spSecretCmd (ρ : SphName → E) (ch : ℕ) : Cmd SphName :=
  (spForsLow ch (spFw ρ (2 * ch))).headD (.eq (nc 0) (nc 0))

/-- FORS tree `ch`'s node at height `z + 1`, which takes the sibling at height `z`: in the low
window's arm below `SP_FORS_HALF`, else in the high window's. -/
noncomputable def spForsSibCmd (ρ : SphName → E) (ch z : ℕ) : Cmd SphName :=
  if z < spHalf then (spForsLow ch (spFw ρ (2 * ch))).getD (z + 1) (.eq (nc 0) (nc 0))
  else (spForsHigh ch (spFw ρ (2 * ch + 1))).getD (z - spHalf) (.eq (nc 0) (nc 0))

/-- The top layer's node at height `9 + z`, which takes its sibling at height `8 + z`. -/
noncomputable def spTopSibCmd (ρ : SphName → E) (z : ℕ) : Cmd SphName :=
  (spTopArm (spTopH ρ)).getD z (.eq (nc 0) (nc 0))

/-- **A layer's values fit its call's rows**: the counter the encoding row's, a chain below its top
digit its first row's and at it the stream's window, the path's first eight siblings the window's
nodes'. -/
def SpLayerFits (rd : Reader) (ρ' : XName → E) (l : ℕ) (vals : SpSlot → List UInt8) : Prop :=
  CmdFitsG rd ρ' spEncCmd (vals (.ctr l)) ∧
    (∀ i < Sphincs.chainCount, if xDigit ρ' i = 3 then vals (.chain l i) = xEnd ρ' i
      else CmdFitsG rd ρ' (xChainCmd ρ' i) (vals (.chain l i))) ∧
    ∀ z < 8, CmdFitsG rd ρ' (spNode (xWin ρ' 0) (z + 1)) (vals (.sib l z))

/-- **The values fit their rows**: each FORS secret and sibling, each layer's values in some
valuation of its call, the top layer's last two siblings. -/
def SpFits (rd : Reader) (ρ : SphName → E) (vals : SpSlot → List UInt8) : Prop :=
  (∀ s, (vals s).length = 18) ∧
    (∀ ch < spTrees, CmdFitsG rd ρ (spSecretCmd ρ ch) (vals (.forsSecret ch)) ∧
      ∀ z < spHeight, CmdFitsG rd ρ (spForsSibCmd ρ ch z) (vals (.forsSib ch z))) ∧
    (∀ l < Sphincs.layerCount, ∃ ρ', SpLayerAt rd ρ l ρ' ∧ SpLayerFits rd ρ' l vals) ∧
    ∀ z < 2, CmdFitsG rd ρ (spTopSibCmd ρ z) (vals (.sib 2 (8 + z)))

/-- **The signature the check reads**, from the names and the hinted values. -/
noncomputable def spSigOf (ρ : SphName → E) (vals : SpSlot → List UInt8) : Sphincs.SignatureFields where
  randomizer := HashSig.ofLittleEndianBytes 18 (spRBytes ρ)
  forsOpening ch := ⟨HashSig.ofLittleEndianBytes 18 (vals (.forsSecret ch.val)),
    fun z => HashSig.ofLittleEndianBytes 18 (vals (.forsSib ch.val z.val))⟩
  layers l := ⟨Sphincs.ofBigEndianBytes 4 ((vals (.ctr l.val)).take 4),
    fun i => HashSig.ofLittleEndianBytes 18 (vals (.chain l.val i.val)),
    fun z => HashSig.ofLittleEndianBytes 18 (vals (.sib l.val z.val))⟩

/-! ## What the check establishes -/

/-- **`verify_lean_sphincs(signer, byte_bits)` is sound, inline in its loop as the statements
`seg`**: at a table reader of a small memory (`SigReader`, which the range checks of `R`'s tail and
`H_msg`'s unused byte need), its calls of `sp_layer` in its reference function's relation, the byte table at
`σ bb`, whenever `seg` holds of `σ` before `rest`, `rest` holds, the claim at the pointer `σ signer`
is the Keccak-256 of the eight cells `csOf σ`, and when those cells are a key's and a message's
(`Node.LeanSphincsClaim.cells`), every signature the check's rows fit (`Fits`) verifies the message
under the key. -/
def verify_lean_sphincs_sound_Spec (seg : List Stmt) (signer bb : V) (csOf : Val → List E)
    (Fits : Reader → Val → (SpSlot → List UInt8) → Prop)
    (sigOf : Val → (SpSlot → List UInt8) → Sphincs.SignatureFields) : Prop :=
  ∀ (C : CallRel) (rd : Reader), SigReader rd →
    (∀ args rets, C fn_idx% «sp_layer» args rets → spLayerR rd args rets) →
    ∀ (σ : Val) (rest : List Stmt) (next : Prop) (kret : List E → Prop), ByteBits rd.read (σ bb) →
      Stmt.HoldsList C rd σ (seg ++ rest) next kret →
      Stmt.HoldsList C rd σ rest next kret ∧ ClaimAt rd.read (σ signer) (Node.cellsDigest (csOf σ)) ∧
        ∀ (pk : Sphincs.PublicKey) (m : HashSig.Message), csOf σ = Node.LeanSphincsClaim.cells (pk, m) →
          ∀ vals, Fits rd σ vals → Sphincs.verifyWithKeccak pk m (sigOf σ vals).toSignature = true

end
end LeanVM.Guest.B1.Sig
