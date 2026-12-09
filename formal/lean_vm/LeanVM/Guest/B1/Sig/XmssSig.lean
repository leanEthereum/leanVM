/-
  LeanVM.Guest.B1.Sig.XmssSig

  What `verify_lean_xmss`'s soundness reads off its names: the claim's cells, the signature, and
  the rows whose hinted values the signature takes.
-/

module

public import LeanVM.Guest.B1.Sig.XmssRef
public import LeanVM.Guest.B1.Sig.Codeword
public import Statement.LeanVmGuest

/-!
# The claim's cells and the signature of `verify_lean_xmss`

The check reads its claim's eight hinted cells (`xCs`). A canonical claim's cells
(`LeanXmssClaim.cells`) hold the key's parameter in cells `0` and `1` and the root in cells `3` and
`4` at byte `4` (`xRootBytes`), where the path's top node writes it.

A signature's values that the guest takes as `KeccakFree` hints are in no cell: each is the hinted
value of one `KECCAK` row (`XSlot`: the randomizer, the start of each chain not at its top digit,
each sibling of the path). Soundness holds for every value that fits its row (`CmdFits`: some row
of the table where the command holds with that value), so a decoder may take each value from the
row its instruction ran at. A chain at digit `3` takes the stream's window, which the one-time key
hashes.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## Read off the names -/

/-- The claim's eight hinted cells. -/
def xCs (ρ : XName → E) : List E := (List.range 8).map fun i => ρ (.c i)

/-- Group `g`'s byte: the arm its dispatch takes. -/
noncomputable def xArm (ρ : XName → E) (g : ℕ) : ℕ := logG (ρ (.grp g)) 256

/-- Window `w`'s bits: the arm its dispatch takes. -/
noncomputable def xWin (ρ : XName → E) (w : ℕ) : ℕ := logG (ρ (.win w)) 256

/-- The leaf index the windows spell. -/
noncomputable def xIdx (ρ : XName → E) : ℕ :=
  xWin ρ 0 + 2 ^ 8 * xWin ρ 1 + 2 ^ 16 * xWin ρ 2 + 2 ^ 24 * xWin ρ 3

/-- Chain `i`'s digit: digit `i mod 4` of its group's byte, most significant first. -/
noncomputable def xDigit (ρ : XName → E) (i : ℕ) : ℕ := byteDigit (xArm ρ (i / 4)) (i % 4)

/-- Chain `i`'s first stream cell: its end lies at byte `40 + 18 i` of the stream, at byte
`2 (i mod 8)` of the stream's cells `m` and `m + 1`. -/
def xEndCell (i : ℕ) : ℕ := (48 + 18 * i) / 16 - 3

/-- Chain `i`'s end, the stream's window. -/
def xEnd (ρ : XName → E) (i : ℕ) : List UInt8 :=
  streamWindow ⟨i % 8, Nat.mod_lt _ (by decide)⟩ (ρ (.st (xEndCell i))) (ρ (.st (xEndCell i + 1)))

theorem byteDigit_lt (v j : ℕ) : byteDigit v j < 4 := Nat.mod_lt _ (by decide)

theorem digitSum4_le (v : ℕ) : digitSum4 v ≤ 12 := by
  unfold digitSum4 byteDigit; omega

theorem length_xEnd (ρ : XName → E) (i : ℕ) : (xEnd ρ i).length = 18 := by
  simp [xEnd, streamWindow, E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
  omega

/-- The key's root: cells `3` and `4` from byte `4`. -/
def xRootBytes (ρ : XName → E) : List UInt8 := streamWindow 2 (ρ (.c 3)) (ρ (.c 4))

/-! ## The rows of the hinted values -/

/-- The signature's values the guest takes as `KeccakFree` hints. -/
inductive XSlot where
  | rand
  | chain (i : ℕ)
  | sib (z : ℕ)
  deriving DecidableEq

/-- The digest's row (its `dig` row): the randomizer's. -/
abbrev xRandCmd : Cmd XName := xDigCmd

/-- Chain `i`'s first row in its group's arm: the `start` row taking its value. -/
noncomputable def xChainCmd (ρ : XName → E) (i : ℕ) : Cmd XName :=
  let k := xArm ρ (i / 4)
  (lxChain (i / 4) k (tokStart k (i % 4)) i (byteDigit k (i % 4))).headD (.eq (kc 0) (kc 0))

/-- The path's node `z`, at level `z mod 8` of window `z / 8` in its arm: the row taking the
sibling. -/
noncomputable def xNodeCmd (ρ : XName → E) (z : ℕ) : Cmd XName := xNode (z / 8) (xWin ρ (z / 8)) (z % 8)

/-- **The value `v` fits the row of the command `c`**: some row of the table where the command's
`KECCAK` holds with the hinted value `v`. -/
def CmdFits (rd : Reader) (ρ : XName → E) (c : Cmd XName) (v : List UInt8) : Prop :=
  match c with
  | .keccak msgs tok outs imm flags =>
    ∃ p, p < rd.rows ∧ KeccakAt rd p (msgs.map (Tm.eval ρ)) (tok.eval ρ) (outs.map (Tm.eval ρ)) imm flags ∧
      ∃ input, keccakInput flags (cellsOf flags (msgs.map (Tm.eval ρ))) (K.ofBits imm) (rd.prev p) v =
        some input ∧ rd.out p = keccakF1600 input
  | _ => False

/-- **The values fit their rows**: the randomizer, each chain below its top digit, each sibling. -/
def XFits (rd : Reader) (ρ : XName → E) (vals : XSlot → List UInt8) : Prop :=
  (∀ s, (vals s).length = 18) ∧ CmdFits rd ρ xRandCmd (vals .rand) ∧
    (∀ i < LeanXmss.chainCount, xDigit ρ i ≠ 3 → CmdFits rd ρ (xChainCmd ρ i) (vals (.chain i))) ∧
    ∀ z < LeanXmss.logLifetime, CmdFits rd ρ (xNodeCmd ρ z) (vals (.sib z))

/-- **The signature the check reads**, from the names and the hinted values. -/
noncomputable def xSigOf (ρ : XName → E) (vals : XSlot → List UInt8) : LeanXmss.SignatureFields :=
  ⟨⟨xIdx ρ % LeanXmss.lifetime, Nat.mod_lt _ (by decide)⟩,
    HashSig.ofLittleEndianBytes 18 (vals .rand),
    fun i => HashSig.ofLittleEndianBytes 18
      (if xDigit ρ i.val = 3 then xEnd ρ i.val else vals (.chain i.val)),
    fun z => HashSig.ofLittleEndianBytes 18 (vals (.sib z.val))⟩

/-! ## What the check establishes -/

/-- **The two words at `p` are the claim `c`'s cells.** -/
def XClaimAt (rd : K → Option E) (p : E) (c : Node.Claim) : Prop :=
  LoadHolds rd p 0 ((digestCells c).getD 0 0) ∧ LoadHolds rd p 1 ((digestCells c).getD 1 0)

/-- **`verify_lean_xmss(signer)` is sound, inline in its loop as the statements `seg`**: at a table
reader, whenever `seg` holds of `σ` before `rest`, `rest` holds, the claim at the pointer `σ signer` is
the Keccak-256 of the eight cells `csOf σ`, and when those cells are a key's and a message's
(`Node.LeanXmssClaim.cells`), every signature the check's rows fit (`Fits`) verifies the message under the
key. -/
def verify_lean_xmss_sound_Spec (seg : List Stmt) (signer : V) (csOf : Val → List E)
    (Fits : Reader → Val → (XSlot → List UInt8) → Prop)
    (sigOf : Val → (XSlot → List UInt8) → LeanXmss.SignatureFields) : Prop :=
  ∀ (C : CallRel) (rd : Reader), rd.free = false → rd.rows ≤ 2 ^ 30 → ∀ (σ : Val) (rest : List Stmt)
    (next : Prop) (kret : List E → Prop), Stmt.HoldsList C rd σ (seg ++ rest) next kret →
      Stmt.HoldsList C rd σ rest next kret ∧
        XClaimAt rd (σ signer) (keccak256 ((csOf σ).flatMap E.toBytes)) ∧
        ∀ (pk : LeanXmss.PublicKey) (m : HashSig.Message), csOf σ = Node.LeanXmssClaim.cells (pk, m) →
          ∀ vals, Fits rd σ vals → LeanXmss.verifyWithKeccak pk m (sigOf σ vals).toSignature = true

end
end LeanVM.Guest.B1.Sig
