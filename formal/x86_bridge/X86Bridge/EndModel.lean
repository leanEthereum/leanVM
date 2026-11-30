module

public import X86Bridge.EndOut
public import X86Bridge.EndDecode
public import X86Bridge.DecodeGuest

/-!
# `leanvm_fv_prove`'s model is `formal/`'s `fvProve`

`FvPModel.fvModel` (`formal/x86`), the value `leanvm_fv_prove`'s contract states, decodes the guest
(`compiledOf`), the input (`decodeW`), runs the node (`NodeAggModel.run` over the callees' models `Fns`) and encodes
its result. `formal/`'s `fvProve` decodes the input (`decodeInput`), aggregates and proves (`formalOut`) and encodes
(`fvProve_eq`). They agree, errors mapped by `errOf` (`fvModel_eq`), given:

* the guest: `compiledOf` of the canonical guest's bytes is some program `c`;
* the node (`NodeRel`): on every decoded input, the node's run on `c` and `formalOut` both fail or give a result
  holding `formal/`'s claims and proof (`EndOut.OutRel`);
* the input: `decodeInput` is the decoded input (`DecodeOk`), which holds where every child's point has the guest's
  number of variables (`decodeOk_of_points`). On another input `decodeInput` answers `none` (`Error::Decode`) where
  the binary refuses the child as `Error::Prove`: `formal/`'s `readProof` checks the point's length, the Rust's
  `Reader::proof` does not (`X86Bridge.Decode.decodeInput_eq`).
-/

@[expose] public section

namespace X86Bridge.EndModel

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Guest LeanVM.FvEntry
open X86.Pilot.FvPModel X86.Pilot.NodeAggModel
open X86Bridge.EndOut (errOf OutRel encodeOutput_eq)
open X86Bridge.EndDecode (inputOf decodeW_eq)

/-! ## `formal/`'s side -/

/-- The number of variables `fvProve` decodes children's points with. -/
def vars0 : Nat := Nat.log2 (bytecodeWords guestProgram).toArray.size

/-- **`formal/`'s node and proof** of a decoded input: the claims and the aggregate proof, or `none` (`Error::Prove`:
`aggregate` refuses, or a proof of work finds no nonce). -/
def formalOut (d : Input) : Option (AggregateClaims × AggregateProof) :=
  match aggregate (bytecodeWords guestProgram) (bytecodeWords guestProgram).toArray (deployedSeed guestProgram) d with
  | .ok node =>
    (guestProve (m := Id) keccakF1600 guestProgram node.statement node.witness d.logInvRate (2 ^ 64 - 1)).map
      fun proof => (node.claims, ⟨node.statement.deferredClaim.bytecodePoint, proof⟩)
  | .error _ => none

/-- **`fvProve` by parts**: decode, aggregate and prove, encode. -/
theorem fvProve_eq (input : List UInt8) (cap : Nat) :
    fvProve input cap =
      match decodeInput vars0 input with
      | none => .error .decode
      | some d =>
        match formalOut d with
        | none => .error .prove
        | some cp => LeanVM.FvEntry.encodeOutput cp.1 cp.2 cap := by
  unfold fvProve fvProveWith formalOut vars0
  dsimp only
  cases decodeInput (Nat.log2 (bytecodeWords guestProgram).toArray.size) input with
  | none => rfl
  | some d =>
    dsimp only
    cases aggregate (bytecodeWords guestProgram) (bytecodeWords guestProgram).toArray (deployedSeed guestProgram) d with
    | error e => rfl
    | ok node =>
      dsimp only
      cases guestProve (m := Id) keccakF1600 guestProgram node.statement node.witness d.logInvRate (2 ^ 64 - 1) with
      | none => rfl
      | some proof => rfl

/-! ## The obligations -/

/-- **The node's obligation**: on every input some bytes decode to, `__aggregate_with`'s model on the guest `c` fails
exactly where `formal/` does (`Error::Prove`), and otherwise holds `formal/`'s claims and proof. Only decoded inputs:
the x86 model sees a signer's key and message as their concatenated bytes, `formal/` splits the key at 16 bytes, so
over every `InputW` (one re-splitting a signer's bytes) no `F` would meet it. -/
def NodeRel (F : Fns) (c : CompiledV) : Prop :=
  ∀ (input : List UInt8) (i : InputW), decodeW input = some i →
    match run F (guestOfC c) (nodeIn (progOf c) i), formalOut (inputOf i).toInput with
    | none, none => True
    | some o, some cp => OutRel o cp.1 cp.2
    | _, _ => False

/-- `formal/`'s `decodeInput` is the binary's `decode` on `input`. -/
def DecodeOk (input : List UInt8) : Prop :=
  decodeInput vars0 input = (Decode.decodeW input).map Decode.InputW.toInput

/-- **`DecodeOk` where every child's point has `vars0` coordinates.** -/
theorem decodeOk_of_points {input : List UInt8}
    (h : ∀ i, Decode.decodeW input = some i → i.children.all (Decode.pointOk vars0) = true) : DecodeOk input := by
  unfold DecodeOk
  rw [Decode.decodeInput_eq]
  cases hd : Decode.decodeW input with
  | none => rfl
  | some i =>
    rw [Option.bind_some, Option.map_some, ite_eq_left (h i hd)]

/-! ## The model -/

/-- **`leanvm_fv_prove`'s model is `formal/`'s `fvProve`** on the canonical guest's bytes, its errors mapped. -/
theorem fvModel_eq {M : Ms} {c : CompiledV} (hG : compiledOf Decode.guestBytes = some c) (hN : NodeRel M.F c)
    {input : List UInt8} (hD : DecodeOk input) (cap : Nat) :
    (fvModel M Decode.guestBytes input cap).mapError errOf = fvProve input cap := by
  rw [fvProve_eq, hD, decodeW_eq]
  unfold fvModel
  rw [hG]
  dsimp only
  cases hdi : decodeW input with
  | none => rfl
  | some i =>
    have h := hN input i hdi
    revert h
    dsimp only [Option.map_some]
    cases run M.F (guestOfC c) (nodeIn (progOf c) i) <;> cases formalOut (inputOf i).toInput <;> intro h
    · rfl
    · exact h.elim
    · exact h.elim
    · exact encodeOutput_eq h cap

/-- The model never answers `Error::Prove` where `fvProve` does not. -/
theorem fvModel_ne_prove {M : Ms} {c : CompiledV} (hG : compiledOf Decode.guestBytes = some c) (hN : NodeRel M.F c)
    {input : List UInt8} (hD : DecodeOk input) {cap : Nat} (hne : fvProve input cap ≠ .error .prove) :
    fvModel M Decode.guestBytes input cap ≠ .error .prove := fun h => by
  rw [← fvModel_eq hG hN hD cap, h] at hne
  exact hne rfl

end X86Bridge.EndModel

end
