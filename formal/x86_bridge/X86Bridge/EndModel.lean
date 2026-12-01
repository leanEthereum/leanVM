module

public import X86Bridge.EndOut
public import X86Bridge.EndDecode
public import X86Bridge.DecodeGuest
public import X86.Cfg.EndStatement

/-!
# `leanvm_fv_prove`'s model is `formal/`'s `fvProve`

`FvPModel.fvModel` (`formal/x86`), the value `leanvm_fv_prove`'s contract states, decodes the guest
(`compiledOf`), the input (`decodeW (varsOf c)`, children's points `varsOf c` long), runs the node
(`NodeAggModel.run` over the callees' models `Fns`) and encodes its result. `formal/`'s `fvProve` decodes the input
(`decodeInput vars0`), aggregates and proves (`formalOut`) and encodes (`fvProve_eq`). They agree, errors mapped by
`errOf` (`fvModel_eq`), on every input of at most `X86.End.maxInputBytes` bytes (the end statement's deployed limit,
`X86.End.Args.inputMax`), given:

* the guest: `compiledOf` of the canonical guest's bytes is some program `c`, with `varsOf c = vars0` (both are
  discharged for the deployed guest in `EndGuest`);
* the node (`NodeRel`): on every decoded input within that limit, the node's run on `c` and `formalOut` both fail or
  give a result holding `formal/`'s claims and proof (`EndOut.OutRel`).

The decoders agree on every input (`X86Bridge.Decode.decodeInput_eq`, `EndDecode.decodeW_eq`): `formal/`'s
`readProof` and the Rust's `Reader::proof` both refuse a point whose length is not the guest's number of variables.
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

/-- **The node's obligation**: on every input some bytes of at most `X86.End.maxInputBytes` (the end statement's
deployed limit) decode to, `__aggregate_with`'s model on the guest `c` fails exactly where `formal/` does
(`Error::Prove`), and otherwise holds `formal/`'s claims and proof. Only decoded inputs:
the x86 model sees a signer's key and message as their concatenated bytes, `formal/` splits the key at 16 bytes, so
over every `InputW` (one re-splitting a signer's bytes) no `F` would meet it. -/
def NodeRel (F : Fns) (c : CompiledV) : Prop :=
  ∀ (input : List UInt8) (i : InputW), decodeW (varsOf c) input = some i → input.length ≤ X86.End.maxInputBytes →
    match run F (guestOfC c) (nodeIn (progOf c) i), formalOut (inputOf i).toInput with
    | none, none => True
    | some o, some cp => OutRel o cp.1 cp.2
    | _, _ => False

/-! ## The model -/

/-- **`leanvm_fv_prove`'s model is `formal/`'s `fvProve`** on the canonical guest's bytes, its errors mapped, on every
input within the deployed limit. -/
theorem fvModel_eq {M : Ms} {c : CompiledV} (hG : compiledOf Decode.guestBytes = some c) (hV : varsOf c = vars0)
    (hN : NodeRel M.F c) (input : List UInt8) (hlen : input.length ≤ X86.End.maxInputBytes) (cap : Nat) :
    (fvModel M Decode.guestBytes input cap).mapError errOf = fvProve input cap := by
  rw [fvProve_eq, Decode.decodeInput_eq, decodeW_eq]
  unfold fvModel
  rw [hG]
  dsimp only
  rw [hV]
  cases hdi : decodeW vars0 input with
  | none => rfl
  | some i =>
    have h := hN input i (by rw [hV]; exact hdi) hlen
    revert h
    dsimp only [Option.map_some]
    cases run M.F (guestOfC c) (nodeIn (progOf c) i) <;> cases formalOut (inputOf i).toInput <;> intro h
    · rfl
    · exact h.elim
    · exact h.elim
    · exact encodeOutput_eq h cap

/-- The model never answers `Error::Prove` where `fvProve` does not. -/
theorem fvModel_ne_prove {M : Ms} {c : CompiledV} (hG : compiledOf Decode.guestBytes = some c)
    (hV : varsOf c = vars0) (hN : NodeRel M.F c) {input : List UInt8} (hlen : input.length ≤ X86.End.maxInputBytes)
    {cap : Nat} (hne : fvProve input cap ≠ .error .prove) :
    fvModel M Decode.guestBytes input cap ≠ .error .prove := fun h => by
  rw [← fvModel_eq hG hV hN input hlen cap, h] at hne
  exact hne rfl

end X86Bridge.EndModel

end
