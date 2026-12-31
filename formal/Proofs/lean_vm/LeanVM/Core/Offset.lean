module

public import LeanVM.Facts.KeccakWords
import Mathlib.Data.Nat.Notation

/-!
# Instructions in offset form

The proofs read the guest's code with each operand as its frame offset `i` (the cell `g^i`) and a
`SET` immediate as its three limbs, so that no proof evaluates a power of `g`. `OffsetOf` derives each
offset-form block from the statement's block (`Spec/Data/`), and `toLeanIsaInstruction` maps it
back, the statement's instructions (`.xor (a i) (a j) (a l)`, …) once `Data.a` and `Data.k` are
unfolded.
-/

namespace LeanVM.Core

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- An instruction with frame offsets as `ℕ` and a `SET` immediate as three limbs. -/
inductive OffsetInstruction
  /-- `fp[c] = fp[a] + fp[b]`. -/
  | xor (a b c : ℕ)
  /-- `fp[c] = fp[a] · fp[b]`. -/
  | mul (a b c : ℕ)
  /-- `fp[o] = k0 + k1·y + k2·y²`, each limb a 64-bit word. -/
  | set (o k0 k1 k2 : ℕ)
  /-- `*(fp[o1]·g^o2) = fp[o3]`. -/
  | deref (o1 o2 o3 : ℕ)
  /-- If `fp[oc] ≠ 0`, `(pc, fp) := (fp[od], fp[of])`. -/
  | jump (oc od of : ℕ)
  /-- `KECCAK`: its nine message words `fp[o0], …, fp[o8]` and its four capacity cells `fp[cap + k]`
  (`k < 4`) are read, and the output words from `fp[out]` on are written, as `flags` say
  (`executeWith`). -/
  | keccak (o0 o1 o2 o3 o4 o5 o6 o7 o8 cap out : ℕ) (flags : KeccakFlags)
  deriving DecidableEq

/-- A `KECCAK`'s flags as the Lean term the generated data writes where the expected type is
`KeccakFlags`, by the names of the tables' rows: `(.mk .head .value)`, `(.mk (.packed 1) (.state (.packed 2)))`. -/
def keccakFlagsTerm (f : KeccakFlags) : String :=
  let packed := fun p ↦ s!"(.packed {p})"
  let read := match f.read with
    | 0 => ".even"
    | 1 => ".odd"
    | 2 => ".head"
    | l => packed (l.val - 3)
  let write := match f.write with
    | 0 => "(.state .even)"
    | 1 => "(.state .odd)"
    | 7 => ".two"
    | 8 => ".value"
    | w => if w.val < 7 then s!"(.state {packed (w.val - 2)})" else s!"(.cut {w.val - 9})"
  s!"(.mk {read} {write})"

/-- The padding instruction, `SET fp[0] = 0`. -/
def OffsetInstruction.padding : OffsetInstruction := .set 0 0 0 0

/-- The word of a `SET` immediate's limbs. -/
def OffsetInstruction.immediateWord (k0 k1 k2 : ℕ) : E :=
  E.ofLimbs (K.ofBits k0) (K.ofBits k1) (K.ofBits k2)

/-- The instruction of the ISA (`LeanIsaInstruction`) an offset-form instruction denotes. -/
def OffsetInstruction.toLeanIsaInstruction : OffsetInstruction → LeanIsaInstruction
  | .xor a b c => .xor (addressOfIndex a) (addressOfIndex b) (addressOfIndex c)
  | .mul a b c => .mulNative (addressOfIndex a) (addressOfIndex b) (addressOfIndex c)
  | .set o k0 k1 k2 => .setConstant (addressOfIndex o) (OffsetInstruction.immediateWord k0 k1 k2)
  | .deref o1 o2 o3 => .deref (addressOfIndex o1) (addressOfIndex o2) (addressOfIndex o3)
  | .jump oc od of => .jump (addressOfIndex oc) (addressOfIndex od) (addressOfIndex of)
  | .keccak o0 o1 o2 o3 o4 o5 o6 o7 o8 cap out flags =>
      .keccak
        #v[addressOfIndex o0, addressOfIndex o1, addressOfIndex o2, addressOfIndex o3, addressOfIndex o4,
          addressOfIndex o5, addressOfIndex o6, addressOfIndex o7, addressOfIndex o8]
        (addressOfIndex cap) (addressOfIndex out) flags

/-- The padding is the statement's: `SET fp[0] = 0`. -/
theorem OffsetInstruction.padding_toLeanIsaInstruction :
    OffsetInstruction.padding.toLeanIsaInstruction = .setConstant (LeanVM.Guest.Data.a 0) (LeanVM.Guest.Data.k 0 0 0) :=
  rfl

end

end LeanVM.Core
