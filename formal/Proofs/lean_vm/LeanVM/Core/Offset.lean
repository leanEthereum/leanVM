module

public import Spec.LeanIsa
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
  /-- `*(fp[o1]·g^o2)` is the source `mode` selects, `fp[o3]` for `.cell`. -/
  | deref (o1 o2 o3 : ℕ) (mode : DerefMode)
  /-- If `fp[oc] ≠ 0`, `(pc, fp) := (fp[od], fp[of])`. -/
  | jump (oc od of : ℕ)
  /-- `KECCAK`: its nine message cells `fp[m0], …, fp[m3]`, `fp[tail + k]` (`k < 4`), `fp[b8]`, its
  four capacity cells `fp[cap + k]` and its two value slots `fp[x0]`, `fp[x0 + 1]` and `fp[x1]`,
  `fp[x1 + 1]` are read, and the output cells from `fp[out]` on are written, as `flags` say
  (`executeWith`). -/
  | keccak (m0 m1 m2 m3 tail b8 cap out x0 x1 : ℕ) (flags : KeccakFlags)
  deriving DecidableEq

/-- A `KECCAK`'s flags as the Lean term the generated data writes where the expected type is
`KeccakFlags`, the set ones only, its validity `rfl`: `(.mk { val := true, place := some 3 } rfl)`. -/
def keccakFlagsTerm (f : KeccakFlags) : String :=
  let bits := [(f.odd, "odd"), (f.outOdd, "outOdd"), (f.val, "val"), (f.state, "state"),
    (f.two, "two")]
  let fields := (bits.filter (·.1)).map (s!"{·.2} := true") ++
    (f.place.toList.map fun c ↦ s!"place := some {c.val}")
  "(.mk { " ++ ", ".intercalate fields ++ " } rfl)"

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
  | .deref o1 o2 o3 mode => .deref (addressOfIndex o1) (addressOfIndex o2) (addressOfIndex o3) mode
  | .jump oc od of => .jump (addressOfIndex oc) (addressOfIndex od) (addressOfIndex of)
  | .keccak m0 m1 m2 m3 tail b8 cap out x0 x1 flags =>
      .keccak
        (quad (addressOfIndex m0) (addressOfIndex m1) (addressOfIndex m2) (addressOfIndex m3))
        (addressOfIndex tail) (addressOfIndex b8) (addressOfIndex cap) (addressOfIndex out)
        (pair (addressOfIndex x0) (addressOfIndex x1)) flags

/-- The padding is the statement's: `SET fp[0] = 0`. -/
theorem OffsetInstruction.padding_toLeanIsaInstruction :
    OffsetInstruction.padding.toLeanIsaInstruction = .setConstant (LeanVM.Guest.Data.a 0) (LeanVM.Guest.Data.k 0 0 0) :=
  rfl

end

end LeanVM.Core
