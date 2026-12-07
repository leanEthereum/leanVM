module

public import Statement.LeanIsa
import Mathlib.Data.Nat.Notation

/-!
# Instructions in offset form

The proofs read the guest's code with each operand as its frame offset `i` (the cell `g^i`) and a
`SET` immediate as its two limbs, so that no proof evaluates a power of `g`. `OffsetOf` derives each
offset-form block from the statement's block (`Statement/Data/`), and `toLeanIsaInstruction` maps it
back, the statement's instructions (`.xor (a i) (a j) (a l)`, …) once `Data.a` and `Data.k` are
unfolded.
-/

namespace LeanVM.Guest

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- An instruction with frame offsets as `ℕ` and a `SET` immediate as two limbs. -/
inductive OffsetInstruction
  /-- `fp[c] = fp[a] + fp[b]`. -/
  | xor (a b c : ℕ)
  /-- `fp[c] = fp[a] · fp[b]`. -/
  | mul (a b c : ℕ)
  /-- `fp[o] = k0 + k1·y`, each limb a 64-bit word. -/
  | set (o k0 k1 : ℕ)
  /-- `*(fp[o1]·g^o2)` is the source `mode` selects, `fp[o3]` for `.cell`. -/
  | deref (o1 o2 o3 : ℕ) (mode : DerefMode)
  /-- If `fp[oc] ≠ 0`, `(pc, fp) := (fp[od], fp[of])`. -/
  | jump (oc od of : ℕ)
  /-- `KECCAK`: the thirteen cells `fp[m0], …, fp[m3]`, `fp[tail + k]` (`k < 4`), `fp[b8]`,
  `fp[cap + k]` (`k < 4`), in that order, hold a Keccak state in the layout `inOdd`, and the
  cells `fp[out + k]` (`k < outCells.cellCount`) hold the first `outCells.cellCount` of the
  thirteen cells of its Keccak-f[1600] in the layout `outOdd` (`KeccakCellsRelation`). -/
  | keccak (m0 m1 m2 m3 tail b8 cap out : ℕ) (inOdd outOdd : Bool) (outCells : KeccakOutputCells)
  deriving DecidableEq

/-- The padding instruction, `SET fp[0] = 0`. -/
def OffsetInstruction.padding : OffsetInstruction := .set 0 0 0

/-- The word of a `SET` immediate's limbs. -/
def OffsetInstruction.immediateWord (k0 k1 : ℕ) : E := E.ofLimbs (K.ofBits k0) (K.ofBits k1)

/-- The instruction of the ISA (`LeanIsaInstruction`) an offset-form instruction denotes. -/
def OffsetInstruction.toLeanIsaInstruction : OffsetInstruction → LeanIsaInstruction
  | .xor a b c => .xor (addressOfIndex a) (addressOfIndex b) (addressOfIndex c)
  | .mul a b c => .mulNative (addressOfIndex a) (addressOfIndex b) (addressOfIndex c)
  | .set o k0 k1 => .setConstant (addressOfIndex o) (OffsetInstruction.immediateWord k0 k1)
  | .deref o1 o2 o3 mode => .deref (addressOfIndex o1) (addressOfIndex o2) (addressOfIndex o3) mode
  | .jump oc od of => .jump (addressOfIndex oc) (addressOfIndex od) (addressOfIndex of)
  | .keccak m0 m1 m2 m3 tail b8 cap out inOdd outOdd outCells =>
      .keccak (quad (addressOfIndex m0) (addressOfIndex m1) (addressOfIndex m2) (addressOfIndex m3))
          (addressOfIndex tail) (addressOfIndex b8) (addressOfIndex cap) (addressOfIndex out)
        inOdd outOdd outCells

/-- The padding is the statement's: `SET fp[0] = 0`. -/
theorem OffsetInstruction.padding_toLeanIsaInstruction :
    OffsetInstruction.padding.toLeanIsaInstruction = .setConstant (Data.a 0) (Data.k 0 0) :=
  rfl

end

end LeanVM.Guest
