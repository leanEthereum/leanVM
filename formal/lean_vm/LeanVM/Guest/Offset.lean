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
  /-- `KECCAK`: its nine message cells `fp[m0], …, fp[m5]`, `fp[run]`, `fp[run + 1]`, `fp[b8]`,
  `imm` added to cell `2`'s high limb, and its four capacity cells `fp[cap + k]` are read, and the
  output cells from `fp[out]` on are written, as `flags` say (`executeWith`). -/
  | keccak (m0 m1 m2 m3 m4 m5 run b8 cap out imm : ℕ) (flags : KeccakFlags)
  deriving DecidableEq

/-- A `KECCAK`'s flags as the Lean term the generated data writes where the expected type is
`KeccakFlags`, the set ones only: `(.ofBits { odd := true, shift := some 3 })`. -/
def keccakFlagsTerm (f : KeccakFlags) : String :=
  let bits := [(f.odd, "odd"), (f.w0, "w0"), (f.w1, "w1"), (f.trunc, "trunc"), (f.st, "st"),
    (f.outOdd, "outOdd"), (f.kp, "kp"), (f.start, "start"), (f.chain, "chain"), (f.nodeL, "nodeL"),
    (f.nodeR, "nodeR"), (f.dig, "dig"), (f.enc, "enc")]
  let fields := (bits.filter (·.1)).map (s!"{·.2} := true") ++
    (f.shift.toList.map fun s ↦ s!"shift := some {s.val}") ++ (f.sw.toList.map fun c ↦ s!"sw := some {c.val}")
  "(.ofBits { " ++ ", ".intercalate fields ++ " })"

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
  | .keccak m0 m1 m2 m3 m4 m5 run b8 cap out imm flags =>
      .keccak #v[addressOfIndex m0, addressOfIndex m1, addressOfIndex m2, addressOfIndex m3,
          addressOfIndex m4, addressOfIndex m5] (addressOfIndex run) (addressOfIndex b8)
        (addressOfIndex cap) (addressOfIndex out) (K.ofBits imm) flags

/-- The padding is the statement's: `SET fp[0] = 0`. -/
theorem OffsetInstruction.padding_toLeanIsaInstruction :
    OffsetInstruction.padding.toLeanIsaInstruction = .setConstant (Data.a 0) (Data.k 0 0) :=
  rfl

end

end LeanVM.Guest
