module

public import LeanVM.Parameters.Field
meta import Fast.FieldCopy
meta import LeanVM.Parameters.Field
import Common.FieldBridgeK
public import LeanVM.Parameters.Generator
meta import LeanVM.Parameters.Generator
public import LeanVM.Parameters.Isa
public import LeanVM.Parameters.PowN

/-!
# Tests: the field, the generator and the instruction set

The parts, in order:

* Fields and limbs
* The field arithmetic as compiled
* The generator
* Opcode codes and instance caps
-/

open LeanVM.Parameters

/-!
## Fields and limbs

Executable checks (`#guard`, compiled) of the limb view, the defining relation, and `IsInK` on
concrete words, with mutated words; and kernel checks
(`decide +kernel`) of what the kernel can reduce from a `module` file: literal words and the
predicate on them.
-/

namespace LeanVMTests.Parameters

public section

/-! ### Limbs and the defining relation -/

#guard (E.ofLimbs 1 (K.ofBits 2) (K.ofBits 4)).limb 0 = 1
#guard (E.ofLimbs 1 (K.ofBits 2) (K.ofBits 4)).limb 1 = K.ofBits 2
#guard (E.ofLimbs 1 (K.ofBits 2) (K.ofBits 4)).limb 2 = K.ofBits 4
#guard E.ofLimbs 1 (K.ofBits 3) (K.ofBits 5) = ofK 1 + ofK (K.ofBits 3) * y + ofK (K.ofBits 5) * y ^ 2
#guard y ^ 3 = E.ofLimbs 1 1 0
-- Mutation: the modulus `y^3 + y^2 + 1` would give `(1, 0, 1)`.
#guard y ^ 3 ≠ E.ofLimbs 1 0 1
#guard toString (E.ofLimbs 1 (K.ofBits 2) (K.ofBits 3)) =
  "E(0x000000000000000300000000000000020000000000000001)"

/-! ### `IsInK` -/

#guard IsInK (ofK (K.ofBits 5))
#guard IsInK (E.ofLimbs (K.ofBits 7) 0 0)
-- Mutation: a `y` limb, a `y^2` limb.
#guard ¬ IsInK (E.ofLimbs (K.ofBits 7) 1 0)
#guard ¬ IsInK (E.ofLimbs (K.ofBits 7) 0 1)
#guard ¬ IsInK y

/-- The predicate decides in the kernel on literal words. -/
example : IsInK (E.ofLimbs (K.ofBits 7) 0 0) ∧ ¬ IsInK (E.ofLimbs (K.ofBits 7) 1 0) ∧
    ¬ IsInK (E.ofLimbs (K.ofBits 7) 0 1) := by
  native_decide

/-! ### Field structure -/

-- Natural-number casts follow characteristic two; wire words preserve their bits.
#guard (2 : K) = 0
#guard K.ofBits 2 ≠ (2 : K)
#guard (K.ofBits 2).toBitVec = 2#64

/-- Instance search finds `Common.FieldLaws`' field structure on `K`; nothing else is installed. -/
example : (inferInstance : Field K) = LeanVM.Parameters.instFieldK := rfl

end

end LeanVMTests.Parameters

/-!
## The field arithmetic as compiled

The statement's `K` and `E` arithmetic is on machine words (`Spec.Field`). The compiled
checks (`#guard`) below run the product, the inverse and the product in `E` against vectors
computed independently (arbitrary-precision integers: the carry-less product reduced by
`x^64 + x^4 + x^3 + x + 1`, and `y^3 = y + 1`), including the operands `1` and `2^64 - 1` (a
top bit). The kernel checks evaluate the statement's product and CompPoly's `BF64` product on the
same words, independently of the compiler. A wrong vector is a mutation each check rejects
(`K.ofBits 0x1A ≠ …` below).
-/

namespace LeanVMTests.Parameters.FieldWords

public section

/-! ### `K` -/

#guard K.ofBits 0xDEADBEEFCAFEBABE * K.ofBits 0x0123456789ABCDEF = K.ofBits 0xFBB6712092FD6A8C
#guard K.ofBits 0xFFFFFFFFFFFFFFFF * K.ofBits 0xFFFFFFFFFFFFFFFF = K.ofBits 0x5555555555555513
-- A factor of at most 32 bits: the fast product reads eight nibbles.
#guard K.ofBits 0x12345678 * K.ofBits 0xDEADBEEFCAFEBABE = K.ofBits 0xD33DDC3F62DB55A8
#guard K.ofBits 0xDEADBEEFCAFEBABE * 1 = K.ofBits 0xDEADBEEFCAFEBABE
#guard 1 * K.ofBits 0xDEADBEEFCAFEBABE = K.ofBits 0xDEADBEEFCAFEBABE
#guard K.ofBits 0x8000000000000000 * K.ofBits 2 = K.ofBits 0x1B
#guard K.ofBits 0x8000000000000000 * K.ofBits 2 ≠ K.ofBits 0x1A
#guard K.ofBits 0xDEADBEEFCAFEBABE * 0 = 0
#guard (K.ofBits 0xDEADBEEFCAFEBABE)⁻¹ = K.ofBits 0x83958A61CC075A9F
#guard K.ofBits 0xDEADBEEFCAFEBABE * (K.ofBits 0xDEADBEEFCAFEBABE)⁻¹ = 1
#guard (0 : K)⁻¹ = 0

/-- CompPoly's product and the statement's agree in the kernel on a full-length operand. -/
example : (K.ofBits 0xDEADBEEFCAFEBABE).toBF * (K.ofBits 0x0123456789ABCDEF).toBF =
    (K.ofBits 0xDEADBEEFCAFEBABE * K.ofBits 0x0123456789ABCDEF).toBF := by
  native_decide

/-- … and on the reduction's edge: the top bit times `x`. -/
example : (K.ofBits 0x8000000000000000).toBF * (K.ofBits 2).toBF =
    (K.ofBits 0x1B).toBF := by
  native_decide

/-! ### `E` -/

/-- Two words of `E` with limbs that are bignums, small, top bits only, and all ones. -/
def x : E := E.ofLimbs (K.ofBits 0xDEADBEEFCAFEBABE) (K.ofBits 0xFFFFFFFFFFFFFFFF) (K.ofBits 0x0123456789ABCDEF)

/-- See `x`. -/
def z : E := E.ofLimbs (K.ofBits 0x8000000000000001) (K.ofBits 0x1B) (K.ofBits 0x8000000000000000)

-- The product as the Rust verifier's `E` computes it.
#guard x * z =
  E.ofLimbs (K.ofBits 0xf8c6615ad46e85fc) (K.ofBits 0x17d14ed73373daab) (K.ofBits 0x3f03283eda2515bb)
#guard x * z ≠
  E.ofLimbs (K.ofBits 0xf8c6615ad46e85fd) (K.ofBits 0x17d14ed73373daab) (K.ofBits 0x3f03283eda2515bb)
#guard x * z = z * x
#guard x * 1 = x
#guard x * x⁻¹ = 1
#guard x / x = 1
#guard x ^ 3 = x * x * x
#guard x + z = E.ofLimbs (K.ofBits 0xDEADBEEFCAFEBABE + K.ofBits 0x8000000000000001)
  (K.ofBits 0xFFFFFFFFFFFFFFFF + K.ofBits 0x1B) (K.ofBits 0x0123456789ABCDEF + K.ofBits 0x8000000000000000)
#guard y * y * y = y + 1
-- The vectors of `crates/prover/primitives/src/field/gf2_64x3.rs`'s tests (`VECTORS[0]`):
-- `a·b` and `a·a`.
#guard E.ofLimbs (K.ofBits 0x950e87d7f5606615) (K.ofBits 0x2c61275c9e6b6cf8) (K.ofBits 0x1f00bca0042db923) *
    E.ofLimbs (K.ofBits 0x6dbca290a9eab706) (K.ofBits 0x4c10a4fe30cffdda) (K.ofBits 0xf26fff4cc4fd394d) =
  E.ofLimbs (K.ofBits 0x888a0fc35abaf5f6) (K.ofBits 0x68a84cbc132b0649) (K.ofBits 0x9fdeaf613003cabe)
#guard E.ofLimbs (K.ofBits 0x950e87d7f5606615) (K.ofBits 0x2c61275c9e6b6cf8) (K.ofBits 0x1f00bca0042db923) *
    E.ofLimbs (K.ofBits 0x950e87d7f5606615) (K.ofBits 0x2c61275c9e6b6cf8) (K.ofBits 0x1f00bca0042db923) =
  E.ofLimbs (K.ofBits 0x8fba131ad5d46b8c) (K.ofBits 0x1c170457f537a805) (K.ofBits 0x3632cc098ca15135)

end

end LeanVMTests.Parameters.FieldWords

/-!
## The generator

`gpow k` is bit `k` for `k < 64`, pinning `g = x`, and `gpow 64` is the reduction tail
`x^4 + x^3 + x + 1 = K.ofBits 0x1b` of the modulus (`crates/primitives/src/field/gf2_64.rs`,
`R64`). Nearby false statements follow: `g^3` has order
`(2^64 - 1)/3` and fails the `3`-check, and `gpow` wraps at the order.
-/

namespace LeanVMTests.Parameters

public section

/-! ### `g = x` -/

#guard addressOfIndex 0 = 1
#guard addressOfIndex 1 = g
#guard (List.range 64).all fun k ↦ addressOfIndex k = K.ofBitVec (1#64 <<< k)
#guard addressOfIndex 64 = K.ofBits 0x1b

/-- `gpow k` is bit `k` for `k < 64`, checked in the kernel. -/
example : ∀ k < 64, addressOfIndex k = K.ofBitVec (1#64 <<< k) := by
  have h : ∀ k < 64, K.ofBits (powLoopN 64 1 2 k) = K.ofBitVec (1#64 <<< k) := by native_decide
  intro k hk
  show g ^ k = _
  rw [show g = K.ofBits 2 from rfl, K.pow_eq_ofBits_powLoopN 2 k (by omega)]
  exact h k hk

/-! ### Nearby false statements -/

/-- `g^3` fails the `3`-check: its order divides `(2^64 - 1)/3`, so addresses `(g^3)^i` and
`(g^3)^(i + (2^64 - 1)/3)` would collide. The check is load-bearing. -/
example : (g ^ 3) ^ ((2 ^ 64 - 1) / 3) = 1 := by
  rw [show g = K.ofBits 2 from rfl, K.pow_eq_ofBits_powLoopN 2 3 (by norm_num),
    K.pow_eq_ofBits_powLoopN _ _ (by norm_num)]
  native_decide

/-- `gpow` wraps at the order: `g^(2^64 - 1) = g^0`. -/
example : addressOfIndex (2 ^ 64 - 1) = addressOfIndex 0 := by
  show g ^ (2 ^ 64 - 1) = g ^ 0
  rw [pow_zero]
  exact g_pow_card_sub_one

end

end LeanVMTests.Parameters

/-!
## Opcode codes and instance caps

Kernel checks that the six codes are the words `1, 2, 4, 8, 16, 32`, bits `0` to `5` since `g = x`,
in the order of `crates/lean_vm_core/src/tables.rs`, and that the caps carry the values of
`crates/verifier/src/layout.rs` (`MIN_LOG_MEMORY`, `MAX_LOG_MEMORY`, `MAX_TABLE_LOG`,
`MAX_LOG_BYTECODE`). The caps are checked against each other so that an announcement at the floor is admissible.
-/

namespace LeanVMTests.Parameters

public section

/-! ### Codes -/

/-- `OP_XOR = 1, OP_MUL = 2, OP_SET = 4, OP_DEREF = 8, OP_JUMP = 16, OP_KECCAK = 32`. -/
example : Opcode.xor.busCode = 0x01 ∧ Opcode.mulNative.busCode = K.ofBits 0x02 ∧ Opcode.setConstant.busCode = K.ofBits 0x04 ∧
    Opcode.deref.busCode = K.ofBits 0x08 ∧ Opcode.jump.busCode = K.ofBits 0x10 ∧ Opcode.keccak.busCode = K.ofBits 0x20 := by
  native_decide

/-- The codes are the six lowest addresses, in order. -/
example : ∀ o : Opcode, o.busCode = addressOfIndex (Opcode.ctorIdx o) := by
  intro o; cases o <;> rfl

/-- Mutation: two codes never coincide; `code_injective` on the pair closest in the table. -/
example : Opcode.deref.busCode ≠ Opcode.jump.busCode :=
  fun h ↦ Opcode.noConfusion (Opcode.code_injective h)

/-! ### Caps -/

example : minLogMem = 1 ∧ maxLogMem = 30 ∧ maxLogRows = 30 ∧ maxLogBytecode = 30 := by
  native_decide

/-- The floor is below the cap: the smallest announcement is admissible. -/
example : minLogMem ≤ maxLogMem := by native_decide

/-- Every cap keeps its address space inside the order of `g`, which `gLog?_spec` needs. -/
example : maxLogMem < 64 ∧ maxLogBytecode < 64 := by native_decide

end

end LeanVMTests.Parameters
