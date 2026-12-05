module

public import LeanVM.Parameters.Field
meta import LeanVM.Parameters.Field
meta import CompPoly.Fields.Binary.BF64
public import LeanVM.Parameters.Generator
meta import LeanVM.Parameters.Generator
public import LeanVM.Parameters.Isa
public import LeanVM.Parameters.PowN

-- tests/LeanVMTests/Parameters/Field.lean
section

/-!
# Tests: fields and limbs

Executable checks (`#guard`, compiled) of the limb view, the defining relation, and `IsInK` on
concrete words, with mutated words; and kernel checks
(`decide +kernel`) of what the kernel can reduce from a `module` file: literal words and the
predicate on them.
-/

namespace LeanVMTests.Parameters

open LeanVM.Parameters

public section

/-! ## Limbs and the defining relation -/

#guard (E.ofLimbs 1 (K.ofBits 2)).limb 0 = 1
#guard (E.ofLimbs 1 (K.ofBits 2)).limb 1 = K.ofBits 2
#guard E.ofLimbs 1 (K.ofBits 3) = ofK 1 + ofK (K.ofBits 3) * y
#guard y ^ 2 = E.ofLimbs 1 g
-- Mutation: the modulus `y^2 + y + 1` would give `(1, 1)`.
#guard y ^ 2 ≠ E.ofLimbs 1 1
#guard toString (E.ofLimbs 1 (K.ofBits 2)) = "E(0x00000000000000020000000000000001)"

/-! ## `IsInK` -/

#guard IsInK (ofK (K.ofBits 5))
#guard IsInK (E.ofLimbs (K.ofBits 7) 0)
-- Mutation: a `y` limb.
#guard ¬ IsInK (E.ofLimbs (K.ofBits 7) 1)
#guard ¬ IsInK y

/-- The predicate decides in the kernel on literal words. -/
example : IsInK (E.ofLimbs (K.ofBits 7) 0) ∧ ¬ IsInK (E.ofLimbs (K.ofBits 7) 1) := by
  decide +kernel

/-! ## Field structure -/

-- Natural-number casts follow characteristic two; wire words preserve their bits.
#guard (2 : K) = 0
#guard K.ofBits 2 ≠ (2 : K)
#guard (K.ofBits 2).toBitVec = 2#64

/-- Instance search finds CompPoly's field structure on `K`; nothing else is installed. -/
example : (inferInstance : Field K) = BF64.instField := rfl

end
end LeanVMTests.Parameters

end

-- tests/LeanVMTests/Parameters/FieldWords.lean
section

/-!
# Tests: the field arithmetic as compiled

`FastFields.FieldWords` and `FastFields.QuadExt` change what `K` and `E`
arithmetic compiles to, never what it is: `mul_eq_mulWords` and `instMul_eq_instMulFast` are
theorems. The compiled checks (`#guard`) below run the word-level product, inverse and the
unrolled quadratic product against vectors computed independently (arbitrary-precision integers: the
carry-less product reduced by `x^64 + x^4 + x^3 + x + 1`, and `y^2 = x·y + 1`), including the
operands that stop the loop early (`1`) or run it in full (`2^64 - 1`, a top bit). The kernel
checks evaluate `mulWords` and CompPoly's `BF64.mul` on the same words, independently of the
compiler. A wrong vector is a mutation each check rejects (`K.ofBits 0x1A ≠ …` below).
-/

namespace LeanVMTests.Parameters.FieldWords

open LeanVM.Parameters

public section

/-! ## `K` -/

#guard K.ofBits 0xDEADBEEFCAFEBABE * K.ofBits 0x0123456789ABCDEF = K.ofBits 0xFBB6712092FD6A8C
#guard K.ofBits 0xFFFFFFFFFFFFFFFF * K.ofBits 0xFFFFFFFFFFFFFFFF = K.ofBits 0x5555555555555513
#guard K.ofBits 0xDEADBEEFCAFEBABE * 1 = K.ofBits 0xDEADBEEFCAFEBABE
#guard 1 * K.ofBits 0xDEADBEEFCAFEBABE = K.ofBits 0xDEADBEEFCAFEBABE
#guard K.ofBits 0x8000000000000000 * K.ofBits 2 = K.ofBits 0x1B
#guard K.ofBits 0x8000000000000000 * K.ofBits 2 ≠ K.ofBits 0x1A
#guard K.ofBits 0xDEADBEEFCAFEBABE * 0 = 0
#guard (K.ofBits 0xDEADBEEFCAFEBABE)⁻¹ = K.ofBits 0x83958A61CC075A9F
#guard K.ofBits 0xDEADBEEFCAFEBABE * (K.ofBits 0xDEADBEEFCAFEBABE)⁻¹ = 1
#guard (0 : K)⁻¹ = 0

/-- The word-level product and CompPoly's agree in the kernel on a full-length operand. -/
example : BF64.mulWords (K.ofBits 0xDEADBEEFCAFEBABE) (K.ofBits 0x0123456789ABCDEF) =
    BF64.mul (K.ofBits 0xDEADBEEFCAFEBABE) (K.ofBits 0x0123456789ABCDEF) := by
  decide +kernel

/-- … and on the reduction's edge: the top bit times `x`. -/
example : BF64.mulWords (K.ofBits 0x8000000000000000) (K.ofBits 2) = K.ofBits 0x1B := by
  decide +kernel

/-! ## `E` -/

/-- Two words of `E` with limbs that are bignums, small, and all ones. -/
def x : E := E.ofLimbs (K.ofBits 0xDEADBEEFCAFEBABE) (K.ofBits 0xFFFFFFFFFFFFFFFF)

/-- See `x`. -/
def z : E := E.ofLimbs (K.ofBits 0x8000000000000001) (K.ofBits 0x1B)

#guard x * z = E.ofLimbs (K.ofBits 0xE08DD3B6997062EA) (K.ofBits 0x83BF254D58E24F32)
#guard x * z ≠ E.ofLimbs (K.ofBits 0xE08DD3B6997062EB) (K.ofBits 0x83BF254D58E24F32)
#guard x * z = z * x
#guard x * 1 = x
#guard x * x⁻¹ = 1
#guard x / x = 1
#guard x ^ 3 = x * x * x
#guard x + z = E.ofLimbs (K.ofBits 0xDEADBEEFCAFEBABE + K.ofBits 0x8000000000000001)
  (K.ofBits 0xFFFFFFFFFFFFFFFF + K.ofBits 0x1B)
#guard y * y = ofK g * y + 1
-- The vector of `crates/primitives/src/field/gf2_64x2.rs`'s tests (`VECTORS[0]`).
#guard E.ofLimbs (K.ofBits 0x8a1d921ca352a3c3) (K.ofBits 0xa10d04b240699a83) *
    E.ofLimbs (K.ofBits 0x936d4747ab0e6d1c) (K.ofBits 0xe46ab5adb68f9c7d) =
  E.ofLimbs (K.ofBits 0xfbbffa3000b331c0) (K.ofBits 0xbf494d14ce4eadf8)

end
end LeanVMTests.Parameters.FieldWords

end

-- tests/LeanVMTests/Parameters/Generator.lean
section

/-!
# Tests: the generator

`gpow k` is bit `k` for `k < 64`, pinning `g = x`, and `gpow 64` is the reduction tail
`x^4 + x^3 + x + 1 = K.ofBits 0x1b` of the modulus (`crates/primitives/src/field/gf2_64.rs`,
`R64`). Nearby false statements follow: `g^3` has order
`(2^64 - 1)/3` and fails the `3`-check, and `gpow` wraps at the order.
-/

namespace LeanVMTests.Parameters

open LeanVM.Parameters

public section

/-! ## `g = x` -/

#guard addressOfIndex 0 = 1
#guard addressOfIndex 1 = g
#guard (List.range 64).all fun k ↦ addressOfIndex k = BF64.ofBitVec (1#64 <<< k)
#guard addressOfIndex 64 = K.ofBits 0x1b

/-- `gpow k` is bit `k` for `k < 64`, checked in the kernel. -/
example : ∀ k < 64, addressOfIndex k = BF64.ofBitVec (1#64 <<< k) := by
  have h : ∀ k < 64, K.ofBits (powLoopN 64 1 2 k) = BF64.ofBitVec (1#64 <<< k) := by decide +kernel
  intro k hk
  show g ^ k = _
  rw [show g = K.ofBits 2 from rfl, K.pow_eq_ofBits_powLoopN 2 k (by omega)]
  exact h k hk

/-! ## Nearby false statements -/

/-- `g^3` fails the `3`-check: its order divides `(2^64 - 1)/3`, so addresses `(g^3)^i` and
`(g^3)^(i + (2^64 - 1)/3)` would collide. The check is load-bearing. -/
example : (g ^ 3) ^ ((2 ^ 64 - 1) / 3) = 1 := by
  rw [show g = K.ofBits 2 from rfl, K.pow_eq_ofBits_powLoopN 2 3 (by norm_num),
    K.pow_eq_ofBits_powLoopN _ _ (by norm_num)]
  decide +kernel

/-- `gpow` wraps at the order: `g^(2^64 - 1) = g^0`. -/
example : addressOfIndex (2 ^ 64 - 1) = addressOfIndex 0 := by
  show g ^ (2 ^ 64 - 1) = g ^ 0
  rw [pow_zero]
  exact g_pow_card_sub_one

end
end LeanVMTests.Parameters

end

-- tests/LeanVMTests/Parameters/Isa.lean
section

/-!
# Tests: opcode codes and instance caps

Kernel checks that the six codes are the words `1, 2, 4, 8, 16, 32`, bits `0` to `5` since `g = x`,
in the order of `crates/lean_vm_core/src/tables.rs`, and that the caps carry the values of
`crates/verifier/src/layout.rs` (`MIN_LOG_MEMORY`, `MAX_LOG_MEMORY`, `MAX_TABLE_LOG`,
`MAX_LOG_BYTECODE`). The caps are checked against each other so that an announcement at the floor is admissible.
-/

namespace LeanVMTests.Parameters

open LeanVM.Parameters

public section

/-! ## Codes -/

/-- `OP_XOR = 1, OP_MUL = 2, OP_SET = 4, OP_DEREF = 8, OP_JUMP = 16, OP_KECCAK = 32`. -/
example : Opcode.xor.busCode = 0x01 ∧ Opcode.mulNative.busCode = K.ofBits 0x02 ∧ Opcode.setConstant.busCode = K.ofBits 0x04 ∧
    Opcode.deref.busCode = K.ofBits 0x08 ∧ Opcode.jump.busCode = K.ofBits 0x10 ∧ Opcode.keccak.busCode = K.ofBits 0x20 := by
  decide +kernel

/-- The codes are the six lowest addresses, in order. -/
example : ∀ o : Opcode, o.busCode = addressOfIndex (Opcode.ctorIdx o) := by
  intro o; cases o <;> rfl

/-- Mutation: two codes never coincide; `code_injective` on the pair closest in the table. -/
example : Opcode.deref.busCode ≠ Opcode.jump.busCode :=
  fun h ↦ Opcode.noConfusion (Opcode.code_injective h)

/-! ## Caps -/

example : minLogMem = 1 ∧ maxLogMem = 30 ∧ maxLogRows = 30 ∧ maxLogBytecode = 30 := by
  decide

/-- The floor is below the cap: the smallest announcement is admissible. -/
example : minLogMem ≤ maxLogMem := by decide

/-- Every cap keeps its address space inside the order of `g`, which `gLog?_spec` needs. -/
example : maxLogMem < 64 ∧ maxLogBytecode < 64 := by decide

end
end LeanVMTests.Parameters

end
