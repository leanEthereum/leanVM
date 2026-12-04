module

public import Snark.Bridges.ToCompPoly.BitProductTable
public import Common.FieldBits
meta import CompPoly.Multilinear.Basic
public import Snark.Piop.Field
public import Iop.Bridges.ToCompPoly.Multilinear
public import Snark.Bridges.ToCompPoly.Fingerprint
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
public import Zkvm.Piop.FixedColumns
public import Snark.Bridges.ToArkLib.GrandProductPoly
meta import Snark.Bridges.ToCompPoly.BitProductTable
meta import Common.FieldBits
meta import Snark.Piop.Field
meta import Zkvm.Piop.FixedColumns
meta import Iop.Bridges.ToCompPoly.Multilinear
public import Pcs.Statement.Scheme

-- tests/LeanVMTests/Protocol/BitProductTable.lean
section

/-!
# Bit-product table controls

A table with a different factor at each coordinate detects a swap of two coordinates. The
geometric table is checked over `ℚ`, where no characteristic hides a sign, and over `K`.
-/

namespace LeanVMTests.Protocol

open LeanVM.Parameters LeanVM.Protocol Snark CompPoly CMlPolynomialEval Common.Parameters

@[expose] public section

/-- Coordinate 0 contributes `2` or `3`, coordinate 1 contributes `5` or `7`. -/
def factors : Fin 2 → Bool → K := fun k b ↦
  match k, b with
  | 0, false => K.ofBits 2
  | 0, true => K.ofBits 3
  | 1, false => K.ofBits 5
  | 1, true => K.ofBits 7

-- Entry `i` multiplies the factor of each bit of `i`, low bit first.
#guard bitProductTable factors = #v[(K.ofBits 2) * (K.ofBits 5), (K.ofBits 3) * (K.ofBits 5), (K.ofBits 2) * (K.ofBits 7), (K.ofBits 3) * (K.ofBits 7)]
-- Its extension is the product of the one-variable interpolants.
#guard evalMle (bitProductTable factors) #v[K.ofBits 11, K.ofBits 13] =
  ((1 - (K.ofBits 11)) * (K.ofBits 2) + (K.ofBits 11) * (K.ofBits 3)) * ((1 - (K.ofBits 13)) * (K.ofBits 5) + (K.ofBits 13) * (K.ofBits 7))
-- Mutation: the interpolants with the two coordinates swapped give another value.
#guard evalMle (bitProductTable factors) #v[K.ofBits 11, K.ofBits 13] ≠
  ((1 - (K.ofBits 13)) * (K.ofBits 2) + (K.ofBits 13) * (K.ofBits 3)) * ((1 - (K.ofBits 11)) * (K.ofBits 5) + (K.ofBits 11) * (K.ofBits 7))

/-! ## The geometric table -/

example (a : ℚ) : evalMle (powersTable a 0) #v[] = 1 := by
  rw [evalMle_powersTable]
  simp

example : evalMle (powersTable (2 : ℚ) 2) #v[3, 5] = 64 := by
  simp only [evalMle_powersTable]
  norm_num [Fin.prod_univ_succ]

example : evalMle (powersTable (2 : ℚ) 2) #v[3, 5] ≠
    evalMle (powersTable (2 : ℚ) 2) #v[5, 3] := by
  simp only [evalMle_powersTable]
  norm_num [Fin.prod_univ_succ]

#guard powersTable (K.ofBits 3 : K) 2 = #v[1, K.ofBits 3, (K.ofBits 3) ^ 2, (K.ofBits 3) ^ 3]
-- The binary expansion of the exponent: `a ^ 5 = a ^ 1 * a ^ 4`.
example (a : ℚ) : a ^ 5 = ∏ k : Fin 3, if (5 : ℕ).testBit k then a ^ 2 ^ k.val else 1 :=
  pow_eq_prod_testBit a (by decide)

/-! ## The Lagrange basis -/

-- The Lagrange basis at `w`, evaluated at `x`, is the equality kernel, symmetric in `w`, `x`.
#guard evalMle (lagrangeBasis (#v[K.ofBits 5, K.ofBits 9] : Vector K 2)) #v[K.ofBits 11, K.ofBits 13] =
  ((1 - (K.ofBits 11)) * (1 - (K.ofBits 5)) + (K.ofBits 11) * (K.ofBits 5)) * ((1 - (K.ofBits 13)) * (1 - (K.ofBits 9)) + (K.ofBits 13) * (K.ofBits 9))
#guard evalMle (lagrangeBasis (#v[K.ofBits 5, K.ofBits 9] : Vector K 2)) #v[K.ofBits 11, K.ofBits 13] =
  evalMle (lagrangeBasis (#v[K.ofBits 11, K.ofBits 13] : Vector K 2)) #v[K.ofBits 5, K.ofBits 9]

end
end LeanVMTests.Protocol

end

-- tests/LeanVMTests/Protocol/Field.lean
section

/-!
# Protocol field tests: samplers and the inner-product oracle

Compiled checks (`#guard`) that the inner-product oracle on a two-variable column answers
`⟨W, q⟩` for the equality kernel, on cube points and off them, and for a weight that is no
equality kernel, with a mutated column; code-generation probes that the two samplers have
compiler IR (a sampler built from `Fintype` would be noncomputable, or would enumerate the
field); that scalar messages have an oracle interface; and the cardinality of `E`.
-/

namespace LeanVMTests.Protocol

open LeanVM.Parameters LeanVM.Protocol Iop Snark CompPoly OracleComp Common.Parameters

public section

/-! ## The inner-product oracle -/

/-- The column `[1, x, x + 1, x²]` on two variables, written by its `K.ofBits` words:
`q(0,0) = 1`, `q(1,0) = x`, `q(0,1) = x + 1`, `q(1,1) = x²`. -/
def col : Column 2 := ⟨#v[1, K.ofBits 2, K.ofBits 3, K.ofBits 4]⟩

/-- The oracle's answer, typed as the field element it is. -/
def answer (q : Column 2) (W : Weight E 2) : E := OracleInterface.answer q W

-- On the cube the equality kernel is an indicator: the answer is the table entry.
#guard answer col (eqWeight #v[ofK 0, ofK 0]) = ofK 1
#guard answer col (eqWeight #v[ofK 1, ofK 0]) = ofK (K.ofBits 2)
#guard answer col (eqWeight #v[ofK 0, ofK 1]) = ofK (K.ofBits 3)
#guard answer col (eqWeight #v[ofK 1, ofK 1]) = ofK (K.ofBits 4)
-- Off the cube it is the multilinear extension: at `(y, 0)` the value is `1 + y·(1 + x)` in
-- characteristic two (`(1 - y)·1 + y·x`, with `-1 = 1`), and `1 + x` is the word `3`.
#guard answer col (eqWeight #v[y, ofK 0]) = ofK 1 + ofK (K.ofBits 3) * y
-- And it agrees with CompPoly's evaluation of the lifted table.
#guard answer col (eqWeight #v[y, y ^ 2]) =
  CMlPolynomialEval.evalMle (CMlPolynomialEval.map (algebraMap K E) col.values) #v[y, y ^ 2]
-- Mutation: a different column answers differently at the same point.
#guard answer ⟨#v[1, K.ofBits 2, K.ofBits 3, K.ofBits 5]⟩ (eqWeight #v[y, y ^ 2]) ≠
  answer col (eqWeight #v[y, y ^ 2])

/-- A weight that is no equality kernel: `1` on every cube point, so the answer is the sum of
the column's cells. Its extension is the constant `1`. -/
def sumWeight : Weight E 2 where
  onCube := Vector.replicate 4 1
  mle := fun _ ↦ 1
  mle_eq := fun r ↦ (evalMle_replicate 1 r).symm

-- The sum of the cells `1, x, x + 1, x²` is `x²`, the word `4`; the mutated column sums to the
-- word `5`.
#guard answer col sumWeight = ofK (K.ofBits 4)
#guard answer ⟨#v[1, K.ofBits 2, K.ofBits 3, K.ofBits 5]⟩ sumWeight = ofK (K.ofBits 5)

/-- The answer to the equality kernel is the column's extension, on the cube and off it. -/
example (p : Vector E 2) :
    OracleInterface.answer col (eqWeight p) =
      CMlPolynomialEval.eval₂Mle col.values (algebraMap K E) p :=
  answer_eqWeight col p

/-! ## Samplers have compiler IR -/

/-- Compiles only if the `K` sampler is computable: a sampler through `Fintype` would not be. -/
def sampleK : ProbComp K := $ᵗ K

/-- Compiles only if the `E` sampler is computable. -/
def sampleE : ProbComp E := $ᵗ E

/-! ## Cardinality -/

example : Fintype.card E = 2 ^ 128 := card_E

end
end LeanVMTests.Protocol

end

-- tests/LeanVMTests/Protocol/Fingerprint.lean
section

/-!
# Fingerprint controls

The sixteen-slot fingerprint has degree one, its product factor too. A change in the
domain-separator slot produces a different symbolic polynomial, without a characteristic
assumption. Evaluation weighs slot `i` by coordinate `i`.
-/

namespace LeanVMTests.Protocol

open LeanVM.Protocol Snark

@[expose] public section

example {R : Type*} [CommRing R] (t : Vector R 16) : (fingerprintPoly t).totalDegree ≤ 1 :=
  totalDegree_fingerprintPoly t

example {R : Type*} [CommRing R] (t : Vector R 16) :
    (fingerprintFactorPoly t).totalDegree ≤ 1 := totalDegree_fingerprintFactorPoly t

example {R : Type*} [CommRing R] (t u : Vector R 16) (h : t[0] ≠ u[0]) :
    fingerprintPoly t ≠ fingerprintPoly u := by
  intro hp
  exact h (congrArg (fun v : Vector R 16 ↦ v[0]) (fingerprintPoly_injective hp))

-- Slot `i` is weighed by coordinate `i`: `3·2 + 7·5`, not `3·5 + 7·2`.
example : MvPolynomial.eval ![(3 : ℚ), 7] (fingerprintPoly (#v[2, 5] : Vector ℚ 2)) = 41 := by
  rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, eval₂_fingerprintPoly]
  norm_num [Fin.sum_univ_two]

example : MvPolynomial.eval (fun i : Option (Fin 2) ↦ i.elim (50 : ℚ) ![3, 7])
    (fingerprintFactorPoly (#v[2, 5] : Vector ℚ 2)) = 9 := by
  rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, eval₂_fingerprintFactorPoly]
  norm_num [Fin.sum_univ_two]

-- Noninjective coefficient maps can identify distinct fingerprints.
example : fingerprintPoly (#v[(0 : ℤ)] : Vector ℤ 1) ≠ fingerprintPoly #v[(2 : ℤ)] ∧
    MvPolynomial.map (Int.castRingHom (ZMod 2)) (fingerprintPoly (#v[(0 : ℤ)] : Vector ℤ 1)) =
      MvPolynomial.map (Int.castRingHom (ZMod 2)) (fingerprintPoly (#v[(2 : ℤ)] : Vector ℤ 1)) := by
  constructor
  · intro h
    have := congrArg (fun v : Vector ℤ 1 ↦ v[0]) (fingerprintPoly_injective h)
    norm_num at this
  · rw [map_fingerprintPoly, map_fingerprintPoly]
    congr 1
    apply Vector.ext
    intro i hi
    have hi0 : i = 0 := by omega
    subst i
    simpa using (show (0 : ZMod 2) = 2 by decide)

end
end LeanVMTests.Protocol

end

-- tests/LeanVMTests/Protocol/FixedColumns.lean
section

/-!
# Fixed-column controls

The index column is evaluated in the specification's form and against the form with the two
coordinates swapped. The bytecode column uses two distinct instructions, a spare zero slot, the
native evaluation at a point outside `K`, and the slot bits reversed as the mutation; a program
of sixteen instructions of the six kinds with distinct operands is laid out as the Rust encoder
lays it out, slot by slot, and not instruction by instruction. No private witness is needed to
construct any of these columns.
-/

namespace LeanVMTests.Protocol

open LeanVM.Protocol Iop LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization Common.Parameters
open CompPoly CMlPolynomialEval

@[expose] public section

private def fixedColumnAnswer {n : ℕ} (q : Column n) (z : Vector E n) : E :=
  eval₂Mle q.values (algebraMap K E) z

/-! ## The index column -/

-- Cell `i` holds `g ^ i`, and the point `(0, 1)` of the cube is index 2.
#guard (idxColumn 2).values = #v[1, g, g ^ 2, g ^ 3]
#guard fixedColumnAnswer (idxColumn 2) #v[0, 1] = ofK (g ^ 2)
#guard fixedColumnAnswer (idxColumn 2) #v[y, y ^ 2] = idxColumnEval #v[y, y ^ 2]

-- The specification's characteristic-two form (§6.5) at `κ = 2`, written out: coordinate `k`
-- carries `g ^ (2 ^ k)`.
#guard fixedColumnAnswer (idxColumn 2) #v[y, y ^ 2] =
  (1 + y * (1 + ofK g)) * (1 + y ^ 2 * (1 + ofK (g ^ 2)))
-- High bit first evaluates a different column.
#guard fixedColumnAnswer (idxColumn 2) #v[y, y ^ 2] ≠
  (1 + y * (1 + ofK (g ^ 2))) * (1 + y ^ 2 * (1 + ofK g))

example (z : Vector E 2) : eval₂Mle (idxColumn 2).values (algebraMap K E) z =
    ∏ k : Fin 2, (1 + z[k] * (1 + algebraMap K E (g ^ (2 ^ k.val)))) :=
  (idxColumn_eval z).trans (idxColumnEval_eq z)

/-! ## The bytecode column -/

/-- A public fixture with two different opcodes. -/
def fixedColumnProgram : LeanIsaProgram where
  logSize := 1
  logSize_le := by decide
  instructions i := if i.val = 0 then .xor 1 1 1 else .mulNative 1 1 1

-- The cell of instruction `i` and slot 3 holds the opcode; slot 15 is spare.
#guard (bytecodeColumn fixedColumnProgram).values[
    cubeIndex (k := 1) (m := 4) (0 : Fin 2) (3 : Fin 16)] = Opcode.xor.busCode
#guard (bytecodeColumn fixedColumnProgram).values[
    cubeIndex (k := 1) (m := 4) (1 : Fin 2) (3 : Fin 16)] = Opcode.mulNative.busCode
#guard (List.finRange 2).all fun i ↦
  (bytecodeColumn fixedColumnProgram).values[cubeIndex (k := 1) (m := 4) i (15 : Fin 16)] = 0

example : eval₂Mle (bytecodeColumn fixedColumnProgram).values (algebraMap K E)
      (#v[y] ++ #v[0, 1, y, y ^ 2]) =
    bytecodeColumnEval fixedColumnProgram #v[y] #v[0, 1, y, y ^ 2] :=
  bytecodeColumn_eval fixedColumnProgram _ _

-- Instruction bit 1 selects the second instruction; slot 3 has bits (1,1,0,0).
#guard fixedColumnAnswer (bytecodeColumn fixedColumnProgram)
    ((#v[1] : Vector E 1) ++ (#v[1, 1, 0, 0] : Vector E 4)) = ofK Opcode.mulNative.busCode
-- Reversing the slot bits selects spare slot 12 and must not return the opcode.
#guard fixedColumnAnswer (bytecodeColumn fixedColumnProgram)
    ((#v[1] : Vector E 1) ++ (#v[0, 0, 1, 1] : Vector E 4)) = 0
#guard fixedColumnAnswer (bytecodeColumn fixedColumnProgram)
    ((#v[1] : Vector E 1) ++ (#v[0, 0, 1, 1] : Vector E 4)) ≠ ofK Opcode.mulNative.busCode

-- The same cube point written with the index and the slot: instruction 1, slot 3.
#guard fixedColumnAnswer (bytecodeColumn fixedColumnProgram)
    ((boolVec (1 : Fin (2 ^ 1)) : Vector E 1) ++ (boolVec (m := 4) (3 : Fin 16) : Vector E 4)) =
  ofK Opcode.mulNative.busCode

-- The native evaluator agrees with the oracle at a point outside `K` and off the cube.
#guard fixedColumnAnswer (bytecodeColumn fixedColumnProgram)
    ((#v[y] : Vector E 1) ++ (#v[y + 1, y ^ 2, y, 1] : Vector E 4)) =
  bytecodeColumnEval fixedColumnProgram #v[y] #v[y + 1, y ^ 2, y, 1]
-- Mutation: with the slot coordinates reversed it does not.
#guard fixedColumnAnswer (bytecodeColumn fixedColumnProgram)
    ((#v[y] : Vector E 1) ++ (#v[y + 1, y ^ 2, y, 1] : Vector E 4)) ≠
  bytecodeColumnEval fixedColumnProgram #v[y] #v[1, y, y ^ 2, y + 1]

/-- With no instruction bits, the public program contains exactly one instruction. -/
def singletonColumnProgram : LeanIsaProgram where
  logSize := 0
  logSize_le := by decide
  instructions _ := .xor 1 1 1

#guard fixedColumnAnswer (bytecodeColumn singletonColumnProgram)
    ((#v[] : Vector E 0) ++ (#v[1, 1, 0, 0] : Vector E 4)) = ofK Opcode.xor.busCode
#guard fixedColumnAnswer (bytecodeColumn singletonColumnProgram)
    ((#v[] : Vector E 0) ++ (#v[1, 1, 1, 1] : Vector E 4)) = 0

example (w : Vector E 4) : eval₂Mle (bytecodeColumn singletonColumnProgram).values
    (algebraMap K E) ((#v[] : Vector E 0) ++ w) = bytecodeColumnEval singletonColumnProgram #v[] w :=
  bytecodeColumn_eval singletonColumnProgram _ _

/-! ## Sixteen instructions against the Rust encoder -/

/-- Sixteen instructions of the six kinds, with the distinct operands `K.ofBits 1` to
`K.ofBits 58` in order of appearance (the two `KECCAK`s' output operands `K.ofBits 59` and
`K.ofBits 60`), the three `DEREF` modes, both `KECCAK` layout-flag pairs, and the output cells
`.two` and `.all`. -/
def sixteen : LeanIsaProgram where
  logSize := 4
  logSize_le := by decide
  instructions := ![
    .xor (K.ofBits 1) (K.ofBits 2) (K.ofBits 3),
    .mulNative (K.ofBits 4) (K.ofBits 5) (K.ofBits 6),
    .setConstant (K.ofBits 7) (E.ofLimbs (K.ofBits 8) (K.ofBits 9)),
    .deref (K.ofBits 11) (K.ofBits 12) (K.ofBits 13) .cell,
    .jump (K.ofBits 14) (K.ofBits 15) (K.ofBits 16),
    .keccak ![K.ofBits 17, K.ofBits 18, K.ofBits 19, K.ofBits 20] (K.ofBits 21) (K.ofBits 22)
      (K.ofBits 23) (K.ofBits 59) false true .two,
    .deref (K.ofBits 24) (K.ofBits 25) (K.ofBits 26) .pc,
    .deref (K.ofBits 27) (K.ofBits 28) (K.ofBits 29) .fp,
    .xor (K.ofBits 30) (K.ofBits 31) (K.ofBits 32),
    .mulNative (K.ofBits 33) (K.ofBits 34) (K.ofBits 35),
    .setConstant (K.ofBits 36) (E.ofLimbs (K.ofBits 37) (K.ofBits 38)),
    .jump (K.ofBits 40) (K.ofBits 41) (K.ofBits 42),
    .keccak ![K.ofBits 43, K.ofBits 44, K.ofBits 45, K.ofBits 46] (K.ofBits 47) (K.ofBits 48)
      (K.ofBits 49) (K.ofBits 60) true false .all,
    .xor (K.ofBits 50) (K.ofBits 51) (K.ofBits 52),
    .mulNative (K.ofBits 53) (K.ofBits 54) (K.ofBits 55),
    .jump (K.ofBits 56) (K.ofBits 57) (K.ofBits 58)]

/-- Sixteen zero cells: a slot no public column fills. -/
def zeroSlot : List K := List.replicate 16 0

/-- Slot 3, the opcodes, one per instruction. -/
def opcodeSlot : List K :=
  [Opcode.xor.busCode, Opcode.mulNative.busCode, Opcode.setConstant.busCode, Opcode.deref.busCode,
    Opcode.jump.busCode, Opcode.keccak.busCode, Opcode.deref.busCode, Opcode.deref.busCode,
        Opcode.xor.busCode,
    Opcode.mulNative.busCode, Opcode.setConstant.busCode, Opcode.jump.busCode,
        Opcode.keccak.busCode,
    Opcode.xor.busCode, Opcode.mulNative.busCode, Opcode.jump.busCode]

/-- Slot 4, the first operand of every instruction. -/
def slot4 : List K :=
  [K.ofBits 1, K.ofBits 4, K.ofBits 7, K.ofBits 11, K.ofBits 14, K.ofBits 17, K.ofBits 24,
    K.ofBits 27, K.ofBits 30, K.ofBits 33, K.ofBits 36, K.ofBits 40, K.ofBits 43, K.ofBits 50,
    K.ofBits 53, K.ofBits 56]

/-- Slot 5, the second operand: `SET_CONSTANT`'s first limb, `KECCAK`'s second message
cell. -/
def slot5 : List K :=
  [K.ofBits 2, K.ofBits 5, K.ofBits 8, K.ofBits 12, K.ofBits 15, K.ofBits 18, K.ofBits 25,
    K.ofBits 28, K.ofBits 31, K.ofBits 34, K.ofBits 37, K.ofBits 41, K.ofBits 44, K.ofBits 51,
    K.ofBits 54, K.ofBits 57]

/-- Slot 6, the third operand: `SET_CONSTANT`'s second limb. -/
def slot6 : List K :=
  [K.ofBits 3, K.ofBits 6, K.ofBits 9, K.ofBits 13, K.ofBits 16, K.ofBits 19, K.ofBits 26,
    K.ofBits 29, K.ofBits 32, K.ofBits 35, K.ofBits 38, K.ofBits 42, K.ofBits 45, K.ofBits 52,
    K.ofBits 55, K.ofBits 58]

/-- Slot 7: `KECCAK`'s fourth message cell, the first `DEREF` flag (`1` for the `pc` mode), zero
for the rest (`SET_CONSTANT`'s two limbs are slots 5 and 6). -/
def slot7 : List K :=
  [0, 0, 0, 0, 0, K.ofBits 20, 1, 0, 0, 0, 0, 0, K.ofBits 46, 0, 0, 0]

/-- Slot 8: `KECCAK`'s tail operand and the second `DEREF` flag (`1` for the `fp` mode). -/
def slot8 : List K := [0, 0, 0, 0, 0, K.ofBits 21, 0, 1, 0, 0, 0, 0, K.ofBits 47, 0, 0, 0]

/-- Slot 9: `KECCAK`'s `b8` operand. -/
def slot9 : List K := [0, 0, 0, 0, 0, K.ofBits 22, 0, 0, 0, 0, 0, 0, K.ofBits 48, 0, 0, 0]

/-- Slot 10: `KECCAK`'s capacity operand. -/
def slot10 : List K := [0, 0, 0, 0, 0, K.ofBits 23, 0, 0, 0, 0, 0, 0, K.ofBits 49, 0, 0, 0]

/-- Slot 11: `KECCAK`'s output operand. -/
def slot11 : List K := [0, 0, 0, 0, 0, K.ofBits 59, 0, 0, 0, 0, 0, 0, K.ofBits 60, 0, 0, 0]

/-- Slot 12: `KECCAK`'s input layout flag (`1` for the odd layout). -/
def slot12 : List K := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]

/-- Slot 13: `KECCAK`'s output layout flag. -/
def slot13 : List K := [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Slot 14: `KECCAK`'s `out_two` flag (`1` for `.two` and `.all`). -/
def slot14 : List K := [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]

/-- Slot 15: `KECCAK`'s `out_all` flag (`1` for `.all`). -/
def slot15 : List K := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]

/-- The table `stacked_bytecode_table` builds (`crates/leanvm_core/src/leaf.rs` at leanVM
main `40f877dc2c858f013c5974ab71ca594b31a7aec9`): sixteen slots of `2 ^ κ_bc` cells, the
cell `(slot << κ_bc) + i` holding column `slot` at instruction `i`; the thirteen public columns at
slots 3 to 15 (`BYTECODE_PUBLIC_SLOT = 3`), and zero at slots 0 to 2. -/
def rustTable : List K :=
  zeroSlot ++ zeroSlot ++ zeroSlot ++ opcodeSlot ++ slot4 ++ slot5 ++ slot6 ++ slot7 ++ slot8 ++
    slot9 ++ slot10 ++ slot11 ++ slot12 ++ slot13 ++ slot14 ++ slot15

-- The column is the Rust's table, cell for cell.
#guard (bytecodeColumn sixteen).values.toList = rustTable
-- Mutation: the instruction-major layout, the sixteen slots of each instruction in turn, is
-- another table.
#guard (bytecodeColumn sixteen).values.toList ≠
  (List.finRange 16).flatMap fun i ↦ (instructionSlots (sixteen.instructions i)).toList

end
end LeanVMTests.Protocol

end

-- tests/LeanVMTests/Protocol/GrandProductPoly.lean
section

/-!
# Grand-product controls

Natural multiplicities remain visible in characteristic two. In dimension zero the collision
count is attained: a singleton and the empty multiset agree at exactly one of the two points. A
`β` correlated with a fingerprint coordinate makes unequal multisets agree everywhere, so the
count needs the point's coordinates independent. A padding leaf is never zero, the zero tuple's
included, so a padded product still determines its tuples.
-/

namespace LeanVMTests.Protocol

open LeanVM.Protocol Snark

@[expose] public section

example (t : Vector (ZMod 2) 16) :
    grandProductPoly ({t, t} : Multiset _) ≠ grandProductPoly (0 : Multiset _) := by
  intro h
  have hc := congrArg Multiset.card (grandProductPoly_injective h)
  simp at hc

example (t : Vector (ZMod 2) 16) :
    grandProductPoly ({t} : Multiset _) ≠ grandProductPoly ({t, t} : Multiset _) := by
  intro h
  have hc := congrArg Multiset.card (grandProductPoly_injective h)
  simp at hc

-- Correlating beta with a fingerprint coordinate can make unequal multisets always collide.
example (a : ZMod 2) :
    MvPolynomial.eval (fun i : Option (Fin 1) ↦ i.elim a fun _ ↦ a)
        (grandProductPoly ({#v[1]} : Multiset (Vector (ZMod 2) 1))) =
      MvPolynomial.eval (fun i : Option (Fin 1) ↦ i.elim a fun _ ↦ a)
        (grandProductPoly ({#v[1], #v[1]} : Multiset (Vector (ZMod 2) 1))) := by
  rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, eval₂_grandProductPoly, eval₂_grandProductPoly]
  simp

example {F : Type} [Field F] (M N : Multiset (Vector F 16)) {cap : ℕ}
    (hM : M.card ≤ cap) (hN : N.card ≤ cap) :
    (grandProductPoly M - grandProductPoly N).totalDegree ≤ cap :=
  totalDegree_grandProduct_difference_le M N hM hN

-- Padding by zero tuples, the honest rows, or by anything else keeps the tuples readable.
example (t u d : Vector (ZMod 2) 16) (h : t ≠ u) :
    paddedProductPoly {0, d} {t} ≠ paddedProductPoly {d, d} {u} := fun hp ↦
  h (by simpa using paddedProductPoly_eq hp)

-- The collision count is attained in dimension zero: `{()}` and `∅` agree at one of the two
-- points, and the bound `1 · 2⁰` is `1`.
example : (Finset.univ.filter fun x : Option (Fin 0) → ZMod 2 ↦
      MvPolynomial.eval x (grandProductPoly ({#v[]} : Multiset (Vector (ZMod 2) 0))) =
        MvPolynomial.eval x (grandProductPoly (0 : Multiset (Vector (ZMod 2) 0)))).card =
    1 * Fintype.card (ZMod 2) ^ 0 := by
  refine le_antisymm (card_grandProduct_collision_le _ _ (by simp) (by simp) (by simp)) ?_
  refine Finset.one_le_card.mpr ⟨fun _ ↦ 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  simp [grandProductPoly, fingerprintFactorPoly, fingerprintPoly]

end
end LeanVMTests.Protocol

end

-- tests/ZkvmTests/Protocol/Multilinear.lean
section

/-!
# Hypercube table tests

Compiled checks (`#guard`) over `K` of the generic identities on a two-variable table: cube
points read entries, the Lagrange basis sums to one, evaluation is the weighted sum, a Boolean
high coordinate selects a slice, and a placed table keeps its cube sum and picks up the
Lagrange weight of its slot. The last section derives two special cases a consumer may want
from the generic lemmas, to show they need no lemma of their own.
-/

namespace LeanVMTests.Protocol

open LeanVM.Parameters LeanVM.Protocol Iop CompPoly CMlPolynomialEval Common.Parameters

@[expose] public section

/-- The table `[1, 2, 3, 4]` on two variables. -/
def tbl : CMlPolynomialEval K 2 := #v[1, K.ofBits 2, K.ofBits 3, K.ofBits 4]

/-- An off-cube point. -/
def pt : Vector K 2 := #v[K.ofBits 5, K.ofBits 9]

-- A cube point reads the entry (`evalMle_boolVec`): index 2 is `(0, 1)`, the third entry.
#guard evalMle tbl (boolVec (⟨2, by decide⟩ : Fin (2 ^ 2))) = K.ofBits 3
-- The Lagrange basis sums to one off the cube (`sumCube_lagrangeBasis`).
#guard sumCube (lagrangeBasis pt) = 1
-- Evaluation is the weighted sum (`evalMle_eq_sum`).
#guard evalMle tbl pt = sumCube (hadamard (lagrangeBasis pt) tbl)
-- A constant table extends to the constant (`evalMle_replicate`).
#guard evalMle (Vector.replicate (2 ^ 2) (K.ofBits 7 : K)) pt = K.ofBits 7
-- Selection (`evalMle_append_boolVec`): high coordinate `1` selects the slice `[3, 4]`.
#guard evalMle tbl (#v[(K.ofBits 7 : K)] ++ (boolVec (⟨1, by decide⟩ : Fin (2 ^ 1)) : Vector K 1)) =
  evalMle (#v[K.ofBits 3, K.ofBits 4] : CMlPolynomialEval K 1) #v[K.ofBits 7]
-- Mutation: high coordinate `0` selects the other slice, which answers differently.
#guard evalMle tbl (#v[(K.ofBits 7 : K)] ++ (boolVec (⟨0, by decide⟩ : Fin (2 ^ 1)) : Vector K 1)) ≠
  evalMle (#v[K.ofBits 3, K.ofBits 4] : CMlPolynomialEval K 1) #v[K.ofBits 7]

/-! ## Placing a table on a slice -/

-- The table at slot 2 of four: entries 4 and 5 of eight, zero elsewhere.
#guard (placeSlice (R := K) (k := 1) (m := 2) #v[K.ofBits 3, K.ofBits 4] ⟨2, by decide⟩).toList =
  [0, 0, 0, 0, K.ofBits 3, K.ofBits 4, 0, 0]
-- Reading the slot back returns the table; another slot is empty (`slice_placeSlice`).
#guard slice (k := 1) (m := 2)
    (placeSlice (#v[K.ofBits 3, K.ofBits 4] : CMlPolynomialEval K 1) (⟨2, by decide⟩ : Fin (2 ^ 2)))
    (⟨2, by decide⟩ : Fin (2 ^ 2)) = #v[K.ofBits 3, K.ofBits 4]
#guard slice (k := 1) (m := 2)
    (placeSlice (#v[K.ofBits 3, K.ofBits 4] : CMlPolynomialEval K 1) (⟨2, by decide⟩ : Fin (2 ^ 2)))
    (⟨1, by decide⟩ : Fin (2 ^ 2)) = #v[0, 0]
-- Placing keeps the cube sum, whatever the slot.
#guard sumCube (placeSlice tbl (⟨1, by decide⟩ : Fin (2 ^ 1))) = sumCube tbl
#guard sumCube (placeSlice tbl (⟨0, by decide⟩ : Fin (2 ^ 1))) = sumCube tbl
-- Its extension is the table's, times the Lagrange weight of the slot (`evalMle_placeSlice`).
#guard evalMle (placeSlice tbl (⟨1, by decide⟩ : Fin (2 ^ 1))) (pt ++ #v[(K.ofBits 11 : K)]) =
  (lagrangeBasis (#v[(K.ofBits 11 : K)]))[1] * evalMle tbl pt
-- Mutation: the other slot carries the other weight.
#guard evalMle (placeSlice tbl (⟨0, by decide⟩ : Fin (2 ^ 1))) (pt ++ #v[(K.ofBits 11 : K)]) ≠
  evalMle (placeSlice tbl (⟨1, by decide⟩ : Fin (2 ^ 1))) (pt ++ #v[(K.ofBits 11 : K)])

/-! ## The two corners -/

#guard (boolVec (⟨0, by decide⟩ : Fin (2 ^ 3)) : Vector K 3) = #v[0, 0, 0]
#guard (boolVec (onesIndex 3) : Vector K 3) = #v[1, 1, 1]
-- The Lagrange basis at the corners: the product of the coordinates, and of their complements.
#guard (lagrangeBasis (#v[K.ofBits 5, K.ofBits 9, K.ofBits 11] : Vector K 3))[(onesIndex 3).val] = (K.ofBits 5) * (K.ofBits 9) * (K.ofBits 11)
#guard (lagrangeBasis (#v[K.ofBits 5, K.ofBits 9, K.ofBits 11] : Vector K 3))[0] = (1 - (K.ofBits 5)) * (1 - (K.ofBits 9)) * (1 - (K.ofBits 11))

/-! ## Special cases are corollaries

Evaluating at a point whose coordinates past the first `k` are all zero reads the first slice:
no lemma about such points is needed, the selection identity at index zero is that statement. -/

example {R : Type} [CommRing R] {k m : ℕ} (t : CMlPolynomialEval R (k + m)) (z : Vector R k) :
    evalMle t (z ++ Vector.replicate m (0 : R)) =
      evalMle (slice t (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m))) z := by
  rw [← boolVec_zero, evalMle_append_boolVec]

-- On a table of two variables, at `(r, 0)`: the line through the first two entries.
#guard evalMle tbl ((#v[(K.ofBits 7 : K)] : Vector K 1) ++ Vector.replicate 1 (0: K)) =
  (1 - (K.ofBits 7)) * 1 + (K.ofBits 7) * (K.ofBits 2)
-- Mutation: at `(r, 1)` it is the line through the last two.
#guard evalMle tbl ((#v[(K.ofBits 7 : K)] : Vector K 1) ++ Vector.replicate 1 (1: K)) =
  (1 - (K.ofBits 7)) * (K.ofBits 3) + (K.ofBits 7) * (K.ofBits 4)

end
end LeanVMTests.Protocol

end
