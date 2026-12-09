/-
  LeanVM.Guest.B1.VerifySub.H.Sig

  An honest child's values as `verify_sub`'s valuation computes them: the root's sponge from the
  iv, the stacked opening's target as the batched claims' values, the pooled claims' values.
-/

module

public import LeanVM.Guest.B1.VerifySub.H.Kids
public import LeanVM.Guest.B1.VerifySub.H.Vt
public import LeanVM.Guest.B1.VerifySub.H.Claims
public import LeanVM.Guest.B1.VerifySub.H.Runs

/-!
# The honest values, as the valuation computes them

`ChildSegs.sR_eq`: the sponge the out-of-domain grind starts from is the IV's with the eight
announced words and the root's two absorbed. `ChildSegs.target_eq`: the stacked opening's target
is the powers of `λ` against the ring switch's target, the values of the claims off `KECCAK`'s
virtual columns and the out-of-domain value (`124` claims). `ChildSegs.claims_vals`,
`ChildSegs.pool_vals`: the claims' values are the bus's four words, the tables' evaluations and the
public input's two.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node

@[expose] public section

theorem kept_columns : (Tables.vtAllColumns.filter fun x ↦ decide (x ∉ keccakVirtualColumns)).length =
    122 := by decide +kernel

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- **The out-of-domain grind's sponge**: the IV's, the announced words and the root absorbed. -/
theorem sR_eq : S.sR = (((seedFs iv (Node.statementDigest iv c.statement)).absorbAll
    (sizeWords S.logMem S.rowsN S.rate) dsObserve).absorb S.x0 dsObserve).absorb S.x1 dsObserve := by
  show (S.s1.absorb S.x0 dsObserve).absorb S.x1 dsObserve = _
  rw [S.s1_eq]

theorem claims_columns (hbl : bytecode.length = 2 ^ 23) : S.claims.map (·.column) = Tables.vtAllColumns :=
  Tables.VtHonest.vtH_columns (S.H_run hbl).1 S.hrowsL

theorem kept_length (hbl : bytecode.length = 2 ^ 23) :
    (S.claims.filter fun c ↦ decide (c.column ∉ keccakVirtualColumns)).length = 122 := by
  rw [← kept_columns, ← S.claims_columns hbl, List.filter_map, List.length_map]
  rfl

/-- The stacked opening's target: the batched claims' values at `λ`. -/
noncomputable def target : E := batchTarget (stackClaims S.layout S.kc.1 S.rs.1 S.rs.2 S.ood) S.lam

/-- **The stacked opening's target**, as the batched claims' values: the ring switch's, the claims off
`KECCAK`'s virtual columns, the out-of-domain value. -/
theorem target_eq (hbl : bytecode.length = 2 ^ 23) : S.target = dot (powers S.lam 124)
    (S.rs.1 :: (S.claims.filter fun c ↦ decide (c.column ∉ keccakVirtualColumns)).map (·.value) ++
      [S.oodV]) := by
  have hl := S.kept_length hbl
  show batchTarget (stackClaims S.layout S.kc.1 S.rs.1 S.rs.2 S.ood) S.lam = _
  rw [S.hkc1, S.ood_inv.2.2.1]
  simp only [batchTarget, stackClaims, ringSwitchClaim, ColumnClaim.stackClaim, List.map_cons,
    List.map_append, List.map_map, List.length_cons, List.length_append, List.length_map,
    List.map_nil, List.length_nil, hl, List.cons_append, Function.comp_def]

theorem claims_vals (hbl : bytecode.length = 2 ^ 23) :
    S.claims.map (·.value) = S.H.xs4 ++ S.H.evsT.flatten ++ S.H.pcW :=
  Tables.VtHonest.vtH_values (S.H_run hbl).1

theorem pool_vals (hbl : bytecode.length = 2 ^ 23) :
    (S.claims.take 4).map (·.value) = S.H.xs4 := by
  rw [List.map_take, S.claims_vals hbl, List.append_assoc,
    List.take_left' (S.H_run hbl).1.hx4]

end ChildSegs

end
end LeanVM.Guest.B1.VerifySub
