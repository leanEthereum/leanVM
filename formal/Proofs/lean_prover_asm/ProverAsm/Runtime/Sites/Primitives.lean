module

public import ProverAsm.Runtime.Sites.Common

/-!
# The dispatch sites of `primitives` (C1)

The three dispatches of `crates/prover/primitives` in the pinned prover, at the model level
(`ProverAsm/Runtime/Sites.md`):

- `field::g_powers`: `gPowers_deterministic` (`ProverAsm.Runtime.GPowers`).
- `multilinear::fill_eq_table`: `chunks_mut` over `out` in chunks of `rows · L` entries, `L` being
  the low table's length; entry `j` is `high[j / L] · low[j % L]` (`fillEqEntry_at`: the chunk's
  row loop writes it), so every tiling fills the table (`fillEqTable_deterministic`).
- `multilinear::mle_eval_par`: `map_reduce` of the rows' values by the field's addition
  (`mleEvalPar_deterministic`).
-/

namespace ProverAsm.Runtime

public section

variable {F : Type}

/-- Entry `j` of `fill_eq_table`'s output: `high[j / L] · low[j % L]`. -/
def fillEqEntry (mul : F → F → F) (high low : Nat → F) (L j : Nat) : F :=
  mul (high (j / L)) (low (j % L))

/-- The entry that task `c`'s loop writes at its row `r` and column `k` (`row[k] = w · low[k]`, with
`w = high[c · rows + r]`) is `fillEqEntry` at its index in the output. -/
theorem fillEqEntry_at (mul : F → F → F) (high low : Nat → F) {L rows c r k : Nat}
    (hk : k < L) :
    fillEqEntry mul high low L (c * (rows * L) + r * L + k) = mul (high (c * rows + r)) (low k) := by
  have hL : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
  have e : c * (rows * L) + r * L + k = k + (c * rows + r) * L := by
    rw [Nat.add_mul, Nat.mul_assoc]; omega
  simp only [fillEqEntry, e, Nat.add_mul_div_right _ _ hL, Nat.add_mul_mod_self_right,
    Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, Nat.zero_add]

/-- **`fill_eq_table` is deterministic**: every tiling of its chunks of `rows · L > 0` entries, in
every order that keeps each worker's claims in order, writes entry `j < len` as `fillEqEntry`. -/
theorem fillEqTable_deterministic (mul : F → F → F) (high low : Nat → F) {L rows len : Nat}
    (hw : 0 < rows * L) {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((len + rows * L - 1) / (rows * L)) cs) (hr : Reorder cs π) (v : Nat → F) :
    runClaims (loopEff (mapRange (chunkLo (rows * L)) (chunkHi (rows * L) len)
        (fun j _ ↦ fillEqEntry mul high low L j))) π v =
      fun j ↦ if j < len then fillEqEntry mul high low L j else v j :=
  chunks_deterministic hw _ ht hr v

/-- **`mle_eval_par` is deterministic**: every tiling of its rows and every order that keeps each
worker's claims in order combine the rows' values (`high[row] · ⟨low, table's row⟩`) to their sum,
for an addition `add` with zero `zero` that is associative and commutative (the field's, XOR on the
limbs). -/
theorem mleEvalPar_deterministic {add : F → F → F} {zero : F} (h : CommOp add zero)
    (eval : Nat → F) {T rows : Nat} {cs π : List Claim} (ht : Tiles T 0 rows cs)
    (hr : Reorder cs π) :
    combine add zero T (runClaims (reduceClaim add eval) π fun _ ↦ zero) =
      fold add zero ((List.range rows).map eval) :=
  reduce_deterministic h eval ht hr

end

end ProverAsm.Runtime
