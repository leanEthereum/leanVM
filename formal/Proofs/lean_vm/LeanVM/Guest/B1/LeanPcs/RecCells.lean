/-
  LeanVM.Guest.B1.LeanPcs.RecCells

  The cells of a leanPCS level's record chain that later paths read, as sets of addresses.
-/

module

public import LeanVM.Guest.B1.LeanPcs.Records
import LeanVM.Core.Value.Bits

/-!
# The cells of the record chain

`lean_pcs_queries` keeps a record a path in `links`, path `k`'s at `pathRecPtr links k`. A later path
reads of an earlier record the run pointers of the windows the earlier path hashed, and through
the run of window `l / QW` the sibling of each level `l` it hashed, three cells from `sibAt l`.
Which levels a path hashed is its record's rest, a word of the memory: so these cells have no
static statement, and the semantic contracts of the core route name them here, off the memory.

* `RecCells w rd rec`: those cells of the record at `rec`.
* `RecChain R links xi`: `R` of a record before the path of counter `xi`; `recChain_one`,
  `recChain_succ`: none before the first path, and one record more a path later.
* `ChainCells w rd links xi`: those cells of the records before the path of counter `xi`.
-/

@[expose] public section

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol.Verifier (gen)

/-- **Where level `l`'s sibling lies in its window's run**: block `l % QW`, from `LEAN_PCS_SIB`. Level
`l` is bit `l % QW` of window `l / QW`. -/
def sibAt (l : ℕ) : ℕ := leanPcsBlk * (l % qw) + leanPcsSib

/-- **The cells of the record at `rec` that a later path reads on its rest alone**, addresses named
off the memory `rd`: where `REC_REST` holds `g^rest`, for each level `l` the rest says the path
hashed, `l + rest < QW·w`, the record's cell `l / QW`, and the three cells of level `l`'s sibling
behind the run pointer that cell holds. -/
def RecCells (w : ℕ) (rd : Reader) (rec : E) (y : K) : Prop :=
  ∃ rest l, LoadHolds rd rec recRest (gen ^ rest) ∧ l + rest < qw * w ∧
    (y = rec.limb 0 * Parameters.addressOfIndex (l / qw) ∨
      ∃ (run : E) (j : ℕ), LoadHolds rd rec (l / qw) run ∧ j < 3 ∧
        y = run.limb 0 * Parameters.addressOfIndex (sibAt l + j))

/-- **`R` of a record before the path of counter `xi`**: `xi = g^n`, and `R` holds of the record of
a path `k < n` in `links`. -/
def RecChain (R : E → K → Prop) (links xi : E) (y : K) : Prop :=
  ∃ n k, n < 2 ^ 64 - 1 ∧ xi = gen ^ n ∧ k < n ∧ R (pathRecPtr links k) y

/-- No record before the first path. -/
theorem recChain_one {R : E → K → Prop} {links : E} {y : K} : ¬ RecChain R links 1 y := by
  rintro ⟨n, k, hn, hx, hk, -⟩
  have h0 : n = 0 := gen_pow_inj (a := n) (b := 0) hn (by decide) (by rw [pow_zero]; exact hx.symm)
  omega

/-- **The records before the path after `xi`'s**: those before `xi`'s, and its own, at
`rec = links·(xi·g)^LEAN_PCS_REC`. -/
theorem recChain_succ {R : E → K → Prop} {links xi : E} {y : K}
    (h : RecChain R links (xi * gen) y) :
    RecChain R links xi y ∨ R (links * (xi * gen) ^ leanPcsRec) y := by
  obtain ⟨n, k, hn, hx, hk, hy⟩ := h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hg : gen ≠ 0 := by simpa using gen_pow_ne_zero 1
  have hxi : xi = gen ^ m := by
    rw [pow_succ] at hx
    exact mul_right_cancel₀ hg hx
  rcases Nat.lt_or_ge k m with hkm | hkm
  · exact .inl ⟨m, k, by omega, hxi, hkm, hy⟩
  · obtain rfl : k = m := by omega
    have e : links * (xi * gen) ^ leanPcsRec = pathRecPtr links k := by
      rw [hx, ← pow_mul, pathRecPtr, Nat.mul_comm]
    exact .inr (by rw [e]; exact hy)

/-- **The cells of the records before the path of counter `xi`** (`RecCells`). -/
abbrev ChainCells (w : ℕ) (rd : Reader) : E → E → K → Prop := RecChain (RecCells w rd)

end LeanVM.Guest.B1.LeanPcs

end
