/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_claim.Data

  The semantic contracts of `lean_pcs_claim`'s loop and of the two functions that write the claim's
  cells, and its point's run exempt at return.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Core.Value.Bits
public import LeanVM.Guest.CoreMode.Fam.ParamRef
import LeanVM.Guest.Program.LeanPcsClaim

/-!
# The claim's cells, as semantic contracts

`lean_pcs_claim` writes the claim's message by its own stores and through `lean_pcs_claim_loop0` (`lean_pcs_pair`)
and `lean_pcs_odd_value`, and the loop hints the elements into the point, two a step. A function's proof by hand
cannot read a callee's static guarantees, so each writer guarantees its cells here, and the point's run, two
interleaved runs of the loop, is `lean_pcs_claim`'s at return by these contracts (`claimXpost`).
-/

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_claim

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **The cells `lean_pcs_pair` writes** at `point` and `cells`. -/
def pairCells (point cells : E) (y : K) : Prop :=
  (∃ i < 2, y = point.limb 0 * addressOfIndex i) ∨ ∃ i < 3, y = cells.limb 0 * addressOfIndex (2 + i)

/-- **`lean_pcs_pair`'s contract**, over `tabs, point, cells, carry`. -/
def pairSem : SemC :=
    ⟨4, 0, fun _ _ _ ↦ False, fun _ ws y ↦ pairCells (ws.getD 1 0) (ws.getD 2 0) y⟩

/-- **`lean_pcs_odd_value`'s contract**, over `tabs, el_value, carry, at`. -/
def oddSem : SemC :=
  ⟨4, 0, fun _ _ _ ↦ False, fun _ ws y ↦
    y = (ws.getD 1 0).limb 0 * addressOfIndex 0 ∨ ∃ i < 3, y = (ws.getD 3 0).limb 0 *
        addressOfIndex i⟩

/-- **The contract of `lean_pcs_claim`'s pairs' loop**, over `m, pairs_g, tabs, point, cells, carry`: at
return the cells of the pairs from `m` on. -/
def loop0Sem : SemC :=
  ⟨6, 0, fun _ _ _ ↦ False, fun _ ws y ↦ ∃ k p, k < p ∧ p < 2 ^ 32 ∧ ws.getD 0 0 = gen ^ k ∧
      ws.getD 1 0 = gen ^ p ∧
    ∃ j, k ≤ j ∧ j < p ∧
        pairCells (ws.getD 3 0 * gen ^ (2 * j)) (ws.getD 4 0 * gen ^ (3 * j)) y⟩

/-- **`lean_pcs_claim`'s run exempt at return**: the point's coordinates `point[b]`, `b` below `n`, the
exponent of `nsel·g^16`. -/
def claimXpost : CRun :=
  ⟨⟨[(param% lean_pcs_claim "point", 1)], 0⟩, 1, .num 0, .mono ⟨[(param% lean_pcs_claim "nsel", 1)], 16⟩⟩

/-- **Its semantic contracts** (`FnReg.semOf`). -/
def sems : List (FnId × SemC) :=
  [(fn_idx% «lean_pcs_pair», pairSem), (fn_idx% «lean_pcs_odd_value», oddSem),
    (fn_idx% «lean_pcs_claim_loop0», loop0Sem)]

/-- **Their obligations, and `lean_pcs_claim`'s, are proved by hand** (`CoreMode.semB`): `lean_pcs_claim`
with its point's run exempt at return, the others with no run exempt. -/
def semFns : List (FnId × (CRun → Bool) × (CRun → Bool)) :=
  [(fn_idx% «lean_pcs_pair», (fun _ ↦ false), fun _ ↦ false),
      (fn_idx% «lean_pcs_odd_value», (fun _ ↦ false), fun _ ↦ false),
    (fn_idx% «lean_pcs_claim_loop0», (fun _ ↦ false), fun _ ↦ false),
    (fn_idx% «lean_pcs_claim», (fun _ ↦ false), (· == claimXpost))]

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_claim
