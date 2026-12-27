/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_claim.Data

  The semantic contracts of `lean_pcs_claim`'s loops and of the two functions that write the claim's
  cells.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Core.Value.Bits

/-!
# The claim's cells, as semantic contracts

`lean_pcs_claim` writes the claim's message by its own stores and through `lean_pcs_claim_loop0` (`lean_pcs_pair`)
and `lean_pcs_odd_value`, and `lean_pcs_claim_loop1` reads the elements the first loop hinted. A function's
proof by hand cannot read a callee's static guarantees, so each writer guarantees its cells here.

* `pairSem`: `lean_pcs_pair` writes two elements at `el` and three cells of the message from `cells·g^2`;
* `oddSem`: `lean_pcs_odd_value` writes the element at `el_value` and three cells at `at`;
* `loop0Sem`: from `m = g^k` to `pairs = g^p`, the cells of `lean_pcs_pair` at `el·g^(2j)` and
  `cells·g^(3j)`, `k <= j < p`;
* `loop1Sem`: at entry the elements `el[1]` to `el[n]`, `ng = g^n`.
-/

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_claim

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **The cells `lean_pcs_pair` writes** at `el` and `cells`. -/
def pairCells (el cells : E) (y : K) : Prop :=
  (∃ i < 2, y = el.limb 0 * addressOfIndex i) ∨ ∃ i < 3, y = cells.limb 0 * addressOfIndex (2 + i)

/-- **`lean_pcs_pair`'s contract**, over `tabs, el, cells, carry`. -/
def pairSem : SemC :=
    ⟨4, 0, fun _ _ _ ↦ False, fun _ ws y ↦ pairCells (ws.getD 1 0) (ws.getD 2 0) y⟩

/-- **`lean_pcs_odd_value`'s contract**, over `tabs, el_value, carry, at`. -/
def oddSem : SemC :=
  ⟨4, 0, fun _ _ _ ↦ False, fun _ ws y ↦
    y = (ws.getD 1 0).limb 0 * addressOfIndex 0 ∨ ∃ i < 3, y = (ws.getD 3 0).limb 0 *
        addressOfIndex i⟩

/-- **The contract of `lean_pcs_claim`'s pairs' loop**, over `m, pairs_g, tabs, el, cells, carry`: at
return the cells of the pairs from `m` on. -/
def loop0Sem : SemC :=
  ⟨6, 0, fun _ _ _ ↦ False, fun _ ws y ↦ ∃ k p, k < p ∧ p < 2 ^ 32 ∧ ws.getD 0 0 = gen ^ k ∧
      ws.getD 1 0 = gen ^ p ∧
    ∃ j, k ≤ j ∧ j < p ∧
        pairCells (ws.getD 3 0 * gen ^ (2 * j)) (ws.getD 4 0 * gen ^ (3 * j)) y⟩

/-- **The contract of `lean_pcs_claim`'s points' loop**, over `b, ng, point, el, ...`: at entry the
elements `el[1]` to `el[n]`, `ng = g^n`. -/
def loop1Sem : SemC :=
  ⟨10, 0, fun _ ws y ↦ ∃ n < capE, ws.getD 1 0 = gen ^ n ∧ ∃ j < n, y = (ws.getD 3 0).limb 0 *
      addressOfIndex (j + 1),
    fun _ _ _ ↦ False⟩

/-- **The points' loop's run exempt at entry**: the elements `el[b·g]`, `b` from the counter to the
bound. -/
def loop1Xpre : CRun := ⟨⟨[(3, 1)], 1⟩, 1, .val 0, .val 1⟩

/-- **Its semantic contracts** (`FnReg.semOf`). -/
def sems : List (FnId × SemC) :=
  [(fn_idx% «lean_pcs_pair», pairSem), (fn_idx% «lean_pcs_odd_value», oddSem),
      (fn_idx% «lean_pcs_claim_loop0», loop0Sem),
    (fn_idx% «lean_pcs_claim_loop1», loop1Sem)]

/-- **Their obligations, and `lean_pcs_claim`'s, are proved by hand** (`CoreMode.semB`): the points' loop
with its elements' run exempt at entry, the others with no run exempt. -/
def semFns : List (FnId × (CRun → Bool) × (CRun → Bool)) :=
  [(fn_idx% «lean_pcs_pair», (fun _ ↦ false), fun _ ↦ false),
      (fn_idx% «lean_pcs_odd_value», (fun _ ↦ false), fun _ ↦ false),
    (fn_idx% «lean_pcs_claim_loop0», (fun _ ↦ false), fun _ ↦ false),
    (fn_idx% «lean_pcs_claim_loop1», (· == loop1Xpre), fun _ ↦ false),
    (fn_idx% «lean_pcs_claim», (fun _ ↦ false), fun _ ↦ false)]

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_claim
