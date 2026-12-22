/-
  LeanVM.Guest.B1.Pcs.Interface

  The interface of B1 for `verify_lean_pcs_statement`: what a call establishes, what its caller
  establishes, and its soundness statement with its claims and openings named.
-/

module

public import Security.GuestSoundness
public import Spec.Guest.Prover
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.ExpTables
public import LeanVM.Guest.B1.Main.Frames
import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_lean_pcs_statement
import LeanVM.Facts.NodeRelation

/-!
# `verify_lean_pcs_statement`: the interface

`verify_lean_pcs_statement(slot, tabs)` checks one raw leanPCS statement: it reads a count of `1` to
`PCS_MAX_CLAIMS` claims, reads each claim's bytes and verifies its opening as `LeanPcs.verify` does,
and writes the statement of the claims' bytes to the three cells at `slot`.

* `pcsCells`: a statement's cells, `PCS_CELLS`;
* `PcsStatementOut rd slot w`: what a call establishes for the claims `w`, each its bytes with its
  opening;
* `pcsRets w`: what the call returns for them, the place of the node's count of raw openings;
* `PcsPre`: what its caller establishes, the window table and the split tables at `tabs`;
* `PcsSoundW wOf`: its soundness, the claims named by `wOf` off the valuation, the memory and the
  frame map, as `Main.SubSoundW` for `verify_sub`.

`main` reads this module alone of leanPCS's (`Main/Interface.lean`, `LoopsC.lean`'s `CalleesWC`).
The roles inside the check are `Pcs/Roles.lean`'s, its completeness `Pcs/InterfaceC.lean`'s.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node

@[expose] public section

/-- `PCS_CELLS`: a leanPCS statement's cells in a list, its five 8-byte words two a cell. -/
abbrev pcsCells : ℕ := guest_const% PCS_CELLS

/-- `PCS_MAX_CLAIMS`: the most claims of a statement. -/
abbrev pcsMaxClaims : ℕ := guest_const% PCS_MAX_CLAIMS

/-- **What a call returns for the claims `w`**: nothing.

This is the place of the node's count of raw openings. If the function returns `g^k` for its `k`
claims, this becomes `[gen ^ w.length]`, and `Main.rawPcsRets` reads the same word off `main`'s
chain. No other statement of this module changes. -/
def pcsRets (_w : List (Bytes × Proof)) : List E := []

/-- **What a `verify_lean_pcs_statement(slot, tabs)` call establishes for the claims `w`**, each its
bytes with its opening: the three cells at `slot` are the cells of the statement of the claims'
bytes, in order, and every opening is accepted. -/
def PcsStatementOut (rd : Reader) (slot : E) (w : List (Bytes × Proof)) : Prop :=
  ∃ st : LeanPcs.Statement,
    LeanPcs.statement (w.map (·.1)) = some st ∧
    ReadsAt rd slot (LeanVM.Guest.Prover.pcsStatementCells st) ∧
    ∀ o ∈ w, LeanPcs.verify o.1 o.2 = true

/-- **What `verify_lean_pcs_statement`'s callers establish**: the bit-window table and the split
tables at `tabs` (`exponent_tables`' last sections, `main`'s `tabs = g_squares · g^WIN_TAB_AT`). The
check reads no other table. -/
def PcsPre (rd : Reader) : List E → Prop
  | [_, tabs] => WinTabs rd tabs ∧ SplitTabs rd tabs
  | _ => False

/-- **`verify_lean_pcs_statement`'s statement, its claims and openings named by `wOf`**: on a memory
image of at most `2^32` words, under a call relation that unfolds at `V` and lies below
`coreProgram.Rel`, a run of its body whose `tabs` holds the tables returns `pcsRets` of the claims
`wOf rd σ V`, and the three cells at its `slot` hold their statement, every opening accepted. -/
def PcsSoundW (wOf : Reader → Val → FrameMap → List (Bytes × Proof)) : Prop :=
  ∀ {κ : ℕ} (L : MemoryImage κ), κ ≤ 32 → ∀ (rd : Reader), rd = L.read →
    ∀ (C : CallRel) (V : FrameMap), UnfoldsV rd C V → CallRel.Le C (coreProgram.Rel rd) →
      ∀ (σ : Val) (rets : List E),
        Stmt.HoldsList C rd σ (Fn.body fn% «verify_lean_pcs_statement») False (fun rs ↦ rs = rets) →
        PcsPre rd ((fn% «verify_lean_pcs_statement»).params.map σ) →
          rets = pcsRets (wOf rd σ V) ∧
            PcsStatementOut rd (σ (.n (val% «verify_lean_pcs_statement» "slot"))) (wOf rd σ V)

/-! ## What a caller reads of them -/

/-- The exponent table's window and split sections are the tables at `g_squares · g^WIN_TAB_AT`. -/
theorem pcsPre_of_exp {rd : Reader} {gsq slot : E} (hwin : ExpWinTab rd gsq)
    (hsplit : ExpSplitTab rd gsq) : PcsPre rd [slot, gsq * gen ^ winTabAt] := by
  refine ⟨fun n hn ↦ ?_, fun b hb n hn ↦ ?_⟩
  · rw [loadHolds_mul_gen_pow]
    exact hwin n hn
  · rw [loadHolds_mul_gen_pow, loadHolds_mul_gen_pow, ← Nat.add_assoc, ← Nat.add_assoc,
      ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
    exact hsplit b hb n hn

/-- The claims a call establishes its statement for are `1` to `LeanPcs.maxClaimsPerStatement`. -/
theorem PcsStatementOut.length {rd : Reader} {slot : E} {w : List (Bytes × Proof)}
    (h : PcsStatementOut rd slot w) : 1 ≤ w.length ∧ w.length ≤ LeanPcs.maxClaimsPerStatement := by
  obtain ⟨st, hst, -, -⟩ := h
  have hl := LeanPcs.length_of_statement_eq_some hst
  rwa [List.length_map] at hl

end
end LeanVM.Guest.B1.Pcs
