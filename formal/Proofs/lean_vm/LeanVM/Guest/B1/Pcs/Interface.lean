/-
  LeanVM.Guest.B1.Pcs.Interface

  The interface of B1 for `verify_lean_pcs_statement`: what a call establishes, what its caller
  establishes, and its soundness statement with its claims and opening proofs named.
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
`PCS_MAX_CLAIMS` claims, reads each claim's bytes and verifies its opening proof as `LeanPcs.verify`
does, and writes the statement of the claims' bytes to the three cells at `slot`: the first three of
a statement's five in the leanPCS table, `main` writing the other two (`pcsWritten`).

* `PcsStatementOut rd slot w`: what a call establishes for the claims `w`, each its bytes with its
  opening proof;
* `pcsRets w`: what the call returns for them, `g^k` for `k` claims;
* `PcsPre`: what its caller establishes, the window table and the split tables at `tabs`;
* `PcsSoundW wOf`: its soundness, the claims named by `wOf` off the valuation, the memory and the
  frame map, as `Main.SubSoundW` for `verify_sub`.

`main` reads this module alone of leanPCS's (`Main/Interface.lean`, `LoopsC.lean`'s `CalleesWC`).
The roles inside the check are `Pcs/Roles.lean`'s, its completeness `Pcs/InterfaceC.lean`'s.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node

@[expose] public section

/-- `PCS_MAX_CLAIMS`: the most claims of a statement. -/
abbrev pcsMaxClaims : ℕ := guest_const% PCS_MAX_CLAIMS

/-- **What a call returns for the claims `w`**: `g^k` for its `k` claims, which `main` multiplies
into its chain `pcs_opened` to cap a node's raw opening proofs. -/
def pcsRets (w : List OpenedPcsClaim) : List E := [gen ^ w.length]

/-- **The cells `verify_lean_pcs_statement` writes at a slot**: the first three of a statement's
five (`Prover.pcsStatementCells`), its `40` bytes then eight zero bytes. -/
def pcsWritten (st : LeanPcs.Statement) : List E := (LeanVM.Guest.Prover.pcsStatementCells st).take 3

/-- A byte list's bytes, zero past its end, are those of the list before zeros. -/
theorem getD_append_zeros (s : List UInt8) (m k : ℕ) :
    ((s ++ List.replicate m 0)[k]?).getD 0 = (s[k]?).getD 0 := by
  simp only [List.getElem?_append, List.getElem?_replicate]
  split
  · rfl
  · rename_i h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
    split <;> rfl

/-- **The written cells are the cells of the statement's `40` bytes then eight zero bytes.** -/
theorem pcsWritten_eq (st : LeanPcs.Statement) :
    pcsWritten st = LeanVM.Guest.Prover.cellsOfBytes (st.toList ++ List.replicate 8 0) := by
  have h40 : st.toList.length = 40 := Vector.length_toList
  rw [pcsWritten, LeanVM.Guest.Prover.pcsStatementCells, LeanVM.Node.pcsStatementBytes,
    LeanVM.Guest.Prover.cellsOfBytes, LeanVM.Guest.Prover.cellsOfBytes, List.length_append,
    List.length_append, h40, List.length_replicate, List.length_replicate, ← List.map_take]
  refine List.map_congr_left fun i _ ↦ ?_
  simp only [LeanVM.Guest.Prover.cellOfBytes, LeanVM.Protocol.KeccakHash.littleEndianLane,
    List.getD_eq_getElem?_getD, List.getElem?_drop, getD_append_zeros]

theorem length_pcsWritten (st : LeanPcs.Statement) : (pcsWritten st).length = 3 := by
  rw [pcsWritten_eq, LeanVM.Guest.Prover.cellsOfBytes, List.length_map, List.length_range,
    List.length_append, Vector.length_toList, List.length_replicate]

/-- **What a `verify_lean_pcs_statement(slot, tabs)` call establishes for the claims `w`**, each its
bytes with its opening proof: the three cells at `slot` are the first three cells of the statement
of the claims' bytes, in order, and every opening proof is accepted. -/
def PcsStatementOut (rd : Reader) (slot : E) (w : List OpenedPcsClaim) : Prop :=
  ∃ st : LeanPcs.Statement,
    LeanPcs.statement (w.map (·.1)) = some st ∧
    ReadsAt rd slot (pcsWritten st) ∧
    ∀ o ∈ w, LeanPcs.verify o.1 o.2 = true

/-- **What `verify_lean_pcs_statement`'s callers establish**: the bit-window table and the split
tables at `tabs` (`exponent_tables`' last sections, `main`'s `tabs = g_squares · g^WIN_TAB_AT`). The
check reads no other table. -/
def PcsPre (rd : Reader) : List E → Prop
  | [_, tabs] => WinTabs rd tabs ∧ SplitTabs rd tabs
  | _ => False

/-- **`verify_lean_pcs_statement`'s statement, its claims and opening proofs named by `wOf`**: on a
memory image of at most `2^32` words, under a call relation that unfolds at `V` and lies below
`coreProgram.Rel`, a run of its body whose `tabs` holds the tables returns `pcsRets` of the claims
`wOf rd σ V`, and the three cells at its `slot` hold their statement, every opening proof
accepted. -/
def PcsSoundW (wOf : Reader → Val → FrameMap → List OpenedPcsClaim) : Prop :=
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
theorem PcsStatementOut.length {rd : Reader} {slot : E} {w : List OpenedPcsClaim}
    (h : PcsStatementOut rd slot w) : 1 ≤ w.length ∧ w.length ≤ LeanPcs.maxClaimsPerStatement := by
  obtain ⟨st, hst, -, -⟩ := h
  have hl := LeanPcs.length_of_statement_eq_some hst
  rwa [List.length_map] at hl

end
end LeanVM.Guest.B1.Pcs
