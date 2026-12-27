/-
  LeanVM.Guest.B1.LeanPcs.InterfaceC

  The completeness side of `verify_lean_pcs_statement`'s interface: on the claims and opening proofs
  of a statement, each accepted, a valid tree of the function that pops the statement's hints.
-/

module

public import LeanVM.Guest.B1.LeanPcs.Interface
public import LeanVM.Guest.Budget.Bounded
public import LeanVM.Guest.Pops
public import LeanVM.Guest.Exact.Every
public import LeanVM.Guest.B1.Bits.Tables
public import LeanVM.Guest.B1.KeccakGkr.WinTab
import LeanVM.Guest.Data.NameStrings

/-!
# `verify_lean_pcs_statement`, completely: the statement

`LeanPcsCompleteW fs cert hints T B`, in the form of `verify_sub`'s `Main.vs_completeRE`
(`B1/Main/VsDeployedE.lean`). For the claims and opening proofs `w` of the statement `st`
(`LeanPcs.statement` of the claims' bytes), each opening proof accepted by `LeanPcs.verify`, on a
memory whose layout holds the exponent table at `sqE` and the three cells the call writes at `slotE`
(`leanPcsWritten st`), the call
`verify_lean_pcs_statement(ptr slotE, ptr sqE · g^WIN_TAB_AT)` is complete at every frame pointer,
within `B w` words, returning nothing, by a tree that

* satisfies `T w`, the shape and the instruction counts of the count family;
* pops exactly the raw statement's honest hints `hints w`, stream by stream (`SameStreams`);
* is exact at every node (`ExactAt`).

The three parameters come from other modules: `hints` is the statement's honest pushes
(`Spec/Guest/Prover.lean`'s `leanPcsStatementHints` on the opening proofs), `T` and `B` the budget's
count family and bound as functions of the opening proofs. `main` reads the statement at the
deployed `fs` and `cert`.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Node (OpenedLeanPcsClaim)
open LeanVM.Guest.B1.Main (Layout)

@[expose] public section

/-- The words of a raw statement's `verify_lean_pcs_statement` call on a memory whose exponent
table is at `sqE`: its slot `slotE` and the window table. -/
noncomputable def leanPcsCallArgs (slotE sqE : ℕ) : List E :=
  [VerifySub.ptr slotE, VerifySub.ptr sqE * gen ^ winTabAt]

/-- **`verify_lean_pcs_statement` is complete on the claims and opening proofs of a statement**, by
a tree of `T`, popping `hints`, exact at every node, within `B` words. -/
def LeanPcsCompleteW (fs : FnId → ℕ) (cert : FnId → V → ℕ)
    (hints : List OpenedLeanPcsClaim → List Pop)
    (T : List OpenedLeanPcsClaim → Tree → Prop) (B : List OpenedLeanPcsClaim → ℕ) : Prop :=
  ∀ (st : LeanPcs.Statement) (w : List OpenedLeanPcsClaim),
    LeanPcs.statement (w.map (·.1)) = some st → (∀ o ∈ w, LeanPcs.verify o.1 o.2 = true) →
    ∀ (sqE slotE : ℕ) (Lin : Layout), (sqE, expTabAllWords) ∈ Lin →
      (slotE, leanPcsWritten st) ∈ Lin →
      CompleteAtDTBR fs cert 16 fn_idx% «verify_lean_pcs_statement» Lin (leanPcsCallArgs slotE sqE)
        (Returns [])
        (fun rd t ↦ (T w t ∧ SameStreams (t.pops coreProgram rd) (hints w)) ∧
          t.Every (ExactAt coreProgram rd))
        (B w)

end
end LeanVM.Guest.B1.LeanPcs
