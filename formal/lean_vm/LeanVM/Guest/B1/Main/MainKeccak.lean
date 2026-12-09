/-
  LeanVM.Guest.B1.Main.MainKeccak

  `main`'s `KECCAK`, the node's own DA digest, exact.
-/

module

public import LeanVM.Guest.B1.Common.PathKeccak
public import LeanVM.Guest.B1.Main.Interface
public import LeanVM.Guest.B1.Main.MainCore
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«main»

/-!
# `main`'s own DA digest

`main` has one `KECCAK` (`mainK`), in the zero branch of its first `ite`, on `326` (the node verifies blobs): a fresh
pair hash of `da_verify`'s returned root `327, 328` with its challenge `329` and a zero `331`, written to `334, 335`
and stored as the node's own DA digest. `main_ite`: no other `KECCAK` in the body, the padding constants in the
branch's leading run (`iteKeccakOk`, by the kernel). `main_keccakExact`: on a node whose path holds on a reader
`rdm` of the memory and whose pair hash, when the branch is taken, writes the digest of its four message words, the
`KECCAK` is exact on any table. `main_node_keccakExact`: a valid `main` node at an honest valuation (`MVals`, whose
`pair` is the hypothesis) is exact.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec

@[expose] public section

/-- `main`'s only `KECCAK`: the pair hash of `327, 328` with `329` and a zero `331`, written to `334, 335`. -/
def mainK : Atom :=
  pairAtom (.n 327) (.n 328) (.n 329) (.n 331) (.n 330) (.n 331) (.n 332) (.n 333) (.n 333) (.n 334) (.n 335)

/-- **`main`'s `KECCAK` is `mainK`, in the zero branch on `326` of its first `ite`**, after its padding constants. -/
theorem main_ite :
    iteKeccakOk (fn% «main»).body (.n (val% «main» "s48#1")) mainK (padConsts (.n (val% «main» "s48.t.s1#1"))
      (.n (val% «main» "s48.t.s1#1[1]")) (.n (val% «main» "s48.t.s1#1[2]")) (.n (val% «main» "s48.t.s1#2"))) = true :=
      by
  decide +kernel

/-- **`main`'s `KECCAK` is exact**: on a node whose path holds on a reader `rdm` of the memory and whose pair hash,
in the branch that verifies blobs, writes the digest of the root's cells, the challenge and the zero. -/
theorem main_keccakExact {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «main»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hout : σ (.n (val% «main» "s48#1")) = 0 →
      HashesPair (σ (.n (val% «main» "root_0"))) (σ (.n (val% «main» "root_1"))) (σ (.n (val% «main» "z")))
        (σ (.n (val% «main» "s48.t.s1#1[1]"))) (σ (.n (val% «main» "s48.t.s1#0")))
        (σ (.n (val% «main» "s48.t.s1#0[1]")))) :
    KeccakExactAt coreProgram rd fn_idx% «main» σ := by
  unfold KeccakExactAt
  intro a ha
  rw [events_node find_main hw] at ha
  cases hk : a.isKeccak
  · exact keccakExact_of_not hk
  obtain ⟨rfl, h0, hcs⟩ := iteKeccak_path main_ite hw hes ha hk
  rw [mainK, pairAtom]
  exact keccakExact_hash2 (pair_msgs hcs) (hout h0)

/-- **A valid `main` node at an honest valuation is exact** on every table. -/
theorem main_node_keccakExact {t : Tree} {rdm rd : Reader} {m : MainIn} {args rets : List E}
    (hv : t.Valid coreProgram rdm args rets)
    (h : ∃ σ bufs ks, t = .node fn_idx% «main» σ bufs ks ∧ MVals rdm σ m) :
    KeccakExactAt coreProgram rd t.name t.val := by
  obtain ⟨σ, bufs, ks, rfl, hM⟩ := h
  obtain ⟨fn, hf, -, es, vs, hw, -, hes, -⟩ := id hv
  rw [find_main] at hf
  cases hf
  exact main_keccakExact hw hes hM.pair

end
end LeanVM.Guest.B1.Main
