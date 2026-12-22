module

public import ProverAsm.Bus.X64.Balance.Decompose.Need

/-!
# `prove_balance`'s decomposition: the model as the code's loops

`restScript` (`busDecompose` from `(w, β, ζ)`) as the code runs it: the sides loop (`sidesRun`, side `l`'s
`decomposeProve` with its blocks, layout, weights, `β` and owners, `sideProve`), then the bytecode's share
(`rest_eq`). One side as the code runs it: the blocks loop over the first `b` blocks (`blocksRun`, one
`decomposeStep` a pass, `blocksRun_succ`), then the jobs (`sideProve_eq`).
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Verifier
open ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Balance

@[expose] public section

/-- Side `l`'s blocks. -/
def sideBlks (a : BalanceArgs) : Nat → List Block
  | 0 => push a
  | 1 => pull a
  | _ => count a

/-- Side `l`'s layout. -/
def sideLay (a : BalanceArgs) (l : Nat) : LeafLayout := (lays a).getD l ⟨0, []⟩

/-- Side `l`'s owners. -/
def sideOwners (a : BalanceArgs) (l : Nat) : List (Option (Nat × Nat)) := (ownersOfLayout a.L).getD l []

/-- The forms every side starts from: `BusForm::new` of each table's width. -/
def forms0 : Array BusForm := (tableSpans.map fun t ↦ BusForm.new t.2).toArray

/-- **Side `l`'s `decompose_prove`**, after the claims `claims`. -/
def sideProve (a : BalanceArgs) (r : List E × E × List E) (l : Nat) (claims : List ColumnClaim) :
    Script (Array BusForm × List ColumnClaim) :=
  decomposeProve (sideBlks a l) (sideLay a l) a.colsA r.2.2 (sideW r.1 l) (sideBeta r.2.1 l) (sideOwners a l)
    forms0 claims

/-- **The sides loop's first `s` passes**: the sides' forms so far, the claims so far. -/
def sidesRun (a : BalanceArgs) (r : List E × E × List E) :
    Nat → Script (List (Array BusForm) × List ColumnClaim)
  | 0 => .ret ([], [])
  | s + 1 => (sidesRun a r s).bind fun st ↦ (sideProve a r s st.2).bind fun x ↦ .ret (st.1 ++ [x.1], x.2)

/-- **The rest of `proveBalance`** is the sides loop's three passes, then the bytecode's share. -/
theorem rest_eq (a : BalanceArgs) (r : List E × E × List E) :
    restScript a r = (sidesRun a r 3).bind fun st ↦
      (proveBytecodeShare (push a) r.2.2 r.1 (publicCols a.L.bytecode.toArray)).bind fun _ ↦
        .ret ⟨st.2, r.2.2, st.1⟩ := by
  obtain ⟨w, beta, zeta⟩ := r
  simp only [restScript, busDecompose, sidesRun, sideProve, sideBlks, sideLay, sideOwners, sideW, sideBeta,
    lays, script_bind_assoc, script_ret_bind, List.nil_append, List.cons_append]
  rfl

/-- **The blocks loop's first `b` passes** of side `l`: the forms and the jobs so far. -/
def blocksRun (a : BalanceArgs) (r : List E × E × List E) (l : Nat) (claims : List ColumnClaim) (b : Nat) :
    Array BusForm × List (Nat × Nat) :=
  ((sideBlks a l).zipIdx.take b).foldl
    (decomposeStep (sideLay a l) r.2.2 (sideW r.1 l) (sideBeta r.2.1 l) (sideOwners a l) claims) (forms0, [])

/-- **A pass of the blocks loop**: block `b` decomposed. -/
theorem blocksRun_succ {a : BalanceArgs} {r : List E × E × List E} {l : Nat} {claims : List ColumnClaim} {b : Nat}
    (hb : b < (sideBlks a l).length) :
    blocksRun a r l claims (b + 1) =
      decomposeStep (sideLay a l) r.2.2 (sideW r.1 l) (sideBeta r.2.1 l) (sideOwners a l) claims
        (blocksRun a r l claims b) ((sideBlks a l)[b], b) := by
  have hz : b < (sideBlks a l).zipIdx.length := by rw [List.length_zipIdx]; exact hb
  rw [blocksRun, blocksRun, List.take_add_one, List.getElem?_eq_getElem hz, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil, List.getElem_zipIdx, Nat.zero_add]

/-- **A side is its blocks loop, then its jobs.** -/
theorem sideProve_eq (a : BalanceArgs) (r : List E × E × List E) (l : Nat) (claims : List ColumnClaim) :
    sideProve a r l claims =
      (evalJobs a.colsA r.2.2 (blocksRun a r l claims (sideBlks a l).length).2 claims).bind fun c ↦
        .ret ((blocksRun a r l claims (sideBlks a l).length).1, c) := by
  have : (sideBlks a l).zipIdx.take (sideBlks a l).length = (sideBlks a l).zipIdx :=
    List.take_of_length_le (by rw [List.length_zipIdx])
  simp only [sideProve, decomposeProve, blocksRun, this]

end

end ProverAsm.Bus.X64.Balance.Decompose
