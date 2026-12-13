/-
  Guest.Functions.VerifySub.Honest.VtH

  `verify_tables`' honest data on an honest child (`ChildSegs.H`), on the value-slot IR: the tables'
  segment's words cut in its phases.
-/

module

public import Guest.Functions.VerifySub.Segments
public import Guest.Functions.Tables.VerifyTablesComplete.AHon

/-!
# `verify_tables`' honest data

`ChildSegs.H`: the four framework words, the bytecode share's ten, the table sumcheck's `3 n`, the tables'
evaluations table by table (`chunks` of the tables' widths); the state after the run is the public input's
challenge's permutation (`H_S'`), whose run `verify_tables` returns and `keccak_claims` starts from.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Value
open Common Common.Parameters

@[expose] public section

/-- A list cut in pieces of the given lengths. -/
def chunks : List ℕ → List E → List (List E)
  | [], _ => []
  | k :: ks, l => l.take k :: chunks ks (l.drop k)

theorem chunks_length : ∀ (ks : List ℕ) (l : List E), (chunks ks l).length = ks.length
  | [], _ => rfl
  | _ :: ks, l => by simp [chunks, chunks_length ks]

theorem chunks_flatten : ∀ (ks : List ℕ) (l : List E), l.length = ks.sum →
    (chunks ks l).flatten = l
  | [], l, h => by simp at h; simp [chunks, h]
  | k :: ks, l, h => by
    simp only [List.sum_cons] at h
    rw [chunks, List.flatten_cons, chunks_flatten ks (l.drop k) (by simp; omega),
      List.take_append_drop]

theorem chunks_getElem_length : ∀ (ks : List ℕ) (l : List E), l.length = ks.sum →
    ∀ i (hi : i < (chunks ks l).length), ((chunks ks l)[i]).length = ks.getD i 0
  | [], _, _, i, hi => absurd hi (by simp [chunks])
  | k :: ks, l, h, 0, _ => by simp only [List.sum_cons] at h; simp [chunks]; omega
  | k :: ks, l, h, i + 1, hi => by
    simp only [List.sum_cons] at h
    simp only [chunks, List.getElem_cons_succ, List.getD_cons_succ]
    exact chunks_getElem_length ks (l.drop k) (by simp; omega) i (by simpa [chunks] using hi)

namespace VtHonest

/-- The sponge after the evaluations does not read the state after the run. -/
theorem s3_with (H : VtHonest) (X : KeccakState) : ({ H with S' := X } : VtHonest).s3 = H.s3 := rfl

end VtHonest

end

end LeanVM.Guest.Functions.Tables

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node
open Common Common.Parameters

@[expose] public section

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- The table sumcheck's rounds: the tables' largest log-height. -/
def nT : ℕ := (Tables.tableHeightsOf S.rowsN).foldl max 0

/-- `verify_tables`' honest data but the state after the run: the tables' segment's words cut in its
phases, the evaluations table by table. -/
noncomputable def H0 : Tables.VtHonest where
  bc := bytecode
  lm := S.logMem
  pi := Node.statementDigest iv c.statement
  weights := S.wb.1
  point := S.rG.2.1
  values := S.rG.2.2
  beta := S.wb.2
  rows := S.rowsN
  S := S.s4.state
  ev := claimedBytecodeValue c.freshClaim
  xs4 := S.xsT.take 4
  bcW := (S.xsT.drop 4).take 10
  xsR := (S.xsT.drop 14).take (3 * S.nT)
  evsT := Tables.chunks (tables.map (·.width)) (S.xsT.drop (14 + 3 * S.nT))
  bus := S.bus
  claims := S.claims
  S' := S.s4.state

/-- **`verify_tables`' honest data**: `H0`, the state after the run the public input's challenge's
permutation (`VtHonest.Ok.hS'`). -/
noncomputable def H : Tables.VtHonest := { S.H0 with S' := S.H0.s3.squeeze.2.state }

theorem H_S : S.H.S = S.s4.state := rfl

theorem H_S' : S.H.S' = S.H.s3.squeeze.2.state := by
  simp only [H, Tables.VtHonest.s3_with]

end ChildSegs

end
end LeanVM.Guest.Functions.VerifySub
