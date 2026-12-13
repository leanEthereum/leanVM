/-
  Guest.Functions.VerifySub.Honest.Defs

  An honest child's data `verify_sub` hands its slots and keeps in its own buffers, on the value-slot
  IR: the state `verify_bus_gkr` returned (`gkSt`), the own buffers' words (`ownW`).
-/

module

public import Guest.Functions.VerifySub.Honest.Kids
public import Guest.Functions.VerifySub.Completeness.Own
public import Guest.Functions.Tables.VerifyTablesComplete.ADefs

/-!
# The honest child's data

`ChildSegs.gkSt pv`: the state whose run `verify_bus_gkr` returned at its result `0`, a state of the
capacity of `S.s4.state` (`gkSt_cap`); `verify_tables` reads only its capacity.

`ChildSegs.ownW`: the eighteen own buffers' honest words, in allocation order (`vsAllocVars`): `claim_pool`,
the stream padded, `table_rows`, `dims_g`, `kappa_base`, `zeta`, `ood_z`, `ood_value`, `fp_w`, `chi`,
`idx_tab`, `bc_point`, `z_vals`, `slices`, `rho` (the `KECCAK` table's point's first `τ` coordinates, then
one squeeze of the state `keccak_claims` returns), `word_weights` (`keccak_claims`' weights), the ring
map's challenges, `c_table`.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory
open Common Common.Parameters Pcs.Verifier

@[expose] public section

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- `verify_bus_gkr`'s result among the results before. -/
def gkRes (pv : List (List E × Main.Layout)) : List E × Main.Layout := pv.getD 8 ([], [])

open Classical in
/-- **The run `verify_bus_gkr` returned**: the address its result `0` names and a state of `S.s4.state`'s
capacity it holds there (`(0, S.s4.state)` when there is none). -/
noncomputable def gkRun (pv : List (List E × Main.Layout)) : ℕ × KeccakState :=
  if h : ∃ p : ℕ × KeccakState, capOf p.2 = capOf S.s4.state ∧ (gkRes pv).1.getD 0 0 = ptr p.1 ∧
      (p.1, cellsList p.2) ∈ (gkRes pv).2 then Classical.choose h else (0, S.s4.state)

/-- The state whose run `verify_bus_gkr` returned. -/
noncomputable def gkSt (pv : List (List E × Main.Layout)) : KeccakState := (S.gkRun pv).2

theorem gkSt_cap (pv : List (List E × Main.Layout)) : capOf (S.gkSt pv) = capOf S.H.S := by
  unfold gkSt gkRun
  split
  · next h => exact (Classical.choose_spec h).1
  · rfl

/-- **The run `verify_bus_gkr` returned is at the address its result `0` names**, when it returned one. -/
theorem gkRun_spec {pv : List (List E × Main.Layout)} {q : ℕ} {S' : KeccakState} (hc : capOf S' = capOf S.s4.state)
    (h1 : (gkRes pv).1.getD 0 0 = ptr q) (h2 : (q, cellsList S') ∈ (gkRes pv).2) :
    (gkRes pv).1.getD 0 0 = ptr (S.gkRun pv).1 ∧ ((S.gkRun pv).1, cellsList (S.gkSt pv)) ∈ (gkRes pv).2 := by
  have h : ∃ p : ℕ × KeccakState, capOf p.2 = capOf S.s4.state ∧ (gkRes pv).1.getD 0 0 = ptr p.1 ∧
      (p.1, cellsList p.2) ∈ (gkRes pv).2 := ⟨(q, S'), hc, h1, h2⟩
  unfold gkSt gkRun
  split
  · next h' => exact (Classical.choose_spec h').2
  · next h' => exact absurd h h'

/-- The stacked opening's target: the batched claims' values at `λ`. -/
noncomputable def target : E := batchTarget (stackClaims S.layout S.kc.1 S.rs.1 S.rs.2 S.ood) S.lam

/-- The ring map's coefficients. -/
noncomputable def ctab : List E :=
  ringCoefficients (S.rchs.take ringMapWidth) (S.rchs.drop ringMapWidth)

/-- `rho`'s words: the `KECCAK` table's point's first `τ` coordinates, then one squeeze of the state
`keccak_claims` returns. -/
noncomputable def rhoW : List E := S.kPt.take S.τ ++ ((⟨S.kcSt, []⟩ : Fs).squeezeN 1).1

/-- **The own buffers' honest words**, in allocation order. -/
noncomputable def ownW : List (List E) :=
  [S.H.poolW, vsStreamW (Coverage.childStream bytecode iv c), S.rowsN.map eOfNat, vsDimsW S.logMem S.hs,
    vsKbW S.logMem S.hs, S.rG.2.1, S.oodZ, [S.oodV], S.wb.1, S.H.chiW, Tables.vtIdxcW, S.H.slots,
    S.kc.2.1, S.kc.2.2, S.rhoW, S.kcWs, S.rchs, S.ctab]

theorem ownW_length : S.ownW.length = 18 := rfl

end ChildSegs

end
end LeanVM.Guest.Functions.VerifySub
