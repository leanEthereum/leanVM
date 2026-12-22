module

public import ProverAsm.Contract.Layout.BuildCallees
public import ProverX64V3Clmul.Calib.Run
public meta import ProverX64V3Clmul.Calib.Run
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Witness.TableNCommittedColumns
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableNCommittedColumns
public import Bridge.ProverX64V3Clmul.Code.Witness.TableNCommittedColumns2
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableNCommittedColumns2
public import Bridge.ProverX64V3Clmul.Code.Witness.TableNCommittedColumns3
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableNCommittedColumns3
public import Bridge.ProverX64V3Clmul.Code.Witness.TableNCommittedColumns4
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableNCommittedColumns4
public import Bridge.ProverX64V3Clmul.Code.Witness.TableNCommittedColumns5
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableNCommittedColumns5

/-!
# The tables' `n_committed_columns`

Each `Table::n_committed_columns` is `movl $c, %eax; retq`: one block, no frame. `const_spec` proves such a leaf's
contract from its block's run (RAX the literal `c`, RSP past the return address, the callee-saved registers kept,
nothing written), and `nCommitted_spec` assembles the five tables' runs into `NCommittedSpec`. The ingested codes:
`TableNCommittedColumns5` is `Arith`'s, `TableNCommittedColumns` `SetTable`'s, `2` `DerefTable`'s, `3` `JumpTable`'s,
`4` `KeccakTable`'s.
-/

namespace ProverAsm.Layout.X64.Tables

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Calib ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 ProverX64V3Clmul.Witness

@[expose] public section

/-- A frameless leaf's entry: region 0 the return address, RSP at its start. -/
def leafS : SState := init [8] [(.rsp, .ptr 0 0)]

end

public section

variable [Host]

/-- **A leaf that returns the constant `c`**: a block from `leafS` to a `ret` with RAX the literal `c`, RSP past the
return address, the callee-saved registers kept and nothing written meets `n_committed_columns`' contract. -/
theorem const_spec {b0 : List Directive} {k : Nat} {S' : SState} {c : Nat} (hk : b0.IsInfixAt Host.prog k)
    (hx : exec b0 leafS = some (S', .ret (.load 0 0 8)))
    (hS' : S'.reg .rax = some (.lit c) ∧ S'.reg .rsp = some (.ptr 0 8) ∧ keeps leafS S' = true ∧ S'.mem = [])
    (hc : c < 2 ^ 64) (S : Nat) :
    Spec (Host.addrOf k) (fun m ↦ StackOk m S) (fun m m' ↦ Saved m m' ∧ (reg m' .rax).toNat = c ∧
      SameOutside m.dmem m'.dmem (scratch m S) ∧ m'.df = m.df) := by
  intro m hS
  have hst : StackOk m 0 := ProverX64V3Clmul.Runtime.StackOk.mono hS (Nat.zero_le _)
  let env := frameEnv m m 0 []
  have hwf : env.WF := Env.wf_of ⟨⟨hst.2.2, frame_noWrap hst⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env leafS m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((frame_rsp (m := m) 0 0).trans (BitVec.add_zero _)).symm, trivial⟩
      trivial trivial trivial
  refine exec_then hk hx hwf (fun _ h ↦ by cases h) hm0 fun st hm hpc ↦ .done _ ?_
  obtain ⟨hpc', hsp, -, hsv⟩ := leaf_done hst hwf hm0 hm hpc hS'.2.1 hS'.2.2.1 (by simp [hS'.2.2.2])
  refine ⟨hpc', hsp, hsv, ?_, fun p _ ↦ ?_, hm.df⟩
  · show (st.data.regs.get64 .rax).toNat = c
    rw [hm.regs .rax _ hS'.1]
    simp only [Sym.eval, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hc
  · refine hm.get?_mem0 hwf fun ⟨w, hw, _⟩ ↦ ?_
    rw [hS'.2.2.2] at hw
    cases hw

end

set_option Elab.async false

sym_part ncArith := exec TableNCommittedColumns5.b0 leafS
sym_part ncSet := exec TableNCommittedColumns.b0 leafS
sym_part ncDeref := exec TableNCommittedColumns2.b0 leafS
sym_part ncJump := exec TableNCommittedColumns3.b0 leafS
sym_part ncKeccak := exec TableNCommittedColumns4.b0 leafS

public section

/-- The five runs: RAX the column count, RSP past the return address, the callee-saved registers kept, nothing
written; each a `ret`. -/
theorem ncArith_ok : ncArith.exit = .ret (.load 0 0 8) ∧ ncArith.out.reg .rax = some (.lit 15) ∧
    ncArith.out.reg .rsp = some (.ptr 0 8) ∧ keeps leafS ncArith.out = true ∧ ncArith.out.mem = [] := by
  decide +kernel

theorem ncSet_ok : ncSet.exit = .ret (.load 0 0 8) ∧ ncSet.out.reg .rax = some (.lit 8) ∧
    ncSet.out.reg .rsp = some (.ptr 0 8) ∧ keeps leafS ncSet.out = true ∧ ncSet.out.mem = [] := by
  decide +kernel

theorem ncDeref_ok : ncDeref.exit = .ret (.load 0 0 8) ∧ ncDeref.out.reg .rax = some (.lit 15) ∧
    ncDeref.out.reg .rsp = some (.ptr 0 8) ∧ keeps leafS ncDeref.out = true ∧ ncDeref.out.mem = [] := by
  decide +kernel

theorem ncJump_ok : ncJump.exit = .ret (.load 0 0 8) ∧ ncJump.out.reg .rax = some (.lit 14) ∧
    ncJump.out.reg .rsp = some (.ptr 0 8) ∧ keeps leafS ncJump.out = true ∧ ncJump.out.mem = [] := by
  decide +kernel

theorem ncKeccak_ok : ncKeccak.exit = .ret (.load 0 0 8) ∧ ncKeccak.out.reg .rax = some (.lit 137) ∧
    ncKeccak.out.reg .rsp = some (.ptr 0 8) ∧ keeps leafS ncKeccak.out = true ∧ ncKeccak.out.mem = [] := by
  decide +kernel

variable [Host]

/-- One table's `n_committed_columns`, its code placed at `k`, its entry `l`. -/
theorem nc_spec {code b0 : List Directive} {k e : Nat} {l : Label} {S' : SState} {c : Nat}
    (hp : Placed code k) (he : code[e]? = some (.label l)) (hb : b0.IsInfixAt code e)
    (hx : exec b0 leafS = some (S', .ret (.load 0 0 8)))
    (hS' : S'.reg .rax = some (.lit c) ∧ S'.reg .rsp = some (.ptr 0 8) ∧ keeps leafS S' = true ∧ S'.mem = [])
    (hc : c < 2 ^ 64) (S : Nat) :
    Spec (Kraken.label! l) (fun m ↦ StackOk m S) (fun m m' ↦ Saved m m' ∧ (reg m' .rax).toNat = c ∧
      SameOutside m.dmem m'.dmem (scratch m S) ∧ m'.df = m.df) := by
  rw [hp.label he]
  have hne : b0 ≠ [] := by
    rintro rfl
    cases hx
  exact const_spec (hb.trans hp.1 hne) hx hS' hc S

/-- **`Table::n_committed_columns`' contract**, each table's, with its code placed. -/
theorem nCommitted_spec {k1 k2 k3 k4 k5 : Nat} (h1 : Placed TableNCommittedColumns5.code k1)
    (h2 : Placed TableNCommittedColumns.code k2) (h3 : Placed TableNCommittedColumns2.code k3)
    (h4 : Placed TableNCommittedColumns3.code k4) (h5 : Placed TableNCommittedColumns4.code k5) :
    NCommittedSpec := by
  intro v kind hv S
  simp only [tableKinds, tableVtables, ProverAsm.Model.Witness.Tables.tables, List.zip_cons_cons, List.zip_nil_left,
    List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hv
  rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact nc_spec h1 TableNCommittedColumns5.entry_at ((by decide +kernel : TableNCommittedColumns5.b0Offset = TableNCommittedColumns5.entryOffset) ▸
      TableNCommittedColumns5.b0_in_code) (ncArith_ok.1 ▸ ncArith.run) ncArith_ok.2 (by decide) S
  · exact nc_spec h1 TableNCommittedColumns5.entry_at ((by decide +kernel : TableNCommittedColumns5.b0Offset = TableNCommittedColumns5.entryOffset) ▸
      TableNCommittedColumns5.b0_in_code) (ncArith_ok.1 ▸ ncArith.run) ncArith_ok.2 (by decide) S
  · exact nc_spec h2 TableNCommittedColumns.entry_at ((by decide +kernel : TableNCommittedColumns.b0Offset = TableNCommittedColumns.entryOffset) ▸
      TableNCommittedColumns.b0_in_code) (ncSet_ok.1 ▸ ncSet.run) ncSet_ok.2 (by decide) S
  · exact nc_spec h3 TableNCommittedColumns2.entry_at ((by decide +kernel : TableNCommittedColumns2.b0Offset = TableNCommittedColumns2.entryOffset) ▸
      TableNCommittedColumns2.b0_in_code) (ncDeref_ok.1 ▸ ncDeref.run) ncDeref_ok.2 (by decide) S
  · exact nc_spec h4 TableNCommittedColumns3.entry_at ((by decide +kernel : TableNCommittedColumns3.b0Offset = TableNCommittedColumns3.entryOffset) ▸
      TableNCommittedColumns3.b0_in_code) (ncJump_ok.1 ▸ ncJump.run) ncJump_ok.2 (by decide) S
  · exact nc_spec h5 TableNCommittedColumns4.entry_at ((by decide +kernel : TableNCommittedColumns4.b0Offset = TableNCommittedColumns4.entryOffset) ▸
      TableNCommittedColumns4.b0_in_code) (ncKeccak_ok.1 ▸ ncKeccak.run) ncKeccak_ok.2 (by decide) S

end

#guard_axioms nCommitted_spec

end ProverAsm.Layout.X64.Tables
