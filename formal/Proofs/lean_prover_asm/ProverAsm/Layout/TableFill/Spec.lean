module

public import ProverAsm.Layout.TableFill.Set.Spec

/-!
# `Table::fill`'s contract

`TableFillSpec` is one clause a table (`tableKinds`: `Arith` for `XOR` and `MUL`, `SET`, `DEREF`, `JUMP`, `KECCAK`):
`tableFill_of` assembles it from the five fills' clauses (`FillClause`). `tableFill_spec`: `SET`'s clause is
`set_spec`'s, under `__tls_get_addr`'s contract and `SET`'s dispatch (`FillDisp`); the other four are hypotheses until
their fills are proved.
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Tables (TableKind)
open ProverAsm.Statement.Commit.X64 (Scratches)

@[expose] public section

variable [Host]

/-- **A fill's clause** of `TableFillSpec`: the fill `v.fill` of the table `kind` meets its contract on every call. -/
def FillClause (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (v : TableVtable) (kind : TableKind) : Prop :=
  ∀ σ T pool wp (sc : Scratches) a, SpecOrStop (Kraken.label! v.fill) (TableFillPre rt S σ T pool wp cell tb sc kind a)
    (TableFillPost rt S σ T pool wp cell tb sc kind a)

/-- **`TableFillSpec` from the five fills' clauses.** -/
theorem tableFill_of {rt : Runtime} {S : Nat} {cell tb : BitVec 64} {off : Nat}
    (hA : ∀ isXor, FillClause rt S cell tb arithVtable (.arith isXor))
    (hS : ∀ σ T pool wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off →
      SpecOrStop (Kraken.label! setVtable.fill) (TableFillPre rt S σ T pool wp cell tb sc .set a)
        (TableFillPost rt S σ T pool wp cell tb sc .set a))
    (hD : FillClause rt S cell tb derefVtable .deref) (hJ : FillClause rt S cell tb jumpVtable .jump)
    (hK : FillClause rt S cell tb keccakVtable .keccak) : TableFillSpec rt S cell tb off := by
  intro v kind hk σ T pool wp sc a htb hoff
  simp only [tableKinds, tableVtables, ProverAsm.Model.Witness.Tables.tables, List.zip_cons_cons, List.zip_nil_right,
    List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hA true σ T pool wp sc a
  · exact hA false σ T pool wp sc a
  · exact hS σ T pool wp sc a htb hoff
  · exact hD σ T pool wp sc a
  · exact hJ σ T pool wp sc a
  · exact hK σ T pool wp sc a

/-- **`Table::fill`'s contract**, `SET`'s fill placed at `k`, under `__tls_get_addr`'s contract with `Sr` bytes of stack,
`drain`'s on a fill's job and the trampolines' with `Sj`, the futex wake's with `Sw`, and the other fills' clauses. -/
theorem tableFill_spec {k : Nat} (hp : Placed ProverX64V3Clmul.Witness.TableFill.code k) {rt : Runtime} {S Sr Sj Sw : Nat}
    (hSr : Sr + Set.O.fsz ≤ S) (hSj : Sj + drainFrame + 8 ≤ S - Set.O.fsz)
    (hSw : Sw + 8 ≤ S - Set.O.fsz) {cell tb : BitVec 64} {off : Nat} (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr") (hdrain : FillDrainSpec rt Sj off cell) (hjob : FillJobSpec rt Sj off cell)
    (hwake : FutexWakeSpec Sw)
    (hA : ∀ isXor, FillClause rt S cell tb arithVtable (.arith isXor))
    (hD : FillClause rt S cell tb derefVtable .deref) (hJ : FillClause rt S cell tb jumpVtable .jump)
    (hK : FillClause rt S cell tb keccakVtable .keccak) : TableFillSpec rt S cell tb off :=
  tableFill_of hA (Set.set_spec hp hSr hSj hSw htls hplt hdrain hjob hwake) hD hJ hK

end

#guard_axioms tableFill_spec

end ProverAsm.Layout.TableFill
