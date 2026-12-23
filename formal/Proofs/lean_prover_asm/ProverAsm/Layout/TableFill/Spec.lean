module

public import ProverAsm.Layout.TableFill.Set.Spec
public import ProverAsm.Layout.TableFill.Deref.Steps
public import ProverAsm.Layout.TableFill.Jump.Steps
public import ProverAsm.Layout.TableFill.Arith.Spec

/-!
# `Table::fill`'s contract

`TableFillSpec` is one clause a table (`tableKinds`: `Arith` for `XOR` and `MUL`, `SET`, `DEREF`, `JUMP`, `KECCAK`):
`tableFill_of` assembles it from the five fills' clauses (`FillClause`). `tableFill_spec`: `SET`'s, `DEREF`'s,
`JUMP`'s and `Arith`'s clauses are `set_spec`'s, `deref_spec`'s, `jump_spec`'s and `arith_spec`'s, under `memcpy`'s
and `__tls_get_addr`'s contracts and each fill's dispatch (`FillDisp`); `KECCAK`'s is a hypothesis until its fill is
proved.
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

/-- **`Table::fill`'s contract**, the fills placed at `kS`, `kD`, `kJ` and `kA`, under `memcpy`'s and
`__tls_get_addr`'s contracts with `Sr` bytes of stack, `drain`'s on a fill's job and the trampolines' with `Sj`, the
futex wake's with `Sw`, `DEREF`'s, `JUMP`'s and `Arith`'s dispatch (`FillDisp`) and `KECCAK`'s clause. -/
theorem tableFill_spec {kS kD kJ kA : Nat} (hpS : Placed ProverX64V3Clmul.Witness.TableFill.code kS)
    (hpD : Placed ProverX64V3Clmul.Witness.TableFill2.code kD)
    (hpJ : Placed ProverX64V3Clmul.Witness.TableFill3.code kJ)
    (hpA : Placed ProverX64V3Clmul.Witness.TableFill5.code kA) {rt : Runtime} {S Sr Sj Sw : Nat} (hSr : Sr + 8176 ≤ S)
    (hSj : Sj + drainFrame + 8 ≤ S - Set.O.fsz) (hSw : Sw + 8 ≤ S - Set.O.fsz)
    {cell tb : BitVec 64} {off : Nat} (hmc : MemcpySpec Sr) (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr") (hdrain : FillDrainSpec rt Sj off cell) (hjob : FillJobSpec rt Sj off cell)
    (hwake : FutexWakeSpec Sw)
    (hdD : ∀ c : Call, Entry c → c.rt = rt → c.S = S → c.tb = tb → c.kind = .deref →
      FillDisp kD Deref.O Deref.cT Deref.cD c (AfterTls c Sr 63))
    (hdJ : ∀ c : Call, Entry c → c.rt = rt → c.S = S → c.tb = tb → c.kind = .jump →
      FillDisp kJ Jump.O Jump.cT Jump.cD c (AfterTls c Sr 63))
    (hdA : ∀ x, ∀ c : Call, Entry c → c.rt = rt → c.S = S → c.tb = tb → c.kind = .arith x →
      FillDisp kA (Arith.O x) (Arith.cT x) (Arith.cD x) c (AfterTls c Sr 63))
    (hK : FillClause rt S cell tb keccakVtable .keccak) : TableFillSpec rt S cell tb off :=
  tableFill_of (fun x => Arith.arith_spec hpA hSr hmc htls hplt hdA x)
    (Set.set_spec hpS (show Sr + 2352 ≤ S by omega) hSj hSw htls hplt hdrain hjob hwake)
    (Deref.deref_spec hpD (show Sr + 8176 ≤ S from hSr) hmc htls hplt hdD)
    (Jump.jump_spec hpJ (show Sr + 7664 ≤ S by omega) hmc htls hplt hdJ) hK

end

#guard_axioms tableFill_spec

end ProverAsm.Layout.TableFill
