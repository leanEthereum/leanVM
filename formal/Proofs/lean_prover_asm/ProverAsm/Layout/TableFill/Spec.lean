module

public import ProverAsm.Layout.TableFill.Set.Spec
public import ProverAsm.Layout.TableFill.Deref.Head
public import ProverAsm.Layout.TableFill.Jump.Head
public import ProverAsm.Layout.TableFill.Arith.Spec
public import ProverAsm.Layout.TableFill.Keccak.Spec

/-!
# `Table::fill`'s contract

`TableFillSpec` is one clause a table (`tableKinds`: `Arith` for `XOR` and `MUL`, `SET`, `DEREF`, `JUMP`, `KECCAK`):
`tableFill_of` assembles it from the five fills' clauses (`FillClause`). `tableFill_spec`: the clauses are
`arith_spec`'s, `set_spec`'s, `deref_spec`'s, `jump_spec`'s and `keccak_spec`'s, under `memcpy`'s and
`__tls_get_addr`'s contracts, `drain`'s, the trampolines' and the futex wake's. `KECCAK`'s frame (`72464` bytes) is the
largest, so the stack bounds are its.
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Tables (TableKind)
open ProverAsm.Statement.Commit.X64 (Scratches)

@[expose] public section

variable [Host]

/-- **A fill's clause** of `TableFillSpec`: the fill `v.fill` of the table `kind` meets its contract on every call
whose scratches' first thread block is `tb` and offset `off`. -/
def FillClause (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat) (v : TableVtable) (kind : TableKind) :
    Prop :=
  ∀ σ T pool wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off →
    SpecOrStop (Kraken.label! v.fill) (TableFillPre rt S σ T pool wp cell tb sc kind a)
      (TableFillPost rt S σ T pool wp cell tb sc kind a)

/-- **`TableFillSpec` from the five fills' clauses.** -/
theorem tableFill_of {rt : Runtime} {S : Nat} {cell tb : BitVec 64} {off : Nat}
    (hA : ∀ isXor, FillClause rt S cell tb off arithVtable (.arith isXor))
    (hS : FillClause rt S cell tb off setVtable .set) (hD : FillClause rt S cell tb off derefVtable .deref)
    (hJ : FillClause rt S cell tb off jumpVtable .jump) (hK : FillClause rt S cell tb off keccakVtable .keccak) :
    TableFillSpec rt S cell tb off := by
  intro v kind hk σ T pool wp sc a htb hoff
  simp only [tableKinds, tableVtables, ProverAsm.Model.Witness.Tables.tables, List.zip_cons_cons, List.zip_nil_right,
    List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hA true σ T pool wp sc a htb hoff
  · exact hA false σ T pool wp sc a htb hoff
  · exact hS σ T pool wp sc a htb hoff
  · exact hD σ T pool wp sc a htb hoff
  · exact hJ σ T pool wp sc a htb hoff
  · exact hK σ T pool wp sc a htb hoff

/-- **`Table::fill`'s contract**, the fills placed at `kS`, `kD`, `kJ`, `kK` and `kA`, under `memcpy`'s and
`__tls_get_addr`'s contracts with `Sr` bytes of stack, `drain`'s on a fill's job and the trampolines' with `Sj`, and
the futex wake's with `Sw`. -/
theorem tableFill_spec {kS kD kJ kK kA : Nat} (hpS : Placed ProverX64V3Clmul.Witness.TableFill.code kS)
    (hpD : Placed ProverX64V3Clmul.Witness.TableFill2.code kD)
    (hpJ : Placed ProverX64V3Clmul.Witness.TableFill3.code kJ)
    (hpK : Placed ProverX64V3Clmul.Witness.TableFill4.code kK)
    (hpA : Placed ProverX64V3Clmul.Witness.TableFill5.code kA) {rt : Runtime} {S Sr Sj Sw : Nat}
    (hSr : Sr + 72464 ≤ S) (hSj : Sj + drainFrame + 8 ≤ S - 72464) (hSw : Sw + 8 ≤ S - 72464)
    {cell tb : BitVec 64} {off : Nat} (hmc : MemcpySpec Sr) (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr") (hdrain : FillDrainSpec rt Sj off cell) (hjob : FillJobSpec rt Sj off cell)
    (hwake : FutexWakeSpec Sw) : TableFillSpec rt S cell tb off :=
  -- the other frames are smaller than `KECCAK`'s
  have leR : ∀ {n}, n ≤ 72464 → Sr + n ≤ S := fun hn => Nat.le_trans (Nat.add_le_add_left hn Sr) hSr
  have le : ∀ {a n}, n ≤ 72464 → a ≤ S - 72464 → a ≤ S - n := fun hn h => Nat.le_trans h (Nat.sub_le_sub_left hn S)
  tableFill_of
    (Arith.arith_spec hpA (leR (n := 8176) (by decide)) (le (n := 8176) (by decide) hSj)
      (le (n := 8176) (by decide) hSw) hmc htls hplt hdrain hjob hwake)
    (Set.set_spec hpS (leR (n := 2352) (by decide)) (le (n := 2352) (by decide) hSj) (le (n := 2352) (by decide) hSw)
      htls hplt hdrain hjob hwake)
    (Deref.deref_spec hpD (leR (n := 8176) (by decide)) (le (n := 8176) (by decide) hSj)
      (le (n := 8176) (by decide) hSw) hmc htls hplt hdrain hjob hwake)
    (Jump.jump_spec hpJ (leR (n := 7664) (by decide)) (le (n := 7664) (by decide) hSj)
      (le (n := 7664) (by decide) hSw) hmc htls hplt hdrain hjob hwake)
    (Keccak.keccak_spec hpK hSr hSj hSw hmc htls hplt hdrain hjob hwake)

end

#guard_axioms tableFill_spec

end ProverAsm.Layout.TableFill
