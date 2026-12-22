module

public import ProverAsm.Layout.X64.Tables.CallocPad
public meta import ProverAsm.Layout.X64.Tables.CallocPad
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Witness.TablePadding2
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TablePadding2
public import Bridge.ProverX64V3Clmul.Code.Witness.TablePadding3
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TablePadding3
public import Bridge.ProverX64V3Clmul.Code.Witness.TablePadding4
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TablePadding4
public import Bridge.ProverX64V3Clmul.Code.Witness.TablePadding5
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TablePadding5

/-!
# `Table::padding` of `Arith`, `SetTable`, `DerefTable` and `JumpTable`

The trait's default `padding`, instantiated four times (`TablePadding3` `Arith`'s, `TablePadding4` `SetTable`'s,
`TablePadding2` `DerefTable`'s, `TablePadding5` `JumpTable`'s): each is a padding by `calloc` (`CallocPad`) of the
table's column count. The runs of each function's four blocks are checked here; `callocPadding_spec` gives the four
tables' `Table::padding` contracts.
-/

namespace ProverAsm.Layout.X64.Tables

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Contract.Layout ProverX64V3Clmul.Witness
open ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Tables (TableKind)

set_option Elab.async false

sym_part aHead := exec TablePadding3.b0 entryS
sym_part aTst := exec TablePadding3.b1 backS
sym_part aFill := exec TablePadding3.b2 aTst.out
sym_part aFail := exec TablePadding3.b3 aTst.out

sym_part sHead := exec TablePadding4.b0 entryS
sym_part sTst := exec TablePadding4.b1 backS
sym_part sFill := exec TablePadding4.b2 sTst.out
sym_part sFail := exec TablePadding4.b3 sTst.out

sym_part dHead := exec TablePadding2.b0 entryS
sym_part dTst := exec TablePadding2.b1 backS
sym_part dFill := exec TablePadding2.b2 dTst.out
sym_part dFail := exec TablePadding2.b3 dTst.out

sym_part jHead := exec TablePadding5.b0 entryS
sym_part jTst := exec TablePadding5.b1 backS
sym_part jFill := exec TablePadding5.b2 jTst.out
sym_part jFail := exec TablePadding5.b3 jTst.out

public section

theorem a_ok : aHead.exit = .call "calloc" ∧ HeadOk 15 aHead.out ∧ aTst.exit = .cond tstC TablePadding3.label_2 ∧
    aFill.exit = .ret (.load 0 16 8) ∧ FillOk 15 aFill.out ∧ aFail.exit = .call handleError := by decide +kernel

theorem s_ok : sHead.exit = .call "calloc" ∧ HeadOk 8 sHead.out ∧ sTst.exit = .cond tstC TablePadding4.label_2 ∧
    sFill.exit = .ret (.load 0 16 8) ∧ FillOk 8 sFill.out ∧ sFail.exit = .call handleError := by decide +kernel

theorem d_ok : dHead.exit = .call "calloc" ∧ HeadOk 15 dHead.out ∧ dTst.exit = .cond tstC TablePadding2.label_2 ∧
    dFill.exit = .ret (.load 0 16 8) ∧ FillOk 15 dFill.out ∧ dFail.exit = .call handleError := by decide +kernel

theorem j_ok : jHead.exit = .call "calloc" ∧ HeadOk 14 jHead.out ∧ jTst.exit = .cond tstC TablePadding5.label_2 ∧
    jFill.exit = .ret (.load 0 16 8) ∧ FillOk 14 jFill.out ∧ jFail.exit = .call handleError := by decide +kernel

variable [Host]

/-- The four functions, placed, are paddings by `calloc`. -/
theorem a_code {k : Nat} (hp : Placed TablePadding3.code k) :
    PadCode (k + TablePadding3.b0Offset) (k + TablePadding3.b3Offset) 15 TablePadding3.label_2 TablePadding3.b0
      TablePadding3.b1 TablePadding3.b2 TablePadding3.b3 :=
  .of hp TablePadding3.b0_in_code (TablePadding3.b0_next ▸ TablePadding3.b1_in_code)
    (by rw [TablePadding3.b0_next, TablePadding3.b1_next]; exact TablePadding3.b2_in_code) TablePadding3.b3_in_code
    ((by decide +kernel : TablePadding3.label_2Offset = TablePadding3.b3Offset) ▸ TablePadding3.label_2_at)
    (by decide) (by decide) ⟨_, a_ok.1 ▸ aHead.run, a_ok.2.1⟩
    ⟨_, a_ok.2.2.1 ▸ aTst.run, ⟨_, a_ok.2.2.2.1 ▸ aFill.run, a_ok.2.2.2.2.1⟩, _, a_ok.2.2.2.2.2 ▸ aFail.run⟩

theorem s_code {k : Nat} (hp : Placed TablePadding4.code k) :
    PadCode (k + TablePadding4.b0Offset) (k + TablePadding4.b3Offset) 8 TablePadding4.label_2 TablePadding4.b0
      TablePadding4.b1 TablePadding4.b2 TablePadding4.b3 :=
  .of hp TablePadding4.b0_in_code (TablePadding4.b0_next ▸ TablePadding4.b1_in_code)
    (by rw [TablePadding4.b0_next, TablePadding4.b1_next]; exact TablePadding4.b2_in_code) TablePadding4.b3_in_code
    ((by decide +kernel : TablePadding4.label_2Offset = TablePadding4.b3Offset) ▸ TablePadding4.label_2_at)
    (by decide) (by decide) ⟨_, s_ok.1 ▸ sHead.run, s_ok.2.1⟩
    ⟨_, s_ok.2.2.1 ▸ sTst.run, ⟨_, s_ok.2.2.2.1 ▸ sFill.run, s_ok.2.2.2.2.1⟩, _, s_ok.2.2.2.2.2 ▸ sFail.run⟩

theorem d_code {k : Nat} (hp : Placed TablePadding2.code k) :
    PadCode (k + TablePadding2.b0Offset) (k + TablePadding2.b3Offset) 15 TablePadding2.label_2 TablePadding2.b0
      TablePadding2.b1 TablePadding2.b2 TablePadding2.b3 :=
  .of hp TablePadding2.b0_in_code (TablePadding2.b0_next ▸ TablePadding2.b1_in_code)
    (by rw [TablePadding2.b0_next, TablePadding2.b1_next]; exact TablePadding2.b2_in_code) TablePadding2.b3_in_code
    ((by decide +kernel : TablePadding2.label_2Offset = TablePadding2.b3Offset) ▸ TablePadding2.label_2_at)
    (by decide) (by decide) ⟨_, d_ok.1 ▸ dHead.run, d_ok.2.1⟩
    ⟨_, d_ok.2.2.1 ▸ dTst.run, ⟨_, d_ok.2.2.2.1 ▸ dFill.run, d_ok.2.2.2.2.1⟩, _, d_ok.2.2.2.2.2 ▸ dFail.run⟩

theorem j_code {k : Nat} (hp : Placed TablePadding5.code k) :
    PadCode (k + TablePadding5.b0Offset) (k + TablePadding5.b3Offset) 14 TablePadding5.label_2 TablePadding5.b0
      TablePadding5.b1 TablePadding5.b2 TablePadding5.b3 :=
  .of hp TablePadding5.b0_in_code (TablePadding5.b0_next ▸ TablePadding5.b1_in_code)
    (by rw [TablePadding5.b0_next, TablePadding5.b1_next]; exact TablePadding5.b2_in_code) TablePadding5.b3_in_code
    ((by decide +kernel : TablePadding5.label_2Offset = TablePadding5.b3Offset) ▸ TablePadding5.label_2_at)
    (by decide) (by decide) ⟨_, j_ok.1 ▸ jHead.run, j_ok.2.1⟩
    ⟨_, j_ok.2.2.1 ▸ jTst.run, ⟨_, j_ok.2.2.2.1 ▸ jFill.run, j_ok.2.2.2.2.1⟩, _, j_ok.2.2.2.2.2 ▸ jFail.run⟩

/-- One function's contract, from its placed padding by `calloc` with its entry at `b0`. -/
theorem entry_spec {code : List Directive} {k e o k3 n : Nat} {l lbl : Label} {b0 b1 b2 b3 : List Directive}
    (hp : Placed code k) (he : code[e]? = some (.label l)) (heo : e = o) (hc : PadCode (k + o) k3 n lbl b0 b1 b2 b3)
    {rt : Runtime} {S Sc : Nat} (hcal : CallocSpec rt Sc) (hS : Sc + 16 ≤ S) (hn : 0 < n) {kind : TableKind}
    (hpad : kind.padding = Array.replicate n 0) (σ : RtState) :
    SpecOrStop (Kraken.label! l) (PaddingPre rt S σ kind) (PaddingPost rt S σ kind) := by
  rw [hp.label he, heo]
  exact padding_spec hc hcal hS hn hpad σ

/-- **`Table::padding`'s contract** for `XOR`, `MUL`, `SET`, `DEREF` and `JUMP`, their functions placed, with `S` bytes
of stack, `Sc + 16` of them `calloc`'s. -/
theorem callocPadding_spec {k1 k2 k3 k4 : Nat} (h1 : Placed TablePadding3.code k1) (h2 : Placed TablePadding4.code k2)
    (h3 : Placed TablePadding2.code k3) (h4 : Placed TablePadding5.code k4) {rt : Runtime} {S Sc : Nat}
    (hcal : CallocSpec rt Sc) (hS : Sc + 16 ≤ S) :
    ∀ v kind, (v, kind) ∈ tableKinds → kind ≠ .keccak → ∀ σ,
      SpecOrStop (Kraken.label! v.padding) (PaddingPre rt S σ kind) (PaddingPost rt S σ kind) := by
  intro v kind hv hk σ
  simp only [tableKinds, tableVtables, ProverAsm.Model.Witness.Tables.tables, List.zip_cons_cons, List.zip_nil_left,
    List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hv
  rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact entry_spec h1 TablePadding3.entry_at (by decide +kernel) (a_code h1) hcal hS (by decide) rfl σ
  · exact entry_spec h1 TablePadding3.entry_at (by decide +kernel) (a_code h1) hcal hS (by decide) rfl σ
  · exact entry_spec h2 TablePadding4.entry_at (by decide +kernel) (s_code h2) hcal hS (by decide) rfl σ
  · exact entry_spec h3 TablePadding2.entry_at (by decide +kernel) (d_code h3) hcal hS (by decide) rfl σ
  · exact entry_spec h4 TablePadding5.entry_at (by decide +kernel) (j_code h4) hcal hS (by decide) rfl σ
  · exact absurd rfl hk

end

#guard_axioms callocPadding_spec

end ProverAsm.Layout.X64.Tables
