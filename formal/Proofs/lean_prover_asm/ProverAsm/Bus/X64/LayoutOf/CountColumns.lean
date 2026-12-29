module

public import ProverAsm.Contract.Prove.LayoutImage
public import ProverX64V3Clmul.Calib.Run
public meta import ProverX64V3Clmul.Calib.Run
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Witness.TableCountColumns
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableCountColumns
public import Bridge.ProverX64V3Clmul.Code.Witness.TableCountColumns2
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableCountColumns2
public import Bridge.ProverX64V3Clmul.Code.Witness.TableCountColumns3
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableCountColumns3
public import Bridge.ProverX64V3Clmul.Code.Witness.TableCountColumns4
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableCountColumns4
public import Bridge.ProverX64V3Clmul.Code.Witness.TableCountColumns5
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableCountColumns5

/-!
# The tables' `count_columns`

Each `Table::count_columns` is `leaq slice(%rip), %rax; movl $n, %edx; retq`: one block, no frame, which returns
the slice `&[usize]` of the table's read-count columns, its address in RAX and its length in RDX. The slices are
read-only data (`EntryImage.countSlices`). `slice_spec` proves such a leaf's contract from its block's run
(RAX the slice's label, RDX the literal `n`, RSP past the return address, the callee-saved registers kept,
nothing written), and `countColumns_spec` assembles the five tables' runs into `CountColumnsSpec`, the contract
`layout_of` calls them under through the vtables' `count_columns` slot (`EntryImage.countVtables`). The ingested
codes: `TableCountColumns5` is `Arith`'s, `TableCountColumns` `SetTable`'s, `2` `DerefTable`'s, `3`
`JumpTable`'s, `4` `KeccakTable`'s.
-/

namespace ProverAsm.Bus.X64.LayoutOf.CountColumns

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Calib ProverAsm.Runtime ProverAsm.Statement
open ProverX64V3Clmul.Witness
open ProverAsm.Contract.Prove.EntryImage (countVtables)
open ProverAsm.Contract.Prove

@[expose] public section

/-! ## The contract -/

/-- `SetTable`'s slice, `[6, 7]`. -/
def setSlice : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.515"

/-- `Arith`'s and `DerefTable`'s slice, `[11, 12, 13, 14]`. -/
def arithSlice : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.517"

/-- `JumpTable`'s slice, `[8, 9, 10, 11]`. -/
def jumpSlice : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.518"

/-- `KeccakTable`'s slice, `106` to `136`. -/
def keccakSlice : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.519"

/-- Each table's `count_columns` label, the label of the slice it returns and the slice's length, in the order of
`countVtables`: `[XOR/MUL (Arith), SET, DEREF, JUMP, KECCAK]`. -/
def countSlices : List (Label × Label × Nat) :=
  [(countVtables[0].2, arithSlice, 4), (countVtables[1].2, setSlice, 2), (countVtables[2].2, arithSlice, 4),
    (countVtables[3].2, jumpSlice, 4), (countVtables[4].2, keccakSlice, 31)]

/-- **`Table::count_columns`' contract**, each table's (the labels of `countVtables`): a leaf that returns the
table's slice of read-count columns, its address in RAX and its length in RDX, memory changed only on the scratch
stack. -/
def CountColumnsSpec [Host] : Prop :=
  ∀ x ∈ countSlices, ∀ S, Spec (Kraken.label! x.1) (fun m ↦ StackOk m S)
    (fun m m' ↦ Saved m m' ∧ reg m' .rax = addrOf x.2.1 ∧ (reg m' .rdx).toNat = x.2.2 ∧
      SameOutside m.dmem m'.dmem (scratch m S) ∧ m'.df = m.df)

/-- **The slices are the image's**: each slice of `countSlices` is the table of the image
(`EntryImage.countSlices`) of as many words as its length, and each `count_columns` is the vtable's. -/
theorem countSlices_image :
    countSlices.all (fun x ↦ (EntryImage.countSlices.lookup x.2.1).map List.length == some (8 * x.2.2)) = true ∧
      countSlices.map (·.1) = EntryImage.countVtables.map (·.2) := by
  decide +kernel

/-! ## The leaves -/

/-- A frameless leaf's entry: region 0 the return address, RSP at its start. -/
def leafS : SState := init [8] [(.rsp, .ptr 0 0)]

end

public section

variable [Host]

/-- **A leaf that returns the slice at `l` of length `n`**: a block from `leafS` to a `ret` with RAX the label
`l`, RDX the literal `n`, RSP past the return address, the callee-saved registers kept and nothing written. -/
theorem slice_spec {b0 : List Directive} {k : Nat} {S' : SState} {l : Label} {n : Nat}
    (hk : b0.IsInfixAt Host.prog k) (hx : exec b0 leafS = some (S', .ret (.load 0 0 8)))
    (hS' : S'.reg .rax = some (.label l) ∧ S'.reg .rdx = some (.lit n) ∧ S'.reg .rsp = some (.ptr 0 8) ∧
      keeps leafS S' = true ∧ S'.mem = [])
    (hn : n < 2 ^ 64) (S : Nat) :
    Spec (Host.addrOf k) (fun m ↦ StackOk m S) (fun m m' ↦ Saved m m' ∧ reg m' .rax = addrOf l ∧
      (reg m' .rdx).toNat = n ∧ SameOutside m.dmem m'.dmem (scratch m S) ∧ m'.df = m.df) := by
  intro m hS
  have hst : StackOk m 0 := ProverX64V3Clmul.Runtime.StackOk.mono hS (Nat.zero_le _)
  let env := frameEnv m m 0 []
  have hwf : env.WF := Env.wf_of ⟨⟨hst.2.2, frame_noWrap hst⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env leafS m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((frame_rsp (m := m) 0 0).trans (BitVec.add_zero _)).symm, trivial⟩
      trivial trivial trivial
  refine exec_then hk hx hwf (fun _ h ↦ by cases h) hm0 fun st hm hpc ↦ .done _ ?_
  obtain ⟨hpc', hsp, -, hsv⟩ :=
    leaf_done hst hwf hm0 hm hpc hS'.2.2.1 hS'.2.2.2.1 (by simp [hS'.2.2.2.2])
  refine ⟨hpc', hsp, hsv, hm.regs .rax _ hS'.1, ?_, fun p _ ↦ ?_, hm.df⟩
  · show (st.data.regs.get64 .rdx).toNat = n
    rw [hm.regs .rdx _ hS'.2.1]
    simp only [Sym.eval, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hn
  · refine hm.get?_mem0 hwf fun ⟨w, hw, _⟩ ↦ ?_
    rw [hS'.2.2.2.2] at hw
    cases hw

/-- One table's `count_columns`, its code placed at `k`, its entry `e` labelled `lc`. -/
theorem cc_spec {code b0 : List Directive} {k e : Nat} {lc l : Label} {S' : SState} {n : Nat}
    (hp : Placed code k) (he : code[e]? = some (.label lc)) (hb : b0.IsInfixAt code e)
    (hx : exec b0 leafS = some (S', .ret (.load 0 0 8)))
    (hS' : S'.reg .rax = some (.label l) ∧ S'.reg .rdx = some (.lit n) ∧ S'.reg .rsp = some (.ptr 0 8) ∧
      keeps leafS S' = true ∧ S'.mem = [])
    (hn : n < 2 ^ 64) (S : Nat) :
    Spec (Kraken.label! lc) (fun m ↦ StackOk m S) (fun m m' ↦ Saved m m' ∧ reg m' .rax = addrOf l ∧
      (reg m' .rdx).toNat = n ∧ SameOutside m.dmem m'.dmem (scratch m S) ∧ m'.df = m.df) := by
  rw [hp.label he]
  have hne : b0 ≠ [] := by
    rintro rfl
    cases hx
  exact slice_spec (hb.trans hp.1 hne) hx hS' hn S

end

set_option Elab.async false

sym_part ccArith := exec TableCountColumns5.b0 leafS
sym_part ccSet := exec TableCountColumns.b0 leafS
sym_part ccDeref := exec TableCountColumns2.b0 leafS
sym_part ccJump := exec TableCountColumns3.b0 leafS
sym_part ccKeccak := exec TableCountColumns4.b0 leafS

public section

/-- The five runs: RAX the slice's label, RDX its length, RSP past the return address, the callee-saved registers
kept, nothing written; each a `ret`. -/
theorem ccArith_ok : ccArith.exit = .ret (.load 0 0 8) ∧ ccArith.out.reg .rax = some (.label arithSlice) ∧
    ccArith.out.reg .rdx = some (.lit 4) ∧ ccArith.out.reg .rsp = some (.ptr 0 8) ∧
    keeps leafS ccArith.out = true ∧ ccArith.out.mem = [] := by
  decide +kernel

theorem ccSet_ok : ccSet.exit = .ret (.load 0 0 8) ∧ ccSet.out.reg .rax = some (.label setSlice) ∧
    ccSet.out.reg .rdx = some (.lit 2) ∧ ccSet.out.reg .rsp = some (.ptr 0 8) ∧
    keeps leafS ccSet.out = true ∧ ccSet.out.mem = [] := by
  decide +kernel

theorem ccDeref_ok : ccDeref.exit = .ret (.load 0 0 8) ∧ ccDeref.out.reg .rax = some (.label arithSlice) ∧
    ccDeref.out.reg .rdx = some (.lit 4) ∧ ccDeref.out.reg .rsp = some (.ptr 0 8) ∧
    keeps leafS ccDeref.out = true ∧ ccDeref.out.mem = [] := by
  decide +kernel

theorem ccJump_ok : ccJump.exit = .ret (.load 0 0 8) ∧ ccJump.out.reg .rax = some (.label jumpSlice) ∧
    ccJump.out.reg .rdx = some (.lit 4) ∧ ccJump.out.reg .rsp = some (.ptr 0 8) ∧
    keeps leafS ccJump.out = true ∧ ccJump.out.mem = [] := by
  decide +kernel

theorem ccKeccak_ok : ccKeccak.exit = .ret (.load 0 0 8) ∧ ccKeccak.out.reg .rax = some (.label keccakSlice) ∧
    ccKeccak.out.reg .rdx = some (.lit 31) ∧ ccKeccak.out.reg .rsp = some (.ptr 0 8) ∧
    keeps leafS ccKeccak.out = true ∧ ccKeccak.out.mem = [] := by
  decide +kernel

variable [Host]

/-- **`Table::count_columns`' contract**, each table's, with its code placed. -/
theorem countColumns_spec {k1 k2 k3 k4 k5 : Nat} (h1 : Placed TableCountColumns5.code k1)
    (h2 : Placed TableCountColumns.code k2) (h3 : Placed TableCountColumns2.code k3)
    (h4 : Placed TableCountColumns3.code k4) (h5 : Placed TableCountColumns4.code k5) :
    CountColumnsSpec := by
  intro x hx S
  simp only [countSlices, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact cc_spec h1 TableCountColumns5.entry_at ((by decide +kernel :
      TableCountColumns5.b0Offset = TableCountColumns5.entryOffset) ▸ TableCountColumns5.b0_in_code)
      (ccArith_ok.1 ▸ ccArith.run) ccArith_ok.2 (by decide) S
  · exact cc_spec h2 TableCountColumns.entry_at ((by decide +kernel :
      TableCountColumns.b0Offset = TableCountColumns.entryOffset) ▸ TableCountColumns.b0_in_code)
      (ccSet_ok.1 ▸ ccSet.run) ccSet_ok.2 (by decide) S
  · exact cc_spec h3 TableCountColumns2.entry_at ((by decide +kernel :
      TableCountColumns2.b0Offset = TableCountColumns2.entryOffset) ▸ TableCountColumns2.b0_in_code)
      (ccDeref_ok.1 ▸ ccDeref.run) ccDeref_ok.2 (by decide) S
  · exact cc_spec h4 TableCountColumns3.entry_at ((by decide +kernel :
      TableCountColumns3.b0Offset = TableCountColumns3.entryOffset) ▸ TableCountColumns3.b0_in_code)
      (ccJump_ok.1 ▸ ccJump.run) ccJump_ok.2 (by decide) S
  · exact cc_spec h5 TableCountColumns4.entry_at ((by decide +kernel :
      TableCountColumns4.b0Offset = TableCountColumns4.entryOffset) ▸ TableCountColumns4.b0_in_code)
      (ccKeccak_ok.1 ▸ ccKeccak.run) ccKeccak_ok.2 (by decide) S

end

#guard_axioms countColumns_spec

end ProverAsm.Bus.X64.LayoutOf.CountColumns
