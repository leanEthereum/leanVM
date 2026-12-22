module

public import Bridge.ProverAsm.Statement.Build.X64
public import ProverAsm.Commit.X64.StandardFrob
public import ProverX64V3Clmul.Field.Inv
public import ProverX64V3Clmul.Runtime.Common
import ProverAsm.Heavy

/-!
# `F64::inv`'s contract on the statement's tables

The `JUMP` fill calls `F64::inv`, which reads `FROBENIUS` and its product's lookup `.LCPI747_0`. The statement
states them as tables (`tableFillTables`, `TablesAt`), `F64::inv`'s proof (`ProverX64V3Clmul.Field.Inv.inv_spec`)
as words (`FrobeniusAt`) at its own stack (`invStack`). `InvTablesSpec S` is its contract in the statement's
terms, as `ClmulSpec` is `clmul`'s: `S` bytes of stack, at least `invStack`, and the two tables (`invTables`) at their
labels apart from it; RAX is `inv64` of RDI (`K`'s inverse, `ProverAsm.FieldE.kOf_inv64`), memory the same outside
the scratch stack.

- `invPre_of`: `InvTablesPre` gives `InvPre`; `FROBENIUS`' bytes are its words by `frobeniusAt_of_bytes`.
- `invTablesSpec_of`: `inv_spec`'s contract is `InvTablesSpec S`.
- `inv_tables_spec`: `F64::inv` and `frobenius` placed, `InvTablesSpec S`.
- `TablesAt.invTables`: the fills' tables hold `invTables`.
-/

namespace ProverAsm.Contract.Layout.F64Inv

open NativeRustcX64 ProverAsm.FieldE ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverX64V3Clmul.Field ProverX64V3Clmul.Field.Inv
open ProverAsm.Runtime (addrOf scratch)

@[expose] public section

/-- `F64::inv`'s read-only data: the product's lookup and `FROBENIUS`. -/
def invTables : List (Label × List UInt8) := (".LCPI747_0", nibbleReduceBytes) :: frobeniusTables

section
variable [Kraken.Labels]

/-- `F64::inv(v)`'s precondition, with `S` bytes of stack: at least `invStack`, RSP `8` modulo `16` as the System V
ABI has it at a function's entry, `invTables` at their labels apart from the stack. -/
def InvTablesPre (S : Nat) (m : MachineData) : Prop :=
  StackOk m S ∧ invStack ≤ S ∧ (rspOf m).toNat % 16 = 8 ∧ TablesAt m S invTables

/-- `F64::inv`'s postcondition: `inv64` of RDI in RAX, the callee-saved registers and data memory kept, memory
changed only on the scratch stack, the direction flag kept. -/
def InvTablesPost (S : Nat) (m m' : MachineData) : Prop :=
  Saved m m' ∧ reg m' .rax = inv64 (reg m .rdi) ∧ SameOutside m.dmem m'.dmem (scratch m S) ∧ m'.df = m.df

end

/-- **`F64::inv`'s contract**, with `S` bytes of stack. -/
def InvTablesSpec [Host] (S : Nat) : Prop :=
  Spec (Kraken.label! F64Inv.entryLabel) (InvTablesPre S) (InvTablesPost S)

end

public section

/-- A table apart from the `S` bytes below RSP and the return address is apart from the `F ≤ S` bytes below RSP
and the return address. -/
theorem apart_stack {m : MachineData} {S F : Nat} (hs : StackOk m S) (hle : F ≤ S) {a : BitVec 64} {n : Nat}
    (h : Apart a n (stackOf m S) (S + 8)) : Apart (stackBelow m F) (F + 8) a n := by
  have h1 := hs.1
  have := (rspOf m).isLt
  unfold Apart stackOf stackBelow at *
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at h ⊢
  omega

section
variable [Kraken.Labels]

/-- **`InvTablesPre` gives `InvPre`.** -/
theorem invPre_of {S : Nat} {m : MachineData} (h : InvTablesPre S m) : InvPre m := by
  obtain ⟨hs, hle, h16, ht⟩ := h
  obtain ⟨hsb, ⟨-, hsw, hsa⟩, hsal⟩ := ht _ (List.mem_cons_self ..)
  obtain ⟨hfb, ⟨-, hfw, hfa⟩, -⟩ := ht _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have hl := ProverAsm.Contract.Commit.Standard.length_frobeniusBytes
  simp only [hl] at hfw hfa
  exact ⟨ProverX64V3Clmul.Runtime.StackOk.mono hs hle, h16,
    ProverAsm.Commit.X64.Standard.frobeniusAt_of_bytes hfb, hfw, apart_stack hs hle hfa, hsb,
    by rw [show tableAlign ".LCPI747_0" = 16 by decide] at hsal; exact hsal, hsw, apart_stack hs hle hsa⟩

end

/-- `InvPost` gives `InvTablesPost`: `F64::inv`'s stack is in the scratch stack. -/
theorem invTablesPost_of {S : Nat} {m m' : MachineData} (hs : StackOk m S) (hle : invStack ≤ S)
    (h : InvPost m m') : InvTablesPost S m m' := by
  obtain ⟨hrax, hsame, hsav, hdf⟩ := h
  refine ⟨hsav, hrax, fun p hp ↦ hsame p fun hin ↦ hp ?_, hdf⟩
  have h1 := hs.1
  have := (rspOf m).isLt
  unfold scratch stackBelow InRange at *
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hin ⊢
  omega

variable [Host]

/-- **`F64::inv`'s contract on the statement's tables**, from `inv_spec`'s. -/
theorem invTablesSpec_of {S : Nat} (h : Spec (Kraken.label! F64Inv.entryLabel) InvPre InvPost) :
    InvTablesSpec S := fun m hm ↦
  (h m (invPre_of hm)).mono fun _ ⟨hpc, hrsp, hq⟩ ↦ ⟨hpc, hrsp, invTablesPost_of hm.1 hm.2.1 hq⟩

/-- **`F64::inv` meets `InvTablesSpec`**, placed with `frobenius`. -/
theorem inv_tables_spec {k kf S : Nat} (hp : Placed F64Inv.code k) (hpF : Placed Gf264Frobenius.code kf) :
    InvTablesSpec S :=
  invTablesSpec_of (inv_spec hp hpF)

end

#guard_axioms inv_tables_spec

/-- **The fills' tables hold `F64::inv`'s.** -/
theorem TablesAt.invTables [Kraken.Labels] {m : MachineData} {S : Nat} (h : TablesAt m S tableFillTables) :
    TablesAt m S invTables := by
  intro t ht
  refine h t ?_
  rcases List.mem_cons.mp ht with rfl | ht
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  · exact List.mem_append_left _ (List.mem_append_right _ ht)

end ProverAsm.Contract.Layout.F64Inv
