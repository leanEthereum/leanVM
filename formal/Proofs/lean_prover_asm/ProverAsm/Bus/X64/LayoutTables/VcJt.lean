module

public import ProverAsm.Bus.X64.LayoutTables.Contract
public import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# `value_column`'s jump table below a callee's frame

`vcJt_below`: the jump table (`VcJtAt`) of a function's entry is the one of a callee entered `n` bytes below, when the
callee's memory agrees on the table's bytes. The proof is `tablesAt_below`'s, for a table given as words.
-/

namespace ProverAsm.Bus.X64.LayoutTables

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

variable [Kraken.Labels]

/-- **The jump table a callee's frame leaves alone**, apart from `S'` bytes of stack when `S' + n ≤ S`. -/
theorem vcJt_below {m m' : MachineData} {S S' n : Nat} (h : VcJtAt m S) (hS : S ≤ (rspOf m).toNat)
    (hn : S' + n ≤ S) (hrsp : rspOf m' = rspOf m - BitVec.ofNat 64 n)
    (hb : ∀ i < 156, m'.dmem.get? ((Kraken.label! valueColumnJtLabel).toBitVec + BitVec.ofNat 64 i) =
      m.dmem.get? ((Kraken.label! valueColumnJtLabel).toBitVec + BitVec.ofNat 64 i)) : VcJtAt m' S' := by
  obtain ⟨⟨hmap, hnw, hap⟩, hw⟩ := h
  refine ⟨⟨fun i hi => ?_, hnw, ?_⟩, fun j hj => ?_⟩
  · rw [hb i hi]
    exact hmap i hi
  · have h1 : (rspOf m - BitVec.ofNat 64 n).toNat = (rspOf m).toNat - n := rsp_sub (by omega)
    unfold Apart Statement.stackOf at hap ⊢
    rw [rsp_sub hS] at hap
    rw [hrsp, rsp_sub (by omega), h1]
    omega
  · obtain ⟨v, hv, e⟩ := hw j hj
    refine ⟨v, hv.of_agree fun k hk => ?_, e⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hb _ (by omega)

end

end ProverAsm.Bus.X64.LayoutTables
