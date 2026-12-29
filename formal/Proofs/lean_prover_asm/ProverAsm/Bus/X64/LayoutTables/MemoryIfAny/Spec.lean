module

public import ProverAsm.Bus.X64.LayoutTables.MemoryIfAny.Loop
public import ProverAsm.Bus.X64.LayoutTables.MemoryIfAny.Rows
public import ProverAsm.Heavy

/-!
# `Flushes::memory_if_any` meets its contract
-/

namespace ProverAsm.Bus.X64.LayoutTables.MemoryIfAny

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Memory ProverAsm.Bus.X64.LayoutTables.Recs
open ProverX64V3Clmul.Verifier.FlushesMemoryIfAny

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {Sr : Nat}

omit [Host] in
/-- `memory_if_any`'s stack holds an `add`'s. -/
theorem stack_add {H S : Nat} (hS : memoryIfAnyStack Sr H ≤ S) : formAddStack Sr + 912 ≤ S := by
  have h1 : formAddStack Sr ≤ countedClosureStack Sr (H + 1) := by
    unfold formAddStack countedClosureStack specExtendStack
    omega
  exact Nat.le_trans (Nat.add_le_add_right h1 912) hS

omit [Host] in
/-- The rows that `memory_if_any` appends. -/
theorem row_eq (fl : List Nat) (fA : FormRs) (count : Nat) (vs : Vector FormRs 3) :
    rowOf (({} : FlushesRs).memoryIfAny fl fA count vs) =
      (rowI fA vs (cnt count fl fl.length), rowI fA vs (col count 0)) := by
  unfold FlushesRs.memoryIfAny
  dsimp only
  rw [sum_eq]
  rfl

/-- **`Flushes::memory_if_any` meets its contract**, with `malloc`'s, `prod`'s, `<Form as Add>::add`'s, `counted`'s,
`Flushes::pair`'s and `drop_glue::<[Form]>`'s contracts for `Sr` bytes of stack. -/
theorem memoryIfAny_spec (hp : Placed code k) (hmal : MallocSpec rt Sr) (hprod : ProdSpec rt Sr)
    (hadd : FormAddSpec rt Sr) (hcnt : CountedClosureSpec rt Sr) (hpair : PairSpec rt Sr)
    (hdrop : DropFormsSpec rt Sr) : MemoryIfAnySpec rt Sr := by
  intro S H σ0 bP bL lP lL fl fA tA vs tv hS m0 h
  have hSc : countedClosureStack Sr (H + 1) + 912 ≤ S := hS
  have hSa : formAddStack Sr + 912 ≤ S := stack_add hS
  have hSr : Sr + 912 ≤ S := by unfold formAddStack at hSa; omega
  have hS0 : 912 ≤ S := by omega
  have hlen : (cnt (reg m0 .r8).toNat fl fl.length).terms.length ≤ 70 := by
    have h1 := cnt_len (reg m0 .r8).toNat fl
    have h2 := (flags_len h).2.1
    omega
  rw [show Kraken.label! memoryIfAnyLabel = Host.addrOf (k + 0) from hp.label (by decide +kernel), Nat.add_zero]
  refine Eventually.bind (entry_step hp hmal hSr h) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (m1_step hp h hS0 hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (b1_step hp hmal hSr h hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (m2_step hp h hS0 hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (b2_step hp h hS0 hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (e1_step hp hadd hSa h hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  -- the flags
  refine Eventually.bind (p := fun st => AtStop st ∨ ∃ g', AtF k 912 S σ0 m0 q
      (fun g d => Held rt σ0 m0 912 (fun _ => True) (rF hzI [(272, cnt (reg m0 .r8).toNat fl fl.length)]) [] g d ∧
        Occ 912 m0 272 d) g' st) (Eventually.bind (a1_step hp h hS0 hA) fun st h1 => ?_) fun st h1 => ?_
  · rcases h1 with h1 | ⟨h0, g, hA⟩
    · exact .done _ (.inr h1)
    · exact loop hp hmal hprod hadd hSa h _ 0 h0 rfl g st hA
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (q_step hp hmal hSr h hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (q1_step hp h hS0 hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (q2_step hp h hS0 hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (q3_step hp hcnt hSc h hlen hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (r1_step hp hmal hSr h hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (r2_step hp h hS0 hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (r3_step hp hmal hSr h hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (r4_step hp h hS0 hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (r5_step hp h hS0 hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (r6_step hp hcnt hSc h hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (t1_step hp hpair hSr h hA) fun st h1 => ?_
  obtain h1 | ⟨t0, g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (t2_step hp hdrop hSr h hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.mono (t3_step hp h hS0 hA) fun st ⟨h1, h2, h3⟩ => .inl ⟨h1, h2, ?_⟩
  unfold MemoryIfAnyPost
  rw [row_eq]
  exact h3

end

#guard_axioms memoryIfAny_spec

end

end ProverAsm.Bus.X64.LayoutTables.MemoryIfAny
