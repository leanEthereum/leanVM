module

public import ProverAsm.Bus.X64.LayoutTables.Limb.Run

/-!
# `limb` meets its contract

The entry of each cell and `high` (`entry_step`: `value_column`'s return, or for cell 8 with `high` the cut before
`layout_limb`), and `keccakLimb_spec`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Limb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverX64V3Clmul.Verifier.FlushesKeccakClosure6

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {cell val inOdd fill : Nat}
  {e o : Option Nat} {high : Bool} {m0 : MachineData} {cp : Caps}

/-- **From the entry**: `value_column`'s return, or, for cell 8 with `high` (no lane), the cut before
`layout_limb`. -/
theorem entry_step (hp : Placed code k) {Sv : Nat} (hvc : ValueColumnSpec Sv) (hSv : Sv + 624 ≤ S)
    (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0) (hcp : CapsOk S σ0 cell val inOdd fill high m0 cp)
    (hS : 640 ≤ S) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, AtL k S σ0 m0 cV (HQ rt σ0 m0 cp val inOdd fill
        (fun g => OptIs (g 46) (g 47) (keccakLimbTermsRs cell high)) (rL []) []) g st) ∨
      (keccakLimbTermsRs cell high = none ∧
        ∃ g, AtL k S σ0 m0 (cT false) (HQ rt σ0 m0 cp val inOdd fill (fun _ => True) (rL []) []) g st))
      ⟨m0, Host.addrOf k⟩ := by
  have hc : cell < 13 := h.2.1
  interval_cases cell <;> cases high
  · exact (entry_call hp hvc hSv h hcp hS rfl wE0f e0f_regs e0f_call e0f_cov (by decide)
      (by unfold ValueColumnArgs; decide +kernel) (by decide +kernel)).mono fun _ hx => .inl hx
  · exact (entry_call hp hvc hSv h hcp hS rfl wE0t e0t_regs e0t_call e0t_cov (by decide)
      (by unfold ValueColumnArgs; decide +kernel) (by decide +kernel)).mono fun _ hx => .inl hx
  · exact (entry_call hp hvc hSv h hcp hS rfl wE1f e1f_regs e1f_call e1f_cov (by decide)
      (by unfold ValueColumnArgs; decide +kernel) (by decide +kernel)).mono fun _ hx => .inl hx
  · exact (entry_call hp hvc hSv h hcp hS rfl wE1t e1t_regs e1t_call e1t_cov (by decide)
      (by unfold ValueColumnArgs; decide +kernel) (by decide +kernel)).mono fun _ hx => .inl hx
  · exact (entry_call hp hvc hSv h hcp hS rfl wE2f e2f_regs e2f_call e2f_cov (by decide)
      (by unfold ValueColumnArgs; decide +kernel) (by decide +kernel)).mono fun _ hx => .inl hx
  · exact (entry_call hp hvc hSv h hcp hS rfl wE2t e2t_regs e2t_call e2t_cov (by decide)
      (by unfold ValueColumnArgs; decide +kernel) (by decide +kernel)).mono fun _ hx => .inl hx
  · exact (entry_call hp hvc hSv h hcp hS rfl wE3f e3f_regs e3f_call e3f_cov (by decide)
      (by unfold ValueColumnArgs; decide +kernel) (by decide +kernel)).mono fun _ hx => .inl hx
  · exact (entry_call hp hvc hSv h hcp hS rfl wE3t e3t_regs e3t_call e3t_cov (by decide)
      (by unfold ValueColumnArgs; decide +kernel) (by decide +kernel)).mono fun _ hx => .inl hx
  · exact (entry_call hp hvc hSv h hcp hS rfl wE4f e4f_regs e4f_call e4f_cov (by decide)
      (by unfold ValueColumnArgs; decide +kernel) (by decide +kernel)).mono fun _ hx => .inl hx
  · exact (entry_call hp hvc hSv h hcp hS rfl wE4t e4t_regs e4t_call e4t_cov (by decide)
      (by unfold ValueColumnArgs; decide +kernel) (by decide +kernel)).mono fun _ hx => .inl hx
  · exact (entry_call hp hvc hSv h hcp hS rfl wE5f e5f_regs e5f_call e5f_cov (by decide)
      (by unfold ValueColumnArgs; decide +kernel) (by decide +kernel)).mono fun _ hx => .inl hx
  · exact (entry_call hp hvc hSv h hcp hS rfl wE5t e5t_regs e5t_call e5t_cov (by decide)
      (by unfold ValueColumnArgs; decide +kernel) (by decide +kernel)).mono fun _ hx => .inl hx
  · exact (entry_call hp hvc hSv h hcp hS rfl wE6f e6f_regs e6f_call e6f_cov (by decide)
      (by unfold ValueColumnArgs; decide +kernel) (by decide +kernel)).mono fun _ hx => .inl hx
  · exact (entry_call hp hvc hSv h hcp hS rfl wE6t e6t_regs e6t_call e6t_cov (by decide)
      (by unfold ValueColumnArgs; decide +kernel) (by decide +kernel)).mono fun _ hx => .inl hx
  · exact (entry_call hp hvc hSv h hcp hS rfl wE7f e7f_regs e7f_call e7f_cov (by decide)
      (by unfold ValueColumnArgs; decide +kernel) (by decide +kernel)).mono fun _ hx => .inl hx
  · exact (entry_call hp hvc hSv h hcp hS rfl wE7t e7t_regs e7t_call e7t_cov (by decide)
      (by unfold ValueColumnArgs; decide +kernel) (by decide +kernel)).mono fun _ hx => .inl hx
  · exact (entry_call hp hvc hSv h hcp hS rfl wE8f e8f_regs e8f_call e8f_cov (by decide)
      (by unfold ValueColumnArgs; decide +kernel) (by decide +kernel)).mono fun _ hx => .inl hx
  · exact (entry_edge8 hp h hcp hS rfl rfl).mono fun _ ⟨g, hA⟩ => .inr ⟨by decide +kernel, g, hA⟩
  · exact (entry_call hp hvc hSv h hcp hS rfl wE9f e9f_regs e9f_call e9f_cov (by decide)
      (by unfold ValueColumnArgs; decide +kernel) (by decide +kernel)).mono fun _ hx => .inl hx
  · exact (entry_call hp hvc hSv h hcp hS rfl wE9t e9t_regs e9t_call e9t_cov (by decide)
      (by unfold ValueColumnArgs; decide +kernel) (by decide +kernel)).mono fun _ hx => .inl hx
  · exact (entry_call hp hvc hSv h hcp hS rfl wE10f e10f_regs e10f_call e10f_cov (by decide)
      (by unfold ValueColumnArgs; decide +kernel) (by decide +kernel)).mono fun _ hx => .inl hx
  · exact (entry_call hp hvc hSv h hcp hS rfl wE10t e10t_regs e10t_call e10t_cov (by decide)
      (by unfold ValueColumnArgs; decide +kernel) (by decide +kernel)).mono fun _ hx => .inl hx
  · exact (entry_call hp hvc hSv h hcp hS rfl wE11f e11f_regs e11f_call e11f_cov (by decide)
      (by unfold ValueColumnArgs; decide +kernel) (by decide +kernel)).mono fun _ hx => .inl hx
  · exact (entry_call hp hvc hSv h hcp hS rfl wE11t e11t_regs e11t_call e11t_cov (by decide)
      (by unfold ValueColumnArgs; decide +kernel) (by decide +kernel)).mono fun _ hx => .inl hx
  · exact (entry_call hp hvc hSv h hcp hS rfl wE12f e12f_regs e12f_call e12f_cov (by decide)
      (by unfold ValueColumnArgs; decide +kernel) (by decide +kernel)).mono fun _ hx => .inl hx
  · exact (entry_call hp hvc hSv h hcp hS rfl wE12t e12t_regs e12t_call e12t_cov (by decide)
      (by unfold ValueColumnArgs; decide +kernel) (by decide +kernel)).mono fun _ hx => .inl hx

end

section
variable [Host] {k : Nat} {rt : Runtime} {Sr : Nat}

/-- **`limb` meets its contract**, given the code of `limb` placed, `value_column`'s, `malloc`'s, `layout_limb`'s
and `add`'s contracts for stacks within `limb`'s. -/
theorem keccakLimb_spec (hp : Placed code k) {Sv Sm Sa : Nat} (hvc : ValueColumnSpec Sv) (hSv : Sv ≤ Sr + 560)
    (hmal : MallocSpec rt Sm) (hSm : Sm ≤ Sr + 560) (hll : LayoutLimbSpec rt Sr) (hadd : FormAddSpec rt Sa)
    (hSa : Sa ≤ Sr + 64) : KeccakLimbSpec rt Sr := by
  intro S σ0 cell val inOdd fill e o high hst m0 h
  have hl : Kraken.label! keccakLimbLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  unfold keccakLimbStack layoutLimbStack at hst
  have hS : 640 ≤ S := by omega
  obtain ⟨cp, hcp⟩ := pre_caps h
  refine Eventually.mono (Eventually.bind (entry_step hp hvc (by omega) h hcp hS) fun st hx => ?_) fun _ h => h
  rcases hx with ⟨g, hA⟩ | ⟨hT, g, hA⟩
  · exact fromV hp hmal (by omega) hll (by unfold layoutLimbStack; omega) hadd (by unfold formAddStack; omega) h hcp
      hS hA
  · exact tailF hp hll (by unfold layoutLimbStack; omega) hadd (by unfold formAddStack; omega) h hcp hS hT hA

end

#guard_axioms keccakLimb_spec

end

end ProverAsm.Bus.X64.LayoutTables.Limb
