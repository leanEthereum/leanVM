module

public import Bridge.NativeRustcVmArm.Code.Vm.Clmul.Names
public import NativeRustcVmArm.Field.Clmul.Exec
public import NativeRustcVmArm.Field.Leaf
public import NativeRustcVmArm.Field.LinSound
public import NativeRustcVmArm.Field.RustSym
public meta import NativeRustcVmArm.Field.Lin
public meta import NativeRustcVmArm.Field.RustSym

/-! # The out-of-line carry-less product on AArch64 -/

namespace NativeRustcVmArm.Field.Clmul

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Field NativeRustcVmArm.Vm.Clmul

private def result (r : XReg) (v : Sym) : Option Bool :=
  match exec b0 (frameS 128) with
  | some (s, _) => (s.reg r).map (fun w => Lin.check 32 w v)
  | none => none

private theorem checked [Labels] {r : XReg} {v : Sym} {env : Env} {m : MachineData}
    {s : SState} {x : Exit} (hrun : exec b0 (frameS 128) = some (s, x)) (h : Match env s m)
    (hc : result r v = some true) : (m.regs.getXReg r).toBitVec = v.eval env := by
  rw [result, hrun] at hc
  obtain ⟨w, hw, hcheck⟩ := Option.map_eq_some_iff.mp hc
  rw [h.regs r w hw]
  exact Lin.eval_eq_of_check hcheck env

/-- `clmul` returns the unreduced carry-less product. -/
public theorem clmul_spec [Host] {k : Nat} (hp : Placed code k) :
    Spec (Labels.label entryLabel) ClmulPre ClmulPost := by
  have hk : b0.IsInfixAt Host.prog (k + b0Offset) :=
    b0_in_code.trans hp.1 (by rw [b0]; exact List.cons_ne_nil _ _)
  have hl : Labels.label entryLabel = Host.addrOf (k + b0Offset) := hp.label entry_at
  have hspec := leaf_spec (Q := fun m m' =>
    let r := NativeRustcVm.Field.clmul m.regs.X0.toBitVec m.regs.X1.toBitVec
    m'.regs.X0.toBitVec = r.1 ∧ m'.regs.X1.toBitVec = r.2) hk hl (by native_decide) run_b0
    (by native_decide) (by native_decide) (by native_decide) (by
      intro m m' _ h
      have hlo : result .X0 (clmulS (.reg .X0) (.reg .X1)).1 = some true := by native_decide
      have hhi : result .X1 (clmulS (.reg .X0) (.reg .X1)).2 = some true := by native_decide
      exact ⟨(checked run_b0 h hlo).trans (eval_clmulS_fst _ _ _),
        (checked run_b0 h hhi).trans (eval_clmulS_snd _ _ _)⟩)
  intro m hm
  exact Eventually.mono (hspec m hm) (fun st ⟨hret, ⟨hlo, hhi⟩, hso, hsv⟩ =>
    ⟨hret, hlo, hhi, hso, hsv⟩)

end NativeRustcVmArm.Field.Clmul
