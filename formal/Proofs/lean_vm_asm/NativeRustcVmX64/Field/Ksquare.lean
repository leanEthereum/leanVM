module

public import NativeRustcVmX64.Field.Ksquare.Exec
public import NativeRustcVmX64.Field.Leaf
public import NativeRustcVm.Field.Square
public import NativeRustcVmX64.Spec.Field
public import Bridge.NativeRustcVmX64.Code.Vm.FieldKsquare.Names

/-!
# `ksquare` on x86-64

`ksquare_spec`: rustc's `ksquare(a)`, placed anywhere in the program, returns the model's
`ksquare a` in RAX, a leaf that writes no memory and keeps the callee-saved registers. Its block's
result is `reduce (spread a) (spread (a >> 32))` (`Ksquare.Exec.c`), the transcription's `ksquare`,
which is the model's (`NativeRustcVm.Field.ksquare_eq`).
-/

namespace NativeRustcVmX64.Field.Ksquare

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Field NativeRustcVmX64.Vm.FieldKsquare

public section

/-- **`ksquare` returns the model's square.** -/
theorem ksquare_spec [Host] {k : Nat} (hp : Placed code k) :
    Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.FieldKsquare.entryLabel) KsquarePre KsquarePost := by
  intro m hpre
  rw [show Kraken.Labels.label! NativeRustcVmX64.Vm.FieldKsquare.entryLabel = Host.addrOf k from
    hp.label NativeRustcVmX64.Vm.FieldKsquare.entry_at]
  have hk : b0.IsInfixAt Host.prog k :=
    (b0_in_code.trans hp.1 (by rw [b0]; exact List.cons_ne_nil _ _) :)
  have hwf := frame_wf (m := m) (vars := fun _ ↦ 0) (ret := 0) hpre fun _ h ↦ h
  refine exec_then hk r.run hwf (by rw [exit_eq]; nofun) match_frame fun st hm hpc ↦ ?_
  rw [exit_eq] at hpc
  obtain ⟨hpc, hsp, hso, hsv⟩ := leaf_done hpre hm hpc rsp_eq keeps_eq mem_eq
  refine .done _ ⟨hpc, hsp, ?_, hso, hsv⟩
  obtain ⟨v, hv, hcv⟩ := Option.map_eq_some_iff.mp c
  refine (hm.regs .rax v hv).trans ((Lin.eval_eq_of_checkN _ hcv).trans ?_)
  rw [eval_reduceS, eval_spreadS, eval_spreadS, eval_shrS _ _ (by decide),
    ← NativeRustcVm.Field.ksquare, NativeRustcVm.Field.ksquare_eq]
  rfl

end

end NativeRustcVmX64.Field.Ksquare
