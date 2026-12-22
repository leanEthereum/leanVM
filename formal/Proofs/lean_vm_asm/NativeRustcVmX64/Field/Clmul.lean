module

public import NativeRustcVmX64.Field.Clmul.Exec
public import NativeRustcVmX64.Field.Leaf

namespace NativeRustcVmX64.Field.Clmul

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Field NativeRustcVmX64.Vm.Clmul
open NativeRustcVm.Field (clmulLow)

@[expose] public section

/-- The intermediates named at the three symbolic block boundaries. -/
def vars (a b : BitVec 64) : Nat → BitVec 64
  | 0 => a.reverse
  | 1 => b.reverse
  | 2 => clmulLow a.reverse b.reverse
  | _ => 0

end

public section

variable [Host] {k : Nat}

/-- The out-of-line portable carry-less product, returning its low and high words. -/
theorem clmul_spec (hp : Placed code k) : Spec (Kraken.Labels.label! entryLabel) ClmulPre ClmulPost := by
  intro m hpre
  obtain ⟨hl, hr, hm, hf⟩ := exits
  obtain ⟨ll, lr, lm, lf⟩ := lengths
  have hk : b0.IsInfixAt Host.prog k :=
    b0_in_code.trans hp.1 (by rw [b0]; exact List.cons_ne_nil _ _)
  rw [show Kraken.Labels.label! entryLabel = Host.addrOf k from hp.label entry_at]
  let env := frameEnv m m 56 (vars (reg m .rdi) (reg m .rsi))
  have hwf : env.WF := frame_wf hpre fun _ h ↦ h
  refine exec_then (hk.slice 0 98 (by omega)) reverseLeft.run hwf (by rw [hl]; nofun)
    match_frame fun _ hL pL ↦ ?_
  rw [hl, ll] at pL
  refine exec_at (hk.slice 98 17 (by omega)) reverseRight.run hwf (by rw [hr]; nofun)
    pL (hL.absRev left_reverse rfl) fun _ hR pR ↦ ?_
  rw [hr, lr] at pR
  refine exec_at (hk.slice 115 67 (by omega)) multiply.run hwf (by rw [hm]; nofun)
    pR (hR.absRev right_reverse rfl) fun _ hM pM ↦ ?_
  rw [hm, lm] at pM
  refine exec_at (hk.slice 182 30 lf) finish.run hwf (by rw [hf]; nofun)
    pM (hM.abs reversed_product ((eval_clmulLowS env _ _).trans rfl)) fun _ hF pF ↦ ?_
  rw [hf] at pF
  obtain ⟨hpc, hsp, hso, hsv⟩ := leaf_done hpre hF pF finish_rsp finish_keeps finish_mem
  refine .done _ ⟨hpc, hsp, (hF.reg_check low_word).trans (eval_clmulLowS env _ _), ?_, hso, hsv⟩
  refine (hF.reg_check high_word).trans ?_
  rw [eval_shrS env _ (by decide), Lin.eval_revS]
  rfl

end

end NativeRustcVmX64.Field.Clmul
