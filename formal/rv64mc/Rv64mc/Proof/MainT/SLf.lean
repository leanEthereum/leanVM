/-
  Rv64mc.Proof.MainT.SLf

  `main`'s part `SLf` (template labels 193 to 197): the leaf's copy loop, one word from the input (`s8` on) to the
  leaf's buffer (`s5`) per iteration, by `Total.loop` on the words left, then `ILe`. Each store lies in the leaf's
  buffer, allocated after `Mp`, so it keeps `Fr` and `PA` (`keepR`) and the buffers built before (`lf_core`).

  ## Main definitions

  * `LfI`

  ## Main results

  * `lf_core`, `sLf`
-/

import Rv64mc.Proof.MainT.SPaKeep

namespace Rv64mc.Proof.MainT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **One word of the leaf copied**: from `ILf`, the store at `a3` keeps `Fr`, `PA`, the leaf's `MBuf` and `RdR`. -/
theorem lf_core {k j : Nat} {R R' : Reg → Word} {M : MachineState} {v : Word}
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hnm : (env.next m).toNat = 0x20000000)
    (h : ILf k j env ret top regs m R M) (r2 : R' .x2 = top + 18446744073709551200#64) (r8 : R' .x8 = R .x8)
    (r9 : R' .x9 = R .x9) (r20 : R' .x20 = R .x20) (r21 : R' .x21 = R .x21) (r22 : R' .x22 = R .x22)
    (r24 : R' .x24 = R .x24) (r25 : R' .x25 = R .x25) (r10 : R' .x10 = R .x10) :
    ILe k j env ret top regs m R' (M.setMem (R .x13) v) := by
  obtain ⟨M0, Mh, Mp, hF, hP, hB, hRd, h22, -, w, hw, -, h13⟩ := h
  have hlay := env.layout
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hF.2.1.1.2.1
  obtain ⟨hn0, hnh, hnp⟩ := hP.next_le
  have h0 := hF.2.2.2.2.2.2
  have hn22 : (R .x22).toNat ≠ 0 := fun h => h22 (BitVec.eq_of_toNat_eq (by simpa using h))
  obtain ⟨hB1, hB2, -⟩ : (env.next Mp).toNat ≤ (R .x21).toNat ∧
      (R .x21).toNat + 8 * (R .x22).toNat ≤ (env.next M).toNat ∧ (R .x21).toNat % 8 = 0 := by
    rcases hB with hB | hB
    · omega
    · exact hB
  obtain ⟨hM', hn⟩ := hF.2.1.fresh (a := R .x13) (v := v) slots (by omega) (by omega) (by omega)
  have hne : R .x13 ≠ env.nextAddr := Tactic.ne_of_toNat (by omega)
  obtain ⟨hFr, hPA⟩ := keepR hlim hF hP hM' (fun B hB hle => hB.setMem (by omega) hne) (by rw [hn])
    (fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rcases hb with hb | hb <;> omega)))
    (r2.trans hF.1.symm) r8 r9 r20
  obtain ⟨hR0, hR8, hRl, hR22, hR10⟩ := hRd
  refine ⟨M0, Mh, Mp, hFr, hPA, by rw [r21, r22]; exact hB.grow (by rw [hn]), ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [r24, r25, r22, r10] <;> assumption

/-- The leaf copy loop's invariant with `c` words left. -/
def LfI (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k j c : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ILf k j env ret top regs m R M ∧ (R .x11).toNat = (R .x13).toNat + 8 * c

/-- **`SLf`**: the leaf's copy loop, from `ILf k i` to `ILe k i`, by `Total.loop` on the words left. -/
theorem sLf (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) {need : Nat}
    (hn : 416 ≤ need) : SLf env p i need := by
  intro k j Q ret top rest regs m hstop hstk hal hW h2 hC houts
  have gLe : Goes env p i Q ret top rest regs m 396 (ILe k j) := houts (396, ILe k j) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨words, ⟨-, -, -, hnxm⟩, hend⟩ := hC
  have hnm : (env.next m).toNat = 0x20000000 := by rw [hnxm]; rfl
  clear houts
  suffices h : ∀ c R M, LfI env ret top regs m k j c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 386, ret, top⟩ :: rest, R, M⟩ by
    intro R M hI
    have hI' := hI
    obtain ⟨-, -, -, -, -, -, -, -, h11, w, hw, -, h13⟩ := hI'
    exact h ((R .x22).toNat - w) R M ⟨hI, by omega⟩
  refine Total.loop (I := rvIsa) (LfI env ret top regs m k j) fun c R M hI ih => ?_
  have hI0 := hI.1
  obtain ⟨⟨M0, Mh, Mp, hF, hP, hB, hRd, h22, h11, w, hw, h12, h13⟩, hc11⟩ := hI
  have hR : R .x2 = top + 18446744073709551200#64 := hF.1
  have hM := hF.2.1
  have hlay := env.layout
  have htop := hW.top_le
  have hcode := hM.2.1
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have h0 := hF.2.2.2.2.2.2
  obtain ⟨hRd0, hRd8, hRdl, hRd22, -⟩ := hRd
  have h22' : (R .x22).toNat ≠ 0 := fun h => h22 (BitVec.eq_of_toNat_eq (by simpa using h))
  obtain ⟨hB1, hB2, hB3⟩ : (env.next Mp).toNat ≤ (R .x21).toNat ∧
      (R .x21).toNat + 8 * (R .x22).toNat ≤ (env.next M).toNat ∧ (R .x21).toNat % 8 = 0 := by
    rcases hB with hB | hB
    · omega
    · exact hB
  obtain ⟨hn0, hnh, hnp⟩ := hP.next_le
  have hE : env.heapEnd.toNat = 0x78000000 := by rw [hend]; rfl
  clear hB hF hP
  rv_introT hR
  rv_symT hp stop [386, 396] with [hlim]
  · have hX := (env.next M).isLt
    have e13 : (R .x13 + 8#64).toNat = (R .x13).toNat + 8 := toNat_add_ofNat (by omega)
    have e12 : (R .x12 + 8#64).toNat = (R .x12).toNat + 8 := toNat_add_ofNat (by omega)
    have hne : (R .x13).toNat + 8 ≠ (R .x11).toNat := fun h => hc (BitVec.eq_of_toNat_eq (by rw [e13]; exact h))
    clear hc
    refine ih (c - 1) _ _ (by omega) ⟨?_, by rw [Tactic.rf_get_x11, Tactic.rf_get_x13, e13]; omega⟩
    obtain ⟨M0, Mh, Mp, hF, hP, hB, hRd⟩ := lf_core (v := M.getMem (R .x12)) hlim hnm hI0
      (R' := Tactic.rf (R .x0) (R .x1) (top + 18446744073709551200#64) (R .x3) (R .x4) (R .x5) (R .x6) (R .x7)
        (R .x8) (R .x9) (R .x10) (R .x11) (R .x12 + 8#64) (R .x13 + 8#64) (M.getMem (R .x12)) (R .x15) (R .x16)
        (R .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (R .x24) (R .x25) (R .x26) (R .x27) (R .x28)
        (R .x29) (R .x30) (R .x31)) rfl rfl rfl rfl rfl rfl rfl rfl rfl
    refine ⟨M0, Mh, Mp, hF, hP, hB, hRd, h22, h11, w + 1, ?_, ?_, ?_⟩ <;>
      simp only [Tactic.rf_get_x22, Tactic.rf_get_x12, Tactic.rf_get_x13, Tactic.rf_get_x24, Tactic.rf_get_x21, e12,
        e13] <;> omega
  · exact gLe _ _ (lf_core hlim hnm hI0 rfl rfl rfl rfl rfl rfl rfl rfl rfl)

end Rv64mc.Proof.MainT

/-- info: 'Rv64mc.Proof.MainT.sLf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainT.sLf
