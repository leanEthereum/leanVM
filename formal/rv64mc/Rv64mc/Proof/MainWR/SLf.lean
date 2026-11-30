/-
  Rv64mc.Proof.MainWR.SLf

  `main`'s combined part `SLfWR` (the leaf's copy loop, labels 193 to 197): `MainB.sLfB`'s loop, each round closing
  the `MainW` half by `MainW.lfW_step` and the `MainB` half by `MainB.lfB_core`.

  ## Main results

  * `sLfWR`
-/

import Rv64mc.Proof.MainWR.Defs
import Rv64mc.Proof.MainW.SLf
import Rv64mc.Proof.MainB.SLf

namespace Rv64mc.Proof.MainWR

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (PA.next_le)
open Rv64mc.Proof.MainB (lfB_core)
open Rv64mc.Proof.MainW (lfW_step)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- The leaf copy loop's invariant with `c` words left. -/
def LfIWR (env : Env) (words : List Word) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k j c : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  ILfWR words k j env ret top regs m R M ∧ (R .x11).toNat = (R .x13).toNat + 8 * c

/-- **`SLfWR`**: the leaf's copy loop, from `ILfWR k i` to `ILeWR k i`, by `Total.loop` on the words left. -/
theorem sLfWR (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) {need : Nat}
    (hn : 416 ≤ need) (words : List Word) : SLfWR env words p i need := by
  intro k j Q ret top rest regs m hstk hal hW h2 hC houts
  have gLe : Goes env p i Q ret top rest regs m 396 (ILeWR words k j) := houts (396, ILeWR words k j) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hnm : (env.next m).toNat = 0x20000000 := by rw [hC.1.2.2.2]; rfl
  have hend := hC.2.2.2
  have hCW := hC.mctxW
  clear houts
  suffices h : ∀ c R M, LfIWR env words ret top regs m k j c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 386, ret, top⟩ :: rest, R, M⟩ by
    intro R M hI
    have hI' := hI
    obtain ⟨-, ⟨-, -, -, ⟨-, -, -, -, -, h11, w, hw, -, h13⟩, -⟩⟩ := hI'
    exact h ((R .x22).toNat - w) R M ⟨hI, by omega⟩
  refine Total.loop (I := rvIsa) (LfIWR env words ret top regs m k j) fun c R M hI ih => ?_
  have hW0 := hI.1.1
  have hB0 := hI.1.2
  obtain ⟨⟨-, ⟨M0, Mh, Mp, ⟨hF, hP, hB, hRd, h22, h11, w, hw, h12, h13⟩, -⟩⟩, hc11⟩ := hI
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
    refine ih (c - 1) _ _ (by omega) ⟨⟨?_, ?_⟩, by rw [Tactic.rf_get_x11, Tactic.rf_get_x13, e13]; omega⟩
    · exact (lfW_step (R' := Tactic.rf (R .x0) (R .x1) (top + 18446744073709551200#64) (R .x3) (R .x4) (R .x5)
        (R .x6) (R .x7) (R .x8) (R .x9) (R .x10) (R .x11) (R .x12 + 8#64) (R .x13 + 8#64) (M.getMem (R .x12))
        (R .x15) (R .x16) (R .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (R .x24) (R .x25) (R .x26)
        (R .x27) (R .x28) (R .x29) (R .x30) (R .x31)) hlim hal hCW hW0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl).1 hc
    · clear hc
      obtain ⟨M0, Mh, Mp, ⟨hF, hP, hB, hRd⟩, hBc, q, idx, hDB, hph, hpa⟩ :=
        lfB_core (v := M.getMem (R .x12)) hlim hnm hB0
        (R' := Tactic.rf (R .x0) (R .x1) (top + 18446744073709551200#64) (R .x3) (R .x4) (R .x5) (R .x6) (R .x7)
          (R .x8) (R .x9) (R .x10) (R .x11) (R .x12 + 8#64) (R .x13 + 8#64) (M.getMem (R .x12)) (R .x15) (R .x16)
          (R .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (R .x24) (R .x25) (R .x26) (R .x27)
          (R .x28) (R .x29) (R .x30) (R .x31)) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      refine ⟨M0, Mh, Mp, ⟨hF, hP, hB, hRd, h22, h11, w + 1, ?_, ?_, ?_⟩, hBc, q, idx, hDB, hph, hpa⟩ <;>
        simp only [Tactic.rf_get_x22, Tactic.rf_get_x12, Tactic.rf_get_x13, Tactic.rf_get_x24, Tactic.rf_get_x21,
          e12, e13] <;> omega
  · exact gLe _ _ ⟨(lfW_step (R' := Tactic.rf (R .x0) (R .x1) (top + 18446744073709551200#64) (R .x3) (R .x4)
      (R .x5) (R .x6) (R .x7) (R .x8) (R .x9) (R .x10) (R .x11) (R .x12 + 8#64) (R .x13 + 8#64) (M.getMem (R .x12))
      (R .x15) (R .x16) (R .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (R .x24) (R .x25) (R .x26)
      (R .x27) (R .x28) (R .x29) (R .x30) (R .x31)) hlim hal hCW hW0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl).2 hc, lfB_core hlim hnm hB0 rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩

end Rv64mc.Proof.MainWR

/-- info: 'Rv64mc.Proof.MainWR.sLfWR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainWR.sLfWR
