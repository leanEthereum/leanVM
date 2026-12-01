/-
  Rv64mcFaithful.ProofF.RingSwitch.Coef0

  The first chunk of `ring_coefficients`' inner loop (inlined in `ring_switch`): from its head, label 588 (index
  1176), to label 704 (index 1408), 116 instructions of the inlined field products (bit spreads and masks), with
  eight stores into the frame and two loads through the powers' cursor `a2`. The chunk's frame invariant: the
  registers it does not write kept, every word of memory kept but the eight frame words it stores, the three cursors
  it saves (at `sp + 0x168`, `0x170`, `0x178`) in place, the code map and the static data kept.

  ## Main definitions

  * `coefW`

  ## Main results

  * `coef0`
-/

import Rv64mcFaithful.ProofF.RingSwitch.Help

namespace Rv64mc.ProofF.RingSwitch

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.GenF.Verifier.RingSwitch.RingSwitch (Link tmpl)

/-- The frame words the chunk stores, at `sp + 0x140` to `sp + 0x178`. -/
def coefW (sp : Word) (a : Word) : Prop := sp.toNat + 0x140 ≤ a.toNat ∧ a.toNat < sp.toNat + 0x180

set_option rv_sym.heap true in
/-- **The first chunk of the coefficients' inner loop.** -/
theorem coef0 (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {m : MachineState}
    (hW : WindowsH env top m) (hlim : env.stackLimit.toNat + 656 ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hk : ∀ (R R' : Reg → Word) (M M' : MachineState), R' .x2 = R .x2 ∧ R' .x9 = R .x9 ∧ R' .x18 = R .x18 ∧
      R' .x19 = R .x19 ∧ R' .x24 = R .x24 ∧ R' .x25 = R .x25 ∧ FrameW (coefW (R .x2)) M M' ∧ M'.code = M.code ∧
      M'.getMem (R .x2 + 0x168#64) = R .x12 ∧ M'.getMem (R .x2 + 0x170#64) = R .x10 ∧
      M'.getMem (R .x2 + 0x178#64) = R .x11 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1408, ret, top⟩ :: rest, R', M'⟩) :
    ∀ (R : Reg → Word) (M : MachineState), R .x2 = top + 18446744073709550960#64 ∧
      env.alloc.bottom + 8 ≤ (R .x12).toNat ∧ (R .x12).toNat + 8 ≤ env.alloc.top ∧ (R .x12).toNat % 8 = 0 ∧
      M.code = m.code →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1176, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, hlo, hhi, h8, hc⟩
  have hsl := hW.stackLimit_ge
  have htl := hW.top_le
  have hhg := hW.heap_ge
  have hhe := hW.heapEnd_le
  have e : (top + 18446744073709550960#64).toNat = top.toNat - 656 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hm8 : (R .x12 + 18446744073709551608#64).toNat = (R .x12).toNat - 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hR := And.intro h2 (And.intro (rfl : R .x9 = R .x9) (rfl : R .x12 = R .x12))
  rv_introT hR
  rv_symT hp stop [1408] with [hlim]
  all_goals try first
    | exact hW.heap (by omega) (by omega)
    | exact noCodeAt_of_windowsH hW (by (try simp only [MachineState.code_setMem]); exact hc)
        (hW.stack (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) (by decide)
  apply hk R _ M _
  refine ⟨h2.symm, rfl, rfl, rfl, rfl, rfl, ?_, by simp only [MachineState.code_setMem], ?_, ?_, ?_⟩
  · rv_frameW
    all_goals exact ⟨by rw [h2, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
      by rw [h2, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega⟩
  all_goals
    rw [h2, BitVec.add_assoc]
    simp (disch := decide) only [BitVec.reduceAdd, getMem_setMem_off, MachineState.getMem_setMem_eq]

end Rv64mc.ProofF.RingSwitch

/-- info: 'Rv64mc.ProofF.RingSwitch.coef0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.RingSwitch.coef0
