/-
  Rv64mcFaithful.ProofF.Walk.P1Tr

  **P1's second segment** (labels 110 to 125): the inlined `Sponge::new`'s lanes at `sp + 0x4f0` (the IV's words,
  the public input's, `memset` zeroing the other seventeen) and `keccak_f` on them, to `S126`.

  ## Main definitions

  * `S126`

  ## Main results

  * `lanes_at`, `seg1`
-/

import Rv64mcFaithful.ProofF.Walk.P1Front
import Rv64mcFaithful.ProofF.Shared.Lemmas.Bytes

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Layout.Tables (getMem_sl_ne)

/-- **Label 126**: `S110`'s registers but the IV's, the permuted lanes at `sp + 0x4f0`. -/
def S126 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = V.sp ∧ r .x8 = V.R0 .x14 ∧ r .x9 = V.R0 .x13 ∧ r .x18 = V.R0 .x11 ∧ r .x23 = V.R0 .x10 ∧
    r .x19 = Cut.pw V.pi 0 ∧ r .x20 = Cut.pw V.pi 1 ∧ r .x22 = Cut.pw V.pi 2 ∧ r .x24 = Cut.pw V.pi 3 ∧
    WordsAt M (V.sp + 0x4f0#64) (Model.keccakFRust (Model.newLanes V.bc.fiatShamirIv V.pi)) ∧
    Cut.Saved V.R0 M ∧ SW V V.m0 M ∧ M.code = V.m0.code

variable {V : Ent} {L : Link} {need : Nat}

/-- **The lanes before `keccak_f`**: words `0` to `7` stored at `sp + 0x4f0`, then `memset`'s zeros from
`sp + 0x530`. -/
theorem lanes_at (hO : Ok V L need) {m1 : MachineState}
    (hk : ∀ k < 8, m1.getMem (V.sp + BitVec.ofNat 64 (0x4f0 + 8 * k)) =
      (Model.newLanes V.bc.fiatShamirIv V.pi).getD k 0)
    (hz : ∀ k < 136, m1.getByte (V.sp + 1328#64 + BitVec.ofNat 64 k) = 0#8) :
    WordsAt m1 (V.sp + 1264#64) (Model.newLanes V.bc.fiatShamirIv V.pi) := by
  have hfr := hO.frn
  have hal : V.sp.toNat % 16 = 0 := by
    have := hO.fx.ctx.al; omega
  have hlen := Rv64mc.Proof.Transcript.newLanes_length V.bc.fiatShamirIv V.pi
  have e0 : (V.sp + 1264#64).toNat = V.sp.toNat + 1264 := hO.sl_toNat (o := 1264) (by decide)
  refine words_of (by rw [hlen, e0]; omega) fun j hj => ?_
  rw [hlen] at hj
  have ej : V.sp + 1264#64 + BitVec.ofNat 64 (8 * j) = V.sp + BitVec.ofNat 64 (0x4f0 + 8 * j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ej]
  rcases Nat.lt_or_ge j 8 with h8 | h8
  · exact hk j h8
  · have e1 : V.sp + BitVec.ofNat 64 (0x4f0 + 8 * j) = V.sp + 1328#64 + BitVec.ofNat 64 (8 * (j - 8)) := by
      rw [addK_addK, show 0x4f0 + 8 * j = 1328 + 8 * (j - 8) by omega]
    have e3 : (V.sp + 1328#64).toNat = V.sp.toNat + 1328 := hO.sl_toNat (o := 1328) (by decide)
    rw [e1, Rv64mc.Proof.Transcript.getMem_of_zero_bytes
      (by rw [toNat_add_ofNat (by omega), e3]; omega)
      (fun t ht => by rw [addK_addK]; exact hz _ (by omega)), newLanes_getD _ _ (by omega)]
    simp only [show ¬ j < 4 by omega, show ¬ j < 8 by omega, ite_false]
    rfl

set_option rv_sym.heap true in
/-- **Labels 110 to 125**: the lanes stored, `memset`, `keccak_f`, to `S126`. -/
theorem seg1 (hO : Ok V L need) (k : ∀ r M, S126 V r M → At V 252 r M) (r : Reg → Word) (M : MachineState)
    (hS : S110 V r M) : At V 220 r M := by
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfr := hO.frn
  obtain ⟨nS, hms, hnS⟩ := hO.callees.memset
  obtain ⟨nK, hkf, hnK⟩ := hO.callees.keccakF
  obtain ⟨h2, h8, h9, h18, h23, h19, h20, h22, h24, h14, h15, h16, h13, hsv, hsw, hcd⟩ := hS
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hcd
  have hst : V.env.Static M := V.env.static_frameW hO.pre.1.2.2.1 hsw fun a hw => by
    have := V.env.layout; omega
  have hal : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  have e4f0 := hO.sl_toNat (o := 0x4f0) (by decide)
  have e530 := hO.sl_toNat (o := 0x530) (by decide)
  unfold At Layout.Frame.At
  rv_introT h2
  rv_symTH hp stop [252] with [hL, hnS, hnK] using [hms, hkf (Model.newLanes V.bc.fiatShamirIv V.pi)]
  · exact Rv64mc.Proof.Transcript.newLanes_length _ _
  · refine lanes_at hO (fun j hj => ?_) (fun t ht => by rw [hret1_16 t ht]; rfl)
    have ea : (V.sp + BitVec.ofNat 64 (0x4f0 + 8 * j)).toNat = V.sp.toNat + (0x4f0 + 8 * j) :=
      hO.sl_toNat (by omega)
    rw [hret1_14 _ fun h => by
      simp only [StackW, ea, e530, BitVec.toNat_ofNat] at h; omega, newLanes_getD _ _ (by omega)]
    rw [h14, h15, h16, h13, h19, h20, h22, h24]
    interval_cases j <;>
      simp (config := { decide := true }) (disch := decide) only [getMem_sl_ne, MachineState.getMem_setMem_eq,
        Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Nat.reduceSub]
  · have hfm : FrameW (fun a => V.sp.toNat + 0x4f0 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x5b8 ∨
        V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat) M m2 := by
      refine (FrameW.trans ?_ hret1_14 fun a h => ?_).trans hret2_14 fun a h => ?_
      · repeat refine FrameW.setMem ?_ (.inl ⟨?_, ?_⟩)
        all_goals first | exact FrameW.refl _ _ | (rw [hO.sl_toNat (by decide)]; omega) | rw [hO.sl_toNat (by decide)]
      · simp only [StackW, e530, BitVec.toNat_ofNat] at h; omega
      · simp only [StackW, stateW, updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, e4f0] at h; omega
    refine k _ _ ⟨Tactic.rf_get_x2 .., (Tactic.rf_get_x8 ..).trans h8, (Tactic.rf_get_x9 ..).trans h9,
      (Tactic.rf_get_x18 ..).trans h18, (Tactic.rf_get_x23 ..).trans h23, (Tactic.rf_get_x19 ..).trans h19,
      (Tactic.rf_get_x20 ..).trans h20, (Tactic.rf_get_x22 ..).trans h22, (Tactic.rf_get_x24 ..).trans h24,
      hret2_16, hO.saved_keep hfm (fun a ha => by omega) hsv,
      hsw.call hfm (fun a ha => by omega), by rw [hret2_17, hret1_18]; simp only [MachineState.code_setMem, hcd]⟩

/-- info: 'Rv64mc.ProofF.Walk.lanes_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lanes_at

/-- info: 'Rv64mc.ProofF.Walk.seg1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg1

end Rv64mc.ProofF.Walk
