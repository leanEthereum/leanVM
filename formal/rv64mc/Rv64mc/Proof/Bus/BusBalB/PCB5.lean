/-
  Rv64mc.Proof.Bus.BusBalB.PCB5

  The block's coordinates with no abort (template labels 701 to 715 or 727): `BusBalT.SideB6`'s `b1_3b` with `CX`
  carried (`ILInvB`, `BFInvB`). The coordinates are no more than the side's weights (`nc_le`: at most `16`, or `1`
  for a `count` block, against `SideX`'s `16`, `16` and `1`), which the inner loop needs to miss
  `panic_bounds_check` at label 917.

  ## Main definitions

  * `ILInvB`, `BFInvB`

  ## Main results

  * `nc_le`, `b1_3bB`
-/

import Rv64mc.Proof.Bus.BusBalB.PCB4
import Rv64mc.Proof.Bus.BusBalB.PCRows

namespace Rv64mc.Proof.Bus.BusBalB.PC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx BMem BB RW BKeep CC CnMem NCm CPm blk_at crd_ok wts_ok cmem_bmem)
open Rv64mc.Proof.Layout.AddScaledBG (asB)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **Block `j`'s coordinates no more than side `k`'s weights.** -/
theorem nc_le {k j c Nc : Nat} {M1 M : MachineState} {t1 t2 t3 cnt : Word} {l : Model.LayoutRust} {N : Word}
    {i : Nat} (hk : k < 3) (hlim : 1152 ≤ top.toNat) (hM : CnMem env ret top regs m k M1 t1 t2 t3 cnt j Nc M)
    (hX : CX env top regs m k M1 j c l N i M) :
    (NCm top k M1 j m).toNat ≤ (RW top k 56 M1).toNat ∧ (NCm top k M1 j m).toNat ≤ 16 := by
  obtain ⟨⟨-, -, -, -, ⟨-, -, -, hOk, -⟩, hSX, -⟩, hj, hb, -⟩ := hX
  have hK := hM.1.2.2.1
  have hn : (NCm top k M1 j m).toNat = (sideBl l k)[j].coordinates.length := by
    obtain ⟨⟨ptr, cap, hv, -⟩, -⟩ := hb
    simp only [Layouts.BusBlock.coordinates, BitVec.add_zero] at hv
    show (m.getMem (BB top k M1 j + 16#64)).toNat = _
    rw [← Runtime.VecHdrT.vecLen_eq, hv.len_eq, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := hv.len_le; have := hv.cap_lt; omega)
  have hw := (hSX k hk).2
  have e : (top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * k + 56)).toNat = top.toNat - 424 + 80 * k + 56 := by
    rw [toNat_add_ofNat (by tn)]; tn
  have ew : RW top k 56 M1 = M.getMem (top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * k + 56)) :=
    (hK.2.2.2 _ (by rw [e]; omega) (by rw [e]; omega)).symm
  rw [← ew] at hw
  have h16 := (blk_bounds hOk hj).2.1
  rw [hn]
  refine ⟨?_, h16⟩
  by_cases h2 : k = 2
  · subst h2
    have e2 := blk_shape hOk hj
    have hm : (shp 2)[j]'(by rw [← sideBl_length hOk]; exact hj) ∈ Layout.LayoutOkB.blockShapesRust.2.2 :=
      List.getElem_mem _
    have := count_coords _ hm
    rw [← e2] at this
    simp only [ite_true] at hw
    exact le_trans this hw
  · simp only [h2, ite_false] at hw
    omega

/-- At label 715, the inner loop's head, coordinate `i`: `BusBalT.ILInv`'s registers and counts, the coordinates
    no more than the weights; `CnMem` and `CX` at `Nc`, the block form after `i` coordinates within
    `bud k j + 47 + i asB 81 5 2`. -/
def ILInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 cnt : Word) (j i : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ k < 3 ∧ R .x24 = BitVec.ofNat 64 j ∧
    R .x9 = BitVec.ofNat 64 k ∧ R .x20 = BB top k M1 j ∧
    (R .x22).toNat = (RW top k 56 M1).toNat + 1 - i ∧
    R .x26 = RW top k 48 M1 + 8#64 + BitVec.ofNat 64 (16 * i) ∧
    R .x23 = CPm top k M1 j m + 16#64 + BitVec.ofNat 64 (24 * i) ∧
    (R .x21).toNat = (RW top k 56 M1).toNat - ((NCm top k M1 j m).toNat - 1) ∧
    i < (NCm top k M1 j m).toNat ∧ (NCm top k M1 j m).toNat ≤ (RW top k 56 M1).toNat ∧
    ∃ (Nc : Word) (l : Model.LayoutRust), CnMem env ret top regs m k M1 t1 t2 t3 cnt j Nc.toNat M ∧
      CX env top regs m k M1 j (bud k j + 47 + i * asB 81 5 2) l Nc i M

/-- At label 727, after the coordinates: `BEInv`'s registers but `x23`; `CnMem` and `CX` with every coordinate
    added, within `bud k j + 47 + 16 asB 81 5 2`. -/
def BFInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 cnt : Word) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ k < 3 ∧ R .x24 = BitVec.ofNat 64 j ∧
    R .x9 = BitVec.ofNat 64 k ∧ R .x20 = BB top k M1 j ∧
    ∃ (Nc : Word) (l : Model.LayoutRust), CnMem env ret top regs m k M1 t1 t2 t3 cnt j Nc.toNat M ∧
      CX env top regs m k M1 j (bud k j + 47 + 16 * asB 81 5 2) l Nc (NCm top k M1 j m).toNat M

set_option rv_sym.heap true in
/-- **The block's coordinates** (labels 701 to 715, or 727 with none), `CX` carried. -/
theorem b1_3bB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 cnt : Word) (j : Nat)
    (hloop : ∀ R M, ILInvB env ret top regs m k M1 t1 t2 t3 cnt j 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1430, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ R M, BFInvB env ret top regs m k M1 t1 t2 t3 cnt j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1454, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BEInvB env ret top regs m k M1 t1 t2 t3 cnt j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1402, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h23, hk3, h24, h9, h20, Nc, l, hM, hCX⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hnw := nc_le hk3 (by omega) hM hCX
  have hY := PLift.up (And.intro (crd_ok hC hlim hM hk3) (And.intro (inWindow_iff.mp (wts_ok hM hk3).1) hM.2.2.1))
  obtain ⟨b1, b2, b3, -, -⟩ := blk_at hC hk3 (cmem_bmem hM)
  have hB := hM.1.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x24 = BitVec.ofNat 64 j ∧
      R .x9 = BitVec.ofNat 64 k ∧ R .x20 = RW top k 24 M1 + BitVec.ofNat 64 (48 * j) := ⟨h2, h8, h24, h9, h20⟩
  have hX := PLift.up (And.intro hM (And.intro hCX hnw))
  clear hB h2 h8 h23 h24 h9 h20 hM hCX hnw
  generalize hBd : RW top k 24 M1 + BitVec.ofNat 64 (48 * j) = B at hR b1 b2 b3
  have hbw : 0x10000000 ≤ B.toNat ∧ B.toNat + 48 ≤ 0x78000000 := ⟨b1, by have := hW.heapEnd_le; omega⟩
  clear b1 b2
  rv_introT hR
  rv_symT hp stop [1430, 1454] with [hlim]
  all_goals subst hBd
  · obtain ⟨⟨c16, -, -, -, -⟩, -, -⟩ := hY.down
    obtain ⟨hM, hCX, -⟩ := hX.down
    rw [c16] at hc
    have e0 : (NCm top k M1 j m).toNat = 0 := by rw [hc]; rfl
    refine hnext _ _ ⟨rfl, rfl, hk3, rfl, rfl, rfl, Nc, l, hM, ?_⟩
    rw [e0]
    exact ⟨bxc_mono hCX.1 (by omega), hCX.2⟩
  · obtain ⟨⟨c16, c8, -, -, cb⟩, hw, sL⟩ := hY.down
    obtain ⟨hM, hCX, hnw⟩ := hX.down
    rw [c16] at hc ⊢
    rw [c8, sL.2.2.2.1, sL.2.2.2.2.1, sL.2.2.2.2.2.1]
    have hn0 : (NCm top k M1 j m).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    refine hloop _ _ ⟨rfl, rfl, hk3, rfl, rfl, rfl, ?_, ?_, ?_, ?_, by omega, hnw.1, Nc, l, hM,
      by simpa using hCX⟩
    · simp only [Tactic.rf_get_x22]; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    · simp only [Tactic.rf_get_x26]; exact (BitVec.add_zero _).symm
    · simp only [Tactic.rf_get_x23]; exact (BitVec.add_zero _).symm
    · simp only [Tactic.rf_get_x21]; rw [BusBalT.cnt_val, BusBalT.dec_val hn0 (by omega)]

end Rv64mc.Proof.Bus.BusBalB.PC

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.b1_3bB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.b1_3bB
