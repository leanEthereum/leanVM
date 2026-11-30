/-
  Rv64mc.Proof.Bus.BusBalB.PCB4

  The block loop's `constant` call with no abort (template labels 692 to 701): `BusBalT.SideB4`'s `b1_3a` through
  `constant`'s no-abort contract with its alignment (`LayoutLimbB.ConstBF`), its heap `47` within the block's
  budget (`bud_fit`). After it the block carries `CX`: `BXC` at `N = Nc` (`NEXT` at the call) and the Model
  layout `l`, block `j` the Model's (`own_l`) and the block form at `sp + 0x3d0` its Model value (`BFM`, the
  constant form, `bf_const`).

  ## Main definitions

  * `CX`, `BEInvB`

  ## Main results

  * `shp_len`, `bud_fit`, `own_l`, `frame_low`, `b1_3aB`
-/

import Rv64mc.Proof.Bus.BusBalB.PCB3
import Rv64mc.Proof.Layout.LayoutLimbB

namespace Rv64mc.Proof.Bus.BusBalB.PC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx BMem BDInv BEInv BB OW FF RW BKeep CC OWm FFm CnMem dmem_nlo ff_at blk_at base_m
  linv_lframe cmem_const next_slot)
open Rv64mc.Proof.Layout.LayoutLimbB (ConstBF)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)
open LeanVM.Protocol.Verifier (BusBlock)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- Each side has at most `51` blocks. -/
theorem shp_len (k : Nat) : (shp k).length ≤ 51 := by
  have := Layout.LayoutOkB.blockShapesRust_bounds
  match k with
  | 0 => simp only [shp]; omega
  | 1 => simp only [shp]; omega
  | _ + 2 => simp only [shp]; omega

/-- **A block within the budget**: block `j` of side `k` ends within `bbB`. -/
theorem bud_fit {k j : Nat} (hk : k < 3) (hj : j < 51) : bud k j + blkB ≤ bbB := by
  have := side_fit
  have h1 : bud k j + blkB ≤ cA + cB + k * cS + headB + 51 * blkB := by
    unfold bud; have := Nat.mul_le_mul_right blkB (show j + 1 ≤ 51 by omega); rw [Nat.add_mul] at this; omega
  have h2 : cA + cB + (k + 1) * cS ≤ bbB := by
    unfold bbB; have := Nat.mul_le_mul_right cS (show k + 1 ≤ 3 by omega); omega
  rw [Nat.add_mul] at h2
  omega

/-- **What a call keeps below `NEXT`**: every word below `NEXT` it does not name. -/
theorem frame_low {sp : Word} {out : Word → Prop} {M X : MachineState} (hf : env.Frame sp out M X)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    ∀ a : Word, a.toNat < (env.next M).toNat → ¬ out a → X.getMem a = M.getMem a := by
  intro a ha ho
  refine hf.2.2 a fun h => ?_
  have := env.layout
  rcases h with h | h | h | h
  · omega
  · omega
  · subst h; omega
  · exact ho h

variable {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **Block `j` is the Model layout `l`'s**: its entry words, its owner word the Model owner, below `6`. -/
theorem own_l {k j : Nat} {M1 M : MachineState} {t1 t2 t3 cnt : Word} {l : Model.LayoutRust}
    {bc : Model.BytecodeRust} (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hk : k < 3) (h : BMem env ret top regs m k M1 t1 t2 t3 cnt j M)
    (hL : Spec.Bus.LayoutAt env m (regs .x11) l bc) :
    ∃ hj : j < (sideBl l k).length, Spec.Bus.BusBlockAt env m (BB top k M1 j) (sideBl l k)[j] ∧
      M.getMem (BB top k M1 j + 40#64) = BitVec.ofNat 64 (sideBl l k)[j].owner := by
  obtain ⟨b1, b2, -, e48, -⟩ := blk_at hC hk h
  obtain ⟨⟨hB, ⟨R1, hI⟩, hK, -⟩, -, -, hj, -, hc2⟩ := h
  obtain ⟨-, s24, s32, -⟩ := (linv_lframe hI).2.2.2.2.1 k hk
  obtain ⟨hlen, -, hblk⟩ := blk_at_model hL hk
  have e24 : RW top k 24 M1 = m.getMem (regs .x11 + BitVec.ofNat 64 (32 + 24 * k)) := s24
  have e32 : RW top k 32 M1 = m.getMem (regs .x11 + BitVec.ofNat 64 (40 + 24 * k)) := s32
  have hjl : j < (sideBl l k).length := by rw [← hlen, ← e32]; omega
  have hb := hblk j hjl
  rw [← e24] at hb
  obtain ⟨-, -, -, -, -, ho, -⟩ := id hb
  refine ⟨hjl, hb, ?_⟩
  have ea : (RW top k 24 M1 + BitVec.ofNat 64 (48 * j) + 40#64).toNat < (env.next m).toNat := by
    rw [toNat_add_ofNat (by omega)]; omega
  show M.getMem (RW top k 24 M1 + BitVec.ofNat 64 (48 * j) + 40#64) = _
  rw [base_m hC hlim hB ea]; exact ho

/-- **The block body's facts from `constant` on**, at budget `c`, the block form after `i` coordinates:
    `BXC` at `N = Nc`, block `j` the Model's, the block form at `sp + 0x3d0` its Model value. -/
def CX (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState) (j c : Nat)
    (l : Model.LayoutRust) (Nc : Word) (i : Nat) (M : MachineState) : Prop :=
  BXC env top regs m c k j Nc.toNat l M ∧ ∃ hj : j < (sideBl l k).length,
    Spec.Bus.BusBlockAt env m (BB top k M1 j) (sideBl l k)[j] ∧
    BFM env Nc (CC top) M (wOf (sideBl l k)[j].owner) (sideBl l k)[j].coordinates i

/-- At label 701, after `constant`: `BEInv`'s registers, `CnMem` and `CX` at `Nc`, budget `bud k j + 47`. -/
def BEInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 cnt : Word) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧ k < 3 ∧
    R .x24 = BitVec.ofNat 64 j ∧ R .x9 = BitVec.ofNat 64 k ∧ R .x20 = BB top k M1 j ∧
    ∃ (Nc : Word) (l : Model.LayoutRust), CnMem env ret top regs m k M1 t1 t2 t3 cnt j Nc.toNat M ∧
      CX env top regs m k M1 j (bud k j + 47) l Nc 0 M

/-- **`CX` after `constant`**: `BXC` kept across the store at `sp + 0x100` and the call (`SK`), the block form the
    constant form. -/
theorem cx_const {out' : Word → Prop} {k j : Nat} {M1 M X : MachineState} {l : Model.LayoutRust} {w : Word}
    {v : LeanVM.Parameters.E} (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hXC : BXC env top regs m (bud k j) k j (env.next M).toNat l M) (hjl : j < (sideBl l k).length)
    (hbm : Spec.Bus.BusBlockAt env m (BB top k M1 j) (sideBl l k)[j])
    (hf : env.Frame (top + 18446744073709550464#64) out' (M.setMem (top + 18446744073709550720#64) w) X)
    (hout : ∀ a, out' a → InRange (CC top) 24 a)
    (hk : ∀ a : Word, a.toNat < (env.next (M.setMem (top + 18446744073709550720#64) w)).toNat ∨
      (top + 18446744073709550464#64).toNat ≤ a.toNat → ¬ out' a →
      X.getMem a = (M.setMem (top + 18446744073709550720#64) w).getMem a)
    (hF : Spec.Layout.FormIn (env.next M) (env.next X) X (CC top) (Model.constantRust v))
    (hb : (env.next X).toNat ≤ (env.next M).toNat + 47) :
    CX env top regs m k M1 j (bud k j + 47) l (env.next M) 0 X := by
  have hlay := env.layout
  have hsN := next_slot (X := M) (v := w) hlim (c := 18446744073709550720#64) (by decide)
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := by
    have := hf.2.1; have := hf.1; rw [hsN] at *; omega
  have hgT := hC.hT
  have e9 : (top + 18446744073709550720#64).toNat = top.toNat - 896 := by tn
  have esp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  have s1 : SK top (regs .x12) (env.next M).toNat M (M.setMem (top + 18446744073709550720#64) w) :=
    sk_set (by omega) (by rw [e9]; omega) (fun h => by rw [← h, e9] at hgT; omega)
      (.inr (.inr (.inr (.inl ⟨by rw [e9]; omega, by rw [e9]; omega⟩))))
  have s2 : SK top (regs .x12) (env.next M).toNat (M.setMem (top + 18446744073709550720#64) w) X :=
    sk_call hgT (by omega) (fun a h => by
      have := hout a h; unfold InRange at this
      have eC : (CC top).toNat = top.toNat - 176 := by tn
      exact .inl (by omega))
      (fun a ha => hk a (by rw [hsN, esp]; exact ha))
  have hnX := hf.1
  rw [hsN] at hnX
  refine ⟨bxc_keep hXC (s1.trans s2) hnX hnX (by have := hXC.1.2; omega) (by omega), hjl, hbm, bf_const hF⟩

set_option rv_sym.heap true in
/-- **`T2[j]` and `constant`** (labels 692 to 701), `CX` after. -/
theorem b1_3aB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need : Nat} (hnC : 1152 + Spec.Layout.Constant.need ≤ need)
    (hcon : ConstBF env p L.constant.idx)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word)
    (j : Nat)
    (hnext : ∀ R M, BEInvB env ret top regs m k M1 t1 t2 t3 cnt j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1402, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BDInvB env ret top regs m k M1 t1 t2 t3 cnt j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1384, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h23, hk3, h24, h13, h9, h12, h20, ho, h10, hkl, hM, hN⟩, hXB⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hhe := hW.heapEnd_le
  obtain ⟨l, hXC⟩ := bxc_of hXB
  obtain ⟨bc, -, hLa, hOk, -⟩ := hXC.2.2.2.2.1
  obtain ⟨hjl, hbm, -⟩ := own_l hC hlim hk3 hM hLa
  have hfit : (env.next M).toNat + 47 ≤ env.heapEnd.toNat := by
    have h1 := hXC.1.2
    have h2 := hCB.fit
    have h3 := bud_fit (j := j) hk3 (lt_of_lt_of_le hjl (by rw [sideBl_length hOk]; exact shp_len k))
    unfold blkB at h3
    omega
  obtain ⟨-, f1, f2, f3⟩ := ff_at hW hlim hM hN ho
  have hT2 := hM.1.2.2.2.2.2.1
  have hcj := hM.2.2.2.1
  have hcn := hM.2.2.2.2.1
  have hB := hM.1.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have sC : M.getMem (top + 18446744073709550640#64) = RW top k 72 M1 := hM.2.2.1.2.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x24 = BitVec.ofNat 64 j ∧ R .x13 = RW top k 64 M1 ∧ R .x9 = BitVec.ofNat 64 k ∧
      R .x12 = t2 + BitVec.ofNat 64 (16 * j) ∧ R .x20 = BB top k M1 j ∧ R .x10 = FF top k M1 j M :=
    ⟨h2, h8, h23, h24, h13, h9, h12, h20, h10⟩
  have tw : 0x10000000 ≤ (t2 + BitVec.ofNat 64 (16 * j)).toNat ∧
      (t2 + BitVec.ofNat 64 (16 * j)).toNat + 16 ≤ 0x78000000 ∧ (t2 + BitVec.ofNat 64 (16 * j)).toNat % 8 = 0 := by
    have hge1 : 268435456 ≤ (env.next M1).toNat := by
      obtain ⟨R1, hI⟩ := hM.1.2.1; have := hW.next_ge; have := hI.2.2.2.2.2.2.1.1.1.1; omega
    rcases hT2 with h0 | ⟨a1, a2, a3⟩
    · omega
    · have := Nat.mul_le_mul_left 16 (show j + 1 ≤ (M1.getMem (BusBalT.BLA top k + 40#64)).toNat by omega)
      rw [toNat_add_ofNat (by omega)]; omega
  have hX := PLift.up (And.intro hM (And.intro hN (And.intro ho (And.intro hkl (And.intro hXC
    (And.intro hjl hbm))))))
  clear hB h2 h8 h23 h24 h13 h9 h12 h20 h10 hM hN ho hkl hT2 hcj hcn hXB hXC hbm hLa hOk
  generalize hFd : FF top k M1 j M = F at hR f1 f2 f3
  have hfw : 0x10000000 ≤ F.toNat ∧ F.toNat + 24 ≤ 0x78000000 := ⟨f1, by omega⟩
  clear f1 f2
  generalize hTd : t2 + BitVec.ofNat 64 (16 * j) = T at hR tw
  generalize hBd : BB top k M1 j = B at hR
  rv_introT hR
  rv_symT hp stop [1402] with [hL, hlim, hnC]
    using [hcon (Model.ofLimbsW (RW top k 64 M1, RW top k 72 M1))]
  · rw [Rv64mc.Model.limbs_ofLimbsW]
  subst hFd hTd hBd
  obtain ⟨hM, hN, ho, hkl, hXC, hjl, hbm⟩ := hX.down
  refine hnext _ _ ⟨rfl, rfl, rfl, hk3, rfl, rfl, rfl, env.next M, l, cmem_const hC hW hlim h16 hk3
    hM hN ho hkl hret1_14 hret1_20 hret1_15 (fun a h => ?_) keep1_1 hret1_16 ⟨hret1_17, hret1_18⟩,
    cx_const hC hlim hXC hjl hbm hret1_14 (fun a h => ?_) keep1_2 hret1_16 hret1_19⟩
  · exact h
  · exact h

end Rv64mc.Proof.Bus.BusBalB.PC

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.b1_3aB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.b1_3aB
