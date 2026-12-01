/-
  Rv64mc.Proof.Bus.BusBalBC.CB4

  The block loop's `constant` call over a join parameter `J` reading only the claims' words (template labels 692 to
  701): `BusBalB.PC.b1_3aB` with `J` carried across the store at `sp + 0x100` and the call (`j_const`: `constant`
  writes only the block form at `sp + 0x3d0` and its fresh `Form`, at or above `NEXT`, where the claims' buffer is
  not).

  ## Main results

  * `hdr_c`, `j_const`, `b1_3aG`
-/

import Rv64mc.Proof.Bus.BusBalBC.CH1
import Rv64mc.Proof.Bus.BusBalB.PCB4

namespace Rv64mc.Proof.Bus.BusBalBC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalB Rv64mc.Proof.Bus.BusBalB.PC
open Rv64mc.Proof.Bus.BusBalT (Ctx DMem BB FF RW CC dmem_nlo ff_at cmem_const next_slot)
open Rv64mc.Proof.Layout.LayoutLimbB (ConstBF)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- A word of the claims' header is in the frame, below the block form and apart from `sp + 0x100`. -/
theorem hdr_c {t x : Nat} (ht : 1152 ≤ t) (h1 : t - 648 ≤ x) (h2 : x < t - 624) :
    t - 1152 ≤ x ∧ x < t - 176 ∧ x ≠ t - 896 := by
  omega

/-- **`J` after the store at `sp + 0x100` and `constant`**, which writes only into the block form. -/
theorem j_const {ret top : Word} {regs : Reg → Word} {m : MachineState} {J : MachineState → Prop} {k : Nat}
    {M1 M X : MachineState} {t1 t2 t3 w : Word} {out' : Word → Prop} (hJ : KeepJ top J) (hj : J M)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hD : DMem env ret top regs m k M1 t1 t2 t3 M)
    (hout : ∀ a, out' a → InRange (CC top) 24 a)
    (hk : ∀ a : Word, a.toNat < (env.next (M.setMem (top + 18446744073709550720#64) w)).toNat ∨
      (top + 18446744073709550464#64).toNat ≤ a.toNat → ¬ out' a →
      X.getMem a = (M.setMem (top + 18446744073709550720#64) w).getMem a) : J X := by
  have hlay := env.layout
  have hnx := hD.1.1.1.2.1
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  have hsN := next_slot (X := M) (v := w) hlim (c := 18446744073709550720#64) (by decide)
  have e9 : (top + 18446744073709550720#64).toNat = top.toNat - 896 := by tn
  have esp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  have eC : (CC top).toNat = top.toNat - 176 := by tn
  have nout : ∀ a : Word, a.toNat < top.toNat - 176 → ¬ out' a := fun a ha h => by
    have := hout a h; unfold InRange at this; omega
  have kM : ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat - 1152 ≤ a.toNat) →
      a.toNat < top.toNat - 176 → a.toNat ≠ top.toNat - 896 → X.getMem a = M.getMem a := fun a h1 h2 h3 =>
    (hk a (by rw [hsN, esp]; exact h1) (nout a h2)).trans
      (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e9]; exact h3)))
  exact j_dmem hJ hj ht hD (fun a ha => kM a (.inl ha) (by omega) (by omega))
    (fun a h1 h2 => have h := hdr_c ht h1 h2; kM a (.inr h.1) h.2.1 h.2.2)

set_option rv_sym.heap true in
/-- **`T2[j]` and `constant`** (labels 692 to 701), `CX` after, `J` carried. -/
theorem b1_3aG (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need : Nat} (hnC : 1152 + Spec.Layout.Constant.need ≤ need)
    (hcon : ConstBF env p L.constant.idx)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) {J : MachineState → Prop} (hJ : KeepJ top J) (k : Nat)
    (M1 : MachineState) (t1 t2 t3 cnt : Word) (j : Nat)
    (hnext : ∀ R M, BEInvB env ret top regs m k M1 t1 t2 t3 cnt j R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1402, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BDInvB env ret top regs m k M1 t1 t2 t3 cnt j R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1384, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h8, h23, hk3, h24, h13, h9, h12, h20, ho, h10, hkl, hM, hN⟩, hXB⟩, hjM⟩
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
  have hJp := PLift.up hjM
  clear hB h2 h8 h23 h24 h13 h9 h12 h20 h10 hM hN ho hkl hT2 hcj hcn hXB hXC hbm hLa hOk hjM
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
  refine hnext _ _ ⟨⟨rfl, rfl, rfl, hk3, rfl, rfl, rfl, env.next M, l, cmem_const hC hW hlim h16 hk3
    hM hN ho hkl hret1_14 hret1_20 hret1_15 (fun a h => ?_) keep1_1 hret1_16 ⟨hret1_17, hret1_18⟩,
    cx_const hC hlim hXC hjl hbm hret1_14 (fun a h => ?_) keep1_2 hret1_16 hret1_19⟩,
    j_const hJ hJp.down hlim hM.1 (fun a h => ?_) keep1_2⟩
  · exact h
  · exact h
  · exact h

end Rv64mc.Proof.Bus.BusBalBC

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.b1_3aG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.b1_3aG
