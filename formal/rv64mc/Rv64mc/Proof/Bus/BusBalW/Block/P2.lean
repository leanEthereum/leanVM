/-
  Rv64mc.Proof.Bus.BusBalW.Block.P2

  The block's `constant` call with values (template labels 692 to 701): `BusBalT.b1_3a` again, with `T2[j]`'s limbs
  read into `x27`, `x25` (the selector `w`), the constant form `constant(beta)` a `self` value over `NEXT` at the
  call (`AddScaledVals.SelfV`, from `ConstantAlT`'s `FormIn`: its one monomial is empty, `selfV_nil`), and the
  memory below `NEXT`
  at the call and the frame words `VB` reads kept since the part's start (`Low`, `low_const`).

  ## Main definitions

  * `BEInvG`

  ## Main results

  * `selfV_nil`, `low_const`, `b1_3ag`
-/

import Rv64mc.Proof.Bus.BusBalW.Block.Keep

namespace Rv64mc.Proof.Bus.BusBalW.Block

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- At label 701 with values: `BEInv`'s registers; `CnMem` at `Nc = NEXT Ms` (`Ms` the memory at label 692);
    `Low` since `Ms`; the constant form at `sp + 0x3d0` a `self` value holding `ts`. -/
def BEInvG (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 cnt : Word) (j : Nat) (Ms : MachineState) (ts : List (List Nat × LeanVM.Parameters.E))
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧ k < 3 ∧
    R .x24 = BitVec.ofNat 64 j ∧ R .x9 = BitVec.ofNat 64 k ∧ R .x20 = BB top k M1 j ∧
    CnMem env ret top regs m k M1 t1 t2 t3 cnt j (env.next Ms).toNat M ∧ Low env (env.next Ms).toNat top Ms M ∧
    SelfV env (env.next Ms) (CC top) M ts

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **A `Form` whose monomials are all empty is a `self` value** (as `ColF.selfV_of_nil`). -/
theorem selfV_nil {lo a : Word} {M : MachineState} {ts : List (List Nat × LeanVM.Parameters.E)}
    (h : Spec.Layout.FormIn lo (env.next M) M a ⟨ts⟩) (hn : ∀ t ∈ ts, t.1 = []) : SelfV env lo a M ts := by
  refine ⟨h, fun t ht => ?_⟩
  have e := hn _ (List.getElem_mem ht)
  unfold Layout.AddScaledVals.Sep
  rw [e]
  exact ⟨by simp, .inl rfl⟩

/-- **`Low` across `constant`**: it writes the constant form's header and fresh memory, the part the slot
    `sp + 0x100`. -/
theorem low_const {out' : Word → Prop} {k j : Nat} {M1 M X : MachineState} {t1 t2 t3 cnt : Word}
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hM : BMem env ret top regs m k M1 t1 t2 t3 cnt j M) (hN : NLo env top m M)
    (hf : env.Frame (top + 18446744073709550464#64) out'
      (M.setMem (top + 18446744073709550720#64) (M.getMem (FF top k M1 j M + 8#64))) X)
    (hc : X.code = (M.setMem (top + 18446744073709550720#64) (M.getMem (FF top k M1 j M + 8#64))).code)
    (hs : env.Static X)
    (hout : ∀ a, out' a → InRange (CC top) 24 a)
    (hk : ∀ a : Word, top + 18446744073709550464#64 ≤ a → ¬ out' a →
      X.getMem a = (M.setMem (top + 18446744073709550720#64) (M.getMem (FF top k M1 j M + 8#64))).getMem a) :
    Low env (env.next M).toNat top M X := by
  have hlay := env.layout
  have hn0 := hM.1.1.1.1.1
  have hnM := hM.1.1.1.1.2.1
  have hsN := next_slot (X := M) (v := M.getMem (FF top k M1 j M + 8#64)) hlim (c := 18446744073709550720#64)
    (by decide)
  have hX0 := xmem_slot (v := M.getMem (FF top k M1 j M + 8#64)) (c := 18446744073709550720#64) hC.tO hlim
    (by decide) (by decide) (by decide) (xmem_of hM.1 hN)
  have rS : ∀ a : Word, a ≠ top + 18446744073709550720#64 →
      (M.setMem (top + 18446744073709550720#64) (M.getMem (FF top k M1 j M + 8#64))).getMem a = M.getMem a :=
    fun a ha => MachineState.getMem_setMem_ne ha
  generalize (M.setMem (top + 18446744073709550720#64) (M.getMem (FF top k M1 j M + 8#64))) = Ms
    at hf hc hk hsN hX0 rS
  have eC : (CC top).toNat = top.toNat - 176 := by tn
  have hout' : ∀ a, out' a → (top.toNat - 176 ≤ a.toNat ∧ a.toNat < top.toNat - 152) ∨
      ((env.next M).toNat ≤ a.toNat ∧ a.toNat < (env.next X).toNat) := fun a h => by
    have := hout a h; unfold InRange at this; exact .inl ⟨by omega, by omega⟩
  obtain ⟨-, kk⟩ := xmem_out hC hlim hX0 hn0 hf hc hs hout' hk
  rw [hsN] at kk
  have e9 : (top + 18446744073709550720#64).toNat = top.toNat - 896 := by tn
  intro a ha
  by_cases hs : env.heapEnd.toNat ≤ a.toNat ∧ a.toNat < env.stackLimit.toNat ∧ a ≠ env.nextAddr
  · rw [frame_static hf (fun c h => ?_) hs.1 hs.2.1 hs.2.2, rS a (Tactic.ne_of_toNat (by rw [e9]; omega))]
    rcases hout' c h with h | h
    · exact .inr (by omega)
    · exact .inl (by have := hf.2.1; omega)
  replace ha := ha.imp_right fun h => h.imp_right fun h => h.imp_right fun h => h.resolve_right hs
  have hno : ¬ out' a := fun h => by
    have := hout a h; unfold InRange at this; rw [eC] at this; omega
  rw [kk a (by omega) hno, rS a (Tactic.ne_of_toNat (by rw [e9]; omega))]

set_option rv_sym.heap true in
/-- **`T2[j]` and `constant(beta)`** with values (labels 692 to 701). -/
theorem b1_3ag (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need : Nat} (hnC : 1152 + Spec.Layout.Constant.need ≤ need)
    (hcon : Layout.ConstantAlT.specT env p L.constant.idx)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word) (j : Nat)
    (beta w : LeanVM.Parameters.E) (y19 y18 : Word)
    (hb : Model.ofLimbsW (RW top k 64 M1, RW top k 72 M1) = beta) :
    ∀ R M, (∀ R' M', BEInvG env ret top regs m k M1 t1 t2 t3 cnt j M (Model.constantRust beta).terms R' M' →
        R' .x19 = y19 → R' .x18 = y18 → R' .x27 = (Model.limbs w).1 → R' .x25 = (Model.limbs w).2 →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1402, ret, top⟩ :: rest, R', M'⟩) →
      BDInv env ret top regs m k M1 t1 t2 t3 cnt j R M →
      M.getMem (t2 + BitVec.ofNat 64 (16 * j)) = (Model.limbs w).1 →
      M.getMem (t2 + BitVec.ofNat 64 (16 * j) + 8#64) = (Model.limbs w).2 → R .x19 = y19 → R .x18 = y18 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1384, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hnext ⟨h2, h8, h23, hk3, h24, h13, h9, h12, h20, ho, h10, hkl, hM, hN⟩ hw0 hw1 h19 h18
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hhe := hW.heapEnd_le
  obtain ⟨-, f1, f2, f3⟩ := ff_at hW hlim hM hN ho
  have hT2 := hM.1.2.2.2.2.2.1
  have hcj := hM.2.2.2.1
  have hcn := hM.2.2.2.2.1
  have hge1 : 268435456 ≤ (env.next M1).toNat := by
    obtain ⟨R1, hI⟩ := hM.1.2.1; have := hW.next_ge; have := hI.2.2.2.2.2.2.1.1.1.1; omega
  have hB := hM.1.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have sC : M.getMem (top + 18446744073709550640#64) = RW top k 72 M1 := hM.2.2.1.2.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x24 = BitVec.ofNat 64 j ∧ R .x13 = RW top k 64 M1 ∧ R .x9 = BitVec.ofNat 64 k ∧
      R .x12 = t2 + BitVec.ofNat 64 (16 * j) ∧ R .x20 = BB top k M1 j ∧ R .x10 = FF top k M1 j M ∧
      R .x19 = y19 ∧ R .x18 = y18 :=
    ⟨h2, h8, h23, h24, h13, h9, h12, h20, h10, h19, h18⟩
  have tw : 0x10000000 ≤ (t2 + BitVec.ofNat 64 (16 * j)).toNat ∧
      (t2 + BitVec.ofNat 64 (16 * j)).toNat + 16 ≤ 0x78000000 ∧ (t2 + BitVec.ofNat 64 (16 * j)).toNat % 8 = 0 := by
    rcases hT2 with h0 | ⟨a1, a2, a3⟩
    · omega
    · have := Nat.mul_le_mul_left 16 (show j + 1 ≤ (M1.getMem (BLA top k + 40#64)).toNat by omega)
      rw [toNat_add_ofNat (by omega)]; omega
  have hX := PLift.up (And.intro hM (And.intro hN (And.intro ho hkl)))
  clear hB h2 h8 h23 h24 h13 h9 h12 h20 h10 hM hN ho hkl hT2 hcj hcn hge1 h19 h18
  generalize hFd : FF top k M1 j M = F at hR f1 f2 f3
  have hfw : 0x10000000 ≤ F.toNat ∧ F.toNat + 24 ≤ 0x78000000 := ⟨f1, by omega⟩
  clear f1 f2
  generalize hTd : t2 + BitVec.ofNat 64 (16 * j) = T at hR tw hw0 hw1
  generalize hBd : BB top k M1 j = B at hR
  rv_introT hR
  rv_symT hp stop [1402] with [hL, hlim, hnC]
    using [hcon (Model.ofLimbsW (RW top k 64 M1, RW top k 72 M1))]
  · rw [Rv64mc.Model.limbs_ofLimbsW]
  subst hFd hTd hBd
  have hCn := cmem_const hC hW hlim h16 hk3 hX.down.1 hX.down.2.1 hX.down.2.2.1 hX.down.2.2.2 hret1_14 hret1_19
    hret1_15 (fun a h => h) keep1_1 hret1_16 ⟨hret1_17, hret1_18⟩
  have hLo := low_const hC hlim hX.down.1 hX.down.2.1 hret1_14 hret1_19 hret1_15 (fun a h => h) keep1_1
  have hSV : SelfV env (env.next M) (CC top) m1 (Model.constantRust beta).terms := by
    rw [← hb]
    exact selfV_nil hret1_16 (by simp [Model.constantRust])
  refine hnext _ _ ⟨rfl, rfl, rfl, hk3, rfl, rfl, rfl, hCn, hLo, hSV⟩ rfl rfl ?_ ?_
  · simp only [Tactic.rf_get_x27]; exact hw0
  · simp only [Tactic.rf_get_x25]; exact hw1

end Rv64mc.Proof.Bus.BusBalW.Block

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Block.b1_3ag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Block.b1_3ag
