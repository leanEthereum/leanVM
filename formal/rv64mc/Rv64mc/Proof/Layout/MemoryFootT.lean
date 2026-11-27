/-
  Rv64mc.Proof.Layout.MemoryFootT

  `Flushes::memory`'s second contract (`SpecF`): `StateDerivedT.PostT`, and its `Flushes` grown only by memory
  allocated during the call (`PairFootT.Grows`), what `tables` needs of the builders called after it allocates its
  `Vec<Table>`'s buffer. It pushes only through `counted`, whose second contract (`CountedFootT.SpecF`) grows it so
  from `counted`'s entry, which keeps the `Flushes` of the entry (`postF`). The proof is `MemoryT.total`'s with that
  contract.

  ## Main definitions

  * `PostF`, `SpecF`

  ## Main results

  * `SpecF.specT`, `postF`, `totalF`
-/

import Rv64mc.Proof.Layout.MemoryT
import Rv64mc.Proof.Layout.CountedFootT

namespace Rv64mc.Proof.Layout.MemoryFootT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Layout.PairT (OutT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.MemoryT (PreT PreS preS_eq KPre frame2 cnt_pre chain_get)
open Rv64mc.Gen.Verifier.Layout.Flushes.Memory (Link tmpl)

variable {env : Env}

/-- The postcondition: `StateDerivedT.PostT`, and `self` grown only by memory allocated during the call. -/
def PostF (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  StateDerivedT.PostT env regs m r' m' ∧ PairFootT.Grows env m m' (regs .x10)

/-- **`Flushes::memory`, with where its result lies**, or the guest's abort. -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostF env) OutT AbortStop

/-- **The second contract gives the first.** -/
theorem SpecF.specT {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : MemoryT.SpecT env p i need :=
  Isa.TContract.mono h (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ ⟨⟨ha, hfr, hst, hP, _⟩, hc⟩ =>
    ⟨⟨ha, hfr, hst, hP⟩, hc⟩) fun _ _ _ _ _ _ _ h => h

/-- `counted`'s second postcondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def KPostF (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  CountedFootT.PostF env regs m r' m'

/-- **The return, from `counted`'s second postcondition**: `MemoryT.post`'s, and `self` grown only by fresh memory. -/
theorem postF {m M2 m3 : MachineState} {top : Word} {regs R' r3 : Reg → Word}
    (hpre : PreT env regs m) (h2 : regs .x2 = top) (hW : Windows env top m)
    (hstk : env.stackLimit.toNat + 112 ≤ top.toNat) (hF : env.Frame top Tactic.F m M2)
    (hFs : env.Frame (top + 18446744073709551504#64) (OutT R' M2) M2 m3)
    (hP : KPostF env R' M2 r3 m3) (s10 : R' .x10 = regs .x10) :
    (∀ x : Word, top.toNat - 40 ≤ x.toNat → x.toNat < top.toNat → m3.getMem x = M2.getMem x) ∧
      env.Frame top (OutT regs m) m m3 ∧ ∀ r', PostF env regs m r' m3 := by
  unfold KPostF CountedFootT.PostF at hP
  obtain ⟨hP1, hG⟩ := hP
  obtain ⟨k3, F3, hpost⟩ := MemoryT.post hpre h2 hW hstk hF hFs (by unfold MemoryT.KPost; exact hP1) s10
  refine ⟨k3, F3, fun r' => ⟨hpost r', ?_⟩⟩
  obtain ⟨⟨-, -, ⟨ha1, ha2⟩, -⟩, -, hFF, -⟩ := hpre
  rw [h2] at ha1
  have hlay := env.layout
  have htl := hW.top_le
  have kM := ConcatFormT.keepM (by omega) hF
  rw [s10] at hG
  exact PairFootT.Grows.of_keep hFF hF.1 (fun b hb => kM b (.inl hb)) (fun b h1 h2 => kM b (.inr (by omega))) hG

set_option rv_sym.heap true in
/-- **`Flushes::memory` is total, with where its result lies.** -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needK : Nat} (hnK : 112 + Constant.need ≤ need) (hnC : 112 + needC ≤ need)
    (hnN : 112 + needK ≤ need)
    (hconst : ConstantAlT.specT env p L.constant.idx) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    (hcnt : CountedFootT.SpecF env p L.counted.idx needK) : SpecF env p i need := by
  have hcnt' : HoldsT env p L.counted.idx needK (KPre env) (KPostF env) OutT AbortStop := by
    unfold KPre KPostF; exact hcnt
  suffices h : HoldsT env p i need (PreS env) (PostF env) OutT AbortStop by rwa [preS_eq] at h
  rv_autoT hp with [hL, hnK, hnC, hnN] using [hconst (Model.ofLimbsW (2#64, 0#64)), hcol, hcnt']
  all_goals
    have hP : PreT env regs m := by rw [← preS_eq]; exact hpre_6
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
    have hfw := hP.2.2.2.2.1.1.1
    have hfa := hP.2.2.2.2.1.1.2.1.2.1
    unfold InWin at hfw
    simp only [Layouts.Vec.byteSize] at hfw
    have htl := hpre_8.top_le
    have hE := hpre_8.heapEnd_le
    have hna := hpre_8.nextAddr_ge
    have x8 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := toNat_add_ofNat (by omega)
    have x16 : (regs .x11 + 16#64).toNat = (regs .x11).toNat + 16 := toNat_add_ofNat (by omega)
  all_goals try (rw [inWindow_iff]; omega)
  all_goals try omega
  all_goals
    have t8 := top_sub (top := top) (c := 18446744073709551608#64) (k := 8) rfl (by omega)
    have t16 := top_sub (top := top) (c := 18446744073709551600#64) (k := 16) rfl (by omega)
    have t24 := top_sub (top := top) (c := 18446744073709551592#64) (k := 24) rfl (by omega)
    have t32 := top_sub (top := top) (c := 18446744073709551584#64) (k := 32) rfl (by omega)
    have t40 := top_sub (top := top) (c := 18446744073709551576#64) (k := 40) rfl (by omega)
    have t112 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
    have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
    have F0 : env.Frame top Tactic.F m (((((m.setMem (top + 18446744073709551608#64) ret).setMem
        (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem
        (top + 18446744073709551584#64) (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)) :=
      Tactic.frame_store (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store
        (Tactic.frame_refl hpre_5) (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega)) (by omega)
        (by omega)) (by omega) (by omega)
    have F1 : env.Frame top Tactic.F m m1 := F0.trans hret1_14 (by omega) fun x hx => .inl (by
      unfold Spec.Layout.Term.Out InRange at hx
      simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Form.byteSize] at hx
      omega)
    have F2 := frame2 hlim F1 hret2_14 rfl
  · unfold KPre
    exact cnt_pre hP hpre_2 hpre_8 hpre_7 hlim F1 hret1_16 ⟨hret1_17, hret1_18⟩ hret2_14 hret2_16
      ⟨hret2_17, hret2_18⟩ rfl rfl rfl rfl rfl rfl rfl
  all_goals
    obtain ⟨k3, F3, hPost⟩ := postF hP hpre_2 hpre_8 hlim F2 hret3_14 hret3_16 rfl
    have o1 : ∀ x : Word, top.toNat - 40 ≤ x.toNat → x.toNat < top.toNat → ¬ Spec.Layout.Term.Out
        (updReg (Tactic.rf (regs .x0) L.s0.hi (top + 18446744073709551504#64) (regs .x3) (regs .x4) (regs .x5)
          (regs .x6) (regs .x7) (regs .x13) (regs .x12) (top + 18446744073709551504#64) 2#64 0#64 (regs .x13)
          (regs .x14) (regs .x15) (regs .x16) (regs .x17) (regs .x11) (regs .x10) (regs .x20) (regs .x21) (regs .x22)
          (regs .x23) (regs .x24) (regs .x25) (regs .x26) (regs .x27) (regs .x28) (regs .x29) (regs .x30) (regs .x31))
          .x1 (L.base + 60#64)) m x := fun x l1 l2 hx => by
      unfold Spec.Layout.Term.Out InRange at hx
      simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Form.byteSize] at hx
      omega
    have s : ∀ x : Word, top.toNat - 40 ≤ x.toNat → x.toNat < top.toNat → m3.getMem x =
        ((((((m.setMem (top + 18446744073709551608#64) ret).setMem
        (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem
        (top + 18446744073709551584#64) (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19))).getMem x :=
      fun x l1 l2 => by
        have hna : x ≠ env.nextAddr := fun e => by rw [e] at l1; omega
        have := hret1_14.2.1
        have := hret2_14.2.1
        rw [k3 x l1 l2, fkeep hret2_14 (by omega) (.inr (by omega)) hna (fun h => by
            unfold Spec.Layout.Term.Out InRange at h
            simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Form.byteSize] at h
            omega)]
        refine (chain_get (M := m1) (top := top) (a := regs .x11) (by omega) (.inr (by omega))).trans ?_
        rw [fkeep hret1_14 (by omega) (.inr (by omega)) hna (o1 x l1 l2)]
    have rd : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → 0 < k → k ≤ 40 → m3.getMem (top + c) =
        ((((((m.setMem (top + 18446744073709551608#64) ret).setMem
        (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem
        (top + 18446744073709551584#64) (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19))).getMem
          (top + c) := fun c k hc h0 hk => by
      have := top_sub (top := top) hc (by omega)
      exact s _ (by omega) (by omega)
    have s8 : m3.getMem (top + 18446744073709551608#64) = ret := by
      rw [rd _ 8 rfl (by omega) (by omega)]
      repeat rw [get_ne (by omega)]
      rw [MachineState.getMem_setMem_eq]
    have s16 : m3.getMem (top + 18446744073709551600#64) = regs .x8 := by
      rw [rd _ 16 rfl (by omega) (by omega)]
      repeat rw [get_ne (by omega)]
      rw [MachineState.getMem_setMem_eq]
    have s24 : m3.getMem (top + 18446744073709551592#64) = regs .x9 := by
      rw [rd _ 24 rfl (by omega) (by omega)]
      repeat rw [get_ne (by omega)]
      rw [MachineState.getMem_setMem_eq]
    have s32 : m3.getMem (top + 18446744073709551584#64) = regs .x18 := by
      rw [rd _ 32 rfl (by omega) (by omega)]
      repeat rw [get_ne (by omega)]
      rw [MachineState.getMem_setMem_eq]
    have s40 : m3.getMem (top + 18446744073709551576#64) = regs .x19 := by
      rw [rd _ 40 rfl (by omega) (by omega), MachineState.getMem_setMem_eq]
  · exact s8
  · exact ⟨⟨rfl, s16, s24, s32, s40, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, F3, hret3_15, hPost _⟩

end Rv64mc.Proof.Layout.MemoryFootT

/-- info: 'Rv64mc.Proof.Layout.MemoryFootT.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.MemoryFootT.totalF
