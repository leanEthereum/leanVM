/-
  Rv64mc.Proof.Whir.RingWeightW

  `verifier::ring_switch::ring_weight` computes `Model.ringWeightRust` (`specW`): the windowed partial contract with
  `RingWeightT.PreT`, `RingWeight.Pre` and `r` 8-byte aligned unless empty, `RingWeight.Post`, no `Out`. It comes from
  a functional total contract (`FnT`, `total`): `RingWeightT`'s proof with the values carried (the copy of `r`, which
  `memcpy` fills byte by byte and the inner loop squares in place, `RingWeightW/Inner.lean`; the total and the pass's
  product, `Outer.lean`), by `HoldsT.holds_abort_code` (`ofT`). The alignment is needed for the copy's value: `memcpy`
  copies bytes, and `EListAt` reads doublewords.

  ## Main definitions

  * `Extra`, `PreF`, `FnT`, `specW`

  ## Main results

  * `total_raw`, `total`, `ofT`
-/

import Rv64mc.Proof.Whir.RingWeightW.Outer
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Whir.RingWeightW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Whir.RingWeightT (Ctx BufF PInv shl4)
open Rv64mc.Gen.Verifier.RingSwitch.RingWeight (Link tmpl)

/-- The value facts: `RingWeight.Pre`, and `r` 8-byte aligned unless empty. -/
def Extra (env : Env) (r rp cs : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  Spec.Whir.RingWeight.Pre env r rp cs regs m ∧ ((regs .x11).toNat = 0 ∨ (regs .x10).toNat % 8 = 0)

/-- The precondition: `RingWeightT.PreT` and `Extra`. -/
def PreF (env : Env) (r rp cs : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  RingWeightT.PreT env regs m ∧ Extra env r rp cs regs m

/-- **`ring_weight`'s functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ r rp cs, HoldsT env p i need (PreF env r rp cs) (Spec.Whir.RingWeight.Post r rp cs) (Stop := AbortStop)

/-- **`ring_weight`'s windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ r rp cs, HoldsW env p i need (PreF env r rp cs) (Spec.Whir.RingWeight.Post r rp cs) (fun _ _ _ => False)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun r rp cs => (h r rp cs).holds_abort_code

/-- `Extra` sealed, so that the executor keeps it as one hypothesis. -/
@[irreducible] def ExtraS (env : Env) (r rp cs : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  Extra env r rp cs regs m

theorem extraS {env : Env} {r rp cs : List E} {regs : Reg → Word} {m : MachineState} :
    ExtraS env r rp cs regs m ↔ Extra env r rp cs regs m := by unfold ExtraS; rfl

set_option rv_sym.heap true in
/-- The steps from the entry, over `RingWeightT.PreT` and `Extra`. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH needC needM needS needF : Nat} (hnA : 144 + needA ≤ need)
    (hnH : 144 + needH ≤ need) (hnC : 144 + needC ≤ need) (hnM : 144 + needM ≤ need) (hnS : 144 + needS ≤ need)
    (hnF : 144 + needF ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA) (hhe : Aborts env p L.handleError.idx needH)
    (hcp : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needC) (hmu : Field.EMulT.specT env p L.mul.idx needM)
    (hsq : Field.ESquareT.specT env p L.square.idx needS)
    (haf : Aborts env p L.assertFailedUsizeUsize.idx needF) (r rp cs : List E) :
    HoldsT env p i need (fun regs m => RingWeightT.PreT env regs m ∧ ExtraS env r rp cs regs m)
      (Spec.Whir.RingWeight.Post r rp cs) (Stop := AbortStop) := by
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp stop [64] with [hL] using [hal', hhe, hcp, hmu, hsq, haf]
  all_goals
    have hhe' := hpre_11.heapEnd_le
    have hge := hpre_11.next_ge
    have hlay := env.layout
    have h16 : 16 * (regs .x11).toNat ≤ 0xc0000000 := by
      rcases hpre_6 with h | ⟨-, h⟩
      · omega
      · unfold InWin at h; omega
    have hshT : (regs .x11 <<< 4).toNat = 16 * (regs .x11).toNat := by
      rw [shl4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hC : Ctx env top regs m := ⟨by omega, hpre_10, hpre_11, hpre_5, by omega, by rw [hc_1]; exact hpre_7, hpre_8⟩
    obtain ⟨⟨⟨⟨hx11, hrE⟩, hrL⟩, ⟨⟨hx13, hrpE⟩, hrpL⟩, ⟨hx15, hcsE⟩, hcsL⟩, hra⟩ := extraS.mp hpre_9
    have hl1 := hrE.1
    have hl2 := hrpE.1
    have hl3 := hcsE.1
    simp only [List.length_map, Layouts.E.byteSize] at hl1 hl2 hl3 hrL hrpL hcsL hx11 hx13 hx15
    have hn : r.length = (regs .x11).toNat := by rw [hx11, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hnr : rp.length = r.length := by
      rw [hn, hc_1, hx13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hnc : cs.length = (regs .x15).toNat := by rw [hx15, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- the returns with no coefficient: the total `0`
  all_goals try
    intro v hv
    rw [rust_eq hnr.symm, List.eq_nil_of_length_eq_zero (by rw [hnc, hc]; rfl : cs.length = 0)] at hv
    obtain rfl := Option.some.inj hv
    rw [List.length_nil, st_zero, Model.limbs_zero]
    exact ⟨rfl, rfl⟩
  · -- `r` empty
    have hrz : r = [] := List.eq_nil_of_length_eq_zero (by rw [hn, hc_2]; rfl)
    refine head env p i L hp hL hnM hnS hmu hsq hk hpre_3 hC hn hnr hnc hrpE hrpL hcsE hcsL _ _
      ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    case refine_25 => rw [hrz]; exact Runtime.EBufW.nil (BitVec.isLt _)
    all_goals clear hrE hrpE hcsE
    all_goals try simp only [Tactic.rf]
    case refine_7 =>
      rcases Nat.eq_zero_or_pos (regs .x15).toNat with h0 | h0
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h0]; rfl)) hc
      · exact h0
    case refine_11 => exact .inl (by rw [hc_2]; rfl)
    all_goals rv_closeT
  all_goals
    have hn0 : (regs .x11).toNat ≠ 0 := by
      first
        | exact fun h => hc_2 (BitVec.eq_of_toNat_eq h)
        | exact fun h => hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨hlv, hwn⟩ := hpre_6.resolve_left hn0
    have hrl := hwn.lt
    unfold Env.Live at hlv
  · rw [hshT]; omega
  · rw [hshT]; omega
  · intro _ b h1 h2
    simp only [InRange, hshT] at h1 h2
    omega
  · have hn2 := hret2_14.2.1
    rw [hshT]
    refine .inr ⟨.inl ⟨by omega, by omega⟩, .inl (by omega), hwn.inWindow hpre_11, .inl (by unfold InWin at hwn; omega)⟩
  · -- `r` copied
    have hF2 := Tactic.frame_callF (top := top) (out := Tactic.F) (m := m) (by rv_closeT) hret2_14
      (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hE2 := Runtime.EBufW.frame hrE hF2 hpre_5 (by omega)
      ⟨.inl (by simp only [List.length_map, Layouts.E.byteSize]; omega),
        by simp only [List.length_map, Layouts.E.byteSize]; omega⟩ fun _ _ h => h
    have hn2 := hret2_14.2.1
    have hE4 := Runtime.EBufW.of_copy hE2 hret2_17 (hra.resolve_left hn0)
      (by simp only [List.length_map]; omega) (fun k hk => hret4_17 k (by simp only [List.length_map] at hk; omega))
    refine head env p i L hp hL hnM hnS hmu hsq hk hpre_3 hC hn hnr hnc hrpE hrpL hcsE hcsL _ _
      ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    case refine_25 => exact hE4
    all_goals clear hrE hrpE hcsE hE2 hE4
    all_goals try simp only [Tactic.rf]
    case refine_7 =>
      rcases Nat.eq_zero_or_pos (regs .x15).toNat with h0 | h0
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h0]; rfl)) hc
      · exact h0
    case refine_11 =>
      have := hret4_14.1
      exact .inr ⟨hret2_16, by omega, hret2_17⟩
    all_goals rv_closeT

/-- **`ring_weight` computes `Model.ringWeightRust`**, or ends the run with `a0 = 2`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH needC needM needS needF : Nat} (hnA : 144 + needA ≤ need)
    (hnH : 144 + needH ≤ need) (hnC : 144 + needC ≤ need) (hnM : 144 + needM ≤ need) (hnS : 144 + needS ≤ need)
    (hnF : 144 + needF ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA) (hhe : Aborts env p L.handleError.idx needH)
    (hcp : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needC) (hmu : Field.EMulT.specT env p L.mul.idx needM)
    (hsq : Field.ESquareT.specT env p L.square.idx needS)
    (haf : Aborts env p L.assertFailedUsizeUsize.idx needF) : FnT env p i need := fun r rp cs =>
  Isa.TContract.mono (total_raw env p i L hp hL hnA hnH hnC hnM hnS hnF hal hhe hcp hmu hsq haf r rp cs)
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, hP, h5⟩, hw⟩ => ⟨⟨h1, h2, h3, h4, ⟨hP.1, extraS.mpr hP.2⟩, h5⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Whir.RingWeightW

/-- info: 'Rv64mc.Proof.Whir.RingWeightW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.RingWeightW.total
