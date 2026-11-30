/-
  Rv64mc.Proof.Bus.BusLayoutW

  `bus_layout(framework, blocks)` returns `Model.busLayoutRust`: the functional total contract (`SpecF`) and the
  windowed partial one it gives (`specW`). The precondition is `BusLayoutT`'s with the framework's sizes `fw` and the
  blocks `bs` as the entry's memory holds them (`Ent`: `a2` sizes at `a1`, aligned and on the stack at or above the
  stack pointer or below `NEXT`, unless none; each block's `log_rows` at word `3`, every value below `2^64`); the
  postcondition `BusLayoutT`'s and the framework's placements, the blocks' (`PlW`, 16 bytes each) and the depth of
  `Model.busLayoutRust fw bs` (`PostF`).

  The proof is `BusLayoutT.total`'s, its parts re-run with the values (`BusLayoutW.Front`, `BusLayoutW.Back`), and
  `stack_offsets` by its functional contract (`StackOffsetsW.SpecF`).

  ## Main definitions

  * `PreF`, `SpecF`, `specW`

  ## Main results

  * `total`, `ofT`
-/

import Rv64mc.Proof.Bus.BusLayoutW.Back
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Bus.BusLayoutW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Protocol.Verifier
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.ReserveT (ReserveSpecT)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Bus.BusLayoutT
open Rv64mc.Gen.Verifier.Bus.BusLayout (Link tmpl)

/-- **The functional precondition**: the total one, the framework's sizes and the blocks' `log_rows` at entry. -/
def PreF (env : Env) (fw : List Nat) (bs : List BusBlock) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Ent env m regs fw bs

/-- **The functional total contract of `bus_layout`.** -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fw bs, HoldsT env p i need (PreF env fw bs) (PostF env fw bs) (Spec.Whir.SretOut 56) AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fw bs, HoldsW env p i need (PreF env fw bs) (PostF env fw bs) (Spec.Whir.SretOut 56)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  fun fw bs => (h fw bs).holds_abort_code

set_option rv_sym.heap true in
/-- **`bus_layout` returns `Model.busLayoutRust`**, with 112 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needH needR needM needO needS : Nat} (hnH : 112 + needH ≤ need) (hnA : 112 + needA ≤ need)
    (hnR : 112 + needR ≤ need) (hnM : 112 + needM ≤ need) (hcp : MemcpySpecT env p L.memcpy.idx needM)
    (hnS : 112 + needS ≤ need) (hass : Aborts env p L.assertFailed.idx needS)
    (hnO : 112 + needO ≤ need) (hso : Multilinear.StackOffsetsW.SpecF env p L.stackOffsets.idx needO)
    (hhe : Aborts env p L.handleError.idx needH) (hal : AllocSpecT env p L.alloc.idx needA)
    (hre : ReserveSpecT env 8 8 p L.reserve.idx needR) :
    SpecF env p i need := by
  intro fw bs
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp stop [54] with [hL] using [hhe, hal']
  all_goals
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
    have := hpre_20.nextAddr_ge
    have hW1 := hpre_20.heapEnd_le
    have hge := hpre_20.next_ge
    have htop := hpre_20.top_le
    have hM0 := saved_ok (ret := ret) (regs := regs) hlim hpre_5 hpre_4
    simp only [saved] at hM0
    have hnf : (regs .x12).toNat * 8 < 2 ^ 32 := by
      rcases hpre_10 with h | ⟨h1, -, -⟩
      · omega
      · rw [inWindow_iff] at h1; omega
    have hnb : (regs .x14).toNat * 48 < 2 ^ 32 := by
      rcases hpre_11 with h | ⟨-, h2, -⟩
      · omega
      · unfold Env.Live at h2; omega
    have hn : (regs .x14 + regs .x12).toNat = (regs .x14).toNat + (regs .x12).toNat := by
      rw [BitVec.toNat_add]; omega
    have hsh : ((regs .x14 + regs .x12) <<< 3).toNat = 8 * (regs .x14 + regs .x12).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have hpre : PreT env regs m := ⟨⟨hpre_6, hpre_7⟩, hpre_8, hpre_9, hpre_10, hpre_11⟩
    have hE : Ent env m regs fw bs := ⟨hpre_12, hpre_13, hpre_14, hpre_15, hpre_16, hpre_17, hpre_18⟩
    have h226 := finF hp hL hE hk hlim hpre_20 hpre_19 hpre_2 hpre
    have h214 := at214F hp hL hcp hE (by omega) hpre_20 hpre_19 h226
    have h190 := at190F hp hL hal' hhe hE hstop (by omega) (by omega) hpre_20 hpre_19 h214
    have h146 := at146F hp hL hal' hhe hass hE hstop (by omega) (by omega) (by omega) hpre_20 hpre_19 h190
      fun P O k R M h => loop2F hp hL hass hE hstop (by omega) hpre_20 hpre_19 h190 k R M h
    have h118 := at118F hp hL hso hhe hE hstop (by omega) (by omega) hpre_20 hpre_19 h146
    have h90 := at90F hp hL hpre_20 hpre_11 hE h118 (loop1F hp hL hlim hpre_20 hpre_19 hpre_5 hE h118)
    have h74 := at74F hp hL hcp (by omega) hpre_20 hpre_19 hpre_5 hpre_2 hpre_10 hE h90
    have h54 := at54 hp hL hre hstop (by omega) hpre_20 hpre_19 h74
  · refine h54 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ⟨rfl, rfl, rfl⟩, hn, ?_, .inl ?_, hM0⟩ <;>
      simp only [Tactic.rf]
    · rw [hc]
    · omega
    · rw [hc]; rfl
  · rw [hsh]; omega
  · have hM1 := memOk_call hlim hM0 hret1_14 hret1_15 hret1_19 fun a h => h.elim
    rw [hsh] at hret1_18
    refine h54 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, hn, ?_, .inr ⟨?_, hret1_16, hret1_17, ?_⟩,
      hM1⟩ <;> simp only [Tactic.rf] <;> omega

end Rv64mc.Proof.Bus.BusLayoutW

/-- info: 'Rv64mc.Proof.Bus.BusLayoutW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusLayoutW.total
