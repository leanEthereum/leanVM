/-
  Rv64mc.Proof.Layout.StackF

  `stack(kappas)` returns `Model.stackRust kappas`: the functional total contract (`SpecF`, in `StackFVals`) and the
  windowed partial one it gives (`specW`). The precondition is `StackT`'s with the kappas `n = a2` `usize`s at `a1`,
  each below `2^64` (the words in memory are the kappas only then; at the one call site, `build_layout`, they are at
  most `40`); the postcondition `StackT`'s with the offsets' vector at `sret` holding `stackRust`'s offsets as 16-byte
  `Option<u64>`s (`OptU64At`) and the log after it `stackRust`'s.

  The proof is `StackT.total`'s over the same cuts, each part carrying the values beside `StackT`'s states
  (`StackF.Loop1`, `StackF.Mid`, `StackF.Loop2`): the blocks `stacked_blocks` returned (its functional contract), the
  sizes the first loop wrote, the offsets and log `stack_offsets` returned (its functional contract), and the offsets'
  `Option`s the second loop set in the zeroed block of `try_allocate_in` (its contract with the zeroed bytes).

  ## Main results

  * `total`, `ofF`
-/

import Rv64mc.Proof.Layout.StackF.Loop1

namespace Rv64mc.Proof.Layout.StackF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Spec.Layout (UsizesAt ElemsAt)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.ReserveT (ReserveSpecT)
open Rv64mc.Proof.Runtime.TryAllocateInZT (TryAllocSpecZT)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.StackT
open Rv64mc.Gen.Verifier.Layout.Stack (Link tmpl)

theorem ofF {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  fun kappas => (h kappas).holds_abort_code

set_option rv_sym.heap true in
/-- **`stack` returns `Model.stackRust kappas`**, with 128 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needH needA needR needO needT needP : Nat} (hnB : 128 + needB ≤ need) (hnH : 128 + needH ≤ need)
    (hnA : 128 + needA ≤ need) (hnR : 128 + needR ≤ need) (hnO : 128 + needO ≤ need) (hnT : 128 + needT ≤ need)
    (hnP : 128 + needP ≤ need)
    (hsb : StackedBlocksW.SpecF env p L.stackedBlocks.idx needB) (hhe : Aborts env p L.handleError.idx needH)
    (hal : AllocSpecT env p L.alloc.idx needA) (hre : ReserveSpecT env 8 8 p L.reserve.idx needR)
    (hso : Multilinear.StackOffsetsW.SpecF env p L.stackOffsets.idx needO)
    (hta : TryAllocSpecZT env p L.tryAllocateInInVerifier.idx needT)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP) : SpecF env p i need := by
  intro kappas
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp stop [86] with [hL] using [hsb, hhe, hal']
  all_goals
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
    have := hpre_15.nextAddr_ge
    have hW1 := hpre_15.heapEnd_le
    have hge := hpre_15.next_ge
    have hpre : PreT env regs m := ⟨⟨hpre_6, hpre_7⟩, hpre_8, hpre_9, hpre_10⟩
    obtain ⟨hsl0, hF0, hS0, hc0⟩ := saved_ok (ret := ret) (regs := regs) hlim hpre_5 hpre_4
    simp only [saved] at hsl0 hF0 hS0 hc0
    have g : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 128 → (top + c).toNat = top.toNat - k :=
      fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
    have e128 := g 18446744073709551488#64 128 rfl (by omega)
    have hF1 : env.Frame top Tactic.F m m1 := hF0.trans hret1_14 (by rw [e128]; omega) fun b hb => Or.inl (by
      change InRange (top + 18446744073709551488#64) Layouts.Vec.byteSize b at hb
      unfold InRange Layouts.Vec.byteSize at hb; rw [e128] at hb; omega)
    have hsl1 : Slots m1 top ret regs := slots_keep (by omega)
      (fun a h1 h2 => keep1_1 a (BitVec.le_def.2 (by rw [e128]; omega)) fun hb => by
        change InRange (top + 18446744073709551488#64) Layouts.Vec.byteSize a at hb
        unfold InRange Layouts.Vec.byteSize at hb; rw [e128] at hb; omega) hsl0
    have p8 : top + 18446744073709551488#64 + 8#64 = top + 18446744073709551496#64 := by rw [BitVec.add_assoc]; rfl
    have p16 : top + 18446744073709551488#64 + 16#64 = top + 18446744073709551504#64 := by
      rw [BitVec.add_assoc]; rfl
    have hl := hret1_21
    rw [vecLen_eq, vecCap_eq, p16] at hl
    have hcb := hret1_20
    rw [rvCapAt_eq] at hcb
    have hb := hret1_19
    rw [rvCapAt_eq, rvPtrAt_eq, p8] at hb
    have hn8 : (m1.getMem (top + 18446744073709551504#64)).toNat * 8 < 2 ^ 63 := by omega
    have hB : (m1.getMem (top + 18446744073709551504#64)).toNat = 0 ∨
        (0x10000000 ≤ (m1.getMem (top + 18446744073709551496#64)).toNat ∧
          (m1.getMem (top + 18446744073709551496#64)).toNat % 8 = 0 ∧
          (m1.getMem (top + 18446744073709551496#64)).toNat + 8 * (m1.getMem (top + 18446744073709551504#64)).toNat ≤
            (env.next m1).toNat) := by
      rcases hb with h0 | ⟨h1, h2, h3⟩
      · exact .inl (by omega)
      · unfold Env.Live at h2; exact .inr ⟨h1, h3, by omega⟩
    have hsh : (m1.getMem (top + 18446744073709551504#64) <<< 3).toNat =
        8 * (m1.getMem (top + 18446744073709551504#64)).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have hnm1 := hret1_14.1
    have hnm0 := hF0.1
    have hc1 := hret1_25.trans hc0
    -- the blocks: `blocksOf kappas`
    have hlen := hret1_23
    have hus := hret1_24
    simp only [StackedBlocksW.blocksOf, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] at hlen hus
    rw [vecLen_eq, p16, hpre_11] at hlen
    rw [vecPtr_eq, p8, hpre_11] at hus
    have hle : (blocksOf kappas).length ≤ kappas.length :=
      (List.length_filter_le _ _).trans (List.length_range ▸ Nat.le_refl _)
    have hnbv : (m1.getMem (top + 18446744073709551504#64)).toNat = (blocksOf kappas).length := by
      rw [hlen, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle (hpre_11 ▸ (regs .x12).isLt))
    clear hret1_16 hret1_17 hret1_19 hret1_20 hret1_21 hret1_22 hret1_23 hret1_24 hb hlen
    have hfin := finF (kappas := kappas) hp hL hk hlim hpre_15 hpre_14 hpre_2 hpre hpre_11
    have hl2 := fun O nb k R M h hx => loop2F (B := m1.getMem (top + 18446744073709551496#64)) (O := O) (nb := nb)
      hp hL hpb hstop (by omega) hpre_15 hpre_14 hpre_11 hfin k R M h hx
    have h136 := at136F hp hL hso hpre_13 hstop (by omega) hpre_15 hpre_14
      (at142F hp hL hta hhe hstop (by omega) (by omega) hpre_15 hpre_14 hpre_11 hfin hl2)
    have h86 := at86F (B := m1.getMem (top + 18446744073709551496#64)) (kappas := kappas) hp hL hre hstop (by omega)
      hpre_15 hpre_14 fun P => at100F (P := P) hp hL hpre_15 hpre_14 hlim h136
        (fun P k R M h hx => loop1F (P := P) hp hL hpb hstop (by omega) hpre_15 hpre_14 hpre_10 hpre_11 hpre_12 h136
          k R M h hx)
  · have h0 : (m1.getMem (top + 18446744073709551504#64)).toNat = 0 := by
      have := congrArg BitVec.toNat hc; rw [hsh] at this; simp at this; omega
    exact h86 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, hn8,
      by simp only [Tactic.rf]; simp; omega,
      .inl h0, hsl1, hF1, hret1_15, hc1⟩ ⟨hnbv, hus, .inl (by omega)⟩
  · rw [hsh]; omega
  · have hF2 : env.Frame top Tactic.F m m2 := hF1.trans hret2_14 (by rw [e128]; omega) fun b hb => hb.elim
    have hsl2 : Slots m2 top ret regs := slots_keep (by omega)
      (fun a h1 h2 => keep2_1 a (BitVec.le_def.2 (by rw [e128]; omega))) hsl1
    have hnm2 := hret2_14.1
    have hus2 : UsizesAt m2 (m1.getMem (top + 18446744073709551496#64)) (blocksOf kappas) :=
      words_frame hret2_14 (hB.imp (fun h => by rw [List.length_map, ← hnbv, h]) fun ⟨_, _, h3⟩ => by
        rw [List.length_map, ← hnbv]; exact h3) (fun _ h => h.elim) hus
    rw [hsh] at hret2_18
    refine h86 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, hn8, rfl, ?_, hsl2, hF2, hret2_15,
      hret2_19.trans hc1⟩ ⟨hnbv, hus2, ?_⟩ <;> simp only [Tactic.rf]
    · exact hB.imp_right fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by omega, by omega, hret2_17, by omega⟩
    · exact hB.imp (fun h => by rw [← hnbv, h]) fun ⟨_, _, h3⟩ => by rw [← hnbv]; omega

end Rv64mc.Proof.Layout.StackF

/-- info: 'Rv64mc.Proof.Layout.StackF.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.StackF.total
