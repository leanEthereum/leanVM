/-
  Rv64mc.Proof.Layout.StackF.Mid

  `stack`'s calls of `stack_offsets` (its functional contract, `StackOffsetsW.SpecF`, on the sizes the first loop
  wrote) and `try_allocate_in` (its contract with the zeroed bytes, `TryAllocSpecZT`) with values: `StackT.at136`'s
  and `StackT.at142`'s runs, carrying the blocks, the offsets and the log to the second loop, its zeroed block
  `n` `None`s (`elems_zero`).

  ## Main definitions

  * `X142`, `X136`

  ## Main results

  * `at142F`, `at136F`
-/

import Rv64mc.Proof.Layout.StackF.Loop2
import Rv64mc.Proof.Runtime.TryAllocateInZT
import Rv64mc.Proof.Multilinear.StackOffsetsW

namespace Rv64mc.Proof.Layout.StackF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Spec.Layout (UsizesAt ElemsAt)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.CloneT (ClonePostT)
open Rv64mc.Proof.Runtime.TryAllocateInZT (TryAllocSpecZT)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.StackT
open Rv64mc.Gen.Verifier.Layout.Stack (Link tmpl)

/-- **The values at instruction 142**, after `stack_offsets`: `x19` the blocks' count, the blocks at `B`, the offsets
    in the vector at `sp + 0x18`, the log after it. -/
def X142 (kappas : List Nat) (top B : Word) (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x19).toNat = (blocksOf kappas).length ∧ UsizesAt M B (blocksOf kappas) ∧
    WordsAt M (M.getMem (top + 18446744073709551520#64)) (offsOf kappas) ∧
    M.getMem (top + 18446744073709551536#64) = BitVec.ofNat 64 (logOf kappas)

set_option rv_sym.heap true in
/-- **From instruction 142**: `vec![None; n]` (`try_allocate_in`, zeroed), then the second loop or `finF`. -/
theorem at142F {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needT needH : Nat} (hta : TryAllocSpecZT env p L.tryAllocateInInVerifier.idx needT)
    (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top B : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {kappas : List Nat}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hnT : env.stackLimit.toNat + 128 + needT ≤ top.toNat) (hnH : env.stackLimit.toNat + 128 + needH ≤ top.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hn : (regs .x12).toNat = kappas.length)
    (hfin : ∀ R M, Fin env m top ret regs R M → R .x20 = BitVec.ofNat 64 (logOf kappas) →
      ElemsAt 16 OptU64At M (R .x12) (Model.stackRust kappas).1 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 202, ret, top⟩ :: rest, R, M⟩)
    (hl2 : ∀ O nb k R M, L2 env m top ret regs B O nb k R M → X2 kappas B O nb k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 176, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Inv142 env m top ret regs B R M → X142 kappas top B R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 142, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hX
  obtain ⟨hR2, hR8, hR9, hR21, hR18, hR22, hR23, hsv, hn8, hB, hV, hlen, hsl, hF, hS, hc⟩ := hI
  obtain ⟨hnb, hBv, hOv, hlogM⟩ := hX
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  have hnM := hF.2.1
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  have g : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 128 → (top + c).toNat = top.toNat - k :=
    fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
  have e128 := g 18446744073709551488#64 128 rfl (by omega)
  have e104 := g 18446744073709551512#64 104 rfl (by omega)
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 (And.intro hR21 (And.intro hR18 (And.intro hR22
    (And.intro hR23 hsv))))))
  rv_introT hR
  rv_symT hp stop [176, 202] with [hL] using [hta, hhe]
  all_goals
    obtain ⟨hn16, hok⟩ := hret1_17 hc_2
    have hzp := hret1_16 hc_2
    rw [show (16#64 : Word).toNat = 16 from rfl, cap_slot, ptr_slot] at hok hzp
    rw [show (16#64 : Word).toNat = 16 from rfl] at hn16
    have hcap : m1.getMem (top + 18446744073709551520#64) = regs .x12 := by
      rcases hok with ⟨h0, h1⟩ | ⟨-, h1, -⟩
      · rw [h1]; exact (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega) : (0#64 : Word) = regs .x12)
      · exact h1
    have hP : (regs .x12).toNat = 0 ∨ (0x10000000 ≤ (m1.getMem (top + 18446744073709551528#64)).toNat ∧
        (env.next m).toNat ≤ (m1.getMem (top + 18446744073709551528#64)).toNat ∧
        (m1.getMem (top + 18446744073709551528#64)).toNat + (regs .x12).toNat * 16 ≤ (env.next m1).toNat ∧
        (m1.getMem (top + 18446744073709551528#64)).toNat % 8 = 0) := by
      rcases hok with ⟨h0, -⟩ | ⟨-, -, hfr, h8⟩
      · exact .inl (by omega)
      · unfold Env.Fresh at hfr; exact .inr ⟨by omega, by omega, by omega, h8⟩
    have hZ0 : ElemsAt 16 OptU64At m1 (m1.getMem (top + 18446744073709551528#64))
        (List.replicate kappas.length none) := by
      rcases hzp.2 with ⟨h0, -⟩ | ⟨h0, -, hfr, hz⟩
      · rw [show kappas.length = 0 by omega]
        exact ⟨by simpa using (m1.getMem (top + 18446744073709551528#64)).isLt, fun k hk => absurd hk (by simp)⟩
      · have h8 : (m1.getMem (top + 18446744073709551528#64)).toNat % 8 = 0 := by
          rcases hok with ⟨h0', -⟩ | ⟨-, -, -, h8⟩
          · omega
          · exact h8
        unfold Env.Fresh at hfr
        have := hret1_14.2.1
        exact elems_zero (by omega) h8 fun k hk => hz (by decide) k (by omega)
    have hF1 : env.Frame top Tactic.F m m1 := hF.trans hret1_14 (by rw [e128]; omega) fun b hb => Or.inl (by
      change InRange (top + 18446744073709551512#64) tryAllocBytes b at hb
      unfold InRange tryAllocBytes at hb; rw [e104] at hb; omega)
    have hsl1 : Slots m1 top ret regs := slots_keep (by omega)
      (fun a h1 h2 => keep1_1 a (BitVec.le_def.2 (by rw [e128]; omega)) fun hb => by
        change InRange (top + 18446744073709551512#64) tryAllocBytes a at hb
        unfold InRange tryAllocBytes at hb; rw [e104] at hb; omega) hsl
    have hc1 := hret1_19.trans hc_1
    have hnm1 := hret1_14.1
  · refine hfin _ _ ⟨rfl, rfl, rfl, hcap, ⟨rfl, rfl, rfl, rfl⟩, hn16, hP, hsl1, hF1, hret1_15, hc1⟩ ?_ ?_ <;>
      simp only [Tactic.rf]
    · exact hlogM
    · rw [← acc_full, show (blocksOf kappas).length = 0 by rw [← hnb, hc]; rfl, acc_zero]; exact hZ0
  · have hnb0 : (R .x19).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨hB1, hB8, hB2⟩ := hB.resolve_left hnb0
    have hb := hV.2.1.2.2.1
    have hl := hV.2.2
    rw [hlen] at hl
    rw [vecCap_eq] at hl
    have hp8 : top + 18446744073709551512#64 + 8#64 = top + 18446744073709551520#64 := by rw [BitVec.add_assoc]; rfl
    have hp16 : top + 18446744073709551512#64 + 16#64 = top + 18446744073709551528#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [rvCapAt_eq, rvPtrAt_eq, hp8] at hb
    rw [vecLen_eq, hp16] at hlen
    obtain ⟨hO1, hO2, hO8⟩ : 0x10000000 ≤ (M.getMem (top + 18446744073709551520#64)).toNat ∧
        (M.getMem (top + 18446744073709551520#64)).toNat + 8 * (R .x19).toNat ≤ (env.next M).toNat ∧
        (M.getMem (top + 18446744073709551520#64)).toNat % 8 = 0 := by
      rcases hb with h0 | ⟨h1, h2, h3⟩
      · omega
      · unfold Env.Live at h2; exact ⟨h1, by omega, h3⟩
    have hx3 : (R .x19 <<< 3).toNat = 8 * (R .x19).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have hn0 : kappas.length ≠ 0 := by
      have := blocks_lt kappas (j := 0) (by omega); omega
    have hpt : (env.next M).toNat ≤ (m1.getMem (top + 18446744073709551528#64)).toNat := by
      rcases hok with ⟨h0, -⟩ | ⟨-, -, hfr, -⟩
      · omega
      · exact hfr.1
    have hout : ∀ b, TryAllocOut (updReg (Tactic.rf (R .x0) L.s6.hi (top + 18446744073709551488#64) (R .x3) (R .x4)
        (R .x5) (R .x6) (R .x7) (regs .x12) (regs .x10) (top + 18446744073709551512#64) (regs .x12) 1#64 8#64 16#64
        (R .x15) (R .x16) (R .x17) (R .x19 <<< 3) (R .x19) (M.getMem (top + 18446744073709551536#64)) B
        (M.getMem (top + 18446744073709551520#64)) (M.getMem (top + 18446744073709551528#64)) (regs .x24)
        (regs .x25) (regs .x26) (regs .x27) (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 324#64)) M b →
        env.stackLimit.toNat ≤ b.toNat := fun b hb => by
      change InRange (top + 18446744073709551512#64) tryAllocBytes b at hb
      unfold InRange tryAllocBytes at hb; rw [e104] at hb; omega
    have hBv1 := words_frame hret1_14 (.inr (by rw [List.length_map, ← hnb]; omega)) hout hBv
    have hOv1 := words_frame hret1_14 (.inr (by rw [offs_length, ← hnb]; omega)) hout hOv
    refine hl2 (M.getMem (top + 18446744073709551520#64)) (R .x19).toNat ((R .x19).toNat - 1) _ _
      ⟨rfl, rfl, rfl, hcap, rfl, ⟨rfl, rfl, rfl, rfl⟩, hn16, hP, by omega, hB1, hB8, by omega, hO1, hO8, by omega,
        ?_, ?_, ?_, ?_, hsl1, hF1, hret1_15, hc1⟩ ⟨hnb, ?_, hBv1, hOv1, ?_, ?_, ?_⟩ <;> simp only [Tactic.rf]
    · omega
    · omega
    · rw [hx3]; omega
    · rw [hlen, hx3]; omega
    · exact hlogM
    · omega
    · omega
    · rw [show (R .x19).toNat - 1 - ((R .x19).toNat - 1) = 0 by omega, acc_zero]; exact hZ0

/-- **The values at instruction 136**, after the first loop: `x19` the blocks' count, the blocks at `B`, their sizes
    at `x11`. -/
def X136 (kappas : List Nat) (B : Word) (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x19).toNat = (blocksOf kappas).length ∧ UsizesAt M B (blocksOf kappas) ∧ WordsAt M (R .x11) (wsOf kappas)

set_option rv_sym.heap true in
/-- **From instruction 136**: the blocks' offsets (`stack_offsets`, functional), then `at142F`. -/
theorem at136F {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needO : Nat} (hso : Multilinear.StackOffsetsW.SpecF env p L.stackOffsets.idx needO)
    {Q : State rvIsa → Prop} {ret top B : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {kappas : List Nat} (hkb : ∀ k ∈ kappas, k < 2 ^ 64)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hnO : env.stackLimit.toNat + 128 + needO ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h142 : ∀ R M, Inv142 env m top ret regs B R M → X142 kappas top B R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 142, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Inv136 env m top ret regs B R M → X136 kappas B R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 136, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hX
  obtain ⟨hR2, hR8, hR9, hR21, hR18, hR22, hR23, hR12, hsv, hn8, hB, hbuf, hsl, hF, hS, hc⟩ := hI
  obtain ⟨hnb, hBv, hPv⟩ := hX
  have hso' := hso (wsOf kappas)
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hnm := hF.1
  have hnM := hF.2.1
  have g : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 128 → (top + c).toNat = top.toNat - k :=
    fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
  have e128 := g 18446744073709551488#64 128 rfl (by omega)
  have e104 := g 18446744073709551512#64 104 rfl (by omega)
  have hwl : (wsOf kappas).length = (R .x19).toNat := by rw [hnb]; simp
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 (And.intro hR21 (And.intro hR18 (And.intro hR22
    (And.intro hR23 (And.intro hR12 hsv)))))))
  rv_introT hR
  rv_symT hp stop [142] with [hL] using [hso']
  have hn1 := hret1_14.1
  have hF1 : env.Frame top Tactic.F m m1 := hF.trans hret1_14 (by rw [e128]; omega) fun b hb => Or.inl (by
    change InRange (top + 18446744073709551512#64) 32 b at hb
    unfold InRange at hb; rw [e104] at hb; omega)
  have hsl1 : Slots m1 top ret regs := slots_keep (by omega) (fun a h1 h2 => hret1_14.2.2 a fun hw => by
    rcases hw with hw | hw | hw | hw
    · rw [e128] at hw; omega
    · have := hret1_14.2.1; omega
    · rw [hw] at h1; omega
    · change InRange (top + 18446744073709551512#64) 32 a at hw
      unfold InRange at hw; rw [e104] at hw; omega) hsl
  have hB' : (R .x19).toNat = 0 ∨ (0x10000000 ≤ B.toNat ∧ B.toNat % 8 = 0 ∧
      B.toNat + 8 * (R .x19).toNat ≤ (env.next m1).toNat) := hB.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by omega⟩
  have hBv1 : UsizesAt m1 B (blocksOf kappas) := words_frame hret1_14
    (hB.imp (fun h => by rw [List.length_map, ← hnb, h]) fun ⟨_, _, h3⟩ => by rw [List.length_map, ← hnb]; omega)
    (fun b hb => by
      change InRange (top + 18446744073709551512#64) 32 b at hb
      unfold InRange at hb; rw [e104] at hb; omega) hBv
  obtain ⟨ptr, cap, hva, -⟩ := hret1_24
  rw [ws_toNat hkb] at hva hret1_25
  have hptr : m1.getMem (top + 18446744073709551520#64) = ptr := by
    rw [← hva.ptr_eq, vecPtr_eq, BitVec.add_assoc]; rfl
  have hlog : m1.getMem (top + 18446744073709551536#64) = BitVec.ofNat 64 (logOf kappas) := by
    rw [← hret1_25, BitVec.add_assoc]; rfl
  refine h142 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, hn8, hB',
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩, hret1_22, hsl1, hF1, hret1_15, hret1_26.trans hc⟩
    ⟨hnb, hBv1, by rw [hptr]; exact hva.elems, hlog⟩

end Rv64mc.Proof.Layout.StackF
