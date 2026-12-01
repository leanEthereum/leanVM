/-
  Rv64mc.Proof.Whir.RingWeightB

  `verifier::ring_switch::ring_weight(r, r_prime, coefficients)` never aborts where `r` and `r_prime` have one length
  and the heap at entry holds `r`'s copy (`specB`): `RingWeightT`'s contract with no stopping set under `PreB`. The
  `assert_eq!` on the lengths is refuted by the precondition; the copy's block takes `16 len(r) + 7` (`rwBudget`),
  so `Fits` passes its size check and `alloc` under `Fits` never returns null. Only the entry is restated: the loops
  (`head`, `outer`, `inner`) allocate nothing and are `RingWeightT`'s.

  ## Main definitions

  * `rwBudget`, `PreB`, `specB`

  ## Main results

  * `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Whir.RingWeightT
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.Whir.RingWeightB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Whir.RingWeightT
open Rv64mc.Gen.Verifier.RingSwitch.RingWeight (Link tmpl)

/-- `ring_weight`'s heap: `r`'s copy, `len(r)` (`a1`) `E`s, and `alloc`'s rounding. -/
def rwBudget (regs : Reg → Word) (_m : MachineState) : Nat := 16 * (regs .x11).toNat + 7

/-- The precondition with no abort: `PreT`, `r` and `r_prime` of one length, `Fits`, `r_prime` and the coefficients,
    unless empty, `Placed`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ regs .x11 = regs .x13 ∧ Fits env rwBudget regs m ∧
    ((regs .x13).toNat = 0 ∨ Placed env m (regs .x12) (16 * (regs .x13).toNat)) ∧
    ((regs .x15).toNat = 0 ∨ Placed env m (regs .x14) (16 * (regs .x15).toNat))

/-- **`ring_weight` with no abort.** -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (fun _ _ _ _ => True)

/-- A word of the stack is none of a copy's dwords into the heap. -/
theorem not_dwords {env : Env} {d b : Word} {n : Nat} (hd : d.toNat + n ≤ env.heapEnd.toNat)
    (hb : env.stackLimit.toNat ≤ b.toNat) : ¬ DwordsOf d n b := by
  have := env.layout
  unfold DwordsOf InRange
  rw [toNat_alignToDword]
  omega

set_option linter.unusedTactic false in
set_option rv_sym.heap true in
/-- **`ring_weight` never aborts** where `r` and `r_prime` have one length and the heap holds `r`'s copy. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH needC needM needS needF : Nat} (hnA : 144 + needA ≤ need)
    (hnH : 144 + needH ≤ need) (hnC : 144 + needC ≤ need) (hnM : 144 + needM ≤ need) (hnS : 144 + needS ≤ need)
    (hnF : 144 + needF ≤ need)
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hhe : Aborts env p L.handleError.idx needH)
    (hcp : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needC) (hmu : Field.EMulT.specT env p L.mul.idx needM)
    (hsq : Field.ESquareT.specT env p L.square.idx needS)
    (haf : Aborts env p L.assertFailedUsizeUsize.idx needF) : specB env p i need := by
  rv_autoT hp stop [64] with [hL] using [hal, hhe, hcp, hmu, hsq, haf]

  -- the lengths' `assert_eq!`: refuted
  · exact hc rfl
  all_goals
    rw [hpre_9] at hpre_6
    have hhe' := hpre_14.heapEnd_le
    have hge := hpre_14.next_ge
    have hlay := env.layout
    have h16 : 16 * (regs .x13).toNat ≤ 0xc0000000 := by
      rcases hpre_6 with h | ⟨-, h⟩
      · omega
      · unfold InWin at h; omega
    have hshT : (regs .x13 <<< 4).toNat = 16 * (regs .x13).toNat := by
      rw [shl4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hC : Ctx env top regs m := ⟨by omega, hpre_13, hpre_14, hpre_5, by rw [hpre_9]; omega,
      by rw [hpre_9]; exact hpre_7, hpre_8⟩
  · -- `r` empty
    refine head env p i L hp hL hnM hnS hmu hsq hk hpre_3 hC _ _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try simp only [Tactic.rf]
    case refine_7 =>
      rcases Nat.eq_zero_or_pos (regs .x15).toNat with h0 | h0
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h0]; rfl)) hc
      · exact h0
    case refine_11 => exact .inl (by rw [hpre_9, hc_2]; rfl)
    all_goals try (rw [hpre_9]; done)
    all_goals rv_closeT
  all_goals
    have hn0 : (regs .x13).toNat ≠ 0 := by
      first
        | exact fun h => hc_2 (BitVec.eq_of_toNat_eq h)
        | exact fun h => hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨hlv, hwn⟩ := hpre_6.resolve_left hn0
    have hrl := hwn.lt
    unfold Env.Live at hlv
  · rw [hshT]; omega
  · have hf : (env.next m).toNat + rwBudget regs m ≤ env.heapEnd.toNat := hpre_10
    unfold rwBudget at hf
    rw [hpre_9] at hf
    unfold allocBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hshT]
    omega
  · rw [hshT]; omega
  · intro _ b h1 h2
    simp only [InRange, hshT] at h1 h2
    omega
  · have hn2 := hret2_14.2.1
    rw [hshT]
    refine .inr ⟨.inl ⟨by omega, by omega⟩, .inl (by omega), hwn.inWindow hpre_14, .inl (by unfold InWin at hwn; omega)⟩
  · -- `r` copied
    have e9 := congrArg BitVec.toNat hpre_9
    refine head env p i L hp hL hnM hnS hmu hsq hk hpre_3 hC _ _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try simp only [Tactic.rf]
    case refine_7 =>
      rcases Nat.eq_zero_or_pos (regs .x15).toNat with h0 | h0
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h0]; rfl)) hc
      · exact h0
    case refine_11 =>
      have := hret4_14.1
      have := hret2_18
      rw [hshT] at this
      exact .inr ⟨hret2_16, by rw [e9]; omega, hret2_17⟩
    all_goals try (rw [hpre_9]; done)
    all_goals clear hpre_9 hpre_10 hpre_11 hpre_12 e9
    all_goals try rv_closeT
    -- the saved registers' slots, through `memcpy`'s copy (into the block, below the heap's end)
    all_goals
      have htop := top.isLt
      have h18 := hret2_18
      have hn2 := hret2_14.2.1
      rw [hshT] at h18
      refine (keep4_1 _ ?_ ?_).trans ?_
      · apply Tactic.le_of_toNat
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      · simp only [CopyOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
        exact not_dwords (env := env) (by rw [hshT]; omega) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      · rv_closeT

variable {env : Env}

/-- `PreB` at the heap end `hE = NEXT + rwBudget`: `r` live, so below `NEXT`; the other two `Placed`. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m) (hle : (env.next m).toNat + rwBudget regs m = hE.toNat) :
    PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨-, hs, -, hn, ⟨⟨hr, hrp, hcs⟩, heq, hf, hprp, hpcs⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨?_, ?_, ?_⟩, heq, ?_, hprp, hpcs⟩
  · rcases hr with h0 | ⟨hl, hw⟩
    · exact .inl h0
    · exact .inr ⟨hl, Runtime.WinB.InWin.lower hw (.inl (by unfold Env.Live at hl; omega)) hn hge⟩
  · rcases hrp with h0 | ⟨hw, ha⟩
    · exact .inl h0
    rcases hprp with h0 | hp'
    · exact .inl h0
    · exact .inr ⟨Runtime.WinB.InWin.lower hw hp' hn hge, ha⟩
  · rcases hcs with h0 | ⟨hw, ha⟩
    · exact .inl h0
    rcases hpcs with h0 | hp'
    · exact .inl h0
    · exact .inr ⟨Runtime.WinB.InWin.lower hw hp' hn hge, ha⟩
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **`ring_weight`'s heap use**: `NEXT` at most `rwBudget` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + rwBudget regs m) :=
  HoldsT.within (Pre := PreB) (B := rwBudget) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Whir.RingWeightB

/-- info: 'Rv64mc.Proof.Whir.RingWeightB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.RingWeightB.total
