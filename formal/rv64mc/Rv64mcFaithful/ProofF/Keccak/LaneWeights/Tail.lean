/-
  Rv64mcFaithful.ProofF.Keccak.LaneWeights.Tail

  **The tail of `try_from_fn`**: from label 191 (`Ex`, the 25 weights built in the frame at `sp + 88`), `memcpy` of
  their 400 bytes to the slot, the saved registers restored and the return, whose state is `LaneWeightsC`'s post.

  ## Main results

  * `tail`
-/

import Rv64mcFaithful.ProofF.Keccak.LaneWeights.PartA
import Rv64mc.Proof.Runtime.GrownWords

namespace Rv64mc.ProofF.Keccak.LaneWeights

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Field LeanVM.Parameters
open Rv64mc.GenF.Core.Array.TryFromFnNeverShortCircuHc949fc7d (Link tmpl)

/-- **A doubleword copied**: at offset `o` of a copy of 400 bytes from `s` to `d`, both 8-aligned. -/
theorem copy_word {m1 M : MachineState} {d s : Word}
    (hc : ∀ k < 400, m1.getByte (d + BitVec.ofNat 64 k) = M.getByte (s + BitVec.ofNat 64 k))
    (hd : d.toNat % 8 = 0) (hs : s.toNat % 8 = 0) {o : Nat} (ho : o % 8 = 0) (ho' : o + 8 ≤ 400) {a b : Word}
    (ha : a.toNat = d.toNat + o)
    (hb : b.toNat = s.toNat + o) : m1.getMem a = M.getMem b := by
  refine Rv64mc.Proof.Runtime.GrownWords.getMem_eq_of_getByte (by omega) (by omega) fun t ht => ?_
  have e1 : a + BitVec.ofNat 64 t = d + BitVec.ofNat 64 (o + t) := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ha]
    rw [Nat.mod_eq_of_lt (a := t) (by omega), Nat.mod_eq_of_lt (a := o + t) (by omega)]; omega)
  have e2 : b + BitVec.ofNat 64 t = s + BitVec.ofNat 64 (o + t) := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hb]
    rw [Nat.mod_eq_of_lt (a := t) (by omega), Nat.mod_eq_of_lt (a := o + t) (by omega)]; omega)
  rw [e1, e2]; exact hc _ (by omega)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need needC needM : Nat} {top ret : Word}
  {m : MachineState} {regs : Reg → Word} {eqLane : List E} {beta : E} {Q : State rvIsa → Prop} {rest : List Frame}

set_option rv_sym.heap true in
/-- **The tail**: from label 191, the weights copied to the slot, and the return. -/
theorem tail (F : Fx env p i L need needC needM top m regs eqLane beta) (h2 : regs .x2 = top)
    (hk : ∀ r' m', HoldsTH.post env (LaneWeightsPost eqLane beta)
      (fun regs m a => StackW env (regs .x2) (LaneWeightsOut regs m) a) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {R : Reg → Word} {M : MachineState} (hE : Ex env m top ret regs eqLane beta R M) :
    At p i Q ret top rest 382 R M := by
  obtain ⟨hr2, hS⟩ := hE
  have hp := F.hp
  have hL := F.hL
  have hM := F.hM
  have hW := F.win
  have hstk := F.stk
  have hn := F.hnM
  have hcode := hS.2.2.2.2
  have hstat := hS.2.2.2.1
  have hst : env.stackLimit.toNat + 592 ≤ top.toNat := by omega
  have hkS := keep_of_slots hS.1 (top + 18446744073709551024#64)
  simp only [slots, List.foldl] at hkS
  unfold At
  rv_introT hr2
  have hsp : (top + 18446744073709551024#64).toNat = top.toNat - 592 := Heap.toNat_neg rfl (by omega)
  have hsrc : (top + 18446744073709551112#64).toNat = top.toNat - 504 := Heap.toNat_neg rfl (by omega)
  have hlay := env.layout
  have hok := env.alloc_ok
  unfold Rv64mc.Heap.AllocEnv.Ok at hok
  have hdst := F.dst
  have hal := F.al
  have hsr := F.sret
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  rv_symTH hp with [hL] using [hM]
  -- `memcpy`'s source, the frame's weights: readable
  · refine .inr ⟨?_, .inr ?_⟩
    · rw [inWindow_iff, BitVec.toNat_ofNat, hsrc]; simp only [show (400#64).toNat = 400 from rfl]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hsp, hsrc]; omega
  -- the saved registers are read back through `memcpy`'s frame by the executor
  · unfold AbiRegs; and_intros <;> rfl
  -- the frame: the stack below `top`, and the slot
  · intro a ha
    change ¬ StackW env (regs .x2) (LaneWeightsOut regs m) a at ha
    rw [h2] at ha
    rw [hret1_14 a fun hw => ha ?_]
    · exact hS.2.2.1 a fun hw => ha (by rcases hw with hw | hw; exact .inl hw; exact hw.elim)
    · rcases hw with ⟨h1, h3⟩ | ⟨h1, h3⟩
      · exact .inl ⟨h1, by rw [hsp] at h3; omega⟩
      · refine .inr ⟨by omega, by simpa using h3⟩
  -- the weights at the slot
  · have hsrc8 : (top + 18446744073709551112#64).toNat % 8 = 0 := by rw [hsrc]; omega
    have hdl : (regs .x10).toNat + 400 < 2 ^ 64 := by rcases hdst with h0 | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
    have hcp : ∀ k < 400, m1.getByte (regs .x10 + BitVec.ofNat 64 k) =
        M.getByte (top + 18446744073709551112#64 + BitVec.ofNat 64 k) := hret1_16
    refine ⟨by simp [Layouts.E.byteSize, Spec.Keccak.LaneWeights.laneWeights]; omega, fun k hk => ?_⟩
    simp only [List.length_map, Spec.Keccak.LaneWeights.laneWeights, List.length_range] at hk
    have hb : (top + 18446744073709551112#64 + BitVec.ofNat 64 (16 * k)).toNat = top.toNat - 504 + 16 * k := by
      rw [BitVec.toNat_add, hsrc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 16 * k) (by omega)]; omega
    have hb8 : (top + 18446744073709551112#64 + BitVec.ofNat 64 (16 * k) + 8#64).toNat =
        top.toNat - 504 + 16 * k + 8 := by
      rw [BitVec.toNat_add, hb]; simp; omega
    obtain ⟨v0, v1⟩ := hS.2.1 k hk _ hb
    have e : ∀ h, (List.map Model.limbs (Spec.Keccak.LaneWeights.laneWeights eqLane beta))[k]'h =
        Model.limbs ((Spec.Keccak.LaneWeights.laneWeights eqLane beta).getD k 0) := fun h => by
      simp [List.getD_eq_getElem?_getD, Spec.Keccak.LaneWeights.laneWeights, hk]
    have hbS : (top + 18446744073709551112#64 + BitVec.ofNat 64 (16 * k)).toNat =
        (top + 18446744073709551112#64).toNat + 16 * k := by rw [hb, hsrc]
    have hbS8 : (top + 18446744073709551112#64 + BitVec.ofNat 64 (16 * k) + 8#64).toNat =
        (top + 18446744073709551112#64).toNat + (16 * k + 8) := by rw [hb8, hsrc]; omega
    rw [e]
    simp only [EAt, Layouts.E.byteSize, Layouts.E.c0, Layouts.E.c1]
    constructor
    · rw [copy_word hcp hsr hsrc8 (o := 16 * k) (by omega) (by omega) ?_ hbS]
      · exact v0
      · rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (a := 16 * k) (by omega)]; simp; omega
    · rw [copy_word hcp hsr hsrc8 (o := 16 * k + 8) (by omega) (by omega) ?_ hbS8]
      · exact v1
      · rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (a := 16 * k) (by omega)]; simp; omega

end Rv64mc.ProofF.Keccak.LaneWeights
