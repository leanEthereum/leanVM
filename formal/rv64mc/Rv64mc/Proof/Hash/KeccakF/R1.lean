/-
  Rv64mc.Proof.Hash.KeccakF.R1

  `keccak_f`'s θ (instructions 116 to 399), from the round loop's head (`HeadF`): the lanes in their registers and
  slots (`Lanes`), θ computed and stored into the state, the round constant read from its copy (`RCAt`) into its
  slot, the array cleared by `memset`, to the `π` loop's head (`InnerF`). Each stored lane is read through the
  stores and `memset`'s frame (`rv_mem`, with `memset`'s frame as two keep hypotheses) and matched with
  `Round.thetaR_lane`'s.

  ## Main results

  * `r1_ok`
-/

import Rv64mc.Proof.Hash.KeccakF.Defs
import Rv64mc.Tactic.SymT

namespace Rv64mc.Proof.Hash.KeccakF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash.KeccakF Rv64mc.Proof.Hash.KeccakFT
open Rv64mc.Gen.Verifier.Hash.KeccakF

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC : Nat} {Q : State rvIsa → Prop}
  {ws : List Word} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}

/-- An address `x`, whose number `hA` gives, other than a store's: the numbers apart. -/
local macro "disj " hA:ident : tactic => `(tactic| (
  intro h; have := congrArg BitVec.toNat h; rw [$hA:ident] at this
  try simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  omega))

/-- `MemInv` through the stores of a part: into the state, or into the stack below the saved slots. -/
local macro "mem_close " F:term:max hM:term:max : tactic => `(tactic| (
  repeat (first
    | with_reducible refine MemInv.state0 $F ?_
    | with_reducible refine MemInv.stateAt $F ?_ (by decide)
    | with_reducible refine MemInv.stack ?_ ?_ ?_)
  · exact $hM
  all_goals (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))

-- one run through θ's 140 instructions and `memset`, then twenty-five lanes matched with the Model's
set_option maxHeartbeats 3000000 in
set_option rv_sym.heap true in
/-- θ, from `HeadF` to `InnerF`. -/
theorem r1_ok (C : CtxF env p i L needC Q ws ret top rest regs m) {k : Nat}
    (hin : ∀ r M, InnerF env L ret top regs m ws k 25 r M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 400, ret, top⟩ :: rest, r, M⟩)
    {r : Reg → Word} {M : MachineState} (hH : HeadF env ret top regs m ws k r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 116, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨⟨⟨h2, h8, hM⟩, h23, h13, hk0⟩, hl, hrc⟩ := hH
  have hp := C.hp; have hL := C.hL; have hset := C.hset; have F := C.F
  have hW := F.win; have hroom := F.room; have hal := F.sal; have hwin := F.swin
  have hoff := F.soff; unfold OffStack at hoff
  have hS := hM.2.1; have hcode := hM.2.2.1; have hsv := hM.2.2.2
  have hown := C.own
  have hna0 := hW.nextAddr_ge
  have hhe := hW.heapEnd_le
  simp only [stateBytes] at hown hwin hoff
  obtain ⟨l0, l4, l5, l7, l9, l10, l13, l14, l15, l17, l18, l19, l20, l23, l24, s1, s2, s3, s6, s8, s11, s12, s16,
    s21, s22⟩ := hl
  have hR := And.intro h2 (And.intro h8 (And.intro h23 (And.intro l0 (And.intro l4 (And.intro l5 (And.intro l7
    (And.intro l9 (And.intro l10 (And.intro l13 (And.intro l14 (And.intro l15 (And.intro l17 (And.intro l18
    (And.intro l19 (And.intro l20 (And.intro l23 l24))))))))))))))))
  rv_introT hR
  have hl := hW.top_le
  have h16 := F.al
  have hly := env.layout
  have hna := hW.nextAddr_ge
  have hsh : (r .x13 <<< 3).toNat = 8 * (r .x13).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rv_symT hp stop [400] with [hL] using [hset]
  · rw [inWindow_iff, BitVec.toNat_add, BitVec.toNat_add, hsh]; simp only [BitVec.toNat_ofNat]; omega
  · rw [BitVec.toNat_add, BitVec.toNat_add, hsh]; simp only [BitVec.toNat_ofNat]; omega
  obtain ⟨-, hn2, hkp⟩ := id hret1_14
  have hsp : (top + 0xfffffffffffffd70#64).toNat = top.toNat - 0x290 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hk1 := fun (a : Word) (h1 : (regs .x10).toNat ≤ a.toNat) (h2 : a.toNat < (regs .x10).toNat + 200) =>
    hkp a (by
      unfold Env.MayWrite CopyOut DwordsOf InRange
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, toNat_alignToDword]
      rintro (⟨h3, h4⟩ | ⟨h3, h4⟩ | h3 | h3)
      · rw [hsp] at h4; omega
      · revert h3; rv_mem; intro h3
        have := hM.1.1
        rcases hown.1 with h5 | h5 <;> omega
      · subst h3; omega
      · have : (top + 0xfffffffffffffed0#64).toNat = top.toNat - 0x130 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [this] at h3; simp only [BitVec.toNat_ofNat] at h3; omega)
  have hk2 := fun (a : Word) (h1 : top.toNat - 0x290 ≤ a.toNat) (h2 : a.toNat < top.toNat - 0x130) =>
    hkp a (by
      unfold Env.MayWrite CopyOut DwordsOf InRange
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, toNat_alignToDword]
      rintro (⟨h3, h4⟩ | ⟨h3, h4⟩ | h3 | h3)
      · rw [hsp] at h4; omega
      · omega
      · subst h3; omega
      · have : (top + 0xfffffffffffffed0#64).toNat = top.toNat - 0x130 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [this] at h3; simp only [BitVec.toNat_ofNat] at h3; omega)
  refine hin _ _ ⟨⟨⟨⟨?_, ?_, ?mem⟩, ?_, ?cnt, hk0⟩, ?_, ?e11, ?e12, ?e13, by decide, le_rfl⟩, ?rc, ?rcs,
    ?lanes, fun j hj => absurd hj (by omega)⟩
  case e11 => exact (BitVec.add_zero _).symm
  case e12 => exact (BitVec.add_zero _).symm
  case e13 => exact (BitVec.add_zero _).symm
  case lanes =>
    have hlen := length_stAt C.hws k
    intro j hj
    interval_cases j
    all_goals
      simp only [Nat.reduceMul, BitVec.add_zero]
      rv_mem
      simp only [s1, s2, s3, s6, s8, s11, s12, s16, s21, s22]
      rw [thetaR_lane hlen (by decide)]
      simp only [dR, cR, Nat.reduceAdd, Nat.reduceMod, rotl1]
      simp only [BitVec.xor_assoc, BitVec.xor_comm, xor_left_comm]
  case rc =>
    intro c hc
    have hA : (top + 0xfffffffffffffe10#64 + BitVec.ofNat 64 (8 * c)).toNat = top.toNat - 0x1f0 + 8 * c := by
      rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    rw [hk2 _ (by omega) (by omega)]
    have hn1 : ∀ d : Word, (d.toNat + 0x1f8 ≤ 2 ^ 64 ∨ 2 ^ 64 - 0x130 ≤ d.toNat) →
        top + d ≠ top + 0xfffffffffffffe10#64 + BitVec.ofNat 64 (8 * c) := by
      intro d hd h; have := congrArg BitVec.toNat h; rw [hA, BitVec.toNat_add] at this; omega
    have hn2 : ∀ d : Word, d.toNat + 8 ≤ 200 →
        regs .x10 + d ≠ top + 0xfffffffffffffe10#64 + BitVec.ofNat 64 (8 * c) := by
      intro d hd h; have := congrArg BitVec.toNat h; rw [hA, BitVec.toNat_add] at this; omega
    have hn3 : regs .x10 ≠ top + 0xfffffffffffffe10#64 + BitVec.ofNat 64 (8 * c) := by
      intro h; have := congrArg BitVec.toNat h; rw [hA] at this; omega
    rv_mem
    exact hrc c hc
  case rcs =>
    rv_mem
    have hx : r .x13 <<< 3 = BitVec.ofNat 64 (8 * (24 - k)) := by
      apply BitVec.eq_of_toNat_eq; rw [hsh, BitVec.toNat_ofNat]; omega
    have hA : (top + 0xfffffffffffffe10#64 + BitVec.ofNat 64 (8 * (24 - k))).toNat =
        top.toNat - 0x1f0 + 8 * (24 - k) := by
      rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    rw [hx]
    have hn1 : ∀ d : Word, (d.toNat + 0x1f8 ≤ 2 ^ 64 ∨ 2 ^ 64 - 0x130 ≤ d.toNat) →
        top + d ≠ top + 0xfffffffffffffe10#64 + BitVec.ofNat 64 (8 * (24 - k)) := by
      intro d hd h; have := congrArg BitVec.toNat h; rw [hA, BitVec.toNat_add] at this; omega
    have hn2 : ∀ d : Word, d.toNat + 8 ≤ 200 →
        regs .x10 + d ≠ top + 0xfffffffffffffe10#64 + BitVec.ofNat 64 (8 * (24 - k)) := by
      intro d hd h; have := congrArg BitVec.toNat h; rw [hA, BitVec.toNat_add] at this; omega
    have hn3 : regs .x10 ≠ top + 0xfffffffffffffe10#64 + BitVec.ofNat 64 (8 * (24 - k)) := by
      intro h; have := congrArg BitVec.toNat h; rw [hA] at this; omega
    rv_mem
    exact hrc (24 - k) (by omega)
  case mem =>
    refine MemInv.call F ?_ hret1_14 (sp_room hroom) (fun a ha => memset_out h16 hroom rfl rfl ha) hret1_15
      hret1_17
    mem_close F hM
  case cnt =>
    rw [cnt_memset h16 hroom hret1_14 rfl rfl]
    repeat (first | rw [cnt_state0 F] | rw [cnt_state F (by decide)] | rw [cnt_stack (by decide)])
    rw [MachineState.getMem_setMem_eq]
    exact h13
  all_goals rv_closeT

end Rv64mc.Proof.Hash.KeccakF
