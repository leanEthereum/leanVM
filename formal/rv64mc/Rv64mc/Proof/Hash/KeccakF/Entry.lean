/-
  Rv64mc.Proof.Hash.KeccakF.Entry

  **`keccak_f`'s functional total contract** (`entry_ok`): from `KeccakFT.KeccakPreT` and `Spec.Hash.KeccakF.Pre`
  (the 25 lanes `ws`, the state a caller's), it returns with `Model.keccakFRust ws` in the state, writing at most the
  state. The prologue and the call to `memcpy` as in `KeccakFT.total`; the round constants' copy from the bytes
  `memcpy` copied (`rcAt_of_copy`); the lanes loaded into the round loop's registers and slots (`HeadF` with 24
  rounds left), then `Loop.loop_ok`.

  ## Main results

  * `rcAt_of_copy`, `entry_ok`
-/

import Rv64mc.Proof.Hash.KeccakF.Loop
import Rv64mc.Tactic.SymT

namespace Rv64mc.Proof.Hash.KeccakF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash.KeccakF Rv64mc.Proof.Hash.KeccakFT
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Runtime.MemsetT (MemsetSafeT)
open Rv64mc.Gen.Verifier.Hash.KeccakF

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-- The round constants' table is `KECCAK_RC`. -/
theorem rc_words : ∀ c < 24, d_c192_f8e6964a_words.getD c 0 = Model.keccakRCRust.getD c 0 := by decide

/-- The round constants' copy, from the bytes `memcpy` copied out of an aligned table whose doublewords they are. -/
theorem rcAt_of_copy {top src : Word} {N m1 : MachineState} (ht : (top + 0xfffffffffffffe10#64).toNat % 8 = 0)
    (htn : (top + 0xfffffffffffffe10#64).toNat + 192 < 2 ^ 64) (hs : src.toNat % 8 = 0)
    (hsn : src.toNat + 192 < 2 ^ 64)
    (hcopy : ∀ k < 192, m1.getByte (top + 0xfffffffffffffe10#64 + BitVec.ofNat 64 k) =
      N.getByte (src + BitVec.ofNat 64 k))
    (hw : ∀ c < 24, N.getMem (src + BitVec.ofNat 64 (8 * c)) = Model.keccakRCRust.getD c 0) : RCAt top m1 := by
  intro c hc
  apply eq_of_forall_extractByte
  intro t htt
  have a1 : (top + 0xfffffffffffffe10#64 + BitVec.ofNat 64 (8 * c)).toNat % 8 = 0 := by
    rw [toNat_add_lt (by omega)]; omega
  have a2 : (src + BitVec.ofNat 64 (8 * c)).toNat % 8 = 0 := by rw [toNat_add_lt (by omega)]; omega
  rw [← getByte_aligned a1 htt, BitVec.add_assoc (top + _), ← BitVec.ofNat_add, hcopy _ (by omega),
    BitVec.ofNat_add, ← BitVec.add_assoc, getByte_aligned a2 htt, hw c hc]

/-- `MemInv` through the stores of a part: into the state, or into the stack below the saved slots. -/
local macro "mem_close " F:term:max hM:term:max : tactic => `(tactic| (
  repeat (first
    | with_reducible refine MemInv.state0 $F ?_
    | with_reducible refine MemInv.stateAt $F ?_ (by decide)
    | with_reducible refine MemInv.stack ?_ ?_ ?_)
  · exact $hM
  all_goals (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))

-- `rv_autoT` to `memcpy`'s return, then one run of 37 instructions to the round loop's head
set_option maxHeartbeats 800000 in
set_option rv_sym.heap true in
/-- **`keccak_f` keeps its functional total contract**, with its `0x290`-byte frame and `memcpy`'s and `memset`'s
    stack. -/
theorem entry_ok (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hdata : DataRef.InData env (tables L)) {needC : Nat}
    (hcpy : MemcpySpecT env p L.memcpy.idx needC) (hset : MemsetSafeT env p L.memset.idx needC) (ws : List Word) :
    HoldsT env p i (0x290 + needC) (fun regs m => KeccakPreT env regs m ∧ Pre env ws regs m) (Post ws) Out := by
  rv_autoT hp stop [42] with [hL] using [hcpy, hset]
  all_goals
    obtain ⟨⟨rc1, rc2, rc3⟩, -, -⟩ := tables_ok hdata hpre_14 hpre_4
    have := env.layout
    have := hpre_14.top_le
    have := hpre_14.nextAddr_ge
    rw [inWindow_iff] at rc2
  · simp only [BitVec.toNat_ofNat]; omega
  all_goals
    have e1 : (top + 0xfffffffffffffe10#64).toNat = top.toNat - 0x1f0 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e2 : (top + 0xfffffffffffffd70#64).toNat = top.toNat - 0x290 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e3 : (192#64).toNat = 192 := rfl
  · intro _ b h1 h2; unfold InRange at h1 h2; rw [e1, e3] at h1; rw [e3] at h2; omega
  · refine Or.inr ⟨Or.inr ⟨?_, ?_⟩, Or.inr ?_, ?_, Or.inl ?_⟩ <;> (try rw [inWindow_iff]) <;> (try rw [e3]) <;>
      (try rw [e1]) <;> (try rw [e2]) <;> omega
  have F : Fx env L needC top regs m := ⟨hpre_14, by omega, hpre_13, hpre_6, hpre_7, by rw [← hpre_2]; exact hpre_8,
    hpre_4, hpre_5, hdata⟩
  have C : CtxF env p i L needC Q ws ret top rest regs m :=
    ⟨hp, hL, hset, F, hpre_9, ⟨by rw [← hpre_2]; exact hpre_11, hpre_12⟩, hk⟩
  have hM : MemInv env ret top regs m m1 := MemInv.call F (MemInv.prologue F) hret1_14 (sp_room F.room)
    (fun a ha => memcpy_out hpre_13 F.room rfl rfl ha) hret1_15 hret1_19
  have hwrc : DataRef.Words env L.d_c192_f8e6964a d_c192_f8e6964a_words := hdata.words (List.mem_cons_self ..)
  have hrc1 : RCAt top m1 := by
    refine rcAt_of_copy (by rw [e1]; omega) (by rw [e1]; omega) rc1 (by omega) (fun k hk => hret1_17 k hk)
      fun c hc => ?_
    rw [← rc_words c hc, List.getD_eq_getElem _ _ (by simp [d_c192_f8e6964a_words]; omega),
      ← hwrc.get hpre_4 c (by simp [d_c192_f8e6964a_words]; omega)]
    generalize L.d_c192_f8e6964a.hi + L.d_c192_f8e6964a.lo = src at *
    have hn : ∀ d : Word, 2 ^ 64 - 0x68 ≤ d.toNat → src + BitVec.ofNat 64 (8 * c) ≠ top + d := by
      intro d hd h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
    rv_mem
    rfl
  obtain ⟨-, hn2, hkp⟩ := id hret1_14
  have hown := C.own
  have hwin := hpre_7
  have hoff := hpre_8
  simp only [stateBytes] at hown hwin hoff
  rw [hpre_2] at hoff
  have hhe := hpre_14.heapEnd_le
  have hsp : (top + 0xfffffffffffffd70#64).toNat = top.toNat - 0x290 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hk1 := fun (a : Word) (h1 : (regs .x10).toNat ≤ a.toNat) (h2 : a.toNat < (regs .x10).toNat + 200) =>
    hkp a (by
      unfold Env.MayWrite CopyOut DwordsOf InRange
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, toNat_alignToDword]
      rintro (⟨h3, h4⟩ | ⟨h3, h4⟩ | h3 | h3)
      · rw [hsp] at h4; omega
      · revert h3; rv_mem; intro h3
        rcases hown.1 with h5 | h5 <;> omega
      · subst h3; omega
      · rw [e1] at h3; simp only [BitVec.toNat_ofNat] at h3; omega)
  have hw : ∀ j < 25, m.getMem (regs .x10 + BitVec.ofNat 64 (8 * j)) = ws.getD j 0 := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hpre_10.2 j (by omega)
  have w0 : m.getMem (regs .x10) = ws.getD 0 0 := by
    have := hw 0 (by decide); simpa using this
  have w1 : m.getMem (regs .x10 + 8#64) = ws.getD 1 0 := by
    have := hw 1 (by decide); simpa using this
  have w2 : m.getMem (regs .x10 + 16#64) = ws.getD 2 0 := by
    have := hw 2 (by decide); simpa using this
  have w3 : m.getMem (regs .x10 + 24#64) = ws.getD 3 0 := by
    have := hw 3 (by decide); simpa using this
  have w4 : m.getMem (regs .x10 + 32#64) = ws.getD 4 0 := by
    have := hw 4 (by decide); simpa using this
  have w5 : m.getMem (regs .x10 + 40#64) = ws.getD 5 0 := by
    have := hw 5 (by decide); simpa using this
  have w6 : m.getMem (regs .x10 + 48#64) = ws.getD 6 0 := by
    have := hw 6 (by decide); simpa using this
  have w7 : m.getMem (regs .x10 + 56#64) = ws.getD 7 0 := by
    have := hw 7 (by decide); simpa using this
  have w8 : m.getMem (regs .x10 + 64#64) = ws.getD 8 0 := by
    have := hw 8 (by decide); simpa using this
  have w9 : m.getMem (regs .x10 + 72#64) = ws.getD 9 0 := by
    have := hw 9 (by decide); simpa using this
  have w10 : m.getMem (regs .x10 + 80#64) = ws.getD 10 0 := by
    have := hw 10 (by decide); simpa using this
  have w11 : m.getMem (regs .x10 + 88#64) = ws.getD 11 0 := by
    have := hw 11 (by decide); simpa using this
  have w12 : m.getMem (regs .x10 + 96#64) = ws.getD 12 0 := by
    have := hw 12 (by decide); simpa using this
  have w13 : m.getMem (regs .x10 + 104#64) = ws.getD 13 0 := by
    have := hw 13 (by decide); simpa using this
  have w14 : m.getMem (regs .x10 + 112#64) = ws.getD 14 0 := by
    have := hw 14 (by decide); simpa using this
  have w15 : m.getMem (regs .x10 + 120#64) = ws.getD 15 0 := by
    have := hw 15 (by decide); simpa using this
  have w16 : m.getMem (regs .x10 + 128#64) = ws.getD 16 0 := by
    have := hw 16 (by decide); simpa using this
  have w17 : m.getMem (regs .x10 + 136#64) = ws.getD 17 0 := by
    have := hw 17 (by decide); simpa using this
  have w18 : m.getMem (regs .x10 + 144#64) = ws.getD 18 0 := by
    have := hw 18 (by decide); simpa using this
  have w19 : m.getMem (regs .x10 + 152#64) = ws.getD 19 0 := by
    have := hw 19 (by decide); simpa using this
  have w20 : m.getMem (regs .x10 + 160#64) = ws.getD 20 0 := by
    have := hw 20 (by decide); simpa using this
  have w21 : m.getMem (regs .x10 + 168#64) = ws.getD 21 0 := by
    have := hw 21 (by decide); simpa using this
  have w22 : m.getMem (regs .x10 + 176#64) = ws.getD 22 0 := by
    have := hw 22 (by decide); simpa using this
  have w23 : m.getMem (regs .x10 + 184#64) = ws.getD 23 0 := by
    have := hw 23 (by decide); simpa using this
  have w24 : m.getMem (regs .x10 + 192#64) = ws.getD 24 0 := by
    have := hw 24 (by decide); simpa using this
  clear hw
  rv_symT hp stop [116]
  refine loop_ok C 24 _ _ ⟨⟨⟨?_, ?_, ?mem⟩, ?_, ?cnt, by decide⟩, ?lanes, ?rc⟩ le_rfl
  case mem => mem_close F hM
  case cnt => rfl
  case lanes =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (rv_mem; simp only [stAt_24, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16,
      w17, w18, w19, w20, w21, w22, w23, w24])
  case rc =>
    intro c hc
    have hA : (top + 0xfffffffffffffe10#64 + BitVec.ofNat 64 (8 * c)).toNat = top.toNat - 0x1f0 + 8 * c := by
      rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have hn1 : ∀ d : Word, (d.toNat + 0x1f8 ≤ 2 ^ 64 ∨ 2 ^ 64 - 0x130 ≤ d.toNat) →
        top + d ≠ top + 0xfffffffffffffe10#64 + BitVec.ofNat 64 (8 * c) := by
      intro d hd h; have := congrArg BitVec.toNat h; rw [hA, BitVec.toNat_add] at this; omega
    rv_mem
    exact hrc1 c hc
  all_goals rv_closeT

end Rv64mc.Proof.Hash.KeccakF
