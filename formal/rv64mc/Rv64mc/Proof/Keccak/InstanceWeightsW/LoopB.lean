/-
  Rv64mc.Proof.Keccak.InstanceWeightsW.LoopB

  `instance_weights`' weights loop with the values: `InstanceWeightsT.loopB`'s run, its invariant `BInv` carrying
  `powers` (`PowW s 23`) and the weights stored so far (`WtW`); each pass reads entry `16 - j` of `RMFE_EMBED`
  (`embed_word32`), builds the iterator over its bits, whose sum `ESumEmbedBitsW.SumFnT` gives as `ESumBits`'s, and
  stores it as weight `16 - j` (`weight_eq`, `WtW.step`).

  ## Main definitions

  * `CallPre` (the sum's value precondition, sealed for the executor)

  ## Main results

  * `sum_sealed`, `tbl_word`, `ext_rep1`, `call_pre`, `loopBW`
-/

import Rv64mc.Proof.Keccak.InstanceWeightsW.Mid
import Rv64mc.Proof.Field.ESumEmbedBitsW

namespace Rv64mc.Proof.Keccak.InstanceWeightsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Keccak.InstanceWeightsT
open Rv64mc.Gen.Verifier.Keccak.InstanceWeights (Link tmpl d_c64_a72ced70_words)

/-- The sum's value precondition, sealed for the executor. -/
@[irreducible] def CallPre (e : BitVec 32) (xs : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  Spec.Field.ESumBits.Pre e xs 0 24 regs m

/-- The sum's functional contract over `[0, 24)` with `CallPre`. -/
theorem sum_sealed {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : Field.ESumEmbedBitsW.SumFnT env p i need) (e : BitVec 32) (xs : List E) :
    HoldsT env p i need (fun regs m => Field.ESumEmbedBitsT.SumPreT env regs m ∧ CallPre e xs regs m)
      (Spec.Field.ESumBits.Post e xs 0 24) (Stop := AbortStop) := by
  unfold CallPre; exact h e xs 0 24

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- Two words `top + c` apart, as numbers. -/
local macro "tne" : tactic =>
  `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega))

/-- **Entry `k` of `RMFE_EMBED`** at `x = D + 4 k`, wherever the static data hold. -/
theorem tbl_word {env : Env} {top : Word} {m M : MachineState} (hW : Windows env top m) (hs : env.Static M)
    {d : DataRef} (hd : DataRef.InData env [(d, d_c64_a72ced70_words)]) {x : Word} {k : Nat} (hk : k < 16)
    (hx : x.toNat = (d.hi + d.lo).toNat + 4 * k) : M.getWord32 x = Model.rmfeEmbedRust.getD k 0 := by
  have hl : d_c64_a72ced70_words.length = 8 := rfl
  have h0 := hW.data_ok _ (hd _ (List.mem_singleton_self _) 0 (by rw [hl]; omega))
  simp only [Nat.mul_zero, BitVec.add_zero] at h0
  have hw := (hd.words (List.mem_singleton_self _))
  exact embed_word32 h0.2 (fun k hk => by rw [hw.get hs k (by rw [hl]; exact hk), List.getD_eq_getElem _ 0]) hk hx

/-- The high `u32` of a doubleword after it is replaced. -/
theorem ext_rep1 (w : Word) (v : BitVec 32) : extractWord32 (replaceWord32 w 1 v) 1 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [extractWord32, replaceWord32, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, BitVec.getLsbD_setWidth]
  simp [hj, show j < 64 by omega, show 32 + j < 64 by omega]
  rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  simp [hj]

/-- **The sum's precondition** at the call: the iterator at `top - 104` over `e` (stored at `top - 108`), `[0, 24)`
    and `powers` at `top - 520`. -/
theorem call_pre (s : E) (e : BitVec 32) {top : Word} {M : MachineState} (hlim : 528 ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hP : PowW s 23 top M) {v : BitVec 32} (hv : v = e) {r : Reg → Word}
    (hr : r .x10 = top + 18446744073709551512#64) :
    CallPre e (pw s 23) r (((((M.setMem (top + 18446744073709551504#64) (replaceWord32
      (M.getMem (top + 18446744073709551504#64)) (byteOffset (top + 18446744073709551508#64) / 4) v)).setMem
      (top + 18446744073709551512#64) (top + 18446744073709551508#64)).setMem (top + 18446744073709551520#64)
      0#64).setMem (top + 18446744073709551528#64) 24#64).setMem (top + 18446744073709551536#64)
      (top + 18446744073709551096#64)) := by
  have ht := top.isLt
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b h => Tactic.ne_of_toNat h
  have hb : byteOffset (top + 18446744073709551508#64) / 4 = 1 := by
    unfold byteOffset
    rw [BitVec.toNat_and, show (7#64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega
  have ha : alignToDword (top + 18446744073709551508#64) = top + 18446744073709551504#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_alignToDword, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  unfold CallPre Spec.Field.ESumBits.Pre
  rw [hr, show top + 18446744073709551512#64 + 8#64 = top + 18446744073709551520#64 by rw [BitVec.add_assoc]; rfl,
    show top + 18446744073709551512#64 + 16#64 = top + 18446744073709551528#64 by rw [BitVec.add_assoc]; rfl,
    show top + 18446744073709551512#64 + 24#64 = top + 18446744073709551536#64 by rw [BitVec.add_assoc]; rfl]
  refine ⟨by tn, ?_, ?_, ?_, Nat.zero_le _, Nat.le_refl _, pw_length s 23, ?_⟩
  · rw [MachineState.getMem_setMem_ne (ne _ _ (by tne)), MachineState.getMem_setMem_ne (ne _ _ (by tne)),
      MachineState.getMem_setMem_ne (ne _ _ (by tne)), MachineState.getMem_setMem_eq, MachineState.getWord32, ha, hb,
      MachineState.getMem_setMem_ne (ne _ _ (by tne)), MachineState.getMem_setMem_ne (ne _ _ (by tne)),
      MachineState.getMem_setMem_ne (ne _ _ (by tne)), MachineState.getMem_setMem_ne (ne _ _ (by tne)),
      MachineState.getMem_setMem_eq, ← hv]
    exact ext_rep1 _ v
  · rw [MachineState.getMem_setMem_ne (ne _ _ (by tne)), MachineState.getMem_setMem_ne (ne _ _ (by tne)),
      MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (ne _ _ (by tne)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_eq]
    refine PowW.elist (hP.keep (fun a h1 h2 => ?_) (by omega)) (by tn) (by omega)
    rw [MachineState.getMem_setMem_ne (ne _ _ (by tn)), MachineState.getMem_setMem_ne (ne _ _ (by tn)),
      MachineState.getMem_setMem_ne (ne _ _ (by tn)), MachineState.getMem_setMem_ne (ne _ _ (by tn)),
      MachineState.getMem_setMem_ne (ne _ _ (by tn))]

set_option rv_sym.heap true in
/-- **The weights' loop with the values.** -/
theorem loopBW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hd : DataRef.InData env [(L.d_c64_a72ced70, d_c64_a72ced70_words)])
    {need needS : Nat} (hnS : 528 + needS ≤ need)
    (hsum : Field.ESumEmbedBitsW.SumFnT env p L.sumMapFilterRangeUsizeInHbf23f0ea.idx needS) (s : E)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m) {q : Word}
    (hfin : ∀ R M, FInv env ret top regs m q R M ∧ PowW s 23 top M ∧ WtW s q 16 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 224, ret, top⟩ :: rest, R, M⟩) :
    ∀ j R M, BInvW env s ret top regs m (L.d_c64_a72ced70.hi + L.d_c64_a72ced70.lo) q j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 196, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (BInvW env s ret top regs m (L.d_c64_a72ced70.hi + L.d_c64_a72ced70.lo) q)
    fun j R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨-, -, -, -, -, h19, h20, h21, -, -, hj1, hj16, h480, h488, hB, hM⟩, hP, hWt⟩ := id hI
  have hlim : env.stackLimit.toNat + 528 ≤ top.toNat := by omega
  have ht := tbl_win hW hd (x := R .x19) (k := 16 - j) (by omega) (by omega)
  rv_introT hI
  rv_symT hp stop [196, 224] with [hL, hlim] using [sum_sealed hsum (Model.rmfeEmbedRust.getD (16 - j) 0) (pw s 23)]
  · exact ht.1
  all_goals
    simp only [w32 hal] at *
    obtain ⟨hMX, nX, -⟩ := iter_ok hlim hM (replaceWord32 (M.getMem (top + 18446744073709551504#64))
      (byteOffset (top + 18446744073709551508#64) / 4) (BitVec.truncate 32 ((UnOp.sext Width.b4).eval
        (BitVec.zeroExtend 64 (M.getWord32 (R .x19)))))) (top + 18446744073709551508#64) 0#64 24#64
      (top + 18446744073709551096#64)
  · exact hMX.2.2.1
  · rw [Tactic.next_setMem (Tactic.next_ne_of_stack (by tn))]; exact hM.1.2.1
  · refine call_pre s _ (by omega) hal hP ?_ rfl
    rw [show BitVec.truncate 32 ((UnOp.sext Width.b4).eval (BitVec.zeroExtend 64 (M.getWord32 (R .x19)))) =
      M.getWord32 (R .x19) from Field.ESumEmbedBitsW.sext_w _]
    exact tbl_word hW hM.2.2.1 hd (by omega) (by omega)
  · rw [nX]; exact hM.next_le
  all_goals
    obtain ⟨hM1, hn1, rd1⟩ := call_ok hlim hMX hret1_14 keep1_1 hret1_18 hret1_15
    rw [nX] at hn1
    have hhe := hW.heapEnd_le
    have hnM := hM.1.2.1
    obtain ⟨b1, b2, b3, b4⟩ := id hB
    have e8 : (R .x20 + 18446744073709551608#64).toNat = (R .x20).toNat - 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨hM2, hB2, rd2⟩ := heap_ok (a := R .x20 + 18446744073709551608#64) hlim hM1
      (⟨b1, b2, by omega, b4⟩ : Buf env m q m1) (by omega) (by omega) (r1 .x10)
    obtain ⟨hM3, hB3, rd3⟩ := heap_ok (a := R .x20) hlim hM2 hB2 (by omega) (by omega) (r1 .x11)
    have rX : ∀ a : Word, a.toNat < top.toNat - 112 → (((((M.setMem (top + 18446744073709551504#64) (replaceWord32
        (M.getMem (top + 18446744073709551504#64)) (byteOffset (top + 18446744073709551508#64) / 4)
        (BitVec.truncate 32 ((UnOp.sext Width.b4).eval (BitVec.zeroExtend 64 (M.getWord32 (R .x19))))))).setMem
        (top + 18446744073709551512#64) (top + 18446744073709551508#64)).setMem (top + 18446744073709551520#64)
        0#64).setMem (top + 18446744073709551528#64) 24#64).setMem (top + 18446744073709551536#64)
        (top + 18446744073709551096#64)).getMem a = M.getMem a := fun a ha => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
    have hPm : PowW s 23 top ((m1.setMem (R .x20 + 18446744073709551608#64) (r1 .x10)).setMem (R .x20) (r1 .x11)) :=
      hP.keep (fun a h1 h2 => by
        rw [rd3 a (by omega), rd2 a (by omega), rd1 a ((Nat.sub_le_sub_left (by decide) _).trans h1), rX a (by omega)])
        (by omega)
    have hWm : WtW s q (16 - j) m1 := hWt.keep fun a h1 h2 => by
      rw [keep1_2 a (.inl (by rw [nX]; omega)), rX a (by omega)]
    have hWm' := hWm.step (x := R .x20 + 18446744073709551608#64) (y := R .x20) (v1 := r1 .x10) (v2 := r1 .x11)
      (by omega) (by omega) (by rw [hret1_16, weight_eq s (by omega)]) (by rw [hret1_17, weight_eq s (by omega)])
    have r : ∀ a : Word, top.toNat - 528 ≤ a.toNat → a.toNat < top.toNat - 112 →
        ((m1.setMem (R .x20 + 18446744073709551608#64) (r1 .x10)).setMem (R .x20) (r1 .x11)).getMem a =
          M.getMem a := fun a h1 h2 => by
      rw [rd3 a (by omega), rd2 a (by omega), rd1 a h1, rX a h2]
    have g480 := r (top + 18446744073709551480#64) (by tn) (by tn)
    have g488 := r (top + 18446744073709551488#64) (by tn) (by tn)
    rw [h480] at g480
    rw [h488] at g488
    rw [← hret1_16, ← hret1_17]
  -- back to the head
  · have hw := inWindow_iff.1 ht.1
    have hj2 : 2 ≤ j := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by omega)]; omega))
    refine ih (j - 1) _ _ (by omega) ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_, ?_, ?_, rfl, rfl,
      Nat.le_sub_of_add_le hj2, (Nat.sub_le j 1).trans hj16, g480, g488, hB3, hM3⟩, hPm,
      by rw [show 16 - (j - 1) = 16 - j + 1 by omega]; exact hWm'⟩
    all_goals simp only [Tactic.rf]
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · exact h21
  -- the weights done
  · have hj : j = 1 := by
      have := congrArg BitVec.toNat hc
      rw [toNat_add_ofNat (by omega)] at this
      omega
    subst hj
    rw [show 16 - 1 + 1 = 16 from rfl] at hWm'
    exact hfin _ _ ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, g480, g488, hB3, hM3⟩, hPm, hWm'⟩

end Rv64mc.Proof.Keccak.InstanceWeightsW
