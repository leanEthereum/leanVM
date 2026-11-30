/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.MidPk

  `verify_keccak`'s functional proof, labels 162 to 191 (`VerifyKeccakT.pk_ok` with values): the segment's
  `eq_kernel` into `sp + 0x560` through `EqKernelW.FnT` (`ekM`), the segment from `sp + 0x50` (its pointer and length
  at `sp + 0x30`, `sp + 0x28`), then the depth's dispatch to `segments - 1` (`disp`: the code's comparisons are
  `Model.segments_table`'s at `depth ≤ 12`), to `D191W`.

  ## Main results

  * `disp`, `pkW`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.MidBase

namespace Rv64mc.Proof.Keccak.VerifyKeccakW.Mid

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW)
open Rv64mc.Proof.Keccak.VerifyKeccakW (weightsOf segmentsT segments_table)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- A register of the call's register file. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

/-- A comparison of words with a literal, as numbers. -/
local macro "bvn" h:ident : tactic => `(tactic| (try (first
  | rw [BitVec.lt_def, BitVec.toNat_ofNat] at $h:ident
  | rw [BitVec.le_def, BitVec.toNat_ofNat] at $h:ident
  | rw [BitVec.toNat_eq, BitVec.toNat_ofNat] at $h:ident)))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **`segments - 1` by the code's comparisons** at a depth of at most `12`. -/
theorem disp {d : Nat} (hd : d ≤ 12) :
    segmentsT.getD d 0 - 1 = if 8 < d then 1 else if 6 < d then 2 else if 4 < d then 3 else if d = 4 then 5 else
      if 2 < d then 7 else if d = 2 then 11 else 23 := by
  interval_cases d <;> rfl

set_option rv_sym.heap true in
/-- **The segment's `eq_kernel` and the dispatch with values** (labels 162 to 191): to `panic_bounds_check`
    (`depth ≥ 25`) or `D191W`. -/
theorem pkW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needK needP : Nat} (hnK : 2544 + needK ≤ need) (hnP : 2544 + needP ≤ need)
    (hek : Multilinear.EqKernelW.FnT env p L.eqKernel.idx needK)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat) (hd12 : (regs .x13).toNat ≤ 12)
    (h191 : ∀ R M, D191W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 382, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, W162W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 324, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h19, h20, h4, hP, h22, h23, hV⟩, h21, h560, M0, segment, lanePt, tk, ⟨hVL, hB0, hA⟩, hWt, hWl⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 := ⟨h2, h19, h20⟩
  have hnM := hP.1.1.1.2.1
  have hc0 := hP.1.1.2.1
  have hn0 := hP.1.1.1.1
  have hs00 := hP.1.1.2.2.1
  have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hsl : (top + 18446744073709550448#64).toNat = top.toNat - 1168 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  -- `eq_kernel`'s point: the segment, from its header at `sp + 0x50`
  have hEk : ∀ r : Reg → Word, r .x2 = top + 18446744073709549072#64 → r .x10 = top + 18446744073709550448#64 →
      r .x11 = M.getMem (top + 18446744073709549120#64) → r .x12 = M.getMem (top + 18446744073709549112#64) →
      VerifyLayerW.EkS env segment r M := fun r r2 r10 r11 r12 => by
    obtain ⟨sp, sc, hva, hlv⟩ := (vl_keep hVL hB0 hlim hT hA).2.2.2.1
    have hpt := hva.ptr_eq
    have hln := hva.len_eq
    rw [Runtime.VecHdrT.vecPtr_eq] at hpt
    rw [Runtime.VecHdrT.vecLen_eq] at hln
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpt hln
    obtain ⟨hw, ho, -, -⟩ := frs hC.tO hP.1 hlim hW.top_le (a := top + 18446744073709550448#64) (n := 24)
      (by omega) (by omega)
    rw [VerifyLayerW.ekS]
    refine ⟨⟨by rw [r2, r10]; exact ho, ⟨?_, ?_⟩, ?_⟩, by rw [r2, r10, hsp, hsl]; omega,
      by rw [r10, hsl]; simp only [Layouts.Vec.byteSize]; omega⟩
    · rw [r12, hP.2.2.2.2.2.1, hln]
    · rw [r11, hP.2.2.2.2.1, hpt]; exact hva.elems
    · rw [r11, hP.2.2.2.2.1, hpt]; simpa using hlv
  have hX := PLift.up (And.intro hP (And.intro h22 (And.intro h23 (And.intro hV (And.intro hVL (And.intro hB0
    (And.intro hA (And.intro hWt (And.intro hWl h560)))))))))
  clear hP h2 h19 h20 h22 h23 hV hVL hB0 hA hWt hWl h560
  have hek' := ekM (ret := ret) (regs := regs) (m := m) hek hC.tO hlim hW.top_le h16 (s := 18446744073709550448#64)
    (by decide) (by decide) (by decide) segment
  rv_introT hR
  rv_symT hp stop [382] with [hL, hlim] using [hek', hpb]
  · unfold EkPre
    obtain ⟨hP, -, -, -⟩ := hX.down
    refine ⟨rfl, rfl, ?_, hP.1⟩
    have hs := VerifyLayerT.vec_slice hP.2.2.2.1 hnM
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs
    show Multilinear.EqKernelT.SliceT env (M.getMem (top + 18446744073709549120#64))
      (M.getMem (top + 18446744073709549112#64)).toNat
    rw [hP.2.2.2.2.1, hP.2.2.2.2.2.1]
    rcases hs with h0 | ⟨-, hw, ha⟩
    · exact .inl h0
    · exact .inr ⟨hw, ha⟩
  · exact hEk _ (by rg) (by rg) (by rg) (by rg)
  all_goals
    obtain ⟨hP, h22, h23, hV, hVL, hB0, hA, hWt, hWl, h560⟩ := hX.down
    unfold VPost at hret1_16
    obtain ⟨b1, f1, v1⟩ := hret1_16
    have hn1 := hret1_14.1
    have rk : ∀ c : Word, 18446744073709549072 ≤ c.toNat → c.toNat + 8 ≤ 18446744073709550448 →
        MachineState.getMem m1 (top + c) = M.getMem (top + c) := fun c h1 h2 =>
      fk_rd f1 hlim (by decide) h1 (.inl (by simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega))
    have hlay := env.layout
    have hso : ∀ a : Word, top.toNat - 1168 ≤ a.toNat ∧ a.toNat < top.toNat - 1144 →
        (env.next M).toNat ≤ a.toNat ∧ ¬ (a.toNat < (env.next M0).toNat ∨
          (top.toNat - 2464 ≤ a.toNat ∧ a.toNat < top.toNat - 2392) ∨ top.toNat ≤ a.toNat) := fun a ha => by
      have := hA.1
      omega
    have hA1 : Agree env top M0 m1 := hA.trans hn1 fun b hb => keep1_2 b (by rw [hsp]; have := hA.1; omega)
      fun hs => by
        simp only [Spec.Whir.SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hsl,
          Layouts.Vec.byteSize] at hs
        exact (hso b (by omega)).2 hb
    have hW1 := wl_frame hWt hWl (by simp [weightsOf_length]) hret1_14 hnM fun a hs => by
      simp only [Spec.Whir.SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hsl,
        Layouts.Vec.byteSize] at hs
      exact (hso a (by omega)).1
    rw [VerifyLayerW.ekQ] at hret1_17
    obtain ⟨kp, kc, hkv, hkf⟩ := hret1_17
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hkv
    have hsg : segment.length < 64 := by
      have h24 : ∀ d < 25, VerifyKeccakW.segBitsT.getD d 0 ≤ 5 := by decide
      rw [hVL.2.1, VerifyKeccakW.segBits_table _ _ (by omega)]
      have := h24 _ (by omega : (regs .x13).toNat < 25)
      omega
    have hkl : 0 < (Model.eqKernelRust segment).length := by
      rw [VerifyLayerW.eqk_length _ hsg]; exact Nat.two_pow_pos _
    refine h191 _ _ ⟨⟨rfl, rfl, rfl, hP.2.1.2.1, h4, by simp [Tactic.rf], hP.2.2.1, wmem_keep hP b1 hn1 rk,
      by rw [rk _ (by decide) (by decide)]; exact h22, by rw [rk _ (by decide) (by decide)]; exact h23, ?_, v1⟩,
      ?_, by simp only [Tactic.rf]; exact h560, by simp only [Tactic.rf]; exact h21, M0, segment, lanePt, tk,
      ⟨hVL, hB0, hA1⟩, (by rw [rk _ (by decide) (by decide)]; exact hW1.1),
      (by rw [rk _ (by decide) (by decide)]; exact hW1.2), kp, kc, hkv, ?_⟩
    · rw [rk _ (by decide) (by decide)]
      exact hV.mono hn1
    · simp only [Tactic.rf]
      rw [show (shOf regs).segments = segmentsT.getD (regs .x13).toNat 0 from segments_table _ _ (by omega),
        disp hd12]
      bvn hc; bvn hc_1; bvn hc_2; bvn hc_3; bvn hc_4; bvn hc_5; bvn hc_6; bvn hc_7
      split_ifs <;> first | rfl | (exfalso; omega)
    · unfold Env.Live
      have := hkv.len_le
      simp only [List.length_map] at this ⊢
      rcases hkf with h0 | hf
      · omega
      · unfold Env.Fresh at hf; simp only [Layouts.E.byteSize] at hf ⊢; omega

end Rv64mc.Proof.Keccak.VerifyKeccakW.Mid

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.disp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.disp

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.pkW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.pkW
