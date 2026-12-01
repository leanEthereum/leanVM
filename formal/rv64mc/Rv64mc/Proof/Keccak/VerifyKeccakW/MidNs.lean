/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.MidNs

  `verify_keccak`'s functional proof, label 214 (`VerifyKeccakT.p214` with values): `committed`, `next_scalar` into
  `sp + 0x560` through `NextScalarT.specT` and `NextScalar.spec` (`nsM`); at `depth ≤ 12` there are two segments or
  more (`afterLast_run`), so the code's skip (`12 < depth`) is not taken. Its `Err` (labels 223 to 228, `e225W`)
  stores `Err` into the result where the model's run is `none`; its `Ok` goes to label 231 with `committed` in `s9`,
  `s8` and what is left `afterFirst` (`I231W`).

  ## Main results

  * `afterLast_run`, `err3_tag`, `e225W`, `ns_out_hi`, `nsW`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.MidBase

namespace Rv64mc.Proof.Keccak.VerifyKeccakW.Mid

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW muW_keep proofSafe_of_owned proofSafe_sp)
open Rv64mc.Proof.Keccak.VerifyKeccakW (weightsOf afterLast afterFirst firstOf segments_le run_bind_some
  run_bind_none)
open Rv64mc.Proof.Transcript.SumcheckRoundPolyW (N1S N1Q n1S n1Q)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- A register of the call's register file. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **`committed` is read** when there are two segments or more. -/
theorem afterLast_run {sh : Model.KeccakShape} {inst point weights : List E} {last : E} (hs : 1 < sh.segments)
    (tk : Model.TState) :
    (afterLast sh inst point weights last).run tk =
      (Model.TM.nextScalar >>= fun c ↦ afterFirst sh inst (firstOf inst point weights c last) c).run tk := by
  unfold afterLast
  simp only [hs, ↓reduceIte]

/-- **The `Err`'s tag** after the three stores into the result. -/
theorem err3_tag {a x y : Word} (ha : a.toNat + 24 < 2 ^ 64) :
    (((M.setMem a 18446744073709551615#64).setMem (a + 8#64) x).setMem (a + 16#64) y).getMem
      (a + BitVec.ofNat 64 Layouts.ResultKeccakOpenings.tagOffset) =
      BitVec.ofNat 64 Layouts.ResultKeccakOpenings.Err.tag := by
  have e8 : (a + 8#64).toNat = a.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (a + 16#64).toNat = a.toNat + 16 := toNat_add_ofNat (by omega)
  simp only [Layouts.ResultKeccakOpenings.tagOffset, Layouts.ResultKeccakOpenings.Err.tag, BitVec.add_zero]
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]

set_option rv_sym.heap true in
/-- **`next_scalar`'s `Err` into the result with values** (label 225, the result's address in `a1`), to the
    epilogue: the run is `none`. -/
theorem e225W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvW env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hnone : (Model.verifyKeccakRust (shOf regs) inst output).run t = none) :
    ∀ R M, (R .x2 = top + 18446744073709549072#64 ∧ R .x10 = 18446744073709551615#64 ∧ R .x11 = regs .x10) ∧
      BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 450, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hc0 := hB.1.2.1
  have hl := hC.wS.lt
  have hX := PLift.up hB
  clear hB
  rv_introT hR
  rv_symT hp stop [130] with [hlim]
  refine hfin _ _ ⟨⟨rfl, ly_err3 hX.down hC hlim _ _⟩, ?_⟩
  unfold Spec.Keccak.VerifyKeccak.Post
  rw [hnone]
  exact err3_tag (by omega)

/-- What `next_scalar` into `sp + 0x560` writes lies at or above `sp + 0x560`. -/
theorem ns_out_hi {r : Reg → Word} {X : MachineState} {b : Word} (hT : top.toNat ≤ (regs .x11).toNat)
    (hx : (regs .x11).toNat + 360 < 2 ^ 64) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (h10 : r .x10 = top + 18446744073709550448#64) (h11 : r .x11 = regs .x11)
    (h : NextScalar.Out Layouts.ResultE.byteSize r X b) : top.toNat - 1168 ≤ b.toNat := by
  have e : (top + 18446744073709550448#64).toNat = top.toNat - 1168 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e336 : (regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = (regs .x11).toNat + 336 :=
    toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)
  unfold NextScalar.Out InRange at h
  rw [h10, h11] at h
  rcases h with h | h | h
  · rw [e] at h; omega
  · omega
  · rw [h, e336]; omega

set_option rv_sym.heap true in
/-- **`committed` with values** (label 214): `next_scalar` into `sp + 0x560`, its `Err` to `e225W`, else label 231
    with `I231W`. -/
theorem nsW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 2544 + needS ≤ need)
    (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx needS)
    (hnsP : NextScalar.spec env p L.nextScalar.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat) (hd12 : (regs .x13).toNat ≤ 12)
    (hfin : ∀ R M, FInvW env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, I231W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 462, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I214W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 428, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h19, h20, h27, h4, hF, hV, hW8, hB⟩, h10, segment, lanePt, last, tk, ⟨hrun, htr⟩, hPW, h22,
    h23⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hx := hC.tO.1.2
  simp only [Layouts.Transcript.byteSize] at hx
  have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hsl : (top + 18446744073709550448#64).toNat = top.toNat - 1168 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hns' := nsM (ret := ret) (regs := regs) (m := m) (s := 18446744073709550448#64) hns hnsP hC.tO hlim
    hW.top_le h16 (by decide) (by decide) (by decide) tk
  have hNs : ∀ r : Reg → Word, r .x2 = top + 18446744073709549072#64 → r .x10 = top + 18446744073709550448#64 →
      r .x11 = regs .x11 → N1S env tk r M := fun r r2 r10 r11 => by
    obtain ⟨-, -, -, hap2⟩ := frs hC.tO hB hlim hW.top_le (a := top + 18446744073709550448#64) (n := 24)
      (by omega) (by omega)
    rw [n1S]
    refine ⟨by rw [r11]; exact htr,
      ⟨(by rw [r2, r11]; unfold InFrame; rw [hsp]; simp only [Layouts.Transcript.byteSize]; omega),
      by rw [r2, r10]; unfold InFrame; rw [hsp, hsl]; simp only [Layouts.ResultE.byteSize]; omega, ?_, ?_, ?_⟩⟩
    · rw [r2, r11]
      exact proofSafe_sp (proofSafe_of_owned hB.2.2.1) (by omega)
    · rw [r10, r11]; unfold Apart; rw [hsl]; simp only [Layouts.ResultE.byteSize, Layouts.Transcript.byteSize]; omega
    · rw [r10, r11]; exact hap2
  have hseg : 1 < (shOf regs).segments := (segments_le (sh := shOf regs) hd12).1
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧
    R .x27 = regs .x11 ∧ R .x10 = 12#64 := ⟨h2, h19, h20, h27, h10⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hV (And.intro hW8 (And.intro hPW (And.intro h22
    (And.intro h23 hNs)))))))
  clear hB hF hV hW8 h2 h19 h20 h27 hPW h22 h23 hNs htr
  rv_introT hR
  rv_symT hp stop [450, 462] with [hL, hlim] using [hns']
  · rw [BitVec.lt_def, BitVec.toNat_ofNat] at hc
    omega
  · unfold TrPre; exact ⟨rfl, rfl, rfl, hX.down.1⟩
  · exact hX.down.2.2.2.2.2.2.2 _ (by rg) (by rg) (by rg)
  all_goals
    unfold NsPost at hret1_16
    obtain ⟨b1, f1⟩ := hret1_16
    obtain ⟨-, hF, hV, hW8, hPW, h22, h23, -⟩ := hX.down
    have hn1 := hret1_14.1
    rw [n1Q] at hret1_17
    unfold NextScalar.Post at hret1_17
    have hr := hrun.trans (afterLast_run hseg tk)
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hret1_17
    have hlay := env.layout
  · rcases hns : StateT.run Model.TM.nextScalar tk with _ | ⟨v, t'⟩
    · rw [hns] at hret1_17
      simp only [ResultEAt, Layouts.ResultE.tagOffset, Layouts.ResultE.Err.tag, BitVec.add_zero] at hret1_17
      rw [hret1_17.1] at hc
      exact absurd hc (by decide)
    rw [hns] at hret1_17
    obtain ⟨⟨-, e1, e2⟩, htr'⟩ := hret1_17
    simp only [Layouts.ResultE.Ok.f0, Layouts.E.c0, Layouts.E.c1, BitVec.add_assoc, BitVec.reduceAdd,
      BitVec.add_zero] at e1 e2
    have kk : ∀ b : Word, b.toNat < (env.next M).toNat ∨
        (top.toNat - 2544 ≤ b.toNat ∧ b.toNat < top.toNat - 1168) → MachineState.getMem m1 b = M.getMem b :=
      fun b hb => keep1_2 b (by rw [hsp]; omega) fun ho => by
        have := ns_out_hi hT hx hlim (by rg) (by rg) ho
        omega
    obtain ⟨hpt, h26, h21, hWt, hWl, hsg⟩ := hPW
    have e18 := fk_rd (c := 18446744073709549096#64) f1 hlim (by decide) (by decide) (by decide)
    refine hok _ _ ⟨⟨rfl, rfl, rfl, rfl, h4, ly_f2_fk hF f1 hlim (by decide),
      ly_vec_fk hV f1 hn1 hlim (by decide) (by decide) (by decide) (by decide), by rw [e18]; exact hW8.mono hn1, b1⟩,
      segment, lanePt, last, v, t', ⟨hr.trans (run_bind_some hns), htr'⟩,
      ⟨muW_keep hpt (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hn1 fun b hb => kk b (by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hb; omega), by simp only [Tactic.rf]; exact h26,
        by simp only [Tactic.rf]; exact h21, by rw [e18]; exact hWt.keep fun b hb => kk b (.inl (by
          unfold InRange at hb; unfold Env.Live at hWl
          simp only [List.length_map, weightsOf_length, Layouts.E.byteSize] at hb; omega)),
        by rw [e18]; unfold Env.Live at hWl ⊢; omega, hsg⟩,
      by simp only [Tactic.rf]; exact h22, by simp only [Tactic.rf]; exact h23,
      by simp only [Tactic.rf]; exact e1, by simp only [Tactic.rf]; exact e2⟩
  · rcases hns : StateT.run Model.TM.nextScalar tk with _ | ⟨v, t'⟩
    · refine e225W env p i L hp hlim hW hC hfin (hr.trans (run_bind_none hns)) _ _ ⟨⟨rfl, rfl, ?_⟩, b1⟩
      rw [fk_rd (c := 18446744073709549136#64) f1 hlim (by decide) (by decide) (by decide)]
      exact hF.1
    rw [hns] at hret1_17
    simp only [ResultEAt, Layouts.ResultE.tagOffset, Layouts.ResultE.Ok.tag, BitVec.add_zero] at hret1_17
    exact absurd hret1_17.1.1 hc

end Rv64mc.Proof.Keccak.VerifyKeccakW.Mid

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.afterLast_run'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.afterLast_run

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.err3_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.err3_tag

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.e225W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.e225W

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.ns_out_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.ns_out_hi

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.nsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.nsW
