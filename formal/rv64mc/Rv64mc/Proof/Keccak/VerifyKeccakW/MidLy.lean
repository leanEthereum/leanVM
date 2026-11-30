/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.MidLy

  `verify_keccak`'s functional proof, labels 231 to 264 (`VerifyKeccakT.p231` with values): `mu = eq_kernel(
  instance[..4])` into `sp + 0x560` through `EqKernelW.FnT` (`ekM`), the first claim `Model.firstOf` into `sp + 0x98`
  (`claim_at`: `mu`'s and the point's headers copied, the weights' header, `committed + last`), and the first
  `verify_layer` through `VerifyLayerW.FnTP` (`vlM`), to `J264W`.

  ## Main results

  * `muW_copy`, `claimAt_keep`, `claim_at`, `lyW`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.MidA

namespace Rv64mc.Proof.Keccak.VerifyKeccakW.Mid

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW muW_keep proofSafe_of_owned proofSafe_sp tr_keep)
open Rv64mc.Proof.Keccak.VerifyKeccakW (weightsOf afterFirst firstOf segments_le Sized)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- A register of the call's register file. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

set_option hygiene false in
/-- `BaseM` across a chain of stores into the frame below the slots. -/
local macro "bmf" : tactic => `(tactic| repeat (refine bs_slot hC.tO hlim (by decide) (by decide) ?_))

set_option hygiene false in
/-- `Agree` across a chain of stores into the frame apart from the headers. -/
local macro "agf" : tactic =>
  `(tactic| repeat (refine Agree.slot hlim hnx (by decide) (by decide) ?_))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **A vector of `E`s copied**: its header's three words read at `b` as at `a`, the memory below `NEXT` kept. -/
theorem muW_copy {X Y : MachineState} {a b : Word} {xs : List E} (h : MuW env X a xs)
    (h0 : Y.getMem b = X.getMem a) (h8 : Y.getMem (b + 8#64) = X.getMem (a + 8#64))
    (h16 : Y.getMem (b + 16#64) = X.getMem (a + 16#64)) (hn : (env.next X).toNat ≤ (env.next Y).toNat)
    (hk : ∀ c : Word, c.toNat < (env.next X).toNat → Y.getMem c = X.getMem c) : MuW env Y b xs := by
  obtain ⟨ptr, cap, hv, hl⟩ := h
  refine ⟨ptr, cap, ⟨?_, ?_, ?_, hv.len_le, hv.cap_lt, ?_⟩, ?_⟩
  · rw [Runtime.VecHdrT.vecPtr_eq, h8, ← Runtime.VecHdrT.vecPtr_eq]; exact hv.ptr_eq
  · rw [Runtime.VecHdrT.vecCap_eq, h0, ← Runtime.VecHdrT.vecCap_eq]; exact hv.cap_eq
  · rw [Runtime.VecHdrT.vecLen_eq, h16, ← Runtime.VecHdrT.vecLen_eq]; exact hv.len_eq
  · exact hv.elems.keep fun c hc => hk c (by
      unfold Env.Live at hl; unfold InRange at hc; simp only [List.length_map, Layouts.E.byteSize] at hl hc; omega)
  · unfold Env.Live at hl ⊢; omega

/-- **A claim kept** by a memory agreeing below `NEXT` and on its `88` bytes, `NEXT` not lower. -/
theorem claimAt_keep {X Y : MachineState} {a : Word} {c : KeccakClaim} (h : ClaimAt env X a c)
    (ha : a.toNat + 88 < 2 ^ 64) (hn : (env.next X).toNat ≤ (env.next Y).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next X).toNat ∨ (a.toNat ≤ b.toNat ∧ b.toNat < a.toNat + 88) →
      Y.getMem b = X.getMem b) : ClaimAt env Y a c := by
  obtain ⟨h0, h24, h48, e0, e1⟩ := h
  have o : ∀ k : Nat, k + 24 ≤ 88 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk =>
    toNat_add_ofNat (by omega)
  have mk : ∀ k : Nat, k + 24 ≤ 88 → ∀ xs : List E, MuW env X (a + BitVec.ofNat 64 k) xs →
      MuW env Y (a + BitVec.ofNat 64 k) xs := fun k hk' xs hm =>
    muW_keep hm (by rw [o k hk']; omega) hn fun b hb => hk b (by rw [o k hk'] at hb; omega)
  have e72 : (a + BitVec.ofNat 64 Layouts.KeccakClaim.value).toNat = a.toNat + 72 :=
    toNat_add_ofNat (by simp only [Layouts.KeccakClaim.value]; omega)
  refine ⟨mk _ (by decide) _ h0, mk _ (by decide) _ h24, mk _ (by decide) _ h48, ?_, ?_⟩
  · rw [hk _ (.inr (by simp only [Layouts.E.c0, BitVec.add_zero]; omega))]; exact e0
  · rw [hk _ (.inr (by simp only [Layouts.E.c1]; rw [toNat_add_ofNat (by omega)]; omega))]; exact e1

/-- **The first claim stored at `sp + 0x98`**: `mu`'s header copied from `sp + 0x560`, the point's from
    `sp + 0x68`, the weights' header `(0x640, q, 0x640)`, the value's two words. -/
theorem claim_at {X Y : MachineState} {v : E} {mu pt w : List E} {q : Word}
    (hA : Agree env top X Y) (hmu : MuW env X (top + 18446744073709550448#64) mu)
    (hpt : MuW env X (top + 18446744073709549176#64) pt)
    (h0 : Y.getMem (top + 18446744073709549224#64) = X.getMem (top + 18446744073709550448#64))
    (h8 : Y.getMem (top + 18446744073709549232#64) = X.getMem (top + 18446744073709550456#64))
    (h16 : Y.getMem (top + 18446744073709549240#64) = X.getMem (top + 18446744073709550464#64))
    (h24 : Y.getMem (top + 18446744073709549248#64) = X.getMem (top + 18446744073709549176#64))
    (h32 : Y.getMem (top + 18446744073709549256#64) = X.getMem (top + 18446744073709549184#64))
    (h40 : Y.getMem (top + 18446744073709549264#64) = X.getMem (top + 18446744073709549192#64))
    (h48 : Y.getMem (top + 18446744073709549272#64) = 1600#64)
    (h56 : Y.getMem (top + 18446744073709549280#64) = q)
    (h64 : Y.getMem (top + 18446744073709549288#64) = 1600#64)
    (h72 : Y.getMem (top + 18446744073709549296#64) = (Model.limbs v).1)
    (h80 : Y.getMem (top + 18446744073709549304#64) = (Model.limbs v).2)
    (hW : EListAt X q (w.map Model.limbs)) (hWl : env.Live X q 25600) (hwl : w.length = 1600) :
    ClaimAt env Y (top + 18446744073709549224#64) ⟨v, mu, pt, w⟩ := by
  have hk : ∀ b : Word, b.toNat < (env.next X).toNat → Y.getMem b = X.getMem b := fun b hb => hA.2 b (.inl hb)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Layouts.KeccakClaim.mu, Layouts.KeccakClaim.point, Layouts.KeccakClaim.weights,
      Layouts.KeccakClaim.value, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  · exact muW_copy hmu h0 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact h8)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact h16) hA.1 hk
  · exact muW_copy hpt h24 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact h32)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact h40) hA.1 hk
  · refine ⟨q, 1600, ⟨?_, ?_, ?_, by rw [List.length_map, hwl], by decide, hW.keep fun b hb => hk b ?_⟩, ?_⟩
    · rw [Runtime.VecHdrT.vecPtr_eq]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact h56
    · rw [Runtime.VecHdrT.vecCap_eq]; exact h48
    · rw [Runtime.VecHdrT.vecLen_eq]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [h64, List.length_map, hwl]
    · unfold InRange at hb; unfold Env.Live at hWl
      simp only [List.length_map, hwl, Layouts.E.byteSize] at hb; omega
    · unfold Env.Live at hWl ⊢; have := hA.1; simp only [List.length_map, hwl, Layouts.E.byteSize]; omega
  · refine ⟨?_, ?_⟩
    · simp only [Layouts.E.c0, BitVec.add_zero]; exact h72
    · simp only [Layouts.E.c1, BitVec.add_assoc, BitVec.reduceAdd]; exact h80

/-- What `verify_layer` into `sp + 0x560` writes lies at or above `sp + 0x560`. -/
theorem vl_out_hi {r : Reg → Word} {X : MachineState} {b : Word} (hT : top.toNat ≤ (regs .x11).toNat)
    (hx : (regs .x11).toNat + 360 < 2 ^ 64) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (h10 : r .x10 = top + 18446744073709550448#64) (h11 : r .x11 = regs .x11)
    (h : NextScalar.Out 88 r X b) : top.toNat - 1168 ≤ b.toNat := by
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

/-- **The first claim is `Sized`**: a point, `1600` weights. -/
theorem sized_first {inst point lanes : List E} {c l : E} (hne : point ≠ []) :
    Sized (firstOf inst point (weightsOf lanes) c l) := by
  unfold Sized firstOf
  dsimp only
  exact ⟨hne, weightsOf_length lanes⟩

set_option hygiene false in
/-- The first claim at `sp + 0x98` `ClaimT` through its stores (`hmuOk`, `hptOk`, `hW8`: its vectors' words). -/
local macro "claim0" : tactic => `(tactic| (
  simp only [VerifyLayerT.ClaimT, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨(ly_win (n := 88) hlim htop h16 (by decide) (by decide) (by decide)).1,
    (ly_win (n := 88) hlim htop h16 (by decide) (by decide) (by decide)).2,
    vecT_of (ly_win (n := 24) hlim htop h16 (by decide) (by decide) (by decide)).1
      (ly_win (n := 24) hlim htop h16 (by decide) (by decide) (by decide)).2 (by rdf) (by rdf) (by rdf)
      (hmuOk.mono (by nxf; exact le_refl _)),
    vecT_of (ly_win (n := 24) hlim htop h16 (by decide) (by decide) (by decide)).1
      (ly_win (n := 24) hlim htop h16 (by decide) (by decide) (by decide)).2 (by rdf) (by rdf) (by rdf)
      (hptOk.mono (by nxf; exact hn1)),
    vecT_of (ly_win (n := 24) hlim htop h16 (by decide) (by decide) (by decide)).1
      (ly_win (n := 24) hlim htop h16 (by decide) (by decide) (by decide)).2 (by rdf) (by rdf) (by rdf)
      (hW8.mono (by nxf; exact hn1))⟩))

/-- **`verify_layer`'s first contract's precondition at the call**: the transcript kept from `X`, the slot and the
    claim in the frame and apart, the step `0`, the claim `Sized`. -/
theorem vls_of {X Y : MachineState} {r : Reg → Word} {tk : Model.TState} {v : E} {mu pt w : List E}
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hT : top.toNat ≤ (regs .x11).toNat) (hBX : BaseM env ret top regs m X) (hBY : BaseM env ret top regs m Y)
    (hA : Agree env top X Y) (htr : TranscriptAt env X (regs .x11) tk)
    (hcl : ClaimAt env Y (top + 18446744073709549224#64) ⟨v, mu, pt, w⟩)
    (r2 : r .x2 = top + 18446744073709549072#64) (r10 : r .x10 = top + 18446744073709550448#64)
    (r11 : r .x11 = regs .x11) (r14 : r .x14 = 0#64) (r15 : r .x15 = top + 18446744073709549224#64)
    (hne : pt ≠ []) (hwl : w.length = 1600) : VlS env tk ⟨v, mu, pt, w⟩ r Y := by
  have hx := hC.tO.1.2
  simp only [Layouts.Transcript.byteSize] at hx
  have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hsl : (top + 18446744073709550448#64).toNat = top.toNat - 1168 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hcl' : (top + 18446744073709549224#64).toNat = top.toNat - 2392 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨-, -, -, hap2⟩ := frs hC.tO hBY hlim htop (a := top + 18446744073709550448#64) (n := 88) (by omega)
    (by omega)
  rw [vlS]
  refine ⟨⟨by rw [r11]; exact tr_keep htr hx hT (proofSafe_of_owned hBX.2.2.1) hA.1 fun b hb => hA.2 b (by omega),
    ⟨by rw [r2, r11]; unfold InFrame; rw [hsp]; simp only [Layouts.Transcript.byteSize]; omega,
      by rw [r2, r10]; unfold InFrame; rw [hsp, hsl]; simp only [Layouts.ResultKeccakClaim.byteSize]; omega,
      by rw [r2, r11]; exact proofSafe_sp (proofSafe_of_owned hBY.2.2.1) (by omega),
      by rw [r10, r11]; unfold Apart; rw [hsl]
         simp only [Layouts.ResultKeccakClaim.byteSize, Layouts.Transcript.byteSize]; omega,
      by rw [r10, r11]; exact hap2⟩,
    by rw [r15]; exact hcl,
    by rw [r2, r15]; unfold InFrame; rw [hsp, hcl']; simp only [Layouts.KeccakClaim.byteSize]; omega,
    by rw [r15, r10]; unfold Apart; rw [hsl, hcl']
       simp only [Layouts.KeccakClaim.byteSize, Layouts.ResultKeccakClaim.byteSize]; omega,
    by rw [r15, r11]; unfold Apart; rw [hcl']
       simp only [Layouts.KeccakClaim.byteSize, Layouts.Transcript.byteSize]; omega⟩,
    by rw [r14]; decide, hne, hwl⟩

set_option rv_sym.heap true in
/-- **`mu`, the first claim and the first `verify_layer` with values** (label 231): `eq_kernel(&instance[..4])`
    into `sp + 0x560`, the claim into `sp + 0x98`, `verify_layer` on it into `sp + 0x560`; to label 264 with
    `J264W`. -/
theorem lyW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needK needV : Nat} (hnK : 2544 + needK ≤ need) (hnV : 2544 + needV ≤ need)
    (hek : Multilinear.EqKernelW.FnT env p L.eqKernel.idx needK)
    (hvl : VerifyLayerW.FnTP env p L.verifyLayer.idx needV)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hPre : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2r : regs .x2 = top)
    (hT : top.toNat ≤ (regs .x11).toNat) (hls : regs .x15 = regs .x12) (hd12 : (regs .x13).toNat ≤ 12)
    (hok : ∀ R M, J264W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 528, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I231W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 462, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h19, h20, h27, h4, hF, hV, hW8, hB⟩, segment, lanePt, last, committed, tk, ⟨hrun, htr⟩,
    ⟨hpt, h26, h21, hWt, hWl, hsg⟩, h22, h23, h25, h24⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hx := hC.tO.1.2
  simp only [Layouts.Transcript.byteSize] at hx
  have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hsl : (top + 18446744073709550448#64).toNat = top.toNat - 1168 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hek' := ekM (ret := ret) (regs := regs) (m := m) (s := 18446744073709550448#64) hek hC.tO hlim htop h16
    (by decide) (by decide) (by decide) (inst.take 4)
  have hvl' := vlM (ret := ret) (regs := regs) (m := m) (s := 18446744073709550448#64) (c := 18446744073709549224#64)
    hvl hC.tO hlim htop h16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) tk
    (firstOf inst (inst.drop 4 ++ segment) (weightsOf (Model.eqKernelRust lanePt)) committed last)
  -- `instance`'s first four elements, `eq_kernel`'s point
  have hIl : inst.length = (regs .x15).toNat := by
    obtain ⟨l1, x1⟩ := hPre.2.2.1
    have b1 := x1.1
    simp only [List.length_map, Layouts.E.byteSize] at b1
    rw [l1, List.length_map, BitVec.toNat_ofNat]; omega
  have hEk : ∀ r : Reg → Word, r .x2 = top + 18446744073709549072#64 → r .x10 = top + 18446744073709550448#64 →
      r .x11 = regs .x14 → r .x12 = 4#64 → VerifyLayerW.EkS env (inst.take 4) r M := fun r r2 r10 r11 r12 => by
    obtain ⟨-, ho, -, -⟩ := frs hC.tO hB hlim htop (a := top + 18446744073709550448#64) (n := 24) (by omega)
      (by omega)
    have hI := inst_keep hPre hB (by omega) h2r
    have hlv := hPre.2.2.2.1
    have hn0 := hB.1.1.1
    have hl4 : (inst.take 4).length = 4 := by rw [List.length_take]; omega
    rw [VerifyLayerW.ekS]
    refine ⟨⟨by rw [r2, r10]; exact ho, ⟨by rw [r12, List.length_map, hl4], ?_⟩, ?_⟩,
      by rw [r2, r10]; unfold InFrame; rw [hsp, hsl]; simp only [Layouts.Vec.byteSize]; omega⟩
    · rw [r11, List.map_take]; exact Whir.EListAt.take hI 4
    · rw [r11, hl4]; unfold Env.Live at hlv ⊢; simp only [Layouts.E.byteSize] at hlv ⊢; omega
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧
    R .x27 = regs .x11 := ⟨h2, h19, h20, h27⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hV (And.intro hW8 (And.intro hpt (And.intro hWt
    (And.intro hWl (And.intro htr hEk))))))))
  clear hB hF hV hW8 h2 h19 h20 h27 hpt hWt hWl htr hEk
  rv_introT hR
  rv_symT hp stop [528] with [hL, hlim] using [hek', hvl']
  · obtain ⟨hB, hF, -, -⟩ := hX.down
    unfold EkPre
    refine ⟨rfl, rfl, ?_, hB⟩
    rw [hF.2.2.1]
    exact ly_inst4 hC h4
  · obtain ⟨-, hF, -⟩ := hX.down
    exact hX.down.2.2.2.2.2.2.2.2 _ (by rg) (by rg) (by rg; rw [hF.2.2.1]) (by rg)
  all_goals
    unfold VPost at hret1_16
    obtain ⟨b1, f1, hmu⟩ := hret1_16
    obtain ⟨hB, hF, hV, hW8, hpt, hWt, hWl, htr, -⟩ := hX.down
    have hn1 := hret1_14.1
    have hmuOk := vecOk_of hmu
    have hptOk := vecOk_of hV
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmuOk hptOk
    have hnx := hret1_14.2.1
    have hlay := env.layout
    -- what `eq_kernel` keeps: the heap below `NEXT` and the frame but its slot
    have kk : ∀ b : Word, b.toNat < (env.next M).toNat ∨
        (top.toNat - 2544 ≤ b.toNat ∧ (b.toNat < top.toNat - 1168 ∨ top.toNat - 1144 ≤ b.toNat)) →
        MachineState.getMem m1 b = M.getMem b := fun b hb => keep1_2 b (by rw [hsp]; omega) fun hs => by
      simp only [Spec.Whir.SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hsl,
        Layouts.Vec.byteSize] at hs
      omega
    have rd1 : ∀ c : Word, 18446744073709549072 ≤ c.toNat → c.toNat + 8 ≤ 18446744073709550448 →
        MachineState.getMem m1 (top + c) = M.getMem (top + c) := fun c c1 c2 =>
      fk_rd f1 hlim (by decide) c1 (.inl (by simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega))
    have e68 := rd1 18446744073709549176#64 (by decide) (by decide)
    have e70 := rd1 18446744073709549184#64 (by decide) (by decide)
    have e78 := rd1 18446744073709549192#64 (by decide) (by decide)
    have e18 := rd1 18446744073709549096#64 (by decide) (by decide)
    have htrM1 : TranscriptAt env m1 (regs .x11) tk :=
      tr_keep htr hx hT (proofSafe_of_owned hB.2.2.1) hn1 fun b hb => kk b (by omega)
    have hpt1 : MuW env m1 (top + 18446744073709549176#64) (inst.drop 4 ++ segment) :=
      muW_keep hpt (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hn1 fun b hb => kk b (by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hb; omega)
    have hW1 : EListAt m1 (M.getMem (top + 18446744073709549096#64))
        ((weightsOf (Model.eqKernelRust lanePt)).map Model.limbs) := hWt.keep fun b hb => kk b (.inl (by
      unfold InRange at hb; unfold Env.Live at hWl
      simp only [List.length_map, weightsOf_length, Layouts.E.byteSize] at hb; omega))
    have hWl1 : env.Live m1 (M.getMem (top + 18446744073709549096#64)) 25600 := by
      unfold Env.Live at hWl ⊢; omega
    rw [VerifyLayerW.ekQ] at hret1_17
    obtain ⟨kp, kc, hkv, hkf⟩ := hret1_17
    have hmu1 : MuW env m1 (top + 18446744073709550448#64) (Model.eqKernelRust (inst.take 4)) := by
      have hl4 : (inst.take 4).length = 4 := by rw [List.length_take]; omega
      refine ⟨kp, kc, hkv, ?_⟩
      have := hkv.len_le
      have hk16 : (Model.eqKernelRust (inst.take 4)).length = 16 := by
        rw [VerifyLayerW.eqk_length _ (by omega), hl4]; rfl
      unfold Env.Live
      simp only [List.length_map, hk16] at this ⊢
      rcases hkf with h0 | hf
      · omega
      · unfold Env.Fresh at hf; simp only [Layouts.E.byteSize] at hf ⊢; omega
    have hne : (inst.drop 4 ++ segment) ≠ [] := fun h => by
      have hl := congrArg List.length h
      have := (segments_le (sh := shOf regs) hd12).2.2
      simp only [List.length_append, List.length_nil] at hl
      omega
    have hv : Model.limbs (committed + last) = ((Model.limbs committed).1 ^^^ (Model.limbs last).1,
        (Model.limbs committed).2 ^^^ (Model.limbs last).2) := (Model.eAdd_eq committed last).symm
  · unfold VlPre
    refine ⟨rfl, rfl, rfl, rfl, ?_, by bmf; exact b1⟩
    claim0
  · exact vls_of hC hlim htop hT b1 (by bmf; exact b1) (by agf; exact Agree.refl) (htrM1)
      (claim_at (X := m1) (by agf; exact Agree.refl) hmu1 hpt1 (by rdf) (by rdf) (by rdf) (by rdf; rw [e68])
        (by rdf; rw [e70]) (by rdf; rw [e78]) (by rdf; exact h26) (by rdf) (by rdf; exact h21)
        (by rdf; rw [h25, h22, hv]) (by rdf; rw [h24, h23, hv]) hW1 hWl1
        (weightsOf_length (Model.eqKernelRust lanePt))) (by rg) (by rg) (by rg) (by rg) (by rg) hne
        (weightsOf_length (Model.eqKernelRust lanePt))
  · unfold VlPost at hret2_16
    obtain ⟨b2, f2, hcl⟩ := hret2_16
    have hn2 := hret2_14.1
    have hnx2 := hret2_14.2.1
    have hcl' : (top + 18446744073709549224#64).toNat = top.toNat - 2392 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [vlQ] at hret2_17
    unfold Spec.Keccak.VerifyLayer.Post at hret2_17
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hls, BitVec.toNat_ofNat, Nat.zero_mod,
      Layouts.ResultKeccakClaim.tagOffset, Layouts.ResultKeccakClaim.Err.tag, BitVec.add_zero] at hret2_17
    refine hok _ _ ⟨⟨rfl, rfl, rfl, rfl, h4, ly_f2_fk ?_ f2 hlim (by decide),
      ly_claim_fk (by claim0) f2 hn2 hlim (by decide) (by decide) (by decide) (by decide), hcl, b2⟩,
      firstOf inst (inst.drop 4 ++ segment) (weightsOf (Model.eqKernelRust lanePt)) committed last, committed, tk,
      hrun, by simp only [Tactic.rf]; exact h25, by simp only [Tactic.rf]; exact h24,
      claimAt_keep ?_ (by rw [hcl']; omega) hn2 (fun b hb => keep2_2 b ?_ ?_),
      sized_first hne, hret2_17⟩
    · obtain ⟨g1, g2, g3, g4⟩ := hF
      refine ⟨?_, ?_, ?_, ?_⟩
      · rdf; rw [fk_rd (c := 18446744073709549136#64) f1 hlim (by decide) (by decide) (by decide)]; exact g1
      · rdf; rw [fk_rd (c := 18446744073709549128#64) f1 hlim (by decide) (by decide) (by decide)]; exact g2
      · rdf; rw [fk_rd (c := 18446744073709549104#64) f1 hlim (by decide) (by decide) (by decide)]; exact g3
      · rdf; rw [fk_rd (c := 18446744073709549088#64) f1 hlim (by decide) (by decide) (by decide)]; exact g4
    · exact claim_at (X := m1) (by agf; exact Agree.refl) hmu1 hpt1 (by rdf) (by rdf) (by rdf) (by rdf; rw [e68])
        (by rdf; rw [e70]) (by rdf; rw [e78]) (by rdf; exact h26) (by rdf) (by rdf; exact h21)
        (by rdf; rw [h25, h22, hv]) (by rdf; rw [h24, h23, hv]) hW1 hWl1
        (weightsOf_length (Model.eqKernelRust lanePt))
    · rw [hsp]; rw [hcl'] at hb; omega
    · intro ho
      have := vl_out_hi hT hx hlim (by rg) (by rg) ho
      rw [hcl'] at hb
      omega

end Rv64mc.Proof.Keccak.VerifyKeccakW.Mid

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.muW_copy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.muW_copy

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.claimAt_keep'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.claimAt_keep

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.claim_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.claim_at

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.vl_out_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.vl_out_hi

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.sized_first'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.sized_first

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.vls_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.vls_of

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.lyW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.lyW
