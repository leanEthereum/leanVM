/-
  Rv64mc.Proof.Keccak.VerifyKeccakT.Inputs

  `verify_keccak`'s parts at the committed inputs: the pack's `sumcheck` (with the static `[None; PACK_BITS]`) and the
  inputs' `open` (`i441`, label 441 to 480; `i480`, to 488), the row's copy into the frame (`memcpy`, sealed as
  `mc_sealed`) and the slices' `next_scalars` (`i488`, label 488 to 512; its error `e537`); `p441` composes them.

  ## Main definitions

  * `McPre`, `McPost`, `Kf`, `J480`, `J488`, `E537`

  ## Main results

  * `mc_sealed`, `i441_fk`, `i441`, `i480`, `e537`, `i488`, `p441`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakT.Outputs

namespace Rv64mc.Proof.Keccak.VerifyKeccakT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- `memcpy`'s arguments at the row's copy, sealed: the stack pointer, `1024` bytes from `sp + 0x578` to
    `sp + 0x160`, `BaseM`. -/
@[irreducible] def McPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709549072#64 ∧ r .x10 = top + 18446744073709549424#64 ∧
    r .x11 = top + 18446744073709550472#64 ∧ r .x12 = 1024#64 ∧ BaseM env ret top regs m M'

/-- After the row's copy, sealed: `BaseM`, the frame but the copy's `1024` bytes at `sp + 0x160` kept. -/
@[irreducible] def McPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (_r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FK top 18446744073709549424#64 1024 M' m'

/-- **`memcpy`'s contract at the row's copy**, from `McPre` to `McPost`. -/
theorem mc_sealed {p : Lprog (Op Reg) Reg} {j needY : Nat} (hmc : Runtime.MemcpyT.MemcpySpecT env p j needY)
    (hO : OwnedT env m top (regs .x11)) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needY (McPre env ret top regs m) (McPost env ret top regs m) CopyOut := by
  have e10 : (top + 18446744073709549424#64).toNat = top.toNat - 2544 + 352 := by tn
  have e11 : (top + 18446744073709550472#64).toNat = top.toNat - 2544 + 1400 := by tn
  have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by tn
  refine Isa.TContract.mono hmc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold McPre at hcp
    obtain ⟨e2, h10, h11, h12, hB⟩ := hcp
    have hlay := env.layout
    unfold CopyPreT CopyPre NoWrap OffStack
    rw [e2, h10, h11, h12, e10, e11, hsp]
    simp only [show (1024#64 : Word).toNat = 1024 from rfl]
    refine ⟨⟨by omega, by omega, fun _ b h1 h2 => ?_⟩, .inr ⟨.inr ⟨by omega, by omega⟩, .inr (by omega),
      Runtime.MemsetT.InWin.inWindow (Or.inr ⟨by omega, by omega⟩) hW', .inr (by omega)⟩⟩
    unfold InRange at h1 h2
    rw [e10] at h1
    rw [e11] at h2
    omega
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold McPre at hcp
    obtain ⟨e2, h10, -, h12, hB⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold McPost
    have hin : ∀ a, CopyOut r M' a → top.toNat - 2544 + 352 ≤ a.toNat ∧ a.toNat < top.toNat - 2544 + 352 + 1024 :=
      fun a h => by
        have := Runtime.VecHdrT.copyOut_in (P := top + 18446744073709549424#64) (n := 1024) h10
          (by rw [h12]; rfl) (by rw [e10]; omega) h
        rw [e10] at this
        exact this
    have hso : ∀ a, CopyOut r M' a → top.toNat - 2544 ≤ a.toNat ∧ a.toNat + 104 < top.toNat := fun a h => by
      have := hin a h; omega
    have hnM := hB.1.1.2.1
    refine ⟨base_post hB hlim hf hc hst (fun a h => .inl (hso a h))
      (sponge_keep (out' := CopyOut r M') hB hlim (fun a h1 h2 => ?_) hso),
      fkeep_of hO hB hlim hf fun a h => .inl ?_⟩
    · rcases h1 with h1 | h1
      · exact hf.getMem_below_next hnM h1 h2
      · exact hf.getMem_above (by omega) h1 h2
    · have := hin a h
      simp only [BitVec.toNat_ofNat]
      omega

/-- `I441`'s frame facts (with the outputs' header words) across `FK` with `NEXT` not lowered, for a slot at or
    above `sp + 0x160`. -/
theorem i441_fk {s : Word} {n : Nat} {X : MachineState} (hk : FK top s n M X)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (hs : 18446744073709549424 ≤ s.toNat) {x23 x22 x8 : Word}
    (h : (F2 top regs M ∧ VerifyLayerT.ClaimT env M (top + 18446744073709549312#64) ∧
      x23 = M.getMem (top + 18446744073709549320#64) ∧ x22 = M.getMem (top + 18446744073709549328#64)) ∧
      (x8 = 18446744073709551615#64 ∨
        VecOk env M x8 (M.getMem (top + 18446744073709549408#64)) (M.getMem (top + 18446744073709549416#64)))) :
    (F2 top regs X ∧ VerifyLayerT.ClaimT env X (top + 18446744073709549312#64) ∧
      x23 = X.getMem (top + 18446744073709549320#64) ∧ x22 = X.getMem (top + 18446744073709549328#64)) ∧
      (x8 = 18446744073709551615#64 ∨
        VecOk env X x8 (X.getMem (top + 18446744073709549408#64)) (X.getMem (top + 18446744073709549416#64))) := by
  refine ⟨k415_fk hk hn hlim (by omega) (.inr (by omega)) h.1, h.2.imp id fun hv => ?_⟩
  rw [fk_rd (c := 18446744073709549408#64) hk hlim (by omega) (by decide)
      (by simp only [BitVec.toNat_ofNat]; omega),
    fk_rd (c := 18446744073709549416#64) hk hlim (by omega) (by decide)
      (by simp only [BitVec.toNat_ofNat]; omega)]
  exact hv.mono hn

/-- The frame facts the inputs' parts carry: `F2`, the last claim `ClaimT` with its `mu` header words, the outputs'
    capacity (`-1` or `VecOk` with the words at `sp + 0x150`, `sp + 0x158`). -/
def Kf (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (x23 x22 x8 : Word) : Prop :=
  (F2 top regs M ∧ VerifyLayerT.ClaimT env M (top + 18446744073709549312#64) ∧
    x23 = M.getMem (top + 18446744073709549320#64) ∧ x22 = M.getMem (top + 18446744073709549328#64)) ∧
    (x8 = 18446744073709551615#64 ∨
      VecOk env M x8 (M.getMem (top + 18446744073709549408#64)) (M.getMem (top + 18446744073709549416#64)))

/-- At the inputs' `open` (label 480): the stack pointer, the transcript in `s11`, `Kf`, the inputs' `low` (`s10`,
    `s5`) `SlOk`, `BaseM`. -/
def J480 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709549072#64 ∧ R .x27 = regs .x11 ∧ Kf env top regs M (R .x23) (R .x22) (R .x8) ∧
    SlOk env M (R .x26) (R .x21) ∧ BaseM env ret top regs m M

set_option rv_sym.heap true in
/-- **The pack's `sumcheck`** (label 441 to 480), or an error's stores. -/
theorem i441 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 2544 + needC ≤ need)
    (hsc : Transcript.SumcheckT.specT env p L.sumcheck.idx needC)
    (hsf : inWindow (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo) (24 * 4) = true ∧
      (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo).toNat % 8 = 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hk : ∀ R M, J480 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 960, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I441 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 882, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h19, h20, h27, h4, hF, hC2, h23, h22, h8, hB⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hsc' := sc_sealed (ret := ret) hsc hC.tO hlim hW.top_le h16 (s := 18446744073709550448#64) (by decide)
    (by decide) (by decide)
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x27 = regs .x11 := ⟨h2, h27⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hK : (F2 top regs M ∧ VerifyLayerT.ClaimT env M (top + 18446744073709549312#64) ∧
      R .x23 = M.getMem (top + 18446744073709549320#64) ∧ R .x22 = M.getMem (top + 18446744073709549328#64)) ∧
      (R .x8 = 18446744073709551615#64 ∨
        VecOk env M (R .x8) (M.getMem (top + 18446744073709549408#64)) (M.getMem (top + 18446744073709549416#64))) :=
    ⟨⟨hF, hC2, h23, h22⟩, h8⟩
  have hX := PLift.up (And.intro hB (And.intro hK hsf))
  clear hB h2 h27 hC2 hF h23 h22 h8 hsf hK
  rv_introT hR
  rv_symT hp stop [960, 130] with [hL, hlim, h16] using [hsc']
  · unfold ScPre; exact ⟨rfl, rfl, rfl, .inr hX.down.2.2, hX.down.1⟩
  all_goals unfold ScPost at hret1_16
  all_goals obtain ⟨b1, k1, hv⟩ := hret1_16
  all_goals have hK1 := i441_fk k1 hret1_14.1 hlim (by decide) hX.down.2.1
  all_goals have hA1 : MachineState.getMem m1 (top + 18446744073709549136#64) = regs .x10 := hK1.1.1.1
  iterate 6 (rw [hA1]; first
          | exact (res_dw0 hC hW).1 | exact (res_dw0 hC hW).2
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).1
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).2
          | exact (res_dw hC hW (k := 16) (by decide) (by decide)).1
          | exact (res_dw hC hW (k := 16) (by decide) (by decide)).2)
  · exact hfin _ _ ⟨rfl, errA hA1 b1 hC hlim _ _⟩
  all_goals
    have hv' := vecOk_of (hv (by assumption))
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv'
    exact hk _ _ ⟨rfl, rfl, hK1, ⟨_, hv'⟩, b1⟩

/-- After the inputs' `open` (label 488): as `J480`, the result at `sp + 0x560` (the slot's challenges) `VecT` unless
    `Err`. -/
def J488 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709549072#64 ∧ R .x27 = regs .x11 ∧ Kf env top regs M (R .x23) (R .x22) (R .x8) ∧
    SlOk env M (R .x26) (R .x21) ∧
    (M.getMem (top + 18446744073709550448#64) ≠ 18446744073709551615#64 →
      VecT env M (top + 18446744073709550448#64) 16) ∧
    BaseM env ret top regs m M

set_option rv_sym.heap true in
/-- **The inputs' `open`** (label 480 to 488). -/
theorem i480 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needO : Nat} (hnO : 2544 + needO ≤ need) (hop : OpenT.specT env p L.«open».idx needO)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hk : ∀ R M, J488 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 976, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, J480 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 960, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h27, hK, hS, hB⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hop' := op_sealed (ret := ret) hop hC.tO hlim hW.top_le h16 (s := 18446744073709550448#64)
    (c := 18446744073709549312#64) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x27 = regs .x11 := ⟨h2, h27⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hK hS))
  clear hB h2 h27 hK hS
  rv_introT hR
  rv_symT hp stop [976] with [hL, hlim, h16] using [hop']
  · unfold OpPre; exact ⟨rfl, rfl, rfl, rfl, hX.down.2.1.1.2.1, hX.down.1⟩
  · unfold OpPost at hret1_16
    obtain ⟨b1, k1, hv⟩ := hret1_16
    obtain ⟨c, hS⟩ := hX.down.2.2
    exact hk _ _ ⟨rfl, rfl, i441_fk k1 hret1_14.1 hlim (by decide) hX.down.2.1, ⟨c, hS.mono hret1_14.1⟩, hv, b1⟩

/-- The inputs' `open`'s error (label 537): the stack pointer, `-1` in `s1`, the result at `sp + 0x40`, `BaseM`. -/
def E537 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709549072#64 ∧ R .x9 = 18446744073709551615#64 ∧
    M.getMem (top + 18446744073709549136#64) = regs .x10 ∧ BaseM env ret top regs m M

set_option rv_sym.heap true in
/-- **The inputs' `open`'s error** (label 537): its three words into the result. -/
theorem e537 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, E537 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1074, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h9, hA, hB⟩
  have hc0 := hB.1.2.1
  have hX := PLift.up (And.intro hA hB)
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x9 = 18446744073709551615#64 := ⟨h2, h9⟩
  clear hB hA h2 h9
  rv_introT hR
  rv_symT hp stop [130] with [hlim, h16]
  all_goals first
    | (rw [hX.down.1]; first
          | exact (res_dw0 hC hW).1 | exact (res_dw0 hC hW).2
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).1
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).2
          | exact (res_dw hC hW (k := 16) (by decide) (by decide)).1
          | exact (res_dw hC hW (k := 16) (by decide) (by decide)).2)
    | exact hfin _ _ ⟨rfl, errA hX.down.1 hX.down.2 hC hlim _ _⟩

set_option rv_sym.heap true in
/-- **The row's copy and the slices' `next_scalars`** (label 488 to 512), or the inputs' `open`'s error. -/
theorem i488 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needY needS : Nat} (hnY : 2544 + needY ≤ need) (hnS : 2544 + needS ≤ need)
    (hmc : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needY)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hk : ∀ R M, I512 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1024, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, J488 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 976, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h27, hK, hS, hV, hB⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hmc' := mc_sealed (ret := ret) hmc hC.tO hlim hW.top_le h16
  have hns' := nss_sealed (ret := ret) hns hC.tO hlim hW.top_le h16 (s := 18446744073709550448#64) (by decide)
    (by decide) (by decide)
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x27 = regs .x11 := ⟨h2, h27⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hA : M.getMem (top + 18446744073709549136#64) = regs .x10 := hK.1.1.1
  have hX := PLift.up (And.intro hB (And.intro hK (And.intro hS hV)))
  clear hB h2 h27 hK hS hV
  rv_introT hR
  rv_symT hp stop [1024, 1074] with [hL, hlim, h16] using [hmc', hns']
  · exact e537 env p i L hp hlim h16 hW hC hfin _ _ ⟨rfl, rfl, hA, hX.down.1⟩
  · unfold McPre; exact ⟨rfl, rfl, rfl, rfl, bs_slot hC.tO hlim (by decide) (by decide) hX.down.1⟩
  · unfold McPost at hret1_16
    unfold TrPre; exact ⟨rfl, rfl, rfl, bs_slot hC.tO hlim (by decide) (by decide) hret1_16.1⟩
  · unfold McPost at hret1_16
    unfold NssPost at hret2_16
    obtain ⟨-, k2⟩ := hret1_16
    obtain ⟨b3, k3, hv3⟩ := hret2_16
    obtain ⟨b, ⟨⟨hF, hC2, h23, h22⟩, h8⟩, hS, hV⟩ := hX.down
    have n1 : (env.next M).toNat ≤ (env.next (M.setMem (top + 18446744073709549128#64) (R .x8))).toNat := by
      rw [next_slot hlim (by decide)]
    have n2 := hret1_14.1
    have n3 : (env.next m1).toNat ≤ (env.next (m1.setMem (top + 18446744073709549112#64)
        (M.getMem (top + 18446744073709551504#64)))).toNat := by rw [next_slot hlim (by decide)]
    have n4 := hret2_14.1
    have hn : (env.next M).toNat ≤ (env.next m2).toNat := by omega
    have rd : ∀ c : Word, 18446744073709549072 ≤ c.toNat → c.toNat + 8 ≤ 18446744073709549424 →
        c.toNat ≠ 18446744073709549112 → c.toNat ≠ 18446744073709549128 →
        m2.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 h3 h4 => by
      rw [fk_rd k3 hlim (by decide) h1 (by simp only [BitVec.toNat_ofNat]; omega),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
          rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; have := c.isLt; omega)),
        fk_rd k2 hlim (by decide) h1 (by simp only [BitVec.toNat_ofNat]; omega),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
          rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; have := c.isLt; omega))]
    have hc4 := claim_fk (claim_fk (claim_fk (claim_fk hC2 (fk_set (d := 18446744073709549128#64) (v := R .x8) hlim
      (by decide)) n1 hlim (by decide) (by decide) (by decide) (by decide)) k2 n2 hlim (by decide) (by decide)
      (by decide) (by decide)) (fk_set (d := 18446744073709549112#64) (v := M.getMem (top + 18446744073709551504#64))
      hlim (by decide)) n3 hlim (by decide) (by decide) (by decide) (by decide)) k3 n4 hlim (by decide) (by decide)
      (by decide) (by decide)
    have h38 : m2.getMem (top + 18446744073709549128#64) = R .x8 := by
      rw [fk_rd k3 hlim (by decide) (by decide) (by decide), Transcript.getMem_setMem_off (by decide),
        fk_rd k2 hlim (by decide) (by decide) (by decide), MachineState.getMem_setMem_eq]
    obtain ⟨c, hb, hl, hc'⟩ := hS
    have hvs := vecOk_of (hV hc)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hvs
    refine hk _ _ ⟨rfl, rfl, by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact hF.1,
      by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact hF.2.2.2, hc4,
      by rw [rd 18446744073709549320#64 (by decide) (by decide) (by decide) (by decide)]; exact h23,
      by rw [rd 18446744073709549328#64 (by decide) (by decide) (by decide) (by decide)]; exact h22, ?_,
      ⟨c, ⟨hb.mono hn, hl, hc'⟩⟩,
      ⟨_, hvs.mono hn⟩, rfl, rfl, rfl, rfl, hv3, b3⟩
    rw [h38, rd _ (by decide) (by decide) (by decide) (by decide), rd _ (by decide) (by decide) (by decide)
      (by decide)]
    exact h8.imp id fun h => h.mono hn

/-- **The committed inputs** (label 441 to 512): the pack's `sumcheck`, the inputs' `open`, the row's copy, the
    slices' `next_scalars`, or an error's stores. -/
theorem p441 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needO needY needS : Nat} (hnC : 2544 + needC ≤ need) (hnO : 2544 + needO ≤ need)
    (hnY : 2544 + needY ≤ need) (hnS : 2544 + needS ≤ need)
    (hsc : Transcript.SumcheckT.specT env p L.sumcheck.idx needC) (hop : OpenT.specT env p L.«open».idx needO)
    (hmc : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needY)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needS)
    (hsf : inWindow (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo) (24 * 4) = true ∧
      (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo).toNat % 8 = 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hk : ∀ R M, I512 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1024, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I441 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 882, ret, top⟩ :: rest, R, M⟩ :=
  i441 env p i L hp hL hnC hsc hsf hstop hstk h16 hW hC hfin
    (i480 env p i L hp hL hnO hop hstop hstk h16 hW hC
      (i488 env p i L hp hL hnY hnS hmc hns hstop hstk h16 hW hC hfin hk))

end Rv64mc.Proof.Keccak.VerifyKeccakT
