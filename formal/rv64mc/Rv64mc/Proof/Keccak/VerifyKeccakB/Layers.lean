/-
  Rv64mc.Proof.Keccak.VerifyKeccakB.Layers

  `verify_keccak`'s no-abort parts from `last` to the layers' end (`VerifyKeccakT.Layers` with the running bound and
  the claims' shapes carried): the committed outputs' `next_scalar` (`p214B`; the skip for one segment keeps
  `I214B`), `mu`'s `eq_kernel`, the first claim and the first `verify_layer` (`p231B`), the copy of its result
  into `sp + 0xf0` (`p264B`; the one-layer branch refuted by `8 < depth`), the layers' loop (`loopB`, `k` layers done
  within `kH n + k * vlB n`), ending at label 326 with `I326B`; the errors' stores (`e225B`, `e338B`, `e346B`) go to
  the epilogue with `PostX` vacuous. The callees' sealed contracts with no abort (`ns_sealedB`, `ek_sealedM`,
  `vl_sealedB`) carry, at the call, the heap's room for the callee's budget and the tag `0`, and after it, `NEXT`
  within that budget and what the callee's second contract gives.

  ## Main definitions

  * `NsPreB`, `NsPostB`, `EkPreM`, `EkPostB`, `VlPreB`, `VlPostB`, `J264B`, `L293B`

  ## Main results

  * `px_of`, `cok_fk`, `cok_set`, `fit_at`, `kG_le`, `kH_le`, `kL_le`, `inst_placed`
  * `ns_sealedB`, `ek_sealedM`, `vl_sealedB`, `e225B`, `e338B`, `e346B`, `p214B`, `p231B`, `p264B`, `loopB`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakB.Defs
import Rv64mc.Proof.Keccak.VerifyKeccakT.Outputs

namespace Rv64mc.Proof.Keccak.VerifyKeccakB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyLayerB (ClaimOk vlB)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState}

/-- **`PostX` of a result holding `Err`.** -/
theorem px_of (h : M.getMem (regs .x10) = 18446744073709551615#64) : PostX regs M := fun h' => absurd h h'

/-- **A frame claim's shape kept by a call** keeping its words (`FK`). -/
theorem cok_fk {s c : Word} {n k : Nat} (h : ClaimOk M (top + c) k) (hf : FK top s n M X)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hs : 18446744073709549072 ≤ s.toNat)
    (hc : 18446744073709549072 ≤ c.toNat) (hc2 : c.toNat + 72 ≤ 18446744073709551616)
    (hd : c.toNat + 72 ≤ s.toNat ∨ s.toNat + n ≤ c.toNat) : ClaimOk X (top + c) k := by
  obtain ⟨h1, h2, h3⟩ := h
  have r : ∀ j : Nat, j + 8 ≤ 72 → X.getMem (top + c + BitVec.ofNat 64 j) = M.getMem (top + c + BitVec.ofNat 64 j) :=
    fun j hj => by
      rw [add_off]
      exact fk_rd hf hlim hs (by rw [BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_ofNat]; omega)
  exact ⟨by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, r 16 (by omega)]; exact h1,
    by rw [show (40#64 : Word) = BitVec.ofNat 64 40 from rfl, r 40 (by omega)]; exact h2,
    by rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, r 64 (by omega)]; exact h3⟩

/-- **A frame claim's shape kept by a store into the frame** apart from its words. -/
theorem cok_set {c d v : Word} {k : Nat} (h : ClaimOk M (top + c) k)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hc : 18446744073709549072 ≤ c.toNat)
    (hc2 : c.toNat + 72 ≤ 18446744073709551616) (hd' : 18446744073709549072 ≤ d.toNat)
    (hd : c.toNat + 72 ≤ d.toNat ∨ d.toNat + 8 ≤ c.toNat) : ClaimOk (M.setMem (top + d) v) (top + c) k :=
  cok_fk h (fk_set hlim hd') hlim hd' hc hc2 hd

/-! ### The callees' sealed contracts with no abort -/

/-- `next_scalar`'s arguments with no abort, sealed: `TrPre`, no ground challenge waiting. -/
@[irreducible] def NsPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  TrPre env ret top regs m s r M' ∧ M'.getMem (regs .x11) = 0#64

/-- After `next_scalar` into `top + s` with no abort, sealed: `NsPost`, `NEXT` kept, no ground challenge waiting. -/
@[irreducible] def NsPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  NsPost env ret top regs m s r M' r' m' ∧ (env.next m').toNat ≤ (env.next M').toNat ∧
    m'.getMem (regs .x11) = 0#64

/-- **`next_scalar`'s contract with no abort at a call** into the slot `top + s` (`NxW`). -/
theorem ns_sealedB {p : Lprog (Op Reg) Reg} {j needS : Nat} (hns : NxW env p j needS)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) {s : Word} (hs1 : 18446744073709549072 ≤ s.toNat)
    (hs2 : s.toNat + 24 ≤ 18446744073709551512) (hs8 : s.toNat % 8 = 0) :
    HoldsT env p j needS (NsPreB env ret top regs m s) (NsPostB env ret top regs m s)
      (NextScalar.Out Layouts.ResultE.byteSize) := by
  have hO := hC.tO
  have hsl := slot_eq hlim hs1
  refine Isa.TContract.mono hns (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold NsPreB TrPre at hcp
    obtain ⟨⟨e2, e10, e11, hB⟩, ht⟩ := hcp
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := top + s) (n := 24) (by omega) (by omega)
    unfold Transcript.NextScalarB.PreBP Transcript.NextScalarB.PreB Transcript.NextScalarT.PreT
      Transcript.NextSafeT.PreT
    rw [e2, e10, e11]
    exact ⟨⟨⟨⟨hB.2.1, hB.2.2.1.mono (by tn), hw, by rw [hsl]; omega, hap1, hap2⟩, ho⟩, ht⟩,
      sp_at hCB hC hB hlim⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold NsPreB TrPre at hcp
    obtain ⟨⟨e2, e10, e11, hB⟩, -⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold NsPostB NsPost
    obtain ⟨⟨hPT, hG⟩, hn⟩ := hP
    unfold Transcript.NextScalarT.PostT Transcript.NextSafeT.PostT at hPT
    rw [e11] at hPT hG
    exact ⟨tr_post hO hB hlim hs1 (by omega) hf hc hst e10 e11 hPT.1.1, by omega, hG⟩

/-- `eq_kernel`'s arguments with no abort, sealed: `EkPre` of four coordinates, the heap's room for `bEq4`, the
    point `Placed`. -/
@[irreducible] def EkPreM (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  EkPre env ret top regs m s r M' ∧ r .x12 = 4#64 ∧ (env.next M').toNat + bEq4 ≤ env.heapEnd.toNat ∧
    Runtime.WinB.Placed env M' (r .x11) 64

/-- After `eq_kernel` of four coordinates into `top + s` with no abort, sealed: `VPost`, `NEXT` within `bEq4`, the
    kernel's `16` elements. -/
@[irreducible] def EkPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  VPost env ret top regs m s r M' r' m' ∧ (env.next m').toNat ≤ (env.next M').toNat + bEq4 ∧
    (m'.getMem (top + s + 16#64)).toNat = 16

/-- **`eq_kernel`'s contract with no abort at a call** into `top + s` (`OpenB.EkW`), four coordinates. -/
theorem ek_sealedM {p : Lprog (Op Reg) Reg} {j needK : Nat} (hek : OpenB.EkW env p j needK)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) {s : Word} (hs1 : 18446744073709549072 ≤ s.toNat)
    (hs2 : s.toNat + 24 ≤ 18446744073709551512) (hs8 : s.toNat % 8 = 0) :
    HoldsT env p j needK (EkPreM env ret top regs m s) (EkPostB env ret top regs m s)
      (Spec.Whir.SretOut Layouts.Vec.byteSize) := by
  have hO := hC.tO
  have hsl := slot_eq hlim hs1
  refine Isa.TContract.mono hek (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold EkPreM EkPre at hcp
    obtain ⟨⟨e2, e10, hsl', hB⟩, e12, hfit, hpl⟩ := hcp
    obtain ⟨hw, ho, -, -⟩ := frs hO hB hlim htop (a := top + s) (n := 24) (by omega) (by omega)
    unfold Multilinear.EqKernelT.PreT
    rw [e2, e10]
    refine ⟨⟨hw, by rw [hsl]; omega, ho, hsl'⟩, ?_, .inr ?_⟩
    · unfold Fits Multilinear.EqKernelB.eqBudget
      rw [e12]
      exact hfit
    · rw [e12]; exact hpl
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold EkPreM EkPre at hcp
    obtain ⟨⟨e2, e10, -, hB⟩, e12, -, -⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold EkPostB VPost
    obtain ⟨hPT, hn⟩ := hP
    unfold Multilinear.EqKernelT.PostT at hPT
    rw [e10] at hPT
    unfold Multilinear.EqKernelB.eqBudget at hn
    rw [e12] at hn hPT
    obtain ⟨b, f⟩ := sret_post hO hB hlim hs1 hs2 hf hc hst e10 fun a h => h
    refine ⟨⟨b, f, hPT.1⟩, hn, ?_⟩
    have hl := hPT.2.1
    rw [Runtime.VecHdrT.vecLen_eq] at hl
    rw [hl]
    decide

/-- `verify_layer`'s arguments with no abort, sealed: `VlPre`, `log_steps` and `depth` passed on, the step below
    `depth`, the claim of the shape `ClaimOk` with `n` points, the heap's room for `vlB n`, no ground challenge
    waiting. -/
@[irreducible] def VlPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s c : Word)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  VlPre env ret top regs m s c r M' ∧ r .x12 = regs .x15 ∧ r .x13 = regs .x13 ∧
    (r .x14).toNat < (regs .x13).toNat ∧ ClaimOk M' (top + c) (nK regs) ∧
    (env.next M').toNat + vlB (nK regs) ≤ env.heapEnd.toNat ∧ M'.getMem (regs .x11) = 0#64

/-- After `verify_layer` into `top + s` with no abort, sealed: `VlPost`, `NEXT` within `vlB n`, and unless `Err` the
    result of the shape `ClaimOk` with `n` points and no ground challenge waiting. -/
@[irreducible] def VlPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  VlPost env ret top regs m s r M' r' m' ∧ (env.next m').toNat ≤ (env.next M').toNat + vlB (nK regs) ∧
    (m'.getMem (top + s) ≠ 18446744073709551615#64 →
      ClaimOk m' (top + s) (nK regs) ∧ m'.getMem (regs .x11) = 0#64)

/-- **`verify_layer`'s contract with no abort at a call** (`VlW`), the result `top + s` and the claim `top + c`
    apart. -/
theorem vl_sealedB {p : Lprog (Op Reg) Reg} {j needV : Nat} (hvl : VlW env p j needV)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m) (h4 : 4 ≤ (regs .x15).toNat)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) {s c : Word} (hs1 : 18446744073709549072 ≤ s.toNat)
    (hs2 : s.toNat + 88 ≤ 18446744073709551512) (hs8 : s.toNat % 8 = 0) (hc1 : 18446744073709549072 ≤ c.toNat)
    (hc2 : c.toNat + 88 ≤ 18446744073709551512) (hcs : c.toNat + 88 ≤ s.toNat ∨ s.toNat + 88 ≤ c.toNat) :
    HoldsT env p j needV (VlPreB env ret top regs m s c) (VlPostB env ret top regs m s) VerifyLayerT.Out := by
  have hO := hC.tO
  have hsl := slot_eq hlim hs1
  have hcl := slot_eq hlim hc1
  refine Isa.TContract.mono hvl (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold VlPreB VlPre at hcp
    obtain ⟨⟨e2, e10, e11, e15, hcl', hB⟩, e12, e13, h14, hok, hfit, ht⟩ := hcp
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := top + s) (n := 88) (by omega) (by omega)
    obtain ⟨-, hoc, hapc, -⟩ := frs hO hB hlim htop (a := top + c) (n := 88) (by omega) (by omega)
    unfold VerifyLayerB.PreB VerifyLayerT.PreT
    rw [e2, e10, e11, e15, e12, e13]
    refine ⟨⟨hB.2.1, hB.2.2.1.mono (by tn), hw, by rw [hsl]; omega, ho, hap1, hap2, hcl', hoc, hapc, ?_⟩, ht,
      sp_at hCB hC hB hlim, hCB.d1, hCB.d2, h14, h4, hok, ?_⟩
    · unfold Apart; rw [hsl, hcl]; omega
    · unfold Fits VerifyLayerB.vlBudget VerifyLayerB.nP
      rw [e15, hok.2.1]
      exact hfit
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold VlPreB VlPre at hcp
    obtain ⟨⟨e2, e10, e11, e15, -, hB⟩, -, -, -, hok, -, -⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold VlPostB VlPost
    obtain ⟨⟨hPT, hX⟩, hn⟩ := hP
    unfold VerifyLayerT.PostT at hPT
    unfold VerifyLayerB.PostX at hX
    unfold VerifyLayerB.vlBudget VerifyLayerB.nP at hn
    rw [e10, e11] at hPT
    rw [e10, e11, VerifyLayerB.nP, e15, hok.2.1] at hX
    rw [e15, hok.2.1] at hn
    obtain ⟨b, f⟩ := tr_post hO hB hlim hs1 hs2 hf hc hst e10 e11 hPT.1.1
    exact ⟨⟨b, f, hPT.2.2.2⟩, hn, hX⟩

/-! ### The errors' stores -/

set_option rv_sym.heap true in
/-- **`next_scalar`'s `Err` into the result** (label 225), to the epilogue with `PostX` vacuous. -/
theorem e225B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (R .x2 = top + 18446744073709549072#64 ∧ R .x10 = 18446744073709551615#64 ∧ R .x11 = regs .x10) ∧
      BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 450, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB
  rv_introT hR
  rv_symT hp stop [130] with [hlim]
  have hl := hC.wS.lt
  refine hfin _ _ ⟨⟨rfl, ly_err3 hX.down hC hlim _ _⟩, px_of ?_⟩
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)),
    MachineState.getMem_setMem_eq]

set_option rv_sym.heap true in
/-- **`verify_layer`'s first `Err` into the result** (label 338), to the epilogue with `PostX` vacuous. -/
theorem e338B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (R .x2 = top + 18446744073709549072#64 ∧ R .x11 = 18446744073709551615#64 ∧ R .x10 = regs .x10) ∧
      BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 676, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB
  rv_introT hR
  rv_symT hp stop [130] with [hlim]
  have hl := hC.wS.lt
  refine hfin _ _ ⟨⟨rfl, ly_err3 hX.down hC hlim _ _⟩, px_of ?_⟩
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)),
    MachineState.getMem_setMem_eq]

set_option rv_sym.heap true in
/-- **A later `verify_layer`'s `Err` into the result** (label 346), to the epilogue with `PostX` vacuous. -/
theorem e346B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (R .x2 = top + 18446744073709549072#64 ∧ R .x12 = 18446744073709551615#64 ∧ R .x13 = regs .x10) ∧
      BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 692, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB
  rv_introT hR
  rv_symT hp stop [130] with [hlim]
  have hl := hC.wS.lt
  refine hfin _ _ ⟨⟨rfl, ly_err3 hX.down hC hlim _ _⟩, px_of ?_⟩
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)),
    MachineState.getMem_setMem_eq]

/-! ### The committed outputs' `next_scalar` -/

set_option rv_sym.heap true in
/-- **The committed outputs' `next_scalar`** (label 214) into `sp + 0x560`, skipped when `12 < depth` (the
    skip keeps `I214B`), its `Err` to `e225B`, else label 231 with `I214B`. -/
theorem p214B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 2544 + needN ≤ need) (hns : NxW env p L.nextScalar.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, I214B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 462, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I214B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 428, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h19, h20, h27, h4, hF, hV, hW8, hB⟩, hx, hpl, h21⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hns' := ns_sealedB (ret := ret) (s := 18446744073709550448#64) hns hC hCB hlim hW.top_le h16
    (by decide) (by decide) (by decide)
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧
    R .x27 = regs .x11 := ⟨h2, h19, h20, h27⟩
  have hd2 := hCB.d2
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hV (And.intro hW8 (And.intro hx hpl)))))
  clear hB hF hV hW8 h2 h19 h20 h27 hx hpl
  rv_introT hR
  rv_symT hp stop [450, 462] with [hL, hlim] using [hns']
  · obtain ⟨hB, hF, hV, hW8, hx, hpl⟩ := hX.down
    exact hok _ _ ⟨⟨rfl, rfl, rfl, rfl, h4, hF, hV, hW8, hB⟩, hx, hpl, h21⟩
  · unfold NsPreB TrPre; exact ⟨⟨rfl, rfl, rfl, hX.down.1⟩, hX.down.2.2.2.2.1.2⟩
  all_goals
    unfold NsPostB NsPost at hret1_16
    obtain ⟨⟨b1, f1⟩, hn1', ht1⟩ := hret1_16
    obtain ⟨-, hF, hV, hW8, hx, hpl⟩ := hX.down
    have hn1 := hret1_14.1
  · refine hok _ _ ⟨⟨rfl, rfl, rfl, rfl, h4, ly_f2_fk hF f1 hlim (by decide),
      ly_vec_fk hV f1 hn1 hlim (by decide) (by decide) (by decide) (by decide), ?_, b1⟩,
      ⟨by have := hx.1; omega, ht1⟩, ?_, h21⟩
    · rw [fk_rd (c := 18446744073709549096#64) f1 hlim (by decide) (by decide) (by decide)]
      exact hW8.mono hn1
    · rw [fk_rd (c := 18446744073709549192#64) f1 hlim (by decide) (by decide) (by decide)]
      exact hpl
  · refine e225B env p i L hp hlim hW hC hfin _ _ ⟨⟨rfl, rfl, ?_⟩, b1⟩
    rw [fk_rd (c := 18446744073709549136#64) f1 hlim (by decide) (by decide) (by decide)]
    exact hF.1

/-! ### Bounds, the first claim and the first layer -/

/-- The heap's room for `b` bytes at a memory within `c` of the entry's `NEXT`, `c + b` within `vkB`. -/
theorem fit_at {c b : Nat} (hx : XK env regs m c M) (hCB : CtxB env regs m)
    (h : c + b ≤ vkB (nK regs) (regs .x13).toNat) : (env.next M).toNat + b ≤ env.heapEnd.toNat := by
  have := hx.1
  have := hCB.fit
  omega

/-- `mu`'s `eq_kernel` within `vkB`. -/
theorem kG_le (n d : Nat) : kG n + bEq4 ≤ vkB n d := by
  unfold vkB kO kN kM kL kK kJ kI kH
  omega

/-- The first layer within `vkB`. -/
theorem kH_le {n d : Nat} (hd : 1 ≤ d) : kH n + vlB n ≤ vkB n d := by
  have : vlB n ≤ d * vlB n := Nat.le_mul_of_pos_left _ hd
  unfold vkB kO kN kM kL kK kJ kI
  omega

/-- The bound before the layer `k + 1` and its budget within `vkB`, `k + 1 ≤ d`. -/
theorem kL_le {n d k : Nat} (hk : k + 1 ≤ d) : kH n + k * vlB n + vlB n ≤ vkB n d := by
  have : (k + 1) * vlB n ≤ d * vlB n := Nat.mul_le_mul_right _ hk
  rw [Nat.succ_mul] at this
  unfold vkB kO kN kM kL kK kJ kI
  omega

/-- `instance`'s first four elements `Placed`. -/
theorem inst_placed (hC : Ctx env top regs m) (h4 : 4 ≤ (regs .x15).toNat)
    (hn : (env.next m).toNat ≤ (env.next M).toNat) (hlim : env.stackLimit.toNat ≤ top.toNat) :
    Runtime.WinB.Placed env M (regs .x14) 64 := by
  rcases hC.sI with h | ⟨⟨ho, -⟩, -, -⟩
  · omega
  · rcases ho with h | h
    · exact .inl (by omega)
    · exact .inr (by omega)

/-- After the first `verify_layer` (label 264): `J264`, `NEXT` within `kH n + vlB n`, the first claim's shape, and
    unless `Err` the result's (at `sp + 0x560`) with no ground challenge waiting. -/
def J264B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  J264 env ret top regs m R M ∧ (env.next M).toNat ≤ (env.next m).toNat + (kH (nK regs) + vlB (nK regs)) ∧
    ClaimOk M (top + 18446744073709549224#64) (nK regs) ∧
    (M.getMem (top + 18446744073709550448#64) ≠ 18446744073709551615#64 →
      ClaimOk M (top + 18446744073709550448#64) (nK regs) ∧ M.getMem (regs .x11) = 0#64)

set_option hygiene false in
/-- `BaseM` across a chain of stores into the frame below the slots. -/
local macro "bmf" : tactic => `(tactic| repeat (refine bs_slot hC.tO hlim (by decide) (by decide) ?_))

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

set_option hygiene false in
/-- The first claim's shape at `sp + 0x98` through its stores (`hlen`, `hpl`, `h21`: its three lengths). -/
local macro "cok0" : tactic => `(tactic| (
  simp only [ClaimOk, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨?_, ?_, ?_⟩ <;> rdf
  · exact hlen
  · first
    | exact hpl
    | (rw [fk_rd (c := 18446744073709549192#64) f1 hlim (by decide) (by decide) (by decide)]; exact hpl)
  · exact h21))

set_option rv_sym.heap true in
/-- **`mu`'s `eq_kernel`, the first claim and the first `verify_layer`** (label 231): `eq_kernel(&instance[..4])`
    into `sp + 0x560` within `bEq4`, the claim into `sp + 0x98` of the shape `ClaimOk`, `verify_layer` on it into
    `sp + 0x560` within `vlB n`, to label 264 with `J264B`. -/
theorem p231B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needK needV : Nat} (hnK : 2544 + needK ≤ need) (hnV : 2544 + needV ≤ need)
    (hek : OpenB.EkW env p L.eqKernel.idx needK) (hvl : VlW env p L.verifyLayer.idx needV)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hok : ∀ R M, J264B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 528, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I214B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 462, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h19, h20, h27, h4, hF, hV, hW8, hB⟩, hx, hpl, h21⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hek' := ek_sealedM (ret := ret) (s := 18446744073709550448#64) hek hC hlim htop h16 (by decide)
    (by decide) (by decide)
  have hvl' := vl_sealedB (ret := ret) (s := 18446744073709550448#64) (c := 18446744073709549224#64) hvl hC hCB h4
    hlim htop h16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧
    R .x27 = regs .x11 := ⟨h2, h19, h20, h27⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hV (And.intro hW8 (And.intro hx hpl)))))
  clear hB hF hV hW8 h2 h19 h20 h27 hx hpl
  rv_introT hR
  rv_symT hp stop [528] with [hL, hlim] using [hek', hvl']
  · obtain ⟨hB, hF, -, -, hx, -⟩ := hX.down
    unfold EkPreM EkPre
    refine ⟨⟨rfl, rfl, ?_, hB⟩, rfl, fit_at hx hCB (kG_le _ _), ?_⟩
    · rw [hF.2.2.1]
      exact ly_inst4 hC h4
    · rw [hF.2.2.1]
      exact inst_placed hC h4 hn0 (by omega)
  all_goals
    unfold EkPostB VPost at hret1_16
    obtain ⟨⟨b1, f1, hmu⟩, hnk, hlen⟩ := hret1_16
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hlen
    obtain ⟨hB, hF, hV, hW8, hx, hpl⟩ := hX.down
    have hn1 := hret1_14.1
    have hmuOk := vecOk_of hmu
    have hptOk := vecOk_of hV
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmuOk hptOk
    have ht1 : MachineState.getMem m1 (regs .x11) = 0#64 :=
      (keep1_2 _ (tag_lt hC hB hlim) fun h => tag_notIn (c := 18446744073709550448#64) (n := 24) hC hB hlim
        (by decide) (by decide) h).trans hx.2
  · unfold VlPreB VlPre
    refine ⟨⟨rfl, rfl, rfl, rfl, ?_, by bmf; exact b1⟩, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · claim0
    · show (0#64 : Word).toNat < _
      have := hCB.d1
      simp only [BitVec.toNat_ofNat]
      omega
    · cok0
    · nxf
      have := hx.1
      have := kH_le (n := nK regs) (d := (regs .x13).toNat) (by have := hCB.d1; omega)
      have := hCB.fit
      have e : kH (nK regs) = kG (nK regs) + bEq4 := rfl
      omega
    · simp (disch := decide) only [tag_store hC hB hlim]
      exact ht1
  · unfold VlPostB VlPost at hret2_16
    obtain ⟨⟨b2, f2, hcl⟩, hn2', hok2⟩ := hret2_16
    have hn2 := hret2_14.1
    refine hok _ _ ⟨⟨rfl, rfl, rfl, rfl, h4, ly_f2_fk ?_ f2 hlim (by decide),
      ly_claim_fk (by claim0) f2 hn2 hlim (by decide) (by decide) (by decide) (by decide), hcl, b2⟩, ?_,
      cok_fk (by cok0) f2 hlim (by decide) (by decide) (by decide) (by decide), hok2⟩
    · obtain ⟨g1, g2, g3, g4⟩ := hF
      refine ⟨?_, ?_, ?_, ?_⟩
      · rdf; rw [fk_rd (c := 18446744073709549136#64) f1 hlim (by decide) (by decide) (by decide)]; exact g1
      · rdf; rw [fk_rd (c := 18446744073709549128#64) f1 hlim (by decide) (by decide) (by decide)]; exact g2
      · rdf; rw [fk_rd (c := 18446744073709549104#64) f1 hlim (by decide) (by decide) (by decide)]; exact g3
      · rdf; rw [fk_rd (c := 18446744073709549088#64) f1 hlim (by decide) (by decide) (by decide)]; exact g4
    · simp (disch := decide) only [next_slot hlim] at hn2'
      have := hx.1
      unfold kH
      omega

/-! ### The layers' loop -/

/-- The layers' loop head (label 293), `k` layers done: `L293`, `XK` within `kH n + k * vlB n`, both claims' shapes. -/
def L293B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  L293 env ret top regs m k R M ∧ XK env regs m (kH (nK regs) + k.toNat * vlB (nK regs)) M ∧
    ClaimOk M (top + 18446744073709549224#64) (nK regs) ∧ ClaimOk M (top + 18446744073709549312#64) (nK regs)

set_option hygiene false in
/-- The claim copied from `sp + 0x560` to `sp + 0xf0` `ClaimT` (`hc1`: the source's at the copy's memory). -/
local macro "claimC" : tactic => `(tactic| (
  have hA := vecOk_of hc1.2.2.1
  have hB' := vecOk_of hc1.2.2.2.1
  have hC' := vecOk_of hc1.2.2.2.2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hA hB' hC'
  simp only [VerifyLayerT.ClaimT, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨(ly_win (n := 88) hlim htop h16 (by decide) (by decide) (by decide)).1,
    (ly_win (n := 88) hlim htop h16 (by decide) (by decide) (by decide)).2,
    vecT_of (ly_win (n := 24) hlim htop h16 (by decide) (by decide) (by decide)).1
      (ly_win (n := 24) hlim htop h16 (by decide) (by decide) (by decide)).2 (by rdf) (by rdf) (by rdf)
      (hA.mono (by nxf; exact le_refl _)),
    vecT_of (ly_win (n := 24) hlim htop h16 (by decide) (by decide) (by decide)).1
      (ly_win (n := 24) hlim htop h16 (by decide) (by decide) (by decide)).2 (by rdf) (by rdf) (by rdf)
      (hB'.mono (by nxf; exact le_refl _)),
    vecT_of (ly_win (n := 24) hlim htop h16 (by decide) (by decide) (by decide)).1
      (ly_win (n := 24) hlim htop h16 (by decide) (by decide) (by decide)).2 (by rdf) (by rdf) (by rdf)
      (hC'.mono (by nxf; exact le_refl _))⟩))

set_option hygiene false in
/-- The copied claim's shape at `sp + 0xf0` (`hk1`: the source's at `sp + 0x560`). -/
local macro "cokC" : tactic => `(tactic| (
  obtain ⟨c1, c2, c3⟩ := hk1
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at c1 c2 c3
  simp only [ClaimOk, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨?_, ?_, ?_⟩ <;> rdf
  · exact c1
  · exact c2
  · exact c3))

set_option hygiene false in
/-- The first claim (`ClaimT` and its shape) kept through the eleven stores of a claim's copy into `sp + 0xf0`. -/
local macro "claimK" : tactic => `(tactic| (
  iterate 11 (refine ly_claim_slot ?_ hlim (by decide) (by decide) (by decide) (by decide))))

set_option hygiene false in
/-- The first claim's shape kept through the eleven stores of the copy. -/
local macro "cokK" : tactic => `(tactic| (
  iterate 11 (refine cok_set ?_ hlim (by decide) (by decide) (by decide) (by decide))))

set_option hygiene false in
/-- `F2` read through stores into the frame from `sp + 0xf0` on. -/
local macro "f2K" : tactic => `(tactic| (
  obtain ⟨g1, g2, g3, g4⟩ := hF
  exact ⟨by rdf; exact g1, by rdf; exact g2, by rdf; exact g3, by rdf; exact g4⟩))

set_option hygiene false in
/-- `XK` through the copy's stores (`hn`: `NEXT`'s bound, `ht`: the tag at the copy's memory). -/
local macro "xkC" : tactic => `(tactic| (
  refine ⟨?_, ?_⟩
  · nxf; omega
  · simp (disch := decide) only [tag_store hC hB hlim]; exact ht))

set_option rv_sym.heap true in
/-- **The first layer's result into `sp + 0xf0`** (label 264): its `Err` to `e338B`, else the copy, then the
    layers' loop head (label 293) with step `1`; the one-layer branch (label 370) refuted by `8 < depth`. -/
theorem p264B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + 2544 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hloop : ∀ R M, L293B env ret top regs m 1#64 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 586, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, J264B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 528, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h19, h20, h27, h4, hF, hc0, hcl, hB⟩, hn, hk0, hkl⟩
  have hlim := hstk
  have htop := hW.top_le
  have hd1 := hCB.d1
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧
    R .x27 = regs .x11 := ⟨h2, h19, h20, h27⟩
  have hc00 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hc0 (And.intro hcl (And.intro hk0 hkl)))))
  clear hB hF hc0 hcl h2 h19 h20 h27 hk0 hkl
  rv_introT hR
  rv_symT hp stop [676, 586, 740] with [hlim]
  · obtain ⟨hB, hF, -, -, -, -⟩ := hX.down
    exact e338B env p i L hp hlim hW hC hfin _ _ ⟨⟨rfl, rfl, hF.1⟩, hB⟩
  · exfalso
    have := BitVec.le_def.1 hc
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this
    omega
  · obtain ⟨hB, hF, hc0, hcl, hk0, hkl⟩ := hX.down
    have hc1 := hcl hc_1
    obtain ⟨hk1, ht⟩ := hkl hc_1
    refine hloop _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, BitVec.lt_def.mp hc, h4, by f2K,
      by claimK; exact hc0, by claimC, by rdf; exact rfl, by rdf; exact rfl, by bmf; exact hB⟩, ?_,
      by cokK; exact hk0, by cokC⟩
    have e1 : (1#64 : Word).toNat * vlB (nK regs) = vlB (nK regs) := by
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.one_mul]
    rw [e1]
    xkC

set_option hygiene false in
/-- `F2` read through stores into the frame from `sp + 0xf0` on and through a call's `FK` (`f1`) at `sp + 0x560`. -/
local macro "f2KF" : tactic => `(tactic| (
  obtain ⟨g1, g2, g3, g4⟩ := hF
  exact ⟨by rdf; rw [fk_rd (c := 18446744073709549136#64) f1 hlim (by decide) (by decide) (by decide)]; exact g1,
    by rdf; rw [fk_rd (c := 18446744073709549128#64) f1 hlim (by decide) (by decide) (by decide)]; exact g2,
    by rdf; rw [fk_rd (c := 18446744073709549104#64) f1 hlim (by decide) (by decide) (by decide)]; exact g3,
    by rdf; rw [fk_rd (c := 18446744073709549088#64) f1 hlim (by decide) (by decide) (by decide)]; exact g4⟩))

set_option rv_sym.heap true in
/-- **The layers' loop** (label 293), measure `depth - k`: `verify_layer(step k)` on the claim at `sp + 0xf0` into
    `sp + 0x560` within `vlB n`, its `Err` to `e346B`, else its result copied into `sp + 0xf0`, then the head with
    `k + 1` or, at `depth` (the `ne x20 x26` test), label 326 with `I326B`. -/
theorem loopB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needV : Nat} (hnV : 2544 + needV ≤ need) (hvl : VlW env p L.verifyLayer.idx needV)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m) (h4 : 4 ≤ (regs .x15).toNat)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hout : ∀ R M, I326B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 652, ret, top⟩ :: rest, R, M⟩) :
    ∀ n R M, (∃ k, (regs .x13).toNat - k.toNat = n ∧ L293B env ret top regs m k R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 586, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hvl' := vl_sealedB (ret := ret) (s := 18446744073709550448#64) (c := 18446744073709549312#64) hvl hC hCB h4
    hlim htop h16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine Total.loop (I := rvIsa) _ fun n R M ⟨k, hkn, ⟨hI, hx, hk0, hkf⟩⟩ ih => ?_
  obtain ⟨h2, h19, h20, h27, h8, h18, h21, h26, hk, -, hF, hc0, hcf, h23, h22, hB⟩ := hI
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧
    R .x27 = regs .x11 ∧ R .x8 = top + 18446744073709549336#64 ∧ R .x18 = top + 18446744073709550472#64 ∧
    R .x21 = 18446744073709551615#64 ∧ R .x26 = k := ⟨h2, h19, h20, h27, h8, h18, h21, h26⟩
  have hc00 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hc0 (And.intro hcf (And.intro hx (And.intro hk0
    hkf))))))
  clear hB hF hc0 hcf h2 h19 h20 h27 h8 h18 h21 h26 h23 h22 hx hk0 hkf
  rv_introT hR
  rv_symT hp stop [692, 652] with [hL, hlim] using [hvl']
  · obtain ⟨hB, -, -, hcf, hx, -, hkf⟩ := hX.down
    unfold VlPreB VlPre
    exact ⟨⟨rfl, rfl, rfl, rfl, hcf, hB⟩, rfl, rfl, hk, hkf, fit_at hx hCB (kL_le hk), hx.2⟩
  all_goals
    unfold VlPostB VlPost at hret1_16
    obtain ⟨⟨b1, f1, hcl⟩, hn1', hkl⟩ := hret1_16
    obtain ⟨-, hF, hc0, -, hx, hk0, -⟩ := hX.down
    have hn1 := hret1_14.1
  · refine e346B env p i L hp hlim hW hC hfin _ _ ⟨⟨rfl, rfl, ?_⟩, b1⟩
    rw [fk_rd (c := 18446744073709549136#64) f1 hlim (by decide) (by decide) (by decide)]
    exact hF.1
  all_goals
    have hc1 := hcl hc_1
    obtain ⟨hk1, ht⟩ := hkl hc_1
    have hc0' := ly_claim_fk hc0 f1 hn1 hlim (by decide) (by decide) (by decide) (by decide)
    have hk0' := cok_fk hk0 f1 hlim (by decide) (by decide) (by decide) (by decide)
    have hnx := hx.1
    clear hc0 hk0
  · obtain ⟨e1, e2⟩ := ly_step hk hc
    refine ih _ _ _ (by rw [e1]; omega) ⟨k + 1#64, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, e2, h4, by f2KF,
      by claimK; exact hc0', by claimC, by rdf; exact rfl, by rdf; exact rfl, by bmf; exact b1⟩, ?_,
      by cokK; exact hk0', by cokC⟩
    rw [e1, Nat.succ_mul]
    have hB := b1
    xkC
  · have ed : (regs .x13).toNat = k.toNat + 1 := by
      have e := congrArg BitVec.toNat hc
      rw [toNat_add_ofNat (by have := (regs .x13).isLt; omega)] at e
      exact e
    refine hout _ _ ⟨⟨rfl, rfl, rfl, rfl, h4, by f2KF, by claimK; exact hc0', by claimC, by rdf; exact rfl,
      by rdf; exact rfl, by bmf; exact b1⟩, ?_, by cokK; exact hk0', by cokC⟩
    have e3 : kI (nK regs) (regs .x13).toNat = kH (nK regs) + k.toNat * vlB (nK regs) + vlB (nK regs) := by
      unfold kI; rw [ed, Nat.succ_mul]; omega
    rw [e3]
    have hB := b1
    xkC

end Rv64mc.Proof.Keccak.VerifyKeccakB
