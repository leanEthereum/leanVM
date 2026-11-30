/-
  Rv64mc.Proof.Keccak.VerifyKeccakB.Outputs

  `verify_keccak`'s no-abort parts after the layers (`VerifyKeccakT.Outputs` with the running bound and the shapes
  carried): the segments' dispatch (`p326B`: with `8 < depth ≤ 12` only the two-segment branch, `count = 1`, is
  reachable; the one-segment branch and the other counts are refuted), the committed outputs' `open` and
  `next_scalar` (`o371B`, the slot's `6` challenges from `open`'s second contract), the check (`o415B`), the outputs'
  point of `n + 9` elements (`o428B`), and `midB`, every part from label 214 to the inputs' `sumcheck` composed. The
  errors' stores go to the epilogue with `PostX` vacuous (`e404B`, `px_errA`).

  ## Main definitions

  * `OpPreM`, `OpPostM`, `CcPreM`, `CcPostB`, `J371B`, `K415B`

  ## Main results

  * `px_errA`, `op_sealedB`, `cc_sealedM`, `e404B`, `p326B`, `o371B`, `o415B`, `o428B`, `midB`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakB.Layers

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

/-- **`PostX` after an `Err`'s three stores into the result at `a`**, the tag first. -/
theorem px_errA {a u v : Word} (ha : a = regs .x10) (hC : Ctx env top regs m) :
    PostX regs (((M.setMem a 18446744073709551615#64).setMem (a + 8#64) u).setMem (a + 16#64) v) := by
  subst ha
  have hl := hC.wS.lt
  refine px_of ?_
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)),
    MachineState.getMem_setMem_eq]

/-- The committed outputs' `open` within `vkB`. -/
theorem kI_le (n d : Nat) : kI n d + bOp ≤ vkB n d := by
  unfold vkB kO kN kM kL kK kJ
  omega

/-- The outputs' `concat` within `vkB`. -/
theorem kJ_le (n d : Nat) : kJ n d + bCc (n + 9) 2 ≤ vkB n d := by
  unfold vkB kO kN kM kL kK
  omega

/-! ### The callees' sealed contracts with no abort -/

/-- `open`'s arguments with no abort, sealed: `OpPre`, `log_steps` and `depth` passed on, `first = count = 1`, the
    claim's shape, the heap's room for `bOp`, no ground challenge waiting. -/
@[irreducible] def OpPreM (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s c : Word)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  OpPre env ret top regs m s c r M' ∧ r .x12 = regs .x15 ∧ r .x13 = regs .x13 ∧ r .x15 = 1#64 ∧ r .x16 = 1#64 ∧
    ClaimOk M' (top + c) (nK regs) ∧ (env.next M').toNat + bOp ≤ env.heapEnd.toNat ∧ M'.getMem (regs .x11) = 0#64

/-- After `open` into `top + s` with no abort, sealed: `OpPost`, `NEXT` within `bOp`, and unless `Err` the slot's
    `6` challenges and no ground challenge waiting. -/
@[irreducible] def OpPostM (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  OpPost env ret top regs m s r M' r' m' ∧ (env.next m').toNat ≤ (env.next M').toNat + bOp ∧
    (m'.getMem (top + s) ≠ 18446744073709551615#64 →
      m'.getMem (top + s + 16#64) = 6#64 ∧ m'.getMem (regs .x11) = 0#64)

/-- **`open`'s contract with no abort at a call** (`OpW`), the result `top + s` and the claim `top + c` apart. -/
theorem op_sealedB {p : Lprog (Op Reg) Reg} {j needO : Nat} (hop : OpW env p j needO)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m) (h4 : 4 ≤ (regs .x15).toNat)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) {s c : Word} (hs1 : 18446744073709549072 ≤ s.toNat)
    (hs2 : s.toNat + 1064 ≤ 18446744073709551512) (hs8 : s.toNat % 8 = 0) (hc1 : 18446744073709549072 ≤ c.toNat)
    (hc2 : c.toNat + 88 ≤ 18446744073709551512) (hcs : c.toNat + 88 ≤ s.toNat ∨ s.toNat + 1064 ≤ c.toNat) :
    HoldsT env p j needO (OpPreM env ret top regs m s c) (OpPostM env ret top regs m s) OpenT.Out := by
  have hO := hC.tO
  have hsl := slot_eq hlim hs1
  have hcl := slot_eq hlim hc1
  refine Isa.TContract.mono hop (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold OpPreM OpPre at hcp
    obtain ⟨⟨e2, e10, e11, e14, hcl', hB⟩, e12, e13, e15, e16, hok, hfit, ht⟩ := hcp
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := top + s) (n := 1064) (by omega) (by omega)
    obtain ⟨-, hoc, hapc, -⟩ := frs hO hB hlim htop (a := top + c) (n := 88) (by omega) (by omega)
    unfold OpenB.PreB OpenT.PreT
    rw [e2, e10, e11, e14, e12, e13, e15, e16]
    refine ⟨⟨hB.2.1, hB.2.2.1.mono (by tn), hw, by rw [hsl]; omega, ho, hap1, hap2, hcl', hoc, hapc, ?_⟩, ht,
      sp_at hCB hC hB hlim, hCB.d1, hCB.d2, h4, by rw [hok.2.1]; unfold nK; omega, hok.2.2, by decide, hfit⟩
    unfold Apart; rw [hsl, hcl]; omega
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold OpPreM OpPre at hcp
    obtain ⟨⟨e2, e10, e11, -, -, hB⟩, -⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold OpPostM OpPost
    obtain ⟨⟨hPT, hX⟩, hn⟩ := hP
    unfold OpenT.PostT at hPT
    unfold OpenB.PostX at hX
    rw [e10, e11] at hPT hX
    obtain ⟨b, f⟩ := tr_post hO hB hlim hs1 hs2 hf hc hst e10 e11 hPT.1.1
    exact ⟨⟨b, f, hPT.2.2.2⟩, hn, hX⟩

/-- `concat`'s arguments with no abort, sealed: `CcPre` of two slices of `S` elements in all, the heap's room for
    `bCc S 2`. -/
@[irreducible] def CcPreM (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (S : Nat) (s a : Word)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  CcPre env ret top regs m s a r M' ∧ r .x12 = 2#64 ∧ Runtime.ConcatSliceET.lenSum M' (top + a) 2 = S ∧
    (env.next M').toNat + bCc S 2 ≤ env.heapEnd.toNat

/-- After `concat` into `top + s` with no abort, sealed: `VPost`, `NEXT` within `bCc S 2`, `S` elements. -/
@[irreducible] def CcPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (S : Nat) (s : Word)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  VPost env ret top regs m s r M' r' m' ∧ (env.next m').toNat ≤ (env.next M').toNat + bCc S 2 ∧
    (m'.getMem (top + s + 16#64)).toNat = S

/-- **`concat`'s contract with no abort at a call** (`CcW`) into `top + s` with the array at `top + a`. -/
theorem cc_sealedM {p : Lprog (Op Reg) Reg} {j needC : Nat} (hcc : CcW env p j needC) {S : Nat}
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) {s a : Word} (hs1 : 18446744073709549072 ≤ s.toNat)
    (hs2 : s.toNat + 24 ≤ 18446744073709551512) (hs8 : s.toNat % 8 = 0) (ha1 : 18446744073709549072 ≤ a.toNat)
    (ha2 : a.toNat + 48 ≤ 18446744073709551512) (ha8 : a.toNat % 8 = 0) :
    HoldsT env p j needC (CcPreM env ret top regs m S s a) (CcPostB env ret top regs m S s) SretVecOut := by
  have hO := hC.tO
  have hsl := slot_eq hlim hs1
  have hal' := slot_eq hlim ha1
  refine Isa.TContract.mono hcc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold CcPreM CcPre at hcp
    obtain ⟨⟨e2, e10, e11, hn0, hn3, hsl', hB⟩, e12, hS, hfit⟩ := hcp
    obtain ⟨hw, ho, -, -⟩ := frs hO hB hlim htop (a := top + s) (n := 24) (by omega) (by omega)
    obtain ⟨hwa, hoa, -, -⟩ := frs hO hB hlim htop (a := top + a) (n := 16 * (r .x12).toNat) (by omega)
      (by omega)
    unfold Runtime.ConcatSliceEB.PreB Runtime.ConcatSliceET.PreT SretPre
    rw [e2, e10, e11]
    refine ⟨⟨ho, hw, by rw [hsl]; omega, hn0, hoa, hwa, by rw [hal']; omega, hsl'⟩, ?_⟩
    unfold Fits Runtime.ConcatSliceEB.csBudget
    rw [e11, e12, show (2#64 : Word).toNat = 2 from rfl, hS]
    exact hfit
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold CcPreM CcPre at hcp
    obtain ⟨⟨e2, e10, e11, -, -, -, hB⟩, e12, hS, -⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold CcPostB VPost
    obtain ⟨hPT, hn⟩ := hP
    unfold Runtime.ConcatSliceET.PostT at hPT
    unfold Runtime.ConcatSliceEB.csBudget at hn
    rw [e11, e12, show (2#64 : Word).toNat = 2 from rfl, hS] at hn
    rw [e10, e11, e12, show (2#64 : Word).toNat = 2 from rfl, hS] at hPT
    obtain ⟨b, f⟩ := sret_post hO hB hlim hs1 hs2 hf hc hst e10 fun a h => h
    refine ⟨⟨b, f, hPT.1⟩, hn, ?_⟩
    rw [← Runtime.VecHdrT.vecLen_eq]
    exact hPT.2.1

/-! ### The errors' last stores -/

set_option rv_sym.heap true in
/-- **An error's last stores** (label 404): the payload at the result's `+ 8` or `+ 16`, then the tag; to the
    epilogue with `PostX` vacuous. -/
theorem e404B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, E404 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 808, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h14, hA, hB⟩
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  have hY := PLift.up h14
  clear hB h14
  rv_introT h2
  rv_symT hp stop [130] with [hlim, h16]
  all_goals rcases hY.down with h14 | h14 <;> rw [h14] <;> first
      | (rw [hA]; first
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).1
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).2
          | exact (res_dw hC hW (k := 16) (by decide) (by decide)).1
          | exact (res_dw hC hW (k := 16) (by decide) (by decide)).2)
      | exact hfin _ _ ⟨⟨rfl, errD hA hX.down hC hlim (by decide) _⟩, px_of (by rw [hA]; exact
          MachineState.getMem_setMem_eq)⟩

/-- At the outputs' `open` (label 371): `I326B`, the count `1` in `a6`. -/
def J371B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  I326B env ret top regs m R M ∧ R .x16 = 1#64

set_option rv_sym.heap true in
/-- **The segments' dispatch after the layers** (label 326): with `8 < depth ≤ 12`, two segments, so the count
    `1` and the outputs' `open` (label 371); the one-segment branch (`12 < depth`) and the counts of smaller depths
    refuted. -/
theorem p326B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hCB : CtxB env regs m)
    (h371 : ∀ R M, J371B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 742, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I326B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 652, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hc0 := hI.1.2.2.2.2.2.2.2.2.2.2.1.2.1
  have h2 := hI.1.1
  have h20 := hI.1.2.2.1
  have hd1 := hCB.d1
  have hd2 := hCB.d2
  have hX := PLift.up hI
  clear hI
  rv_introT h2
  rv_symT hp stop [742, 882]
  · exfalso
    have := BitVec.lt_def.1 hc
    rw [h20] at this
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this
    omega
  · exact h371 _ _ ⟨⟨⟨rfl, hX.down.1.2⟩, hX.down.2⟩, rfl⟩
  all_goals
    exfalso
    have := BitVec.le_def.1 hc_2
    rw [h20] at this
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this
    omega


/-- After the outputs' `open` and `next_scalar` (label 415): `K415`, `XK` within `kJ`, the last claim's shape, the
    slot's `6` challenges (`s0`). -/
def K415B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  K415 env ret top regs m R M ∧ XK env regs m (kJ (nK regs) (regs .x13).toNat) M ∧
    ClaimOk M (top + 18446744073709549312#64) (nK regs) ∧ (R .x8).toNat = 6

set_option rv_sym.heap true in
/-- **The outputs' `open` and `next_scalar`** (label 371 to 415) within `bOp`, or an error's stores. -/
theorem o371B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needO needN : Nat} (hnO : 2544 + needO ≤ need) (hnN : 2544 + needN ≤ need)
    (hop : OpW env p L.«open».idx needO) (hns : NxW env p L.nextScalar.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hk : ∀ R M, K415B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 830, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, J371B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 742, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h19, h20, h27, h4, hF, hC1, hC2, h23, h22, hB⟩, hx, hk1, hk2⟩, h16'⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hop' := op_sealedB (ret := ret) hop hC hCB h4 hlim hW.top_le h16 (s := 18446744073709550448#64)
    (c := 18446744073709549224#64) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hns' := ns_sealedB (ret := ret) hns hC hCB hlim hW.top_le h16 (s := 18446744073709550448#64) (by decide)
    (by decide) (by decide)
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x27 = regs .x11 ∧ R .x19 = regs .x15 ∧
    R .x20 = regs .x13 ∧ R .x16 = 1#64 := ⟨h2, h27, h19, h20, h16'⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hC1 (And.intro hC2 (And.intro hF (And.intro h23 (And.intro h22
    (And.intro hx (And.intro hk1 hk2))))))))
  clear hB h2 h27 hC1 hC2 hF h23 h22 hx hk1 hk2 h19 h20 h16'
  rv_introT hR
  rv_symT hp stop [830, 130, 808] with [hL, hlim, h16] using [hop', hns']
  · obtain ⟨hB, hC1, -, -, -, -, hx, hk1, -⟩ := hX.down
    unfold OpPreM OpPre
    exact ⟨⟨rfl, rfl, rfl, rfl, hC1, hB⟩, rfl, rfl, rfl, rfl, hk1, fit_at hx hCB (kI_le _ _), hx.2⟩
  all_goals unfold OpPostM OpPost at hret1_16
  all_goals have hA1 : MachineState.getMem m1 (top + 18446744073709549136#64) = regs .x10 :=
    (f2_fk hX.down.2.2.2.1 hret1_16.1.2.1 hlim (by decide)).1
  iterate 6 (rw [hA1]; first
          | exact (res_dw0 hC hW).1 | exact (res_dw0 hC hW).2
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).1
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).2
          | exact (res_dw hC hW (k := 16) (by decide) (by decide)).1
          | exact (res_dw hC hW (k := 16) (by decide) (by decide)).2)
  · exact hfin _ _ ⟨⟨rfl, errA hA1 hret1_16.1.1 hC hlim _ _⟩, px_errA hA1 hC⟩
  · unfold NsPreB TrPre
    have ht := (hret1_16.2.2 hc).2
    exact ⟨⟨rfl, rfl, rfl, hret1_16.1.1⟩, ht⟩
  all_goals unfold NsPostB NsPost at hret2_16
  all_goals have hA2 : MachineState.getMem m2 (top + 18446744073709549136#64) = regs .x10 :=
    (f2_fk (f2_fk hX.down.2.2.2.1 hret1_16.1.2.1 hlim (by decide)) hret2_16.1.2 hlim (by decide)).1
  all_goals first
    | (rw [hA2]; first
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).1
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).2)
    | (have hn0 : (env.next m).toNat ≤ env.heapEnd.toNat := by
          have := hX.down.1.1.1.1; have := hX.down.1.1.1.2.1; omega
       have hne := res_ne hC hn0 hlim (k := 8) (by decide) (c := 18446744073709549136#64) (by decide)
       obtain ⟨b, -⟩ := base_res (a := regs .x10 + BitVec.ofNat 64 8) (v := MachineState.getMem m2
         (top + 18446744073709550456#64)) hret2_16.1.1 hC hlim
         (by rw [toNat_add_ofNat (by have := hC.wS.lt; omega)]; omega)
         (by rw [toNat_add_ofNat (by have := hC.wS.lt; omega)]; omega)
       rw [hA2]
       refine e404B env p i L hp hlim h16 hW hC hfin _ _ ⟨rfl, .inr rfl, ?_, b⟩
       rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (Ne.symm hne)), hA2])
    | (have hn1 := hret1_14.1
       have hn2 := hret2_14.1
       have k1 := hret1_16.1.2.1
       have k2 := hret2_16.1.2
       have hv := vecOk_of (hret1_16.1.2.2 hc_1)
       have hs6 := (hret1_16.2.2 hc_1).1
       simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv hs6
       have hno := hret1_16.2.1
       have hn2' := hret2_16.2.1
       obtain ⟨-, hC1, hC2, hF, h23, h22, hx, -, hk2⟩ := hX.down
       refine hk _ _ ⟨⟨rfl, rfl, rfl, rfl, h4, f2_fk (f2_fk hF k1 hlim (by decide)) k2 hlim (by decide),
         claim_fk (claim_fk hC2 k1 hn1 hlim (by decide) (by decide) (by decide) (by decide)) k2 hn2 hlim
           (by decide) (by decide) (by decide) (by decide), ?_, ?_, ⟨_, hv.mono hn2⟩, hret2_16.1.1⟩,
         ⟨?_, hret2_16.2.2⟩, cok_fk (cok_fk hk2 k1 hlim (by decide) (by decide) (by decide) (by decide)) k2 hlim
           (by decide) (by decide) (by decide) (by decide), ?_⟩
       · rw [fk_rd (c := 18446744073709549320#64) k2 hlim (by decide) (by decide) (by decide),
           fk_rd (c := 18446744073709549320#64) k1 hlim (by decide) (by decide) (by decide)]
         exact h23
       · rw [fk_rd (c := 18446744073709549328#64) k2 hlim (by decide) (by decide) (by decide),
           fk_rd (c := 18446744073709549328#64) k1 hlim (by decide) (by decide) (by decide)]
         exact h22
       · have := hx.1
         unfold kJ
         omega
       · show (MachineState.getMem m1 (top + 18446744073709550464#64)).toNat = 6
         rw [hs6]; rfl)

set_option rv_sym.heap true in
/-- **The outputs' check** (label 415): when the transcript checks, `weights[0] * word` against the value (a
    mismatch to the error's stores, label 404); then label 428. -/
theorem o415B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 2544 + needM ≤ need)
    (hmul : Transcript.SumcheckRoundPolyB.MulW env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hk : ∀ R M, K415B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 856, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, K415B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 830, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h19, h20, h27, h4, hF, hC2, h23, h22, hS, hB⟩, hx, hk2, h8⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x27 = regs .x11 := ⟨h2, h27⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hwT := hB.2.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hC2 (And.intro h23 (And.intro h22 (And.intro hS
    (And.intro hx (And.intro hk2 h8))))))))
  clear hB h2 h27 hC2 hF h23 h22 hS hx hk2 h8
  rv_introT hR
  rv_symT hp stop [856, 808] with [hL, hlim, h16] using [hmul]
  · obtain ⟨b, hF, hC2, h23, h22, hS, hx, hk2, h8⟩ := hX.down
    exact hk _ _ ⟨⟨rfl, h19, h20, rfl, h4, hF, hC2, h23, h22, hS, b⟩, hx, hk2, h8⟩
  all_goals
    obtain ⟨b, hF, hC2, h23, h22, ⟨c, hS⟩, hx, hk2, h8⟩ := hX.down
    obtain ⟨b1, kk⟩ := base_none b hlim hret1_14 hret1_19 hret1_15 keep1_1
    have hn1 := hret1_14.1
    have fk0 : FK top (18446744073709550448#64) 0 M m1 := fk_none fun a h => kk a (.inr h)
    obtain ⟨hF', hC2', h23', h22'⟩ := k415_fk (s := 18446744073709550448#64) fk0 hn1 hlim (by decide) (by decide)
      ⟨hF, hC2, h23, h22⟩
  · exact e404B env p i L hp hlim h16 hW hC hfin _ _ ⟨rfl, .inl rfl, hF'.1, b1⟩
  · exact e404B env p i L hp hlim h16 hW hC hfin _ _ ⟨rfl, .inl rfl, hF'.1, b1⟩
  · refine hk _ _ ⟨⟨rfl, h19, h20, rfl, h4, hF', hC2', h23', h22', ⟨c, hS.mono hn1⟩, b1⟩, ⟨?_, ?_⟩,
      cok_fk hk2 fk0 hlim (by decide) (by decide) (by decide) (by decide), h8⟩
    · have := hx.1; have := hret1_18; omega
    · have ht := tag_lt hC b hlim
      have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by tn
      rw [hsp] at ht
      rw [kk _ ht]
      exact hx.2

set_option rv_sym.heap true in
/-- **The outputs' point** (label 428): `[instance, &slot].concat()` into `sp + 0x148`, of `n + 9` elements within
    `bCc (n + 9) 2`, to the inputs' `sumcheck` (label 441) with `I441B`. -/
theorem o428B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 2544 + needC ≤ need) (hcc : CcW env p L.concat.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hk : ∀ R M, I441B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 882, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, K415B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 856, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h19, h20, h27, h4, hF, hC2, h23, h22, hS, hB⟩, hx, hk2, h8⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hcc' := cc_sealedM (ret := ret) (S := nK regs + 9) hcc hC hlim hW.top_le h16 (s := 18446744073709549400#64)
    (a := 18446744073709550448#64) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x27 = regs .x11 ∧ R .x19 = regs .x15 := ⟨h2, h27, h19⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hc := k415_set (v := R .x8) (d := 18446744073709550472#64) hlim (by decide) (by decide)
    (k415_set (v := R .x18) (d := 18446744073709550464#64) hlim (by decide) (by decide)
    (k415_set (v := regs .x15) (d := 18446744073709550456#64) hlim (by decide) (by decide)
    (k415_set (v := M.getMem (top + 18446744073709549104#64)) (d := 18446744073709550448#64) hlim (by decide)
      (by decide)
    (k415_set (v := R .x13) (d := 18446744073709549144#64) hlim (by decide) (by decide) ⟨hF, hC2, h23, h22⟩))))
  have hkc := cok_set (v := R .x8) (d := 18446744073709550472#64) (cok_set (v := R .x18)
    (d := 18446744073709550464#64) (cok_set (v := regs .x15) (d := 18446744073709550456#64)
    (cok_set (v := M.getMem (top + 18446744073709549104#64)) (d := 18446744073709550448#64)
    (cok_set (v := R .x13) (d := 18446744073709549144#64) hk2 hlim (by decide) (by decide) (by decide) (by decide))
      hlim (by decide) (by decide) (by decide) (by decide)) hlim (by decide) (by decide) (by decide) (by decide))
      hlim (by decide) (by decide) (by decide) (by decide)) hlim (by decide) (by decide) (by decide) (by decide)
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hC2 (And.intro h23 (And.intro h22 (And.intro hS
    (And.intro hc (And.intro hx (And.intro hkc h8)))))))))
  clear hB h2 h27 h19 hC2 hF h23 h22 hS hc hx hkc hk2
  rv_introT hR
  rv_symT hp stop [882] with [hL, hlim, h16] using [hcc']
  all_goals obtain ⟨b, hF, hC2, h23, h22, ⟨c, hb, hl, -⟩, hc, hx, hkc, h8⟩ := hX.down
  · unfold CcPreM CcPre
    refine ⟨⟨rfl, rfl, rfl, by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; decide,
      by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; decide, fun k hk => ?_,
      bs_slot hC.tO hlim (by decide) (by decide)
      (bs_slot hC.tO hlim (by decide) (by decide) (bs_slot hC.tO hlim (by decide) (by decide)
      (bs_slot hC.tO hlim (by decide) (by decide) (bs_slot hC.tO hlim (by decide) (by decide) b))))⟩,
      by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte], ?_, ?_⟩
    · have hn : (env.next M).toNat ≤ (env.next ((((((M.setMem (top + 18446744073709549144#64) (R .x13)).setMem
          (top + 18446744073709550448#64) (M.getMem (top + 18446744073709549104#64))).setMem
          (top + 18446744073709550456#64) (regs .x15)).setMem (top + 18446744073709550464#64) (R .x18)).setMem
          (top + 18446744073709550472#64) (R .x8)))).toNat := by nxf; exact Nat.le_refl _
      have hsp : (top + 18446744073709549072#64).toNat ≤ top.toNat := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := top.isLt; omega
      obtain _ | _ | k := k
      · simp only [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen, Nat.reduceMul, Nat.reduceAdd]
        rdf
        rw [hF.2.2.1] at hn ⊢
        exact Multilinear.StackPointT.sliceT_of_own hC.sI hW.nextAddr_ge hW.heapEnd_le (by omega) hsp
          (by omega) (Nat.le_trans hn0 hn)
      · simp only [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen, Nat.reduceMul, Nat.reduceAdd]
        rdf
        exact Multilinear.StackPointT.sliceT_of_own (m := M) (top := top)
          (Multilinear.OwnSliceT.OwnSlice.of_bufT hb hl hnM) hW.nextAddr_ge hW.heapEnd_le hnM hsp (by omega) hn
      · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.toNat_ofNat] at hk
        omega
    · simp only [Runtime.ConcatSliceET.lenSum, Runtime.ConcatSliceET.slen, Nat.reduceMul, Nat.reduceAdd,
        Nat.zero_add]
      rdf
      unfold nK
      omega
    · nxf
      have := hx.1
      have := hCB.fit
      have := kJ_le (nK regs) (regs .x13).toNat
      omega
  · unfold CcPostB VPost at hret1_16
    obtain ⟨⟨b1, k1, hv⟩, hn1', hlen⟩ := hret1_16
    obtain ⟨hF', hC2', h23', h22'⟩ := k415_fk k1 hret1_14.1 hlim (by decide) (by decide) hc
    have hv' := vecOk_of hv
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv' hlen
    have ht : MachineState.getMem m1 (regs .x11) = 0#64 := by
      have bS := bs_slot hC.tO hlim (by decide) (by decide)
        (bs_slot hC.tO hlim (by decide) (by decide) (bs_slot hC.tO hlim (by decide) (by decide)
        (bs_slot hC.tO hlim (by decide) (by decide) (bs_slot hC.tO hlim (by decide) (by decide) b
          (c := 18446744073709549144#64) (v := R .x13)) (c := 18446744073709550448#64)
          (v := M.getMem (top + 18446744073709549104#64))) (c := 18446744073709550456#64) (v := regs .x15))
          (c := 18446744073709550464#64) (v := R .x18)) (c := 18446744073709550472#64) (v := R .x8)
      rw [keep1_2 _ (tag_lt hC bS hlim) fun h => tag_notIn (c := 18446744073709549400#64) (n := 24) hC b hlim
        (by decide) (by decide) h]
      simp (disch := decide) only [tag_store hC b hlim]
      exact hx.2
    refine hk _ _ ⟨⟨rfl, rfl, h20, hF.2.1, h4, hF', hC2', h23', h22', .inr hv', b1⟩, ⟨?_, ht⟩,
      cok_fk hkc k1 hlim (by decide) (by decide) (by decide) (by decide), .inr hlen⟩
    simp (disch := decide) only [next_slot hlim] at hn1'
    have := hx.1
    unfold kK
    omega

/-- **`verify_keccak` from `last` to the inputs' `sumcheck`** with no abort (labels 214 to 441): the committed
    outputs' `next_scalar`, the first claim and layer, the layers' loop, the committed outputs' `open`, check and
    point. -/
theorem midB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needK needV needO needM needC : Nat}
    (hnN : 2544 + needN ≤ need) (hnK : 2544 + needK ≤ need) (hnV : 2544 + needV ≤ need)
    (hnO : 2544 + needO ≤ need) (hnM : 2544 + needM ≤ need) (hnC : 2544 + needC ≤ need)
    (hns : NxW env p L.nextScalar.idx needN) (hek : OpenB.EkW env p L.eqKernel.idx needK)
    (hvl : VlW env p L.verifyLayer.idx needV) (hop : OpW env p L.«open».idx needO)
    (hmul : Transcript.SumcheckRoundPolyB.MulW env p L.mul.idx needM) (hcc : CcW env p L.concat.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (_hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, I441B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 882, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I214B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 428, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have h4 : 4 ≤ (regs .x15).toNat := hI.1.2.2.2.2.1
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have h742 := o371B env p i L hp hL hnO hnN hop hns hstk h16 hW hC hCB hfin
    (o415B env p i L hp hL hnM hmul hstk h16 hW hC hfin (o428B env p i L hp hL hnC hcc hstk h16 hW hC hCB hok))
  have hloop := loopB env p i L hp hL hnV hvl hstk h16 hW hC hCB h4 hfin (p326B env p i L hp hCB h742)
  exact p214B env p i L hp hL hnN hns hstk h16 hW hC hCB hfin
    (p231B env p i L hp hL hnK hnV hek hvl hstk h16 hW hC hCB
      (p264B env p i L hp hlim h16 hW hC hCB hfin fun R M h => hloop _ R M ⟨1#64, rfl, h⟩)) R M hI

end Rv64mc.Proof.Keccak.VerifyKeccakB

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakB.midB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakB.midB
