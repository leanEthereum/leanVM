/-
  Rv64mc.Proof.Keccak.VerifyKeccakB.Inputs

  `verify_keccak`'s parts at the committed inputs with no abort (`VerifyKeccakT.Inputs`'s with `XK` and the lengths
  the tail reads): the pack's `sumcheck` (`i441B`, label 441 to 480; the depth's ladder takes the two segments' arm,
  `8 < depth ≤ 12`), the inputs' `open` (`i480B`, to 488), the row's copy and the slices' `next_scalars` (`i488B`,
  to 512, with `I512B`), and the error exits with `PostX` vacuous.

  ## Main definitions

  * `OutLen`, `J480B`, `J488B`

  ## Main results

  * `fitK`, `le_kL`, `le_kM`, `le_kN`, `le_kO`, `clok_keep`, `clok_fk`, `outLen_fk`, `postX_err`, `errA_tag`,
    `i441B`, `i480B`, `e537B`, `i488B`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakB.TailCalls

namespace Rv64mc.Proof.Keccak.VerifyKeccakB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyLayerB (ClaimOk vlB)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState}

/-! ### The budget's room and the carried facts -/

/-- A running bound within `vkB` has room below the heap's end. -/
theorem fitK (hCB : CtxB env regs m) {c : Nat} (h : c ≤ vkB (nK regs) (regs .x13).toNat) :
    (env.next m).toNat + c ≤ env.heapEnd.toNat := by
  have := hCB.fit; omega

theorem le_kL (n d : Nat) : kL n d ≤ vkB n d := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -, -, -, h'⟩ := k_vals n d
  rw [h, h']; generalize d * vlB n = W; omega

theorem le_kM (n d : Nat) : kM n d ≤ vkB n d := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -, -, h'⟩ := k_vals n d
  rw [h, h']; generalize d * vlB n = W; omega

theorem le_kN (n d : Nat) : kN n d ≤ vkB n d := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -, h'⟩ := k_vals n d
  rw [h, h']; generalize d * vlB n = W; omega

theorem le_kO (n d : Nat) : kO n d ≤ vkB n d := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, h'⟩ := k_vals n d
  rw [h, h']; generalize d * vlB n = W; omega

/-- The outputs' point, unless `None` (`x`, the capacity, `-1`), of `n + 9` elements (its length at `sp + 0x158`). -/
def OutLen (regs : Reg → Word) (top x : Word) (M : MachineState) : Prop :=
  x = 18446744073709551615#64 ∨ (M.getMem (top + 18446744073709549416#64)).toNat = nK regs + 9

/-- **The last claim's shape kept** when its three lengths read as before. -/
theorem clok_keep {n : Nat} (h : ClaimOk M (top + 18446744073709549312#64) n)
    (h1 : X.getMem (top + 18446744073709549328#64) = M.getMem (top + 18446744073709549328#64))
    (h2 : X.getMem (top + 18446744073709549352#64) = M.getMem (top + 18446744073709549352#64))
    (h3 : X.getMem (top + 18446744073709549376#64) = M.getMem (top + 18446744073709549376#64)) :
    ClaimOk X (top + 18446744073709549312#64) n := by
  simp only [ClaimOk, BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
  rw [h1, h2, h3]; exact h

/-- The last claim's shape kept across `FK` of a slot at or above `sp + 0x160`. -/
theorem clok_fk {s : Word} {k n : Nat} (h : ClaimOk M (top + 18446744073709549312#64) n) (hk : FK top s k M X)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hs : 18446744073709549424 ≤ s.toNat) :
    ClaimOk X (top + 18446744073709549312#64) n :=
  clok_keep h (fk_rd hk hlim (by omega) (by decide) (by simp only [BitVec.toNat_ofNat]; omega))
    (fk_rd hk hlim (by omega) (by decide) (by simp only [BitVec.toNat_ofNat]; omega))
    (fk_rd hk hlim (by omega) (by decide) (by simp only [BitVec.toNat_ofNat]; omega))

/-- `OutLen` across `FK` of a slot at or above `sp + 0x160`. -/
theorem outLen_fk {s x : Word} {k : Nat} (h : OutLen regs top x M) (hk : FK top s k M X)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hs : 18446744073709549424 ≤ s.toNat) :
    OutLen regs top x X := by
  refine h.imp id fun h => ?_
  rw [fk_rd hk hlim (by omega) (by decide) (by simp only [BitVec.toNat_ofNat]; omega)]; exact h

/-- **`PostX` holds vacuously** when the result's first word is the niche `-1`. -/
theorem postX_err (h : M.getMem (regs .x10) = 18446744073709551615#64) : PostX regs M := fun h' => absurd h h'

/-- An `Err`'s three words, the niche first: the result's first word `-1`. -/
theorem errA_tag {a u v : Word} (ha : a = regs .x10) (hC : Ctx env top regs m) :
    (((M.setMem a 18446744073709551615#64).setMem (a + 8#64) u).setMem (a + 16#64) v).getMem (regs .x10) =
      18446744073709551615#64 := by
  subst ha
  have hl := hC.wS.lt
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]

/-! ### The parts -/

/-- At the inputs' `open` (label 480): `J480`, `log_steps` and `depth` in `s3`, `s4`, the count `2` in `a6`, `XK`
    within `kL`, the last claim `ClaimOk`, `OutLen`, `low`'s `4`. -/
def J480B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  J480 env ret top regs m R M ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧ R .x16 = 2#64 ∧
    XK env regs m (kL (nK regs) (regs .x13).toNat) M ∧ ClaimOk M (top + 18446744073709549312#64) (nK regs) ∧
    OutLen regs top (R .x8) M ∧ (R .x21).toNat = 4

set_option hygiene false in
/-- Refutes the depth's ladder arms other than the two segments' (`8 < depth ≤ 12`, `hd1`, `hd2`). -/
local macro "dpth" : tactic => `(tactic| (exfalso; first
  | (have := BitVec.lt_def.1 hc; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this; omega)
  | (have := BitVec.le_def.1 hc_3; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this; omega)))

set_option rv_sym.heap true in
/-- **The pack's `sumcheck`** (label 441 to 480), or an error's stores. -/
theorem i441B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 2544 + needC ≤ need)
    (hsc : OpenB.ScW env p L.sumcheck.idx needC)
    (hsf : inWindow (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo) (24 * 4) = true ∧
      (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo).toNat % 8 = 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hk : ∀ R M, J480B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 960, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I441B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 882, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h19, h20, h27, h4, hF, hC2, h23, h22, h8, hB⟩, hx, hcl, hol⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hsc' := scB_sealed (ret := ret) hsc hC hCB hlim hW.top_le h16 (s := 18446744073709550448#64) (by decide)
    (by decide) (by decide) (fitK hCB (le_kL _ _))
  have hd1 := hCB.d1
  have hd2 := hCB.d2
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x27 = regs .x11 ∧ R .x19 = regs .x15 ∧
    R .x20 = regs .x13 := ⟨h2, h27, h19, h20⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hK : (F2 top regs M ∧ VerifyLayerT.ClaimT env M (top + 18446744073709549312#64) ∧
      R .x23 = M.getMem (top + 18446744073709549320#64) ∧ R .x22 = M.getMem (top + 18446744073709549328#64)) ∧
      (R .x8 = 18446744073709551615#64 ∨
        VecOk env M (R .x8) (M.getMem (top + 18446744073709549408#64)) (M.getMem (top + 18446744073709549416#64))) :=
    ⟨⟨hF, hC2, h23, h22⟩, h8⟩
  have hX := PLift.up (And.intro hB (And.intro hK (And.intro hsf (And.intro hx (And.intro hcl hol)))))
  clear hB h2 h27 h19 h20 hC2 hF h23 h22 h8 hsf hK hx hcl hol
  rv_introT hR
  rv_symT hp stop [960, 130] with [hL, hlim, h16] using [hsc']
  · obtain ⟨hB, hK, hsf, hx, -, -⟩ := hX.down
    unfold ScPreB ScPre; exact ⟨⟨rfl, rfl, rfl, .inr hsf, hB⟩, rfl, rfl, hx⟩
  all_goals try dpth
  all_goals unfold ScPostB ScPost at hret1_16
  all_goals obtain ⟨⟨b1, k1, hv⟩, hn1, htg⟩ := hret1_16
  all_goals have hK1 := i441_fk k1 hret1_14.1 hlim (by decide) hX.down.2.1
  all_goals have hA1 : MachineState.getMem m1 (top + 18446744073709549136#64) = regs .x10 := hK1.1.1.1
  iterate 6 (rw [hA1]; first
          | exact (res_dw0 hC hW).1 | exact (res_dw0 hC hW).2
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).1
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).2
          | exact (res_dw hC hW (k := 16) (by decide) (by decide)).1
          | exact (res_dw hC hW (k := 16) (by decide) (by decide)).2)
  · exact hfin _ _ ⟨⟨rfl, errA hA1 b1 hC hlim _ _⟩, postX_err (errA_tag hA1 hC)⟩
  · obtain ⟨-, -, -, -, hcl, hol⟩ := hX.down
    have hv' := vecOk_of (hv hc_1)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv'
    obtain ⟨ht, hl⟩ := htg hc_1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hl
    exact hk _ _ ⟨⟨rfl, rfl, hK1, ⟨_, hv'⟩, b1⟩, rfl, rfl, rfl, ⟨hn1, ht⟩, clok_fk hcl k1 hlim (by decide),
      outLen_fk hol k1 hlim (by decide), hl⟩

/-- After the inputs' `open` (label 488): `J488`, `NEXT` within `kM`, the last claim `ClaimOk`, `OutLen`, `low`'s `4`,
    unless `Err` the slot's `6` challenges and the tag `0`. -/
def J488B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  J488 env ret top regs m R M ∧ (env.next M).toNat ≤ (env.next m).toNat + kM (nK regs) (regs .x13).toNat ∧
    ClaimOk M (top + 18446744073709549312#64) (nK regs) ∧ OutLen regs top (R .x8) M ∧ (R .x21).toNat = 4 ∧
    (M.getMem (top + 18446744073709550448#64) ≠ 18446744073709551615#64 →
      M.getMem (top + 18446744073709550464#64) = 6#64 ∧ M.getMem (regs .x11) = 0#64)

set_option rv_sym.heap true in
/-- **The inputs' `open`** (label 480 to 488), on the last claim, `first = 0`, `count = 2`. -/
theorem i480B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needO : Nat} (hnO : 2544 + needO ≤ need) (hop : OpW env p L.«open».idx needO)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m) (h4 : 4 ≤ (regs .x15).toNat)
    (hk : ∀ R M, J488B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 976, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, J480B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 960, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h27, hK, hS, hB⟩, h19, h20, h16', hx, hcl, hol, h21⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hop' := opB_sealed (ret := ret) hop hC hCB h4 hlim hW.top_le h16 (s := 18446744073709550448#64)
    (cl := 18446744073709549312#64) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fitK hCB (le_kM _ _))
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x27 = regs .x11 ∧ R .x19 = regs .x15 ∧
    R .x20 = regs .x13 ∧ R .x16 = 2#64 := ⟨h2, h27, h19, h20, h16'⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hK (And.intro hS (And.intro hx (And.intro hcl (And.intro hol h21))))))
  clear hB h2 h27 hK hS h19 h20 h16' hx hcl hol h21
  rv_introT hR
  rv_symT hp stop [976] with [hL, hlim, h16] using [hop']
  · obtain ⟨hB, hK, -, hx, hcl, -, -⟩ := hX.down
    unfold OpPreC OpPre
    exact ⟨⟨rfl, rfl, rfl, rfl, hK.1.2.1, hB⟩, rfl, rfl,
      (by show (0#64 : Word).toNat + (2#64 : Word).toNat ≤ 2; decide), hcl, hx⟩
  · unfold OpPostC OpPost at hret1_16
    obtain ⟨⟨b1, k1, hv⟩, hn1, hsl⟩ := hret1_16
    obtain ⟨-, hK, ⟨c, hS⟩, -, hcl, hol, h21⟩ := hX.down
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsl
    exact hk _ _ ⟨⟨rfl, rfl, i441_fk k1 hret1_14.1 hlim (by decide) hK, ⟨c, hS.mono hret1_14.1⟩, hv, b1⟩, hn1,
      clok_fk hcl k1 hlim (by decide), outLen_fk hol k1 hlim (by decide), h21, hsl⟩

set_option rv_sym.heap true in
/-- **The inputs' `open`'s error** (label 537): its three words into the result, `PostX` vacuous. -/
theorem e537B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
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
    | exact hfin _ _ ⟨⟨rfl, errA hX.down.1 hX.down.2 hC hlim _ _⟩, postX_err (errA_tag hX.down.1 hC)⟩

set_option rv_sym.heap true in
/-- **The row's copy and the slices' `next_scalars`** (label 488 to 512), or the inputs' `open`'s error. -/
theorem i488B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needY needS : Nat} (hnY : 2544 + needY ≤ need) (hnS : 2544 + needS ≤ need)
    (hmc : McW env p L.memcpy.idx needY) (hns : VerifyLayerB.NsW env p L.nextScalars.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hk : ∀ R M, I512B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1024, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, J488B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 976, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h27, hK, hS, hV, hB⟩, hn, hcl, hol, h21, hsl⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hmc' := mcB_sealed (ret := ret) (c := kM (nK regs) (regs .x13).toNat) hmc hC hlim hW.top_le h16
  have hns' := nssB_sealed (ret := ret) hns hC hCB hlim hW.top_le h16 (s := 18446744073709550448#64) (by decide)
    (by decide) (by decide) (fitK hCB (le_kN _ _))
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x27 = regs .x11 := ⟨h2, h27⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hA : M.getMem (top + 18446744073709549136#64) = regs .x10 := hK.1.1.1
  have hX := PLift.up (And.intro hB (And.intro hK (And.intro hS (And.intro hV (And.intro hn (And.intro hcl
    (And.intro hol (And.intro h21 hsl))))))))
  clear hB h2 h27 hK hS hV hn hcl hol h21 hsl
  rv_introT hR
  rv_symT hp stop [1024, 1074] with [hL, hlim, h16] using [hmc', hns']
  · exact e537B env p i L hp hlim h16 hW hC hfin _ _ ⟨rfl, rfl, hA, hX.down.1⟩
  · obtain ⟨hB, -, -, -, hn, -, -, -, hsl⟩ := hX.down
    have hb := bs_slot (c := 18446744073709549128#64) (v := R .x8) hC.tO hlim (by decide) (by decide) hB
    unfold McPreB McPre
    exact ⟨⟨rfl, rfl, rfl, rfl, hb⟩, xk_store hC hB hlim (by decide) ⟨hn, (hsl hc).2⟩⟩
  · unfold McPostB McPost at hret1_16
    obtain ⟨⟨b1, -⟩, hx1⟩ := hret1_16
    unfold NssPreB TrPre
    exact ⟨⟨rfl, rfl, rfl, bs_slot hC.tO hlim (by decide) (by decide) b1⟩, rfl,
      xk_store hC b1 hlim (by decide) hx1⟩
  · unfold McPostB McPost at hret1_16
    unfold NssPostB NssPost at hret2_16
    obtain ⟨⟨-, k2⟩, -⟩ := hret1_16
    obtain ⟨⟨b3, k3, hv3⟩, hx3, hl3⟩ := hret2_16
    obtain ⟨b, ⟨⟨hF, hC2, h23, h22⟩, h8⟩, hS, hV, -, hcl, hol, h21, hsl⟩ := hX.down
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
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hvs hl3
    refine hk _ _ ⟨⟨rfl, rfl, by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact hF.1,
      by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact hF.2.2.2, hc4,
      by rw [rd 18446744073709549320#64 (by decide) (by decide) (by decide) (by decide)]; exact h23,
      by rw [rd 18446744073709549328#64 (by decide) (by decide) (by decide) (by decide)]; exact h22, ?_,
      ⟨c, ⟨hb.mono hn, hl, hc'⟩⟩,
      ⟨_, hvs.mono hn⟩, rfl, rfl, rfl, rfl, hv3, b3⟩, hx3,
      clok_keep hcl (rd _ (by decide) (by decide) (by decide) (by decide))
        (rd _ (by decide) (by decide) (by decide) (by decide)) (rd _ (by decide) (by decide) (by decide) (by decide)),
      ?_, h21, by rw [(hsl hc).1]; rfl, hl3⟩
    · rw [h38, rd _ (by decide) (by decide) (by decide) (by decide), rd _ (by decide) (by decide) (by decide)
        (by decide)]
      exact h8.imp id fun h => h.mono hn
    · rw [h38, rd _ (by decide) (by decide) (by decide) (by decide)]; exact hol

end Rv64mc.Proof.Keccak.VerifyKeccakB
