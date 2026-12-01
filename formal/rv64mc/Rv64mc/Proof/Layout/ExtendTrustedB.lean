/-
  Rv64mc.Proof.Layout.ExtendTrustedB

  `Vec<BusBlock>::extend_trusted` over `build_layout`'s closure (176) never aborts where the heap at entry holds
  `ExtendTrustedBParts.etBudget`: its total contract with the old `BusBlock`s' coordinates kept
  (`ExtendTrustedKeepT.PostKT`) and `reserve`'s capacity step (`ExtendTrustedBParts.PostKB`) with no stopping set,
  under `Fits` and the closure's three captures' words `Placed` (below `NEXT` or on the stack, which `within` needs to
  lower their windows). The capacity step is `ReserveB.ReservePostB`'s at the call: the loop writes in place, so the
  buffer `reserve` leaves is the one returned. The budget is read at entry:
  `reserve`'s charge at its call (`reserveBudget 48` of the header and the count) and each source `Vec<Form>`'s clone
  (`cloneFormsBudget` of its buffer and length).

  The proof is `ExtendTrustedKeepT`'s, each callee by its no-abort contract with its heap use: `reserve` by
  `ReserveSpecBW` (its size bound and `Fits` from the budget, read through the prologue's stores), the clone by
  `CloneFormsW` (`CloneFormsB.within`'s form), its charge the entry's (`ExtendTrustedBParts.clone_budget`). The loop
  carries the room for the clones left (`LInvB`); the part after the clone is `ExtendTrustedBParts.bodyB`.

  ## Main definitions

  * `Captured`, `PreB`, `SpecB`, `CloneFormsW`, `LInvB`

  ## Main results

  * `loopB`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.ExtendTrustedBParts
import Rv64mc.Proof.Layout.CloneFormsB
import Rv64mc.Proof.Runtime.ReserveB

namespace Rv64mc.Proof.Layout.ExtendTrustedB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.ReserveB (ReserveSpecBW reserveBudget)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Layout.FormSizeB
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FromElemVecFormT (VecFormT)
open Rv64mc.Proof.Layout.CloneFormsT (es)
open Rv64mc.Proof.Layout.ExtendTrustedT (cnt InFoot Args Buf MInv LRegs LInv XRegs OutT PreT bufHi saved saved_get
  call_mem cnt_toNat after_reserve)
open Rv64mc.Proof.Layout.ExtendTrustedKeepT (KW LInvK PostKT after_reserve_kw)
open Rv64mc.Proof.Layout.ExtendTrustedBParts
open Rv64mc.Gen.Alloc.Vec.VecBusBlock.ExtendTrustedMapIterVecFH61757d77 (Link tmpl)

/-- **The closure's three captures' words `Placed`**: below `NEXT` or on the stack. -/
def Captured (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  Placed env m (m.getMem (regs .x11 + 16#64)) 8 ∧ Placed env m (m.getMem (regs .x11 + 24#64)) 8 ∧
    Placed env m (m.getMem (regs .x11 + 32#64) + 0x48#64) 8

/-- **The precondition with no abort**: `ExtendTrustedT.PreT`, the captures `Placed`, and the heap at entry holding
    `etBudget`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Captured env regs m ∧ Fits env etBudget regs m

/-- **`Vec<BusBlock>::extend_trusted` with no abort**, the old `BusBlock`s' coordinates kept. -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostKB env) OutT

/-- `<Vec<Form> as Clone>::clone` with no abort and its heap use (`CloneFormsB.within`). -/
def CloneFormsW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (CloneFormsB.PreB env)
    (fun regs m r' m' => CloneFormsFreshT.PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + cloneFormsBudget regs m) SretVecOut

/-- `Fits` of `etBudget`, sealed for the executor. -/
@[irreducible] def FitsS (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := Fits env etBudget regs m

/-- `Captured`, sealed for the executor. -/
@[irreducible] def CapS (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := Captured env regs m

/-- `PreB` with its new conjuncts sealed. -/
def PreBS (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ CapS env regs m ∧ FitsS env regs m

theorem preBS_eq {env : Env} : PreBS env = PreB env := by
  unfold PreBS PreB FitsS CapS; rfl

variable {env : Env}

/-! ## The loop -/

/-- **The loop's head with no abort**: `LInvK` with `k + 1` sources left, the heap holding their clones. -/
def LInvB (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (P1 C1 : Word) (N1 k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  LInvK env m top ret regs P1 C1 N1 k R M ∧
    (env.next M).toNat + (srcsB m (m.getMem (regs .x11)) (cnt regs m) -
      srcsB m (m.getMem (regs .x11)) (cnt regs m - (k + 1))) ≤ env.heapEnd.toNat

/-- The room for source `j`'s clone, from the room for the sources from `j`. -/
theorem src_room {N H S0 S1 SN sb : Nat} (hB : N + (SN - S0) ≤ H) (hs : S1 = S0 + sb) (hm : S1 ≤ SN) :
    N + sb + (SN - S1) ≤ H := by omega

set_option rv_sym.heap true in
/-- **The loop with no abort** (`ExtendTrustedKeepT.loop`): each source cloned by `CloneFormsW` within the room
    `LInvB` carries. -/
theorem loopB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 144 + needC ≤ need) (hcl : CloneFormsW env p L.clone.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : Args env m top regs) {P1 C1 : Word} {N1 : Nat}
    (hB : Buf env m regs P1 C1 N1) (hcs : CapStep regs m C1) :
    ∀ k R M, LInvB env m top ret regs P1 C1 N1 k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInvB env m top ret regs P1 C1 N1) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨⟨hR, j, hjk, h22, h23, hM⟩, hK⟩, hroom⟩ := hI
  rw [show cnt regs m - (k + 1) = j by omega] at hroom
  obtain ⟨rS, hrS⟩ : ∃ rS, rS = srcsB m (m.getMem (regs .x11)) (cnt regs m) -
      srcsB m (m.getMem (regs .x11)) (j + 1) := ⟨_, rfl⟩
  have hr := src_room hroom (srcsB_succ m (m.getMem (regs .x11)) j)
    (srcsB_mono m (m.getMem (regs .x11)) (show j + 1 ≤ cnt regs m by omega))
  rw [← hrS] at hr
  have h78 : 0 < k → ∀ R M, LInvK env m top ret regs P1 C1 N1 (k - 1) R M → (env.next M).toNat + rS ≤
      env.heapEnd.toNat → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩ :=
    fun hk0 R' M' h hb => ih (k - 1) R' M' (by omega)
      ⟨h, by rw [show cnt regs m - (k - 1 + 1) = j + 1 by omega, ← hrS]; exact hb⟩
  obtain ⟨hstk, hW, h16, -, -, -, -, -, -, -, -, -, -, -, w20, a20, w21, a21, w9, a9⟩ := id hA
  have := hW.nextAddr_ge
  have h144 : 144 ≤ top.toNat := by omega
  have hsl := hA.src_lt (by omega)
  have hbd := fun (N : Nat) (hNb : N + rS ≤ env.heapEnd.toNat) =>
    bodyB hp hL hk hA hB hcs (j := j) (N := N) fun hk0 R' M' h hN => h78 hk0 R' M' h (by omega)
  have hcb := clone_budget hA (j := j) (by omega) hM.1.2.1
  obtain ⟨hs, es'⟩ := hA.srcM (j := j) (by omega) hM.1.2.1
  have e16 : R .x22 = m.getMem (regs .x11) + BitVec.ofNat 64 (24 * j) + 16#64 :=
    BitVec.eq_of_toNat_eq (by rw [h22, toNat_add_ofNat (by omega), es']; omega)
  have e8 : R .x22 + 18446744073709551608#64 = m.getMem (regs .x11) + BitVec.ofNat 64 (24 * j) + 8#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, h22, toNat_add_ofNat (by omega), es']
    simp only [BitVec.toNat_ofNat]
    omega
  have hBt : BufT env M (M.getMem (R .x22)) (M.getMem (R .x22 + 18446744073709551608#64)) 24 := by
    rw [e8, e16]; exact (vecT_buf hs.1).1
  have hFt : FormsT env M (M.getMem (R .x22 + 18446744073709551608#64)) (M.getMem (R .x22)).toNat := by
    rw [e8, e16]; exact hs.2
  rw [← e8, ← e16] at hcb
  rw [← hcb] at hr
  have hcM : M.code = m.code := hM.1.2.2.2
  have hSt : env.Static M := hM.1.2.2.1
  have hnM := hM.1.2.1.2.1
  have hsw := hs.1.1
  have hsa : (m.getMem (regs .x11) + BitVec.ofNat 64 (24 * j)).toNat % 8 = 0 := hs.1.2.1.2.1
  unfold InWin at hsw
  simp only [Layouts.Vec.byteSize] at hsw
  have hW1 := hW.heapEnd_le
  have ws8 : inWindow (R .x22 + 18446744073709551608#64) 8 = true ∧
      (R .x22 + 18446744073709551608#64).toNat % 8 = 0 := by
    rw [e8, inWindow_iff, toNat_add_ofNat (by omega)]; omega
  have ws16 : inWindow (R .x22) 8 = true ∧ (R .x22).toNat % 8 = 0 := by
    rw [e16, inWindow_iff, toNat_add_ofNat (by omega)]; omega
  obtain ⟨ws8a, ws8b⟩ := ws8
  obtain ⟨ws16a, ws16b⟩ := ws16
  clear hsw hsa hcb hrS hroom ih h78
  have hR' := hR
  obtain ⟨hR1, hR2, hR3, hR4, hR5, hR18, hR19, hR26, hR27⟩ := hR'
  clear hs
  rv_introT hR
  have hN1 := hM.2.2.2.1
  rv_symT hp stop [92] with [hL] using [hcl]
  · exact ws8a
  · exact ws16a
  · exact hFt
  · simp only [cloneFormsBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]; omega
  have hb1 := hret1_27
  simp only [cloneFormsBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] at hb1
  have e136 := es (top := top) (c := 18446744073709551480#64) (k := 136) rfl (by omega)
  have hK1 := hK.keep_low hB hN1 fun b hb1 hb2 => keep1_2 b (.inl hb2) fun hb => by
    obtain ⟨h1, -⟩ := hb
    change (top + 18446744073709551480#64).toNat ≤ b.toNat at h1
    omega
  obtain ⟨hM1, hn1⟩ := call_mem hA h144 hB (by omega) hM hret1_14 hret1_15 hret1_28 (fun b hb => by
    obtain ⟨h1, h2⟩ := hb
    change (top + 18446744073709551480#64).toNat ≤ b.toNat at h1
    change b.toNat < (top + 18446744073709551480#64).toNat + 24 at h2
    omega) keep1_2
  have hv : VecFormT env m1 (top + 18446744073709551480#64) :=
    ⟨⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩, by rw [hret1_22]; exact hret1_24⟩
  have hfoot : ExtendTrustedT.FootIn m1 (top + 18446744073709551480#64) N1 (env.next m1).toNat := by
    intro x hx
    rcases hx with ⟨h1, h2⟩ | ⟨i', hi', h1, h2⟩
    · rw [hret1_22] at h2
      rcases hret1_23 with h0 | ⟨h3, h4⟩
      · omega
      · omega
    · rw [hret1_22] at hi'
      have := hret1_25 i' hi'; omega
  exact hbd (env.next m1).toNat (by omega) _ _ ⟨rfl, rfl, rfl, rfl, rfl, hR18, hR19, rfl, rfl⟩ hjk h22 h23 hM1 hK1 hv
    hfoot (Nat.le_refl _)

/-! ## The entry -/

theorem fits_pre {b x s h : Nat} (h2 : b + (x + s) ≤ h) : b + x ≤ h := by omega

theorem fits_post {a b x s h : Nat} (h1 : a ≤ b + x) (h2 : b + (x + s) ≤ h) : a + s ≤ h := by omega

-- The entry steps `reserve`'s call with `PreT`'s conjuncts in every goal's context (as `ExtendTrustedKeepT.total`),
-- and closes `reserve`'s three more conjuncts.
set_option maxHeartbeats 700000 in
set_option rv_sym.heap true in
/-- **`Vec<BusBlock>::extend_trusted` never aborts** where the heap holds `etBudget` and the captures are `Placed`,
    with the old `BusBlock`s' coordinates kept, with 144 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR needC : Nat} (hnR : 144 + needR ≤ need) (hnC : 144 + needC ≤ need)
    (hres : ReserveSpecBW env 8 48 p L.reserve.idx needR) (hcl : CloneFormsW env p L.clone.idx needC) :
    SpecB env p i need := by
  suffices h : HoldsT env p i need (PreBS env) (PostKB env) OutT by rwa [preBS_eq] at h
  rv_autoT hp stop [78, 118] with [hL] using [hres]
  all_goals
    have hlay := env.layout
    have h144 : 144 ≤ top.toNat := by have := hpre_32.nextAddr_ge; omega
  -- `reserve`'s precondition, read through the prologue's stores
  all_goals try
    have hx8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have hcap0 : (saved m top ret regs).getMem (regs .x10) = m.getMem (regs .x10) :=
      saved_get h144 (.inr (by rw [← hpre_2]; exact hpre_12))
    have hptr0 : (saved m top ret regs).getMem (regs .x10 + 8#64) = m.getMem (regs .x10 + 8#64) :=
      saved_get h144 (.inr (by rw [← hpre_2, hx8]; omega))
    have hSn : (saved m top ret regs).getMem env.nextAddr = m.getMem env.nextAddr :=
      saved_get h144 (.inl (by omega))
    simp only [saved] at hcap0 hptr0 hSn
    simp only [rvCapAt_eq, rvPtrAt_eq, hcap0, hptr0, Env.Live, Env.next, hSn] at hpre_9 hpre_10 hpre_11 ⊢
    first
    | exact hpre_9
    | exact hpre_10
    | exact hpre_9.imp id fun h => h.2.1
    | (rwa [vecLen_eq, vecCap_eq] at hpre_11)
  all_goals
    have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
    have hA : Args env m top regs := ⟨hlim, hpre_32, hpre_31, hpre_2,
      ⟨hpre_6, ⟨hpre_7, hpre_8, hpre_9, hpre_10⟩, hpre_11⟩, ⟨hpre_12, hpre_13⟩, hpre_14, ⟨hpre_15, hpre_16⟩, hpre_17,
      hpre_18, hpre_19, hpre_20, hpre_21, hpre_22, hpre_23, hpre_24, hpre_25, hpre_26, hpre_27, hpre_28⟩
    have hn : ((m.getMem (regs .x11 + 8#64) - m.getMem (regs .x11)) >>> 3 * 12297829382473034411#64).toNat =
        cnt regs m := cnt_toNat hpre_19 hpre_20
    have hF := hpre_30
    unfold FitsS Fits etBudget rsvE at hF
    rw [vecCap_eq, vecLen_eq] at hF
    have hW1 := hpre_32.heapEnd_le
    have hx16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    have hcap0 : (saved m top ret regs).getMem (regs .x10) = m.getMem (regs .x10) :=
      saved_get h144 (.inr (by rw [← hpre_2]; exact hpre_12))
    have hlen0 : (saved m top ret regs).getMem (regs .x10 + 16#64) = m.getMem (regs .x10 + 16#64) :=
      saved_get h144 (.inr (by rw [← hpre_2, hx16]; omega))
    have hNs : env.next (saved m top ret regs) = env.next m := by
      show (saved m top ret regs).getMem env.nextAddr = m.getMem env.nextAddr
      exact saved_get h144 (.inl (by omega))
    simp only [saved] at hcap0 hlen0 hNs
    generalize hS0 : srcsB m (m.getMem (regs .x11)) (cnt regs m) = S0 at hF
    replace hS0 : True → srcsB m (m.getMem (regs .x11)) (cnt regs m) = S0 := fun _ => hS0
  -- `reserve`'s size bound and `Fits`, from `etBudget`'s `rsvE`
  · rw [hn]; omega
  · unfold reserveBudget
    simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]
    rw [vecCap_eq, vecLen_eq, hcap0, hlen0, hn]
    exact fits_pre hF
  -- after `reserve`
  all_goals
    rw [hn] at hret1_17 hret1_18
    have hb1 := hret1_26
    unfold reserveBudget at hb1
    simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] at hb1
    rw [vecCap_eq, vecLen_eq, hcap0, hlen0, hn] at hb1
    have hcs : CapStep regs m (m1.getMem (regs .x10)) := by
      have h := hret1_25
      simp only [vecCap_eq, vecLen_eq] at h
      rw [hcap0, hlen0, hn] at h
      unfold CapStep
      rw [vecCap_eq, vecLen_eq]
      exact h
    clear hret1_25 hret1_26
    have hKW := after_reserve_kw hA h144 hret1_14 (fun b hb => hb)
      ⟨hret1_19, ⟨hret1_20, hret1_21, hret1_22, hret1_23⟩, hret1_24⟩ hret1_17 hret1_18
    obtain ⟨hMI, hBuf, kTop, l1⟩ := after_reserve hA h144 hpre_5 hpre_4 hret1_14 hret1_15 hret1_27 (fun b hb => hb)
      ⟨hret1_19, ⟨hret1_20, hret1_21, hret1_22, hret1_23⟩, hret1_24⟩ hret1_16 hret1_17 hret1_18
    have ha16 : (regs .x11 + 16#64).toNat = (regs .x11).toNat + 16 := toNat_add_ofNat (by omega)
    have ha24 : (regs .x11 + 24#64).toNat = (regs .x11).toNat + 24 := toNat_add_ofNat (by omega)
    have ha32 : (regs .x11 + 32#64).toNat = (regs .x11).toNat + 32 := toNat_add_ofNat (by omega)
    have kI : ∀ o : Nat, o < 40 → ∀ b : Word, b.toNat = (regs .x11).toNat + o → m1.getMem b = m.getMem b :=
      fun o ho b hb => kTop b (by rw [← hpre_2] at *; omega) fun h => by
        unfold InRange at h; rcases hpre_18 with h' | h' <;> omega
  · -- `begin = end`: no `BusBlock`s
    have hn0 : cnt regs m = 0 := by unfold cnt; rw [hc]; simp
    exact exitB hp hL hk hA hBuf hcs _ _ ⟨rfl, rfl, rfl, rfl⟩ (by simp only [Tactic.rf]; rw [l1, hn0, Nat.add_zero])
      (hn0 ▸ hMI) hKW
  · -- into the loop
    have hn0 : 0 < cnt regs m := by
      have : (m.getMem (regs .x11 + 8#64)).toNat ≠ (m.getMem (regs .x11)).toNat := by
        intro h; apply hc; exact BitVec.eq_of_toNat_eq h
      unfold cnt; omega
    have hsl := hA.src_lt hn0
    obtain ⟨hQ1, hQ2, hQ8⟩ := hBuf.pos hn0
    have hroom := hBuf.2.1
    have hN1 := hMI.2.2.2.1
    have hnM := hMI.1.2.1.2.1
    have hdiv : (m.getMem (regs .x11 + 8#64)).toNat - (m.getMem (regs .x11)).toNat = 24 * cnt regs m := by
      unfold cnt; omega
    exact loopB hp hL hnC hcl hk hpre_3 hA hBuf hcs (cnt regs m - 1) _ _
      ⟨⟨⟨⟨rfl, rfl, kI 32 (by omega) _ ha32, kI 16 (by omega) _ ha16, kI 24 (by omega) _ ha24, by
        simp only [Tactic.rf]
        rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (BitVec.le_def.2 hpre_19), toNat_add_ofNat (by omega), hdiv]
        omega, by
        simp only [Tactic.rf]
        rw [BitVec.toNat_add, l1, hn]
        have := (vecLen m (regs .x10)).isLt
        omega, rfl, rfl⟩, 0, by omega, by simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega)], by
        simp only [Tactic.rf]
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
          Nat.shiftLeft_eq, l1]
        have := (vecLen m (regs .x10)).isLt
        omega, hMI⟩, hKW⟩, by
        rw [show cnt regs m - (cnt regs m - 1 + 1) = 0 by omega, srcsB_zero, Nat.sub_zero, hS0 trivial]
        exact fits_post hb1 hF⟩

/-! ## The heap use -/

/-- A `Vec<Form>` `Placed` lowers. -/
theorem vecFormT_lower' {m : MachineState} {a H : Word} (h : VecFormT env m a)
    (hp : a.toNat + 24 ≤ (env.next m).toNat ∨ env.heapEnd.toNat ≤ a.toNat)
    (hn : (env.next m).toNat ≤ env.heapEnd.toNat) (hle : (env.next m).toNat ≤ H.toNat) :
    VecFormT (env.lowerHeap H) m a := by
  refine StateDerivedB.vecFormT_lower h ?_ hn hle
  rcases hp with hp | hp
  · exact .inl hp
  · have hw := h.1.1
    unfold InWin at hw
    simp only [Layouts.Vec.byteSize] at hw
    exact .inr (by omega)

/-- **`PreB` at the heap end `NEXT + etBudget`**: the header and the iterator on the stack, the buffer and its
    `BusBlock`s below `NEXT`, the sources below `NEXT` or on the stack, the captures `Placed`. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + etBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨hP, hC, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlo := env.lowerHeap_heapEnd_le hE
  obtain ⟨hV, hso, hblk, hso1, h11, hap, h1, h2, hsr, hsrc, w20, a20, w21, a21, w9, a9⟩ := hP
  obtain ⟨c20, c21, c9⟩ := hC
  have hsp : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  obtain ⟨hbuf, hlc, -⟩ := vecT_buf hV
  refine ⟨⟨Runtime.WinB.VecT.lower hV (.inr (by have := hso.1; omega)) hn hge, hso, fun i hi => ?_, hso1, h11, hap,
    h1, h2, ?_, fun i hi => ⟨vecFormT_lower' (hsrc i hi).1 ?_ hn hge, (hsrc i hi).2⟩,
    Runtime.WinB.InWin.lower w20 c20 hn hge, a20, Runtime.WinB.InWin.lower w21 c21 hn hge, a21,
    Runtime.WinB.InWin.lower w9 c9 hn hge, a9⟩, ⟨c20, c21, c9⟩, ?_⟩
  · refine ⟨vecFormT_lower' (hblk i hi).1 (.inl ?_) hn hge, (hblk i hi).2⟩
    rcases hbuf with h0 | ⟨-, hl, -⟩
    · omega
    · unfold Env.Live at hl
      rw [toNat_add_ofNat (by omega)]
      omega
  · exact hsr.imp id fun ⟨a, b, c, d⟩ => ⟨a, b.imp id fun h => by omega, c, d⟩
  · rcases hsr with h0 | ⟨-, hb, -, -⟩
    · omega
    · have := (m.getMem (regs .x11 + 8#64)).isLt
      have hc : (m.getMem (regs .x11)).toNat + 24 * cnt regs m ≤ (m.getMem (regs .x11 + 8#64)).toNat := by
        unfold cnt; omega
      rw [toNat_add_ofNat (by omega)]
      rcases hb with hb | hb
      · exact .inl (by omega)
      · exact .inr (by omega)
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **`extend_trusted`'s heap use**: `NEXT` at most `etBudget` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostKB env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + etBudget regs m)
      OutT :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Layout.ExtendTrustedB

/-- info: 'Rv64mc.Proof.Layout.ExtendTrustedB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.ExtendTrustedB.total

/-- info: 'Rv64mc.Proof.Layout.ExtendTrustedB.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.ExtendTrustedB.within
