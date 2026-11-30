/-
  Rv64mc.Proof.Runtime.ExtendDesugaredB

  **`extend_desugared` never aborts** (`totalB`, of `specB`, `ExtendDesugaredB/Defs.lean`): `ExtendDesugaredWT.total`'s
  proof with `on_stack` through its no-abort contract with the point's length (`OnStackBL.specL`, its `Fits` from
  `XB`'s running bound by `fit_os_xb`, its `ColOk` and budget from the claim's `ClaimOk` read at the entry, the
  claims, the layout and the placements kept), and the push through `pushB`; `XB` carried across `on_stack`
  (`xb_os`). `preB_lower` and `within` give its heap use, `NEXT` at most `edBudget` higher.

  ## Main results

  * `xb_os`, `fit_os_xb`, `plAt_keep`, `osB_le`, `lenC_eq`, `loopB`, `totalB`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Runtime.ExtendDesugaredB.Push

namespace Rv64mc.Proof.Runtime.ExtendDesugaredB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Runtime.ExtendDesugaredT
open Rv64mc.Proof.Runtime.ExtendDesugaredWT (LInvW PInvW Ex Elems PreW PostW ex_keep ex_refl pts_of)
open Rv64mc.Proof.Runtime.GrowAmortizedB (GrowPreB gaBudget)
open Rv64mc.Proof.Runtime.DoReserveB (DoReservePostB)
open Rv64mc.Proof.Bus.OnStackBL (plAt lenC osBudgetL PreL PostL)
open Rv64mc.Gen.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45 (Link tmpl)

variable {env : Env}

/-- **`XB` across `on_stack`**: `NEXT` at most `x` higher, the header kept, `SC` kept. -/
theorem xb_os {a : Word} {n j o : Nat} {m M M' : MachineState} (h : XB env a n m M j j)
    (hn : (env.next M').toNat ≤ (env.next M).toNat + o) (ho : o ≤ osMax n) (hc : vecCap M' a = vecCap M a)
    (hl : vecLen M' a = vecLen M a) (hs : SC n a M → SC n a M') : XB env a n m M' (j + 1) j := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, by rw [hl]; exact h2, by rw [hc, hl]; exact h3, fun h => hs (h4 h)⟩
  rw [Nat.add_mul, Nat.one_mul, hc]
  omega

/-- **`on_stack`'s `Fits`** from `XB` at a claim, `k ≥ 1` left. -/
theorem fit_os_xb {a : Word} {n K k o : Nat} {m M : MachineState} (h : XB env a n m M (K - k) (K - k))
    (hk : 1 ≤ k) (hkK : k ≤ K) (ho : o ≤ osMax n)
    (hfit : (env.next m).toNat + K * osMax n + gSum (2 * ((vecLen m a).toNat + K) + 8) ≤ env.heapEnd.toNat) :
    (env.next M).toNat + o ≤ env.heapEnd.toNat := by
  obtain ⟨h1, h2, h3, -⟩ := h
  have hG := gSum_cap (h3.imp (congrArg BitVec.toNat) id) (show (vecLen M a).toNat ≤ (vecLen m a).toNat + K by
    omega)
  exact fit_os h1 hG (by omega) ho hfit

theorem sub_succ {K k : Nat} (hk : 1 ≤ k) (hkK : k ≤ K) : K - (k - 1) = K - k + 1 := by omega

/-- The claim's placement read where the claim's column and the placements' pointer are kept. -/
theorem plAt_keep {c l : Word} {m M : MachineState} (k24 : M.getMem (c + 24#64) = m.getMem (c + 24#64))
    (k104 : M.getMem (l + 104#64) = m.getMem (l + 104#64)) : plAt c l M = plAt c l m := by
  unfold plAt; rw [k24, k104]

/-- **The claim's placement's tag and `variables` words kept**, where the placements' words are. -/
theorem pl_keep {c l : Word} {m M : MachineState} (hc : m.getMem (c + 24#64) < m.getMem (l + 112#64))
    (hw : (m.getMem (l + 112#64)).toNat = 0 ∨
      InWin env (m.getMem (l + 104#64)) (24 * (m.getMem (l + 112#64)).toNat))
    (hk : ∀ b : Word, (m.getMem (l + 104#64)).toNat ≤ b.toNat →
      b.toNat + 8 ≤ (m.getMem (l + 104#64)).toNat + 24 * (m.getMem (l + 112#64)).toNat → M.getMem b = m.getMem b) :
    M.getMem (plAt c l m) = m.getMem (plAt c l m) ∧
      M.getMem (plAt c l m + 8#64) = m.getMem (plAt c l m + 8#64) := by
  have hi := BitVec.lt_def.1 hc
  rcases hw with h0 | hw
  · omega
  have hl := hw.lt
  have e0 : (plAt c l m).toNat = (m.getMem (l + 104#64)).toNat + 24 * (m.getMem (c + 24#64)).toNat := by
    simp only [plAt, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have e8 : (plAt c l m + 8#64).toNat = (m.getMem (l + 104#64)).toNat + 24 * (m.getMem (c + 24#64)).toNat + 8 := by
    rw [toNat_add_ofNat (by omega), e0]
  exact ⟨hk _ (by omega) (by omega), hk _ (by omega) (by omega)⟩

/-- **`on_stack`'s budget at most `osMax`**, the claim `ClaimOk` at the entry, its words kept. -/
theorem osB_le {c l : Word} {m M : MachineState} (h : ClaimOk c l m)
    (k16 : M.getMem (c + 16#64) = m.getMem (c + 16#64)) (k24 : M.getMem (c + 24#64) = m.getMem (c + 24#64))
    (k104 : M.getMem (l + 104#64) = m.getMem (l + 104#64)) (k168 : M.getMem (l + 168#64) = m.getMem (l + 168#64))
    (kt : M.getMem (plAt c l m) = m.getMem (plAt c l m))
    (kv : M.getMem (plAt c l m + 8#64) = m.getMem (plAt c l m + 8#64)) :
    (if M.getMem (plAt c l M) &&& 1#64 = 0#64 then 0 else 400 * lenC c l M + 2300) ≤ osMax (nOf l m) := by
  rw [plAt_keep k24 k104, kt]
  split
  · exact Nat.zero_le _
  · rename_i ht
    obtain ⟨h1, h2⟩ := h.2 ht
    unfold lenC osMax nOf at *
    rw [plAt_keep k24 k104, kv, k168, k16]
    have := BitVec.toNat_sub_of_le (BitVec.le_def.2 h1)
    omega

/-- **`stack_point`'s result `stack_log` long**, the claim `ClaimOk` at the entry, its words kept. -/
theorem lenC_eq {c l : Word} {m M : MachineState} (h : ClaimOk c l m)
    (k16 : M.getMem (c + 16#64) = m.getMem (c + 16#64)) (k24 : M.getMem (c + 24#64) = m.getMem (c + 24#64))
    (k104 : M.getMem (l + 104#64) = m.getMem (l + 104#64)) (k168 : M.getMem (l + 168#64) = m.getMem (l + 168#64))
    (kt : M.getMem (plAt c l m) = m.getMem (plAt c l m))
    (kv : M.getMem (plAt c l m + 8#64) = m.getMem (plAt c l m + 8#64))
    (ht : M.getMem (plAt c l M) &&& 1#64 ≠ 0#64) : lenC c l M = nOf l m := by
  rw [plAt_keep k24 k104, kt] at ht
  obtain ⟨h1, h2⟩ := h.2 ht
  unfold lenC nOf at *
  rw [plAt_keep k24 k104, kv, k168, k16]
  have := BitVec.toNat_sub_of_le (BitVec.le_def.2 h1)
  omega

-- One executor run over `on_stack`'s call with its no-abort precondition, and the closings of the return, the
-- claim's `ColOk` and `Fits` and the slot's length, in one declaration exceed the default budget.
set_option maxHeartbeats 500000 in
set_option rv_sym.heap true in
/-- **The loop with no abort**, from its head: the return when no claim is left, else `on_stack` of the next and
    `pushB`; one claim fewer left, `XB` carried. -/
theorem loopB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needO needC needR : Nat} (hnO : 144 + needO ≤ need) (hnC : 144 + needC ≤ need)
    (hnR : 144 + needR ≤ need)
    (hos : HoldsT env p L.onStack.idx needO (PreL env)
      (fun regs m r' m' => PostL env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + osBudgetL regs m)
      (Spec.Whir.SretOut Layouts.OptionStackClaim.byteSize))
    (hmc : HoldsT env p L.memcpy.idx needC (CopyPreT false env)
      (fun regs m r' m' => CopyPostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) CopyOut)
    (hdr : HoldsT env p L.doReserveAndHandleGlobal.idx needR (GrowPreB env)
      (fun regs m r' m' => DoReservePostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + gaBudget regs m) GrowOut)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {c0 e l : Word} {K : Nat}
    (hk : ∀ r' m', HoldsT.post env (fun regs m r' m' => (PostT env regs m r' m' ∧
      Ex env (regs .x2) (regs .x10) m m' (Elems env m (regs .x2) (regs .x10))) ∧
      (vecLen m' (regs .x10)).toNat ≤ (vecLen m (regs .x10)).toNat + K ∧
      (SC (nOf l m) (regs .x10) m → SC (nOf l m) (regs .x10) m')) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hst : (regs .x2).toNat ≤ (regs .x10).toNat) (h2 : regs .x2 = top) (hVm : VecT env m (regs .x10) 80)
    (hK : c0.toNat + 48 * K = e.toNat)
    (hfit : True → (env.next m).toNat + K * osMax (nOf l m) +
      gSum (2 * ((vecLen m (regs .x10)).toNat + K) + 8) ≤ env.heapEnd.toNat)
    (hcok : ∀ c : Word, c0.toNat ≤ c.toNat → c.toNat + 48 ≤ e.toNat → (c.toNat - c0.toNat) % 48 = 0 →
      ClaimOk c l m)
    (hplA : Away m (regs .x10) (m.getMem (l + 104#64)) (24 * (m.getMem (l + 112#64)).toNat))
    (hce : (e.toNat - c0.toNat) % 48 = 0)
    (hcw : e = c0 ∨ InWin env c0 (e.toNat - c0.toNat) ∧ c0.toNat % 8 = 0 ∧
      env.Owned m top c0 (e.toNat - c0.toNat) ∧
      Away m (regs .x10) c0 (e.toNat - c0.toNat))
    (hpt : ∀ c : Word, c0.toNat ≤ c.toNat → c.toNat + 48 ≤ e.toNat → (c.toNat - c0.toNat) % 48 = 0 →
      OwnSlice env m top (m.getMem (c + 8#64)) (m.getMem (c + 16#64)).toNat)
    (hlw : InWin env l 192) (hla : l.toNat % 8 = 0) (hlo : env.Owned m top l 192) (hlA : Away m (regs .x10) l 192)
    (hpl : (m.getMem (l + 112#64)).toNat = 0 ∨
      InWin env (m.getMem (l + 104#64)) (24 * (m.getMem (l + 112#64)).toNat) ∧
      (m.getMem (l + 104#64)).toNat % 8 = 0 ∧
      env.Owned m top (m.getMem (l + 104#64)) (24 * (m.getMem (l + 112#64)).toNat)) :
    ∀ k R M, LInvB env ret top regs m e l K k R M ∧ c0.toNat + 48 * k ≤ e.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) _ fun k R M hI0 ih => ?_
  obtain ⟨⟨⟨hI1, hX⟩, hY⟩, hck0⟩ := hI0
  have hI := And.intro hI1 hck0
  clear hI1 hck0
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, h11, hM, hV, hB⟩, hck⟩ := id hI
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  replace hcw := fun (_ : True) => hcw
  replace hpt := fun (_ : True) => hpt
  replace hlo := fun (_ : True) => hlo
  replace hlA := fun (_ : True) => hlA
  replace hpl := fun (_ : True) => hpl
  replace hcok := fun (_ : True) => hcok
  replace hplA := fun (_ : True) => hplA
  replace hK := fun (_ : True) => hK
  have hlay := env.layout
  have hhe := hW.heapEnd_le
  have hnM := hM.1.2.1
  have hnm := hM.1.1
  have hs : top.toNat ≤ (regs .x10).toNat := h2 ▸ hst
  have e144 : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e136 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rv_introT hI
  rv_symT hp stop [40] with [hL, hlim] using [hos]
  all_goals try simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
  -- the end: the return
  · have hk0 : k = 0 := by have := hK trivial; subst hc; omega
    have hXB := hY trivial
    rw [hk0, Nat.sub_zero] at hXB
    refine ⟨?_, hM.1, hM.2.2.1, ⟨⟨hV, hB⟩, by rw [h2]; exact hX trivial⟩, hXB.2.1, hXB.2.2.2⟩
    rv_closeT
  -- a claim: `on_stack`'s precondition
  all_goals
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq (by subst h; omega))
    obtain ⟨hcw1, hca, hco, hcA⟩ := (hcw trivial).resolve_left (fun h => by subst h; omega)
    have hcl := hcw1.lt
    have hko : ∀ b : Word, c0.toNat ≤ b.toNat → b.toNat + 8 ≤ e.toNat → M.getMem b = m.getMem b :=
      fun b h1 h2 =>
      kept hM (by omega) (by rcases hco.1 with h | h <;> omega) (by
        unfold Out InRange; unfold Away at hcA; rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecCap_eq] at hcA ⊢
        omega)
    have hlko : ∀ b : Word, l.toNat ≤ b.toNat → b.toNat + 8 ≤ l.toNat + 192 → M.getMem b = m.getMem b :=
      fun b h1 h2 => kept hM (by omega) (by rcases (hlo trivial).1 with h | h <;> omega) (by
        have hA := hlA trivial
        unfold Out InRange; unfold Away at hA; rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecCap_eq] at hA ⊢
        omega)
    have hkK : k ≤ K := by have := hK trivial; omega
    have hcl0 := hcok trivial (R .x11) (by omega) (by omega) (by omega)
    have hl1 := hlw.lt
    have k16 : M.getMem (R .x11 + 16#64) = m.getMem (R .x11 + 16#64) :=
      hko _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
    have k24 : M.getMem (R .x11 + 24#64) = m.getMem (R .x11 + 24#64) :=
      hko _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
    have k104 : M.getMem (l + 104#64) = m.getMem (l + 104#64) :=
      hlko _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
    have k112 : M.getMem (l + 112#64) = m.getMem (l + 112#64) :=
      hlko _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
    have k168 : M.getMem (l + 168#64) = m.getMem (l + 168#64) :=
      hlko _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
    have hpko : ∀ b : Word, (m.getMem (l + 104#64)).toNat ≤ b.toNat →
        b.toNat + 8 ≤ (m.getMem (l + 104#64)).toNat + 24 * (m.getMem (l + 112#64)).toNat →
        M.getMem b = m.getMem b := fun b h1 h2 => by
      rcases hpl trivial with h0 | ⟨-, -, ho⟩
      · omega
      exact kept hM (by omega) (by rcases ho.1 with h | h <;> omega) (by
        have hA := hplA trivial
        unfold Out InRange; unfold Away at hA; rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecCap_eq] at hA ⊢
        omega)
    obtain ⟨kt, kv⟩ := pl_keep hcl0.1 ((hpl trivial).imp id fun h => h.1) hpko
  · unfold InWin at hcw1; omega
  · omega
  · rcases hco.1 with h | h <;> omega
  · have := hco.2; omega
  · rcases (hlo trivial).1 with h | h <;> omega
  · rcases hco.1 with h | h <;> omega
  · have hl1 := hlw.lt
    rw [hlko _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega),
      hlko _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)]
    rcases hpl trivial with h | ⟨h1, h2, h3⟩
    · exact .inl h
    · exact .inr ⟨h1, h2, ⟨h3.1.imp (fun h => by omega) (fun h => by omega), h3.2⟩⟩
  · rw [hko _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega),
      hko _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)]
    exact Multilinear.OwnSliceT.OwnSlice.frame (hpt trivial (R .x11) (by omega) (by omega) (by omega)) hM.1 (by omega)
  · unfold Bus.OnStackB.colW
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [k24, k112]
    exact hcl0.1
  · simp only [osBudgetL, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    exact fit_os_xb (hY trivial) hk1 hkK (osB_le hcl0 k16 k24 k104 k168 kt kv) (hfit trivial)
  -- after `on_stack`
  · have hho := hret1_14
    have hM1 := (hM.call_at slots (by omega) hlim e144 hret1_14 (fun a ha => by
        simp only [Spec.Whir.SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
          Layouts.OptionStackClaim.byteSize] at ha
        omega) keep1_1 hret1_19 hret1_15).1
    have kh : ∀ b : Word, (regs .x10).toNat ≤ b.toNat → b.toNat < (regs .x10).toNat + 24 →
        m1.getMem b = M.getMem b := fun b h1 h2 => keep1_1 b (Tactic.le_of_toNat (by omega)) fun h => by
      simp only [Spec.Whir.SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.OptionStackClaim.byteSize] at h
      omega
    have hwl := hV.1.lt
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have hkb : ∀ b : Word, b.toNat < (env.next M).toNat → m1.getMem b = M.getMem b := fun b hb =>
      keep1_2 b (.inl hb) fun h => by
        simp only [Spec.Whir.SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
          Layouts.OptionStackClaim.byteSize] at h
        omega
    have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    refine pushB env p i L hp hL hnC hnR hmc hdr hstk hal hW hst h2 (e := e) (l := l) (K := K) (k := k - 1) hVm hfit
      (fun R' M' h => ih (k - 1) R' M' (by omega) ⟨h, by omega⟩) _ _
      ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hM1,
        Layout.FormReprT.vecT_keep hV hret1_14.1 kh, ?_⟩, fun _ => ⟨?_, ?_⟩⟩, fun _ => ⟨?_, by omega, ?_⟩⟩
    · simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega)]; omega
    · rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecCap_eq, kh _ (by omega) (by omega),
        kh _ (by omega) (by omega), ← Runtime.VecHdrT.vecPtr_eq, ← Runtime.VecHdrT.vecCap_eq]
      exact hB
    · refine ex_keep (hX trivial) hV hnm hVm kh (fun b hb => keep1_2 b (.inl hb) fun h => ?_) hret1_14.1
      simp only [Spec.Whir.SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.OptionStackClaim.byteSize] at h
      omega
    · exact hret1_16.imp id fun h => ⟨h.1, h.2.1⟩
    · rw [sub_succ hk1 hkK, Nat.add_sub_cancel]
      refine xb_os (hY trivial) hret1_18 ?_ (by rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecCap_eq,
        kh _ (by omega) (by omega)]) (by rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq,
        kh _ (by omega) (by omega)]) (sc_keep hV kh hkb)
      simp only [osBudgetL, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      exact osB_le hcl0 k16 k24 k104 k168 kt kv
    · intro hS
      obtain ⟨ht, hlen⟩ := hret1_17 hS
      rw [Runtime.VecHdrT.vecLen_eq, show top + 18446744073709551480#64 + 8#64 + 16#64 =
        top + 18446744073709551480#64 + 24#64 by rw [BitVec.add_assoc]; rfl] at hlen
      rw [hlen]
      exact lenC_eq hcl0 k16 k24 k104 k168 kt kv ht

/-- `XB` at the loop's entry: `NEXT`, the header and `SC` as at the entry. -/
theorem xb_init {a : Word} {n K : Nat} {m M : MachineState} (hn : env.next M = env.next m)
    (hc : vecCap M a = vecCap m a) (hl : vecLen M a = vecLen m a) (hs : SC n a m → SC n a M) :
    XB env a n m M (K - K) (K - K) := by
  rw [Nat.sub_self]
  exact ⟨by rw [hn, hc]; omega, by rw [hl]; omega, .inl hc, hs⟩

set_option rv_sym.heap true in
/-- **`extend_desugared` never aborts**: the iterator read, `XB` at the entry, the loop from all the claims. -/
theorem totalB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needO needC needR : Nat} (hnO : 144 + needO ≤ need) (hnC : 144 + needC ≤ need)
    (hnR : 144 + needR ≤ need)
    (hos : HoldsT env p L.onStack.idx needO (PreL env)
      (fun regs m r' m' => PostL env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + osBudgetL regs m)
      (Spec.Whir.SretOut Layouts.OptionStackClaim.byteSize))
    (hmc : HoldsT env p L.memcpy.idx needC (CopyPreT false env)
      (fun regs m r' m' => CopyPostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) CopyOut)
    (hdr : HoldsT env p L.doReserveAndHandleGlobal.idx needR (GrowPreB env)
      (fun regs m r' m' => DoReservePostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + gaBudget regs m) GrowOut) :
    specB env p i need := by
  rv_autoT hp stop [2] with [hL]
  replace hpre_19 := fun (_ : True) => hpre_19
  replace hpre_20 := fun (_ : True) => hpre_20
  replace hpre_21 := fun (_ : True) => hpre_21
  replace hpre_23 := fun (_ : True) => hpre_23
  replace hpre_25 := fun (_ : True) => hpre_25
  replace hpre_26 := fun (_ : True) => hpre_26
  replace hpre_27 := fun (_ : True) => hpre_27
  replace hpre_28 := fun (_ : True) => hpre_28
  replace hpre_29 := fun (_ : True) => hpre_29
  replace hpre_30 := fun (_ : True) => hpre_30
  replace hpre_31 := fun (_ : True) => hpre_31
  have hlim144 : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  rv_symT hp stop [28] through [26] with [hL, hlim144]
  have hlay := env.layout
  have hV : VecT env m (regs .x10) 80 := ⟨hpre_6, ⟨hpre_7, hpre_8, hpre_9, hpre_10⟩, hpre_11⟩
  have hwl := hV.1.lt
  have hs : top.toNat ≤ (regs .x10).toNat := hpre_2 ▸ hpre_12
  have kp : ∀ b : Word, top.toNat ≤ b.toNat → (((((((m.setMem (top + 18446744073709551608#64) ret).setMem
      (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem
      (top + 18446744073709551584#64) (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem
      (top + 18446744073709551568#64) (regs .x20)).setMem (top + 18446744073709551560#64) (regs .x21)).getMem b =
      m.getMem b := fun b hb => pro_keep (by omega) hb
  have hP : Mem env ret top regs m (((((((m.setMem (top + 18446744073709551608#64) ret).setMem
      (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem
      (top + 18446744073709551584#64) (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem
      (top + 18446744073709551568#64) (regs .x20)).setMem (top + 18446744073709551560#64) (regs .x21)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT
  have k0 := kp (regs .x10) hs
  have k8 := kp (regs .x10 + 8#64) (by rw [toNat_add_ofNat (by omega)]; omega)
  have hpt0 := hpre_20 trivial
  rw [hpre_2] at hpt0
  have hpk := Whir.StackWeightEvaluateT.pro_keep (env := env) (m := m) (top := top) (v1 := ret) (v2 := regs .x8)
    (v3 := regs .x9) (v4 := regs .x18) (v5 := regs .x19) (v6 := regs .x20) (v7 := regs .x21) (by omega)
  have k16 := kp (regs .x10 + 16#64) (by rw [toNat_add_ofNat (by omega)]; omega)
  refine loopB env p i L hp hL hnO hnC hnR hos hmc hdr (K := nClaims regs m) hk hpre_3 hpre_32 hpre_33 hpre_12 hpre_2
    hV (by unfold nClaims; omega) (fun _ => by
      have h := hpre_31 trivial
      unfold edBudget at h
      rw [← Nat.add_assoc] at h
      exact h) (pts_of hpre_17 (hpre_28 trivial)) ⟨hpre_29 trivial, hpre_30 trivial⟩ hpre_18
    (hpre_2 ▸ hpre_19 trivial) (pts_of hpre_17 hpt0) (hpre_21 trivial) hpre_22
    ⟨hpre_2 ▸ hpre_23 trivial, hpre_24⟩ ⟨hpre_25 trivial, hpre_26 trivial⟩ (hpre_2 ▸ hpre_27 trivial)
    (nClaims regs m) _ _
    ⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hP,
      Layout.FormReprT.vecT_keep hV (by rv_closeT) fun b h1 h2 => kp b (by omega), .inl ?_⟩, fun _ => ?_⟩,
      fun _ => ?_⟩, ?_⟩
  · simp only [Tactic.rf]; unfold nClaims; omega
  · rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecCap_eq,
      k0, k8]
    exact ⟨rfl, rfl⟩
  · have hnx := hP.1.2.1
    rw [hpk.1] at hnx
    refine ex_keep (ex_refl id) hV (Nat.le_refl _) hV (fun b h1 h2 => kp b (by omega))
      (fun b hb => hpk.2 b (.inl (by omega))) (by rw [hpk.1])
  · exact xb_init hpk.1 (by rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecCap_eq, k0])
      (by rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq, k16])
      (sc_keep hV (fun b h1 h2 => kp b (by omega)) fun b hb => hpk.2 b (.inl (by omega)))
  · unfold nClaims; omega

/-- `PreB` at the heap end `hE = NEXT + edBudget`: the vector's header on the stack, the iterator, the claims, the
    layout and the placements `Owned`, so `Placed`; the points `OwnSlice` (`OwnSliceB.lower`). -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + edBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hV, hst, hw1, ha1, ho1, hce, hmod, hcl, hpt, hwl, hal, hol, hAl, hpl⟩, hco, hpA,
    hf⟩, -⟩, -⟩ := h
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  unfold Fits at hf
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  open Rv64mc.Proof.Multilinear.OwnSliceB in
  refine ⟨⟨WinB.VecT.lower hV (.inr (by omega)) hn hge, hst, inWin_lower hw1 ho1 hlim hn hge, ha1, ho1, hce, hmod,
    hcl.imp id fun ⟨hw, ha, ho, hA⟩ => ⟨inWin_lower hw ho hlim hn hge, ha, ho, hA⟩,
    fun j hj => lower (hpt j hj) hlim hn hge, inWin_lower hwl hol hlim hn hge, hal, hol, hAl,
    hpl.imp id fun ⟨hw, ha, ho⟩ => ⟨inWin_lower hw ho hlim hn hge, ha, ho⟩⟩, hco, hpA, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd (by omega)]
  exact Nat.le_of_eq hle

/-- **`extend_desugared`'s heap use**: `NEXT` at most `edBudget` higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostB env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + edBudget regs m) Out :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Runtime.ExtendDesugaredB

/-- info: 'Rv64mc.Proof.Runtime.ExtendDesugaredB.totalB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.ExtendDesugaredB.totalB
