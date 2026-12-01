/-
  Rv64mc.Proof.Runtime.ExtendDesugaredB.Push

  `extend_desugared`'s push with no abort (`pushB`): `ExtendDesugaredWT.push` with `do_reserve_and_handle` through its
  no-abort contract (`GrowPreB`, its `Fits` from `XB`'s running bound by `fit_ga`) and `memcpy` through its
  `NEXT`-keeping one, the loop's invariants extended by `XB` (`LInvB`, `PInvB`), `XB` carried across the push
  (`xb_room`, `xb_grow`), with `SC` beside `Ex` (`exsc_push`).

  ## Main definitions

  * `LInvB`, `PInvB`

  ## Main results

  * `xb_room`, `xb_grow`, `exsc_push`, `pushB`
-/

import Rv64mc.Proof.Runtime.ExtendDesugaredB.Defs

namespace Rv64mc.Proof.Runtime.ExtendDesugaredB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.ExtendDesugaredT
open Rv64mc.Proof.Runtime.ExtendDesugaredWT (LInvW PInvW Ex Elems SlotOk ex_push words_of_bytes pre_live)
open Rv64mc.Proof.Runtime.GrowAmortizedB (GrowPreB CapBound gaBudget)
open Rv64mc.Proof.Runtime.DoReserveB (DoReservePostB)
open Rv64mc.Gen.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45 (Link tmpl)

/-- `LInvW` and `XB` (`K - k` claims done), hidden from the executor. -/
def LInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (e l : Word) (K k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  LInvW env ret top regs m e l k R M ∧ (True → XB env (regs .x10) (nOf l m) m M (K - k) (K - k))

/-- `PInvW`, `XB` (`K - k` claims' `on_stack` done, at most `K - k - 1` pushed), a claim taken, and the slot's
    point `stack_log` long when it is an `Eq` weight, hidden from the executor. -/
def PInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (e l : Word) (K k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  PInvW env ret top regs m e l k R M ∧
    (True → XB env (regs .x10) (nOf l m) m M (K - k) (K - k - 1) ∧ k + 1 ≤ K ∧
      (M.getMem (top + 18446744073709551480#64) = 0x8000000000000000#64 →
        (M.getMem (top + 18446744073709551480#64 + 24#64)).toNat = nOf l m))

variable {env : Env}

/-- **`XB` across a push into room**: the capacity kept, one element more, `NEXT` no higher. -/
theorem xb_room {a : Word} {n j : Nat} {m M F : MachineState} (h : XB env a n m M j (j - 1)) (hj : 1 ≤ j)
    (hnF : (env.next F).toNat ≤ (env.next M).toNat) (hc : vecCap F a = vecCap M a)
    (hl : (vecLen F a).toNat = (vecLen M a).toNat + 1) (hs : SC n a M → SC n a F) : XB env a n m F j j := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by rw [hc]; omega, by omega, ?_, fun h => hs (h4 h)⟩
  rw [hc]
  rcases h3 with h | h
  · exact .inl h
  · exact .inr (by omega)

/-- **`XB` across a push after a growth** from a full capacity `c` to `c'` above it, at most `max(2 c, c + 1, 8)`. -/
theorem xb_grow {a : Word} {n j : Nat} {m M F : MachineState} (h : XB env a n m M j (j - 1)) (hj : 1 ≤ j)
    (hfull : (vecCap M a).toNat = (vecLen M a).toNat)
    (hnF : (env.next F).toNat ≤ (env.next M).toNat + (240 * (vecLen M a).toNat + 727))
    (hc1 : (vecLen M a).toNat + 1 ≤ (vecCap F a).toNat)
    (hcb : CapBound (vecLen M a).toNat ((vecLen M a).toNat + 1) (vecCap F a).toNat)
    (hl : (vecLen F a).toNat = (vecLen M a).toNat + 1) (hs : SC n a M → SC n a F) : XB env a n m F j j := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [hfull] at h1
  refine ⟨xb_ga h1 hnF hc1, by omega, .inr ?_, fun h => hs (h4 h)⟩
  unfold CapBound at hcb
  omega

/-- **`Ex` and `SC` after a push** (`ex_push`, `sc_push`), the slot's point `N` long. -/
theorem exsc_push {N : Nat} {T a s q c n d : Word} {m M X X2 : MachineState} {H0 : Prop}
    (hlim : env.stackLimit.toNat + 144 ≤ T.toNat) (ha : T.toNat ≤ a.toNat) (haw : a.toNat + 24 < 2 ^ 64)
    (hVm : VecT env m a 80) (hnm : (env.next m).toNat ≤ (env.next M).toNat)
    (hEx : Ex env T a m M H0) (hS0 : M.getMem s = 0x8000000000000000#64) (hSv : VecT env M (s + 8#64) 16)
    (hs1 : s.toNat + 136 = T.toNat) (hsal : s.toNat % 8 = 0)
    (hn : M.getMem (a + 16#64) = n) (hq : X.getMem (a + 8#64) = q)
    (hnc : n.toNat + 1 ≤ c.toNat) (hc63 : c.toNat * 80 < 2 ^ 63) (hq1 : 0x10000000 ≤ q.toNat)
    (hq2 : q.toNat + 80 * c.toNat ≤ (env.next X).toNat) (hq3 : q.toNat % 8 = 0)
    (hnMX : (env.next M).toNat ≤ (env.next X).toNat)
    (hG1 : ∀ j, j < n.toNat → ∀ k, k < 80 → k % 8 = 0 →
      X.getMem (q + BitVec.ofNat 64 (80 * j + k)) = M.getMem (vecPtr M a + BitVec.ofNat 64 (80 * j + k)))
    (hG2 : ∀ b : Word, (vecPtr m a).toNat ≤ b.toNat → b.toNat < (vecPtr m a).toNat + 80 * (vecLen m a).toNat →
      X.getMem b = M.getMem b)
    (hG3 : ∀ k, k < 80 → k % 8 = 0 → X.getMem (s + BitVec.ofNat 64 k) = M.getMem (s + BitVec.ofNat 64 k))
    (hG5 : (vecLen m a).toNat = 0 ∨ (vecPtr m a).toNat + 80 * (vecLen m a).toNat ≤ q.toNat + 80 * n.toNat)
    (hd : d = q + BitVec.ofNat 64 (80 * n.toNat))
    (hcp : ∀ k, k < 80 → k % 8 = 0 → X2.getMem (d + BitVec.ofNat 64 k) = X.getMem (s + BitVec.ofNat 64 k))
    (hck : ∀ b : Word, (b.toNat < (env.next X).toNat ∨ T.toNat - 144 ≤ b.toNat) →
      (b.toNat < q.toNat + 80 * n.toNat ∨ q.toNat + 80 * n.toNat + 80 ≤ b.toNat) → X2.getMem b = X.getMem b)
    (hnX2 : (env.next X).toNat ≤ (env.next X2).toNat) (hnX2e : (env.next X2).toNat ≤ env.heapEnd.toNat)
    (hSl : (M.getMem (s + 24#64)).toNat = N) :
    Ex env T a m (X2.setMem (a + 16#64) (n + 1#64)) H0 ∧
      (SC N a M → SC N a (X2.setMem (a + 16#64) (n + 1#64))) :=
  ⟨ex_push hlim ha haw hVm hnm hEx hS0 hSv hs1 hsal hn hq hnc hc63 hq1 hq2 hq3 hnMX hG1 hG2 hG3 hG5 hd hcp hck hnX2
    hnX2e, fun h => sc_push hlim ha haw h hS0 hSl hn hq hnc hq2 (hnX2.trans hnX2e) hG1 hG3 hd hcp hck⟩

set_option hygiene false in
/-- `pushB`'s goals of `memcpy`'s precondition and the head's `Mem` and `VecOk` after it, from the element's address
    `hd`, the buffer's facts and `head_ok`'s. -/
local macro "copy_goalsB" hk:ident hcode:ident hstat:ident hf:ident : tactic => `(tactic| (
  · rw [hd]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  · intro _ b h1 h2
    simp only [InRange, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, hd, e136] at h1 h2
    omega
  · simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, OffStack, hd, e136, e144, inWindow_iff]
    exact .inr ⟨.inl ⟨by omega, by omega⟩, .inl (by omega), .inr ⟨by omega, by omega⟩, .inr (by omega)⟩
  obtain ⟨hM', hV'⟩ := head_ok (out := _) hlim hs hMX hV.1 hV.2.1.2.1 rfl rfl hnc hcX hq1 hq2 hq3 hbX $hf
    (fun a ha => by
      simp only [CopyOut, DwordsOf, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at ha
      rw [toNat_alignToDword, hd] at ha
      omega) $hk $hcode $hstat))

/-- `XB` with a looser count of elements pushed. -/
theorem xb_mono {a : Word} {n j jl jl' : Nat} {m M : MachineState} (h : XB env a n m M j jl) (hl : jl ≤ jl') :
    XB env a n m M j jl' :=
  ⟨h.1, by have := h.2.1; omega, h.2.2⟩

theorem len_le {lM L K k : Nat} (h : lM ≤ L + (K - k - 1)) (hk : k + 1 ≤ K) : lM + 1 ≤ L + K := by omega

theorem len_le_bound {lM L K k : Nat} (h : lM ≤ L + (K - k - 1)) (hk : k + 1 ≤ K) :
    lM + 1 ≤ 2 * (L + K) + 8 := by omega

/-- `grow_amortized`'s byte count bounded, from the capacity bound's `gSum` within the heap. -/
theorem cap_small {c G H : Nat} (hc : c + 1 ≤ G) (hG : gSum G ≤ H) (hH : H < 2 ^ 64) :
    (2 * c + c + 1 + 8) * 80 < 2 ^ 63 := by
  by_contra h
  have h1 : 2 ^ 40 ≤ G := by omega
  have h2 := Nat.mul_le_mul h1 h1
  unfold gSum at hG
  have h3 : G * G ≤ 120 * G * G := by nlinarith
  norm_num at h2
  omega

theorem ga_eq (c : Nat) : (2 * c + c + (1#64 : Word).toNat + 8) * (80#64 : Word).toNat + 7 = 240 * c + 727 := by
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; ring

theorem le_chain {a b c d : Nat} (h1 : a = b) (h2 : b ≤ c + 0) (h3 : c ≤ d) : a ≤ d := by omega

-- One executor run over both pushes (`do_reserve_and_handle`'s no-abort precondition and post, `memcpy`'s) and the
-- closings of `Ex`, `SC` and `XB` in one declaration exceed the default budget.
set_option maxHeartbeats 800000 in
set_option rv_sym.heap true in
/-- **After `on_stack`, with no abort**: nothing for `None`; for `Some`, the growth when full, the copy, the length;
    back to the loop's head, `XB` carried. -/
theorem pushB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needR : Nat} (hnC : 144 + needC ≤ need) (hnR : 144 + needR ≤ need)
    (hmc : HoldsT env p L.memcpy.idx needC (CopyPreT false env)
      (fun regs m r' m' => CopyPostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) CopyOut)
    (hdr : HoldsT env p L.doReserveAndHandleGlobal.idx needR (GrowPreB env)
      (fun regs m r' m' => DoReservePostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + gaBudget regs m) GrowOut)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hst : (regs .x2).toNat ≤ (regs .x10).toNat) (h2 : regs .x2 = top) {e l : Word} {K k : Nat}
    (hVm : VecT env m (regs .x10) 80)
    (hfit : True → (env.next m).toNat + K * osMax (nOf l m) +
      gSum (2 * ((vecLen m (regs .x10)).toNat + K) + 8) ≤ env.heapEnd.toNat)
    (hhead : ∀ R M, LInvB env ret top regs m e l K k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PInvB env ret top regs m e l K k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 40, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI0
  obtain ⟨⟨hI, hX⟩, hY⟩ := hI0
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h21, hM, hV, hB⟩ := id hI
  rv_introT hI
  rv_symT hp stop [28] through [26, 52] with [hL, hlim] using [hmc, hdr]
  -- `None`: the next claim
  · exact hhead _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h21, hM, hV, hB⟩,
      fun _ => (hX trivial).1⟩, fun _ => xb_mono (hY trivial).1 (Nat.sub_le _ _)⟩
  all_goals
    have hEx := (hX trivial).1
    have hlay := env.layout
    have hhe := hW.heapEnd_le
    have hna := hW.nextAddr_ge
    have hnM := hM.1.2.1
    have hnm := hM.1.1
    have hs : top.toNat ≤ (regs .x10).toNat := h2 ▸ hst
    have hwl := hV.1.lt
    have e136 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e144 : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hB0 := hV.2.1.2.2.1
    have hC0 := hV.2.1.2.2.2
    have hl0 := hV.2.2
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq] at hB0
    rw [Runtime.GrowOne.rvCapAt_eq] at hC0
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq] at hl0
  -- full: `do_reserve_and_handle` grows the buffer to hold one more
  · rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq]; exact hB0.live
  · have hl1 := len_le_bound (hY trivial).1.2.1 (hY trivial).2.1
    rw [Runtime.GrowOne.rvCapAt_eq, ← hc]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    exact cap_small hl1 ((Nat.le_add_left _ _).trans (hfit trivial)) env.heapEnd.isLt
  · have hA := (hY trivial).1.1
    rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecCap_eq, ← hc] at hA
    simp only [gaBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Runtime.GrowOne.rvCapAt_eq]
    rw [← hc, ga_eq]
    exact fit_ga hA (len_le (hY trivial).1.2.1 (hY trivial).2.1) (Nat.sub_le _ _) (hfit trivial)
  all_goals try
    have hcap1 := hret1_16
    have hF1 := hret1_17
    have hBf1 := hret1_21
    have hC1 := hret1_22
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq] at hF1 hBf1
    rw [Runtime.GrowOne.rvCapAt_eq] at hC1 hcap1
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hcap1 hF1 hBf1 hC1
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    have hMX : Mem env ret top regs m m1 := hM.call slots (by omega) (by omega) hret1_14 hret1_25 hret1_15
      (fun a ha => Tactic.mw_out (.inl (by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Runtime.GrowOne.rvCapAt_eq,
          Runtime.GrowOne.rvPtrAt_eq] at ha
        rcases ha with rfl | rfl
        · exact ⟨Nat.le_refl _, by omega⟩
        · exact ⟨by omega, by omega⟩)))
      fun a h1 h2 => keep1_1 a (Tactic.le_of_toNat (by omega)) fun h => by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Runtime.GrowOne.rvCapAt_eq,
          Runtime.GrowOne.rvPtrAt_eq] at h
        rcases h with h | h <;> (subst h; omega)
    have hnc : (M.getMem (regs .x10 + 16#64)).toNat + 1 ≤ (m1.getMem (regs .x10)).toNat := hcap1
    have hcX := hC1
    obtain ⟨hq1, hqL, hq3⟩ := hBf1.resolve_left (by omega)
    unfold Env.Live at hqL
    have hq2 : (m1.getMem (regs .x10 + 8#64)).toNat + 80 * (m1.getMem (regs .x10)).toNat ≤ (env.next m1).toNat := by
      omega
    have hbX : (m1.getMem (regs .x10 + 8#64) = vecPtr m (regs .x10) ∧
        m1.getMem (regs .x10) = vecCap m (regs .x10)) ∨ (env.next m).toNat ≤ (m1.getMem (regs .x10 + 8#64)).toNat :=
      .inr (by have := hF1.1; omega)
    have hn1 := hret1_14.2.1
    have hd := dst_toNat (q := m1.getMem (regs .x10 + 8#64)) (n := M.getMem (regs .x10 + 16#64)) (by omega)
  copy_goalsB keep2_1 hret2_20 hret2_15 hret2_14
  · have hb1 := hret1_18
    simp only [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod] at hb1
    have hcn := congrArg BitVec.toNat hc
    have hb2 := hret2_17
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hb2
    rw [Whir.EvaluateBasisT.end80] at hb2
    have hd' := hd
    rw [Whir.EvaluateBasisT.end80] at hd'
    have hS0 := ((hX trivial).2.resolve_left hc_1).1
    have hSl := (hY trivial).2.2 hS0
    have kc : m2.getMem (regs .x10) = m1.getMem (regs .x10) := keep2_1 _ (Tactic.le_of_toNat (by omega)) fun ha => by
      simp only [CopyOut, DwordsOf, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at ha
      rw [toNat_alignToDword, hd] at ha
      omega
    have hcF : (m2.setMem (regs .x10 + 16#64) (M.getMem (regs .x10 + 16#64) + 1#64)).getMem (regs .x10) =
        m1.getMem (regs .x10) := by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), kc]
    have hlF : ((m2.setMem (regs .x10 + 16#64) (M.getMem (regs .x10 + 16#64) + 1#64)).getMem
        (regs .x10 + 16#64)).toNat = (M.getMem (regs .x10 + 16#64)).toNat + 1 := by
      rw [MachineState.getMem_setMem_eq, BitVec.toNat_add]; simp; omega
    have hnF : env.next (m2.setMem (regs .x10 + 16#64) (M.getMem (regs .x10 + 16#64) + 1#64)) = env.next m2 :=
      Tactic.next_setMem (Tactic.next_ne_of_stack (by omega))
    have hnga := hret1_24
    simp only [gaBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Runtime.GrowOne.rvCapAt_eq] at hnga
    rw [← hc, ga_eq] at hnga
    have hcb := hret1_23
    simp only [Runtime.GrowOne.rvCapAt_eq, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hcb
    rw [← hc] at hcb
    suffices hES : Ex env top (regs .x10) m
        (m2.setMem (regs .x10 + 16#64) (M.getMem (regs .x10 + 16#64) + 1#64)) (Elems env m top (regs .x10)) ∧
        (SC (nOf l m) (regs .x10) M →
          SC (nOf l m) (regs .x10) (m2.setMem (regs .x10 + 16#64) (M.getMem (regs .x10 + 16#64) + 1#64))) by
      exact hhead _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h21, hM', hV'⟩,
        fun _ => hES.1⟩, fun _ => xb_grow (hY trivial).1 (Nat.sub_pos_of_lt (hY trivial).2.1)
          (by rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecLen_eq, hc])
          (le_chain (congrArg BitVec.toNat hnF) hret2_19 hnga)
          (by rw [Runtime.VecHdrT.vecCap_eq, hcF]; exact hnc)
          (by rw [Runtime.VecHdrT.vecCap_eq, hcF]; exact hcb) hlF hES.2⟩
    refine (exsc_push (T := top) hlim hs (by omega) hVm hnm hEx hS0
      ((hX trivial).2.resolve_left hc_1).2 (by omega) (by omega) rfl rfl hnc hcX hq1 hq2 hq3 hret1_14.1
      (fun j hj k hk hk8 => ?_) (fun b h1 h2 => ?_) (fun k hk hk8 => ?_) ?_ rfl
      (fun k hk hk8 => ?_) (fun b h1 h2 => ?_) hret2_14.1 hret2_14.2.1 hSl)
    · rcases hB0 with h0 | ⟨-, hpl, hpa⟩
      · omega
      unfold Env.Live at hpl
      exact words_of_bytes hq3 hpa (by omega) (by omega) hb1 (by omega) (by omega)
    · have := pre_live hVm (by omega)
      refine keep1_2 b (.inl (by omega)) fun h => ?_
      simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Runtime.GrowOne.rvCapAt_eq,
        Runtime.GrowOne.rvPtrAt_eq] at h
      rcases h with h | h <;> (subst h; omega)
    · have e := toNat_add_ofNat (a := top + 18446744073709551480#64) (k := k) (by rw [e136]; omega)
      refine keep1_1 _ (Tactic.le_of_toNat (by rw [e, e144, e136]; omega)) fun h => ?_
      simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Runtime.GrowOne.rvCapAt_eq,
        Runtime.GrowOne.rvPtrAt_eq] at h
      rw [e136] at e
      rcases h with h | h <;> (rw [h] at e; omega)
    · rcases Nat.eq_zero_or_pos (vecLen m (regs .x10)).toNat with h0 | h0
      · exact .inl h0
      · have := pre_live hVm (by omega); have := hF1.1; exact .inr (by omega)
    · exact words_of_bytes (by omega) (by omega) (by omega) (by omega) hb2 (by omega) hk8
    · refine keep2_2 b (by rw [e144]; omega) fun ha => ?_
      simp only [CopyOut, DwordsOf, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at ha
      rw [toNat_alignToDword, hd] at ha
      omega
  -- room: the element after the last
  all_goals
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    have hne : (M.getMem (regs .x10 + 16#64)).toNat ≠ (M.getMem (regs .x10)).toNat :=
      fun h => hc (BitVec.eq_of_toNat_eq h)
    have hMX := hM
    have hnc : (M.getMem (regs .x10 + 16#64)).toNat + 1 ≤ (M.getMem (regs .x10)).toNat := by omega
    have hcX := hC0
    obtain ⟨hq1, hqL, hq3⟩ := hB0.resolve_left (by omega)
    unfold Env.Live at hqL
    have hq2 : (M.getMem (regs .x10 + 8#64)).toNat + 80 * (M.getMem (regs .x10)).toNat ≤ (env.next M).toNat := by
      omega
    have hbX : (M.getMem (regs .x10 + 8#64) = vecPtr m (regs .x10) ∧
        M.getMem (regs .x10) = vecCap m (regs .x10)) ∨
        (env.next m).toNat ≤ (M.getMem (regs .x10 + 8#64)).toNat := by
      rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecCap_eq] at hB
      exact hB
    have hd := dst_toNat (q := M.getMem (regs .x10 + 8#64)) (n := M.getMem (regs .x10 + 16#64)) (by omega)
  copy_goalsB keep3_1 hret3_20 hret3_15 hret3_14
  · have hb2 := hret3_17
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hb2
    rw [Whir.EvaluateBasisT.end80] at hb2
    have hd' := hd
    rw [Whir.EvaluateBasisT.end80] at hd'
    have hS0 := ((hX trivial).2.resolve_left hc_1).1
    have hSl := (hY trivial).2.2 hS0
    have kc : m3.getMem (regs .x10) = M.getMem (regs .x10) := keep3_1 _ (Tactic.le_of_toNat (by omega)) fun ha => by
      simp only [CopyOut, DwordsOf, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at ha
      rw [toNat_alignToDword, hd] at ha
      omega
    have hcF : (m3.setMem (regs .x10 + 16#64) (M.getMem (regs .x10 + 16#64) + 1#64)).getMem (regs .x10) =
        M.getMem (regs .x10) := by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), kc]
    have hlF : ((m3.setMem (regs .x10 + 16#64) (M.getMem (regs .x10 + 16#64) + 1#64)).getMem
        (regs .x10 + 16#64)).toNat = (M.getMem (regs .x10 + 16#64)).toNat + 1 := by
      rw [MachineState.getMem_setMem_eq, BitVec.toNat_add]; simp; omega
    have hnF : env.next (m3.setMem (regs .x10 + 16#64) (M.getMem (regs .x10 + 16#64) + 1#64)) = env.next m3 :=
      Tactic.next_setMem (Tactic.next_ne_of_stack (by omega))
    suffices hES : Ex env top (regs .x10) m
        (m3.setMem (regs .x10 + 16#64) (M.getMem (regs .x10 + 16#64) + 1#64)) (Elems env m top (regs .x10)) ∧
        (SC (nOf l m) (regs .x10) M →
          SC (nOf l m) (regs .x10) (m3.setMem (regs .x10 + 16#64) (M.getMem (regs .x10 + 16#64) + 1#64))) by
      exact hhead _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h21, hM', hV'⟩,
        fun _ => hES.1⟩, fun _ => xb_room (hY trivial).1 (Nat.sub_pos_of_lt (hY trivial).2.1)
          (le_chain (congrArg BitVec.toNat hnF) hret3_19 (Nat.le_refl _))
          (by rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecCap_eq, hcF]) hlF hES.2⟩
    refine (exsc_push (T := top) hlim hs (by omega) hVm hnm hEx hS0
      ((hX trivial).2.resolve_left hc_1).2 (by omega) (by omega) rfl rfl hnc hcX hq1 hq2 hq3 (Nat.le_refl _)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_ rfl
      (fun k hk hk8 => ?_) (fun b h1 h2 => ?_) hret3_14.1 hret3_14.2.1 hSl)
    · rcases hbX with ⟨h1, -⟩ | h
      · have h1' : M.getMem (regs .x10 + 8#64) = vecPtr m (regs .x10) := h1
        have := hEx.1
        have h16 : (vecLen m (regs .x10)).toNat ≤ (M.getMem (regs .x10 + 16#64)).toNat := this
        rw [h1']
        exact .inr (by omega)
      · rcases Nat.eq_zero_or_pos (vecLen m (regs .x10)).toNat with h0 | h0
        · exact .inl h0
        · have := pre_live hVm (by omega); exact .inr (by omega)
    · exact words_of_bytes (by omega) (by omega) (by omega) (by omega) hb2 (by omega) hk8
    · refine keep3_2 b (by rw [e144]; omega) fun ha => ?_
      simp only [CopyOut, DwordsOf, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at ha
      rw [toNat_alignToDword, hd] at ha
      omega

end Rv64mc.Proof.Runtime.ExtendDesugaredB
