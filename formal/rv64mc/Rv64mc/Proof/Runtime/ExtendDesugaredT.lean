/-
  Rv64mc.Proof.Runtime.ExtendDesugaredT

  `Vec<(StackWeight, E)>::extend_desugared` over `walk`'s `filter_map` of the column claims through
  `ColumnClaim::on_stack` is total (`total`, of `specT`, `ExtendDesugaredT/Parts.lean`), safety only: from the vector
  (at or above the stack pointer, `VecT` of `80`-byte elements), the claims and the layout as `PreT` gives them, it
  returns with the vector `VecT`, its buffer the entry's or allocated since the entry, writing at most its header and
  its buffer at the entry (`Out`), or the run ends with `a0 = 2` where `on_stack` or the buffer's growth does. The
  elements pushed (`on_stack`'s results) are not stated.

  One loop (`loop`, `Total.loop` with the claims left as the measure, `LInv`): `on_stack` of the next claim, then
  (`push`, from its return, `PInv`) nothing for `None`, or for `Some` `do_reserve_and_handle` when the vector is full
  (its buffer then fresh), the element's `80` bytes copied in (`memcpy`) and the length stored (`head_ok`, over
  `mem_buf` and `mem_store`).

  ## Main results

  * `mem_store`, `mem_buf`, `head_ok`, `dst_toNat`, `push`, `pro_keep`, `loop`, `total`
-/

import Rv64mc.Proof.Runtime.ExtendDesugaredT.Parts

namespace Rv64mc.Proof.Runtime.ExtendDesugaredT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Gen.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45 (Link tmpl)

/-- **`Mem` across a store into the vector's header**, at or above `top`. -/
theorem mem_store {env : Env} {ret top a v : Word} {regs : Reg → Word} {m M : MachineState}
    (hlim : env.stackLimit.toNat + 144 ≤ top.toNat) (hM : Mem env ret top regs m M)
    (ht : top.toNat ≤ a.toNat) (ha : Out regs m a) : Mem env ret top regs m (M.setMem a v) := by
  have hlay := env.layout
  refine ⟨Tactic.frame_out hM.1 ha (Tactic.next_ne_of_stack (by omega)),
    by rw [MachineState.code_setMem]; exact hM.2.1,
    Tactic.static_store hM.2.2.1 (.inr (by omega)), hM.2.2.2.keep (K := 56) (by omega) (fun x h1 h2 => ?_) slots⟩
  exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

/-- **`Mem` across a callee from the stack pointer `top - 144` writing at most words of the vector's buffer** (`ptr`
    of capacity `c`, the entry's or allocated since the entry, below `NEXT`). -/
theorem mem_buf {env : Env} {ret top ptr c : Word} {regs : Reg → Word} {m M X : MachineState} {out : Word → Prop}
    (hlim : env.stackLimit.toNat + 144 ≤ top.toNat) (hM : Mem env ret top regs m M)
    (hb : (ptr = vecPtr m (regs .x10) ∧ c = vecCap m (regs .x10)) ∨ (env.next m).toNat ≤ ptr.toNat)
    (hn : ptr.toNat + 80 * c.toNat ≤ (env.next M).toNat)
    (hf : env.Frame (top + 18446744073709551472#64) out M X)
    (ho : ∀ a, out a → ptr.toNat ≤ a.toNat ∧ a.toNat < ptr.toNat + 80 * c.toNat)
    (hk : ∀ a : Word, top + 18446744073709551472#64 ≤ a → ¬ out a → X.getMem a = M.getMem a)
    (hc : X.code = M.code) (hs : env.Static X) : Mem env ret top regs m X := by
  have hlay := env.layout
  have hnM := hM.1.2.1
  have hnm := hM.1.1
  have e472 : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine hM.call slots (by omega) (by omega) hf hc hs (fun a ha => ?_)
    fun a h1 h2 => hk a (Tactic.le_of_toNat (by omega)) fun h => by have := ho a h; omega
  have := ho a ha
  rcases hb with ⟨rfl, rfl⟩ | hb
  · exact Tactic.mw_out (.inr ⟨this.1, this.2⟩)
  · exact Tactic.mw_fresh ⟨by omega, by have := hf.1; omega⟩

/-- **After the element's copy and the length's store**: `Mem` and `VecOk`, from the header before the copy (capacity
    `c`, pointer `q`, length `n` below `c`), the copy writing at most the buffer. -/
theorem head_ok {env : Env} {ret top q c n : Word} {regs : Reg → Word} {m X X2 : MachineState} {out : Word → Prop}
    (hlim : env.stackLimit.toNat + 144 ≤ top.toNat) (hs : top.toNat ≤ (regs .x10).toNat)
    (hM : Mem env ret top regs m X) (hw : InWin env (regs .x10) 24) (hal : (regs .x10).toNat % 8 = 0)
    (hc : X.getMem (regs .x10) = c) (hq : X.getMem (regs .x10 + 8#64) = q)
    (hnc : n.toNat + 1 ≤ c.toNat) (hc63 : c.toNat * 80 < 2 ^ 63) (hq1 : 0x10000000 ≤ q.toNat)
    (hq2 : q.toNat + 80 * c.toNat ≤ (env.next X).toNat) (hq3 : q.toNat % 8 = 0)
    (hb : (q = vecPtr m (regs .x10) ∧ c = vecCap m (regs .x10)) ∨ (env.next m).toNat ≤ q.toNat)
    (hf : env.Frame (top + 18446744073709551472#64) out X X2)
    (ho : ∀ a, out a → q.toNat ≤ a.toNat ∧ a.toNat < q.toNat + 80 * c.toNat)
    (hk : ∀ a : Word, top + 18446744073709551472#64 ≤ a → ¬ out a → X2.getMem a = X.getMem a)
    (hcd : X2.code = X.code) (hst : env.Static X2) :
    Mem env ret top regs m (X2.setMem (regs .x10 + 16#64) (n + 1#64)) ∧
      VecOk env regs m (X2.setMem (regs .x10 + 16#64) (n + 1#64)) := by
  have hlay := env.layout
  have hl := hw.lt
  have hnX := hM.1.2.1
  have e472 : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have hM2 := mem_buf hlim hM (hb.imp (fun h => h) id) hq2 hf ho hk hcd hst
  refine ⟨mem_store hlim hM2 (by omega) (.inl ⟨by omega, by omega⟩), ?_⟩
  have k0 : (X2.setMem (regs .x10 + 16#64) (n + 1#64)).getMem (regs .x10) = c := by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      hk _ (Tactic.le_of_toNat (by omega)) (fun h => by have := ho _ h; omega), hc]
  have k8 : (X2.setMem (regs .x10 + 16#64) (n + 1#64)).getMem (regs .x10 + 8#64) = q := by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      hk _ (Tactic.le_of_toNat (by omega)) (fun h => by have := ho _ h; omega), hq]
  have k16 : (X2.setMem (regs .x10 + 16#64) (n + 1#64)).getMem (regs .x10 + 16#64) = n + 1#64 :=
    MachineState.getMem_setMem_eq
  have hn2 : (env.next X).toNat ≤ (env.next (X2.setMem (regs .x10 + 16#64) (n + 1#64))).toNat := by
    rw [Tactic.next_setMem (Tactic.next_ne_of_stack (by omega))]; exact hf.1
  have hn1 : (n + 1#64).toNat = n.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  refine ⟨⟨hw, ⟨?_, hal, ?_, ?_⟩, ?_⟩, ?_⟩
  · rcases hw with h | h
    · exact .inl ⟨h.1, by simp only [Layouts.RawVecInner.byteSize]; omega⟩
    · exact .inr ⟨h.1, by simp only [Layouts.RawVecInner.byteSize]; omega⟩
  · rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, k0, k8]
    exact .inr ⟨hq1, by unfold Env.Live; omega, hq3⟩
  · rw [Runtime.GrowOne.rvCapAt_eq, k0]; exact hc63
  · rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq, k16, k0, hn1]; exact hnc
  · rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecCap_eq, k0, k8]
    rcases hb with ⟨h1, h2⟩ | h
    · exact .inl ⟨h1, h2⟩
    · exact .inr h

/-- The element's address as the code computes it, `q + 64 n + 16 n`, without overflow. -/
theorem dst_toNat {q n : Word} (h : q.toNat + 80 * n.toNat < 2 ^ 64) :
    (q + (n <<< 6 + n <<< 4)).toNat = q.toNat + 80 * n.toNat := by
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

set_option hygiene false in
/-- `push`'s goals of `memcpy`'s precondition and the head after it, from the element's address `hd`, the buffer's
    facts and `head_ok`'s. -/
local macro "copy_goals" hk:ident hcode:ident hstat:ident hf:ident : tactic => `(tactic| (
  · rw [hd]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  · intro _ b h1 h2
    simp only [InRange, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, hd, e136] at h1 h2
    omega
  · simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, OffStack, hd, e136, e144, inWindow_iff]
    exact .inr ⟨.inl ⟨by omega, by omega⟩, .inl (by omega), .inr ⟨by omega, by omega⟩, .inr (by omega)⟩
  · obtain ⟨hM', hV'⟩ := head_ok (out := _) hlim hs hMX hV.1 hV.2.1.2.1 rfl rfl hnc hcX hq1 hq2 hq3 hbX $hf
      (fun a ha => by
        simp only [CopyOut, DwordsOf, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
          BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at ha
        rw [toNat_alignToDword, hd] at ha
        omega) $hk $hcode $hstat
    exact hhead _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h21, hM', hV'⟩))

set_option rv_sym.heap true in
/-- **After `on_stack`**: nothing for `None`; for `Some`, the growth when full, the copy, the length; back to the loop's
    head. -/
theorem push (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needR : Nat} (hnC : 144 + needC ≤ need) (hnR : 144 + needR ≤ need)
    (hmc : MemcpyT.MemcpySpecT env p L.memcpy.idx needC)
    (hdr : DoReserveT.DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hst : (regs .x2).toNat ≤ (regs .x10).toNat) (h2 : regs .x2 = top) {e l : Word} {k : Nat}
    (hhead : ∀ R M, LInv env ret top regs m e l k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PInv env ret top regs m e l k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 40, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h21, hM, hV, hB⟩ := id hI
  rv_introT hI
  rv_symT hp stop [28] through [26, 52] with [hL, hlim] using [hmc, hdr]
  -- `None`: the next claim
  · exact hhead _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h21, hM, hV, hB⟩
  all_goals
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
    have hMX : Mem env ret top regs m m1 := hM.call slots (by omega) (by omega) hret1_14 hret1_23 hret1_15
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
  copy_goals keep2_1 hret2_19 hret2_15 hret2_14
  -- room: the element after the last
  all_goals
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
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
  copy_goals keep3_1 hret3_19 hret3_15 hret3_14

-- One run of the executor over `on_stack`'s call and both outcomes of the loop's test, and the claim's facts for
-- `on_stack`'s precondition, in one declaration, pass the default budget.
/-- The prologue's seven stores (`top - 8` to `top - 56`) keep every word at or above `top`. -/
theorem pro_keep {m : MachineState} {top a0 a1 a2 a3 a4 a5 a6 b : Word} (h56 : 56 ≤ top.toNat)
    (hb : top.toNat ≤ b.toNat) :
    (((((((m.setMem (top + 18446744073709551608#64) a0).setMem (top + 18446744073709551600#64) a1).setMem
      (top + 18446744073709551592#64) a2).setMem (top + 18446744073709551584#64) a3).setMem
      (top + 18446744073709551576#64) a4).setMem (top + 18446744073709551568#64) a5).setMem
      (top + 18446744073709551560#64) a6).getMem b = m.getMem b := by
  have ne : ∀ o : Word, ∀ k, o.toNat + k = 2 ^ 64 → 8 ≤ k → k ≤ 56 → b ≠ top + o := fun o k ho h1 h2 =>
    Tactic.ne_of_toNat (by rw [BitVec.toNat_add]; omega)
  rw [MachineState.getMem_setMem_ne (ne _ 56 rfl (by omega) (by omega)),
    MachineState.getMem_setMem_ne (ne _ 48 rfl (by omega) (by omega)),
    MachineState.getMem_setMem_ne (ne _ 40 rfl (by omega) (by omega)),
    MachineState.getMem_setMem_ne (ne _ 32 rfl (by omega) (by omega)),
    MachineState.getMem_setMem_ne (ne _ 24 rfl (by omega) (by omega)),
    MachineState.getMem_setMem_ne (ne _ 16 rfl (by omega) (by omega)),
    MachineState.getMem_setMem_ne (ne _ 8 rfl (by omega) (by omega))]

-- One executor run over a pass (`on_stack`'s call, the push and its `reserve` branch) and the closings of both
-- branches in one declaration exceed the default budget.
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **The loop**, from its head: the return when no claim is left, else `on_stack` of the next and `push`; one claim
    fewer left. -/
theorem loop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needO needC needR : Nat} (hnO : 144 + needO ≤ need) (hnC : 144 + needC ≤ need)
    (hnR : 144 + needR ≤ need)
    (hos : Bus.OnStackT.specT env p L.onStack.idx needO) (hmc : MemcpyT.MemcpySpecT env p L.memcpy.idx needC)
    (hdr : DoReserveT.DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsT.post env (PostT env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hst : (regs .x2).toNat ≤ (regs .x10).toNat) (h2 : regs .x2 = top) {c0 e l : Word}
    (hce : (e.toNat - c0.toNat) % 48 = 0)
    (hcw : e = c0 ∨ InWin env c0 (e.toNat - c0.toNat) ∧ c0.toNat % 8 = 0 ∧
      env.Owned m top c0 (e.toNat - c0.toNat) ∧
      Away m (regs .x10) c0 (e.toNat - c0.toNat))
    (hpt : ∀ c : Word, c0.toNat ≤ c.toNat → c.toNat + 48 ≤ e.toNat →
      OwnSlice env m top (m.getMem (c + 8#64)) (m.getMem (c + 16#64)).toNat)
    (hlw : InWin env l 192) (hla : l.toNat % 8 = 0) (hlo : env.Owned m top l 192) (hlA : Away m (regs .x10) l 192)
    (hpl : (m.getMem (l + 112#64)).toNat = 0 ∨
      InWin env (m.getMem (l + 104#64)) (24 * (m.getMem (l + 112#64)).toNat) ∧
      (m.getMem (l + 104#64)).toNat % 8 = 0 ∧
      env.Owned m top (m.getMem (l + 104#64)) (24 * (m.getMem (l + 112#64)).toNat)) :
    ∀ k R M, LInv env ret top regs m e l k R M ∧ c0.toNat + 48 * k ≤ e.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) _ fun k R M hI ih => ?_
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, h11, hM, hV, hB⟩, hck⟩ := id hI
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  replace hcw := fun (_ : True) => hcw
  replace hpt := fun (_ : True) => hpt
  replace hlo := fun (_ : True) => hlo
  replace hlA := fun (_ : True) => hlA
  replace hpl := fun (_ : True) => hpl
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
  · have := hV.2.2; rwa [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq] at this
  · simp only [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecCap_eq] at hB; exact hB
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
    exact Multilinear.OwnSliceT.OwnSlice.frame (hpt trivial (R .x11) (by omega) (by omega)) hM.1 (by omega)
  -- after `on_stack`
  · have hho := hret1_14
    have hM1 := (hM.call_at slots (by omega) hlim e144 hret1_14 (fun a ha => by
        simp only [Spec.Whir.SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
          Layouts.OptionStackClaim.byteSize] at ha
        omega) keep1_1 hret1_17 hret1_15).1
    have kh : ∀ b : Word, (regs .x10).toNat ≤ b.toNat → b.toNat < (regs .x10).toNat + 24 →
        m1.getMem b = M.getMem b := fun b h1 h2 => keep1_1 b (Tactic.le_of_toNat (by omega)) fun h => by
      simp only [Spec.Whir.SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.OptionStackClaim.byteSize] at h
      omega
    have hwl := hV.1.lt
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    refine push env p i L hp hL hnC hnR hmc hdr hstop hstk hal hW hst h2 (e := e) (l := l) (k := k - 1)
      (fun R' M' h => ih (k - 1) R' M' (by omega) ⟨h, by omega⟩) _ _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hM1,
        Layout.FormReprT.vecT_keep hV hret1_14.1 kh, ?_⟩
    · simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega)]; omega
    · rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecCap_eq, kh _ (by omega) (by omega),
        kh _ (by omega) (by omega), ← Runtime.VecHdrT.vecPtr_eq, ← Runtime.VecHdrT.vecCap_eq]
      exact hB

set_option rv_sym.heap true in
/-- **`extend_desugared` is total**: the iterator read, the loop from all the claims. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needO needC needR : Nat} (hnO : 144 + needO ≤ need) (hnC : 144 + needC ≤ need)
    (hnR : 144 + needR ≤ need)
    (hos : Bus.OnStackT.specT env p L.onStack.idx needO) (hmc : MemcpyT.MemcpySpecT env p L.memcpy.idx needC)
    (hdr : DoReserveT.DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR) :
    specT env p i need := by
  rv_autoT hp stop [2] with [hL]
  replace hpre_19 := fun (_ : True) => hpre_19
  replace hpre_20 := fun (_ : True) => hpre_20
  replace hpre_21 := fun (_ : True) => hpre_21
  replace hpre_23 := fun (_ : True) => hpre_23
  replace hpre_25 := fun (_ : True) => hpre_25
  replace hpre_26 := fun (_ : True) => hpre_26
  replace hpre_27 := fun (_ : True) => hpre_27
  rv_symT hp stop [28] through [26] with [hL, (by omega : env.stackLimit.toNat + 144 ≤ top.toNat)]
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
  refine loop env p i L hp hL hnO hnC hnR hos hmc hdr hstop hk hpre_3 hpre_28 hpre_29 hpre_12 hpre_2 hpre_18
    (hpre_2 ▸ hpre_19 trivial) (hpre_2 ▸ hpre_20 trivial) (hpre_21 trivial) hpre_22
    ⟨hpre_2 ▸ hpre_23 trivial, hpre_24⟩ ⟨hpre_25 trivial, hpre_26 trivial⟩ (hpre_2 ▸ hpre_27 trivial)
    (((m.getMem (regs .x11 + 8#64)).toNat - (m.getMem (regs .x11)).toNat) / 48) _ _
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hP,
      Layout.FormReprT.vecT_keep hV (by rv_closeT) fun b h1 h2 => kp b (by omega), .inl ?_⟩, ?_⟩
  · simp only [Tactic.rf]; omega
  · rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecCap_eq,
      k0, k8]
    exact ⟨rfl, rfl⟩
  · omega

end Rv64mc.Proof.Runtime.ExtendDesugaredT

/-- info: 'Rv64mc.Proof.Runtime.ExtendDesugaredT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.ExtendDesugaredT.total
