/-
  Rv64mc.Proof.Bytecode.BytecodeNewLoopT

  `Bytecode::new`'s blocks loop (`loop114`, from instruction 228, label 114): each pass takes the next chunk of at
  most `0x4000` words of the slice, calls `block_members` on it with the result at `sp + 0x20`, and moves the
  result's header into the blocks' buffer `Bk` at block `i` (`pass_ok`: `BlocksT` and `After` one block further,
  `Mem` kept). The measure is the chunks left after this one; the exit goes to the tail (`BytecodeNewPartsT.tail`).

  ## Main definitions

  * `LInv114`, `st3`

  ## Main results

  * `pass_ok`, `loop114`
-/

import Rv64mc.Proof.Bytecode.BytecodeNewPartsT

namespace Rv64mc.Proof.Bytecode.BytecodeNewT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Bytecode.MembersReprT (ElemT MembersT MembersVecT)
open Rv64mc.Proof.Bytecode.BlocksReprT (BlocksT After)
open Rv64mc.Proof.Bytecode.GroupByWordT (ne_of_toNat toNat_neg)
open Rv64mc.Gen.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- The blocks loop's head (instruction 228, label 114) with `k + 1` chunks left, `i` done: `x21 = K` blocks in
    all, `x19 = Bk` their buffer (fresh, `24 K` bytes), `x18 = i`, `x20` at block `i`'s slot, `x11` at the slice's
    word `0x4000 i`, `x22` the words left (more than `0x4000 k`, at most `0x4000 (k + 1)`), the `i` blocks made
    `BlocksT`, their elements after the `K` slots (`After`). -/
def LInv114 (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (K Bk : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  Common env m top ret regs R M ∧ R .x21 = K ∧ R .x19 = Bk ∧ K.toNat * 24 < 2 ^ 63 ∧
    (env.next m).toNat ≤ Bk.toNat ∧ Bk.toNat % 8 = 0 ∧ Bk.toNat + 24 * K.toNat ≤ (env.next M).toNat ∧
    0x10000000 ≤ (regs .x11).toNat ∧ (regs .x11).toNat % 8 = 0 ∧
    (regs .x11).toNat + 8 * (regs .x12).toNat ≤ (env.next m).toNat ∧
    ∃ i, i + k + 1 = K.toNat ∧ R .x18 = BitVec.ofNat 64 i ∧ (R .x20).toNat = Bk.toNat + 24 * i ∧
      (R .x11).toNat = (regs .x11).toNat + 0x20000 * i ∧ (R .x22).toNat + 0x4000 * i = (regs .x12).toNat ∧
      0x4000 * k < (R .x22).toNat ∧ (R .x22).toNat ≤ 0x4000 * (k + 1) ∧ BlocksT env M Bk i ∧
      After M Bk i K.toNat


/-- Three words of `X` read at `a0`, `a8`, `a16` and stored at `q`, `q + 8`, `q + 16`. -/
def st3 (X : MachineState) (q a0 a8 a16 : Word) : MachineState :=
  ((X.setMem q (X.getMem a0)).setMem (q + 8#64) (X.getMem a8)).setMem (q + 16#64) (X.getMem a16)

/-- **One pass's memory**: across `block_members` (its result at `top - 96`) and the three stores of its header
    into block `i`'s slot `q`: `Mem` kept, `NEXT` not lowered, one block more `BlocksT` and `After`. -/
theorem pass_ok {env : Env} {m M m1 : MachineState} {top ret : Word} {regs : Reg → Word} {out : Word → Prop}
    {K Bk q : Word} {i : Nat}
    (hM : Mem env ret top regs m M) (hlim : env.stackLimit.toNat + 128 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551488#64) out M m1)
    (hout : ∀ a, out a → InRange (top + 18446744073709551520#64) 24 a)
    (hk1 : ∀ a : Word, top + 18446744073709551488#64 ≤ a → ¬ out a → m1.getMem a = M.getMem a)
    (hk2 : ∀ a : Word, a.toNat < (env.next M).toNat ∨ (top + 18446744073709551488#64).toNat ≤ a.toNat →
      ¬ out a → m1.getMem a = M.getMem a)
    (hc : m1.code = M.code) (hs : env.Static m1)
    (hmv : MembersVecT env m1 (top + 18446744073709551520#64))
    (hfr : (vecCap m1 (top + 18446744073709551520#64)).toNat = 0 ∨
      env.Fresh M m1 (vecPtr m1 (top + 18446744073709551520#64))
        ((vecCap m1 (top + 18446744073709551520#64)).toNat * 32))
    (hB0 : (env.next m).toNat ≤ Bk.toNat) (hBn : Bk.toNat + 24 * K.toNat ≤ (env.next M).toNat)
    (hB8 : Bk.toNat % 8 = 0) (hge : 0x10000000 ≤ (env.next m).toNat) (hi : i < K.toNat)
    (hq : q.toNat = Bk.toNat + 24 * i)
    (hbl : BlocksT env M Bk i) (haf : After M Bk i K.toNat) :
    Mem env ret top regs m (st3 m1 q (top + 18446744073709551520#64) (top + 18446744073709551528#64)
        (top + 18446744073709551536#64)) ∧
      (env.next M).toNat ≤ (env.next (st3 m1 q (top + 18446744073709551520#64) (top + 18446744073709551528#64)
        (top + 18446744073709551536#64))).toNat ∧
      BlocksT env (st3 m1 q (top + 18446744073709551520#64) (top + 18446744073709551528#64)
        (top + 18446744073709551536#64)) Bk (i + 1) ∧
      After (st3 m1 q (top + 18446744073709551520#64) (top + 18446744073709551528#64)
        (top + 18446744073709551536#64)) Bk (i + 1) K.toNat := by
  have hlay := env.layout
  have hnM := hM.1.2.1
  have hnm := hM.1.1
  have hn1 := hf.1
  have hn1' := hf.2.1
  have t128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have t96 : (top + 18446744073709551520#64).toNat = top.toNat - 96 := toNat_neg rfl (by omega)
  obtain ⟨hM1, -⟩ := hM.call_at (K := 72) (F := 128) slots (by omega) hlim t128 hf
    (fun a ha => by have := hout a ha; unfold InRange at this; omega) hk1 hc hs
  have e8 : (q + 8#64).toNat = q.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (q + 16#64).toNat = q.toNat + 16 := toNat_add_ofNat (by omega)
  obtain ⟨M1, n1⟩ := hM1.fresh (a := q) (v := m1.getMem (top + 18446744073709551520#64)) slots (by omega)
    (by omega) (by omega)
  obtain ⟨M2, n2⟩ := M1.fresh (a := q + 8#64) (v := m1.getMem (top + 18446744073709551528#64)) slots (by omega)
    (by omega) (by rw [n1]; omega)
  obtain ⟨M3, n3⟩ := M2.fresh (a := q + 16#64) (v := m1.getMem (top + 18446744073709551536#64)) slots (by omega)
    (by omega) (by rw [n2, n1]; omega)
  have hnx : env.next (st3 m1 q (top + 18446744073709551520#64) (top + 18446744073709551528#64)
      (top + 18446744073709551536#64)) = env.next m1 := n3.trans (n2.trans n1)
  clear M1 M2 n1 n2 n3
  have rdX : ∀ b : Word, b.toNat < q.toNat ∨ q.toNat + 24 ≤ b.toNat →
      (st3 m1 q (top + 18446744073709551520#64) (top + 18446744073709551528#64)
        (top + 18446744073709551536#64)).getMem b = m1.getMem b := fun b hb => by
    unfold st3
    rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]
  have rdM : ∀ b : Word, b.toNat < (env.next M).toNat → m1.getMem b = M.getMem b := fun b hb =>
    hk2 b (.inl hb) fun ho => by have := hout b ho; unfold InRange at this; omega
  have hq' : q = Bk + BitVec.ofNat 64 (24 * i) := BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega)
  have a8 : (top + 18446744073709551520#64) + 8#64 = top + 18446744073709551528#64 := by
    rw [BitVec.add_assoc]; rfl
  have a16 : (top + 18446744073709551520#64) + 16#64 = top + 18446744073709551536#64 := by
    rw [BitVec.add_assoc]; rfl
  have r0 : (st3 m1 q (top + 18446744073709551520#64) (top + 18446744073709551528#64)
      (top + 18446744073709551536#64)).getMem q = m1.getMem (top + 18446744073709551520#64) := by
    unfold st3
    rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
      MachineState.getMem_setMem_eq]
  have r8 : (st3 m1 q (top + 18446744073709551520#64) (top + 18446744073709551528#64)
      (top + 18446744073709551536#64)).getMem (q + 8#64) =
        m1.getMem (top + 18446744073709551520#64 + 8#64) := by
    unfold st3
    rw [a8, MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  have r16 : (st3 m1 q (top + 18446744073709551520#64) (top + 18446744073709551528#64)
      (top + 18446744073709551536#64)).getMem (q + 16#64) =
        m1.getMem (top + 18446744073709551520#64 + 16#64) := by
    unfold st3
    rw [a16, MachineState.getMem_setMem_eq]
  -- the block's elements lie at or after the `K` headers' end
  have hpK : (vecCap m1 (top + 18446744073709551520#64)).toNat = 0 ∨
      Bk.toNat + 24 * K.toNat ≤ (vecPtr m1 (top + 18446744073709551520#64)).toNat := by
    rcases hfr with h | h
    · exact .inl h
    · exact .inr (by have := h.1; omega)
  have hkeep : Keeps m1 (st3 m1 q (top + 18446744073709551520#64) (top + 18446744073709551528#64)
      (top + 18446744073709551536#64)) (vecPtr m1 (top + 18446744073709551520#64))
        (32 * (vecLen m1 (top + 18446744073709551520#64)).toNat) := fun b hb => by
    unfold InRange at hb
    have hl := hmv.1.2.2
    rcases hpK with h | h
    · omega
    · exact rdX b (.inr (by omega))
  have hmv' := BlocksReprT.MembersVecT.move hmv (d := q) (.inl ⟨by omega, by omega⟩) (by omega) r0 r8 r16 hkeep
    (by rw [hnx])
  have hold : ∀ b : Word, (Bk.toNat ≤ b.toNat ∧ b.toNat < Bk.toNat + 24 * i) ∨
      (Bk.toNat + 24 * K.toNat ≤ b.toNat ∧ b.toNat < (env.next M).toNat) →
      (st3 m1 q (top + 18446744073709551520#64) (top + 18446744073709551528#64)
        (top + 18446744073709551536#64)).getMem b = M.getMem b := fun b hb => by
    rw [rdX b (by omega), rdM b (by omega)]
  have hbl' := hbl.keep_after haf (by omega) (by omega) hold (by rw [hnx]; exact hn1)
  refine ⟨M3, by rw [hnx]; exact hn1, fun j hj => ?_, fun j hj => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact hbl' j hj
    · rw [← hq']; exact hmv'
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · have e : (Bk + BitVec.ofNat 64 (24 * j)).toNat = Bk.toNat + 24 * j := toNat_add_ofNat (by omega)
      have h0 : vecCap (st3 m1 q (top + 18446744073709551520#64) (top + 18446744073709551528#64)
          (top + 18446744073709551536#64)) (Bk + BitVec.ofNat 64 (24 * j)) =
          vecCap M (Bk + BitVec.ofNat 64 (24 * j)) := by
        rw [Runtime.ReserveT.vecCap_eq, Runtime.ReserveT.vecCap_eq]; exact hold _ (.inl (by omega))
      have h8 : vecPtr (st3 m1 q (top + 18446744073709551520#64) (top + 18446744073709551528#64)
          (top + 18446744073709551536#64)) (Bk + BitVec.ofNat 64 (24 * j)) =
          vecPtr M (Bk + BitVec.ofNat 64 (24 * j)) := by
        have e8 : (Bk + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 Layouts.Vec.ptr).toNat = Bk.toNat + 24 * j + 8 := by
          rw [toNat_add_ofNat (by simp only [Layouts.Vec.ptr]; omega), e]
        exact hold _ (.inl (by rw [e8]; omega))
      rw [h0, h8]; exact haf j hj
    · rw [← hq', Runtime.ReserveT.vecCap_eq, r0]
      change _ = 0 ∨ _ ≤ (MachineState.getMem _ (q + 8#64)).toNat
      rw [r8]
      rcases hpK with h | h
      · exact .inl (by rw [Runtime.ReserveT.vecCap_eq] at h; exact h)
      · exact .inr h

set_option hygiene false in
/-- `pass_ok` after the `n`-th call's hypotheses (`hretn_*`, `keepn_*`), for the loop's two paths. -/
local macro "pass1" : tactic => `(tactic| obtain ⟨hM', hnx', hbl', haf'⟩ := pass_ok (q := R .x20) (i := j) hMem
  (by omega) hret1_14 (fun a ha => by simp only [SretVecOut, Tactic.rf_set_x1, Tactic.rf_get_x10] at ha; exact ha)
  keep1_1 keep1_2 hret1_24 hret1_15
  ⟨⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩, hret1_22⟩ hret1_23 hB0 hBn hB8 hge
  (by omega) h20 hbl haf)

set_option hygiene false in
/-- `pass1` after the second call's hypotheses. -/
local macro "pass2" : tactic => `(tactic| obtain ⟨hM', hnx', hbl', haf'⟩ := pass_ok (q := R .x20) (i := j) hMem
  (by omega) hret2_14 (fun a ha => by simp only [SretVecOut, Tactic.rf_set_x1, Tactic.rf_get_x10] at ha; exact ha)
  keep2_1 keep2_2 hret2_24 hret2_15
  ⟨⟨hret2_16, ⟨hret2_17, hret2_18, hret2_19, hret2_20⟩, hret2_21⟩, hret2_22⟩ hret2_23 hB0 hBn hB8 hge
  (by omega) h20 hbl haf)

set_option rv_sym.heap true in
/-- **The blocks loop**, from its head to the tail. -/
theorem loop114 {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB : Nat} (hn : 128 ≤ need) (hnB : 128 + needB ≤ need)
    (hbm : BlockMembersT.SpecT env p L.blockMembers.idx needB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {K Bk : Word}
    (htail : ∀ R M, Common env m top ret regs R M → R .x21 = K → R .x19 = Bk → R .x18 = K →
      BlocksT env M Bk K.toNat → After M Bk K.toNat K.toNat → (env.next M).toNat ≥ Bk.toNat + 24 * K.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 238, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInv114 env m top ret regs K Bk k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 228, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInv114 env m top ret regs K Bk) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨hcom, h21, h19, hK63, hB0, hB8, hBn, hs0, hs8, hsn, j, hj, h18, h20, h11, h22, hk1, hk2, hbl, haf⟩ :=
    id hI
  obtain ⟨-, -, -, -, -, -, -, hMem⟩ := id hcom
  have hnM := hMem.1.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hMem.1.1
  rv_introT hI
  have hxn := (env.next m).isLt
  rv_symT hp stop [228, 238] through [196] with [hL] using [hbm]
  all_goals try (rw [inWindow_iff, toNat_add_ofNat (by omega)]; omega)
  on_goal 1 => pass1
  on_goal 2 => pass1
  on_goal 3 => pass2
  on_goal 4 => pass2
  all_goals
    have h18' : (R .x18 + 1#64) = BitVec.ofNat 64 (j + 1) := by
      rw [h18]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  · -- the last chunk, shorter than `0x4000` words
    have hx := BitVec.lt_def.1 hc_1
    have hk0 : k = 0 := by simp only [BitVec.toNat_ofNat] at hx; omega
    subst hk0
    have hjK : j + 1 = K.toNat := by omega
    rw [hjK] at hbl' haf'
    exact htail _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM'⟩ rfl rfl
      (by show R .x18 + 1#64 = K; rw [h18', hjK]; exact BitVec.eq_of_toNat_eq (by simp)) hbl' haf' (hBn.trans hnx')
  · exact absurd (BitVec.sub_self _) hc
  · -- the last chunk, of `0x4000` words
    have hx := congrArg BitVec.toNat hc
    rw [BitVec.toNat_add] at hx
    simp only [BitVec.toNat_ofNat] at hx
    have hk0 : k = 0 := by omega
    subst hk0
    have hjK : j + 1 = K.toNat := by omega
    rw [hjK] at hbl' haf'
    exact htail _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM'⟩ rfl rfl
      (by show R .x18 + 1#64 = K; rw [h18', hjK]; exact BitVec.eq_of_toNat_eq (by simp)) hbl' haf' (hBn.trans hnx')
  · -- a full chunk, more left
    have hx : (R .x22 + 18446744073709535232#64).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    rw [BitVec.toNat_add] at hx
    simp only [BitVec.toNat_ofNat] at hx
    have hx' := BitVec.le_def.1 hc_1
    simp only [BitVec.toNat_ofNat] at hx'
    have hk0 : k ≠ 0 := by rintro rfl; omega
    refine ih (k - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM'⟩, rfl, rfl, hK63, hB0, hB8,
      hBn.trans hnx', hs0, hs8, hsn, j + 1, by omega, h18', ?_, ?_, ?_, ?_, ?_, hbl', haf'⟩
    · show (R .x20 + 24#64).toNat = _
      rw [toNat_add_ofNat (by omega)]; omega
    · show (R .x11 + 131072#64).toNat = _
      rw [toNat_add_ofNat (by omega)]; omega
    · show (R .x22 + 18446744073709535232#64).toNat + _ = _
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    · show _ < (R .x22 + 18446744073709535232#64).toNat
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    · show (R .x22 + 18446744073709535232#64).toNat ≤ _
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega

end Rv64mc.Proof.Bytecode.BytecodeNewT
