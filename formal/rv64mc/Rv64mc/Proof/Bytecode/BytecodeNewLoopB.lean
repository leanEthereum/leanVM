/-
  Rv64mc.Proof.Bytecode.BytecodeNewLoopB

  `Bytecode::new`'s blocks loop with no abort (`loop114B`), over `BytecodeNewLoopT.loop114`: each pass calls
  `block_members` under its `PreB` (the chunk at most `0x4000` words, `Fits` of `bmBudget` from the heap left, a
  potential of `2100` bytes per word left and `25200` per chunk left) and adds its block's positions to `BPos`
  (`pass_pos`: the blocks made before kept as `BlocksT` is, by `BPos.keep_after`, the new one by `BPos.snoc`).

  ## Main definitions

  * `LInv114B`

  ## Main results

  * `pass_pos`, `loop114B`
-/

import Rv64mc.Proof.Bytecode.BytecodeNewLoopT
import Rv64mc.Proof.Bytecode.BytecodeNewPosB

namespace Rv64mc.Proof.Bytecode.BytecodeNewB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Bytecode.MembersReprT (ElemT MembersT MembersVecT)
open Rv64mc.Proof.Bytecode.BlocksReprT (BlocksT After)
open Rv64mc.Proof.Bytecode.GroupByWordT (ne_of_toNat toNat_neg)
open Rv64mc.Proof.Bytecode.BytecodeNewT (Common Mem slots LInv114 st3 pass_ok)
open Rv64mc.Gen.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- The heap the loop keeps: `2100` bytes per word left and `25200` per chunk left. -/
def pot (x k : Nat) : Nat := 2100 * x + 25200 * (k + 1)

/-- The loop's head with no abort, `k + 1` chunks left: `LInv114`, the blocks made so far `BPos` (from the headers'
    end, below `min(len, 2^14)`), and the heap holding `2100` bytes per word left and `25200` per chunk left. -/
def LInv114B (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (K Bk : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  LInv114 env m top ret regs K Bk k R M ∧
    BPos env (Bk.toNat + 24 * K.toNat) (min (regs .x12).toNat (2 ^ 14)) M Bk (K.toNat - (k + 1)) ∧
    (env.next M).toNat + pot (R .x22).toNat k ≤ env.heapEnd.toNat

/-- The heap's potential after one chunk of `N` words, at most the words left. -/
theorem fit_step {a b c x N k : Nat} (h1 : b ≤ a + (2100 * N + 25200)) (h2 : a + pot x (k + 1) ≤ c)
    (hN : N ≤ x) : b + pot (x - N) k ≤ c := by
  unfold pot at h2 ⊢
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [Nat.add_sub_cancel_left]
  calc b + (2100 * d + 25200 * (k + 1)) ≤ a + (2100 * N + 25200) + (2100 * d + 25200 * (k + 1)) :=
        Nat.add_le_add_right h1 _
    _ = a + (2100 * (N + d) + 25200 * (k + 1 + 1)) := by ring
    _ ≤ c := h2

/-- `block_members`' `Fits` from the potential, the chunk at most the words left. -/
theorem fit_call {a c x N k : Nat} (h2 : a + pot x k ≤ c) (hN : N ≤ x) : a + (2100 * N + 25200) ≤ c := by
  unfold pot at h2
  exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_left _ hN)
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) _) h2

/-- **One pass's positions**: across `block_members` (its result at `top - 96`, `PostB`'s positions below `N`) and the
    three stores of its header into block `i`'s slot `q`, `BPos` one block further. -/
theorem pass_pos {env : Env} {M m1 : MachineState} {top : Word} {out : Word → Prop} {K Bk q : Word} {i N bound : Nat}
    (hlim : env.stackLimit.toNat + 128 ≤ top.toNat) (hnM : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hf : env.Frame (top + 18446744073709551488#64) out M m1)
    (hout : ∀ a, out a → InRange (top + 18446744073709551520#64) 24 a)
    (hk2 : ∀ a : Word, a.toNat < (env.next M).toNat ∨ (top + 18446744073709551488#64).toNat ≤ a.toNat →
      ¬ out a → m1.getMem a = M.getMem a)
    (hl : (vecLen m1 (top + 18446744073709551520#64)).toNat ≤ (vecCap m1 (top + 18446744073709551520#64)).toNat)
    (hfr : (vecCap m1 (top + 18446744073709551520#64)).toNat = 0 ∨
      env.Fresh M m1 (vecPtr m1 (top + 18446744073709551520#64))
        ((vecCap m1 (top + 18446744073709551520#64)).toNat * 32))
    (hpos : BytecodeOkB.PositionsOk m1 (vecPtr m1 (top + 18446744073709551520#64))
      (vecLen m1 (top + 18446744073709551520#64)).toNat N)
    (hpf : BlockMembersB.PosFresh env M m1 (vecPtr m1 (top + 18446744073709551520#64))
      (vecLen m1 (top + 18446744073709551520#64)).toNat) (hN : N ≤ bound)
    (hBn : Bk.toNat + 24 * K.toNat ≤ (env.next M).toNat) (hB8 : Bk.toNat % 8 = 0) (hi : i < K.toNat)
    (hq : q.toNat = Bk.toNat + 24 * i) (hlay : env.heapEnd.toNat ≤ env.stackLimit.toNat)
    (hnA : (env.next M).toNat ≤ env.nextAddr.toNat ∨ env.nextAddr.toNat + 8 ≤ Bk.toNat)
    (hbp : BPos env (Bk.toNat + 24 * K.toNat) bound M Bk i) (hbl : BlocksT env M Bk i)
    (haf : After M Bk i K.toNat) :
    BPos env (Bk.toNat + 24 * K.toNat) bound (st3 m1 q (top + 18446744073709551520#64)
      (top + 18446744073709551528#64) (top + 18446744073709551536#64)) Bk (i + 1) ∧
      env.next (st3 m1 q (top + 18446744073709551520#64) (top + 18446744073709551528#64)
        (top + 18446744073709551536#64)) = env.next m1 := by
  have hn1 := hf.1
  have hn1' := hf.2.1
  have t96 : (top + 18446744073709551520#64).toNat = top.toNat - 96 := toNat_neg rfl (by omega)
  have e8 : (q + 8#64).toNat = q.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (q + 16#64).toNat = q.toNat + 16 := toNat_add_ofNat (by omega)
  have rdX : ∀ b : Word, b.toNat < q.toNat ∨ q.toNat + 24 ≤ b.toNat →
      (st3 m1 q (top + 18446744073709551520#64) (top + 18446744073709551528#64)
        (top + 18446744073709551536#64)).getMem b = m1.getMem b := fun b hb => by
    unfold st3
    rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]
  have hnx : env.next (st3 m1 q (top + 18446744073709551520#64) (top + 18446744073709551528#64)
      (top + 18446744073709551536#64)) = env.next m1 := by
    unfold st3
    rw [Tactic.next_setMem (fun h => by have := congrArg BitVec.toNat h; omega),
      Tactic.next_setMem (fun h => by have := congrArg BitVec.toNat h; omega),
      Tactic.next_setMem (fun h => by have := congrArg BitVec.toNat h; omega)]
  have a8 : (top + 18446744073709551520#64) + 8#64 = top + 18446744073709551528#64 := by
    rw [BitVec.add_assoc]; rfl
  have a16 : (top + 18446744073709551520#64) + 16#64 = top + 18446744073709551536#64 := by
    rw [BitVec.add_assoc]; rfl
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
  have rdM : ∀ b : Word, b.toNat < (env.next M).toNat → m1.getMem b = M.getMem b := fun b hb =>
    hk2 b (.inl hb) fun ho => by have := hout b ho; unfold InRange at this; omega
  have hq' : q = Bk + BitVec.ofNat 64 (24 * i) := BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega)
  have hbp' := hbp.keep_after hbl haf hB8 (by omega) (by omega) (fun b hb => by
      rw [rdX b (by omega), rdM b (by omega)]) (by rw [hnx]; exact hn1)
  refine ⟨hbp'.snoc (M := M) (m1 := m1) (s := top + 18446744073709551520#64) (N := N) (by omega) hq' r8 r16 hpos
    hN hpf ?_ hBn (fun b h1 h2 => rdX b (.inr (by omega))) hnx, hnx⟩
  rcases Nat.eq_zero_or_pos (vecLen m1 (top + 18446744073709551520#64)).toNat with h0 | h0
  · exact .inl h0
  · obtain ⟨f1, f2⟩ := hfr.resolve_left (by omega)
    exact .inr ⟨f1, by omega⟩

set_option hygiene false in
/-- `pass_ok` and `pass_pos` after the `n`-th call's hypotheses (`hretn_*`, `keepn_*`), for the loop's two paths. -/
local macro "passB" n:num : tactic => do
  let h (k : Nat) := Lean.mkIdent (Lean.Name.mkSimple s!"hret{n.getNat}_{k}")
  let k1 := Lean.mkIdent (Lean.Name.mkSimple s!"keep{n.getNat}_1")
  let k2 := Lean.mkIdent (Lean.Name.mkSimple s!"keep{n.getNat}_2")
  `(tactic| (
    obtain ⟨hM', hnx', hbl', haf'⟩ := pass_ok (q := R .x20) (i := j) hMem (by omega) $(h 14)
      (fun a ha => by simp only [SretVecOut, Tactic.rf_set_x1, Tactic.rf_get_x10] at ha; exact ha)
      $k1 $k2 $(h 27) $(h 15)
      ⟨⟨$(h 16), ⟨$(h 17), $(h 18), $(h 19), $(h 20)⟩, $(h 21)⟩, $(h 22)⟩ $(h 23) hB0 hBn hB8 hge (by omega) h20
      hbl haf
    obtain ⟨hbp', hn1x⟩ := pass_pos (q := R .x20) (i := j) (by omega) hnM $(h 14)
      (fun a ha => by simp only [SretVecOut, Tactic.rf_set_x1, Tactic.rf_get_x10] at ha; exact ha)
      $k2 $(h 21) $(h 23) $(h 24) $(h 25) (bound := min (regs .x12).toNat (2 ^ 14))
      (by first
        | (have := BitVec.lt_def.1 hc_1; simp only [BitVec.toNat_ofNat] at this ⊢; omega)
        | (have := BitVec.le_def.1 hc_1; simp only [BitVec.toNat_ofNat] at this ⊢; omega)) hBn hB8 (by omega) h20
      (by omega) (.inl (by have := hW.nextAddr_ge; omega)) hbp hbl haf))

set_option rv_sym.heap true in
/-- **The blocks loop with no abort**, from its head to the tail. -/
theorem loop114B {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB : Nat} (hn : 128 ≤ need) (hnB : 128 + needB ≤ need)
    (hbm : HoldsT env p L.blockMembers.idx needB (BlockMembersB.PreB env)
      (fun r m r' m' => BlockMembersB.PostB env r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + BlockMembersB.bmBudget r m) SretVecOut)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {K Bk : Word}
    (htail : ∀ R M, Common env m top ret regs R M → R .x21 = K → R .x19 = Bk → R .x18 = K →
      BlocksT env M Bk K.toNat → After M Bk K.toNat K.toNat → (env.next M).toNat ≥ Bk.toNat + 24 * K.toNat →
      BPos env (Bk.toNat + 24 * K.toNat) (min (regs .x12).toNat (2 ^ 14)) M Bk K.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 238, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInv114B env m top ret regs K Bk k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 228, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInv114B env m top ret regs K Bk) fun k R M hIB ih => ?_
  obtain ⟨hI, hbp, hfit⟩ := hIB
  have hlay := env.layout
  obtain ⟨hcom, h21, h19, hK63, hB0, hB8, hBn, hs0, hs8, hsn, j, hj, h18, h20, h11, h22, hk1, hk2, hbl, haf⟩ :=
    id hI
  obtain ⟨-, -, -, -, -, -, -, hMem⟩ := id hcom
  have hnM := hMem.1.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hMem.1.1
  have hjk : K.toNat - (k + 1) = j := by omega
  rw [hjk] at hbp
  rv_introT hI
  have hxn := (env.next m).isLt
  rv_symT hp stop [228, 238] through [196] with [hL] using [hbm]
  -- `block_members`' `Fits`, the chunk at most the words left
  · unfold Fits BlockMembersB.bmBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    exact fit_call hfit (le_refl _)
  all_goals try
    (unfold Fits BlockMembersB.bmBudget
     simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
     exact fit_call hfit (by have := BitVec.le_def.1 hc; simp only [BitVec.toNat_ofNat] at this ⊢; omega))
  on_goal 2 => exact absurd (BitVec.sub_self _) hc
  on_goal 1 => passB 1
  on_goal 2 => passB 2
  on_goal 3 => passB 2
  all_goals
    have h18' : (R .x18 + 1#64) = BitVec.ofNat 64 (j + 1) := by
      rw [h18]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  · -- the last chunk, shorter than `0x4000` words
    have hx := BitVec.lt_def.1 hc_1
    have hk0 : k = 0 := by simp only [BitVec.toNat_ofNat] at hx; omega
    subst hk0
    have hjK : j + 1 = K.toNat := by omega
    rw [hjK] at hbl' haf' hbp'
    exact htail _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM'⟩ rfl rfl
      (by show R .x18 + 1#64 = K; rw [h18', hjK]; exact BitVec.eq_of_toNat_eq (by simp)) hbl' haf' (hBn.trans hnx')
      hbp'
  · -- the last chunk, of `0x4000` words
    have hx := congrArg BitVec.toNat hc
    rw [BitVec.toNat_add] at hx
    simp only [BitVec.toNat_ofNat] at hx
    have hk0 : k = 0 := by omega
    subst hk0
    have hjK : j + 1 = K.toNat := by omega
    rw [hjK] at hbl' haf' hbp'
    exact htail _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM'⟩ rfl rfl
      (by show R .x18 + 1#64 = K; rw [h18', hjK]; exact BitVec.eq_of_toNat_eq (by simp)) hbl' haf' (hBn.trans hnx')
      hbp'
  · -- a full chunk, more left
    have hx : (R .x22 + 18446744073709535232#64).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    rw [BitVec.toNat_add] at hx
    simp only [BitVec.toNat_ofNat] at hx
    have hx' := BitVec.le_def.1 hc_1
    simp only [BitVec.toNat_ofNat] at hx'
    have hk0 : k ≠ 0 := by rintro rfl; omega
    have h22' : (R .x22 + 18446744073709535232#64).toNat = (R .x22).toNat - 16384 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have hfit' : (env.next (st3 m2 (R .x20) (top + 18446744073709551520#64) (top + 18446744073709551528#64)
        (top + 18446744073709551536#64))).toNat + pot (R .x22 + 18446744073709535232#64).toNat (k - 1) ≤
        env.heapEnd.toNat := by
      have hb : (env.next m2).toNat ≤ (env.next M).toNat + (2100 * 16384 + 25200) := by
        have h := hret2_26
        unfold BlockMembersB.bmBudget at h
        simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h
        exact h
      have := fit_step (k := k - 1) (c := env.heapEnd.toNat) hb
        (by rw [show k - 1 + 1 = k by omega]; exact hfit) hx'
      rw [hn1x, h22']; exact this
    refine ih (k - 1) _ _ (by omega) ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM'⟩, rfl, rfl, hK63, hB0, hB8,
      hBn.trans hnx', hs0, hs8, hsn, j + 1, by omega, h18', ?_, ?_, ?_, ?_, ?_, hbl', haf'⟩,
      by rw [show K.toNat - (k - 1 + 1) = j + 1 by omega]; exact hbp', hfit'⟩
    · show (R .x20 + 24#64).toNat = _
      rw [toNat_add_ofNat (by omega)]; omega
    · show (R .x11 + 131072#64).toNat = _
      rw [toNat_add_ofNat (by omega)]; omega
    · show (R .x22 + 18446744073709535232#64).toNat + _ = _
      rw [h22']; omega
    · show _ < (R .x22 + 18446744073709535232#64).toNat
      rw [h22']; omega
    · show (R .x22 + 18446744073709535232#64).toNat ≤ _
      rw [h22']; omega

end Rv64mc.Proof.Bytecode.BytecodeNewB
