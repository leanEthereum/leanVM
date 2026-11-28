/-
  Rv64mc.Proof.Bytecode.EvaluateB

  `<Bytecode>::evaluate` (161) never aborts on a heap holding its budget (`specB`): `EvaluateT.specT` with no stopping
  set, under `PreB`: `EvaluateT.PreT`; every position of every member of every block below `min(len, 2^14)`, `len`
  the bytecode's length word (at `a1 + 24`), and the caller's (`ESumBlocksB.PosW`, what `Bytecode::new` leaves:
  `BytecodeOkB.BlocksOk`); `Fits` of `evBudget`, both `eq_kernel`s' budgets (`EqKernelB.eqBudget`) at `min(k, 14)` and
  `k - min(k, 14)` coordinates, `k` the point's length; and the point, unless empty, allocated before the entry or on
  the stack (`Placed`, `eq_kernel`'s `PreB`). Past the size checks `len = 2^k` with `k < 64`, so `low_weights` has
  `2^min(k, 14) = min(len, 2^14)` elements (`bound_eq`), the bound the sum's `PosW` asks. `eq_kernel` is taken with
  its heap use (`EqKernelB.eqBudget`), so the second call's `Fits` follows from the first's.

  The proof is `EvaluateT`'s, `PosW` carried with `BlocksW` from the entry (`pro_keep'`, `PosW.keep`, `posW_chain`).

  ## Main definitions

  * `evBudget`, `PreB`, `specB`

  ## Main results

  * `pro_keep'`, `placed_mono`, `bound_eq`, `posW_chain`, `tail`, `at66`, `total`, `blocksW_lower`, `preB_lower`
-/

import Rv64mc.Proof.Bytecode.EvaluateT
import Rv64mc.Proof.Field.ESumBlocksB
import Rv64mc.Proof.Multilinear.EqKernelB

namespace Rv64mc.Proof.Bytecode.EvaluateB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Field.ESumBlocksT (BlocksW)
open Rv64mc.Proof.Field.ESumBlocksB (PosW)
open Rv64mc.Proof.Field.ScaledNewB (scaledBudget)
open Rv64mc.Proof.Bytecode.EvaluateT (PreT chain ch_keep ch_next ch_0 ch_8 ch_16 ch_32 ch_40 ch_48 ch_c Mem buf_num
  TInv slots mem_chain post_ok mid_ok rd_ne blocksW_zero blocksW_keep)
open Rv64mc.Gen.Verifier.Bytecode.Bytecode.Evaluate (Link tmpl)

/-- Both `eq_kernel`s' budgets: `min(k, 14)` coordinates, then the rest, `k` the point's length. -/
def evBudget (regs : Reg → Word) (_m : MachineState) : Nat :=
  64 * 2 ^ min (regs .x13).toNat 14 + 160 + scaledBudget * min (regs .x13).toNat 14 +
    (64 * 2 ^ ((regs .x13).toNat - min (regs .x13).toNat 14) + 160 +
      scaledBudget * ((regs .x13).toNat - min (regs .x13).toNat 14))

/-- The precondition with no abort: `PreT`; the blocks' positions below `min(len, 2^14)` and the caller's; `Fits` of
    `evBudget`; the point, unless empty, `Placed`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧
    PosW env m (regs .x2) (vecPtr m (regs .x11)) 0 (vecLen m (regs .x11)).toNat
      (min (m.getMem (regs .x11 + 24#64)).toNat (2 ^ 14)) ∧
    Fits env evBudget regs m ∧ ((regs .x13).toNat = 0 ∨ Placed env m (regs .x12) (16 * (regs .x13).toNat))

/-- **`Bytecode::evaluate` with no abort**: it returns, writing at most the result's slot besides its stack and what
    it allocates. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (fun _ _ _ _ => True) (Spec.Whir.SretOut 24)

set_option hygiene false in
/-- `tail`'s goals after the zip's (`BlocksW` kept by the frame stores, the `low_weights` header's facts and its
    `TabW`), for a zip of length `len` at most the blocks' `L`. -/
local macro "tail_rest" : tactic => `(tactic| (
  · rcases hB with h0 | ⟨b1, b2, b3⟩
    · exact fun j _ hj => absurd hj (by omega)
    have hoa : env.Owned M top (M.getMem (regs .x11 + 8#64)) (24 * (M.getMem (regs .x11 + 16#64)).toNat) :=
      ⟨.inl (by omega), by omega⟩
    refine fun j _ hj => blocksW_keep (hBl trivial) hoa ?_ ?_ ?_ j (Nat.zero_le _) ?_
    · intro b hb; exact ch_keep (by omega) (by rcases hb with h | h <;> omega)
    · rw [ch_next hlim]
    · omega
    · omega
  · omega
  · exact .inr ⟨by omega, by omega⟩
  · exact .inr (Nat.le_refl _)
  · omega
  · simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [ch_keep (x := top + 18446744073709551472#64) (by omega) (.inl (by omega)),
      ch_keep (x := top + 18446744073709551464#64) (by omega) (.inl (by omega))]
    rcases hLw with h0 | ⟨d1, d2, d3⟩
    · exact .inl h0
    · exact .inr ⟨.inl ⟨d1, by omega⟩, d3⟩))

/-- The prologue's six stores (`top - 8` to `top - 48`) keep every word far enough below them or at or above
    `top`. -/
theorem pro_keep' {m : MachineState} {top a0 a1 a2 a3 a4 a5 b : Word} (h48 : 48 ≤ top.toNat)
    (hb : b.toNat + 48 < top.toNat ∨ top.toNat ≤ b.toNat) :
    ((((((m.setMem (top + 18446744073709551608#64) a0).setMem (top + 18446744073709551600#64) a1).setMem
      (top + 18446744073709551592#64) a2).setMem (top + 18446744073709551584#64) a3).setMem
      (top + 18446744073709551576#64) a4).setMem (top + 18446744073709551568#64) a5).getMem b = m.getMem b := by
  have ne : ∀ o : Word, ∀ k, o.toNat + k = 2 ^ 64 → 8 ≤ k → k ≤ 48 → b ≠ top + o := fun o k ho h1 h2 =>
    Tactic.ne_of_toNat (by rw [BitVec.toNat_add]; omega)
  rw [rd_ne (ne _ 48 rfl (by omega) (by omega)), rd_ne (ne _ 40 rfl (by omega) (by omega)),
    rd_ne (ne _ 32 rfl (by omega) (by omega)), rd_ne (ne _ 24 rfl (by omega) (by omega)),
    rd_ne (ne _ 16 rfl (by omega) (by omega)), rd_ne (ne _ 8 rfl (by omega) (by omega))]

/-- `Placed` at a memory whose `NEXT` is no lower, for fewer bytes. -/
theorem placed_mono {env : Env} {m m' : MachineState} {a : Word} {n n' : Nat} (h : Placed env m a n)
    (hn : (env.next m).toNat ≤ (env.next m').toNat) (hle : n' ≤ n) : Placed env m' a n' := by
  unfold Placed at h ⊢; omega

/-- **`low_weights`' length is `min(len, 2^14)`**: `2^lo` for `lo = min(k, 14)`, where `len = 2^k`, `k < 64`. -/
theorem bound_eq {k lo : Word} (hk : k ≤ 63#64) (hlo : lo.toNat = min k.toNat 14) :
    (1#64 <<< (lo &&& 63#64).toNat).toNat = min (1#64 <<< (k &&& 63#64).toNat).toNat (2 ^ 14) := by
  have hk' : k.toNat ≤ 63 := BitVec.le_def.1 hk
  have a63 : ∀ x : Word, x.toNat ≤ 63 → (x &&& 63#64).toNat = x.toNat := fun x hx => by
    rw [BitVec.toNat_and, show (63#64).toNat = 2 ^ 6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have sh : ∀ j : Nat, j < 64 → (1#64 <<< j).toNat = 2 ^ j := fun j hj => by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.one_mod_two_pow (by omega), Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hj)]
  rw [a63 lo (by omega), a63 k hk', sh _ (by omega), sh _ (by omega), hlo]
  rcases Nat.le_total k.toNat 14 with h | h
  · rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.pow_le_pow_right (by decide) h)]
  · rw [Nat.min_eq_right h, Nat.min_eq_right (Nat.pow_le_pow_right (by decide) h)]

/-- **`PosW` at the sum's call**: the blocks' `PosW` at `M` (the bound `low_weights`' length word, at `top - 144`),
    through the iterator's eight frame stores, for a zip no longer than the blocks. -/
theorem posW_chain {env : Env} {M : MachineState} {top x : Word} (hlim : env.stackLimit.toNat + 160 ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hV : VecT env M x 24)
    (hPw : PosW env M top (vecPtr M x) 0 (vecLen M x).toNat (vecLen M (top + 18446744073709551456#64)).toNat)
    (hBl : BlocksW env M top (vecPtr M x) 0 (vecLen M x).toNat) :
    ∀ v0 v1 v2 v3 v4 v5 v6 v7 : Word, ∀ zl : Nat, zl ≤ (vecLen M x).toNat →
      PosW env (chain M top v0 v1 v2 v3 v4 v5 v6 v7) (top + 18446744073709551456#64) (vecPtr M x) 0 zl
        ((chain M top v0 v1 v2 v3 v4 v5 v6 v7).getMem (top + 18446744073709551456#64 + 16#64)).toNat := by
  intro v0 v1 v2 v3 v4 v5 v6 v7 zl hz
  have hlay := env.layout
  have e : top + 18446744073709551456#64 + 16#64 = top + 18446744073709551472#64 := by rw [BitVec.add_assoc]; rfl
  have e472 : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e456 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [e, ch_keep (x := top + 18446744073709551472#64) (by omega) (.inl (by omega))]
  rw [Runtime.VecHdrT.vecLen_eq (a := top + 18446744073709551456#64), e] at hPw
  rcases buf_num hV with h0 | ⟨b1, b2, b3⟩
  · intro j _ hj; omega
  intro j hij hj
  exact Field.ESumBlocksB.PosW.keep (by omega) hPw hBl ⟨.inl (by omega), by omega⟩
    (fun b hb => ch_keep (by omega) (by rcases hb with h | h <;> omega)) (by rw [ch_next hlim]) (by omega) j hij
    (by omega)

-- One run of the executor over the iterator's eight frame stores and the sum's call, both branches of the zip's
-- length and their closings in one declaration, exceed the default budget.
set_option maxHeartbeats 300000 in
set_option rv_sym.heap true in
/-- **After the second `eq_kernel`**, as `EvaluateT.tail`, the sum's new conjunct (`PosW`) kept by the frame's
    stores. -/
theorem tail (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS : Nat} (hnS : 160 + needS ≤ need)
    (hsum : Field.ESumBlocksB.SumSafeB env p L.sumMapZipIterVecTKVecU16H3bc86957.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (Spec.Whir.SretOut 24) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0) (hoS : env.Owned m top (regs .x10) 24)
    (hwB : InWin env (regs .x11) 32) (haB : (regs .x11).toNat % 8 = 0) (hoB : env.Owned m top (regs .x11) 32)
    {R : Reg → Word} {M : MachineState} (hI : TInv env ret top regs m R M)
    (hLo : VecT env M (top + 18446744073709551456#64) 16) (hHi : VecT env M (top + 18446744073709551480#64) 16)
    (hS : VecT env M (regs .x11) 24) (hBl : BlocksW env M top (vecPtr M (regs .x11)) 0 (vecLen M (regs .x11)).toNat)
    (hPw : PosW env M top (vecPtr M (regs .x11)) 0 (vecLen M (regs .x11)).toNat
      (vecLen M (top + 18446744073709551456#64)).toNat) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  replace hLo := fun (_ : True) => hLo
  replace hHi := fun (_ : True) => hHi
  replace hS := fun (_ : True) => hS
  replace hBl := fun (_ : True) => hBl
  replace hPw := fun (_ : True) => hPw
  obtain ⟨-, -, -, -, k21, k22, k23, k24, k25, k26, k27, hM⟩ := id hI
  have hPc := fun (_ : True) =>
    posW_chain hlim hal hM.1.2.1 (hS trivial) (hPw trivial) (hBl trivial)
  clear hPw
  rv_introT hI
  rv_symT hp with [hL, hlim] using [hsum]
  all_goals try simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
  all_goals try simp only [ch_0, ch_48, ch_c]
  all_goals
    have hlay := env.layout
    have hhe := hW.heapEnd_le
    have hnM := hM.1.2.1
    have hnm := hM.1.1
    have e456 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hB := buf_num (hS trivial)
    have hH := buf_num (hHi trivial)
    have hLw := buf_num (hLo trivial)
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecLen_eq] at hB hH hLw
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hH hLw
    have hle : ∀ x : Word, (x <<< 4).toNat ≤ x.toNat * 16 := fun x => by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; exact Nat.mod_le _ _
    have e472 : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e464 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have htl := hW.top_le
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecLen_eq] at hBl
  -- the blocks shorter: the zip's length is theirs
  · simp only [Env.Owned, ch_next hlim]
    rcases hB with h0 | ⟨b1, b2, b3⟩
    · exact .inl (BitVec.eq_of_toNat_eq (by simpa using h0))
    · have := BitVec.lt_def.1 hc
      rcases hH with h0 | ⟨c1, c2, c3⟩
      · omega
      exact .inr ⟨.inl ⟨b1, by omega⟩, b3, ⟨.inl (by omega), by omega⟩, .inl ⟨c1, by omega⟩, c3,
        ⟨.inl (by omega), by omega⟩⟩
  all_goals try have hlt := BitVec.lt_def.1 hc
  tail_rest
  · exact hPc trivial _ _ _ _ _ _ _ _ _ (Nat.le_refl _)
  · obtain ⟨-, -, -, s1, s2, s3, s4, s5, s6, -⟩ := id hM
    exact post_ok hlim hM hwS hret1_14 keep1_1 hret1_16 hret1_15
      (by simp only [AbiRegs, Tactic.rf]
          exact ⟨trivial, s2, s3, s4, s5, s6, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  -- the weights shorter: the zip's length is theirs
  · simp only [Env.Owned, ch_next hlim]
    by_cases hz : (M.getMem (top + 18446744073709551496#64)).toNat = 0
    · exact .inl (BitVec.eq_of_toNat_eq (by simpa using hz))
    · have := BitVec.le_def.1 hc
      rcases hH with h0 | ⟨c1, c2, c3⟩
      · omega
      rcases hB with h0 | ⟨b1, b2, b3⟩
      · omega
      exact .inr ⟨.inl ⟨b1, by omega⟩, b3, ⟨.inl (by omega), by omega⟩, .inl ⟨c1, by omega⟩, c3,
        ⟨.inl (by omega), by omega⟩⟩
  all_goals have hlt := BitVec.le_def.1 hc
  tail_rest
  · exact hPc trivial _ _ _ _ _ _ _ _ _ (by rw [Runtime.VecHdrT.vecLen_eq]; omega)
  · obtain ⟨-, -, -, s1, s2, s3, s4, s5, s6, -⟩ := id hM
    exact post_ok hlim hM hwS hret2_14 keep2_1 hret2_16 hret2_15
      (by simp only [AbiRegs, Tactic.rf]
          exact ⟨trivial, s2, s3, s4, s5, s6, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)

/-- **From the second `eq_kernel`'s return**, as `EvaluateT.at66`, `PosW` carried from the entry with `BlocksW`, its
    bound the first result's length. -/
theorem at66 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS : Nat} (hnS : 160 + needS ≤ need)
    (hsum : Field.ESumBlocksB.SumSafeB env p L.sumMapZipIterVecTKVecU16H3bc86957.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (Spec.Whir.SretOut 24) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0) (hoS : env.Owned m top (regs .x10) 24)
    (hwB : InWin env (regs .x11) 32) (haB : (regs .x11).toNat % 8 = 0) (hoB : env.Owned m top (regs .x11) 32)
    (hV : VecT env m (regs .x11) 24) (hBl : BlocksW env m top (vecPtr m (regs .x11)) 0 (vecLen m (regs .x11)).toNat)
    {P m1 m2 : MachineState} {out1 out2 : Word → Prop} {R : Reg → Word}
    (hP : Mem env ret top regs m P)
    (hPm : ∀ b : Word, b.toNat < (env.next m).toNat ∨ top.toNat ≤ b.toNat → P.getMem b = m.getMem b)
    (hf1 : env.Frame (top + 18446744073709551456#64) out1 P m1)
    (ho1 : ∀ a, out1 a → InRange (top + 18446744073709551456#64) 24 a)
    (hk1 : ∀ a : Word, top + 18446744073709551456#64 ≤ a → ¬ out1 a → m1.getMem a = P.getMem a)
    (hk1' : ∀ a : Word, a.toNat < (env.next P).toNat ∨ (top + 18446744073709551456#64).toNat ≤ a.toNat →
      ¬ out1 a → m1.getMem a = P.getMem a)
    (hc1 : m1.code = P.code) (hs1 : env.Static m1) (hv1 : VecT env m1 (top + 18446744073709551456#64) 16)
    (hf2 : env.Frame (top + 18446744073709551456#64) out2 m1 m2)
    (ho2 : ∀ a, out2 a → InRange (top + 18446744073709551480#64) 24 a)
    (hk2 : ∀ a : Word, top + 18446744073709551456#64 ≤ a → ¬ out2 a → m2.getMem a = m1.getMem a)
    (hk2' : ∀ a : Word, a.toNat < (env.next m1).toNat ∨ (top + 18446744073709551456#64).toNat ≤ a.toNat →
      ¬ out2 a → m2.getMem a = m1.getMem a)
    (hc2 : m2.code = m1.code) (hs2 : env.Static m2) (hv2 : VecT env m2 (top + 18446744073709551480#64) 16)
    (hR : ∀ M, Mem env ret top regs m M → TInv env ret top regs m R M)
    (hPw : PosW env m top (vecPtr m (regs .x11)) 0 (vecLen m (regs .x11)).toNat
      (vecLen m1 (top + 18446744073709551456#64)).toNat) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, m2⟩ := by
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  obtain ⟨hM2, hLo, hHi, hK⟩ := mid_ok hlim hP hf1 ho1 hk1 hk1' hc1 hs1 hv1 hf2 ho2 hk2 hk2' hc2 hs2 hv2
  have hK' : ∀ b : Word, b.toNat + 8 ≤ (env.next m).toNat ∨ top.toNat ≤ b.toNat → m2.getMem b = m.getMem b :=
    fun b hb => (hK b hb).trans (hPm b (by omega))
  have e456 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e480 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hK2 : ∀ b : Word, b.toNat < (env.next m).toNat ∨ top.toNat ≤ b.toNat → m2.getMem b = m.getMem b := by
    intro b hb
    have hnP := hP.next_le
    have hn1 := hf1.1
    have hnx := hP.1.2.1
    have := hW.heapEnd_le
    rw [hk2' b (by rcases hb with h | h <;> omega) (fun h => by have := ho2 b h; unfold InRange at this; omega),
      hk1' b (by rcases hb with h | h <;> omega) (fun h => by have := ho1 b h; unfold InRange at this; omega),
      hPm b hb]
  have hb2 : vecLen m2 (top + 18446744073709551456#64) = vecLen m1 (top + 18446744073709551456#64) := by
    have e : (top + 18446744073709551456#64 + 16#64).toNat = top.toNat - 144 := by
      rw [BitVec.toNat_add, e456]; simp only [BitVec.toNat_ofNat]; omega
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]
    exact hk2 _ (BitVec.le_def.2 (by omega)) fun h => by have := ho2 _ h; unfold InRange at this; omega
  have hn2 : (env.next m).toNat ≤ (env.next m2).toNat := hM2.next_le
  have hl := hwB.lt
  have k8 := hK' (regs .x11 + 8#64) (by rw [toNat_add_ofNat (by omega)]; rcases hoB.1 with h | h <;> omega)
  have k16 := hK' (regs .x11 + 16#64) (by rw [toNat_add_ofNat (by omega)]; rcases hoB.1 with h | h <;> omega)
  have hS : VecT env m2 (regs .x11) 24 := Layout.FormReprT.vecT_keep hV hn2 fun b h1 h2 =>
    hK' b (by rcases hoB.1 with h | h <;> omega)
  have hB2 : BlocksW env m2 top (vecPtr m2 (regs .x11)) 0 (vecLen m2 (regs .x11)).toNat := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecLen_eq, k8, k16, ← Runtime.VecHdrT.vecPtr_eq,
      ← Runtime.VecHdrT.vecLen_eq]
    obtain ⟨hb, hle, -⟩ := Layout.FormReprT.vecT_buf hV
    rcases hb with h0 | ⟨b1, b2, b3⟩
    · rw [h0]; exact blocksW_zero
    · unfold Env.Live at b2
      exact blocksW_keep hBl ⟨.inl (by omega), by omega⟩ hK' hn2 (Nat.le_refl _)
  have hP2 : PosW env m2 top (vecPtr m2 (regs .x11)) 0 (vecLen m2 (regs .x11)).toNat
      (vecLen m2 (top + 18446744073709551456#64)).toNat := by
    rw [hb2, Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecLen_eq, k8, k16, ← Runtime.VecHdrT.vecPtr_eq,
      ← Runtime.VecHdrT.vecLen_eq]
    obtain ⟨hb, hle, -⟩ := Layout.FormReprT.vecT_buf hV
    rcases hb with h0 | ⟨b1, b2, b3⟩
    · intro j _ hj; omega
    · unfold Env.Live at b2
      exact Field.ESumBlocksB.PosW.keep (by omega) hPw hBl ⟨.inl (by omega), by omega⟩ hK2 hn2 (Nat.le_refl _)
  exact tail env p i L hp hL hnS hsum hk hstk hal hW hwS haS hoS hwB haB hoB (hR _ hM2) hLo hHi hS hB2 hP2

set_option rv_sym.heap true in
/-- **`Bytecode::evaluate` never aborts.** -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needK needS : Nat} (hnK : 160 + needK ≤ need) (hnS : 160 + needS ≤ need)
    (hek : HoldsT env p L.eqKernel.idx needK (Multilinear.EqKernelB.PreB env)
      (fun regs m r' m' => Multilinear.EqKernelT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Multilinear.EqKernelB.eqBudget regs m)
      (Spec.Whir.SretOut Layouts.Vec.byteSize))
    (hsum : Field.ESumBlocksB.SumSafeB env p L.sumMapZipIterVecTKVecU16H3bc86957.idx needS) :
    specB env p i need := by
  rv_autoT hp stop [2] with [hL]
  replace hpre_14 := fun (_ : True) => hpre_14
  replace hpre_15 := fun (_ : True) => hpre_15
  replace hpre_17 := fun (_ : True) => hpre_17
  replace hpre_20 := fun (_ : True) => hpre_20
  replace hpre_21 := fun (_ : True) => hpre_21
  replace hpre_22 := fun (_ : True) => hpre_22
  replace hpre_23 := fun (_ : True) => hpre_23
  replace hpre_24 := fun (_ : True) => hpre_24
  have hlay := env.layout
  have hfit := hpre_23 trivial
  unfold evBudget at hfit
  rv_symT hp stop [66] with [hL] using [hek, hsum]
  -- the point shorter than `14`: all of it low
  · exact hpre_21 trivial
  · have hk14 : (regs .x13).toNat < 14 := BitVec.lt_def.1 hc
    simp only [Multilinear.EqKernelB.eqBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [Nat.min_eq_left (by omega)] at hfit
    omega
  · exact (hpre_24 trivial).imp id fun h => placed_mono h (le_of_eq (congrArg BitVec.toNat
      (pro_keep' (b := env.nextAddr) (by omega) (.inl (by omega)))).symm) (Nat.le_refl _)
  · exact .inl (by simp)
  · have hk14 : (regs .x13).toNat < 14 := BitVec.lt_def.1 hc
    simp only [Multilinear.EqKernelB.eqBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      at hret1_24 ⊢
    rw [Nat.min_eq_left (by omega)] at hfit
    simp only [BitVec.sub_self, BitVec.toNat_ofNat, Nat.zero_mod, Nat.sub_self, pow_zero, Nat.mul_zero]
      at hret1_24 hfit ⊢
    omega
  · exact .inl (by simp)
  · refine at66 env p i L hp hL hnS hsum hk hpre_3 hpre_25 hpre_26 hpre_6 hpre_7 ⟨hpre_2 ▸ hpre_8, hpre_9⟩
      hpre_10 hpre_11 ⟨hpre_2 ▸ hpre_12, hpre_13⟩
      ⟨hpre_14 trivial, ⟨hpre_15 trivial, hpre_16, hpre_17 trivial, hpre_18⟩, hpre_19⟩
      (hpre_2 ▸ hpre_20 trivial)
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT)
      (fun b hb => pro_keep' (by omega) (by rcases hb with h | h <;> omega)) hret1_14 (fun a ha => by
        simpa only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using ha)
      keep1_1 keep1_2 hret1_25 hret1_15 ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
      hret2_14 (fun a ha => by
        simpa only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using ha)
      keep2_1 keep2_2 hret2_25 hret2_15 ⟨hret2_16, ⟨hret2_17, hret2_18, hret2_19, hret2_20⟩, hret2_21⟩
      (fun M hM => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM⟩) ?_
    rw [hret1_22, bound_eq hc_1 (by have := BitVec.lt_def.1 hc; simp only [BitVec.toNat_ofNat] at this; omega),
      ← hc_2, ← hpre_2]
    exact hpre_22 trivial
  -- the point at least `14` long: `14` low, the rest high
  · have := BitVec.le_def.1 hc
    rcases hpre_21 trivial with h0 | ⟨hw, ha⟩
    · simp at this; omega
    · exact .inr ⟨by unfold InWin at hw ⊢; omega, ha⟩
  · have hk14 : 14 ≤ (regs .x13).toNat := BitVec.le_def.1 hc
    simp only [Multilinear.EqKernelB.eqBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [Nat.min_eq_right hk14] at hfit
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  · have hk14 : 14 ≤ (regs .x13).toNat := BitVec.le_def.1 hc
    refine .inr (placed_mono (((hpre_24 trivial).resolve_left (by omega))) (le_of_eq (congrArg BitVec.toNat
      (pro_keep' (b := env.nextAddr) (by omega) (.inl (by omega)))).symm) (by simp only [BitVec.toNat_ofNat]; omega))
  · have := BitVec.le_def.1 hc
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rcases hpre_21 trivial with h0 | ⟨hw, ha⟩
    · simp at this; omega
    · have hl := hw.lt
      simp only [BitVec.toNat_ofNat] at this
      have e1 : (regs .x12 + 224#64).toNat = (regs .x12).toNat + 224 := toNat_add_ofNat (by omega)
      have e2 : (regs .x13 + 18446744073709551602#64).toNat = (regs .x13).toNat - 14 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      unfold Multilinear.EqKernelT.SliceT
      rw [e1, e2]
      exact .inr ⟨by unfold InWin at hw ⊢; omega, by omega⟩
  · have hk14 : 14 ≤ (regs .x13).toNat := BitVec.le_def.1 hc
    have e2 : (regs .x13 + 18446744073709551602#64).toNat = (regs .x13).toNat - 14 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    unfold Fits
    simp only [Multilinear.EqKernelB.eqBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      at hret3_24 ⊢
    rw [Nat.min_eq_right hk14] at hfit
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hret3_24
    rw [e2]
    omega
  · have hk14 : 14 ≤ (regs .x13).toNat := BitVec.le_def.1 hc
    have e2 : (regs .x13 + 18446744073709551602#64).toNat = (regs .x13).toNat - 14 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have hpl := (hpre_24 trivial).resolve_left (by omega)
    have hl : (regs .x12).toNat + 16 * (regs .x13).toNat < 2 ^ 64 := by
      rcases hpre_21 trivial with h0 | ⟨hw, -⟩
      · omega
      · exact hw.lt
    have hn : (env.next m).toNat ≤ (env.next m3).toNat := le_trans (le_of_eq (congrArg BitVec.toNat
      (pro_keep' (b := env.nextAddr) (by omega) (.inl (by omega)))).symm) hret3_14.1
    have e1 : (regs .x12 + 224#64).toNat = (regs .x12).toNat + 224 := toNat_add_ofNat (by omega)
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    refine .inr ?_
    unfold Placed at hpl ⊢
    rw [e1, e2]
    omega
  · refine at66 env p i L hp hL hnS hsum hk hpre_3 hpre_25 hpre_26 hpre_6 hpre_7 ⟨hpre_2 ▸ hpre_8, hpre_9⟩
      hpre_10 hpre_11 ⟨hpre_2 ▸ hpre_12, hpre_13⟩
      ⟨hpre_14 trivial, ⟨hpre_15 trivial, hpre_16, hpre_17 trivial, hpre_18⟩, hpre_19⟩
      (hpre_2 ▸ hpre_20 trivial)
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT)
      (fun b hb => pro_keep' (by omega) (by rcases hb with h | h <;> omega)) hret3_14 (fun a ha => by
        simpa only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using ha)
      keep3_1 keep3_2 hret3_25 hret3_15 ⟨hret3_16, ⟨hret3_17, hret3_18, hret3_19, hret3_20⟩, hret3_21⟩
      hret4_14 (fun a ha => by
        simpa only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using ha)
      keep4_1 keep4_2 hret4_25 hret4_15 ⟨hret4_16, ⟨hret4_17, hret4_18, hret4_19, hret4_20⟩, hret4_21⟩
      (fun M hM => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM⟩) ?_
    rw [hret3_22, bound_eq hc_1 (by have := BitVec.le_def.1 hc; simp only [BitVec.toNat_ofNat] at this ⊢; omega),
      ← hc_2, ← hpre_2]
    exact hpre_22 trivial

/-- `BlocksW` at a heap end no lower than `NEXT`: each block's members, and each member's positions
    (`ESumBlockB.PosOwned`), the caller's. -/
theorem blocksW_lower {env : Env} {m : MachineState} {top a hE : Word} {i n : Nat} (h : BlocksW env m top a i n)
    (hpo : ∀ j, i ≤ j → j < n → Field.ESumBlockB.PosOwned env m top
      (m.getMem (a + BitVec.ofNat 64 (24 * j) + 8#64)) (m.getMem (a + BitVec.ofNat 64 (24 * j) + 16#64)).toNat)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hn : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hle : (env.next m).toNat ≤ hE.toNat) : BlocksW (env.lowerHeap hE) m top a i n := by
  intro j hij hjn
  obtain ⟨hb, hu⟩ := h j hij hjn
  refine ⟨hb.imp_right fun ⟨h1, h2, h3⟩ => ⟨Multilinear.OwnSliceB.inWin_lower h1 h3 hlim hn hle, h2, h3⟩,
    fun e he => ?_⟩
  obtain ⟨h1, h2⟩ := hu e he
  exact ⟨h1, h2.imp_right fun hw => Multilinear.OwnSliceB.inWin_lower hw (hpo j hij hjn e he) hlim hn hle⟩

/-- `PreB` at the heap end `NEXT + evBudget`: the slot, the bytecode, its blocks and their members' positions the
    caller's, the point `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hE' : (env.next m).toNat + evBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hw0, ha0, ho0, hw1, ha1, ho1, hV, hBl, hpt⟩, hpw, hf, hpl⟩, -⟩, -⟩ := h
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  unfold Fits at hf
  have hle : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨Multilinear.OwnSliceB.inWin_lower hw0 ho0 hlim hn hle, ha0, ho0,
    Multilinear.OwnSliceB.inWin_lower hw1 ho1 hlim hn hle, ha1, ho1,
    Runtime.WinB.VecT.lower hV (placed_mono (Multilinear.OwnSliceB.placed_of_owned ho1 hlim) (Nat.le_refl _)
      (by simp only [Layouts.Vec.byteSize]; omega)) hn hle,
    blocksW_lower hBl (fun j hij hjn => (hpw j hij hjn).2) hlim hn hle, ?_⟩, hpw, ?_, hpl⟩
  · rcases hpt with h0 | ⟨hpw', hpa⟩
    · exact .inl h0
    rcases hpl with h0 | hp
    · exact .inl h0
    · exact .inr ⟨Runtime.WinB.InWin.lower hpw' hp hn hle, hpa⟩
  · show (env.next m).toNat + evBudget regs m ≤ _
    rw [Env.lowerHeap_heapEnd (by omega)]
    omega

end Rv64mc.Proof.Bytecode.EvaluateB

/-- info: 'Rv64mc.Proof.Bytecode.EvaluateB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bytecode.EvaluateB.total
