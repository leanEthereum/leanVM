/-
  Rv64mc.Proof.Bytecode.EvaluateW

  `<Bytecode>::evaluate(&self, point) -> Result<E, VerifierError>` (function 161) writes `Model.evaluateRust bc pt` at
  its slot (`total : FnT`, `EvaluateW/Base.lean`): `EvaluateT.total`'s run with values. The size checks give the
  Model's `none` (`Err`, tag `1`) or its `some` (`evaluateRust_some`); `eq_kernel` by its functional contract
  (`EqKernelW.FnT`), once for the low coordinates and once for the high ones (two runs, one instance each); the words
  below `NEXT` kept across the prologue and both calls (`heapKept_mid`), so the bytecode's blocks (`BlocksAt`) and the
  low weights reach the sum (`at66F`, then `EvaluateW/Tail.lean`'s `tailF`).

  ## Main results

  * `pro_keep'`, `live_of_fresh`, `heapKept_mid`, `shl_eq`, `heapKept_one`, `elist_drop`, `at66F`, `pro_elist`,
    `pro_live`, `pro_heap`, `shl4`, `total`
-/

import Rv64mc.Proof.Bytecode.EvaluateW.Tail

namespace Rv64mc.Proof.Bytecode.EvaluateW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Spec.Transcript (LiveVecAt HeapKept ResultEAt)
open Rv64mc.Gen.Verifier.Bytecode.Bytecode.Evaluate (Link tmpl)
open Rv64mc.Proof.Bytecode.EvaluateT

/-- The prologue's six stores (`top - 8` to `top - 48`) keep every word below `top - 48` or at or above `top`. -/
theorem pro_keep' {m : MachineState} {top a0 a1 a2 a3 a4 a5 b : Word} (h48 : 48 ≤ top.toNat)
    (hb : b.toNat < top.toNat - 48 ∨ top.toNat ≤ b.toNat) :
    ((((((m.setMem (top + 18446744073709551608#64) a0).setMem (top + 18446744073709551600#64) a1).setMem
      (top + 18446744073709551592#64) a2).setMem (top + 18446744073709551584#64) a3).setMem
      (top + 18446744073709551576#64) a4).setMem (top + 18446744073709551568#64) a5).getMem b = m.getMem b := by
  have ne : ∀ o : Word, ∀ k, o.toNat + k = 2 ^ 64 → 8 ≤ k → k ≤ 48 → b ≠ top + o := fun o k ho h1 h2 =>
    Tactic.ne_of_toNat (by rw [BitVec.toNat_add]; omega)
  rw [rd_ne (ne _ 48 rfl (by omega) (by omega)), rd_ne (ne _ 40 rfl (by omega) (by omega)),
    rd_ne (ne _ 32 rfl (by omega) (by omega)), rd_ne (ne _ 24 rfl (by omega) (by omega)),
    rd_ne (ne _ 16 rfl (by omega) (by omega)), rd_ne (ne _ 8 rfl (by omega) (by omega))]

/-- **A fresh vector of a non-empty list is live.** -/
theorem live_of_fresh {env : Env} {M M' : MachineState} {a ptr : Word} {cap : Nat} {xs : List (Word × Word)}
    (hv : VecAt EListAt M' a ptr cap xs) (hf : cap = 0 ∨ env.Fresh M M' ptr (Layouts.E.byteSize * cap))
    (hne : 0 < xs.length) : LiveVecAt env 16 EListAt M' a xs := by
  have := hv.len_le
  rcases hf with h0 | ⟨-, h2⟩
  · omega
  · refine ⟨ptr, cap, hv, ?_⟩
    unfold Env.Live
    simp only [Layouts.E.byteSize] at h2
    omega

/-- **Across the prologue and both `eq_kernel`s** the words below `NEXT` are kept. -/
theorem heapKept_mid {env : Env} {m P m1 m2 : MachineState} {top : Word} {out1 out2 : Word → Prop}
    (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hnP : (env.next m).toNat ≤ (env.next P).toNat)
    (hPm : ∀ b : Word, b.toNat < (env.next m).toNat → P.getMem b = m.getMem b)
    (hf1 : env.Frame (top + 18446744073709551456#64) out1 P m1)
    (ho1 : ∀ a, out1 a → InRange (top + 18446744073709551456#64) 24 a)
    (hk1' : ∀ a : Word, a.toNat < (env.next P).toNat ∨ (top + 18446744073709551456#64).toNat ≤ a.toNat →
      ¬ out1 a → m1.getMem a = P.getMem a)
    (hf2 : env.Frame (top + 18446744073709551456#64) out2 m1 m2)
    (ho2 : ∀ a, out2 a → InRange (top + 18446744073709551480#64) 24 a)
    (hk2' : ∀ a : Word, a.toNat < (env.next m1).toNat ∨ (top + 18446744073709551456#64).toNat ≤ a.toNat →
      ¬ out2 a → m2.getMem a = m1.getMem a) :
    HeapKept env m m2 ∧ HeapKept env m1 m2 := by
  have hlay := env.layout
  have e456 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e480 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hn1 := hf1.2.1
  have hn2 := hf2.2.1
  have h12 : HeapKept env m1 m2 := ⟨hf2.1, fun b hb =>
    hk2' b (.inl hb) fun h => by have := ho2 b h; unfold InRange at this; omega⟩
  refine ⟨⟨by have := hf1.1; have := hf2.1; omega, fun b hb => ?_⟩, h12⟩
  rw [h12.2 b (by have := hf1.1; omega), hk1' b (.inl (by omega))
    (fun h => by have := ho1 b h; unfold InRange at this; omega), hPm b hb]

/-- `1 <<< (x & 63)` of a length below `64`: `2^x`. -/
theorem shl_eq {x : Word} (h : x.toNat < 64) : 1#64 <<< (x &&& 63#64).toNat = BitVec.ofNat 64 (2 ^ x.toNat) := by
  have hm : (x &&& 63#64).toNat = x.toNat := by
    rw [BitVec.toNat_and, show (63#64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  apply BitVec.eq_of_toNat_eq
  have : 2 ^ x.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h
  rw [hm, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#64).toNat = 1 from rfl, one_mul, BitVec.toNat_ofNat]

/-- **The words below `NEXT` across the prologue and the first `eq_kernel`.** -/
theorem heapKept_one {env : Env} {m P m1 : MachineState} {top : Word} {out1 : Word → Prop}
    (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hnP : (env.next m).toNat ≤ (env.next P).toNat)
    (hPm : ∀ b : Word, b.toNat < (env.next m).toNat → P.getMem b = m.getMem b)
    (hf1 : env.Frame (top + 18446744073709551456#64) out1 P m1)
    (ho1 : ∀ a, out1 a → InRange (top + 18446744073709551456#64) 24 a)
    (hk1' : ∀ a : Word, a.toNat < (env.next P).toNat ∨ (top + 18446744073709551456#64).toNat ≤ a.toNat →
      ¬ out1 a → m1.getMem a = P.getMem a) : HeapKept env m m1 := by
  have hlay := env.layout
  have e456 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨by have := hf1.1; omega, fun b hb => ?_⟩
  rw [hk1' b (.inl (by omega)) (fun h => by have := ho1 b h; unfold InRange at this; omega), hPm b hb]

/-- `EListAt` of a suffix. -/
theorem elist_drop {m : MachineState} {a : Word} {es : List (Word × Word)} (h : EListAt m a es) {j : Nat}
    (hj : j ≤ es.length) : EListAt m (a + BitVec.ofNat 64 (16 * j)) (es.drop j) := by
  have h1 := h.1
  simp only [Layouts.E.byteSize] at h1
  have e : (a + BitVec.ofNat 64 (16 * j)).toNat = a.toNat + 16 * j := toNat_add_ofNat (by omega)
  refine ⟨by simp only [List.length_drop, Layouts.E.byteSize]; rw [e]; omega, fun k hk => ?_⟩
  have hk' : j + k < es.length := by simp at hk; omega
  have := h.2 (j + k) hk'
  rw [List.getElem_drop]
  have ea : a + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 (Layouts.E.byteSize * k) =
      a + BitVec.ofNat 64 (Layouts.E.byteSize * (j + k)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [Layouts.E.byteSize, BitVec.toNat_add,
      BitVec.toNat_ofNat]; omega
  rw [ea]; exact this

/-- **From the second `eq_kernel`'s return**, with values: `EvaluateT.at66`'s facts, the blocks kept from the entry
    (`heapKept_mid`), both eq tables live, then `tailF`. -/
theorem at66F (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS : Nat} (hnS : 160 + needS ≤ need)
    (hsum : Field.ESumBlocksW.SumFnT env p L.sumMapZipIterVecTKVecU16H3bc86957.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {bc : Model.BytecodeRust} {pt : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsT.post env (Spec.Bytecode.Evaluate.Post bc pt) (Spec.Whir.SretOut 24) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0) (hoS : env.Owned m top (regs .x10) 24)
    (hwB : InWin env (regs .x11) 32) (haB : (regs .x11).toNat % 8 = 0) (hoB : env.Owned m top (regs .x11) 32)
    (hV : VecT env m (regs .x11) 24)
    (hBl : Field.ESumBlocksT.BlocksW env m top (vecPtr m (regs .x11)) 0 (vecLen m (regs .x11)).toNat)
    (hev : Model.evaluateRust bc pt = some (evalVal bc pt)) (hBc : BlocksAt env m (regs .x11) bc.blocks)
    {P m1 m2 : MachineState} {out1 out2 : Word → Prop} {R : Reg → Word}
    (hP : Mem env ret top regs m P)
    (hPm : ∀ b : Word, b.toNat + 8 ≤ (env.next m).toNat ∨ top.toNat ≤ b.toNat → P.getMem b = m.getMem b)
    (hPm' : ∀ b : Word, b.toNat < (env.next m).toNat → P.getMem b = m.getMem b)
    (hf1 : env.Frame (top + 18446744073709551456#64) out1 P m1)
    (ho1 : ∀ a, out1 a → InRange (top + 18446744073709551456#64) 24 a)
    (hk1 : ∀ a : Word, top + 18446744073709551456#64 ≤ a → ¬ out1 a → m1.getMem a = P.getMem a)
    (hk1' : ∀ a : Word, a.toNat < (env.next P).toNat ∨ (top + 18446744073709551456#64).toNat ≤ a.toNat →
      ¬ out1 a → m1.getMem a = P.getMem a)
    (hc1 : m1.code = P.code) (hs1 : env.Static m1) (hv1 : VecT env m1 (top + 18446744073709551456#64) 16)
    (hL1 : ∃ ptr cap, VecAt EListAt m1 (top + 18446744073709551456#64) ptr cap
      ((Model.eqKernelRust (pt.take (min pt.length Model.blockLog))).map Model.limbs) ∧
      (cap = 0 ∨ env.Fresh P m1 ptr (Layouts.E.byteSize * cap)))
    (hf2 : env.Frame (top + 18446744073709551456#64) out2 m1 m2)
    (ho2 : ∀ a, out2 a → InRange (top + 18446744073709551480#64) 24 a)
    (hk2 : ∀ a : Word, top + 18446744073709551456#64 ≤ a → ¬ out2 a → m2.getMem a = m1.getMem a)
    (hk2' : ∀ a : Word, a.toNat < (env.next m1).toNat ∨ (top + 18446744073709551456#64).toNat ≤ a.toNat →
      ¬ out2 a → m2.getMem a = m1.getMem a)
    (hc2 : m2.code = m1.code) (hs2 : env.Static m2) (hv2 : VecT env m2 (top + 18446744073709551480#64) 16)
    (hL2 : ∃ ptr cap, VecAt EListAt m2 (top + 18446744073709551480#64) ptr cap
      ((Model.eqKernelRust (pt.drop (min pt.length Model.blockLog))).map Model.limbs) ∧
      (cap = 0 ∨ env.Fresh m1 m2 ptr (Layouts.E.byteSize * cap)))
    (hR : ∀ M, Mem env ret top regs m M → TInv env ret top regs m R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, m2⟩ := by
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have hnx := hW.heapEnd_le
  obtain ⟨hK, hK12⟩ := heapKept_mid hlim (le_trans hP.next_le hP.1.2.1) hP.next_le hPm' hf1 ho1 hk1' hf2 ho2 hk2'
  obtain ⟨hM2, hLo, hHi, hK'⟩ := mid_ok hlim hP hf1 ho1 hk1 hk1' hc1 hs1 hv1 hf2 ho2 hk2 hk2' hc2 hs2 hv2
  have hK'' : ∀ b : Word, b.toNat + 8 ≤ (env.next m).toNat ∨ top.toNat ≤ b.toNat → m2.getMem b = m.getMem b :=
    fun b hb => (hK' b hb).trans (hPm b hb)
  have hn2 : (env.next m).toNat ≤ (env.next m2).toNat := hM2.next_le
  have hl := hwB.lt
  have k8 := hK'' (regs .x11 + 8#64) (by rw [toNat_add_ofNat (by omega)]; rcases hoB.1 with h | h <;> omega)
  have k16 := hK'' (regs .x11 + 16#64) (by rw [toNat_add_ofNat (by omega)]; rcases hoB.1 with h | h <;> omega)
  have hS : VecT env m2 (regs .x11) 24 := Layout.FormReprT.vecT_keep hV hn2 fun b h1 h2 =>
    hK'' b (by rcases hoB.1 with h | h <;> omega)
  have hB2 : Field.ESumBlocksT.BlocksW env m2 top (vecPtr m2 (regs .x11)) 0 (vecLen m2 (regs .x11)).toNat := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecLen_eq, k8, k16, ← Runtime.VecHdrT.vecPtr_eq,
      ← Runtime.VecHdrT.vecLen_eq]
    obtain ⟨hb, hle, -⟩ := Layout.FormReprT.vecT_buf hV
    rcases hb with h0 | ⟨b1, b2, b3⟩
    · rw [h0]; exact blocksW_zero
    · unfold Env.Live at b2
      exact blocksW_keep hBl ⟨.inl (by omega), by omega⟩ hK'' hn2 (Nat.le_refl _)
  have hBc2 : BlocksAt env m2 (regs .x11) bc.blocks := blocksAt_keep hK hBc
    (by simp only [Layouts.Vec.byteSize]; omega) fun b hb => by
      unfold InRange at hb
      simp only [Layouts.Vec.byteSize] at hb
      exact hK'' b (by rcases hoB.1 with h | h <;> omega)
  have hne : ∀ l : List E, 0 < ((Model.eqKernelRust l).map Model.limbs).length := fun l => by
    rw [List.length_map, length_eqKernelRust]; exact Nat.two_pow_pos _
  have e456 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hLv : LiveVecAt env 16 EListAt m2 (top + 18446744073709551456#64)
      ((Model.eqKernelRust (pt.take (min pt.length Model.blockLog))).map Model.limbs) := by
    obtain ⟨ptr, cap, hv, hf⟩ := hL1
    refine (live_of_fresh hv hf (hne _)).keep' hK12 (by simp only [Layouts.Vec.byteSize]; omega)
      (fun b hb => ?_) fun _ hl' he => Spec.Transcript.keepEList hK12 he hl'
    unfold InRange at hb
    simp only [Layouts.Vec.byteSize] at hb
    exact hk2 b (Tactic.le_of_toNat (by omega)) fun h => by
      have := ho2 b h; unfold InRange at this; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
  have hHv : LiveVecAt env 16 EListAt m2 (top + 18446744073709551480#64)
      ((Model.eqKernelRust (pt.drop (min pt.length Model.blockLog))).map Model.limbs) := by
    obtain ⟨ptr, cap, hv, hf⟩ := hL2
    exact live_of_fresh hv hf (hne _)
  exact tailF env p i L hp hL hnS hsum hstop hk hstk hal hW hwS haS hoS hwB haB hoB (hR _ hM2) hLo hHi hS hB2 hev
    hBc2 hLv hHv

/-- The point's slice across the prologue's stores. -/
theorem pro_elist {env : Env} {m : MachineState} {top a0 a1 a2 a3 a4 a5 a : Word} {es : List (Word × Word)}
    (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (h : EListAt m a es) (hl : env.Live m a (Layouts.E.byteSize * es.length)) :
    EListAt ((((((m.setMem (top + 18446744073709551608#64) a0).setMem (top + 18446744073709551600#64) a1).setMem
      (top + 18446744073709551592#64) a2).setMem (top + 18446744073709551584#64) a3).setMem
      (top + 18446744073709551576#64) a4).setMem (top + 18446744073709551568#64) a5) a es := by
  have hlay := env.layout
  unfold Env.Live at hl
  refine h.keep fun b hb => pro_keep' (by omega) (.inl ?_)
  unfold InRange at hb
  omega

/-- A live range across the prologue's stores. -/
theorem pro_live {env : Env} {m : MachineState} {top a0 a1 a2 a3 a4 a5 a : Word} {n : Nat}
    (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) (hl : env.Live m a n) :
    env.Live ((((((m.setMem (top + 18446744073709551608#64) a0).setMem (top + 18446744073709551600#64) a1).setMem
      (top + 18446744073709551592#64) a2).setMem (top + 18446744073709551584#64) a3).setMem
      (top + 18446744073709551576#64) a4).setMem (top + 18446744073709551568#64) a5) a n := by
  have hlay := env.layout
  unfold Env.Live at hl ⊢
  unfold Env.next at hl ⊢
  rw [pro_keep' (by omega) (.inl (by omega))]
  exact hl

/-- The prologue's stores keep the heap and `NEXT`. -/
theorem pro_heap {env : Env} {m : MachineState} {top a0 a1 a2 a3 a4 a5 : Word}
    (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) :
    (∀ b : Word, b.toNat < (env.next m).toNat →
      ((((((m.setMem (top + 18446744073709551608#64) a0).setMem (top + 18446744073709551600#64) a1).setMem
        (top + 18446744073709551592#64) a2).setMem (top + 18446744073709551584#64) a3).setMem
        (top + 18446744073709551576#64) a4).setMem (top + 18446744073709551568#64) a5).getMem b = m.getMem b) ∧
    (env.next m).toNat ≤ (env.next ((((((m.setMem (top + 18446744073709551608#64) a0).setMem
      (top + 18446744073709551600#64) a1).setMem (top + 18446744073709551592#64) a2).setMem
      (top + 18446744073709551584#64) a3).setMem (top + 18446744073709551576#64) a4).setMem
      (top + 18446744073709551568#64) a5)).toNat := by
  have hlay := env.layout
  refine ⟨fun b hb => pro_keep' (by omega) (.inl (by omega)), ?_⟩
  unfold Env.next; rw [pro_keep' (by omega) (.inl (by omega))]

/-- `x <<< 4` as a product. -/
theorem shl4 (x : Word) : x <<< 4 = BitVec.ofNat 64 (16 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

-- Both runs (to the first `eq_kernel`'s return, then to the second's), the size checks' `Err` returns and the
-- slices' facts in both branches exceed the default budget.
set_option maxHeartbeats 700000 in
set_option rv_sym.heap true in
/-- **`Bytecode::evaluate` writes `Model.evaluateRust bc pt`** at its slot: the size checks (`Err`, or `evalVal`),
    the low coordinates' `eq_kernel`, then the high ones', then `at66F`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needK needS : Nat} (hnK : 160 + needK ≤ need) (hnS : 160 + needS ≤ need)
    (hek : Multilinear.EqKernelW.FnT env p L.eqKernel.idx needK)
    (hsum : Field.ESumBlocksW.SumFnT env p L.sumMapZipIterVecTKVecU16H3bc86957.idx needS) :
    FnT env p i need := by
  intro bc pt
  rv_autoT hp stop [2] with [hL]
  obtain ⟨⟨-, -, hbc, ⟨hx13, hpt⟩, hlv⟩, hbl⟩ := hpre_22
  have hlay := env.layout
  have hnl : pt.length < 2 ^ 64 := by
    have := hpt.1; simp only [List.length_map, Layouts.E.byteSize] at this; omega
  have h13 : (regs .x13).toNat = pt.length := by
    rw [hx13, List.length_map, BitVec.toNat_ofNat]; omega
  have hlen : m.getMem (regs .x11 + 24#64) = BitVec.ofNat 64 bc.len := hbc.len
  have hBc : BlocksAt env m (regs .x11) bc.blocks := by
    have := hbc.blocks
    rwa [show regs .x11 + BitVec.ofNat 64 Layouts.Bytecode.blocks = regs .x11 from BitVec.add_zero _] at this
  have hlv' : env.Live m (regs .x12) (Layouts.E.byteSize * (pt.map Model.limbs).length) := by
    simpa only [List.length_map] using hlv
  clear hbc hlv hx13
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have hT : True → ∀ k, EListAt m (regs .x12) ((pt.take k).map Model.limbs) ∧
      env.Live m (regs .x12) (Layouts.E.byteSize * ((pt.take k).map Model.limbs).length) := fun _ k => by
    refine ⟨by rw [List.map_take]; exact elist_take hpt _, ?_⟩
    have := hlv'
    unfold Env.Live at this ⊢
    simp only [List.length_map, List.length_take, Layouts.E.byteSize] at this ⊢
    have := Nat.min_le_right k pt.length
    omega
  have hDr : True → ∀ j, j ≤ pt.length →
      EListAt m (regs .x12 + BitVec.ofNat 64 (16 * j)) ((pt.drop j).map Model.limbs) ∧
      env.Live m (regs .x12 + BitVec.ofNat 64 (16 * j)) (Layouts.E.byteSize * ((pt.drop j).map Model.limbs).length) :=
    fun _ j hj => by
    refine ⟨by rw [List.map_drop]; exact elist_drop hpt (by simpa using hj), ?_⟩
    have := hlv'
    have hb := hpt.1
    unfold Env.Live at this ⊢
    simp only [List.length_map, List.length_drop, Layouts.E.byteSize] at this hb ⊢
    rw [toNat_add_ofNat (by omega)]
    omega
  clear hpt hlv'
  replace hBc := fun (_ : True) => hBc
  rv_symT hp stop [56] with [hL] using [hek (pt.take (min pt.length Model.blockLog))]
  -- `Err`: the point too long
  · have : 63 < (regs .x13).toNat := BitVec.lt_def.1 hc
    rw [evaluateRust_none fun h => by omega]
    exact ⟨rfl, by decide⟩
  -- `Err`: the length not `2^|point|`
  · have : (regs .x13).toNat ≤ 63 := BitVec.le_def.1 hc_1
    rw [evaluateRust_none fun h => hc (by rw [hlen, shl_eq (by omega), h13, ← h.2])]
    exact ⟨rfl, by decide⟩
  all_goals
    have h63 : (regs .x13).toNat ≤ 63 := BitVec.le_def.1 hc_1
    have hev : Model.evaluateRust bc pt = some (evalVal bc pt) := by
      refine evaluateRust_some (by omega) ?_
      have hp2 : 2 ^ pt.length < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
      have := congrArg BitVec.toNat hc_2
      rw [hlen, shl_eq (by omega), h13, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbl,
        Nat.mod_eq_of_lt hp2] at this
      exact this
    clear hc_2
  -- the point shorter than `14`: all of it low
  · apply BitVec.eq_of_toNat_eq
    have : (regs .x13).toNat < 14 := BitVec.lt_def.1 hc
    rw [h13, BitVec.toNat_ofNat, List.length_map, List.length_take, Model.blockLog]
    omega
  · exact pro_elist hlim hpre_5 (hT trivial _).1 (hT trivial _).2
  · refine pro_live hlim ?_
    have := (hT trivial (min pt.length Model.blockLog)).2
    simpa only [List.length_map] using this
  · have hl14 : (regs .x13).toNat < 14 := BitVec.lt_def.1 hc
    have hmin : min pt.length Model.blockLog = pt.length := by rw [Model.blockLog]; omega
    have hK1 : HeapKept env m m1 := heapKept_one (hf1 := hret1_14) hlim hpre_5 (pro_heap hlim hpre_5).2
      (pro_heap hlim hpre_5).1 (fun a ha => by
        simpa only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using ha) keep1_2
    have c14 := hret1_14
    have c15 := hret1_15
    have c16 := hret1_16
    have c17 := hret1_17
    have c18 := hret1_18
    have c19 := hret1_19
    have c20 := hret1_20
    have c21 := hret1_21
    have c24 := hret1_24
    have c25 := hret1_25
    have ck1 := keep1_1
    have ck2 := keep1_2
    have ha : regs .x12 + regs .x13 <<< 4 = regs .x12 + BitVec.ofNat 64 (16 * min pt.length Model.blockLog) := by
      rw [shl4, h13, hmin]
    have hd := hDr trivial (min pt.length Model.blockLog) (Nat.min_le_left _ _)
    clear hT hDr
    rv_symT hp stop [66] with [hL] using [hek (pt.drop (min pt.length Model.blockLog))]
    · exact .inl (by simp)
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.sub_self, BitVec.toNat_ofNat, List.length_map, List.length_drop, hmin, Nat.sub_self]
      rfl
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      rw [ha]
      exact Spec.Transcript.keepEList hK1 hd.1 hd.2
    · rw [ha]
      have := hK1.live hd.2
      simpa only [List.length_map] using this
    · refine at66F env p i L hp hL hnS hsum hstop hk hpre_3 hpre_23 hpre_24 hpre_6 hpre_7 ⟨hpre_2 ▸ hpre_8, hpre_9⟩
        hpre_10 hpre_11 ⟨hpre_2 ▸ hpre_12, hpre_13⟩
        ⟨hpre_14, ⟨hpre_15, hpre_16, hpre_17, hpre_18⟩, hpre_19⟩
        (hpre_2 ▸ hpre_20) hev (hBc trivial)
        (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT)
        (fun b hb => pro_keep (by omega) hpre_5 hb) (pro_heap hlim hpre_5).1 c14 (fun a ha => by
          simpa only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using ha)
        ck1 ck2 c25 c15 ⟨c16, ⟨c17, c18, c19, c20⟩, c21⟩ c24
        hret1_14 (fun a ha => by
          simpa only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using ha)
        keep1_1 keep1_2 hret1_25 hret1_15 ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩ hret1_24
        fun M hM => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM⟩
  -- the point at least `14` long: `14` low, the rest high
  · apply BitVec.eq_of_toNat_eq
    have : 14 ≤ (regs .x13).toNat := BitVec.le_def.1 hc
    simp only [BitVec.toNat_ofNat, List.length_map, List.length_take, Model.blockLog]
    omega
  · exact pro_elist hlim hpre_5 (hT trivial _).1 (hT trivial _).2
  · refine pro_live hlim ?_
    have := (hT trivial (min pt.length Model.blockLog)).2
    simpa only [List.length_map] using this
  · have hl14 : 14 ≤ (regs .x13).toNat := BitVec.le_def.1 hc
    have hmin : min pt.length Model.blockLog = 14 := by rw [Model.blockLog]; omega
    have hK1 : HeapKept env m m2 := heapKept_one (hf1 := hret2_14) hlim hpre_5 (pro_heap hlim hpre_5).2
      (pro_heap hlim hpre_5).1 (fun a ha => by
        simpa only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using ha) keep2_2
    have c14 := hret2_14
    have c15 := hret2_15
    have c16 := hret2_16
    have c17 := hret2_17
    have c18 := hret2_18
    have c19 := hret2_19
    have c20 := hret2_20
    have c21 := hret2_21
    have c24 := hret2_24
    have c25 := hret2_25
    have ck1 := keep2_1
    have ck2 := keep2_2
    have ha : regs .x12 + 224#64 = regs .x12 + BitVec.ofNat 64 (16 * min pt.length Model.blockLog) := by
      rw [hmin]
    have hd := hDr trivial (min pt.length Model.blockLog) (Nat.min_le_left _ _)
    clear hT hDr
    rv_symT hp stop [66] with [hL] using [hek (pt.drop (min pt.length Model.blockLog))]
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, List.length_map, List.length_drop, hmin, BitVec.toNat_add, BitVec.toNat_ofNat, h13]
      omega
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      rw [ha]
      exact Spec.Transcript.keepEList hK1 hd.1 hd.2
    · rw [ha]
      have := hK1.live hd.2
      simpa only [List.length_map] using this
    · refine at66F env p i L hp hL hnS hsum hstop hk hpre_3 hpre_23 hpre_24 hpre_6 hpre_7 ⟨hpre_2 ▸ hpre_8, hpre_9⟩
        hpre_10 hpre_11 ⟨hpre_2 ▸ hpre_12, hpre_13⟩
        ⟨hpre_14, ⟨hpre_15, hpre_16, hpre_17, hpre_18⟩, hpre_19⟩
        (hpre_2 ▸ hpre_20) hev (hBc trivial)
        (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT)
        (fun b hb => pro_keep (by omega) hpre_5 hb) (pro_heap hlim hpre_5).1 c14 (fun a ha => by
          simpa only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using ha)
        ck1 ck2 c25 c15 ⟨c16, ⟨c17, c18, c19, c20⟩, c21⟩ c24
        hret1_14 (fun a ha => by
          simpa only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using ha)
        keep1_1 keep1_2 hret1_25 hret1_15 ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩ hret1_24
        fun M hM => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM⟩

end Rv64mc.Proof.Bytecode.EvaluateW

/-- info: 'Rv64mc.Proof.Bytecode.EvaluateW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bytecode.EvaluateW.total
