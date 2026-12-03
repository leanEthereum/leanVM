/-
  Rv64mcFaithful.ProofF.Keccak.SumLocal.Inner

  **One pair of `E::sum` over `verify_layer`'s closure 3**, from the inner head (label 43, `pc` 86): the chunk's
  length in `a3` (`chunk ws j`), the running sum in the frame (`top - 120`, `top - 112`): `eq_lane[j]` and
  `dot(eq_z, chunk)` (`DotC`, its stop the function's by `atLocal_none`), to `dot`'s return (`pc` 100), where
  `Prod.lean`'s `prod` takes over. One executor run.

  ## Main results

  * `inner`
-/

import Rv64mcFaithful.ProofF.Keccak.SumLocal.Prod

namespace Rv64mc.ProofF.Keccak.SumLocal
open Rv64mc.ProofF.Shared (keepAbove)

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Field
open Rv64mc.ProofF.Shared.Contracts (ESliceH DotC ClmulC)
open Rv64mc.ProofF.Shared
open Rv64mc.GenF.Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3 (Link tmpl)

set_option rv_sym.heap true in
/-- **One pair, from the inner head**: `dot`'s call, then `prod`. -/
theorem inner {env : EnvH} {p : Lprog (Op Reg) Reg} {i need needD needC : Nat} {L : Link}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hnD : 160 + needD ≤ need) (hnC : 160 + needC ≤ need)
    (hD : DotC env p L.dot.idx needD) (hC : ClmulC env p L.clmul.idx needC)
    {ws zs ls : List E} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsTH.post env (SumLocalPost ws zs ls) (fun regs _ a => StackW env (regs .x2) (fun _ => False) a)
      ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', SumLocalStop ws zs ls regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : WindowsH env top m)
    (h2r : regs .x2 = top)
    {P Qp Z : Word} (hWs : ESliceH env top P (BitVec.ofNat 64 ws.length) ws m)
    (hLs : ESliceH env top Qp (BitVec.ofNat 64 ls.length) ls m)
    (hZs : ESliceH env top Z (BitVec.ofNat 64 zs.length) zs m)
    (k : Nat)
    (ih : ∀ k' R' M', k' < k → LInv env top ret regs m P Qp Z ws zs ls k' R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 228, ret, top⟩ :: rest, R', M'⟩)
    (j : Nat) (hjk : j = (pairs ws ls).length - k) (hk0 : 0 < k) (hkN : k ≤ (pairs ws ls).length)
    (a : Model.Limbs) (hacc : Acc ws zs ls j a) (M : MachineState)
    (hS : Slots top ret regs Z (BitVec.ofNat 64 zs.length) M)
    (hfr : FrameW (fun a => StackW env top (fun _ => False) a) m M) (hst : env.Static M) (hcode : M.code = m.code)
    (R : Reg → Word) (h2 : R .x2 = top + 18446744073709551456#64) (h17 : R .x17 = 64#64)
    (h19 : R .x19 = BitVec.ofNat 64 k) (h20 : R .x20 = P + BitVec.ofNat 64 (1024 * j))
    (h8 : R .x8 = Qp + BitVec.ofNat 64 (16 * j + 8)) (h9 : R .x9 = BitVec.ofNat 64 (ws.length - 64 * j))
    (h13 : R .x13 = BitVec.ofNat 64 (chunk ws j).length) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 86, ret, top⟩ :: rest, R,
      (M.setMem (top + 18446744073709551496#64) a.1).setMem (top + 18446744073709551504#64) a.2⟩ := by
  have ht : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have ht' : 160 ≤ top.toNat := by omega
  have hNl := pairs_length ws ls
  have hj : j < (pairs ws ls).length := by omega
  have hjw : 64 * j < ws.length := by omega
  have hjl : j < ls.length := by omega
  have hn64 : ws.length < 2 ^ 64 := by
    have := hWs.2.1.1; simp only [List.length_map, GenF.Layouts.E.byteSize] at this; omega
  have hC1 := slice_chain hfr ht (chunk_slice hWs hjw) a.1 a.2
  have hZ1 := slice_chain hfr ht hZs a.1 a.2
  obtain ⟨-, hLe, hLw⟩ := hLs
  replace hLe : EListAt m Qp (ls.map Model.limbs) := hLe
  obtain ⟨hLa, hLw, hLo⟩ := hLw.resolve_left (fun h => by simp [h] at hjl)
  simp only [GenF.Layouts.E.byteSize] at hLw hLo
  obtain ⟨w0, e0⟩ := win_sub (o := 16 * j) (w := 8) hLw (by omega)
  obtain ⟨w1, e1⟩ := win_sub (o := 16 * j + 8) (w := 8) hLw (by omega)
  have hM : ∀ b : Word, b.toNat < env.stackLimit.toNat ∨ top.toNat ≤ b.toNat → M.getMem b = m.getMem b :=
    fun b hb => hfr b fun hw => by rcases hw with ⟨h1, h2⟩ | h <;> omega
  have hb0 : (Qp + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64).toNat < env.stackLimit.toNat ∨
      top.toNat ≤ (Qp + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64).toNat := by
    rw [addm8, e0]; omega
  have hb1 : (Qp + BitVec.ofNat 64 (16 * j + 8)).toNat < env.stackLimit.toNat ∨
      top.toNat ≤ (Qp + BitVec.ofNat 64 (16 * j + 8)).toNat := by
    rw [e1]; omega
  have hlimbs : Model.limbs ls[j] = (m.getMem (Qp + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64),
      m.getMem (Qp + BitVec.ofNat 64 (16 * j + 8))) := by
    rw [addm8, elem_lo hLe hjl, elem_hi hLe hjl]
  have hc0 : ((M.setMem (top + 18446744073709551496#64) a.1).setMem (top + 18446744073709551504#64) a.2).getMem
      (Qp + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64) =
      M.getMem (Qp + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64) := by
    rw [rd_chain hfr ht hb0, hM _ hb0]
  have hc1 : ((M.setMem (top + 18446744073709551496#64) a.1).setMem (top + 18446744073709551504#64) a.2).getMem
      (Qp + BitVec.ofNat 64 (16 * j + 8)) = M.getMem (Qp + BitVec.ofNat 64 (16 * j + 8)) := by
    rw [rd_chain hfr ht hb1, hM _ hb1]
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17⟩ := id hS
  have hDj := keepAbove (hD zs (chunk ws j))
  have hR := And.intro h2 (And.intro h17 (And.intro h19 (And.intro h20 (And.intro h8 (And.intro h9 h13)))))
  rv_introT hR
  rv_symTH hp stop [100] with [hL, hnD, hstk] using [hDj]
  · rw [addm8]; exact w0
  · exact w1
  · rw [s14]; exact hZ1.2.1.2
  · rw [s14]; exact hZ1.2.2
  · exact hC1.2.1.2
  · exact hC1.2.2
  · exact ⟨hs_1, atLocal_none hj hs_2⟩
  · obtain ⟨d, hd, hd0, hd1⟩ := hret1_16
    exact prod hp hL hnC hC hk hstk hal hW h2r hn64 k ih j hjk hk0 hkN a hacc hj hd _ _ hlimbs m1
      (Slots.call ht' (Slots.chain ht' hS _ _) hret1_17)
      ((hret1_17 _ (slot_le (k := 120) ht' rfl (by omega))).trans (acc_lo ht' _ _ _))
      ((hret1_17 _ (slot_le (k := 112) ht' rfl (by omega))).trans (acc_hi _ _ _))
      (frame_call ht' (frame_chain ht hfr _ _) hret1_14) hret1_15 (by rw [hret1_18]; simp [hcode])
      _ rfl rfl rfl rfl rfl rfl rfl hd0 hd1

end Rv64mc.ProofF.Keccak.SumLocal
