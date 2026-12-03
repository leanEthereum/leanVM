/-
  Rv64mcFaithful.ProofF.Whir.FoldRow.Back

  **The outer loop's test** (labels 68 to 71): the round's address advanced by 32 and compared with the rounds' end,
  to the next round's head (label 72, `OutI`) or to the assert (label 922, `ExI`).

  ## Main results

  * `back`
-/

import Rv64mcFaithful.ProofF.Whir.FoldRow.Defs

namespace Rv64mc.ProofF.Whir.FoldRow

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Proof.Whir.FoldRowW (cur cur_all)
open Rv64mc.GenF.Verifier.Whir.FoldRow (Link tmpl)

set_option rv_sym.heap true in
theorem back {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top P : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {n0 : Nat} {values : List E} {rs : List FoldRound} {k : Nat}
    (hlim : env.stackLimit.toNat + 0x200 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : WindowsH env top m)
    (hrs : (regs .x12).toNat + 32 * rs.length < 2 ^ 64)
    (hnext : ∀ R M, OutI env top ret P regs m n0 values rs (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 144, ret, top⟩ :: rest, R, M⟩)
    (hexit : ∀ R M, ExI env top ret P regs m n0 (rs.foldl (Model.foldRowRound (BF64.ofBitVec (regs .x11))) values)
      R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1844, ret, top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (h2 : R .x2 = top + 0xfffffffffffffe00#64) (hm : Masks R)
    (hk : k < rs.length) (hB : BufE M P (cur values (BF64.ofBitVec (regs .x11)) rs (k + 1)))
    (hF : FrameAt M top (outL top ret (regs .x12 + BitVec.ofNat 64 (32 * rs.length)) P regs
      (cur values (BF64.ofBitVec (regs .x11)) rs (k + 1)).length ++
      [(top + 0xfffffffffffffe30#64, regs .x12 + BitVec.ofNat 64 (32 * k))]))
    (hcode : M.code = m.code) (hS : env.Static M) (hFW : FrameW (BW env top P n0) m M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 136, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨X, hmem⟩ := hF
  simp only [outL, saves, base, List.cons_append, List.nil_append, wr] at hmem
  obtain ⟨m18, m23, m25, m19, m20, m22, m26⟩ := hm
  have e1 : (regs .x12 + BitVec.ofNat 64 (32 * k) + 32#64).toNat = (regs .x12).toNat + 32 * (k + 1) := by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]; omega
  have e2 : (regs .x12 + BitVec.ofNat 64 (32 * rs.length)).toNat = (regs .x12).toNat + 32 * rs.length :=
    toNat_add_ofNat (by omega)
  have hR := And.intro h2 (And.intro m18 (And.intro m23 (And.intro m25 (And.intro m19 (And.intro m20
    (And.intro m22 m26))))))
  rv_introT hR
  rv_symTH hp stop [144, 1844] with [hlim]
  · have hcc := congrArg BitVec.toNat hc
    rw [e1, e2] at hcc
    have hk1 : k + 1 = rs.length := by omega
    refine hexit _ _ ⟨rfl, by rw [← cur_all hk1.symm]; exact hB, ?_, hcode, hS, hFW⟩
    rw [← cur_all hk1.symm]
    refine FrameAt.of ?_
    simp only [saves, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (rv_mem; rfl)
  · have hk1 : k + 1 < rs.length := by
      by_contra hn
      exact hc (BitVec.eq_of_toNat_eq (by rw [e1, e2]; omega))
    refine hnext _ _ ⟨rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hk1, hB, ?_, hcode, hS, hFW⟩
    · rv_mem
      exact BitVec.eq_of_toNat_eq (by rw [e1, toNat_add_ofNat (by omega)])
    · refine FrameAt.of ?_
      simp only [outL, saves, base, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_⟩
      all_goals (rv_mem; rfl)

end Rv64mc.ProofF.Whir.FoldRow
