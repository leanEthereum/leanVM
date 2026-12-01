/-
  Rv64mc.Proof.WalkT.S5A

  The head of `walk`'s part `S5` (template labels 285 to 320): `table_sumcheck`'s result read, its `Err` stored into
  the result (labels 412 to 415, then `X192`), else the rows' pointer and count and the claims' header stored into
  the frame, the six columns' offsets stored, to the column claims' loop head (label 326) with no row done (`OInv`).

  ## Main definitions

  * `RowsS`, `OInv`

  ## Main results

  * `sh48`, `rowsS_of`, `s5a`
-/

import Rv64mc.Proof.WalkT.S5Exit
import Rv64mc.Proof.Runtime.HaltT
import Rv64mc.Gen.Tmpl.Verifier.Walk

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.FormReprT (vecT_buf)
open Rv64mc.Proof.Bus.TableSumcheckT (RowsT)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The rows `table_sumcheck` returned**, at the first state `Ms`: pointer `rq`, count `rn`, `RowsV`; unless none,
    their buffer from `0x10000000`, after the claims' first buffer, below `NEXT Ms`, 8-byte aligned. -/
def RowsS (env : Env) (Ms : MachineState) (c0 q0 rq rn : Word) : Prop :=
  RowsV env Ms rq rn ∧ (rn.toNat = 0 ∨ (0x10000000 ≤ rq.toNat ∧ (c0.toNat = 0 ∨ q0.toNat + 48 * c0.toNat ≤ rq.toNat) ∧
    rq.toNat + 48 * rn.toNat ≤ (env.next Ms).toNat ∧ rq.toNat % 8 = 0))

/-- **The column claims' loop head** (label 326, pc 652), `k` rows done: the stack pointer, the result in `s0`, the
    public input in `s6`, `k` in `s3`, the next row in `s11`, the rows' end, count and pointer at `sp + 0x88`,
    `0x28`, `0x30`; `St5` with the claims' capacity, pointer and length at `sp + 0x3c8`, `0x3d0`, `0x3d8`, the
    pointer also at `sp + 0x90` and in `s9`, the length in `s2`. -/
def OInv (Ms : MachineState) (c0 q0 rq rn : Word) (k : Nat) : Inv := fun env ret top regs m R M =>
  R .x2 = sp top ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧ R .x19 = BitVec.ofNat 64 k ∧
    R .x27 = rq + BitVec.ofNat 64 (48 * k) ∧ k < 6 ∧ k ≤ rn.toNat ∧
    M.getMem (top + 18446744073709550488#64) = rq + BitVec.ofNat 64 (48 * rn.toNat) ∧
    M.getMem (top + 18446744073709550392#64) = rn ∧ M.getMem (top + 18446744073709550400#64) = rq ∧
    ∃ c q l, St5 env ret top regs m Ms c0 q0 M c q l ∧ R .x18 = l ∧ R .x25 = q ∧
      M.getMem (top + 18446744073709551320#64) = c ∧ M.getMem (top + 18446744073709551328#64) = q ∧
      M.getMem (top + 18446744073709551336#64) = l ∧ M.getMem (top + 18446744073709550496#64) = q

/-- `48 x` as the code computes it. -/
theorem sh48 (x : Word) : x <<< 5 + x <<< 4 = BitVec.ofNat 64 (48 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat]
  omega

/-- **The rows at the first state**, from `table_sumcheck`'s `RowsT` and the claims' buffer before it. -/
theorem rowsS_of {env : Env} {M0 Ms : MachineState} {c0 q0 a : Word} (hb : BufT env M0 c0 q0 48)
    (hr : RowsT env M0 Ms a) : RowsS env Ms c0 q0 (vecPtr Ms a) (vecLen Ms a) := by
  obtain ⟨hv, hf, hj⟩ := hr
  refine ⟨fun j h => ⟨(hj j h).1, ?_⟩, ?_⟩
  · have := (hj j h).2
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc]
  obtain ⟨b, hl, -⟩ := vecT_buf hv
  rcases Nat.eq_zero_or_pos (vecLen Ms a).toNat with h0 | h0
  · exact .inl h0
  right
  rcases b with b | ⟨b1, b2, b3⟩
  · omega
  rcases hf with hf | ⟨f1, f2⟩
  · omega
  unfold Env.Live at b2
  refine ⟨b1, ?_, by rw [Nat.mul_comm]; exact b2, b3⟩
  rcases hb with hb | ⟨-, hb, -⟩
  · exact .inl hb
  · unfold Env.Live at hb; exact .inr (by omega)

set_option hygiene false in
/-- One frame store of `St5.frame`, its side goals closed. -/
local macro "s5f" : tactic => `(tactic| refine St5.frame ?_ hC hH hlim (by tn) (by tn)
  (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  (by unfold W5; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The head of `S5`**: from `I285s` at label 285 to the error exit (`X192`) or the loop head with no row done. -/
theorem s5a (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1264 ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (g192 : Goes env p i Q ret top rest regs m 384 X192)
    (gL : ∀ (c0 q0 rq rn : Word) (Ms : MachineState), H5 env top regs m Ms c0 q0 → RowsS env Ms c0 q0 rq rn →
      Goes env p i Q ret top rest regs m 652 (OInv Ms c0 q0 rq rn 0)) :
    Goes env p i Q ret top rest regs m 570 I285s := by
  intro R M ⟨⟨⟨hR, h8, hB, hO⟩, h22, hLS, hW3, hCl, hRows⟩, hH⟩
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have hlay := env.layout
  have htop := hW.top_le
  have htl := top.isLt
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hS := hC.hS
  have hx8 : env.stackLimit.toNat ≤ (R .x8).toNat ∧ (R .x8).toNat + 80 ≤ 0xc0000000 := by
    rw [h8]; rcases hC.wS with ⟨-, h⟩ | h <;> simp only [Layouts.ResultSummary.byteSize] at h <;>
      exact ⟨by omega, by omega⟩
  have hx8a : (R .x8).toNat % 8 = 0 := by rw [h8]; exact hC.aS
  clear hS
  have hS5 : St5 env ret top regs m M (R .x23) (M.getMem (top + 18446744073709550496#64)) M (R .x23)
      (M.getMem (top + 18446744073709550496#64)) (M.getMem (top + 18446744073709550464#64)) :=
    ⟨hB, Rl.refl, hCl, .inr (.inl ⟨rfl, rfl⟩), hH.1⟩
  have hX := PLift.up (And.intro hS5 (And.intro hRows hH))
  clear hB hO hLS hW3 hCl hRows hS5
  rv_introT hR'
  rv_symT hp stop [652, 384] with [hlim]
  · obtain ⟨hS5, -, hH⟩ := hX.down
    refine g192 _ _ ?_
    rw [h8]
    exact x192_err hS5 hH hC hlim rfl
  · obtain ⟨hS5, hRw, hH⟩ := hX.down
    obtain ⟨M0, hb0, hr⟩ := hRw hc
    have hRS := rowsS_of hb0 hr
    have e1 : vecPtr M (top + 18446744073709551056#64) = M.getMem (top + 18446744073709551064#64) := by
      simp only [vecPtr, Layouts.Vec.ptr, BitVec.add_assoc]; rfl
    have e2 : vecLen M (top + 18446744073709551056#64) = M.getMem (top + 18446744073709551072#64) := by
      simp only [vecLen, Layouts.Vec.len, BitVec.add_assoc]; rfl
    rw [e1, e2] at hRS
    refine gL _ _ _ _ M hH hRS _ _ ⟨rfl, h8, h22, rfl, by rw [Nat.mul_zero]; exact (BitVec.add_zero _).symm, by decide,
      Nat.zero_le _, ?_, ?_, ?_, R .x23,
      M.getMem (top + 18446744073709550496#64), M.getMem (top + 18446744073709550464#64), ?_,
      rfl, rfl, ?_, ?_, ?_, ?_⟩
    all_goals simp (config := { decide := true }) only [MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_ne, ne_eq, BitVec.add_right_inj, not_false_eq_true, sh48]
    repeat s5f
    exact hS5

end Rv64mc.Proof.WalkT

/-- info: 'Rv64mc.Proof.WalkT.s5a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkT.s5a
