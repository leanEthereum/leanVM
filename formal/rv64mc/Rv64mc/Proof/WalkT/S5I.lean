/-
  Rv64mc.Proof.WalkT.S5I

  The setup of the column claims' inner loop in `walk` (template labels 338 to 346, `pi`), to its head (label 347,
  `IInv`), and `clone`'s contract at the loop's call (label 353), sealed (`clSealed`): from `walk`'s stack pointer into
  `sp + 0x458`, `St5` kept.

  ## Main definitions

  * `ClP`, `ClQ`, `IInv`

  ## Main results

  * `clSealed`, `rowB`, `pi`
-/

import Rv64mc.Proof.WalkT.S5L
import Rv64mc.Proof.WalkT.S5Call
import Rv64mc.Proof.Runtime.CloneT

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.CloneT (CloneSpecT ClonePreT ClonePostT)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- `clone`'s precondition at label 353: from `walk`'s stack pointer into `sp + 0x458`, the source slice `BufT`, and
    `St5`. -/
@[irreducible] def ClP (env : Env) (ret top : Word) (regs : Reg → Word) (m Ms : MachineState) (c0 q0 c q l : Word)
    (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = top + 18446744073709551464#64 ∧ BufT env M (r .x12) (r .x11) 16 ∧
    St5 env ret top regs m Ms c0 q0 M c q l

/-- `clone`'s postcondition at label 353: `St5` kept, the clone at `sp + 0x458` a `Vec<E>`, every other word of the
    frame kept. -/
@[irreducible] def ClQ (env : Env) (ret top : Word) (regs : Reg → Word) (m Ms : MachineState) (c0 q0 c q l : Word)
    (_r : Reg → Word) (M : MachineState) (_r' : Reg → Word) (M' : MachineState) : Prop :=
  St5 env ret top regs m Ms c0 q0 M' c q l ∧ VecT env M' (top + 18446744073709551464#64) 16 ∧
    ∀ a : Word, top.toNat - 1264 ≤ a.toNat → ¬ InRange (top + 18446744073709551464#64) 24 a →
      M'.getMem a = M.getMem a

/-- **`clone`'s contract at label 353**, from `ClP` to `ClQ`. -/
theorem clSealed {p : Lprog (Op Reg) Reg} {j needC : Nat} (hcl : CloneSpecT env 16 p j needC)
    (hC : Ctx env top regs m) {Ms : MachineState} {c0 q0 c q l : Word} (hH : H5 env top regs m Ms c0 q0)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needC (ClP env ret top regs m Ms c0 q0 c q l) (ClQ env ret top regs m Ms c0 q0 c q l)
      SretVecOut (Stop := AbortStop) := by
  have hl := env.layout
  have htl := top.isLt
  have es : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
  refine Isa.TContract.mono hcl (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold ClP at hcp
    obtain ⟨e2, e10, hb, -⟩ := hcp
    have esp : (sp top).toNat = top.toNat - 1264 := by tn
    refine ⟨⟨.inr (by rw [e2, e10, es, esp]; omega), by rw [e10, es]; simp only [Layouts.Vec.byteSize]; omega⟩, ?_,
      by rw [e10, es]; omega, hb⟩
    unfold Runtime.MemsetT.InWin; rw [e10, es]; simp only [Layouts.Vec.byteSize]; right; omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold ClP at hcp
    obtain ⟨e2, e10, -, hS⟩ := hcp
    have e2' : top' = sp top := hpre.1.1.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold ClQ
    have hO : ∀ a, SretVecOut r M' a → top.toNat - 152 ≤ a.toNat ∧ a.toNat < top.toNat - 128 := fun a h => by
      unfold SretVecOut InRange at h; rw [e10, es] at h; simp only [Layouts.Vec.byteSize] at h; omega
    obtain ⟨hS', rd, -⟩ := hS.callK hC hH hlim hf hc hst (fun a h => by have := hO a h; omega)
      fun b hb h => by have := hO b h; unfold W5 at hb; omega
    refine ⟨hS', by rw [← e10]; exact hP.1, fun a h1 h2 => rd a h1 fun h => h2 ?_⟩
    unfold SretVecOut at h; rwa [e10] at h

/-- **The inner loop's head** (label 347, pc 694), `t` of row `k`'s `vn` values done (values at `vp`), claims of
    capacity `c` at `q` from length `l0`: as `OInv` at `k` but the claims' length and the next claim's address in
    `s2` and `s9`, the values' and the point's buffers, the next value's address in `s10`, their end in `s8`. -/
def IInv (Ms : MachineState) (c0 q0 rq rn : Word) (k : Nat) (c q l0 vn vp : Word) (t : Nat) : Inv :=
  fun env ret top regs m R M =>
  R .x2 = sp top ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧ R .x19 = BitVec.ofNat 64 k ∧
    R .x27 = rq + BitVec.ofNat 64 (48 * k) ∧ k < 6 ∧ k < rn.toNat ∧
    M.getMem (top + 18446744073709550488#64) = rq + BitVec.ofNat 64 (48 * rn.toNat) ∧
    M.getMem (top + 18446744073709550392#64) = rn ∧ M.getMem (top + 18446744073709550400#64) = rq ∧
    0x10000000 ≤ vp.toNat ∧ vp.toNat + 16 * vn.toNat ≤ (env.next Ms).toNat ∧ vp.toNat % 8 = 0 ∧
    BufT env Ms (Ms.getMem (rq + BitVec.ofNat 64 (48 * k + 16))) (Ms.getMem (rq + BitVec.ofNat 64 (48 * k + 8))) 16 ∧
    t < vn.toNat ∧ l0.toNat + vn.toNat ≤ c.toNat ∧
    R .x26 = vp + BitVec.ofNat 64 (8 + 16 * t) ∧ R .x24 = vp + BitVec.ofNat 64 (8 + 16 * vn.toNat) ∧
    R .x18 = l0 + vn ∧ R .x25 = q + BitVec.ofNat 64 (48 * (l0.toNat + t)) ∧
    St5 env ret top regs m Ms c0 q0 M c q (BitVec.ofNat 64 (l0.toNat + t)) ∧
    M.getMem (top + 18446744073709551320#64) = c ∧ M.getMem (top + 18446744073709551328#64) = q ∧
    M.getMem (top + 18446744073709550496#64) = q

/-- **Row `k`'s point and values buffers** at the first state, as their words read. -/
theorem rowB {Ms : MachineState} {c0 q0 rq rn : Word} (h : RowsS env Ms c0 q0 rq rn) {k : Nat}
    (hk : k < rn.toNat) :
    BufT env Ms (Ms.getMem (rq + BitVec.ofNat 64 (48 * k + 16))) (Ms.getMem (rq + BitVec.ofNat 64 (48 * k + 8))) 16 ∧
      BufT env Ms (Ms.getMem (rq + BitVec.ofNat 64 (48 * k + 40)))
        (Ms.getMem (rq + BitVec.ofNat 64 (48 * k + 32))) 16 := by
  obtain ⟨h1, h2⟩ := h.1 k hk
  have a1 := (Layout.FormReprT.vecT_buf h1).1
  have a2 := (Layout.FormReprT.vecT_buf h2).1
  simp only [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc, ← BitVec.ofNat_add,
    Nat.add_assoc, Nat.reduceAdd] at a1 a2
  exact ⟨a1, a2⟩

set_option hygiene false in
/-- One frame store of `St5.frame`, its side goals closed. -/
local macro "s5f" : tactic => `(tactic| refine St5.frame ?_ hC hH hlim (by tn) (by tn)
  (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  (by unfold W5; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The inner loop's setup** (labels 338 to 346): the claims' pointer saved at `sp + 0x90`, the next claim's address
    and the values' range computed, to the inner loop's head with no value done. -/
theorem pi (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) {Ms : MachineState}
    {c0 q0 rq rn : Word} (hH : H5 env top regs m Ms c0 q0) (hRS : RowsS env Ms c0 q0 rq rn) {k : Nat}
    (gI : ∀ c q l, Goes env p i Q ret top rest regs m 694 (IInv Ms c0 q0 rq rn k c q l
      (Ms.getMem (rq + BitVec.ofNat 64 (48 * k + 40))) (Ms.getMem (rq + BitVec.ofNat 64 (48 * k + 32))) 0)) :
    Goes env p i Q ret top rest regs m 676 (RowI Ms c0 q0 rq rn k fun c l v => l.toNat + v.toNat ≤ c.toNat) := by
  intro R M ⟨hR, h8, h22, h19, h27, hk6, hkn, h88, h28, h30, h24, h26, hv, c, q, l, hS, h18, h25, hc8, hd0, hd8, hP⟩
  have htl := top.isLt
  have hlay := env.layout
  have htop := hW.top_le
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hW' : Windows env (top + 18446744073709550352#64) M :=
    (hW.after hS.base.1.2.1 hS.base.1.1.1).callee (by tn)
  have hX := PLift.up hS
  clear hS
  rv_introT hR'
  rv_symT hp stop [694] with [hlim]
  have hS := hX.down
  obtain ⟨hB1, hB2⟩ := rowB hRS hkn
  rw [← h24, ← h26] at hB2
  have hnl := (env.next Ms).isLt
  rcases hB2 with h0 | ⟨v1, v2, v3⟩
  · omega
  unfold Env.Live at v2
  have hsh4 : (R .x24 <<< 4).toNat = 16 * (R .x24).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have el : BitVec.ofNat 64 (l.toNat + 0) = l := by simp
  refine gI c q l _ _ ⟨rfl, h8, h22, h19, h27, hk6, hkn, ?_, ?_, ?_, ?_, ?_, ?_, hB1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  on_goal 13 => rw [el]; s5f; exact hS
  all_goals simp (config := { decide := true }) only [← h24, ← h26, Tactic.rf, MachineState.getMem_setMem_eq,
    MachineState.getMem_setMem_ne, ne_eq, BitVec.add_right_inj, not_false_eq_true]
  · exact h88
  · exact h28
  · exact h30
  · exact v1
  · omega
  · exact v3
  · exact hv
  · exact hP
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, hsh4, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  · rw [h18]
  · rw [sh48, h25, h18, Nat.add_zero]
  · exact hc8
  · exact hd0
  · exact h25

end Rv64mc.Proof.WalkT
