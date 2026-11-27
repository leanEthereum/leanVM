/-
  Rv64mc.Proof.WalkT.S5L

  The cuts of `walk`'s column claims' loop (template labels 321 to 382), its head (labels 326 to 337: the rows done,
  else row `k`'s values read, to the reserve, the next row or the inner loop's setup) and its step to the next row
  (labels 321 to 325: `k` incremented, the claims' length stored, back to the head or, after the sixth row, on to
  label 382, `I382`).

  ## Main definitions

  * `I382`, `N321`, `RowI`

  ## Main results

  * `RowsS.word`, `hd`, `nx`
-/

import Rv64mc.Proof.WalkT.S5A

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The column claims done** (label 382, pc 764): the stack pointer, the result in `s0`, the public input in `s6`,
    the rows' pointer and count at `sp + 0x30`, `0x28`; `St5` with the claims' capacity, pointer and length at
    `sp + 0x3c8`, `0x3d0`, `0x3d8`, the length in `s2`, the pointer in `s9`. -/
def I382 (Ms : MachineState) (c0 q0 rq rn : Word) : Inv := fun env ret top regs m R M =>
  R .x2 = sp top ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
    M.getMem (top + 18446744073709550392#64) = rn ∧ M.getMem (top + 18446744073709550400#64) = rq ∧
    ∃ c q l, St5 env ret top regs m Ms c0 q0 M c q l ∧ R .x18 = l ∧ R .x25 = q ∧
      M.getMem (top + 18446744073709551320#64) = c ∧ M.getMem (top + 18446744073709551328#64) = q ∧
      M.getMem (top + 18446744073709551336#64) = l

/-- **Row `k` done** (label 321, pc 642): as `OInv` at `k` with `k` below the rows' count, but the claims' length
    only in `s2` (its frame word is stored next). -/
def N321 (Ms : MachineState) (c0 q0 rq rn : Word) (k : Nat) : Inv := fun env ret top regs m R M =>
  R .x2 = sp top ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧ R .x19 = BitVec.ofNat 64 k ∧
    R .x27 = rq + BitVec.ofNat 64 (48 * k) ∧ k < 6 ∧ k < rn.toNat ∧
    M.getMem (top + 18446744073709550488#64) = rq + BitVec.ofNat 64 (48 * rn.toNat) ∧
    M.getMem (top + 18446744073709550392#64) = rn ∧ M.getMem (top + 18446744073709550400#64) = rq ∧
    ∃ c q l, St5 env ret top regs m Ms c0 q0 M c q l ∧ R .x18 = l ∧ R .x25 = q ∧
      M.getMem (top + 18446744073709551320#64) = c ∧ M.getMem (top + 18446744073709551328#64) = q ∧
      M.getMem (top + 18446744073709550496#64) = q

set_option hygiene false in
/-- One frame store of `St5.frame`, its side goals closed. -/
local macro "s5f" : tactic => `(tactic| refine St5.frame ?_ hC hH hlim (by tn) (by tn)
  (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  (by unfold W5; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **Row `k` started** (labels 338 and 372, pcs 676 and 744): as `OInv` at `k` with `k` below the rows' count, the
    row's values' count (nonzero) in `s8` and pointer in `s10`, read at the first state, and `P` of the claims'
    capacity, length and the values' count. -/
def RowI (Ms : MachineState) (c0 q0 rq rn : Word) (k : Nat) (P : Word → Word → Word → Prop) : Inv :=
  fun env ret top regs m R M =>
  R .x2 = sp top ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧ R .x19 = BitVec.ofNat 64 k ∧
    R .x27 = rq + BitVec.ofNat 64 (48 * k) ∧ k < 6 ∧ k < rn.toNat ∧
    M.getMem (top + 18446744073709550488#64) = rq + BitVec.ofNat 64 (48 * rn.toNat) ∧
    M.getMem (top + 18446744073709550392#64) = rn ∧ M.getMem (top + 18446744073709550400#64) = rq ∧
    R .x24 = Ms.getMem (rq + BitVec.ofNat 64 (48 * k + 40)) ∧
    R .x26 = Ms.getMem (rq + BitVec.ofNat 64 (48 * k + 32)) ∧
    0 < (R .x24).toNat ∧
    ∃ c q l, St5 env ret top regs m Ms c0 q0 M c q l ∧ R .x18 = l ∧ R .x25 = q ∧
      M.getMem (top + 18446744073709551320#64) = c ∧ M.getMem (top + 18446744073709551328#64) = q ∧
      M.getMem (top + 18446744073709551336#64) = l ∧ M.getMem (top + 18446744073709550496#64) = q ∧ P c l (R .x24)

/-- **Row `k`'s word at offset `o`**, as a number in the heap below `NEXT Ms`, read at a state `Rl` to `Ms` as at
    `Ms`. -/
theorem RowsS.word {env : Env} {top : Word} {Ms X : MachineState} {c0 q0 rq rn : Word}
    (h : RowsS env Ms c0 q0 rq rn) (hr : Rl env top Ms X q0.toNat (q0.toNat + 48 * c0.toNat)) {k o : Nat}
    (hk : k < rn.toNat) (ho : o + 8 ≤ 48) :
    (rq + BitVec.ofNat 64 (48 * k + o)).toNat = rq.toNat + 48 * k + o ∧ 0x10000000 ≤ rq.toNat ∧
      rq.toNat + 48 * rn.toNat ≤ (env.next Ms).toNat ∧ rq.toNat % 8 = 0 ∧
      X.getMem (rq + BitVec.ofNat 64 (48 * k + o)) = Ms.getMem (rq + BitVec.ofNat 64 (48 * k + o)) := by
  have hnl := (env.next Ms).isLt
  rcases h.2 with h0 | ⟨h1, h2, h3, h4⟩
  · omega
  have e : (rq + BitVec.ofNat 64 (48 * k + o)).toNat = rq.toNat + (48 * k + o) := toNat_add_ofNat (by omega)
  refine ⟨by omega, h1, h3, h4, hr.2.1 _ (by omega) ?_⟩
  rcases h2 with h2 | h2
  · rw [h2]; omega
  · omega

/-- **The loop head** (label 326): the rows done to label 382; else row `k`'s values read, to the reserve (label
    372) when the claims' spare capacity is short, to the next row (label 321) when it has no values, or on to label
    338. -/
theorem hd (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) {Ms : MachineState}
    {c0 q0 rq rn : Word} (hRS : RowsS env Ms c0 q0 rq rn) {k : Nat}
    (gX : Goes env p i Q ret top rest regs m 764 (I382 Ms c0 q0 rq rn))
    (gN : Goes env p i Q ret top rest regs m 642 (N321 Ms c0 q0 rq rn k))
    (gR : Goes env p i Q ret top rest regs m 744 (RowI Ms c0 q0 rq rn k fun _ _ _ => True))
    (gP : Goes env p i Q ret top rest regs m 676
      (RowI Ms c0 q0 rq rn k fun c l v => l.toNat + v.toNat ≤ c.toNat)) :
    ∀ R M, OInv Ms c0 q0 rq rn k env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 652, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, h8, h22, h19, h27, hk6, hkn, h88, h28, h30, c, q, l, hS, h18, h25, hc8, hd0, hd8, h90⟩
  have htl := top.isLt
  have hlay := env.layout
  have htop := hW.top_le
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hW' : Windows env (top + 18446744073709550352#64) M :=
    (hW.after hS.base.1.2.1 hS.base.1.1.1).callee (by tn)
  have hsh : (BitVec.ofNat 64 k <<< 3).toNat = 8 * k := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have kr : ¬ R .x27 = M.getMem (top + 18446744073709550488#64) → k < rn.toNat := fun h =>
    Nat.lt_of_le_of_ne hkn fun e => h (by rw [h27, h88, e])
  have e40 : R .x27 + 40#64 = rq + BitVec.ofNat 64 (48 * k + 40) := by
    rw [h27, BitVec.add_assoc, BitVec.ofNat_add]
  have e32 : R .x27 + 32#64 = rq + BitVec.ofNat 64 (48 * k + 32) := by
    rw [h27, BitVec.add_assoc, BitVec.ofNat_add]
  have hend := hW.heapEnd_le
  have hna : 0xa0000000 + 8 ≤ env.stackLimit.toNat := by have := hW.nextAddr_ge; have := hlay.2.2.2; omega
  have hnMs := hS.rel.1
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hS.base.1.1.2.1
  have hlc := hS.cl.2.1
  have hwk : ∀ o, o + 8 ≤ 48 → k < rn.toNat → _ := fun o ho hk => RowsS.word (k := k) (o := o) hRS hS.rel hk ho
  have hX := PLift.up hS
  clear hS
  rv_introT hR'
  rv_symT hp stop [764, 642, 744, 676] with [hlim]
  all_goals try (
    have hkr : k < rn.toNat := by first | exact kr hc | exact kr hc_1
    obtain ⟨w1, w2, w3, w4, -⟩ := hwk 40 (by omega) hkr
    obtain ⟨v1, -, -, -, -⟩ := hwk 32 (by omega) hkr
    first
      | (rw [e40, inWindow_iff]; omega)
      | (rw [e40]; omega)
      | (rw [e32, inWindow_iff]; omega)
      | (rw [e32]; omega)
      | (rw [h19, BitVec.toNat_add, BitVec.toNat_add, hsh, BitVec.toNat_ofNat]; omega))
  on_goal 2 => (rw [h19, inWindow_iff, BitVec.toNat_add, BitVec.toNat_add, hsh, BitVec.toNat_ofNat]; omega)
  · exact gX _ _ ⟨rfl, h8, h22, h28, h30, c, q, l, hX.down, h18, h25, hc8, hd0, hd8⟩
  all_goals
    have hkr : k < rn.toNat := kr hc_1
    obtain ⟨-, -, -, -, k40⟩ := hwk 40 (by omega) hkr
    obtain ⟨-, -, -, -, k32⟩ := hwk 32 (by omega) hkr
  · refine gR _ _ ⟨?_, ?_, ?_, ?_, ?_, hk6, hkr, h88, h28, h30, ?_, ?_, ?_, c, q, l, hX.down, ?_, ?_, hc8, hd0, hd8,
      h90, trivial⟩
    all_goals simp only [Tactic.rf]
    exacts [h8, h22, h19, h27, by rw [e40]; exact k40, by rw [e32]; exact k32,
      Nat.lt_of_le_of_lt (Nat.zero_le _) (BitVec.lt_def.1 hc), h18, h25]
  · refine gN _ _ ⟨?_, ?_, ?_, ?_, ?_, hk6, hkr, h88, h28, h30, c, q, l, hX.down, ?_, ?_, hc8, hd0, h90⟩
    all_goals simp only [Tactic.rf]
    exacts [h8, h22, h19, h27, h18, h25]
  · refine gP _ _ ⟨?_, ?_, ?_, ?_, ?_, hk6, hkr, h88, h28, h30, ?_, ?_, ?_, c, q, l, hX.down, ?_, ?_, hc8, hd0, hd8,
      h90, ?_⟩
    all_goals simp only [Tactic.rf]
    on_goal 10 =>
      have := BitVec.le_def.1 hc_2
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [hc8, h18]; exact hlc)), hc8, h18] at this
      omega
    exacts [h8, h22, h19, h27, by rw [e40]; exact k40, by rw [e32]; exact k32,
      Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq h), h18, h25]

/-- **The next row** (labels 321 to 325): from `N321` at `k` to the loop head at `k + 1`, or after the sixth row to
    label 382. -/
theorem nx (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) {Ms : MachineState}
    {c0 q0 rq rn : Word}
    (hH : H5 env top regs m Ms c0 q0) {k : Nat}
    (gL : ∀ R M, OInv Ms c0 q0 rq rn (k + 1) env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 652, ret, top⟩ :: rest, R, M⟩)
    (gX : Goes env p i Q ret top rest regs m 764 (I382 Ms c0 q0 rq rn)) :
    Goes env p i Q ret top rest regs m 642 (N321 Ms c0 q0 rq rn k) := by
  intro R M ⟨hR, h8, h22, h19, h27, hk6, hkn, h88, h28, h30, c, q, l, hS, h18, h25, hc8, hd0, h90⟩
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
  rv_symT hp stop [652, 764] with [hlim]
  · have hS := hX.down
    refine gX _ _ ⟨rfl, h8, h22, ?_, ?_, c, q, l, ?_, h18, h25, ?_, ?_, ?_⟩
    on_goal 3 => s5f; exact hS
    all_goals simp (config := { decide := true }) only [MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_ne, ne_eq, BitVec.add_right_inj, not_false_eq_true]
    exacts [h28, h30, hc8, hd0, h18]
  · have hS := hX.down
    have hk5 : k + 1 < 6 := by
      refine Nat.lt_of_le_of_ne hk6 fun h => hc ?_
      obtain rfl : k = 5 := by omega
      rw [h19]; rfl
    refine gL _ _ ⟨rfl, h8, h22, ?_, ?_, hk5, hkn, ?_, ?_, ?_, c, q, l, ?_, h18, h25, ?_, ?_, ?_, ?_⟩
    on_goal 6 => s5f; exact hS
    all_goals simp (config := { decide := true }) only [Tactic.rf, MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_ne, ne_eq, BitVec.add_right_inj, not_false_eq_true]
    · rw [h19]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [h27, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    exacts [h88, h28, h30, hc8, hd0, h18, h90]

end Rv64mc.Proof.WalkT
