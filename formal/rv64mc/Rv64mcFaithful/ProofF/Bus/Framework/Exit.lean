/-
  Rv64mcFaithful.ProofF.Bus.Framework.Exit

  **`verify_bus_balance`'s closure 2: after the third `dot`** (wave B2), labels 108 to 135: `bytecode_share` read,
  the three values stored in the result's block (the third plus `bytecode_share`), the header, the saves restored,
  and `FrameworkPost` on return.

  ## Main results

  * `exitT`
-/

import Rv64mcFaithful.ProofF.Bus.Framework.Basic

namespace Rv64mc.ProofF.Bus.Framework

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending Rv64mc.ProofF.Shared.Contracts
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance.Closure2 (Link tmpl)

/-- **Six stores from `Q`** read back as three `E`s. -/
theorem six_elems {M : MachineState} {Q : Word} (_hQ : Q.toNat + 48 < 2 ^ 64) (x0 x1 y0 y1 z0 z1 : Word) :
    EAtH ((((((M.setMem Q x0).setMem (Q + 8#64) x1).setMem (Q + 16#64) y0).setMem (Q + 24#64) y1).setMem
      (Q + 32#64) z0).setMem (Q + 40#64) z1) Q (x0, x1) ∧
    EAtH ((((((M.setMem Q x0).setMem (Q + 8#64) x1).setMem (Q + 16#64) y0).setMem (Q + 24#64) y1).setMem
      (Q + 32#64) z0).setMem (Q + 40#64) z1) (Q + 16#64) (y0, y1) ∧
    EAtH ((((((M.setMem Q x0).setMem (Q + 8#64) x1).setMem (Q + 16#64) y0).setMem (Q + 24#64) y1).setMem
      (Q + 32#64) z0).setMem (Q + 40#64) z1) (Q + 32#64) (z0, z1) := by
  unfold EAtH
  simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp (disch := (apply Tactic.ne_of_toNat; wnum)) only [MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_ne]

set_option maxHeartbeats 480000 in -- one executor run: the stores, the header and the epilogue to the return
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 108 to 135**: the third value plus `bytecode_share`, the three stored, the header, and
`FrameworkPost` on return. -/
theorem exitT {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {ws mem : List E} {bw bm : List Hole} {mi bi bs pc mc bcnt : E} {Qw : Word} {q : Nat}
    (F : Fx env p i L need Q ret top rest regs m live τ ws mem bw bm mi bi bs pc mc bcnt Qw q) {a b c : E}
    (h1 : Model.dotRust (ws.take 3) (arr1 pc) = some a) (h2 : Model.dotRust (ws.take 5) (arr2 mem mi mc) = some b)
    (h3 : Model.dotRust (ws.take 3) (arr3 bi bcnt) = some c) (R : Reg → Word) (M : MachineState)
    (hR : R .x2 = top + 18446744073709551344#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x11 ∧
      R .x10 = (Model.limbs c).1 ∧ R .x11 = (Model.limbs c).2 ∧ R .x18 = 3#64 ∧ R .x20 = (Model.limbs b).1 ∧
      R .x21 = (Model.limbs a).1 ∧
      R .x22 = (Model.limbs b).2 ∧ R .x23 = (Model.limbs a).2 ∧ R .x24 = Qw ∧ R .x27 = regs .x27)
    (hS : St env live q top ret regs m M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 216, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨⟨g, hA⟩, hFr, hSv, hSt, hW, hcd⟩ := hS
  have hp := F.hp
  have hL := F.hL
  have hk := F.hk
  have hpre_2 := F.x2
  have hq := F.hq
  have hqt := F.qt
  have hqb := F.qb
  have hq8 := F.q8
  obtain ⟨-, hpre_6, hpre_7, hpre_8, hpre_9, hpre_10, hpre_11, hpre_12, -, -, -, -, -, ⟨hBr, hBe⟩, -, -, -⟩ :=
    F.pre
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hW.winFacts
  obtain ⟨nD, -, hnD⟩ := F.hDot
  have hlim : env.stackLimit.toNat + 272 ≤ top.toNat := by have := F.stk; omega
  have hx2 : top.toNat ≤ (regs .x10).toNat := by rw [← hpre_2]; exact hpre_6
  have hx2' : top.toNat ≤ (regs .x11).toNat := by rw [← hpre_2]; exact hpre_9
  have hsp : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [hpre_2]; omega
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hal48 : alignSize 48 = 48 := rfl
  -- `bytecode_share`, read as at entry
  have hc4 : M.getMem (regs .x11 + 32#64) = cap regs m 4 := hFr _ fun hw => by
    have e : (regs .x11 + 32#64).toNat = (regs .x11).toNat + 32 := toNat_add_lt (by omega)
    rcases hw with ⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h, -⟩
    · rw [e, hpre_2] at h; omega
    · exact h
    · rw [e] at h; omega
    · rw [e] at h; omega
  have hBk := Selectors.readAt_notW (m := m) hA.1 (fun b hb => List.mem_cons_of_mem _ hb) hsp hBr
  have hB8 := hBr.1
  generalize cap regs m 4 = BS at hc4 hBk hB8 hBe hBr
  simp only [GenF.Layouts.E.byteSize] at hBk hBr
  have hBb : BS.toNat + 16 < 2 ^ 64 := by
    rcases hBr.2 with h | ⟨b, hb, h1, h2⟩
    · omega
    · have hk := hA.1.2.2.1.block b (List.mem_cons_of_mem _ hb)
      rw [hA.1.1, hA.1.2.1] at hk
      simp only [Hole.stop] at hk
      omega
  have hb0 : M.getMem BS = (Model.limbs bs).1 := by
    rw [hFr _ (hBk _ (le_refl _) (by omega))]; simpa [GenF.Layouts.E.c0] using hBe.1
  have hb1 : M.getMem (BS + 8#64) = (Model.limbs bs).2 := by
    have e : (BS + 8#64).toNat = BS.toNat + 8 := toNat_add_lt (by omega)
    rw [hFr _ (hBk _ (by omega) (by omega))]; exact hBe.2
  have hBw : ∀ o : Nat, o ≤ 8 → inWindow (BS + BitVec.ofNat 64 o) 8 = true := fun o ho => by
    rw [inWindow_iff, toNat_add_lt (by omega)]
    rcases hBr.2 with h | ⟨b, hb, h1, h2⟩
    · rw [hpre_2] at h; right; constructor <;> omega
    · have hk := hA.1.2.2.1.block b (List.mem_cons_of_mem _ hb)
      rw [hA.1.1, hA.1.2.1] at hk
      simp only [Hole.stop] at hk
      left; constructor <;> omega
  rv_introT hR
  rv_symTH hp with [hL]
  · rw [hc4]; simpa using hBw 0 (by omega)
  · rw [hc4]; exact hBw 8 (by omega)
  all_goals simp only [hc4, hb0, hb1]
  all_goals
    generalize hM' : (((((M.setMem Qw (Model.limbs a).1).setMem (Qw + 8#64) (Model.limbs a).2).setMem (Qw + 16#64)
      (Model.limbs b).1).setMem (Qw + 24#64) (Model.limbs b).2).setMem (Qw + 32#64)
      ((Model.limbs bs).1 ^^^ (Model.limbs c).1)).setMem (Qw + 40#64) ((Model.limbs bs).2 ^^^ (Model.limbs c).2) = M'
  all_goals
    generalize hMf : ((M'.setMem (regs .x10) 3#64).setMem (regs .x10 + 8#64) Qw).setMem (regs .x10 + 16#64) 3#64 = Mf
  all_goals
    have hQ : Qw.toNat + 48 < 2 ^ 64 := by omega
  all_goals
    have hM'k : ∀ y : Word, ¬ (q ≤ y.toNat ∧ y.toNat < q + 48) → M'.getMem y = M.getMem y := fun y hy => by
      rw [← hM']
      simp (disch := (apply Tactic.ne_of_toNat; wnum)) only [MachineState.getMem_setMem_ne]
  all_goals
    have hMfk : ∀ y : Word, ¬ ((regs .x10).toNat ≤ y.toNat ∧ y.toNat < (regs .x10).toNat + 24) →
        Mf.getMem y = M'.getMem y := fun y hy => by rw [← hMf]; exact vecHdr_keep (M := M') (by omega) hy
  all_goals
    have hMs : ∀ y : Word, top.toNat - 96 ≤ y.toNat → y.toNat < top.toNat →
        Mf.getMem y = (mem0 m top ret regs).getMem y := fun y h1 h2 => by
      rw [hMfk y (by omega), hM'k y (by omega), hSv y h1 h2]
  all_goals
    have hlim96 : 96 ≤ top.toNat := by omega
  -- the saves restored
  · rw [Tactic.rf_get_x1]
    exact (mem0_read hlim96).1
  · obtain ⟨-, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26⟩ := mem0_read (m := m) (ret := ret)
      (regs := regs) hlim96
    exact ⟨rfl, by rw [Tactic.rf_get_x8, r8], by rw [Tactic.rf_get_x9, r9], by rw [Tactic.rf_get_x18, r18],
      by rw [Tactic.rf_get_x19, r19], by rw [Tactic.rf_get_x20, r20], by rw [Tactic.rf_get_x21, r21],
      by rw [Tactic.rf_get_x22, r22], by rw [Tactic.rf_get_x23, r23], by rw [Tactic.rf_get_x24, r24],
      by rw [Tactic.rf_get_x25, r25], by rw [Tactic.rf_get_x26, r26], by rw [Tactic.rf_get_x27]⟩
  -- the frame
  · intro y hy
    rw [hMfk y fun h => hy (HeapW.out h)]
    by_cases hyq : q ≤ y.toNat ∧ y.toNat < q + 48
    · exact absurd (HeapW.free (by omega) (by omega) fun b hb hm => by
        have := disj_head hA.1.2.2.1 hb
        simp only [Disj, Hole.stop, Hole.Mem] at this hm; omega) hy
    · rw [hM'k y hyq]
      exact hFr y fun h => hy (by
        rcases h with h | h | h | h
        · exact Or.inl h
        · exact h.elim
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h)))
  -- the post
  · have hA1 : AllocAt env.alloc M' g (⟨q, alignSize 48⟩ :: live) :=
      allocAt_keep' (W := fun y => q ≤ y.toNat ∧ y.toNat < q + 48) hA (fun y hy => hM'k y hy)
        fun y (hy : q ≤ y.toNat ∧ y.toNat < q + 48) => ⟨by omega, fun g0 hg0 hm =>
          (hole_free hA.1 hg0 hm).2.2 _ (List.mem_cons_self ..)
          ⟨show q ≤ y.toNat by omega, by simp only [Hole.stop]; omega⟩⟩
    refine ⟨g, ⟨q, alignSize 48⟩ :: live,
      allocAt_keep (W := fun y => (regs .x10).toNat ≤ y.toNat ∧ y.toNat < (regs .x10).toNat + 24) hA1
        (fun y hy => hMfk y hy)
        fun a (ha : (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24) => ⟨by omega, by omega⟩,
      F.rel, [a, b, c + bs], framework_eq h1 h2 h3, [⟨q, alignSize 48⟩], rfl, by simpa using F.fresh, ?_, ?_⟩
    · obtain ⟨e0, e1, e2⟩ := six_elems (M := M) hQ (Model.limbs a).1 (Model.limbs a).2 (Model.limbs b).1
        (Model.limbs b).2 ((Model.limbs bs).1 ^^^ (Model.limbs c).1) ((Model.limbs bs).2 ^^^ (Model.limbs c).2)
      rw [hM'] at e0 e1 e2
      rw [← hMf]
      refine vecAt_vecHdr (es := [a, b, c + bs].map Model.limbs) (by omega) (by simp) (by simp; omega)
        (.inr ⟨by simp, _, rfl, hq.symm, by simp⟩) (.inr (.inl (by simp; omega))) fun k hk => ?_
      simp only [List.length_map, List.length_cons, List.length_nil] at hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · simpa using e0
      · simpa using e1
      · simp only [List.getElem_map, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [← Model.eAdd_eq]
        simp only [Model.eAdd, BitVec.xor_comm]
        simpa using e2
    · rw [← hMf]
      show MachineState.getMem _ (regs .x10 + 0#64) = _
      simp only [BitVec.add_zero]
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_lt (by omega)]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_lt (by omega)]; omega)),
        MachineState.getMem_setMem_eq]


end Rv64mc.ProofF.Bus.Framework

/-- info: 'Rv64mc.ProofF.Bus.Framework.exitT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.Framework.exitT
