/-
  Rv64mcFaithful.ProofF.Whir.NovelEval.P3

  **P3** (labels 176 to 252): the cursors spilled to `0xd0`, `0xf8`, `b = basis[t]` loaded, its classes spilled, the
  sums `z_0`, `z_1` spilled, `z_2`'s four terms, `b` reversed (`reverse_net`).

  ## Main results

  * `p3_proof`
-/

import Rv64mcFaithful.ProofF.Whir.NovelEval.Slots
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks

namespace Rv64mc.ProofF.Whir.NovelEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir Rv64mc.ProofF.Heap Rv64mc.Spec.Field

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.NovelEval.Link} {n need : Nat}

set_option rv_sym.heap true in
theorem p3_proof : P3Goal env p i L n need := by
  intro X Q ret top rest k t bB bD ⟨hXe, F, hE, hS⟩ k3 r M hN
  obtain ⟨hLF, hPS, ht, h7, h26, h8, h9, h23, h27, h29, hHp⟩ := hN
  obtain ⟨hFr, -, -, hMk, -, -, hB⟩ := id hLF
  have hcode := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h2 := hFr.1
  have hp := F.hp
  have hL := F.hL
  have hx2 := hE.x2
  have hwin : WindowsH X.env top X.m := hE.win
  have hwin2 : WindowsH X.env (X.regs .x2) X.m := by rw [hx2]; exact hwin
  have htop : 0x1c0 ≤ (X.regs .x2).toNat := hx2 ▸ top_ge F
  have hroom := F.room
  have hal := F.al
  rw [← hXe, ← hx2] at hroom
  rw [← hx2] at hal
  have hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat := by omega
  have hwf := hwin2.winFacts
  unfold WinFacts at hwf
  -- the basis in the heap
  have hpk := pow_le_capK k
  obtain ⟨g, lv, hA, hsub, -⟩ := hHp.own
  obtain ⟨hb1, hb2, hb3⟩ := kbuf_heap hB.2.2 hA (fun b hb => hsub b (List.mem_append_left _ hb))
    (by have := Nat.one_le_two_pow (n := k); omega)
  have tb : (M.getMem (X.at_ 0x130) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * t)).toNat =
      (M.getMem (X.at_ 0x130)).toNat + 8 * t := by rw [kb8, add_toNat (by omega)]
  have hbv : M.getMem (M.getMem (X.at_ 0x130) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * t)) = bOf X k t := by
    rw [hB.2.2.2.2.2 t (by simp only [basW, List.length_map, basK_length]; exact ht) ht, bOf,
      List.getD_eq_getElem]
  have hrd : ∀ v1 v2 : Word, ((M.setMem (X.sp + 208#64) v1).setMem (X.sp + 248#64) v2).getMem
      (M.getMem (X.at_ 304) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * t)) = bOf X k t := fun v1 v2 => by
    have e1 := fr_toNat (X := X) (o := 208) htop (by omega)
    have e2 := fr_toNat (X := X) (o := 248) htop (by omega)
    have hl := X.env.layout
    rw [MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; rw [tb, e2] at this; omega),
      MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; rw [tb, e1] at this; omega), hbv]
  obtain ⟨-, -, -, m90, m98, -, -, -, mf0, -, -⟩ := hMk
  clear hFr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, p80, p88, p100, p108, p110⟩ := id hPS
  simp only [Ctx.at_] at m90 m98 mf0 p80 p88 p100 p108 p110
  have hst := Stash.mk (And.intro hLF (And.intro hPS hHp))
  clear hLF hPS hHp hB hA hsub
  unfold AtV at k3 ⊢
  have hR := And.intro h2 (And.intro h7 (And.intro h26 (And.intro h8 (And.intro h9 (And.intro h23
    (And.intro h27 h29))))))
  rv_introT hR
  rv_symTH hp stop [358] with [hL]
  iterate 6 fr_side htop hwin2 hcode
  · rw [tb]; omega
  simp only [hrd]
  rv_symTH hp stop [506] with [hL]
  all_goals try fr_side htop hwin2 hcode
  simp only [m90, m98, mf0, p80, p88, p100, p108, p110]
  obtain ⟨hLF, hPS, hHp⟩ := hst.out
  refine k3 _ _ ⟨lf_tw hE hsl hLF hHp (fun b hb => List.mem_append_left _ hb) ?hf
    (by simp only [MachineState.code_setMem]) rfl, ps_tw hsl hPS hHp (fun b hb => List.mem_append_right _ hb) ?hf, ht,
    ?d0, ?f8, hp_tw hsl hHp ?hf, ?x1, ?x6,
    ?x9, ?x18, ?x19, ?x20, ?x21, ?x22, ?x30, ?x31, ?b0, ?b8, ?c0, ?c8, ?d8, ?e0⟩
  case hf => tw_frame
  case d0 => simp only [Ctx.at_]; rv_mem; rfl
  case f8 => simp only [Ctx.at_]; rv_mem; rfl
  case x1 => rw [Tactic.rf_get_x1]
  case x6 => rw [Tactic.rf_get_x6, ← reverse_net]; rfl
  case x9 => rw [Tactic.rf_get_x9]
  case x18 => rw [Tactic.rf_get_x18]; simp only [tm, cls, classMask_0, classMask_2, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMod]
  case x19 => rw [Tactic.rf_get_x19]; simp only [tm, cls, classMask_1, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod]
  case x20 => rw [Tactic.rf_get_x20]
  case x21 => rw [Tactic.rf_get_x21]; simp only [tm, cls, classMask_0, classMask_2, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMod]
  case x22 => rw [Tactic.rf_get_x22]; simp only [tm, cls, classMask_3, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod]
  case x30 => rw [Tactic.rf_get_x30]
  case x31 => rw [Tactic.rf_get_x31]
  case b0 => simp only [Ctx.at_]; rv_mem; simp only [cls, classMask_3]
  case b8 => simp only [Ctx.at_]; rv_mem; simp only [cls, classMask_2]
  case c0 => simp only [Ctx.at_]; rv_mem; simp only [cls, classMask_1]
  case c8 => simp only [Ctx.at_]; rv_mem; simp only [cls, classMask_0]
  case d8 =>
    simp only [Ctx.at_]; rv_mem
    simp only [zp, tm, cls, classMask_0, classMask_1, classMask_2, classMask_3, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceMod]
    ac_rfl
  case e0 =>
    simp only [Ctx.at_]; rv_mem
    simp only [zp, tm, cls, classMask_0, classMask_1, classMask_2, classMask_3, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceMod]
    ac_rfl

end Rv64mc.ProofF.Whir.NovelEval

/-- info: 'Rv64mc.ProofF.Whir.NovelEval.p3_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.NovelEval.p3_proof
