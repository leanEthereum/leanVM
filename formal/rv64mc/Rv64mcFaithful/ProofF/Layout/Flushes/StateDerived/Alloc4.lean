/-
  Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Alloc4

  **`state_derived`'s fourth allocation and first `col`** (labels 76 to 100, pc 152 to 201): the pull's constant's
  term buffer (40 bytes) allocated (`base_alloc`; its `Err` a stop, `alloc_err`), its term `[0, 8, 0, 1, 0]` stored,
  then `col(0, 0)` into `sp` (`col_call`) and `at202`.

  ## Main results

  * `st5`, `st5_get`, `at152`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Col1

namespace Rv64mc.ProofF.Layout.StateDerived

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout (InBlocks addN)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr)
open Rv64mc.GenF.Verifier.Layout.Flushes.StateDerived (Link tmpl)

variable {V : Ent} {L : Link} {needC needG : Nat} {f : Flushes} {npc nfp : Form} {ebs nbs fbs : List Hole}

/-- **Five stores from `q`**, one word each. -/
abbrev st5 (M : MachineState) (q v0 v1 v2 v3 v4 : Word) : MachineState :=
  ((((M.setMem q v0).setMem (q + 8#64) v1).setMem (q + 16#64) v2).setMem (q + 24#64) v3).setMem (q + 32#64) v4

set_option hygiene false in
/-- Two words apart by their numbers (with `f8` to `f32` in scope). -/
local macro "nev5" : tactic => `(tactic| (
  apply Tactic.ne_of_toNat; (try simp only [f8, f16, f24, f32]); omega))

/-- **What five stores from `q` read and keep.** -/
theorem st5_get {M : MachineState} {q v0 v1 v2 v3 v4 : Word} (hq : q.toNat + 40 < 2 ^ 64) :
    (st5 M q v0 v1 v2 v3 v4).getMem q = v0 ∧ (st5 M q v0 v1 v2 v3 v4).getMem (q + 8#64) = v1 ∧
      (st5 M q v0 v1 v2 v3 v4).getMem (q + 16#64) = v2 ∧ (st5 M q v0 v1 v2 v3 v4).getMem (q + 24#64) = v3 ∧
      (st5 M q v0 v1 v2 v3 v4).getMem (q + 32#64) = v4 ∧
      ∀ y : Word, (y.toNat < q.toNat ∨ q.toNat + 40 ≤ y.toNat) → (st5 M q v0 v1 v2 v3 v4).getMem y = M.getMem y := by
  have e : ∀ k, k < 40 → (q + BitVec.ofNat 64 k).toNat = q.toNat + k := fun k hk => toNat_add_ofNat (by omega)
  have f8 := e 8 (by omega)
  have f16 := e 16 (by omega)
  have f24 := e 24 (by omega)
  have f32 := e 32 (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, fun y hy => ?_⟩ <;>
    simp (disch := nev5) only [st5, MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **After the third allocation** (label 76): the fourth, its term stored, `col(0, 0)`, then `at202`. -/
theorem at152 (hO : Ok V L needC needG f npc nfp ebs nbs fbs) {D : Nat} {B : List Hole} {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hB : Base V D B r M g lv) {q1 q3 : Word} {q1b q2b : Hole}
    (hBp : B.Perm (V.own ++ [q1b, q2b, ⟨q3.toNat, 72⟩]))
    (hD : D + 40 + colP + colP + pushP f.push.length + pushP f.pull.length ≤
      stateDerivedP f.push.length f.pull.length)
    (h8 : r .x8 = V.R0 .x10) (h9 : r .x9 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64) (h18 : r .x18 = q3)
    (h20 : r .x20 = q1) (h21 : r .x21 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
    (he1 : FormsV M 3#64 q1 3#64 [constantRust 1, npc, nfp] (q1b :: ([q2b] ++ nbs ++ fbs))) :
    At V 152 r M := by
  have hp := hO.hp
  have hL := hO.hL
  have hw := hO.win
  have hf := hO.fr
  have hi := hO.img
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hw
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = V.env.alloc.heap := by rw [hO.hA, hi.1]; rfl
  have ha := hO.haff.site hO.hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hAS := AllocAtS.intro hB.heap.1
  have hH := hO.hhalt
  have hsp16 : V.sp.toNat % 16 = 0 := by have := hO.al; omega
  have hwin : WindowsH V.env V.sp M := (hw.callee (by omega)).after hB.code
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hlv : ∀ b ∈ V.live, b ∈ lv := hB.live_sub fun b hb => hBp.symm.subset (List.mem_append_left _ hb)
  have winA : inWindow (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) 8 = true :=
    inWindow_iff.2 (.inr ⟨by rw [eA, hi.1]; omega, by rw [eA, hi.1]; omega⟩)
  have e0 : (V.sp + 24#64).toNat = V.sp.toNat + 24 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 32#64).toNat = (V.sp + 24#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 40#64).toNat = (V.sp + 24#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have a40 : alignSize 40 = 40 := by decide
  have hR := And.intro hB.hsp (And.intro h8 (And.intro h9 (And.intro h18 (And.intro h20 h21))))
  unfold At
  rv_introT hR
  rv_symTH hp stop [201] with [hL] using [ha, hH]
  all_goals try with_reducible first | exact hB.static | exact hwin
  all_goals try
    (intro fr st r' m' h10 hacc
     exact alloc_err hO hB (s := 40) (by omega) (AffErr.of_eq hret1_16 e8 (by assumption)) fr st r' m' h10 hacc)
  all_goals try exact (hw.callee (top' := V.sp) (by omega)).after (hret1_17.trans hB.code)
  all_goals
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    simp only [show (40#64 : Word).toNat = 40 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hN
    have hq := hN.ptr (V.sp + 24#64) rfl
    have hD := hN.done (V.sp + 40#64) e16
    subst hq
    have hlo := hD.lo
    have hhi := hD.hi
    have hal8 := hD.al8
    rw [a40] at hhi
    have hq8 : (m1.getMem (V.sp + 24#64) + 8#64).toNat = (m1.getMem (V.sp + 24#64)).toNat + 8 :=
      toNat_add_ofNat (by omega)
    have hq16 : (m1.getMem (V.sp + 24#64) + 16#64).toNat = (m1.getMem (V.sp + 24#64)).toNat + 16 :=
      toNat_add_ofNat (by omega)
    have hq24 : (m1.getMem (V.sp + 24#64) + 24#64).toNat = (m1.getMem (V.sp + 24#64)).toNat + 24 :=
      toNat_add_ofNat (by omega)
    have hq32 : (m1.getMem (V.sp + 24#64) + 32#64).toNat = (m1.getMem (V.sp + 24#64)).toNat + 32 :=
      toNat_add_ofNat (by omega)
  all_goals try first
    | exact inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
    | omega
    | exact hw.noCodeAt_of_code (by simp only [MachineState.code_setMem, hret1_17, hB.code]) winA (by decide)
    | exact hw.noCodeAt_of_code (by simp only [MachineState.code_setMem, hret1_17, hB.code])
        (inWindow_iff.2 (.inl ⟨by omega, by omega⟩)) (by decide)
  -- the block and its term
  generalize hQ : m1.getMem (V.sp + 24#64) = Q at *
  have hQ40 : Q.toNat + 40 < 2 ^ 64 := by omega
  obtain ⟨t0, t8, t16, t24, t32, kq⟩ := st5_get (M := m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
    (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) + m1.getMem (V.sp + 40#64))) (q := Q) (v0 := 0#64) (v1 := 8#64)
    (v2 := 0#64) (v3 := 1#64) (v4 := 0#64) hQ40
  obtain ⟨hB1, kl⟩ := base_alloc hO hB hlv (S := V.sp + 24#64) e0 e16 eA hN hret1_14 hret1_15
    (M3 := st5 (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
      (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) + m1.getMem (V.sp + 40#64))) Q 0#64 8#64 0#64 1#64 0#64)
    (fun a ha => kq a (by
      by_contra hc'
      exact ha (.inl (by simp only [Hole.Mem, Hole.stop, a40]; omega))))
    (by simp only [st5, MachineState.code_setMem]; exact hret1_17) (r' := Tactic.rf (r1 Reg.x0) L.s4.hi V.sp
      (r1 Reg.x3) (r1 Reg.x4) (r1 Reg.x5) (r1 Reg.x6) (r1 Reg.x7) (V.R0 Reg.x10) (8#64) V.sp (0#64) (0#64)
      (r1 Reg.x13) (r1 Reg.x14) (r1 Reg.x15) (r1 Reg.x16) (r1 Reg.x17) q3 Q q1 (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
      (1#64) (r Reg.x23) (r Reg.x24) (r Reg.x25) (r Reg.x26) (r Reg.x27) (r1 Reg.x28) (r1 Reg.x29) (r1 Reg.x30)
      (r1 Reg.x31)) rfl hB.ks
  rw [a40] at hB1
  have hq4 : (⟨Q.toNat, 40⟩ : Hole) ∈ ⟨Q.toNat, 40⟩ :: lv := List.mem_cons_self ..
  have hlv1 : ∀ b ∈ V.live, b ∈ (⟨Q.toNat, 40⟩ : Hole) :: lv := fun b hb => List.mem_cons_of_mem _ (hlv b hb)
  refine col_call hO (D := D + 40) (B := B ++ [⟨Q.toNat, 40⟩]) (P := stateDerivedP f.push.length f.pull.length)
    (by omega) hO.hstop hB1 hlv1 (by body_at) (by exact callee_site hL.col hL.s4 (Tactic.rf_get_x1 ..))
    (o := 0) (by omega) (by omega) (by exact (BitVec.add_zero _).symm) fun r' M' g' lv' bc hB' hF habi hK => ?_
  obtain ⟨-, a8, -, a18, a19, a20, -, a22, -⟩ := habi
  have kq' : ∀ k, k < 40 → M'.getMem (Q + BitVec.ofNat 64 k) = (st5 (m1.setMem (L.d_ALLOCATOR.hi +
      L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) + m1.getMem (V.sp + 40#64))) Q 0#64 8#64
      0#64 1#64 0#64).getMem (Q + BitVec.ofNat 64 k) := fun k hk =>
    hK.2 _ hq4 _ (by rw [toNat_add_ofNat (by omega)]; simp only [Hole.Mem, Hole.stop]; omega)
  have k0 := kq' 0 (by omega)
  rw [BitVec.add_zero] at k0
  obtain ⟨-, -, -, -, -, hKn, -, -, hKf⟩ := hO.pre
  have hRl : ∀ b ∈ [q1b, q2b, (⟨q3.toNat, 72⟩ : Hole)], b ∈ lv := fun b hb =>
    hB.heap.memB (hBp.symm.subset (List.mem_append_right _ hb))
  refine at202 hO hB' (R := q1b :: q2b :: ⟨q3.toNat, 72⟩ :: ⟨Q.toNat, 40⟩ :: bc)
    (((hBp.append_right _).append_right _).trans (List.Perm.of_eq (by simp))) (by omega) rfl
    a8 a18 a19 a20 a22 (k0.trans t0) ((kq' 8 (by omega)).trans t8) ((kq' 16 (by omega)).trans t16)
    ((kq' 24 (by omega)).trans t24) ((kq' 32 (by omega)).trans t32) hF
    ((he1.keepB fun y ⟨b, hb, hm⟩ => kl b ?_ y hm).keepB fun y ⟨b, hb, hm⟩ => hK.2 b (List.mem_cons_of_mem _ ?_) y hm)
  all_goals
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
    rcases hb with h | (h | h) | h
    · exact hRl b (by simp [h])
    · exact hRl b (by simp [h])
    · exact hlv b (hKn b h).1
    · exact hlv b (hKf b h).1

end Rv64mc.ProofF.Layout.StateDerived
