/-
  Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Col1

  **`state_derived`'s second `col`** (labels 101 to 105, pc 202 to 211): `col(1, 0)` into `sp + 0x18`
  (`col_call`), then `at212`; the first column, the constant's term and the push's elements kept (`KpO`).

  ## Main results

  * `Base.regs`, `at202`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Seg212

namespace Rv64mc.ProofF.Layout.StateDerived

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout (InBlocks addN)
open Rv64mc.GenF.Verifier.Layout.Flushes.StateDerived (Link tmpl)

variable {V : Ent} {L : Link} {needC needG : Nat} {f : Flushes} {npc nfp : Form} {ebs nbs fbs : List Hole}

/-- **A cut's registers swapped** for others with the same `sp` and callee-saved registers. -/
theorem Base.regs {D : Nat} {B : List Hole} {r r' : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (h : Base V D B r M g lv) (h2 : r' .x2 = V.sp) (hks : KS V r') : Base V D B r' M g lv :=
  ⟨h2, h.saved, hks, h.heap, h.frame, h.static, h.code⟩

/-- **A form in a frame slot below a call's `Out`** over blocks in use, kept by the call (`KpO`). -/
theorem kpO_form {M M' : MachineState} {lv : List Hole} {o o0 : Nat} (hK : KpO V lv o 24 M M')
    (ho : o0 + 24 ≤ o) (h70 : o ≤ 0x70) {x : Form} {bs : List Hole} (hF : FormAtH M (sl V.sp o0) x bs)
    (hbs : ∀ b ∈ bs, b ∈ lv) : FormAtH M' (sl V.sp o0) x bs :=
  Layout.formAtH_congr hF (fun k hk => by rw [addN]; exact hK.1 _ (by omega) (.inl (by omega)))
    fun y ⟨b, hb, hm⟩ => hK.2 b (hbs b hb) y hm

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **After the first `col`** (label 101): `col(1, 0)` into `sp + 0x18`, then `at212`. -/
theorem at202 (hO : Ok V L needC needG f npc nfp ebs nbs fbs) {D : Nat} {B R : List Hole} {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hB : Base V D B r M g lv) (hBp : B.Perm (V.own ++ R))
    (hD : D + colP + pushP f.push.length + pushP f.pull.length ≤ stateDerivedP f.push.length f.pull.length)
    {q1 q3 q4 : Word} {q1b q2b : Hole} {c0 : List Hole}
    (hR : R = q1b :: q2b :: ⟨q3.toNat, 72⟩ :: ⟨q4.toNat, 40⟩ :: c0)
    (h8 : r .x8 = V.R0 .x10) (h18 : r .x18 = q3) (h19 : r .x19 = q4) (h20 : r .x20 = q1) (h22 : r .x22 = 1#64)
    (t0 : M.getMem q4 = 0#64) (t8 : M.getMem (q4 + 8#64) = 8#64) (t16 : M.getMem (q4 + 16#64) = 0#64)
    (t24 : M.getMem (q4 + 24#64) = 1#64) (t32 : M.getMem (q4 + 32#64) = 0#64)
    (hk0 : FormAtH M (sl V.sp 0) (colRust 0 0) c0)
    (he1 : FormsV M 3#64 q1 3#64 [constantRust 1, npc, nfp] (q1b :: ([q2b] ++ nbs ++ fbs))) :
    At V 202 r M := by
  have hp := hO.hp
  have hL := hO.hL
  have hRB : ∀ b ∈ R, b ∈ B := fun b hb => hBp.symm.subset (List.mem_append_right _ hb)
  have hRl : ∀ b ∈ R, b ∈ lv := fun b hb => hB.heap.memB (hRB b hb)
  have hlv : ∀ b ∈ V.live, b ∈ lv := hB.live_sub fun b hb => hBp.symm.subset (List.mem_append_left _ hb)
  have hR' := And.intro hB.hsp (And.intro h8 (And.intro h18 (And.intro h19 (And.intro h20 h22))))
  unfold At
  rv_introT hR'
  rv_symTH hp stop [211] with [hL]
  refine col_call hO (D := D) (B := B) (g := g) (P := stateDerivedP f.push.length f.pull.length) (by omega)
    hO.hstop (by exact hB.regs rfl hB.ks) hlv (by body_at) (by exact callee_site hL.col hL.s5 (Tactic.rf_get_x1 ..))
    (o := 0x18) (by omega) (by omega) (by rfl) fun r' M' g' lv' bc hB' hF habi hK => ?_
  obtain ⟨-, a8, -, a18, a19, a20, -, a22, -⟩ := habi
  have kq : ∀ k, k < 40 → M'.getMem (q4 + BitVec.ofNat 64 k) = M.getMem (q4 + BitVec.ofNat 64 k) := fun k hk => by
    have hq : (⟨q4.toNat, 40⟩ : Hole) ∈ lv := hRl _ (by rw [hR]; simp)
    have hb := blk_heap hO hB.heap.1 hq
    simp only at hb
    exact hK.2 _ hq _ (by rw [toNat_add_ofNat (by omega)]; simp only [Hole.Mem, Hole.stop]; omega)
  have k0 := kq 0 (by omega)
  rw [BitVec.add_zero] at k0
  obtain ⟨-, -, -, -, -, hKn, -, -, hKf⟩ := hO.pre
  refine at212 hO hB' (R := q1b :: q2b :: ⟨q3.toNat, 72⟩ :: ⟨q4.toNat, 40⟩ :: (c0 ++ bc))
    ((hBp.append_right bc).trans (List.Perm.of_eq (by rw [hR]; simp))) hD
    (hB'.live_sub fun b hb => List.mem_append_left _ (hBp.symm.subset (List.mem_append_left _ hb))) rfl
    a8 a18 a19 a20 a22 (k0.trans t0) ((kq 8 (by omega)).trans t8) ((kq 16 (by omega)).trans t16)
    ((kq 24 (by omega)).trans t24) ((kq 32 (by omega)).trans t32)
    (kpO_form hK (by omega) (by omega) hk0 fun b hb => hRl b (by rw [hR]; simp [hb])) hF
    (he1.keepB fun y ⟨b, hb, hm⟩ => hK.2 b ?_ y hm)
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
  rcases hb with h | (h | h) | h
  · exact hRl b (by rw [hR, h]; simp)
  · exact hRl b (by rw [hR, h]; simp)
  · exact hlv b (hKn b h).1
  · exact hlv b (hKf b h).1

end Rv64mc.ProofF.Layout.StateDerived
