/-
  Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Seg212

  **`state_derived` after its second `col`** (labels 106 to 122, pc 212 to 246): the two columns and the `Flushes`'
  push header read, `[constant(1), col(0, 0), col(1, 0)]`'s headers stored into the pull's new buffer; then `at123`,
  with the `Flushes` read from the entry's memory (`hdr_keep`, `live_keep`) and `Base` as `PB`.

  ## Main results

  * `hdr_keep`, `live_keep`, `hdr_nat`, `forms3`
  * `at212`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Front
import Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Push123

namespace Rv64mc.ProofF.Layout.StateDerived

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout (InBlocks ArrH addN)
open Rv64mc.GenF.Verifier.Layout.Flushes.StateDerived (Link tmpl)

variable {V : Ent} {L : Link} {needC needG : Nat} {f : Flushes} {npc nfp : Form} {ebs nbs fbs : List Hole}

section Keep

variable {D : Nat} {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}

/-- **A word of the header is as at entry** at a cut before the pushes. -/
theorem hdr_keep (hO : Ok V L needC needG f npc nfp ebs nbs fbs) (hB : Base V D B r M g lv) {k : Nat}
    (hk : k < 48) : M.getMem (V.R0 .x10 + BitVec.ofNat 64 k) = V.m0.getMem (V.R0 .x10 + BitVec.ofNat 64 k) := by
  have hI := hO.toImg
  have ha48 := hI.a48
  have e : (V.R0 .x10 + BitVec.ofNat 64 k).toNat = (V.R0 .x10).toNat + k := toNat_add_ofNat (by omega)
  refine hB.frame _ fun h => ?_
  have hh := hI.hdr
  simp only [GenF.Layouts.Flushes.byteSize] at hh
  rcases hh.2 with ⟨h1, -⟩ | ⟨c, hc, -, h1, h3⟩
  · exact hO.not_stepW_above (by rw [e]; omega) h
  · obtain ⟨g0, hA0, -, -⟩ := hO.hheap
    exact hO.not_stepW_live hA0 hc (by simp only [Hole.Mem, Hole.stop] at h3 ⊢; omega) h

/-- **A word of a block of the entry is as at entry** at a cut before the pushes. -/
theorem live_keep (hO : Ok V L needC needG f npc nfp ebs nbs fbs) (hB : Base V D B r M g lv) {b : Hole}
    (hb : b ∈ V.live) {y : Word} (hm : b.Mem y.toNat) : M.getMem y = V.m0.getMem y := by
  obtain ⟨g0, hA0, -, -⟩ := hO.hheap
  exact hB.frame _ (hO.not_stepW_live hA0 hb hm)

/-- **A header word as `memNat` of the entry's memory.** -/
theorem hdr_nat (hO : Ok V L needC needG f npc nfp ebs nbs fbs) (hB : Base V D B r M g lv) {k : Nat}
    (hk : k < 48) : memNat V.m0 ((V.R0 .x10).toNat + k) = (M.getMem (V.R0 .x10 + BitVec.ofNat 64 k)).toNat := by
  have ha48 := hO.toImg.a48
  have e : (V.R0 .x10 + BitVec.ofNat 64 k).toNat = (V.R0 .x10).toNat + k := toNat_add_ofNat (by omega)
  rw [hdr_keep hO hB hk, ← e]
  unfold memNat
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

end Keep

/-- **A `Vec<Form>` of three `Form`s** in a buffer of 72 bytes at `q`, owning its block and the forms' blocks. -/
theorem forms3 {M : MachineState} {q : Word} {x0 x1 x2 : Form} {e0 e1 e2 : List Hole} (hq : q.toNat + 72 < 2 ^ 64)
    (h0 : FormAtH M q x0 e0) (h1 : FormAtH M (q + 24#64) x1 e1) (h2 : FormAtH M (q + 48#64) x2 e2) :
    FormsV M 3#64 q 3#64 [x0, x1, x2] (⟨q.toNat, 72⟩ :: (e0 ++ e1 ++ e2)) := by
  refine ⟨3, [⟨q.toNat, 72⟩], [e0, e1, e2], rfl, rfl, by simp, by decide, by omega,
    .inr ⟨by decide, _, rfl, rfl, show 72 = alignSize (24 * 3) by decide⟩, ?_, by simp⟩
  have a0 : ArrH 24 FormAtH M q [x0] [e0] := ArrH.nil.snoc (by simpa using h0)
  have a1 : ArrH 24 FormAtH M q [x0, x1] [e0, e1] := a0.snoc (by simpa using h1)
  exact a1.snoc (by simpa using h2)

/-- **A cut's blocks up to order.** -/
theorem Base.perm {D : Nat} {B B' : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (h : Base V D B r M g lv) (hB : B.Perm B') : Base V D B' r M g lv :=
  ⟨h.hsp, h.saved, h.ks, ⟨h.heap.1, h.heap.2.1.trans (hB.append_right _),
    fun b hb => h.heap.2.2.1 b (hB.symm.subset hb), h.heap.2.2.2⟩, h.frame, h.static, h.code⟩

/-- **Nine stores from `q`**, one word each. -/
abbrev st9 (M : MachineState) (q v0 v1 v2 v3 v4 v5 v6 v7 v8 : Word) : MachineState :=
  ((((((((M.setMem q v0).setMem (q + 8#64) v1).setMem (q + 16#64) v2).setMem (q + 24#64) v3).setMem (q + 32#64)
    v4).setMem (q + 40#64) v5).setMem (q + 48#64) v6).setMem (q + 56#64) v7).setMem (q + 64#64) v8

set_option hygiene false in
/-- Two words apart by their numbers (with `f8` to `f64` in scope). -/
local macro "nev9" : tactic => `(tactic| (
  apply Tactic.ne_of_toNat; (try simp only [f8, f16, f24, f32, f40, f48, f56, f64]); omega))

/-- **What nine stores from `q` read and keep.** -/
theorem st9_get {M : MachineState} {q v0 v1 v2 v3 v4 v5 v6 v7 v8 : Word} (hq : q.toNat + 72 < 2 ^ 64) :
    (st9 M q v0 v1 v2 v3 v4 v5 v6 v7 v8).getMem q = v0 ∧
      (st9 M q v0 v1 v2 v3 v4 v5 v6 v7 v8).getMem (q + 8#64) = v1 ∧
      (st9 M q v0 v1 v2 v3 v4 v5 v6 v7 v8).getMem (q + 16#64) = v2 ∧
      (st9 M q v0 v1 v2 v3 v4 v5 v6 v7 v8).getMem (q + 24#64) = v3 ∧
      (st9 M q v0 v1 v2 v3 v4 v5 v6 v7 v8).getMem (q + 32#64) = v4 ∧
      (st9 M q v0 v1 v2 v3 v4 v5 v6 v7 v8).getMem (q + 40#64) = v5 ∧
      (st9 M q v0 v1 v2 v3 v4 v5 v6 v7 v8).getMem (q + 48#64) = v6 ∧
      (st9 M q v0 v1 v2 v3 v4 v5 v6 v7 v8).getMem (q + 56#64) = v7 ∧
      (st9 M q v0 v1 v2 v3 v4 v5 v6 v7 v8).getMem (q + 64#64) = v8 ∧
      ∀ y : Word, (y.toNat < q.toNat ∨ q.toNat + 72 ≤ y.toNat) →
        (st9 M q v0 v1 v2 v3 v4 v5 v6 v7 v8).getMem y = M.getMem y := by
  have e : ∀ k, k < 72 → (q + BitVec.ofNat 64 k).toNat = q.toNat + k := fun k hk => toNat_add_ofNat (by omega)
  have f8 := e 8 (by omega)
  have f16 := e 16 (by omega)
  have f24 := e 24 (by omega)
  have f32 := e 32 (by omega)
  have f40 := e 40 (by omega)
  have f48 := e 48 (by omega)
  have f56 := e 56 (by omega)
  have f64 := e 64 (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun y hy => ?_⟩ <;>
    simp (disch := nev9) only [st9, MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option maxHeartbeats 1000000 in -- one executor run with nine stores, then the `Flushes` at the cut
set_option rv_sym.heap true in
/-- **After the second `col`** (label 106): the pull's elements' headers stored, then `at123`. -/
theorem at212 (hO : Ok V L needC needG f npc nfp ebs nbs fbs) {D : Nat} {B R : List Hole} {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hB : Base V D B r M g lv) (hBp : B.Perm (V.own ++ R))
    (hD : D + pushP f.push.length + pushP f.pull.length ≤ stateDerivedP f.push.length f.pull.length)
    (hlv : ∀ b ∈ V.live, b ∈ lv) {q1 q3 q4 : Word} {q1b q2b : Hole} {c0 c1 : List Hole}
    (hR : R = q1b :: q2b :: ⟨q3.toNat, 72⟩ :: ⟨q4.toNat, 40⟩ :: (c0 ++ c1))
    (h8 : r .x8 = V.R0 .x10) (h18 : r .x18 = q3) (h19 : r .x19 = q4) (h20 : r .x20 = q1) (h22 : r .x22 = 1#64)
    (t0 : M.getMem q4 = 0#64) (t8 : M.getMem (q4 + 8#64) = 8#64) (t16 : M.getMem (q4 + 16#64) = 0#64)
    (t24 : M.getMem (q4 + 24#64) = 1#64) (t32 : M.getMem (q4 + 32#64) = 0#64)
    (hk0 : FormAtH M (sl V.sp 0) (colRust 0 0) c0) (hk1 : FormAtH M (sl V.sp 0x18) (colRust 1 0) c1)
    (he1 : FormsV M 3#64 q1 3#64 [constantRust 1, npc, nfp] (q1b :: ([q2b] ++ nbs ++ fbs))) :
    At V 212 r M := by
  have hp := hO.hp
  have hL := hO.hL
  have hI := hO.toImg
  have hw := hO.win
  have hf := hO.fr
  have ha48 := hI.a48
  have hH := hB.heap
  have ha8 : (V.R0 .x10).toNat % 8 = 0 := hI.hdr.1
  have hq3B : (⟨q3.toNat, 72⟩ : Hole) ∈ B := hBp.symm.subset (List.mem_append_right _ (by rw [hR]; simp))
  have hb3 := blk_heap hO hH.1 (hH.memB hq3B)
  simp only at hb3
  -- the windows
  have wsp : ∀ o, o < 0x30 → o % 8 = 0 → inWindow (V.sp + BitVec.ofNat 64 o) 8 = true ∧
      (V.sp + BitVec.ofNat 64 o).toNat % 8 = 0 := fun o h1 h2 => ⟨sl_win hO (by omega), sl_al hO (by omega) h2⟩
  have w0 := wsp 0 (by omega) rfl
  simp only [BitVec.add_zero] at w0
  have w8 := wsp 8 (by omega) rfl
  have w16 := wsp 16 (by omega) rfl
  have w24 := wsp 24 (by omega) rfl
  have w32 := wsp 32 (by omega) rfl
  have w40 := wsp 40 (by omega) rfl
  have wh0 := hdr_win hO (k := 0) (by omega)
  simp only [BitVec.add_zero] at wh0
  have wh16 := hdr_win hO (k := 16) (by omega)
  have ah16 : (V.R0 .x10 + 16#64).toNat % 8 = 0 := by
    rw [toNat_add_ofNat (a := V.R0 .x10) (k := 16) (by omega)]; omega
  have eq3 : ∀ k, k < 72 → (q3 + BitVec.ofNat 64 k).toNat = q3.toNat + k := fun k hk => toNat_add_ofNat (by omega)
  have wq : ∀ k, k < 72 → k % 8 = 0 → inWindow (q3 + BitVec.ofNat 64 k) 8 = true ∧
      (q3 + BitVec.ofNat 64 k).toNat % 8 = 0 := fun k h1 h2 => by
    have e := eq3 k h1
    exact ⟨hw.heapObj (by rw [e]; omega) (by rw [e, hO.hae]; simp only [AllocEnv.image]; omega), by rw [e]; omega⟩
  have q0 := wq 0 (by omega) rfl
  simp only [BitVec.add_zero] at q0
  have f8 := eq3 8 (by omega)
  have f16 := eq3 16 (by omega)
  have f24 := eq3 24 (by omega)
  have f32 := eq3 32 (by omega)
  have f40 := eq3 40 (by omega)
  have f48 := eq3 48 (by omega)
  have f56 := eq3 56 (by omega)
  have f64 := eq3 64 (by omega)
  have q8 := wq 8 (by omega) rfl
  have q16 := wq 16 (by omega) rfl
  have q24 := wq 24 (by omega) rfl
  have q32 := wq 32 (by omega) rfl
  have q40 := wq 40 (by omega) rfl
  have q48 := wq 48 (by omega) rfl
  have q56 := wq 56 (by omega) rfl
  have q64 := wq 64 (by omega) rfl
  have nc : ∀ {m : MachineState} {a : Word}, m.code = V.m0.code → inWindow a 8 = true → noCodeAt m a 8 = true :=
    fun hc ha => hw.noCodeAt_of_code hc ha (by decide)
  have hR' := And.intro hB.hsp (And.intro h8 (And.intro h18 (And.intro h19 (And.intro h20 h22))))
  unfold At
  rv_introT hR'
  rv_symTH hp stop [246] with [hL]
  all_goals try with_reducible first
    | exact w0.1 | exact w0.2 | exact w8.1 | exact w8.2 | exact w16.1 | exact w16.2 | exact w24.1 | exact w24.2
    | exact w32.1 | exact w32.2 | exact w40.1 | exact w40.2 | exact wh0 | exact ha8 | exact wh16 | exact ah16
    | exact q0.1 | exact q0.2 | exact q8.1 | exact q8.2 | exact q16.1 | exact q16.2 | exact q24.1 | exact q24.2
    | exact q32.1 | exact q32.2 | exact q40.1 | exact q40.2 | exact q48.1 | exact q48.2 | exact q56.1 | exact q56.2
    | exact q64.1 | exact q64.2
  all_goals try with_reducible exact nc hB.code q0.1
  all_goals try with_reducible exact nc (by simp only [MachineState.code_setMem, hB.code]) q8.1
  all_goals try with_reducible exact nc (by simp only [MachineState.code_setMem, hB.code]) q16.1
  all_goals try with_reducible exact nc (by simp only [MachineState.code_setMem, hB.code]) q24.1
  all_goals try with_reducible exact nc (by simp only [MachineState.code_setMem, hB.code]) q32.1
  all_goals try with_reducible exact nc (by simp only [MachineState.code_setMem, hB.code]) q40.1
  all_goals try with_reducible exact nc (by simp only [MachineState.code_setMem, hB.code]) q48.1
  all_goals try with_reducible exact nc (by simp only [MachineState.code_setMem, hB.code]) q56.1
  all_goals try with_reducible exact nc (by simp only [MachineState.code_setMem, hB.code]) q64.1
  obtain ⟨M1, hM1⟩ : ∃ M1, M1 = ((((((((M.setMem q3 1#64).setMem (q3 + 8#64) q4).setMem (q3 + 16#64) 1#64).setMem
      (q3 + 24#64) (M.getMem V.sp)).setMem (q3 + 32#64) (M.getMem (V.sp + 8#64))).setMem (q3 + 40#64)
      (M.getMem (V.sp + 16#64))).setMem (q3 + 48#64) (M.getMem (V.sp + 24#64))).setMem (q3 + 56#64)
      (M.getMem (V.sp + 32#64))).setMem (q3 + 64#64) (M.getMem (V.sp + 40#64)) := ⟨_, rfl⟩
  rw [← hM1]
  have hM9 : M1 = st9 M q3 1#64 q4 1#64 (M.getMem V.sp) (M.getMem (V.sp + 8#64)) (M.getMem (V.sp + 16#64))
      (M.getMem (V.sp + 24#64)) (M.getMem (V.sp + 32#64)) (M.getMem (V.sp + 40#64)) := hM1
  obtain ⟨r0, r8, r16, r24, r32, r40, r48, r56, r64, kM⟩ := st9_get (M := M) (q := q3) (v0 := 1#64) (v1 := q4)
    (v2 := 1#64) (v3 := M.getMem V.sp) (v4 := M.getMem (V.sp + 8#64)) (v5 := M.getMem (V.sp + 16#64))
    (v6 := M.getMem (V.sp + 24#64)) (v7 := M.getMem (V.sp + 32#64)) (v8 := M.getMem (V.sp + 40#64)) (by omega)
  rw [← hM9] at r0 r8 r16 r24 r32 r40 r48 r56 r64 kM
  obtain ⟨hown, -, ⟨-, ⟨bs, ⟨bp, bq, hpush0, hpull0, rfl⟩, hbsp⟩, hKe⟩, -, -, hKn, -, -, hKf⟩ := hO.pre
  -- the cut's blocks
  have hndB : (V.own ++ R).Nodup := hBp.nodup_iff.1 hH.nodup.of_append_left
  have hRB : ∀ b ∈ R, b ∈ B := fun b hb => hBp.symm.subset (List.mem_append_right _ hb)
  have hRo : ∀ b ∈ R, b ∉ V.own := fun b hb ho => List.disjoint_of_nodup_append hndB ho hb
  have hRl : ∀ b ∈ R, b ∉ V.live := fun b hb hl => by
    rcases hH.2.2.1 b (hRB b hb) with h | ⟨h, -⟩
    · exact hRo b hb h
    · exact h hl
  have hRn : (q1b :: q2b :: (⟨q3.toNat, 72⟩ : Hole) :: (⟨q4.toNat, 40⟩ : Hole) :: (c0 ++ c1)).Nodup :=
    by rw [← hR]; exact hndB.of_append_right
  obtain ⟨n1, hRn2⟩ := List.nodup_cons.1 hRn
  obtain ⟨n2, hRn3⟩ := List.nodup_cons.1 hRn2
  obtain ⟨n3, -⟩ := List.nodup_cons.1 hRn3
  have hq3R : (⟨q3.toNat, 72⟩ : Hole) ∈ R := by rw [hR]; simp
  have hq4R : (⟨q4.toNat, 40⟩ : Hole) ∈ R := by rw [hR]; simp
  have hb4 := blk_heap hO hH.1 (hH.memB (hRB _ hq4R))
  simp only at hb4
  -- the words the stores keep
  have kB : ∀ b ∈ lv, b ≠ ⟨q3.toNat, 72⟩ → ∀ y : Word, b.Mem y.toNat → M1.getMem y = M.getMem y :=
    fun b hb hne y hm => kM y (by
      have hd := Layout.live_disj hH.1 hb (hH.memB hq3B) hne
      unfold Disj at hd
      simp only [Hole.Mem, Hole.stop] at hd hm
      omega)
  have hcode1 : M1.code = M.code := by rw [hM1]; simp only [MachineState.code_setMem]
  have hB1 : Base V D B r M1 g lv :=
    hB.store hO hlv (fun a ha => kM a (by
      by_contra hc
      exact ha (.inl ⟨_, hq3B, hRl _ hq3R, by simp only [Hole.Mem, Hole.stop]; omega⟩))) hcode1 hB.hsp hB.ks
  -- the `Flushes` at the cut
  have hown' := hI.own_sub
  have hbl : ∀ b ∈ bp ++ bq, b ∈ V.live := fun b hb => by
    rcases List.mem_append.1 (hbsp.subset hb) with h | h
    · rw [← hown] at h; exact hown' b h
    · exact (hKe b h).1
  have hpush1 : FormVecsAtH M1 (V.R0 .x10 + BitVec.ofNat 64 0) f.push bp :=
    Multilinear.ExtendClaims.formVecs_move hpush0
      (fun o ho _ => by simp only [addN]; exact hdr_keep hO hB1 (k := 0 + o) (by omega))
      (fun y ⟨b, hb, hm⟩ => live_keep hO hB1 (hbl b (List.mem_append_left _ hb)) hm)
  have hpull1 : FormVecsAtH M1 (V.R0 .x10 + BitVec.ofNat 64 24) f.pull bq :=
    Multilinear.ExtendClaims.formVecs_move hpull0
      (fun o ho _ => by simp only [addN]; exact hdr_keep hO hB1 (k := 24 + o) (by omega))
      (fun y ⟨b, hb, hm⟩ => live_keep hO hB1 (hbl b (List.mem_append_right _ hb)) hm)
  obtain ⟨cap1, ptr1, P1, E1, hc1, hp1, hl1, -, hcap1, -, hb1, -, -, rfl⟩ := id hpush1
  obtain ⟨cap2, ptr2, P2, E2, hc2, hp2, -, -, hcap2, -, hb2, -, -, rfl⟩ := id hpull1
  have hc1' : M1.getMem (V.R0 .x10 + BitVec.ofNat 64 0) = BitVec.ofNat 64 cap1 := by rw [← hc1, addN]; rfl
  have hp1' : M1.getMem (V.R0 .x10 + BitVec.ofNat 64 (0 + 8)) = ptr1 := by rw [← hp1, addN]
  have hc2' : M1.getMem (V.R0 .x10 + BitVec.ofNat 64 24) = BitVec.ofNat 64 cap2 := by rw [← hc2, addN]; rfl
  have hp2' : M1.getMem (V.R0 .x10 + BitVec.ofNat 64 (24 + 8)) = ptr2 := by rw [← hp2, addN]
  have hp1'' : M1.getMem (V.R0 .x10 + BitVec.ofNat 64 8) = ptr1 := hp1'
  have hp2'' : M1.getMem (V.R0 .x10 + BitVec.ofNat 64 32) = ptr2 := hp2'
  have e00 : V.R0 .x10 + BitVec.ofNat 64 0 = V.R0 .x10 := BitVec.add_zero _
  have h16 : M.getMem (V.R0 .x10) = BitVec.ofNat 64 cap1 := by
    rw [← e00, hdr_keep hO hB (by omega), ← hdr_keep hO hB1 (by omega), hc1']
  have h9 : M.getMem (V.R0 .x10 + 16#64) = BitVec.ofNat 64 f.push.length := by
    rw [hdr_keep hO hB (k := 16) (by omega), ← hdr_keep hO hB1 (k := 16) (by omega), ← hl1, addN]; rfl
  have hownP : V.own = P1 ++ P2 := by
    rw [hown]
    show oldBlocks (memNat V.m0 ((V.R0 .x10).toNat + 0)) (memNat V.m0 ((V.R0 .x10).toNat + 8)) 24 ++
      oldBlocks (memNat V.m0 ((V.R0 .x10).toNat + 24)) (memNat V.m0 ((V.R0 .x10).toNat + 32)) 24 = _
    rw [hdr_nat hO hB1 (by omega), hdr_nat hO hB1 (by omega), hdr_nat hO hB1 (by omega),
      hdr_nat hO hB1 (by omega), hc1', hp1'', hc2', hp2'', BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hcap1, Nat.mod_eq_of_lt hcap2, ← BufH.eq_oldBlocks (by decide) hb1,
      ← BufH.eq_oldBlocks (by decide) hb2]
  have hE : (E1.flatten ++ E2.flatten).Perm ebs := by
    have h := hbsp
    rw [← hown, hownP, List.perm_iff_count] at h
    rw [List.perm_iff_count]
    intro x
    have := h x
    simp only [List.count_append] at this ⊢
    omega
  -- the blocks the pushes keep
  have hK : ∀ b, (b ∈ R ∨ b ∈ nbs ∨ b ∈ fbs ∨ b ∈ ebs) → b ∈ lv ∧ b ∉ P1 ∧ b ∉ P2 ∧
      ((V.R0 .x10).toNat + 48 ≤ b.addr ∨ b.stop ≤ (V.R0 .x10).toNat) := by
    have hP : ∀ b, b ∉ V.own → b ∉ P1 ∧ b ∉ P2 := fun b hb => by
      rw [hownP] at hb; exact ⟨fun h => hb (List.mem_append_left _ h), fun h => hb (List.mem_append_right _ h)⟩
    rintro b (hb | hb | hb | hb)
    · exact ⟨hH.memB (hRB b hb), (hP b (hRo b hb)).1, (hP b (hRo b hb)).2, apartB hI hH (hRB b hb)⟩
    · obtain ⟨k1, k2, k3⟩ := hKn b hb; exact ⟨hlv b k1, (hP b k2).1, (hP b k2).2, k3⟩
    · obtain ⟨k1, k2, k3⟩ := hKf b hb; exact ⟨hlv b k1, (hP b k2).1, (hP b k2).2, k3⟩
    · obtain ⟨k1, k2, k3⟩ := hKe b hb; exact ⟨hlv b k1, (hP b k2).1, (hP b k2).2, k3⟩
  have hK1 : ∀ b ∈ E1.flatten ++ q1b :: ([q2b] ++ nbs ++ fbs), b ∈ lv ∧ b ∉ P1 ∧ b ∉ P2 ∧
      ((V.R0 .x10).toNat + 48 ≤ b.addr ∨ b.stop ≤ (V.R0 .x10).toNat) := fun b hb => by
    apply hK
    rcases List.mem_append.1 hb with h | h
    · exact .inr (.inr (.inr (hE.subset (List.mem_append_left _ h))))
    · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
      rcases h with h | (h | h) | h
      · exact .inl (by rw [hR, h]; simp)
      · exact .inl (by rw [hR, h]; simp)
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
  have hK2 : ∀ b ∈ E2.flatten ++ (⟨q3.toNat, 72⟩ : Hole) :: ([⟨q4.toNat, 40⟩] ++ c0 ++ c1), b ∈ lv ∧ b ∉ P1 ∧
      b ∉ P2 ∧ ((V.R0 .x10).toNat + 48 ≤ b.addr ∨ b.stop ≤ (V.R0 .x10).toNat) := fun b hb => by
    apply hK
    rcases List.mem_append.1 hb with h | h
    · exact .inr (.inr (.inr (hE.subset (List.mem_append_right _ h))))
    · refine .inl ?_
      rw [hR]
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | (h | h) | h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr (.inl h))))
      · exact .inr (.inr (.inr (.inr (.inr h))))
  -- the forms
  have he1' : FormsV M1 3#64 q1 3#64 [constantRust 1, npc, nfp] (q1b :: ([q2b] ++ nbs ++ fbs)) :=
    he1.keepB fun y ⟨b, hb, hm⟩ => by
      refine kB b (hK1 b (List.mem_append_right _ hb)).1 (fun e => ?_) y hm
      subst e
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
      rcases hb with h | (h | h) | h
      · exact n1 (by rw [h]; simp)
      · exact n2 (by rw [h]; simp)
      · exact hRl _ hq3R (hKn _ h).1
      · exact hRl _ hq3R (hKf _ h).1
  have kq4 : ∀ k, k < 40 → M1.getMem (q4 + BitVec.ofNat 64 k) = M.getMem (q4 + BitVec.ofNat 64 k) := fun k hk =>
    kB _ (hH.memB (hRB _ hq4R)) (fun e => n3 (by rw [e]; simp)) _ (by
      rw [toNat_add_ofNat (by omega)]; simp only [Hole.Mem, Hole.stop]; omega)
  have ht : TermAtH M1 q4 ([], 1) [] := by
    refine cstTerm (w := 8#64) ?_ (by rw [kq4 8 (by omega), t8]) (by rw [kq4 16 (by omega), t16]) ?_ ?_
    · have := kq4 0 (by omega); rw [BitVec.add_zero] at this; rw [this, t0]
    · rw [kq4 24 (by omega), t24]; rfl
    · rw [kq4 32 (by omega), t32]; rfl
  have hcst : FormAtH M1 q3 (constantRust 1) [⟨q4.toNat, 40⟩] :=
    cstForm ht (by omega) r0 r8 r16
  have hk0' : FormAtH M V.sp (colRust 0 0) c0 := by rw [show sl V.sp 0 = V.sp from BitVec.add_zero _] at hk0; exact hk0
  have hk1' : FormAtH M (V.sp + 24#64) (colRust 1 0) c1 := hk1
  have kc : ∀ c ⊆ c0 ++ c1, ∀ y, InBlocks c y → M1.getMem y = M.getMem y := fun c hc y ⟨b, hb, hm⟩ => by
    have hbR : b ∈ R := by rw [hR]; simp only [List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inr
      (List.mem_append.1 (hc hb)))))
    refine kB b (hH.memB (hRB b hbR)) (fun e => n3 ?_) y hm
    subst e
    exact List.mem_cons_of_mem _ (hc hb)
  have hcol0 : FormAtH M1 (q3 + 24#64) (colRust 0 0) c0 :=
    formAtH_move hk0' r24 (by simp only [addN]; exact r32) (by simp only [addN]; exact r40)
      (kc c0 (List.subset_append_left _ _))
  have hcol1 : FormAtH M1 (q3 + 48#64) (colRust 1 0) c1 :=
    formAtH_move hk1' r48 (by simp only [addN]; exact r56) (by simp only [addN]; exact r64)
      (kc c1 (List.subset_append_right _ _))
  have he2 := forms3 (q := q3) (Nat.lt_of_le_of_lt hb3.2.1 (by decide)) hcst hcol0 hcol1
  have hperm : (P1 ++ E1.flatten ++ q1b :: ([q2b] ++ nbs ++ fbs) ++
      (P2 ++ E2.flatten ++ (⟨q3.toNat, 72⟩ : Hole) :: ([⟨q4.toNat, 40⟩] ++ c0 ++ c1))).Perm
      (P1 ++ P2 ++ R ++ (ebs ++ nbs ++ fbs)) := by
    rw [hR, List.perm_iff_count]
    intro x
    have := (List.perm_iff_count.1 hE) x
    simp only [List.count_append, List.count_cons, List.count_nil] at this ⊢
    omega
  have hBp' : B.Perm (P1 ++ P2 ++ R) := by rw [← hownP]; exact hBp
  exact at123 hO (((hB1.toPB hO).perm hBp').regs rfl hB.ks) hD rfl h9 h16 rfl rfl hpush1 hc1' hcap1 hp1' hb1
    hpull1 hc2' hcap2 hp2' hb2 he1' he2 hK1 hK2 hperm

end Rv64mc.ProofF.Layout.StateDerived
