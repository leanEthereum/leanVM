/-
  Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Alloc2

  **`state_derived`'s second allocation** (labels 28 to 62, pc 56 to 125): the push's constant's term buffer (40
  bytes) allocated (`base_alloc`; its `Err` a stop, `alloc_err`) and its term `[0, 8, 0, 1, 0]` stored, then the push's
  elements' headers stored (`constant(1)`, `npc`, `nfp`; `Base.store`), then `at126`.

  ## Main results

  * `fhdr_win`, `fhdr_keep`: an argument `Form`'s header
  * `at56`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Alloc3

namespace Rv64mc.ProofF.Layout.StateDerived

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout (InBlocks addN)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr)
open Rv64mc.GenF.Verifier.Layout.Flushes.StateDerived (Link tmpl)

variable {V : Ent} {L : Link} {needC needG : Nat} {f : Flushes} {npc nfp : Form} {ebs nbs fbs : List Hole}

/-- **A word of an argument `Form`'s header** (24 bytes where `HdrH` says) is in a window, 8-aligned. -/
theorem fhdr_win (hO : Ok V L needC needG f npc nfp ebs nbs fbs) {a : Word}
    (hh : HdrH V.live V.own V.top a.toNat 24) {k : Nat} (hk : k + 8 ≤ 24) (h8 : k % 8 = 0) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k ∧ inWindow (a + BitVec.ofNat 64 k) 8 = true ∧
      (a + BitVec.ofNat 64 k).toNat % 8 = 0 := by
  have hI := hO.toImg
  have hw := hO.win
  rcases hh.2 with ⟨h1, h3⟩ | ⟨c, hc, -, h1, h3⟩
  · have e : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := toNat_add_ofNat (by omega)
    exact ⟨e, hw.stackObj (by rw [e]; have := hI.stk; omega) (by rw [e]; omega), by rw [e]; have := hh.1; omega⟩
  · have := hI.live_heap hc
    simp only [Hole.stop] at h3
    have e : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := toNat_add_ofNat (by omega)
    exact ⟨e, hw.heapObj (by rw [e]; omega) (by rw [e, hO.hae]; simp only [AllocEnv.image]; omega),
      by rw [e]; have := hh.1; omega⟩

/-- **A word of an argument `Form`'s header is as at entry** at a cut before the pushes. -/
theorem fhdr_keep (hO : Ok V L needC needG f npc nfp ebs nbs fbs) {D : Nat} {B : List Hole} {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hB : Base V D B r M g lv) {a : Word}
    (hh : HdrH V.live V.own V.top a.toNat 24) {k : Nat} (hk : k < 24) :
    M.getMem (a + BitVec.ofNat 64 k) = V.m0.getMem (a + BitVec.ofNat 64 k) := by
  have hI := hO.toImg
  refine hB.frame _ fun h => ?_
  rcases hh.2 with ⟨h1, h3⟩ | ⟨c, hc, -, h1, h3⟩
  · have e : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := toNat_add_ofNat (by omega)
    exact hO.not_stepW_above (by rw [e]; omega) h
  · have := hI.live_heap hc
    simp only [Hole.stop] at h3
    have e : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := toNat_add_ofNat (by omega)
    obtain ⟨g0, hA0, -, -⟩ := hO.hheap
    exact hO.not_stepW_live hA0 hc (by simp only [Hole.Mem, Hole.stop]; omega) h

/-- **A term buffer's last word, then the allocator's `used`, then its first four words** stored. -/
abbrev st4z (M : MachineState) (q A u : Word) : MachineState :=
  (((((M.setMem (q + 32#64) 0#64).setMem A u).setMem q 0#64).setMem (q + 8#64) 8#64).setMem (q + 16#64)
    0#64).setMem (q + 24#64) 1#64

set_option hygiene false in
/-- Two words apart by their numbers (with `f8` to `f32` in scope). -/
local macro "nev4" : tactic => `(tactic| (
  apply Tactic.ne_of_toNat; (try simp only [f8, f16, f24, f32]); omega))

/-- **What `st4z` reads and keeps**: the term `[0, 8, 0, 1, 0]`, and outside it the store of `used`. -/
theorem st4z_get {M : MachineState} {q A u : Word} (hq : q.toNat + 40 < 2 ^ 64)
    (hA : A.toNat < q.toNat ∨ q.toNat + 40 ≤ A.toNat) :
    (st4z M q A u).getMem q = 0#64 ∧ (st4z M q A u).getMem (q + 8#64) = 8#64 ∧
      (st4z M q A u).getMem (q + 16#64) = 0#64 ∧ (st4z M q A u).getMem (q + 24#64) = 1#64 ∧
      (st4z M q A u).getMem (q + 32#64) = 0#64 ∧
      ∀ y : Word, (y.toNat < q.toNat ∨ q.toNat + 40 ≤ y.toNat) → (st4z M q A u).getMem y = (M.setMem A u).getMem y := by
  have e : ∀ k, k < 40 → (q + BitVec.ofNat 64 k).toNat = q.toNat + k := fun k hk => toNat_add_ofNat (by omega)
  have f8 := e 8 (by omega)
  have f16 := e 16 (by omega)
  have f24 := e 24 (by omega)
  have f32 := e 32 (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, fun y hy => ?_⟩
  · simp (disch := nev4) only [st4z, MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  · simp (disch := nev4) only [st4z, MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  · simp (disch := nev4) only [st4z, MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  · simp only [st4z, MachineState.getMem_setMem_eq]
  · simp (disch := nev4) only [st4z, MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  · simp (disch := nev4) only [st4z, MachineState.getMem_setMem_ne]
    by_cases h : y = A
    · subst h; simp only [MachineState.getMem_setMem_eq]
    · simp (disch := first | exact h | nev4) only [MachineState.getMem_setMem_ne]

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option maxHeartbeats 550000 in -- one executor run with nine stores and six header loads, then the three forms
set_option rv_sym.heap true in
/-- **After the push's constant's term** (label 48): the push's elements' headers stored (`constant(1)`, `npc`,
`nfp`), then `at126`. -/
theorem at96 (hO : Ok V L needC needG f npc nfp ebs nbs fbs) {D : Nat} {B : List Hole} {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hB : Base V D B r M g lv) {q1 Q : Word}
    (hBp : B.Perm (V.own ++ [⟨q1.toNat, 72⟩, ⟨Q.toNat, 40⟩]))
    (hD : D + 72 + 40 + colP + colP + pushP f.push.length + pushP f.pull.length ≤
      stateDerivedP f.push.length f.pull.length)
    (h8 : r .x8 = V.R0 .x10) (h9 : r .x9 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64) (h10 : r .x10 = Q)
    (h13 : r .x13 = 1#64) (h18 : r .x18 = V.R0 .x12) (h19 : r .x19 = V.R0 .x11) (h20 : r .x20 = q1)
    (h21 : r .x21 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
    (t0 : M.getMem Q = 0#64) (t8 : M.getMem (Q + 8#64) = 8#64) (t16 : M.getMem (Q + 16#64) = 0#64)
    (t24 : M.getMem (Q + 24#64) = 1#64) (t32 : M.getMem (Q + 32#64) = 0#64) :
    At V 96 r M := by
  have hp := hO.hp
  have hL := hO.hL
  have hw := hO.win
  have hH := hB.heap
  have hlv : ∀ b ∈ V.live, b ∈ lv := hB.live_sub fun b hb => hBp.symm.subset (List.mem_append_left _ hb)
  -- the two blocks
  have hq1B : (⟨q1.toNat, 72⟩ : Hole) ∈ B := hBp.symm.subset (List.mem_append_right _ (by simp))
  have hQB : (⟨Q.toNat, 40⟩ : Hole) ∈ B := hBp.symm.subset (List.mem_append_right _ (by simp))
  have hb1 := blk_heap hO hH.1 (hH.memB hq1B)
  have hbQ := blk_heap hO hH.1 (hH.memB hQB)
  simp only at hb1 hbQ
  have hnd : (V.own ++ [(⟨q1.toNat, 72⟩ : Hole), ⟨Q.toNat, 40⟩]).Nodup := hBp.nodup_iff.1 hH.nodup.of_append_left
  have hq1o : (⟨q1.toNat, 72⟩ : Hole) ∉ V.own := fun h => List.disjoint_of_nodup_append hnd h (by simp)
  have hq1l : (⟨q1.toNat, 72⟩ : Hole) ∉ V.live := by
    rcases hH.2.2.1 _ hq1B with h | ⟨h, -⟩
    · exact absurd h hq1o
    · exact h
  have hne : (⟨q1.toNat, 72⟩ : Hole) ≠ ⟨Q.toNat, 40⟩ := fun e => by
    have := (List.nodup_append.1 hnd).2.1
    rw [e] at this
    simp at this
  have hd := Layout.live_disj hH.1 (hH.memB hq1B) (hH.memB hQB) hne
  unfold Disj at hd
  simp only [Hole.stop] at hd
  have eq1 : ∀ k, k < 72 → (q1 + BitVec.ofNat 64 k).toNat = q1.toNat + k := fun k hk => toNat_add_ofNat (by omega)
  have wq : ∀ k, k < 72 → k % 8 = 0 → inWindow (q1 + BitVec.ofNat 64 k) 8 = true ∧
      (q1 + BitVec.ofNat 64 k).toNat % 8 = 0 := fun k h1 h2 => by
    have e := eq1 k h1
    exact ⟨hw.heapObj (by rw [e]; omega) (by rw [e, hO.hae]; simp only [AllocEnv.image]; omega), by rw [e]; omega⟩
  have p0 := wq 0 (by omega) rfl
  simp only [BitVec.add_zero] at p0
  have p8 := wq 8 (by omega) rfl
  have p16 := wq 16 (by omega) rfl
  have p24 := wq 24 (by omega) rfl
  have p32 := wq 32 (by omega) rfl
  have p40 := wq 40 (by omega) rfl
  have p48 := wq 48 (by omega) rfl
  have p56 := wq 56 (by omega) rfl
  have p64 := wq 64 (by omega) rfl
  have nc : ∀ {m : MachineState} {a : Word}, m.code = V.m0.code → inWindow a 8 = true → noCodeAt m a 8 = true :=
    fun hc ha => hw.noCodeAt_of_code hc ha (by decide)
  -- the arguments' headers
  obtain ⟨-, -, -, hhn, hn, hKn, hhf, hf', hKf⟩ := hO.pre
  rw [hO.hsp] at hhn hhf
  have n0 := fhdr_win hO hhn (k := 0) (by omega) rfl
  simp only [BitVec.add_zero] at n0
  have n8 := fhdr_win hO hhn (k := 8) (by omega) rfl
  have n16 := fhdr_win hO hhn (k := 16) (by omega) rfl
  have m0' := fhdr_win hO hhf (k := 0) (by omega) rfl
  simp only [BitVec.add_zero] at m0'
  have m8 := fhdr_win hO hhf (k := 8) (by omega) rfl
  have m16 := fhdr_win hO hhf (k := 16) (by omega) rfl
  have hR := And.intro hB.hsp (And.intro h8 (And.intro h9 (And.intro h10 (And.intro h13 (And.intro h18
    (And.intro h19 (And.intro h20 h21)))))))
  unfold At
  rv_introT hR
  rv_symTH hp stop [126] with [hL]
  all_goals try with_reducible first
    | exact p0.1 | exact p0.2 | exact p8.1 | exact p8.2 | exact p16.1 | exact p16.2 | exact p24.1 | exact p24.2
    | exact p32.1 | exact p32.2 | exact p40.1 | exact p40.2 | exact p48.1 | exact p48.2 | exact p56.1 | exact p56.2
    | exact p64.1 | exact p64.2 | exact n0.2.1 | exact n0.2.2 | exact n8.2.1 | exact n8.2.2 | exact n16.2.1
    | exact n16.2.2 | exact m0'.2.1 | exact m0'.2.2 | exact m8.2.1 | exact m8.2.2 | exact m16.2.1 | exact m16.2.2
  all_goals try with_reducible exact nc hB.code p0.1
  all_goals try with_reducible exact nc (by simp only [MachineState.code_setMem, hB.code]) p8.1
  all_goals try with_reducible exact nc (by simp only [MachineState.code_setMem, hB.code]) p16.1
  all_goals try with_reducible exact nc (by simp only [MachineState.code_setMem, hB.code]) p24.1
  all_goals try with_reducible exact nc (by simp only [MachineState.code_setMem, hB.code]) p32.1
  all_goals try with_reducible exact nc (by simp only [MachineState.code_setMem, hB.code]) p40.1
  all_goals try with_reducible exact nc (by simp only [MachineState.code_setMem, hB.code]) p48.1
  all_goals try with_reducible exact nc (by simp only [MachineState.code_setMem, hB.code]) p56.1
  all_goals try with_reducible exact nc (by simp only [MachineState.code_setMem, hB.code]) p64.1
  obtain ⟨r0, r8, r16, r24, r32, r40, r48, r56, r64, kM⟩ := st9_get (M := M) (q := q1) (v0 := 1#64) (v1 := Q)
    (v2 := 1#64) (v3 := M.getMem (V.R0 .x11)) (v4 := M.getMem (V.R0 .x11 + 8#64))
    (v5 := M.getMem (V.R0 .x11 + 16#64)) (v6 := M.getMem (V.R0 .x12)) (v7 := M.getMem (V.R0 .x12 + 8#64))
    (v8 := M.getMem (V.R0 .x12 + 16#64)) (by omega)
  have hB2 := hB.store hO hlv (fun a ha => kM a (by
      by_contra hc'
      exact ha (.inl ⟨_, hq1B, hq1l, by simp only [Hole.Mem, Hole.stop]; omega⟩)))
    (by simp only [st9, MachineState.code_setMem]) hB.hsp hB.ks
  have kQ : ∀ k, k < 40 → (st9 M q1 1#64 Q 1#64 (M.getMem (V.R0 .x11)) (M.getMem (V.R0 .x11 + 8#64))
      (M.getMem (V.R0 .x11 + 16#64)) (M.getMem (V.R0 .x12)) (M.getMem (V.R0 .x12 + 8#64))
      (M.getMem (V.R0 .x12 + 16#64))).getMem (Q + BitVec.ofNat 64 k) = M.getMem (Q + BitVec.ofNat 64 k) :=
    fun k hk => kM _ (by rw [toNat_add_ofNat (by omega)]; omega)
  have k0 := kQ 0 (by omega)
  rw [BitVec.add_zero] at k0
  have ht : TermAtH _ Q ([], 1) [] := cstTerm (w := 8#64) (k0.trans t0) ((kQ 8 (by omega)).trans t8)
    ((kQ 16 (by omega)).trans t16) (by rw [kQ 24 (by omega), t24]; rfl) (by rw [kQ 32 (by omega), t32]; rfl)
  have hcst := cstForm ht (by omega) r0 r8 r16
  have z11 := fhdr_keep hO hB hhn (k := 0) (by omega)
  have z12 := fhdr_keep hO hB hhf (k := 0) (by omega)
  simp only [BitVec.add_zero] at z11 z12
  have hfn : FormAtH _ (q1 + 24#64) npc nbs := formAtH_move hn (r24.trans z11)
    (by simp only [addN]; exact r32.trans (fhdr_keep hO hB hhn (k := 8) (by omega)))
    (by simp only [addN]; exact r40.trans (fhdr_keep hO hB hhn (k := 16) (by omega)))
    fun y ⟨b, hb, hm⟩ => live_keep hO hB2 (hKn b hb).1 hm
  have hff : FormAtH _ (q1 + 48#64) nfp fbs := formAtH_move hf' (r48.trans z12)
    (by simp only [addN]; exact r56.trans (fhdr_keep hO hB hhf (k := 8) (by omega)))
    (by simp only [addN]; exact r64.trans (fhdr_keep hO hB hhf (k := 16) (by omega)))
    fun y ⟨b, hb, hm⟩ => live_keep hO hB2 (hKf b hb).1 hm
  exact at126 hO (hB2.regs rfl hB.ks) (q1 := q1) (q1b := ⟨q1.toNat, 72⟩) (q2b := ⟨Q.toNat, 40⟩) hBp hD
    rfl rfl rfl rfl (forms3 (q := q1) (by omega) hcst hfn hff)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **After the first allocation** (label 28): the second, its term stored, then `at96`. -/
theorem at56 (hO : Ok V L needC needG f npc nfp ebs nbs fbs) {D : Nat} {B : List Hole} {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hB : Base V D B r M g lv) {q1 : Word}
    (hBp : B.Perm (V.own ++ [⟨q1.toNat, 72⟩]))
    (hD : D + 40 + 72 + 40 + colP + colP + pushP f.push.length + pushP f.pull.length ≤
      stateDerivedP f.push.length f.pull.length)
    (h8 : r .x8 = V.R0 .x10) (h9 : r .x9 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64) (h18 : r .x18 = V.R0 .x12)
    (h19 : r .x19 = V.R0 .x11) (h20 : r .x20 = q1) (h21 : r .x21 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) :
    At V 56 r M := by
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
  have hlv : ∀ b ∈ V.live, b ∈ lv := hB.live_sub fun b hb => hBp.symm.subset (List.mem_append_left _ hb)
  have winA : inWindow (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) 8 = true :=
    inWindow_iff.2 (.inr ⟨by rw [eA, hi.1]; omega, by rw [eA, hi.1]; omega⟩)
  have e0 : (V.sp + 24#64).toNat = V.sp.toNat + 24 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 32#64).toNat = (V.sp + 24#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 40#64).toNat = (V.sp + 24#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have a40 : alignSize 40 = 40 := by decide
  have hR := And.intro hB.hsp (And.intro h8 (And.intro h9 (And.intro h18 (And.intro h19 (And.intro h20 h21)))))
  unfold At
  rv_introT hR
  rv_symTH hp stop [96] with [hL] using [ha, hH]
  all_goals try with_reducible first | exact hB.static | exact hwin
  all_goals try
    (intro fr st r' m' h10 hacc
     exact alloc_err hO hB (s := 40) (by omega) (AffErr.of_eq hret1_16 e8 (by assumption)) fr st r' m' h10 hacc)
  all_goals try exact (hw.callee (top' := V.sp) (by omega)).after (hret1_17.trans hB.code)
  all_goals
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    simp only [show (40#64 : Word).toNat = 40 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hN
    have hq := hN.ptr (V.sp + 24#64) rfl
    have hDn := hN.done (V.sp + 40#64) e16
    subst hq
    have hlo := hDn.lo
    have hhi := hDn.hi
    have hal8 := hDn.al8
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
  generalize hQ : m1.getMem (V.sp + 24#64) = Q at *
  have hQ40 : Q.toNat + 40 < 2 ^ 64 := by omega
  obtain ⟨t0, t8, t16, t24, t32, kq⟩ := st4z_get (M := m1) (q := Q) (A := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
    (u := m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) + m1.getMem (V.sp + 40#64)) hQ40 (by omega)
  obtain ⟨hB1, -⟩ := base_alloc hO hB hlv (S := V.sp + 24#64) e0 e16 eA hN hret1_14 hret1_15
    (M3 := st4z m1 Q (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
      (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) + m1.getMem (V.sp + 40#64)))
    (fun a ha => kq a (by
      by_contra hc'
      exact ha (.inl (by simp only [Hole.Mem, Hole.stop, a40]; omega))))
    (by simp only [st4z, MachineState.code_setMem]; exact hret1_17) hB.hsp hB.ks
  rw [a40] at hB1
  exact at96 hO (hB1.regs rfl hB.ks) (q1 := q1) (Q := Q) ((hBp.append_right _).trans (List.Perm.of_eq (by simp)))
    (by omega) rfl rfl rfl rfl rfl rfl rfl rfl t0 t8 t16 t24 t32

end Rv64mc.ProofF.Layout.StateDerived
