/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Counted.Exit

  **`counted`'s exit** (labels 149 to 174, pc 298 to the return): the pull's push with room (`side_mem` at offset 24)
  of the `Vec<Form>` in the frame at `sp + 0x18`, the registers restored, the return with the contract's
  postcondition (`fin_post`). Also the push phase's cut lemmas (`PC.perm`, `PC.regs`, `PC.store`).

  ## Main results

  * `spC_top`, `savedC_keep`, `hdrC_win`, `PC.perm`, `PC.regs`, `PC.store`
  * `at149`: the exit
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Counted.Defs

namespace Rv64mc.ProofF.Layout.Counted

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.StateDerived (Ent At Stops HA Img blk_img fin_post side_mem mem4 shl24_eq hdr_word
  apartB FormsV)
open Rv64mc.GenF.Verifier.Layout.Flushes.Counted (Link tmpl)

variable {V : Ent} {L : Link} {nK nD nC nG : Nat} {A : Args}

/-- The frame's top: `sp + 0xd0`. -/
theorem spC_top (V : Ent) : spC V + 208#64 = V.top := by
  simp only [spC, BitVec.add_assoc]; exact BitVec.add_zero _

/-- **The saves kept** by a memory agreeing on the frame. -/
theorem savedC_keep (hO : Ok V L nK nD nC nG A) {M M' : MachineState} (hS : Saved V M)
    (hk : ∀ y : Word, (spC V).toNat ≤ y.toNat → y.toNat < V.top.toNat → M'.getMem y = M.getMem y) :
    Saved V M' := by
  have hf := hO.fr
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := hS
  have e : ∀ o, o < 0xd0 → M'.getMem (spC V + BitVec.ofNat 64 o) = M.getMem (spC V + BitVec.ofNat 64 o) :=
    fun o ho => by have := slC_toNat hO ho; exact hk _ (by omega) (by omega)
  exact ⟨(e 0xc8 (by omega)).trans s1, (e 0xc0 (by omega)).trans s2, (e 0xb8 (by omega)).trans s3,
    (e 0xb0 (by omega)).trans s4, (e 0xa8 (by omega)).trans s5, (e 0xa0 (by omega)).trans s6,
    (e 0x98 (by omega)).trans s7, (e 0x90 (by omega)).trans s8, (e 0x88 (by omega)).trans s9,
    (e 0x80 (by omega)).trans s10, (e 0x78 (by omega)).trans s11⟩

/-- **A window at the header**, 8 bytes at `a0 + k`. -/
theorem hdrC_win (hO : Ok V L nK nD nC nG A) {k : Nat} (hk : k + 8 ≤ 48) :
    inWindow (V.R0 .x10 + BitVec.ofNat 64 k) 8 = true := by
  have hI := hO.toImg
  have hw := hO.win
  have hh := hI.hdr
  simp only [GenF.Layouts.Flushes.byteSize] at hh
  have e : (V.R0 .x10 + BitVec.ofNat 64 k).toNat = (V.R0 .x10).toNat + k := toNat_add_ofNat (by have := hI.a48; omega)
  rcases hh.2 with ⟨h1, h3⟩ | ⟨c, hc, -, h1, h3⟩
  · exact hw.stackObj (by rw [e]; have := hI.stk; omega) (by rw [e]; omega)
  · have := hI.live_heap hc
    simp only [Hole.stop] at h3
    exact hw.heapObj (by rw [e]; omega) (by rw [e, hO.hae]; simp only [AllocEnv.image]; omega)

/-- **A cut's blocks up to order.** -/
theorem PC.perm {D : Nat} {B B' : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (h : PC V D B r M g lv) (hB : B.Perm B') : PC V D B' r M g lv :=
  ⟨h.hsp, h.saved, h.ks, ⟨h.heap.1, h.heap.2.1.trans (hB.append_right _),
    fun b hb => h.heap.2.2.1 b (hB.symm.subset hb), h.heap.2.2.2⟩, h.frame, h.static, h.code⟩

/-- **A cut's registers swapped** for others with the same `sp` and callee-saved registers. -/
theorem PC.regs {D : Nat} {B : List Hole} {r r' : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (h : PC V D B r M g lv) (h2 : r' .x2 = spC V) (hks : KS V r') : PC V D B r' M g lv :=
  ⟨h2, h.saved, hks, h.heap, h.frame, h.static, h.code⟩

/-- **A cut after stores** in the contract's write set that keep the frame, the static data and the allocator. -/
theorem PC.store (hO : Ok V L nK nD nC nG A) {D : Nat} {B : List Hole} {r r' : Reg → Word}
    {M M' : MachineState} {g : LHeap} {lv : List Hole} (h : PC V D B r M g lv)
    (hF : FrameW (HeapW V.env V.live V.own FlushesOut V.R0 V.m0) M M') (hS : V.env.Static M → V.env.Static M')
    (hA : AllocAt V.env.alloc M' g lv)
    (hk : ∀ y : Word, (spC V).toNat ≤ y.toNat → y.toNat < V.top.toNat → M'.getMem y = M.getMem y)
    (hc : M'.code = M.code) (h2 : r' .x2 = spC V) (hks : KS V r') : PC V D B r' M' g lv :=
  ⟨h2, savedC_keep hO h.saved hk, hks, ⟨hA, h.heap.2⟩, h.frame.trans hF fun _ h => h, hS h.static, hc.trans h.code⟩

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **The exit** (label 149): the pull's push with room, the registers restored, the return. -/
theorem at149 (hO : Ok V L nK nD nC nG A) {D : Nat} {P1 P2 N Ep Eq e1b e2b : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hP : PC V D (P1 ++ P2 ++ N) r M g lv)
    (hD : D ≤ PK V A) {ptr2 : Word} {cap2 : Nat}
    (h8 : r .x8 = V.R0 .x10) (h9 : r .x9 = BitVec.ofNat 64 A.f.pull.length)
    (hpush : FormVecsAtH M (V.R0 .x10 + BitVec.ofNat 64 0) (A.f.push ++ [A.pre ++ [A.counter] ++ A.suffix])
      (P1 ++ Ep ++ e1b))
    (hpull : FormVecsAtH M (V.R0 .x10 + BitVec.ofNat 64 24) A.f.pull (P2 ++ Eq))
    (hc2 : M.getMem (V.R0 .x10 + BitVec.ofNat 64 24) = BitVec.ofNat 64 cap2) (hcap2 : cap2 < 2 ^ 64)
    (hp2 : M.getMem (V.R0 .x10 + BitVec.ofNat 64 (24 + 8)) = ptr2) (hb2 : BufH ptr2 (24 * cap2) P2)
    (hroom : A.f.pull.length < cap2)
    (he2 : FormsV M (M.getMem (spC V + 24#64)) (M.getMem (spC V + 32#64)) (M.getMem (spC V + 40#64))
      (A.pre ++ [colRust (cntC V) 0] ++ A.suffix) e2b)
    (hK2 : ∀ b ∈ Eq ++ e2b, b ∈ lv ∧ b ∉ P2 ∧
      ((V.R0 .x10).toNat + 48 ≤ b.addr ∨ b.stop ≤ (V.R0 .x10).toNat))
    (hK1 : ∀ b ∈ P1 ++ Ep ++ e1b, b ∈ lv ∧ b ∉ P2 ∧
      ((V.R0 .x10).toNat + 48 ≤ b.addr ∨ b.stop ≤ (V.R0 .x10).toNat))
    (hperm : (P1 ++ Ep ++ e1b ++ (P2 ++ Eq ++ e2b)).Perm (P1 ++ P2 ++ N ++ A.ebs)) :
    At V 298 r M := by
  have hp := hO.hp
  have hL := hO.hL
  have hI := hO.toImg
  have hk := hO.hk
  unfold Rets at hk
  have hf := hO.fr
  have hw := hO.win
  have hP2B : ∀ b ∈ P2, b ∈ P1 ++ P2 ++ N := fun b hb => List.mem_append_left _ (List.mem_append_right _ hb)
  obtain ⟨hV2, hF, hS, hA', hkp⟩ :=
    side_mem hI hP.heap (o := 24) (.inr rfl) hpull hc2 hcap2 hp2 hb2 hroom hP2B he2 hK2
  simp only [mem4, show (24 + 16 : Nat) = 40 from rfl] at hV2 hF hS hA' hkp
  have hp2' : M.getMem (V.R0 .x10 + 32#64) = ptr2 := hp2
  obtain ⟨bq, rfl, hqa, hqs⟩ : ∃ bq, P2 = [bq] ∧ bq.addr = ptr2.toNat ∧ bq.size = alignSize (24 * cap2) := by
    rcases hb2 with ⟨h0, -⟩ | ⟨-, bq, rfl, h1, h2⟩
    · omega
    · exact ⟨bq, rfl, h1, h2⟩
  have hbq := blk_img hO.hae hP.heap.1 (hP.heap.memB (hP2B bq (List.mem_singleton_self _)))
  have hla := le_alignSize (24 * cap2)
  have hs : ptr2 + (BitVec.ofNat 64 A.f.pull.length <<< 4 + BitVec.ofNat 64 A.f.pull.length <<< 3) =
      ptr2 + BitVec.ofNat 64 (24 * A.f.pull.length) := by rw [shl24_eq]
  have es : ∀ k, k < 24 → (ptr2 + (BitVec.ofNat 64 A.f.pull.length <<< 4 +
      BitVec.ofNat 64 A.f.pull.length <<< 3) + BitVec.ofNat 64 k).toNat = ptr2.toNat + 24 * A.f.pull.length + k :=
    fun k hk => by
      rw [hs, Layout.addN, toNat_add_ofNat (a := ptr2) (k := 24 * A.f.pull.length + k) (by omega), Nat.add_assoc]
  have ws : ∀ k, k < 24 → k % 8 = 0 →
      inWindow (ptr2 + (BitVec.ofNat 64 A.f.pull.length <<< 4 + BitVec.ofNat 64 A.f.pull.length <<< 3) +
        BitVec.ofNat 64 k) 8 = true ∧
      (ptr2 + (BitVec.ofNat 64 A.f.pull.length <<< 4 + BitVec.ofNat 64 A.f.pull.length <<< 3) +
        BitVec.ofNat 64 k).toNat % 8 = 0 := fun k hk h8 => by
    have e := es k hk
    refine ⟨hw.heapObj (by rw [e]; omega) (by rw [e, hO.hae]; simp only [AllocEnv.image]; omega), by rw [e]; omega⟩
  have ws0 := ws 0 (by omega) rfl
  simp only [BitVec.add_zero] at ws0
  have ws8 := ws 8 (by omega) rfl
  have ws16 := ws 16 (by omega) rfl
  have wh32 := hdrC_win hO (k := 32) (by omega)
  have wh40 := hdrC_win hO (k := 40) (by omega)
  obtain ⟨M', hM'⟩ : ∃ M', M' = (((M.setMem (ptr2 + (BitVec.ofNat 64 A.f.pull.length <<< 4 +
      BitVec.ofNat 64 A.f.pull.length <<< 3)) (M.getMem (spC V + 24#64))).setMem
      (ptr2 + (BitVec.ofNat 64 A.f.pull.length <<< 4 + BitVec.ofNat 64 A.f.pull.length <<< 3) + 8#64)
      (M.getMem (spC V + 32#64))).setMem (ptr2 + (BitVec.ofNat 64 A.f.pull.length <<< 4 +
      BitVec.ofNat 64 A.f.pull.length <<< 3) + 16#64) (M.getMem (spC V + 40#64))).setMem (V.R0 .x10 + 40#64)
      (BitVec.ofNat 64 A.f.pull.length + 1#64) := ⟨_, rfl⟩
  rw [← hM'] at hV2 hF hS hA' hkp
  have hsv : Saved V M' := savedC_keep hO hP.saved fun y h1 h2 => hkp y
    (fun b hb hm => by
      rw [List.mem_singleton] at hb; subst hb; simp only [Hole.Mem, Hole.stop] at hm; omega)
    (fun he => by
      subst he
      have := (hdr_word hI (k := 40) (by omega) (toNat_add_ofNat (by have := hI.a48; omega))).1
      omega)
  have hcode : M'.code = V.m0.code := by
    rw [hM']; simp only [MachineState.code_setMem]; exact hP.code
  have hR := And.intro hP.hsp (And.intro h8 h9)
  unfold At
  rv_introT hR
  rv_symTH hp with [hL]
  all_goals try rw [hp2']
  all_goals try rw [← hM']
  all_goals try with_reducible first
    | exact ws0.1 | exact ws0.2 | exact ws8.1 | exact ws8.2 | exact ws16.1 | exact ws16.2 | exact wh32 | exact wh40
    | exact slC_win hO (by omega) | exact slC_al hO (by omega) (by omega)
    | exact hw.noCodeAt_of_code hP.code ws0.1 (by decide)
    | exact hw.noCodeAt_of_code (by simp only [MachineState.code_setMem, hP.code]) ws8.1 (by decide)
    | exact hw.noCodeAt_of_code (by simp only [MachineState.code_setMem, hP.code]) ws16.1 (by decide)
    | exact hw.noCodeAt_of_code (by simp only [MachineState.code_setMem, hP.code]) wh40 (by decide)
  · rw [Tactic.rf_get_x1]; exact hsv.1
  · obtain ⟨-, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := hsv
    obtain ⟨k26, k27⟩ := hP.ks
    rw [spC_top]
    exact Concat.abiRegs_rf' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 k26 k27
  · exact hP.frame.trans hF fun _ h => h
  · exact hS hP.static
  · have hap : ∀ y : Word, ∀ b ∈ P1 ++ Ep ++ e1b, b.Mem y.toNat → M'.getMem y = M.getMem y := fun y b hb hm => by
      obtain ⟨hbl, hbn, hapb⟩ := hK1 b hb
      refine hkp y (fun c hc hcm => ?_) (fun he => ?_)
      · rw [List.mem_singleton] at hc; subst hc
        have hne : b ≠ c := fun e => hbn (e ▸ List.mem_singleton_self _)
        have := Layout.live_disj hP.heap.1 hbl (hP.heap.memB (hP2B c (List.mem_singleton_self _))) hne
        unfold Disj at this; simp only [Hole.Mem, Hole.stop] at this hm hcm; omega
      · subst he
        rw [toNat_add_ofNat (a := V.R0 .x10) (k := 40) (by have := hI.a48; omega)] at hm
        simp only [Hole.Mem, Hole.stop] at hm hapb; omega
    have hpush' : FormVecsAtH M' (V.R0 .x10 + BitVec.ofNat 64 0) (A.f.push ++ [A.pre ++ [A.counter] ++ A.suffix])
        (P1 ++ Ep ++ e1b) := by
      refine Multilinear.ExtendClaims.formVecs_move hpush (fun o ho _ => ?_) fun y ⟨b, hb, hm⟩ => hap y b hb hm
      have hapq := apartB hI hP.heap (hP2B bq (List.mem_singleton_self _))
      have e : (V.R0 .x10 + BitVec.ofNat 64 0 + BitVec.ofNat 64 o).toNat = (V.R0 .x10).toNat + o := by
        rw [Layout.addN, Nat.zero_add]; exact toNat_add_ofNat (a := V.R0 .x10) (k := o) (by have := hI.a48; omega)
      refine hkp _ (fun c hc hcm => ?_) (fun he => ?_)
      · rw [List.mem_singleton] at hc; subst hc
        rw [e] at hcm; simp only [Hole.Mem, Hole.stop] at hcm hapq; omega
      · have := congrArg BitVec.toNat he
        rw [e, toNat_add_ofNat (a := V.R0 .x10) (k := 40) (by have := hI.a48; omega)] at this; omega
    exact fin_post hI ⟨hA', hP.heap.2⟩ hD ⟨_, _, hpush', hV2, rfl⟩ hperm
  · exact hcode

end Rv64mc.ProofF.Layout.Counted
