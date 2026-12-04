/-
  Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Exit

  **`state_derived`'s exit** (labels 138 to 157, pc 276 to the return): the pull's push with room (`side_mem` at
  offset 24), the registers restored, the return with the contract's postcondition (`fin_post`: the cut's blocks `B`
  are the method's `bufs`).

  ## Main results

  * `Ok.toImg`: the image's facts at the entry
  * `fin_post`: a method's heap post from a cut
  * `sp_top`, `saved_keep`, `hdr_win`
  * `exit138`: the exit
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Side
import Rv64mcFaithful.ProofF.Layout.Concat.Exit

namespace Rv64mc.ProofF.Layout.StateDerived

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Flushes.StateDerived (Link tmpl)

variable {V : Ent} {L : Link} {needC needG : Nat} {f : Flushes} {npc nfp : Form} {ebs nbs fbs : List Hole}

/-- **The image's facts** at `state_derived`'s entry. -/
theorem Ok.toImg (hO : Ok V L needC needG f npc nfp ebs nbs fbs) : Img V := by
  obtain ⟨g, hA, hown, hτ⟩ := hO.hheap
  have h := hO.pre.2.2.1.1
  rw [hO.hsp] at h
  exact ⟨hO.hae, hO.hsp, hO.win.top_le, hO.win.stackLimit_ge, by have := hO.stkC; omega, h, ⟨g, hA, hτ⟩, hown⟩

/-- **A method's heap post from a cut**: the cut's blocks `B` are the `bufs`, the `Flushes`' blocks `bs` are `B` and
the kept blocks, the bound at most the peak. -/
theorem fin_post (hI : Img V) {D P : Nat} {B : List Hole} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hH : HA V D B M g lv) (hD : D ≤ P) {f' : Flushes} {bs kept : List Hole}
    (hF : FlushesAtH M (V.R0 .x10) f' bs) (hperm : bs.Perm (B ++ kept)) :
    HeapPost V.env.alloc V.live V.own V.τ P (FlushesPost f' kept V.live V.own V.R0 M) M := by
  refine ⟨g, lv, hH.1, ⟨fun b hb hbo => hH.memK (hI.mem_diff hb hbo), fun b hb hbl => ?_⟩, B, bs, hF, hperm,
    hH.2.1, fun b hb => ?_⟩
  · rcases List.mem_append.1 (hH.2.1.subset hb) with h | h
    · rcases hH.2.2.1 b h with h' | ⟨-, h'⟩
      · exact absurd (hI.own_sub b h') hbl
      · omega
    · exact absurd (List.diff_subset _ _ h) hbl
  · rcases hH.2.2.1 b hb with h | ⟨h, -⟩
    · exact .inr h
    · exact .inl h

/-- The frame's top: `sp + 0x70`. -/
theorem sp_top (V : Ent) : V.sp + 112#64 = V.top := by
  simp only [Ent.sp, BitVec.add_assoc]; exact BitVec.add_zero _

/-- **The saves kept** by stores into the heap or the header. -/
theorem saved_keep (hO : Ok V L needC needG f npc nfp ebs nbs fbs) {M M' : MachineState} (hS : Saved V M)
    (hk : ∀ y : Word, V.sp.toNat ≤ y.toNat → y.toNat < V.top.toNat → M'.getMem y = M.getMem y) : Saved V M' := by
  have hf := hO.fr
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hS
  have e : ∀ o, o < 0x70 → M'.getMem (sl V.sp o) = M.getMem (sl V.sp o) := fun o ho => by
    have := sl_toNat hO ho; exact hk _ (by omega) (by omega)
  exact ⟨(e _ (by omega)).trans s1, (e _ (by omega)).trans s2, (e _ (by omega)).trans s3, (e _ (by omega)).trans s4,
    (e _ (by omega)).trans s5, (e _ (by omega)).trans s6, (e _ (by omega)).trans s7, (e _ (by omega)).trans s8⟩

/-- **A window at the header**, 8 bytes at `a0 + k`. -/
theorem hdr_win (hO : Ok V L needC needG f npc nfp ebs nbs fbs) {k : Nat} (hk : k + 8 ≤ 48) :
    inWindow (V.R0 .x10 + BitVec.ofNat 64 k) 8 = true := by
  have hI := hO.toImg
  have hw := hO.win
  have hh := hI.hdr
  simp only [GenF.Layouts.Flushes.byteSize] at hh
  rcases hh.2 with ⟨h1, h3⟩ | ⟨c, hc, -, h1, h3⟩
  · have e : (V.R0 .x10 + BitVec.ofNat 64 k).toNat = (V.R0 .x10).toNat + k := toNat_add_ofNat (by omega)
    exact hw.stackObj (by rw [e]; have := hI.stk; omega) (by rw [e]; omega)
  · have := hI.live_heap hc
    simp only [Hole.stop] at h3
    have e : (V.R0 .x10 + BitVec.ofNat 64 k).toNat = (V.R0 .x10).toNat + k := toNat_add_ofNat (by omega)
    exact hw.heapObj (by rw [e]; omega) (by rw [e, hO.hae]; simp only [AllocEnv.image]; omega)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **The exit** (label 138): the pull's push with room, the registers restored, the return. -/
theorem exit138 (hO : Ok V L needC needG f npc nfp ebs nbs fbs) {D : Nat} {P1 P2 N Ep Eq e1b e2b : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hP : PB V D (P1 ++ P2 ++ N) r M g lv)
    (hD : D ≤ stateDerivedP f.push.length f.pull.length) {q3 ptr2 : Word} {cap2 : Nat}
    (h8 : r .x8 = V.R0 .x10) (h18 : r .x18 = q3) (h19 : r .x19 = 3#64)
    (h21 : r .x21 = BitVec.ofNat 64 f.pull.length)
    (hpush : FormVecsAtH M (V.R0 .x10 + BitVec.ofNat 64 0) (f.push ++ [[constantRust 1, npc, nfp]])
      (P1 ++ Ep ++ e1b))
    (hpull : FormVecsAtH M (V.R0 .x10 + BitVec.ofNat 64 24) f.pull (P2 ++ Eq))
    (hc2 : M.getMem (V.R0 .x10 + BitVec.ofNat 64 24) = BitVec.ofNat 64 cap2) (hcap2 : cap2 < 2 ^ 64)
    (hp2 : M.getMem (V.R0 .x10 + BitVec.ofNat 64 (24 + 8)) = ptr2) (hb2 : BufH ptr2 (24 * cap2) P2)
    (hroom : f.pull.length < cap2)
    (he2 : FormsV M 3#64 q3 3#64 [constantRust 1, colRust 0 0, colRust 1 0] e2b)
    (hK2 : ∀ b ∈ Eq ++ e2b, b ∈ lv ∧ b ∉ P2 ∧
      ((V.R0 .x10).toNat + 48 ≤ b.addr ∨ b.stop ≤ (V.R0 .x10).toNat))
    (hK1 : ∀ b ∈ P1 ++ Ep ++ e1b, b ∈ lv ∧ b ∉ P2 ∧
      ((V.R0 .x10).toNat + 48 ≤ b.addr ∨ b.stop ≤ (V.R0 .x10).toNat))
    (hperm : (P1 ++ Ep ++ e1b ++ (P2 ++ Eq ++ e2b)).Perm (P1 ++ P2 ++ N ++ (ebs ++ nbs ++ fbs))) :
    At V 276 r M := by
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
  -- the pull's buffer block and the stores' windows
  obtain ⟨bq, rfl, hqa, hqs⟩ : ∃ bq, P2 = [bq] ∧ bq.addr = ptr2.toNat ∧ bq.size = alignSize (24 * cap2) := by
    rcases hb2 with ⟨h0, -⟩ | ⟨-, bq, rfl, h1, h2⟩
    · omega
    · exact ⟨bq, rfl, h1, h2⟩
  have hbq := blk_img hO.hae hP.heap.1 (hP.heap.memB (hP2B bq (List.mem_singleton_self _)))
  have hla := le_alignSize (24 * cap2)
  have hs : ptr2 + (BitVec.ofNat 64 f.pull.length <<< 4 + BitVec.ofNat 64 f.pull.length <<< 3) =
      ptr2 + BitVec.ofNat 64 (24 * f.pull.length) := by rw [shl24_eq]
  have es : ∀ k, k < 24 → (ptr2 + (BitVec.ofNat 64 f.pull.length <<< 4 + BitVec.ofNat 64 f.pull.length <<< 3) +
      BitVec.ofNat 64 k).toNat = ptr2.toNat + 24 * f.pull.length + k := fun k hk => by
    rw [hs, Layout.addN, toNat_add_ofNat (a := ptr2) (k := 24 * f.pull.length + k) (by omega), Nat.add_assoc]
  have ws : ∀ k, k < 24 → k % 8 = 0 →
      inWindow (ptr2 + (BitVec.ofNat 64 f.pull.length <<< 4 + BitVec.ofNat 64 f.pull.length <<< 3) +
        BitVec.ofNat 64 k) 8 = true ∧
      (ptr2 + (BitVec.ofNat 64 f.pull.length <<< 4 + BitVec.ofNat 64 f.pull.length <<< 3) +
        BitVec.ofNat 64 k).toNat % 8 = 0 := fun k hk h8 => by
    have e := es k hk
    refine ⟨hw.heapObj (by rw [e]; omega) (by rw [e, hO.hae]; simp only [AllocEnv.image]; omega), by rw [e]; omega⟩
  have ws0 := ws 0 (by omega) rfl
  simp only [BitVec.add_zero] at ws0
  have ws8 := ws 8 (by omega) rfl
  have ws16 := ws 16 (by omega) rfl
  have wh32 := hdr_win hO (k := 32) (by omega)
  have wh40 := hdr_win hO (k := 40) (by omega)
  -- the memory after the stores
  obtain ⟨M', hM'⟩ : ∃ M', M' = (((M.setMem (ptr2 + (BitVec.ofNat 64 f.pull.length <<< 4 +
      BitVec.ofNat 64 f.pull.length <<< 3)) 3#64).setMem (ptr2 + (BitVec.ofNat 64 f.pull.length <<< 4 +
      BitVec.ofNat 64 f.pull.length <<< 3) + 8#64) q3).setMem (ptr2 + (BitVec.ofNat 64 f.pull.length <<< 4 +
      BitVec.ofNat 64 f.pull.length <<< 3) + 16#64) 3#64).setMem (V.R0 .x10 + 40#64)
      (BitVec.ofNat 64 f.pull.length + 1#64) := ⟨_, rfl⟩
  rw [← hM'] at hV2 hF hS hA' hkp
  have hsv : Saved V M' := saved_keep hO hP.saved fun y h1 h2 => hkp y
    (fun b hb hm => by
      rw [List.mem_singleton] at hb; subst hb; simp only [Hole.Mem, Hole.stop] at hm; omega)
    (fun he => by
      subst he
      have := (hdr_word hI (k := 40) (by omega) (toNat_add_ofNat (by have := hI.a48; omega))).1
      omega)
  have hcode : M'.code = V.m0.code := by
    rw [hM']; simp only [MachineState.code_setMem]; exact hP.code
  have hR := And.intro hP.hsp (And.intro h8 (And.intro h18 (And.intro h19 h21)))
  unfold At
  rv_introT hR
  rv_symTH hp with [hL]
  all_goals try rw [hp2']
  all_goals try rw [← hM']
  all_goals try with_reducible first
    | exact ws0.1 | exact ws0.2 | exact ws8.1 | exact ws8.2 | exact ws16.1 | exact ws16.2 | exact wh32 | exact wh40
    | exact sl_win hO (by omega) | exact sl_al hO (by omega) (by omega)
    | exact hw.noCodeAt_of_code hP.code ws0.1 (by decide)
    | exact hw.noCodeAt_of_code (by simp only [MachineState.code_setMem, hP.code]) ws8.1 (by decide)
    | exact hw.noCodeAt_of_code (by simp only [MachineState.code_setMem, hP.code]) ws16.1 (by decide)
    | exact hw.noCodeAt_of_code (by simp only [MachineState.code_setMem, hP.code]) wh40 (by decide)
  · rw [Tactic.rf_get_x1]; exact hsv.1
  · obtain ⟨-, s2, s3, s4, s5, s6, s7, s8⟩ := hsv
    obtain ⟨k23, k24, k25, k26, k27⟩ := hP.ks
    rw [sp_top]
    exact Concat.abiRegs_rf' s2 s3 s4 s5 s6 s7 s8 k23 k24 k25 k26 k27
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
    have hpush' : FormVecsAtH M' (V.R0 .x10 + BitVec.ofNat 64 0) (f.push ++ [[constantRust 1, npc, nfp]])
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

end Rv64mc.ProofF.Layout.StateDerived
