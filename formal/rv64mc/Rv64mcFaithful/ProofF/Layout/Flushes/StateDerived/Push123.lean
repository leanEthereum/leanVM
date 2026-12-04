/-
  Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Push123

  **`state_derived`'s first side grown where full** (label 123, pc 246, and the grow at labels 158 to 161): where the
  push's length equals its capacity, `grow_one` on it (`grow_cut`); then the push (`at124`).

  ## Main results

  * `perm_swap1`
  * `at123`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Push124

namespace Rv64mc.ProofF.Layout.StateDerived

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Auto (AllocAtS)
open Rv64mc.GenF.Verifier.Layout.Flushes.StateDerived (Link tmpl)

/-- **The first buffer block replaced** on both sides of a permutation. -/
theorem perm_swap1 {X Y W P R S Z P' : List Hole} (h : (P ++ X ++ Y ++ W).Perm (P ++ R ++ S ++ Z)) :
    (P' ++ X ++ Y ++ W).Perm (P' ++ R ++ S ++ Z) := by
  rw [List.perm_iff_count] at h ⊢
  intro x
  have := h x
  simp only [List.count_append] at this ⊢
  omega

variable {V : Ent} {L : Link} {needC needG : Nat} {f : Flushes} {npc nfp : Form} {ebs nbs fbs : List Hole}

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **The first side grown where full** (label 123), then the push. -/
theorem at123 (hO : Ok V L needC needG f npc nfp ebs nbs fbs) {D : Nat} {P1 P2 N Ep Eq e1b e2b : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hP : PB V D (P1 ++ P2 ++ N) r M g lv)
    (hD : D + pushP f.push.length + pushP f.pull.length ≤ stateDerivedP f.push.length f.pull.length)
    {q1 q3 ptr1 ptr2 : Word} {cap1 cap2 : Nat}
    (h8 : r .x8 = V.R0 .x10) (h9 : r .x9 = BitVec.ofNat 64 f.push.length) (h16 : r .x16 = BitVec.ofNat 64 cap1)
    (h18 : r .x18 = q3) (h20 : r .x20 = q1)
    (hpush : FormVecsAtH M (V.R0 .x10 + BitVec.ofNat 64 0) f.push (P1 ++ Ep))
    (hc1 : M.getMem (V.R0 .x10 + BitVec.ofNat 64 0) = BitVec.ofNat 64 cap1) (hcap1 : cap1 < 2 ^ 64)
    (hp1 : M.getMem (V.R0 .x10 + BitVec.ofNat 64 (0 + 8)) = ptr1) (hb1 : BufH ptr1 (24 * cap1) P1)
    (hpull : FormVecsAtH M (V.R0 .x10 + BitVec.ofNat 64 24) f.pull (P2 ++ Eq))
    (hc2 : M.getMem (V.R0 .x10 + BitVec.ofNat 64 24) = BitVec.ofNat 64 cap2) (hcap2 : cap2 < 2 ^ 64)
    (hp2 : M.getMem (V.R0 .x10 + BitVec.ofNat 64 (24 + 8)) = ptr2) (hb2 : BufH ptr2 (24 * cap2) P2)
    (he1 : FormsV M 3#64 q1 3#64 [constantRust 1, npc, nfp] e1b)
    (he2 : FormsV M 3#64 q3 3#64 [constantRust 1, colRust 0 0, colRust 1 0] e2b)
    (hK1 : ∀ b ∈ Ep ++ e1b, b ∈ lv ∧ b ∉ P1 ∧ b ∉ P2 ∧
      ((V.R0 .x10).toNat + 48 ≤ b.addr ∨ b.stop ≤ (V.R0 .x10).toNat))
    (hK2 : ∀ b ∈ Eq ++ e2b, b ∈ lv ∧ b ∉ P1 ∧ b ∉ P2 ∧
      ((V.R0 .x10).toNat + 48 ≤ b.addr ∨ b.stop ≤ (V.R0 .x10).toNat))
    (hperm : (P1 ++ Ep ++ e1b ++ (P2 ++ Eq ++ e2b)).Perm (P1 ++ P2 ++ N ++ (ebs ++ nbs ++ fbs))) :
    At V 246 r M := by
  have hp := hO.hp
  have hL := hO.hL
  have hI := hO.toImg
  have hw := hO.win
  have hf := hO.fr
  have ha48 := hI.a48
  have hH := hP.heap
  have hτ := hH.2.2.2
  have hndB : (P1 ++ P2 ++ N).Nodup := hH.nodup.of_append_left
  have hP1B : ∀ b ∈ P1, b ∈ P1 ++ P2 ++ N := fun b hb => List.mem_append_left _ (List.mem_append_left _ hb)
  have hP2B : ∀ b ∈ P2, b ∈ P1 ++ P2 ++ N := fun b hb => List.mem_append_left _ (List.mem_append_right _ hb)
  have h12 : ∀ b ∈ P1, b ∉ P2 := fun b hb hb2 => List.disjoint_of_nodup_append hndB.of_append_left hb hb2
  obtain ⟨cp, -, -, hcp, -, hlep, hltp, -, -, -, -⟩ := Layout.VecAtH.arr hpush
  rw [show BitVec.ofNat 64 GenF.Layouts.Vec.cap = 0#64 from rfl, Layout.addN, hc1] at hcp
  have hcpe := ofNat_eq_of hcap1 hltp hcp
  subst hcpe
  have hsp16 : V.sp.toNat % 16 = 0 := by have := hO.al; omega
  have hstk : V.env.stackLimit.toNat + needG ≤ V.sp.toNat := by have := hO.stkG; omega
  have hg := hO.hgrow.siteHdr hO.hae (g := g) (lv := lv) hτ (a := V.R0 .x10 + 0#64) (cap := cap1)
    (ptr := ptr1.toNat) (s := 24) (n := max (2 * cap1) 4) (oldBlocks_eq24 hb1)
  have e0 := toNat_add_ofNat (a := V.R0 .x10) (k := 0) (by omega)
  have ec : memNat M (V.R0 .x10 + 0#64).toNat = cap1 := memNat_of hc1 hcap1
  have ep : memNat M ((V.R0 .x10 + 0#64).toNat + 8) = ptr1.toNat := by
    have e8 : BitVec.ofNat 64 ((V.R0 .x10 + 0#64).toNat + 8) = V.R0 .x10 + BitVec.ofNat 64 (0 + 8) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, e0, toNat_add_ofNat (a := V.R0 .x10) (k := 0 + 8) (by omega)]; omega
    unfold memNat; rw [e8, hp1]
  have e00 : (V.R0 .x10 + 0#64).toNat = (V.R0 .x10).toNat := by rw [BitVec.add_zero]
  have ec0 : memNat M (V.R0 .x10).toNat = cap1 := e00 ▸ ec
  have ep0 : memNat M ((V.R0 .x10).toNat + 8) = ptr1.toNat := e00 ▸ ep
  have hwin : WindowsH V.env V.sp M := (hw.callee (top' := V.sp) (by omega)).after hP.code
  have hok := hdrOk_side hI hH hP1B (.inl rfl) (sp := V.sp) (by omega)
  have hR := And.intro hP.hsp (And.intro h8 (And.intro h9 (And.intro h16 (And.intro h18 h20))))
  unfold At
  rv_introT hR
  rv_symTH hp stop [248] with [hL] using [hg]
  all_goals try exact hP.static
  all_goals try exact AllocAtS.intro hH.1
  all_goals try exact Auto.GrowHdr.intro (BitVec.add_zero _).symm ec0 ep0 rfl (congrArg (fun c => max (2 * c) 4) ec0)
  all_goals try exact hok.2
  all_goals try exact fun b hb => hH.memB (hP1B b hb)
  -- the grow's stop
  · intro fr st r' m' hs hacc
    have hfull : f.push.length = cap1 := ofNat_eq_of (by omega) hcap1 hc
    exact hO.hstop fr st r' m' (stop_push hs (by rw [← hfull]; omega)) hacc
  -- the push grown
  · have hfull : f.push.length = cap1 := ofNat_eq_of (by omega) hcap1 hc
    obtain ⟨q, nb, g', lv', hPB', hV1, hc1n, hp1n, hnb, hnc, hfr', hkeep, kall⟩ :=
      grow_cut hO hP (R := P2 ++ N) (List.perm_iff_count.2 fun x => by simp only [List.count_append]; omega)
        (o := 0) (.inl rfl) hpush hc1 hcap1 hp1 hb1 hfull
        (fun b hb => by obtain ⟨k1, k2, -, k4⟩ := hK1 b (List.mem_append_left _ hb); exact ⟨k1, k2, k4⟩)
        rfl hret1_14 hret1_15 (hret1_17.trans hP.code) hret1_16 hP.hsp hP.ks
    have kb : ∀ y : Word, ∀ b ∈ lv, b ∉ P1 → b.Mem y.toNat →
        ((V.R0 .x10).toNat + 48 ≤ b.addr ∨ b.stop ≤ (V.R0 .x10).toNat) → m1.getMem y = M.getMem y :=
      fun y b hb hb1 hm hap => kall y (.inl ⟨b, hb, hb1, hm, by simp only [Hole.Mem, Hole.stop] at hm hap; omega⟩)
    have kh : ∀ k, 16 ≤ k → k < 48 →
        m1.getMem (V.R0 .x10 + BitVec.ofNat 64 k) = M.getMem (V.R0 .x10 + BitVec.ofNat 64 k) := fun k h1 h2 => by
      have e := toNat_add_ofNat (a := V.R0 .x10) (k := k) (by omega)
      exact kall _ (.inr ⟨by omega, by omega, by omega, by omega⟩)
    have hpull' : FormVecsAtH m1 (V.R0 .x10 + BitVec.ofNat 64 24) f.pull (P2 ++ Eq) :=
      Multilinear.ExtendClaims.formVecs_move hpull
        (fun o ho _ => by rw [Layout.addN]; exact kh (24 + o) (by omega) (by omega))
        (fun y ⟨b, hb, hm⟩ => by
          rcases List.mem_append.1 hb with hb | hb
          · exact kb y b (hH.memB (hP2B b hb)) (fun h => h12 b h hb) hm (apartB hI hH (hP2B b hb))
          · obtain ⟨k1, k2, -, k4⟩ := hK2 b (List.mem_append_left _ hb)
            exact kb y b k1 k2 hm k4)
    have hk' : ∀ b ∈ lv, b ∉ P1 → b ∉ [nb] := fun b hb _ h => hfr' (List.mem_singleton.1 h ▸ hb)
    refine at124 hO (hPB'.perm (B' := [nb] ++ P2 ++ N)
        (List.perm_iff_count.2 fun x => by simp only [List.count_append]; omega) |>.regs rfl hP.ks)
      (by rw [← hfull]; omega)
      rfl rfl rfl rfl hV1 hc1n hnc hp1n hnb
      (by omega) hpull' ((kh 24 (by omega) (by omega)).trans hc2) hcap2 ((kh 32 (by omega) (by omega)).trans hp2)
      hb2 (he1.keepB fun y ⟨b, hb, hm⟩ => ?_) (he2.keepB fun y ⟨b, hb, hm⟩ => ?_) (fun b hb => ?_)
      (fun b hb => ?_) (perm_swap1 hperm)
    · obtain ⟨k1, k2, -, k4⟩ := hK1 b (List.mem_append_right _ hb); exact kb y b k1 k2 hm k4
    · obtain ⟨k1, k2, -, k4⟩ := hK2 b (List.mem_append_right _ hb); exact kb y b k1 k2 hm k4
    · obtain ⟨k1, k2, k3, k4⟩ := hK1 b hb; exact ⟨hkeep b k1 k2, hk' b k1 k2, k3, k4⟩
    · obtain ⟨k1, k2, k3, k4⟩ := hK2 b hb; exact ⟨hkeep b k1 k2, hk' b k1 k2, k3, k4⟩
  -- the push with room
  · have hroom1 : f.push.length < cap1 := by
      have hne : f.push.length ≠ cap1 := fun h => hc (by rw [h])
      omega
    exact at124 hO (hP.regs rfl hP.ks) (by omega) rfl rfl rfl rfl hpush hc1 hcap1 hp1 hb1 hroom1 hpull hc2 hcap2 hp2 hb2
      he1 he2 hK1 hK2 hperm

end Rv64mc.ProofF.Layout.StateDerived
