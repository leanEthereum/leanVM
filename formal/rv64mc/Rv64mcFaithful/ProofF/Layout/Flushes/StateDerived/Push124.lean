/-
  Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Push124

  **`state_derived`'s push of the first side** (labels 124 to 137, pc 248 to 275, and the pull's grow at labels 162 to
  165): the push's element stored with room (`side_mem` at offset 0); where the pull is full, `grow_one` on it
  (`grow_cut`); then the exit (`exit138`).

  ## Main results

  * `perm_swap`, `perm_mid`, `perm_mid'`: a cut's blocks reordered
  * `ofNat_eq_of`
  * `at124`: the push and the pull's grow
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Grow

namespace Rv64mc.ProofF.Layout.StateDerived

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Auto (AllocAtS)
open Rv64mc.GenF.Verifier.Layout.Flushes.StateDerived (Link tmpl)

/-- **A buffer block replaced** on both sides of a permutation. -/
theorem perm_swap {X Y W P Q R Z P' : List Hole} (h : (X ++ (P ++ Y ++ W)).Perm (Q ++ P ++ R ++ Z)) :
    (X ++ (P' ++ Y ++ W)).Perm (Q ++ P' ++ R ++ Z) := by
  rw [List.perm_iff_count] at h ⊢
  intro x
  have := h x
  simp only [List.count_append] at this ⊢
  omega

/-- A cut's middle blocks first. -/
theorem perm_mid {A B C : List Hole} : (A ++ B ++ C).Perm (B ++ (A ++ C)) := by
  rw [List.perm_iff_count]; intro x; simp only [List.count_append]; omega

/-- A cut's first blocks back in the middle. -/
theorem perm_mid' {A B C : List Hole} : (B ++ (A ++ C)).Perm (A ++ B ++ C) := perm_mid.symm

variable {V : Ent} {L : Link} {needC needG : Nat} {f : Flushes} {npc nfp : Form} {ebs nbs fbs : List Hole}

/-- **The word count `n` of a vector**, from two equal words `ofNat`. -/
theorem ofNat_eq_of {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option maxHeartbeats 400000 in -- one executor run with `grow_one`'s call, then the pushed `Flushes`' facts
set_option rv_sym.heap true in
/-- **The push of the first side** (label 124): its element stored with room, the pull grown where full, the exit. -/
theorem at124 (hO : Ok V L needC needG f npc nfp ebs nbs fbs) {D : Nat} {P1 P2 N Ep Eq e1b e2b : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hP : PB V D (P1 ++ P2 ++ N) r M g lv)
    (hD : D + pushP f.pull.length ≤ stateDerivedP f.push.length f.pull.length) {q1 q3 ptr1 ptr2 : Word}
    {cap1 cap2 : Nat}
    (h8 : r .x8 = V.R0 .x10) (h9 : r .x9 = BitVec.ofNat 64 f.push.length) (h18 : r .x18 = q3) (h20 : r .x20 = q1)
    (hpush : FormVecsAtH M (V.R0 .x10 + BitVec.ofNat 64 0) f.push (P1 ++ Ep))
    (hc1 : M.getMem (V.R0 .x10 + BitVec.ofNat 64 0) = BitVec.ofNat 64 cap1) (hcap1 : cap1 < 2 ^ 64)
    (hp1 : M.getMem (V.R0 .x10 + BitVec.ofNat 64 (0 + 8)) = ptr1) (hb1 : BufH ptr1 (24 * cap1) P1)
    (hroom1 : f.push.length < cap1)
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
    At V 248 r M := by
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
  -- the pull's length
  obtain ⟨cq, -, -, hcq, hlq, hleq, hltq, -, -, -, -⟩ := Layout.VecAtH.arr hpull
  rw [show BitVec.ofNat 64 GenF.Layouts.Vec.len = 16#64 from rfl, Layout.addN] at hlq
  rw [show BitVec.ofNat 64 GenF.Layouts.Vec.cap = 0#64 from rfl, BitVec.add_zero, hc2] at hcq
  have hcqe := ofNat_eq_of hcap2 hltq hcq
  subst hcqe
  have hl2 : M.getMem (V.R0 .x10 + 40#64) = BitVec.ofNat 64 f.pull.length := hlq
  -- the push's stores
  obtain ⟨hV1, hF1, hS1, hA1, hkp1⟩ := side_mem hI hH (o := 0) (.inl rfl) hpush hc1 hcap1 hp1 hb1 hroom1 hP1B he1
    (fun b hb => ⟨(hK1 b hb).1, (hK1 b hb).2.1, (hK1 b hb).2.2.2⟩)
  simp only [mem4, show (0 + 16 : Nat) = 16 from rfl] at hV1 hF1 hS1 hA1 hkp1
  have hp1' : M.getMem (V.R0 .x10 + 8#64) = ptr1 := hp1
  obtain ⟨M1, hM1⟩ : ∃ M1, M1 = (((M.setMem (ptr1 + (BitVec.ofNat 64 f.push.length <<< 4 +
      BitVec.ofNat 64 f.push.length <<< 3)) 3#64).setMem (ptr1 + (BitVec.ofNat 64 f.push.length <<< 4 +
      BitVec.ofNat 64 f.push.length <<< 3) + 8#64) q1).setMem (ptr1 + (BitVec.ofNat 64 f.push.length <<< 4 +
      BitVec.ofNat 64 f.push.length <<< 3) + 16#64) 3#64).setMem (V.R0 .x10 + 16#64)
      (BitVec.ofNat 64 f.push.length + 1#64) := ⟨_, rfl⟩
  rw [← hM1] at hV1 hF1 hS1 hA1 hkp1
  have e16 := toNat_add_ofNat (a := V.R0 .x10) (k := 16) (by omega)
  have kq : ∀ y : Word, ∀ b ∈ lv, b ∉ P1 → b.Mem y.toNat →
      ((V.R0 .x10).toNat + 48 ≤ b.addr ∨ b.stop ≤ (V.R0 .x10).toNat) → M1.getMem y = M.getMem y :=
    fun y b hb hb1 hm hap => hkp1 y (fun c hc hcm => by
        have hne : c ≠ b := fun e => hb1 (e ▸ hc)
        have := Layout.live_disj hH.1 (hH.memB (hP1B c hc)) hb hne
        unfold Disj at this; simp only [Hole.Mem, Hole.stop] at this hm hcm; omega)
      (fun he => by subst he; rw [e16] at hm; simp only [Hole.Mem, Hole.stop] at hm hap; omega)
  have kh : ∀ k, 24 ≤ k → k < 48 →
      M1.getMem (V.R0 .x10 + BitVec.ofNat 64 k) = M.getMem (V.R0 .x10 + BitVec.ofNat 64 k) := fun k h1 h2 => by
    have e := toNat_add_ofNat (a := V.R0 .x10) (k := k) (by omega)
    refine hkp1 _ (fun c hc hcm => ?_) (fun he => ?_)
    · have := apartB hI hH (hP1B c hc); rw [e] at hcm; simp only [Hole.Mem, Hole.stop] at hcm this; omega
    · have := congrArg BitVec.toNat he; rw [e, e16] at this; omega
  have hpull1 : FormVecsAtH M1 (V.R0 .x10 + BitVec.ofNat 64 24) f.pull (P2 ++ Eq) :=
    Multilinear.ExtendClaims.formVecs_move hpull
      (fun o ho _ => by rw [Layout.addN]; exact kh (24 + o) (by omega) (by omega))
      (fun y ⟨b, hb, hm⟩ => by
        rcases List.mem_append.1 hb with hb | hb
        · exact kq y b (hH.memB (hP2B b hb)) (fun h => h12 b h hb) hm (apartB hI hH (hP2B b hb))
        · obtain ⟨k1, k2, -, k4⟩ := hK2 b (List.mem_append_left _ hb)
          exact kq y b k1 k2 hm k4)
  have hc2' : M1.getMem (V.R0 .x10 + 24#64) = BitVec.ofNat 64 cap2 :=
    (kh 24 (by omega) (by omega)).trans hc2
  have hp2' : M1.getMem (V.R0 .x10 + 32#64) = ptr2 := (kh 32 (by omega) (by omega)).trans hp2
  have he2' : FormsV M1 3#64 q3 3#64 [constantRust 1, colRust 0 0, colRust 1 0] e2b :=
    he2.keepB fun y ⟨b, hb, hm⟩ => by
      obtain ⟨k1, k2, -, k4⟩ := hK2 b (List.mem_append_right _ hb)
      exact kq y b k1 k2 hm k4
  have hcode1 : M1.code = M.code := by rw [hM1]; simp only [MachineState.code_setMem]
  have hPB1 : PB V D (P1 ++ P2 ++ N) r M1 g lv := PB.store hO hP hF1 hS1 hA1 (fun y h1 h2 => hkp1 y
    (fun c hc hcm => by
      have := blk_img hO.hae hH.1 (hH.memB (hP1B c hc)); simp only [Hole.Mem, Hole.stop] at hcm; omega)
    (fun he => by
      have := (hdr_word hI (k := 16) (by omega) e16).1
      rw [← he] at this; omega)) hcode1 hP.hsp hP.ks
  have hK1' : ∀ b ∈ P1 ++ Ep ++ e1b, b ∈ lv ∧ b ∉ P2 ∧
      ((V.R0 .x10).toNat + 48 ≤ b.addr ∨ b.stop ≤ (V.R0 .x10).toNat) := fun b hb => by
    rcases List.mem_append.1 hb with hb | hb
    · rcases List.mem_append.1 hb with hb | hb
      · exact ⟨hH.memB (hP1B b hb), h12 b hb, apartB hI hH (hP1B b hb)⟩
      · obtain ⟨k1, -, k3, k4⟩ := hK1 b (List.mem_append_left _ hb); exact ⟨k1, k3, k4⟩
    · obtain ⟨k1, -, k3, k4⟩ := hK1 b (List.mem_append_right _ hb); exact ⟨k1, k3, k4⟩
  have hK2' : ∀ b ∈ Eq ++ e2b, b ∈ lv ∧ b ∉ P2 ∧
      ((V.R0 .x10).toNat + 48 ≤ b.addr ∨ b.stop ≤ (V.R0 .x10).toNat) := fun b hb => by
    obtain ⟨k1, -, k3, k4⟩ := hK2 b hb; exact ⟨k1, k3, k4⟩
  -- the stores' windows
  obtain ⟨bp, rfl, hpa, hps⟩ : ∃ bp, P1 = [bp] ∧ bp.addr = ptr1.toNat ∧ bp.size = alignSize (24 * cap1) := by
    rcases hb1 with ⟨h0, -⟩ | ⟨-, bp, rfl, h1, h2⟩
    · omega
    · exact ⟨bp, rfl, h1, h2⟩
  have hbp := blk_img hO.hae hH.1 (hH.memB (hP1B bp (List.mem_singleton_self _)))
  have hla := le_alignSize (24 * cap1)
  have hs : ptr1 + (BitVec.ofNat 64 f.push.length <<< 4 + BitVec.ofNat 64 f.push.length <<< 3) =
      ptr1 + BitVec.ofNat 64 (24 * f.push.length) := by rw [shl24_eq]
  have es : ∀ k, k < 24 → (ptr1 + (BitVec.ofNat 64 f.push.length <<< 4 + BitVec.ofNat 64 f.push.length <<< 3) +
      BitVec.ofNat 64 k).toNat = ptr1.toNat + 24 * f.push.length + k := fun k hk => by
    rw [hs, Layout.addN, toNat_add_ofNat (a := ptr1) (k := 24 * f.push.length + k) (by omega), Nat.add_assoc]
  have ws : ∀ k, k < 24 → k % 8 = 0 →
      inWindow (ptr1 + (BitVec.ofNat 64 f.push.length <<< 4 + BitVec.ofNat 64 f.push.length <<< 3) +
        BitVec.ofNat 64 k) 8 = true ∧
      (ptr1 + (BitVec.ofNat 64 f.push.length <<< 4 + BitVec.ofNat 64 f.push.length <<< 3) +
        BitVec.ofNat 64 k).toNat % 8 = 0 := fun k hk h8 => by
    have e := es k hk
    refine ⟨hw.heapObj (by rw [e]; omega) (by rw [e, hO.hae]; simp only [AllocEnv.image]; omega), by rw [e]; omega⟩
  have ws0 := ws 0 (by omega) rfl
  simp only [BitVec.add_zero] at ws0
  have ws8 := ws 8 (by omega) rfl
  have ws16 := ws 16 (by omega) rfl
  have wh8 := hdr_win hO (k := 8) (by omega)
  have wh16 := hdr_win hO (k := 16) (by omega)
  have wh24 := hdr_win hO (k := 24) (by omega)
  have wh40 := hdr_win hO (k := 40) (by omega)
  have hsp16 : V.sp.toNat % 16 = 0 := by have := hO.al; omega
  have hstk : V.env.stackLimit.toNat + needG ≤ V.sp.toNat := by have := hO.stkG; omega
  have hg := hO.hgrow.siteHdr hO.hae (g := g) (lv := lv) hτ (a := V.R0 .x10 + 24#64) (cap := cap2)
    (ptr := ptr2.toNat) (s := 24) (n := max (2 * cap2) 4) (oldBlocks_eq24 hb2)
  have e24 := toNat_add_ofNat (a := V.R0 .x10) (k := 24) (by omega)
  have ec : memNat M1 (V.R0 .x10 + 24#64).toNat = cap2 := memNat_of hc2' hcap2
  have ep : memNat M1 ((V.R0 .x10 + 24#64).toNat + 8) = ptr2.toNat := by
    have e32 : BitVec.ofNat 64 ((V.R0 .x10 + 24#64).toNat + 8) = V.R0 .x10 + 32#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, e24, toNat_add_ofNat (a := V.R0 .x10) (k := 32) (by omega)]; omega
    unfold memNat; rw [e32, hp2']
  have hA1S := AllocAtS.intro hA1
  have hwin : WindowsH V.env V.sp M1 := (hw.callee (top' := V.sp) (by omega)).after (hcode1.trans hP.code)
  have hok := hdrOk_side hI hPB1.heap hP2B (.inr rfl) (sp := V.sp) (by omega)
  have hR := And.intro hP.hsp (And.intro h8 (And.intro h9 (And.intro h18 h20)))
  unfold At
  rv_introT hR
  rv_symTH hp stop [276] with [hL] using [hg]
  all_goals try rw [hp1']
  all_goals try rw [← hM1]
  all_goals try with_reducible first
    | exact ws0.1 | exact ws0.2 | exact ws8.1 | exact ws8.2 | exact ws16.1 | exact ws16.2
    | exact wh8 | exact wh16 | exact wh24 | exact wh40 | exact hstk | exact hA1S
    | exact hw.noCodeAt_of_code hP.code ws0.1 (by decide)
    | exact hw.noCodeAt_of_code (by simp only [MachineState.code_setMem, hP.code]) ws8.1 (by decide)
    | exact hw.noCodeAt_of_code (by simp only [MachineState.code_setMem, hP.code]) ws16.1 (by decide)
    | exact hw.noCodeAt_of_code (by simp only [MachineState.code_setMem, hP.code]) wh16 (by decide)
    | exact hPB1.static
    | exact fun b hb => hH.memB (hP2B b hb)
  all_goals try exact hsp16
  all_goals try exact hwin
  all_goals try exact hok.2
  all_goals try exact hok
  all_goals try exact Auto.GrowHdr.intro rfl ec ep rfl (congrArg (fun c => max (2 * c) 4) ec)
  -- the grow's stop
  · intro fr st r' m' hs hacc
    have hfull : f.pull.length = cap2 := ofNat_eq_of (by omega) hcap2 (hl2.symm.trans (hc.trans hc2))
    exact hO.hstop fr st r' m' (stop_push hs (by rw [← hfull]; exact hD)) hacc
  -- the pull grown
  · have hfull : f.pull.length = cap2 := ofNat_eq_of (by omega) hcap2 (hl2.symm.trans (hc.trans hc2))
    rw [hp1', ← hM1] at hret1_14 hret1_16 hret1_17
    obtain ⟨q, nb, g', lv', hPB', hV2, hc2n, hp2n, hnb, hnc, hfr', hkeep, kall⟩ :=
      grow_cut hO hPB1 (perm_mid (A := [bp])) (o := 24) (.inr rfl) hpull1 hc2' hcap2 hp2' hb2 hfull
        (fun b hb => by obtain ⟨k1, -, k3, k4⟩ := hK2 b (List.mem_append_left _ hb); exact ⟨k1, k3, k4⟩)
        rfl hret1_14 hret1_15 (hret1_17.trans hcode1 |>.trans hP.code) hret1_16 hP.hsp hP.ks
    have kb : ∀ y : Word, ∀ b ∈ lv, b ∉ P2 → b.Mem y.toNat →
        ((V.R0 .x10).toNat + 48 ≤ b.addr ∨ b.stop ≤ (V.R0 .x10).toNat) → m1.getMem y = M1.getMem y :=
      fun y b hb hb2 hm hap => kall y (.inl ⟨b, hb, hb2, hm, by simp only [Hole.Mem, Hole.stop] at hm hap; omega⟩)
    have hpush2 : FormVecsAtH m1 (V.R0 .x10 + BitVec.ofNat 64 0) (f.push ++ [[constantRust 1, npc, nfp]])
        ([bp] ++ Ep ++ e1b) :=
      Multilinear.ExtendClaims.formVecs_move hV1
        (fun o ho _ => by
          have e := toNat_add_ofNat (a := V.R0 .x10) (k := 0 + o) (by omega)
          rw [Layout.addN]; exact kall _ (.inr ⟨by omega, by omega, by omega, by omega⟩))
        (fun y ⟨b, hb, hm⟩ => by obtain ⟨k1, k2, k3⟩ := hK1' b hb; exact kb y b k1 k2 hm k3)
    refine exit138 hO ((hPB'.perm perm_mid').regs rfl hP.ks) (by rw [← hfull]; exact hD) rfl rfl rfl hl2 hpush2
      hV2 hc2n hnc hp2n hnb (by omega)
      (he2'.keepB fun y ⟨b, hb, hm⟩ => by
        obtain ⟨k1, -, k3, k4⟩ := hK2 b (List.mem_append_right _ hb); exact kb y b k1 k3 hm k4)
      (fun b hb => ?_) (fun b hb => ?_) (perm_swap hperm)
    · obtain ⟨k1, k3, k4⟩ := hK2' b hb
      exact ⟨hkeep b k1 k3, fun h => hfr' (List.mem_singleton.1 h ▸ k1), k4⟩
    · obtain ⟨k1, k3, k4⟩ := hK1' b hb
      exact ⟨hkeep b k1 k3, fun h => hfr' (List.mem_singleton.1 h ▸ k1), k4⟩
  -- the pull with room
  · have hroom2 : f.pull.length < cap2 := by
      have hne : f.pull.length ≠ cap2 := fun h => hc (by rw [hl2, h, ← hc2])
      omega
    exact exit138 hO (hPB1.regs rfl hP.ks) (by omega) rfl rfl rfl hl2 hV1 hpull1 hc2' hcap2 hp2' hb2 hroom2 he2'
      hK2' hK1' hperm

end Rv64mc.ProofF.Layout.StateDerived
