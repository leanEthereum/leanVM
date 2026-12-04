/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Counted.Push

  **`counted`'s pushes** (labels 130 to 148, pc 260 to 297, and the grows at labels 175 to 182): the push's side
  grown where full (`at130`, `grow_one` through `grow_core`), the `Vec<Form>` in the frame at `sp` pushed with room
  (`side_mem` at offset 0), the pull grown where full (`at133`), then the exit (`at149`).

  ## Main definitions

  * `SlotV`: a `Vec<Form>` whose header is the frame's words at `sp + o`

  ## Main results

  * `slotV_keep`, `at133`, `at130`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Counted.Exit

namespace Rv64mc.ProofF.Layout.Counted

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Auto (AllocAtS)
open Rv64mc.ProofF.Layout (InBlocks)
open Rv64mc.ProofF.Layout.StateDerived (Ent At Stops HA Img blk_img side_mem mem4 shl24_eq hdr_word apartB FormsV
  grow_core hdrOk_side stop_push memNat_of oldBlocks_eq24 ofNat_eq_of perm_swap perm_swap1 perm_mid perm_mid')
open Rv64mc.GenF.Verifier.Layout.Flushes.Counted (Link tmpl)

/-- **A `Vec<Form>` whose header is the frame's three words at `sp + o`**, holding `xs` and owning `bs`. -/
abbrev SlotV (V : Ent) (M : MachineState) (o : Nat) (xs : List Form) (bs : List Hole) : Prop :=
  FormsV M (M.getMem (spC V + BitVec.ofNat 64 o)) (M.getMem (spC V + BitVec.ofNat 64 (o + 8)))
    (M.getMem (spC V + BitVec.ofNat 64 (o + 16))) xs bs

variable {V : Ent} {L : Link} {nK nD nC nG : Nat} {A : Args}

/-- **A frame's `Vec<Form>` kept** by a memory agreeing on the frame and on its blocks. -/
theorem slotV_keep (hO : Ok V L nK nD nC nG A) {M M' : MachineState} {o : Nat} (ho : o + 24 ≤ 0xd0)
    {xs : List Form} {bs : List Hole} (h : SlotV V M o xs bs)
    (hk : ∀ y : Word, (spC V).toNat ≤ y.toNat → y.toNat < V.top.toNat → M'.getMem y = M.getMem y)
    (hb : ∀ y : Word, InBlocks bs y → M'.getMem y = M.getMem y) : SlotV V M' o xs bs := by
  have hf := hO.fr
  have e : ∀ k, k < 24 → M'.getMem (spC V + BitVec.ofNat 64 (o + k)) = M.getMem (spC V + BitVec.ofNat 64 (o + k)) :=
    fun k hk' => by have := slC_toNat hO (o := o + k) (by omega); exact hk _ (by omega) (by omega)
  have e0 := e 0 (by omega)
  simp only [Nat.add_zero] at e0
  unfold SlotV
  rw [e0, e 8 (by omega), e 16 (by omega)]
  exact h.keepB hb

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option maxHeartbeats 400000 in -- one executor run with the push's three stores, then the pull's grow
set_option rv_sym.heap true in
/-- **The push of the first side** (label 133): the frame's `Vec<Form>` stored with room, the pull grown where full,
the exit. -/
theorem at133 (hO : Ok V L nK nD nC nG A) {D : Nat} {P1 P2 N Ep Eq e1b e2b : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hP : PC V D (P1 ++ P2 ++ N) r M g lv)
    (hD : D + pushP A.f.pull.length ≤ PK V A) {ptr1 ptr2 : Word} {cap1 cap2 : Nat}
    (h8 : r .x8 = V.R0 .x10) (h18 : r .x18 = BitVec.ofNat 64 A.f.push.length)
    (hpush : FormVecsAtH M (V.R0 .x10 + BitVec.ofNat 64 0) A.f.push (P1 ++ Ep))
    (hc1 : M.getMem (V.R0 .x10 + BitVec.ofNat 64 0) = BitVec.ofNat 64 cap1) (hcap1 : cap1 < 2 ^ 64)
    (hp1 : M.getMem (V.R0 .x10 + BitVec.ofNat 64 (0 + 8)) = ptr1) (hb1 : BufH ptr1 (24 * cap1) P1)
    (hroom1 : A.f.push.length < cap1)
    (hpull : FormVecsAtH M (V.R0 .x10 + BitVec.ofNat 64 24) A.f.pull (P2 ++ Eq))
    (hc2 : M.getMem (V.R0 .x10 + BitVec.ofNat 64 24) = BitVec.ofNat 64 cap2) (hcap2 : cap2 < 2 ^ 64)
    (hp2 : M.getMem (V.R0 .x10 + BitVec.ofNat 64 (24 + 8)) = ptr2) (hb2 : BufH ptr2 (24 * cap2) P2)
    (he1 : SlotV V M 0 (A.pre ++ [A.counter] ++ A.suffix) e1b)
    (he2 : SlotV V M 24 (A.pre ++ [colRust (cntC V) 0] ++ A.suffix) e2b)
    (hK1 : ∀ b ∈ Ep ++ e1b, b ∈ lv ∧ b ∉ P1 ∧ b ∉ P2 ∧
      ((V.R0 .x10).toNat + 48 ≤ b.addr ∨ b.stop ≤ (V.R0 .x10).toNat))
    (hK2 : ∀ b ∈ Eq ++ e2b, b ∈ lv ∧ b ∉ P1 ∧ b ∉ P2 ∧
      ((V.R0 .x10).toNat + 48 ≤ b.addr ∨ b.stop ≤ (V.R0 .x10).toNat))
    (hperm : (P1 ++ Ep ++ e1b ++ (P2 ++ Eq ++ e2b)).Perm (P1 ++ P2 ++ N ++ A.ebs)) :
    At V 266 r M := by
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
  have hl2 : M.getMem (V.R0 .x10 + 40#64) = BitVec.ofNat 64 A.f.pull.length := hlq
  -- the push's stores
  have he1' : FormsV M (M.getMem (spC V)) (M.getMem (spC V + 8#64)) (M.getMem (spC V + 16#64))
      (A.pre ++ [A.counter] ++ A.suffix) e1b := by
    unfold SlotV at he1; rw [show spC V + BitVec.ofNat 64 0 = spC V from BitVec.add_zero _] at he1; exact he1
  obtain ⟨hV1, hF1, hS1, hA1, hkp1⟩ := side_mem hI hH (o := 0) (.inl rfl) hpush hc1 hcap1 hp1 hb1 hroom1 hP1B he1'
    (fun b hb => ⟨(hK1 b hb).1, (hK1 b hb).2.1, (hK1 b hb).2.2.2⟩)
  simp only [mem4, show (0 + 16 : Nat) = 16 from rfl] at hV1 hF1 hS1 hA1 hkp1
  have hp1' : M.getMem (V.R0 .x10 + 8#64) = ptr1 := hp1
  obtain ⟨M1, hM1⟩ : ∃ M1, M1 = (((M.setMem (ptr1 + (BitVec.ofNat 64 A.f.push.length <<< 4 +
      BitVec.ofNat 64 A.f.push.length <<< 3)) (M.getMem (spC V))).setMem
      (ptr1 + (BitVec.ofNat 64 A.f.push.length <<< 4 + BitVec.ofNat 64 A.f.push.length <<< 3) + 8#64)
      (M.getMem (spC V + 8#64))).setMem (ptr1 + (BitVec.ofNat 64 A.f.push.length <<< 4 +
      BitVec.ofNat 64 A.f.push.length <<< 3) + 16#64) (M.getMem (spC V + 16#64))).setMem
      (V.R0 .x10 + 16#64) (BitVec.ofNat 64 A.f.push.length + 1#64) := ⟨_, rfl⟩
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
  have kfr : ∀ y : Word, (spC V).toNat ≤ y.toNat → y.toNat < V.top.toNat → M1.getMem y = M.getMem y :=
    fun y h1 h2 => hkp1 y
      (fun c hc hcm => by
        have := blk_img hO.hae hH.1 (hH.memB (hP1B c hc)); simp only [Hole.Mem, Hole.stop] at hcm; omega)
      (fun he => by
        have := (hdr_word hI (k := 16) (by omega) e16).1
        rw [← he] at this; omega)
  have hpull1 : FormVecsAtH M1 (V.R0 .x10 + BitVec.ofNat 64 24) A.f.pull (P2 ++ Eq) :=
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
  have he2' : SlotV V M1 24 (A.pre ++ [colRust (cntC V) 0] ++ A.suffix) e2b :=
    slotV_keep hO (by omega) he2 kfr fun y ⟨b, hb, hm⟩ => by
      obtain ⟨k1, k2, -, k4⟩ := hK2 b (List.mem_append_right _ hb)
      exact kq y b k1 k2 hm k4
  have hcode1 : M1.code = M.code := by rw [hM1]; simp only [MachineState.code_setMem]
  have hPC1 : PC V D (P1 ++ P2 ++ N) r M1 g lv := PC.store hO hP hF1 hS1 hA1 kfr hcode1 hP.hsp hP.ks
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
  have hs : ptr1 + (BitVec.ofNat 64 A.f.push.length <<< 4 + BitVec.ofNat 64 A.f.push.length <<< 3) =
      ptr1 + BitVec.ofNat 64 (24 * A.f.push.length) := by rw [shl24_eq]
  have es : ∀ k, k < 24 → (ptr1 + (BitVec.ofNat 64 A.f.push.length <<< 4 +
      BitVec.ofNat 64 A.f.push.length <<< 3) + BitVec.ofNat 64 k).toNat = ptr1.toNat + 24 * A.f.push.length + k :=
    fun k hk => by
      rw [hs, Layout.addN, toNat_add_ofNat (a := ptr1) (k := 24 * A.f.push.length + k) (by omega), Nat.add_assoc]
  have ws : ∀ k, k < 24 → k % 8 = 0 →
      inWindow (ptr1 + (BitVec.ofNat 64 A.f.push.length <<< 4 + BitVec.ofNat 64 A.f.push.length <<< 3) +
        BitVec.ofNat 64 k) 8 = true ∧
      (ptr1 + (BitVec.ofNat 64 A.f.push.length <<< 4 + BitVec.ofNat 64 A.f.push.length <<< 3) +
        BitVec.ofNat 64 k).toNat % 8 = 0 := fun k hk h8 => by
    have e := es k hk
    refine ⟨hw.heapObj (by rw [e]; omega) (by rw [e, hO.hae]; simp only [AllocEnv.image]; omega), by rw [e]; omega⟩
  have ws0 := ws 0 (by omega) rfl
  simp only [BitVec.add_zero] at ws0
  have ws8 := ws 8 (by omega) rfl
  have ws16 := ws 16 (by omega) rfl
  have wh8 := hdrC_win hO (k := 8) (by omega)
  have wh16 := hdrC_win hO (k := 16) (by omega)
  have wh24 := hdrC_win hO (k := 24) (by omega)
  have wh40 := hdrC_win hO (k := 40) (by omega)
  have hsp16 : (spC V).toNat % 16 = 0 := by have := hO.al; omega
  have hstk : V.env.stackLimit.toNat + nG ≤ (spC V).toNat := by have := hO.stkG; omega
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
  have hwin : WindowsH V.env (spC V) M1 := (hw.callee (top' := spC V) (by omega)).after (hcode1.trans hP.code)
  have hok := hdrOk_side hI hPC1.heap hP2B (.inr rfl) (sp := spC V) (by omega)
  have hR := And.intro hP.hsp (And.intro h8 h18)
  unfold At
  rv_introT hR
  rv_symTH hp stop [298] with [hL] using [hg]
  all_goals try rw [hp1']
  all_goals try rw [← hM1]
  all_goals try with_reducible first
    | exact ws0.1 | exact ws0.2 | exact ws8.1 | exact ws8.2 | exact ws16.1 | exact ws16.2
    | exact wh8 | exact wh16 | exact wh24 | exact wh40 | exact hstk | exact hA1S
    | exact slC_win hO (by omega) | exact slC_al hO (by omega) (by omega)
    | exact hw.noCodeAt_of_code hP.code ws0.1 (by decide)
    | exact hw.noCodeAt_of_code (by simp only [MachineState.code_setMem, hP.code]) ws8.1 (by decide)
    | exact hw.noCodeAt_of_code (by simp only [MachineState.code_setMem, hP.code]) ws16.1 (by decide)
    | exact hw.noCodeAt_of_code (by simp only [MachineState.code_setMem, hP.code]) wh16 (by decide)
    | exact hPC1.static
    | exact fun b hb => hH.memB (hP2B b hb)
  all_goals try exact hsp16
  all_goals try exact hwin
  all_goals try exact hok.2
  all_goals try exact hok
  all_goals try exact Auto.GrowHdr.intro rfl ec ep rfl (congrArg (fun c => max (2 * c) 4) ec)
  -- the grow's stop
  · intro fr st r' m' hs hacc
    have hfull : A.f.pull.length = cap2 := ofNat_eq_of (by omega) hcap2 (hl2.symm.trans (hc.trans hc2))
    exact hO.hstop fr st r' m' (stop_push hs (by rw [← hfull]; exact hD)) hacc
  -- the pull grown
  · have hfull : A.f.pull.length = cap2 := ofNat_eq_of (by omega) hcap2 (hl2.symm.trans (hc.trans hc2))
    rw [hp1', ← hM1] at hret1_14 hret1_16 hret1_17
    obtain ⟨q, nb, g', lv', hH', hF', hkf, hV2, hc2n, hp2n, hnb, hnc, hfr', hkeep, kall⟩ :=
      grow_core hI hPC1.heap hPC1.frame (perm_mid (A := [bp])) (o := 24) (.inr rfl) hpull1 hc2' hcap2 hp2' hb2 hfull
        (fun b hb => by obtain ⟨k1, -, k3, k4⟩ := hK2 b (List.mem_append_left _ hb); exact ⟨k1, k3, k4⟩)
        (sp := spC V) ⟨by omega, by omega⟩ rfl hret1_14 hret1_16
    have hPC' : PC V (D + pushP cap2) ([nb] ++ ([bp] ++ N)) r m1 g' lv' :=
      ⟨hP.hsp, savedC_keep hO hPC1.saved hkf, hP.ks, hH', hF', hret1_15, hret1_17.trans hcode1 |>.trans hP.code⟩
    have kb : ∀ y : Word, ∀ b ∈ lv, b ∉ P2 → b.Mem y.toNat →
        ((V.R0 .x10).toNat + 48 ≤ b.addr ∨ b.stop ≤ (V.R0 .x10).toNat) → m1.getMem y = M1.getMem y :=
      fun y b hb hb2 hm hap => kall y (.inl ⟨b, hb, hb2, hm, by simp only [Hole.Mem, Hole.stop] at hm hap; omega⟩)
    have hpush2 : FormVecsAtH m1 (V.R0 .x10 + BitVec.ofNat 64 0)
        (A.f.push ++ [A.pre ++ [A.counter] ++ A.suffix]) ([bp] ++ Ep ++ e1b) :=
      Multilinear.ExtendClaims.formVecs_move hV1
        (fun o ho _ => by
          have e := toNat_add_ofNat (a := V.R0 .x10) (k := 0 + o) (by omega)
          rw [Layout.addN]; exact kall _ (.inr ⟨by omega, by omega, by omega, by omega⟩))
        (fun y ⟨b, hb, hm⟩ => by obtain ⟨k1, k2, k3⟩ := hK1' b hb; exact kb y b k1 k2 hm k3)
    refine at149 hO ((hPC'.perm perm_mid').regs rfl hP.ks) (by rw [← hfull]; exact hD) rfl hl2 hpush2
      hV2 hc2n hnc hp2n hnb (by omega)
      (slotV_keep hO (by omega) he2' hkf fun y ⟨b, hb, hm⟩ => by
        obtain ⟨k1, -, k3, k4⟩ := hK2 b (List.mem_append_right _ hb); exact kb y b k1 k3 hm k4)
      (fun b hb => ?_) (fun b hb => ?_) (perm_swap hperm)
    · obtain ⟨k1, k3, k4⟩ := hK2' b hb
      exact ⟨hkeep b k1 k3, fun h => hfr' (List.mem_singleton.1 h ▸ k1), k4⟩
    · obtain ⟨k1, k3, k4⟩ := hK1' b hb
      exact ⟨hkeep b k1 k3, fun h => hfr' (List.mem_singleton.1 h ▸ k1), k4⟩
  -- the pull with room
  · have hroom2 : A.f.pull.length < cap2 := by
      have hne : A.f.pull.length ≠ cap2 := fun h => hc (by rw [hl2, h, ← hc2])
      omega
    exact at149 hO (hPC1.regs rfl hP.ks) (by omega) rfl hl2 hV1 hpull1 hc2' hcap2 hp2' hb2 hroom2 he2'
      hK2' hK1' hperm

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **The push's side grown where full** (label 130), then the push. -/
theorem at130 (hO : Ok V L nK nD nC nG A) {D : Nat} {P1 P2 N Ep Eq e1b e2b : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hP : PC V D (P1 ++ P2 ++ N) r M g lv)
    (hD : D + pushP A.f.push.length + pushP A.f.pull.length ≤ PK V A) {ptr1 ptr2 : Word} {cap1 cap2 : Nat}
    (h8 : r .x8 = V.R0 .x10)
    (hpush : FormVecsAtH M (V.R0 .x10 + BitVec.ofNat 64 0) A.f.push (P1 ++ Ep))
    (hc1 : M.getMem (V.R0 .x10 + BitVec.ofNat 64 0) = BitVec.ofNat 64 cap1) (hcap1 : cap1 < 2 ^ 64)
    (hp1 : M.getMem (V.R0 .x10 + BitVec.ofNat 64 (0 + 8)) = ptr1) (hb1 : BufH ptr1 (24 * cap1) P1)
    (hpull : FormVecsAtH M (V.R0 .x10 + BitVec.ofNat 64 24) A.f.pull (P2 ++ Eq))
    (hc2 : M.getMem (V.R0 .x10 + BitVec.ofNat 64 24) = BitVec.ofNat 64 cap2) (hcap2 : cap2 < 2 ^ 64)
    (hp2 : M.getMem (V.R0 .x10 + BitVec.ofNat 64 (24 + 8)) = ptr2) (hb2 : BufH ptr2 (24 * cap2) P2)
    (he1 : SlotV V M 0 (A.pre ++ [A.counter] ++ A.suffix) e1b)
    (he2 : SlotV V M 24 (A.pre ++ [colRust (cntC V) 0] ++ A.suffix) e2b)
    (hK1 : ∀ b ∈ Ep ++ e1b, b ∈ lv ∧ b ∉ P1 ∧ b ∉ P2 ∧
      ((V.R0 .x10).toNat + 48 ≤ b.addr ∨ b.stop ≤ (V.R0 .x10).toNat))
    (hK2 : ∀ b ∈ Eq ++ e2b, b ∈ lv ∧ b ∉ P1 ∧ b ∉ P2 ∧
      ((V.R0 .x10).toNat + 48 ≤ b.addr ∨ b.stop ≤ (V.R0 .x10).toNat))
    (hperm : (P1 ++ Ep ++ e1b ++ (P2 ++ Eq ++ e2b)).Perm (P1 ++ P2 ++ N ++ A.ebs)) :
    At V 260 r M := by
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
  obtain ⟨cp, -, -, hcp, hlp, hlep, hltp, -, -, -, -⟩ := Layout.VecAtH.arr hpush
  rw [show BitVec.ofNat 64 GenF.Layouts.Vec.cap = 0#64 from rfl, Layout.addN, hc1] at hcp
  rw [show BitVec.ofNat 64 GenF.Layouts.Vec.len = 16#64 from rfl, Layout.addN] at hlp
  have hcpe := ofNat_eq_of hcap1 hltp hcp
  subst hcpe
  have hl1 : M.getMem (V.R0 .x10 + 16#64) = BitVec.ofNat 64 A.f.push.length := hlp
  have hc1' : M.getMem (V.R0 .x10) = BitVec.ofNat 64 cap1 := by
    rw [← hc1, show V.R0 .x10 + BitVec.ofNat 64 0 = V.R0 .x10 from BitVec.add_zero _]
  have hsp16 : (spC V).toNat % 16 = 0 := by have := hO.al; omega
  have hstk : V.env.stackLimit.toNat + nG ≤ (spC V).toNat := by have := hO.stkG; omega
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
  have hwin : WindowsH V.env (spC V) M := (hw.callee (top' := spC V) (by omega)).after hP.code
  have hok := hdrOk_side hI hH hP1B (.inl rfl) (sp := spC V) (by omega)
  have wh0 := hdrC_win hO (k := 0) (by omega)
  rw [show V.R0 .x10 + BitVec.ofNat 64 0 = V.R0 .x10 from BitVec.add_zero _] at wh0
  have wh16 := hdrC_win hO (k := 16) (by omega)
  have hR := And.intro hP.hsp h8
  unfold At
  rv_introT hR
  rv_symTH hp stop [266] with [hL] using [hg]
  all_goals try with_reducible first | exact wh0 | exact wh16
  all_goals try exact hP.static
  all_goals try exact AllocAtS.intro hH.1
  all_goals try exact Auto.GrowHdr.intro (BitVec.add_zero _).symm ec0 ep0 rfl (congrArg (fun c => max (2 * c) 4) ec0)
  all_goals try exact hok.2
  all_goals try exact hsp16
  all_goals try exact hwin
  all_goals try exact hstk
  all_goals try exact fun b hb => hH.memB (hP1B b hb)
  -- the grow's stop
  · intro fr st r' m' hs hacc
    have hfull : A.f.push.length = cap1 := ofNat_eq_of (by omega) hcap1 (hl1.symm.trans (hc.trans hc1'))
    exact hO.hstop fr st r' m' (stop_push hs (by rw [← hfull]; omega)) hacc
  -- the push grown
  · have hfull : A.f.push.length = cap1 := ofNat_eq_of (by omega) hcap1 (hl1.symm.trans (hc.trans hc1'))
    obtain ⟨q, nb, g', lv', hH', hF', hkf, hV1, hc1n, hp1n, hnb, hnc, hfr', hkeep, kall⟩ :=
      grow_core hI hH hP.frame (R := P2 ++ N) (List.perm_iff_count.2 fun x => by simp only [List.count_append]; omega)
        (o := 0) (.inl rfl) hpush hc1 hcap1 hp1 hb1 hfull
        (fun b hb => by obtain ⟨k1, k2, -, k4⟩ := hK1 b (List.mem_append_left _ hb); exact ⟨k1, k2, k4⟩)
        (sp := spC V) ⟨by omega, by omega⟩ rfl hret1_14 hret1_16
    have hPC' : PC V (D + pushP cap1) ([nb] ++ (P2 ++ N)) r m1 g' lv' :=
      ⟨hP.hsp, savedC_keep hO hP.saved hkf, hP.ks, hH', hF', hret1_15, hret1_17.trans hP.code⟩
    have kb : ∀ y : Word, ∀ b ∈ lv, b ∉ P1 → b.Mem y.toNat →
        ((V.R0 .x10).toNat + 48 ≤ b.addr ∨ b.stop ≤ (V.R0 .x10).toNat) → m1.getMem y = M.getMem y :=
      fun y b hb hb1 hm hap => kall y (.inl ⟨b, hb, hb1, hm, by simp only [Hole.Mem, Hole.stop] at hm hap; omega⟩)
    have kh : ∀ k, 16 ≤ k → k < 48 →
        m1.getMem (V.R0 .x10 + BitVec.ofNat 64 k) = M.getMem (V.R0 .x10 + BitVec.ofNat 64 k) := fun k h1 h2 => by
      have e := toNat_add_ofNat (a := V.R0 .x10) (k := k) (by omega)
      exact kall _ (.inr ⟨by omega, by omega, by omega, by omega⟩)
    have hpull' : FormVecsAtH m1 (V.R0 .x10 + BitVec.ofNat 64 24) A.f.pull (P2 ++ Eq) :=
      Multilinear.ExtendClaims.formVecs_move hpull
        (fun o ho _ => by rw [Layout.addN]; exact kh (24 + o) (by omega) (by omega))
        (fun y ⟨b, hb, hm⟩ => by
          rcases List.mem_append.1 hb with hb | hb
          · exact kb y b (hH.memB (hP2B b hb)) (fun h => h12 b h hb) hm (apartB hI hH (hP2B b hb))
          · obtain ⟨k1, k2, -, k4⟩ := hK2 b (List.mem_append_left _ hb)
            exact kb y b k1 k2 hm k4)
    have hk' : ∀ b ∈ lv, b ∉ P1 → b ∉ [nb] := fun b hb _ h => hfr' (List.mem_singleton.1 h ▸ hb)
    refine at133 hO (hPC'.perm (B' := [nb] ++ P2 ++ N)
        (List.perm_iff_count.2 fun x => by simp only [List.count_append]; omega) |>.regs rfl hP.ks)
      (by rw [← hfull]; omega) rfl hl1 hV1 hc1n hnc hp1n hnb
      (by omega) hpull' ((kh 24 (by omega) (by omega)).trans hc2) hcap2 ((kh 32 (by omega) (by omega)).trans hp2)
      hb2 (slotV_keep hO (by omega) he1 hkf fun y ⟨b, hb, hm⟩ => ?_)
      (slotV_keep hO (by omega) he2 hkf fun y ⟨b, hb, hm⟩ => ?_) (fun b hb => ?_)
      (fun b hb => ?_) (perm_swap1 hperm)
    · obtain ⟨k1, k2, -, k4⟩ := hK1 b (List.mem_append_right _ hb); exact kb y b k1 k2 hm k4
    · obtain ⟨k1, k2, -, k4⟩ := hK2 b (List.mem_append_right _ hb); exact kb y b k1 k2 hm k4
    · obtain ⟨k1, k2, k3, k4⟩ := hK1 b hb; exact ⟨hkeep b k1 k2, hk' b k1 k2, k3, k4⟩
    · obtain ⟨k1, k2, k3, k4⟩ := hK2 b hb; exact ⟨hkeep b k1 k2, hk' b k1 k2, k3, k4⟩
  -- the push with room
  · have hroom1 : A.f.push.length < cap1 := by
      have hne : A.f.push.length ≠ cap1 := fun h => hc (by rw [hl1, hc1', h])
      omega
    exact at133 hO (hP.regs rfl hP.ks) (by omega) rfl hl1 hpush hc1 hcap1 hp1 hb1 hroom1 hpull hc2 hcap2 hp2 hb2
      he1 he2 hK1 hK2 hperm

end Rv64mc.ProofF.Layout.Counted
