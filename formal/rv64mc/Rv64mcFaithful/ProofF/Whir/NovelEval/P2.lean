/-
  Rv64mcFaithful.ProofF.Whir.NovelEval.P2

  **P2** (labels 87 to 175): the pass' test (`len >= count` to the basis done; `len == 0` refuted), the products'
  buffer (`allocate_first_fit`, its failure to `halt`), `used += size`, `what[k]`'s classes and its reversal's; to
  product 0.

  ## Main results

  * `p2_proof`
-/

import Rv64mcFaithful.ProofF.Whir.NovelEval.Store
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec

namespace Rv64mc.ProofF.Whir.NovelEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir Rv64mc.ProofF.Heap Rv64mc.Spec.Field
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr allocFacts keepA_out)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.NovelEval.Link} {n need : Nat}
  {X : Ctx} {ret top : Word}

/-- **The byte swap's fourth byte** as the compiler lowers it (`srliw` then `slli`): `bswap`'s mask. -/
theorem bswap_mid (x : BitVec 64) :
    (UnOp.sext .b4).eval ((UnOp.zext .b4).eval (x >>> 8) >>> 24) <<< 24 = x >>> 8 &&& 0xff000000#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp [UnOp.eval, Width.bits, BitVec.getElem_signExtend, BitVec.getElem_setWidth,
    BitVec.msb_eq_getLsbD_last]

/-- **The products' allocation failed: no room for `novelP`** (the stop's disjunct). -/
theorem p2_stop {X : Ctx} {k : Nat} {g : LHeap} {lv : List Hole} (hP : Passed X.count X.what k)
    (hk : k < X.what.length) (hc : 2 ^ k < X.count) (hg : GhostOk X.env.alloc g lv)
    (hhi : g.list.hi ≤ X.τ + spentP k) (hn : galloc g (8 * 2 ^ k) 8 = none) :
    ¬ Room X.env.alloc X.τ (novelP X.count X.what) := by
  intro hR
  refine galloc_none_not_room hg hhi ⟨1, rfl⟩ hn ?_
  rw [novelP_split hP, List.drop_eq_getElem_cons hk] at hR
  simp only [novelGrowP, show ¬ X.count ≤ 2 ^ k by omega, ↓reduceIte, allocP, kb8,
    show 8 * 2 ^ k ≠ 0 by positivity] at hR
  unfold Room at hR ⊢
  omega

/-- **The passes' frame kept** by a memory agreeing on the slots it reads and on the basis' words. -/
theorem lf_keep2 (hE : Entry X need ret top) {k : Nat} {bB : List Hole} {r r' : Reg → Word} {M M' : MachineState}
    (h : LF X k bB r M) (hf : FrameW X.Wr M M')
    (hs : ∀ o, o < 0x1c0 → (o < 0x38 ∨ (0x90 ≤ o ∧ o < 0x100) ∨ (0x118 ≤ o ∧ o < 0x140) ∨ 0x158 ≤ o) →
      M'.getMem (X.at_ o) = M.getMem (X.at_ o))
    (hb : ∀ a : Word, (M.getMem (X.at_ 0x130)).toNat ≤ a.toNat → a.toNat < (M.getMem (X.at_ 0x130)).toNat + 8 * capK k →
      M'.getMem a = M.getMem a)
    (hS : X.env.Static M') (hc : M'.code = M.code) (h2 : r' .x2 = X.sp) : LF X k bB r' M' := by
  obtain ⟨hFr, hAr, hSl, hMk, hP, hk, hB⟩ := h
  refine ⟨fr_keep hFr hf (fun o h1 h2 => hs o h2 (by omega)) hS hc h2, ar_keep hE hAr hf, ?_, ?_, hP, hk, ?_⟩
  · obtain ⟨s8, s20, s28⟩ := hSl
    exact ⟨(hs _ (by omega) (by omega)).trans s8, (hs _ (by omega) (by omega)).trans s20,
      (hs _ (by omega) (by omega)).trans s28⟩
  · obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11⟩ := hMk
    exact ⟨(hs _ (by omega) (by omega)).trans m1, (hs _ (by omega) (by omega)).trans m2,
      (hs _ (by omega) (by omega)).trans m3, (hs _ (by omega) (by omega)).trans m4,
      (hs _ (by omega) (by omega)).trans m5, (hs _ (by omega) (by omega)).trans m6,
      (hs _ (by omega) (by omega)).trans m7, (hs _ (by omega) (by omega)).trans m8,
      (hs _ (by omega) (by omega)).trans m9, (hs _ (by omega) (by omega)).trans m10,
      (hs _ (by omega) (by omega)).trans m11⟩
  · obtain ⟨b1, b2, b3⟩ := hB
    refine ⟨(hs _ (by omega) (by omega)).trans b1, (hs _ (by omega) (by omega)).trans b2, ?_⟩
    rw [hs _ (by omega) (by omega)]
    exact kbuf_keep b3 hb

/-- **The products' block owned**: the ghost allocator after the allocation, the new block among the own. -/
theorem hp_new {k : Nat} {bB : List Hole} {g g' : LHeap} {lv : List Hole} {q al : Nat} {M : MachineState}
    (hD : AllocNew X.env g lv (X.τ + spentP k) (8 * 2 ^ k) al q g' M) (hperm : lv.Perm (bB ++ X.live))
    (hfr : ∀ b ∈ bB, b ∉ X.live) :
    Hp X M (bB ++ [⟨q, alignSize (8 * 2 ^ k)⟩]) (spentP k + allocP (GenF.Layouts.K.byteSize * 2 ^ k)) := by
  refine ⟨g', _, hD.mem, (hperm.cons _).trans ?_, fun b hb hl => ?_, ?_⟩
  · rw [List.append_assoc, List.singleton_append]; exact List.perm_middle.symm
  · rcases List.mem_append.1 hb with hb | hb
    · exact hfr b hb hl
    · rw [List.mem_singleton] at hb; subst hb
      exact hD.fresh (hperm.mem_iff.2 (List.mem_append_right _ hl))
  · have := hD.top
    simp only [allocP, kb8, show 8 * 2 ^ k ≠ 0 by positivity, ↓reduceIte]
    omega

set_option maxHeartbeats 525000 in -- two executor runs and the allocation's slots, in one declaration
set_option rv_sym.heap true in
theorem p2_proof : P2Goal env p i L n need := by
  intro X Q ret top rest k bB ⟨hXe, F, hE, hS⟩ k2 k5 r M hN
  obtain ⟨hLF, h8, h9, h18, h19, h20, h21, h25, h26, h27, hHp⟩ := hN
  obtain ⟨hFr, hAr, hSl, hMk, hP, hk, hB⟩ := id hLF
  have hcode := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h2 := hFr.1
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hx2 := hE.x2
  have hwin : WindowsH X.env top X.m := hE.win
  have hwin2 : WindowsH X.env (X.regs .x2) X.m := by rw [hx2]; exact hwin
  have htop : 0x1c0 ≤ (X.regs .x2).toNat := hx2 ▸ top_ge F
  have hroom := F.room
  have hal := F.al
  rw [← hXe, ← hx2] at hroom
  rw [← hx2] at hal
  rw [← hXe] at hae
  have hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat := by omega
  have hwf := hwin2.winFacts
  unfold WinFacts at hwf
  obtain ⟨hb1, hb2, -, hpk⟩ := bas_heap hB hHp
  have hk64 : 2 ^ k < 2 ^ 64 := by omega
  obtain ⟨g, lv, hA, hperm, hfr, hhi⟩ := id hHp
  obtain ⟨i1, -, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  have hA8 : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by rw [i1]; rfl
  have ha := (hXe ▸ F.hA).site hae (g := g) (lv := lv) hhi hA8
  have hAS := AllocAtS.intro hA
  obtain ⟨af1, af2, af3, af4⟩ := allocFacts X.env hwin2
  have hS' : ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room X.env.alloc X.τ (novelP X.count X.what) ∨
      Model.novelEvalRust X.cs X.wk = none) → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩ := hS
  obtain ⟨w19, hw19⟩ : ∃ w, w = BitVec.ofNat 64 (2 ^ k) := ⟨_, rfl⟩
  rw [← hw19] at h19
  have hSt := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- `what[k]`, read after the store at 93
  have hww := hE.pre.2.2.1
  have hwl := what_lt hE
  have hwin8 : (X.regs .x12).toNat % 8 = 0 ∧ inWindow (X.regs .x12) (GenF.Layouts.K.byteSize * X.what.length) := by
    rcases hww.2.2 with h | ⟨h1, h2, -⟩
    · exact absurd hk (by simp [h])
    · exact ⟨h1, h2⟩
  rw [inWindow_iff, kb8] at hwin8
  have tw : (X.regs .x12 + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * k)).toNat = (X.regs .x12).toNat + 8 * k := by
    rw [kb8, add_toNat (by omega)]
  have hrd : (M.setMem (X.sp + 80#64) (X.regs .x12 + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * k))).getMem
      (X.regs .x12 + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * k)) = vOf X k := by
    have hnw : ¬ X.Wr (X.regs .x12 + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * k)) :=
      hE.pre.2.2.2 _ (by rw [tw]; omega) (by rw [tw, kb8]; omega)
    rw [MachineState.getMem_setMem_ne (fun e => hnw (by rw [e]; exact wr_at hsl (o := 80) (by omega))),
      hAr.2.2 k hk, vOf, List.getD_eq_getElem]
  have hlow : ∀ (M' : MachineState) (o : Nat) (v b : Word), o < 0x1c0 → b.toNat < X.env.stackLimit.toNat →
      (M'.setMem (X.sp + BitVec.ofNat 64 o) v).getMem b = M'.getMem b := fun M' o v b ho hb =>
    MachineState.getMem_setMem_ne fun e => by have := congrArg BitVec.toNat e; rw [fr_toNat htop ho] at this; omega
  have e320 := fr_toNat (X := X) (o := 320) htop (by omega)
  have hst := Stash.mk (And.intro hLF (And.intro hHp hB))
  clear hLF hHp hB hFr
  unfold AtV at k2 k5 ⊢
  have hR := And.intro h2 (And.intro h8 (And.intro h9 (And.intro h18 (And.intro h19 (And.intro h20 (And.intro h21
    (And.intro h25 (And.intro h26 h27))))))))
  rv_introT hR
  rv_symTH hp stop [862, 182, 206] with [hL] using [ha]
  · -- the basis at least `count` long: the basis done
    obtain ⟨hLF, hHp, hB⟩ := hst.out
    rw [x11_eq hE, hw19, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64,
      Nat.mod_eq_of_lt (by have := count_lt hE; omega)] at hc
    exact k5 _ _ ⟨⟨by rw [Tactic.rf_get_x2], hLF.1.2⟩, hAr, hSl, ⟨hP, .inr hc⟩, hB, by rw [Tactic.rf_get_x19, hw19],
      by rw [Tactic.rf_get_x20], by rw [Tactic.rf_get_x26], hHp⟩
  · -- `len == 0` refuted
    rw [hw19] at hc
    have := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt hk64] at this
    exact absurd this (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos k))
  · rw [hw19, shl3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [BitVec.toNat_ofNat]; omega
  -- after `allocate_first_fit`
  have h8k : 8 * 2 ^ k < 2 ^ 64 := by omega
  rw [hw19, shl3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h8k, e320] at hret1_16
  have hH := hXe ▸ F.hH
  rv_symTH hp stop [352] with [hL] using [hH]
  · -- the allocation failed: `halt`
    obtain ⟨-, hHp, -⟩ := hst.out
    rw [x11_eq hE, hw19, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64,
      Nat.mod_eq_of_lt (by have := count_lt hE; omega)] at hc_1
    have hn := AffErr.of_eq hret1_16 (w := X.sp + 328#64) (by rw [fr_toNat htop (by omega)]) hc
    exact .inl (p2_stop hP hk hc_1 hA.1 hhi hn)
  -- the allocation returned
  obtain ⟨hLF, hHp, hB⟩ := hst.out
  rw [x11_eq hE, hw19, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64,
    Nat.mod_eq_of_lt (by have := count_lt hE; omega)] at hc_1
  obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 (w := X.sp + 328#64) (by rw [fr_toNat htop (by omega)]) hc
  have hD := hN.done (X.sp + 336#64) (by rw [fr_toNat htop (by omega)])
  have hq := hD.hi
  have hq8 := le_alignSize (8 * 2 ^ k)
  have hQ : (m1.getMem (X.sp + 320#64)).toNat = q := hN.ptr _ e320
  have e8 : X.sp + 320#64 + 8 = X.sp + 328#64 := by rw [BitVec.add_assoc]; rfl
  have e16 : X.sp + 320#64 + 16 = X.sp + 336#64 := by rw [BitVec.add_assoc]; rfl
  simp only [e8, e16] at hret1_14
  have nA : ∀ o, o < 0x1c0 → X.sp + BitVec.ofNat 64 o ≠ BitVec.ofNat 64 X.env.alloc.heap := fun o ho h => by
    have := congrArg BitVec.toNat h; rw [fr_toNat htop ho, hA8] at this; omega
  have hAk : ∀ (M' : MachineState) (o : Nat) (v : Word), o < 0x1c0 →
      (M'.setMem (BitVec.ofNat 64 X.env.alloc.heap) v).getMem (X.sp + BitVec.ofNat 64 o) =
        M'.getMem (X.sp + BitVec.ofNat 64 o) := fun _ o _ ho => MachineState.getMem_setMem_ne (nA o ho)
  have hm1s : ∀ o, o < 0x1c0 → o ≠ 320 → o ≠ 328 → o ≠ 336 →
      m1.getMem (X.sp + BitVec.ofNat 64 o) = ((M.setMem (X.sp + 80#64)
        (X.regs .x12 + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * k))).setMem (X.sp + 72#64) w19).getMem
          (X.sp + BitVec.ofNat 64 o) := fun o ho h1 h2 h3 => hret1_14 _ (by
    have eo := fr_toNat (X := X) htop ho
    rintro (h | h | h | h)
    · exact not_step_at hsl ho h
    all_goals
      have := congrArg BitVec.toNat h
      rw [eo, fr_toNat htop (by omega)] at this
      omega)
  have hW1 : FrameW X.Wr M m1 :=
    (((FrameW.refl _ M).setMem (wr_at hsl (o := 80) (by omega))).setMem (wr_at hsl (o := 72) (by omega))).trans
      hret1_14 fun a h => by
        rcases h with h | rfl | rfl | rfl
        · exact step_wr hsl hperm h
        · exact wr_at hsl (by omega)
        · exact wr_at hsl (by omega)
        · exact wr_at hsl (by omega)
  obtain ⟨m10, -, -, -, m98, ma0, ma8, -, -, m118, m120⟩ := hMk
  simp only [Ctx.at_] at m10 m98 ma0 ma8 m118 m120
  have h1k := Nat.one_le_two_pow (n := k)
  obtain ⟨c, hcB, hc1, hc2⟩ := kbuf_in hB.2.2 (by omega)
  have hcl : c ∈ lv := hperm.mem_iff.2 (by rw [hcB]; simp)
  refine k2 [⟨q, alignSize (8 * 2 ^ k)⟩] _ _ ⟨?LF, ?PS, Nat.two_pow_pos k, ?x7, ?x26, ?x8, ?x9, ?x23, ?x27, ?x29,
    hp_new (hD.keep (W := fun a => X.env.stackLimit.toNat ≤ a.toNat) ?fs
      fun a (ha : X.env.stackLimit.toNat ≤ a.toNat) => keepA_out hD.mem.1 ⟨.inr (by omega), .inr (by omega)⟩)
      hperm hfr⟩
  case fs =>
    repeat (first
      | refine FrameW.setMem ?_ (show X.env.stackLimit.toNat ≤ _ from by rw [fr_toNat htop (by omega)]; omega)
      | exact FrameW.refl _ _)
  case LF =>
    refine lf_keep2 hE hLF ?_ ?_ ?_ ?_ (by simp only [MachineState.code_setMem, hret1_17]) (by rw [Tactic.rf_get_x2])
    · repeat (first
        | refine FrameW.setMem ?_ (wr_at hsl (by omega))
        | refine FrameW.setMem ?_ (.inr (.inr (.inl ⟨by rw [hA8], by rw [hA8]; omega⟩)))
        | exact hW1)
    · intro o ho hc
      simp only [Ctx.at_]
      simp (disch := omega) only [sm_off, hAk, hm1s]
    · intro a h1 h2
      simp (disch := omega) only [hlow]
      rw [MachineState.getMem_setMem_ne (fun e => by rw [e, hA8] at h2; omega), hret1_14 a ?_]
      · simp (disch := omega) only [hlow]
      rintro (h | h | h | h)
      · rcases h with h | h | h | ⟨-, -, h⟩
        · omega
        · exact h
        · omega
        · exact h ⟨c, hcl, List.not_mem_nil, by unfold Hole.Mem; omega⟩
      all_goals
        rw [h, fr_toNat htop (by omega)] at h2
        omega
    · repeat (first
        | refine EnvH.static_setMem_stack ?_ (by rw [fr_toNat htop (by omega)]; omega)
        | exact EnvH.static_setMem hret1_15 (by rw [hA8]; omega))
  case PS =>
    refine ⟨hc_1, ⟨.inr ⟨by positivity, _, rfl, ?_, rfl⟩, ?_, by simp [dblW, basK_length],
      fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Ctx.at_, MachineState.getMem_setMem_eq]; exact hQ.symm
    · simp only [Ctx.at_, MachineState.getMem_setMem_eq, hQ, kb8]; omega
    all_goals simp only [Ctx.at_]; simp (disch := decide) only [sm_off, hAk, hm1s, MachineState.getMem_setMem_eq]
    all_goals simp only [hrd, m10, m98, ma0, ma8, m118, m120, hw19, shl3, kb8, cls, classMask_0, classMask_1,
      classMask_2, classMask_3]
    iterate 4 (rw [bswap_mid, ← reverse_net (vOf X k)]; rfl)
    rfl
  case x7 => rw [Tactic.rf_get_x7]; simp only [Ctx.at_, MachineState.getMem_setMem_eq, Nat.mul_zero, BitVec.add_zero]
  case x26 =>
    rw [Tactic.rf_get_x26]
    simp only [Ctx.at_, Nat.mul_zero, BitVec.add_zero]
    simp (disch := decide) only [sm_off, hAk, hm1s]
  case x8 => rw [Tactic.rf_get_x8]; simp (disch := decide) only [hm1s, sm_off, m118]
  case x9 => rw [Tactic.rf_get_x9]; simp (disch := decide) only [hm1s, sm_off, ma8]
  case x23 => rw [Tactic.rf_get_x23]; simp (disch := decide) only [hm1s, sm_off, ma0]
  case x27 => rw [Tactic.rf_get_x27]
  case x29 => rw [Tactic.rf_get_x29]; simp (disch := decide) only [hm1s, sm_off, m120]

end Rv64mc.ProofF.Whir.NovelEval

/-- info: 'Rv64mc.ProofF.Whir.NovelEval.p2_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.NovelEval.p2_proof
