/-
  Rv64mcFaithful.ProofF.Whir.GluedEval.PB2

  **`B2Goal`** (labels 59 to 67): one inverse, `K::inv` of root `i`, stored to the inverses' buffer; from the cut G2
  at root `i` to G2 at root `i + 1`, or after the last root to G3.

  ## Main results

  * `fr_keep`, `pf_keep`, `b2_proof`
-/

import Rv64mcFaithful.ProofF.Whir.GluedEval.PB7

namespace Rv64mc.ProofF.Whir.GluedEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Heap (StepW)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.GluedWeight.Evaluate.Link}
  {n need : Nat} {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word}

/-- The saved registers' slots. -/
def frSlots : List Nat := [0x158, 0x160, 0x168, 0x170, 0x178, 0x180, 0x188, 0x190, 0x198, 0x1a0, 0x1a8, 0x1b0, 0x1b8]

/-- **The frame kept** by a change inside a step's write set at the entry's top, the saved registers' slots alone. -/
theorem fr_keep {r r' : Reg → Word} {M M' : MachineState} (hF : Fr X r M)
    (hk : FrameW (StepW X.env X.live (X.regs .x2)) M M')
    (hsl : ∀ o ∈ frSlots, M'.getMem (X.at_ o) = M.getMem (X.at_ o)) (h2 : r' .x2 = X.sp) (hc : M'.code = M.code) :
    Fr X r' M' := by
  obtain ⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, hFW, hS, hC⟩ := hF
  refine ⟨h2, (hsl _ (by decide)).trans f1, (hsl _ (by decide)).trans f2, (hsl _ (by decide)).trans f3,
    (hsl _ (by decide)).trans f4, (hsl _ (by decide)).trans f5, (hsl _ (by decide)).trans f6,
    (hsl _ (by decide)).trans f7, (hsl _ (by decide)).trans f8, (hsl _ (by decide)).trans f9,
    (hsl _ (by decide)).trans f10, (hsl _ (by decide)).trans f11, (hsl _ (by decide)).trans f12,
    (hsl _ (by decide)).trans f13, hFW.trans hk fun a ha => StepW.heapW ha (fun b hb _ => hb) le_rfl,
    X.env.static_frameW hS hk fun a ha => StepW.static_apart ha, hc.trans hC⟩

/-- **Before the subspace, kept** by a frame whose writes lie in a step's set at the entry's `sp` with the caller's
blocks in use, miss the frame outside the subspace's slot at `0x110` and miss the roots' blocks. -/
theorem pf_keep (hH : Hyp env p i L n need X Q ret top) {ml : Nat} {qs : List Word} {qw : List E}
    {roots : List K} {bR : List Hole} {W : Word → Prop} {r R : Reg → Word} {M M' : MachineState}
    (hP : PF X ml qs qw roots bR r M) (hF : FrameW W M M') (hW : ∀ a, W a → StepW X.env X.live (X.regs .x2) a)
    (hfr : ∀ o, o < 0x1c0 → (o + 8 ≤ 0x110 ∨ 0x128 ≤ o) → ¬ W (X.at_ o))
    (hbR : ∀ b ∈ bR, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x)
    (hc : M'.code = M.code) (h2 : R .x2 = X.sp) (h8 : R .x8 = r .x8) (h9 : R .x9 = r .x9) (h26 : R .x26 = r .x26)
    (h27 : R .x27 = r .x27) : PF X ml qs qw roots bR R M' := by
  have hwf := hH.wf
  unfold WinFacts at hwf
  have := X.env.stat_le_stack
  have := X.env.layout
  have hao := X.env.alloc_ok.2.2.1
  obtain ⟨hFr, hWt, hg, hml, hrt, hSl, hKR, r8, r9, r26, r27⟩ := hP
  have hgb := hH.gb_heap (r := r) (M := M) hFr hWt (by rw [hg])
  have hwr : ∀ a, W a → X.Wr a := fun a ha => StepW.heapW (hW a ha) (fun b hb _ => hb) le_rfl
  have kA : ∀ o, o < 0x1c0 → (o + 8 ≤ 0x110 ∨ 0x128 ≤ o) → M'.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho hs => hF _ (hfr o ho hs)
  have kW : ∀ c, c < 56 → M'.getMem (X.regs .x11 + BitVec.ofNat 64 c) =
      M.getMem (X.regs .x11 + BitVec.ofNat 64 c) := fun c hc => hF _ fun h => (hH.hdr_out hc).2.1 (hwr _ h)
  refine ⟨fr_keep hFr (fun a ha => hF a fun hw => ha (hW a hw)) (fun o ho => ?_) h2 hc, ?_, hg, hml, hrt, ?_, ?_,
    h8.trans r8, h9.trans r9, h26.trans r26, h27.trans r27⟩
  · simp only [frSlots, List.mem_cons, List.not_mem_nil, or_false] at ho
    exact kA o (by omega) (by omega)
  · obtain ⟨hWg, hX⟩ := hWt
    show GluedWeightAtH M' (X.regs .x11) X.g X.gb ∧ EListAtH M' (X.regs .x12) (X.x.map Model.limbs)
    obtain ⟨-, -, -, -, ⟨gb', hgw, hgb'⟩, -⟩ := hH.pre
    have hFW : FrameW X.Wr X.m M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hg] at hWg hgw ⊢
    have egb := gw_blocks_eq hgw hWg fun c hc => hFW _ (hH.hdr_out hc).2.1
    refine ⟨gw_keep hWg hF (fun c hc hw => (hH.hdr_out hc).2.1 (hwr _ hw)) fun b hb x h1 h2' hw => ?_, ?_⟩
    · have hbl : b ∈ X.live := (hgb' b (egb ▸ hb)).1
      have hbh := hgb b hb
      unfold InHeapB at hbh
      rcases hW x hw with h | h | h | ⟨-, -, h3⟩
      · omega
      · exact h
      · omega
      · exact h3 ⟨b, hbl, List.not_mem_nil, h1, h2'⟩
    · obtain ⟨-, -, -, -, -, -, hK, -, -⟩ := hH.pre
      refine elist_keep hX fun a h1 h2' => hF a fun hw => ?_
      simp only [List.length_map] at h2'
      exact hK a h1 (by simpa [GenF.Layouts.E.byteSize] using h2') (hW a hw)
  · obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hSl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [kA _ (by decide) (by decide)]; exact s1
    · rw [kA _ (by decide) (by decide), kW _ (by decide)]; exact s2
    · rw [kA _ (by decide) (by decide), kW _ (by decide)]; exact s3
    · rw [kA _ (by decide) (by decide)]; exact s4
    · rw [kA _ (by decide) (by decide)]; exact s5
    · rw [kA _ (by decide) (by decide)]; exact s6
  · refine KVecAtH.keep hKR hF ⟨?_, ?_, ?_⟩ hbR <;>
    · simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, at_add]
      exact hfr _ (by decide) (by decide)

/-- A cursor advanced by one word. -/
theorem add8 (a : Word) (j : Nat) :
    a + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * j) + 8#64 =
      a + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * (j + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.K.byteSize]
  omega

/-- **The state after one inverse**: the frame and the roots kept, the allocator kept, by `K::inv`'s stack and the
store into the inverses' block `b0`. -/
theorem b2_post (hH : Hyp env p i L n need X Q ret top) {ml : Nat} {qs : List Word} {qw : List E} {roots : List K}
    {bR0 b0 : Hole} {h : LHeap} {lv : List Hole} {r R : Reg → Word} {M M2 : MachineState}
    (hP : PF X ml qs qw roots [bR0] r M) (hA : AllocAt X.env.alloc M h lv) (hbR0 : bR0 ∈ lv) (hb0 : b0 ∈ lv)
    (hd1 : Disj bR0 b0) (hd2 : ∀ c ∈ X.live, Disj b0 c)
    (hF : FrameW (fun a : Word => (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) ∨ b0.Mem a.toNat) M M2)
    (hc : M2.code = M.code) (h2 : R .x2 = X.sp) (h8 : R .x8 = r .x8) (h9 : R .x9 = r .x9) (h26 : R .x26 = r .x26)
    (h27 : R .x27 = r .x27) : PF X ml qs qw roots [bR0] R M2 ∧ AllocAt X.env.alloc M2 h lv := by
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hsp := hH.sp_toNat
  have hroom := hH.room
  have hx2 := hH.x2
  have := X.env.stat_le_stack
  have hao := X.env.alloc_ok.2.2.1
  have hB0 := allocAt_block hA hb0
  have hBR := allocAt_block hA hbR0
  unfold Disj Hole.stop at hd1
  refine ⟨pf_keep hH hP hF (fun a ha => ?_) (fun o ho _ hw => ?_) (fun c hc x h1 h2' hw => ?_) hc h2 h8 h9 h26 h27,
    Auto.allocAt_frame hA hF fun a ha => ?_⟩
  · rcases ha with ⟨h1, h2'⟩ | hm
    · exact .inl ⟨h1, by rw [hx2]; omega⟩
    · unfold Hole.Mem Hole.stop at hm
      refine StepW.free (by omega) (by omega) fun c hc hmc => ?_
      have := hd2 c hc
      unfold Disj Hole.stop at this
      unfold Hole.Mem Hole.stop at hmc
      omega
  · rw [hH.at_toNat ho] at hw
    rcases hw with ⟨-, h2'⟩ | hm
    · omega
    · unfold Hole.Mem Hole.stop at hm; omega
  · simp only [List.mem_singleton] at hc
    subst hc
    rcases hw with ⟨h3, -⟩ | hm
    · omega
    · unfold Hole.Mem Hole.stop at hm; omega
  · rcases ha with ⟨h1, h2'⟩ | hm
    · exact Auto.keepA_out hA.1 ⟨by omega, by omega⟩
    · unfold Hole.Mem Hole.stop at hm
      exact Auto.keepA_live hA.1 (by omega) hb0 (by unfold Hole.Mem Hole.stop; omega)

set_option rv_sym.heap true in
theorem b2_proof : B2Goal env p i L n need := by
  intro X Q ret top rest ml qs qw roots i' bR bI hH k2 k3 r M hG
  obtain ⟨hP, hi, ⟨hbI, hlt21, hinv⟩, r18, r19, r20, hHp⟩ := hG
  have hp := hH.2.1.hp
  have hL := hH.2.1.hL
  have hInv : KInvC X.env p L.inv.idx n := hH.1 ▸ hH.2.1.hInv
  have hwin := hH.win
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hspN := hH.sp_toNat
  have hroom := hH.room
  have h2 : r .x2 = X.sp := hP.1.1
  have hcode : M.code = X.m.code := hP.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := hP.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cR, pR, bufR, eR, -, hpR, -, hleR, hltR, hendR, hbufR, heR, helR, hbR⟩ := hP.2.2.2.2.2.2.1
  rw [at_add] at hpR
  have hpR' : M.getMem (X.at_ 0x148) = pR := hpR
  simp only [List.length_map] at hleR heR
  have hroot : M.getMem (pR + BitVec.ofNat 64 (8 * i')) = (roots[i']).toBitVec := by
    have := (helR i' (by simp; omega) (by omega)).1
    simpa using this
  rcases hbufR with ⟨hc0, -⟩ | ⟨-, bR0, rfl, hR0a, hR0s⟩
  · simp only [GenF.Layouts.K.byteSize] at hc0; omega
  rcases hbI with ⟨hc0, -⟩ | ⟨-, b0, rfl, hb0a, hb0s⟩
  · simp only [GenF.Layouts.K.byteSize] at hc0; omega
  have hfl : eR.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    exact (helR j (by simp; omega) hj).2
  rw [hfl, List.append_nil] at hbR
  subst hbR
  obtain ⟨h, lv, hA, hperm, hfr, hhi⟩ := hHp
  have hbR0 : bR0 ∈ lv := hperm.mem_iff.2 (by simp)
  have hb0 : b0 ∈ lv := hperm.mem_iff.2 (by simp)
  have hpw : (bR0 :: b0 :: X.live).Pairwise Disj := by
    have hd := (List.pairwise_append.1 hA.1.2.2.1.disj).2.1
    refine (hperm.pairwise_iff fun h => Or.symm h).1 hd
  obtain ⟨hd1, hpw'⟩ := List.pairwise_cons.1 hpw
  obtain ⟨hd2, -⟩ := List.pairwise_cons.1 hpw'
  have hB0 := allocAt_block hA hb0
  have hBR := allocAt_block hA hbR0
  have aR := le_alignSize (GenF.Layouts.K.byteSize * cR)
  have a0 := le_alignSize (GenF.Layouts.K.byteSize * roots.length)
  simp only [GenF.Layouts.K.byteSize] at hendR hlt21 hR0s hb0s aR a0 hroot ⊢
  have tR : (pR + BitVec.ofNat 64 (8 * i')).toNat = pR.toNat + 8 * i' := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have t21 : ∀ t, t ≤ roots.length → (r .x21 + BitVec.ofNat 64 (8 * t)).toNat = (r .x21).toNat + 8 * t :=
    fun t ht => by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hw21 : inWindow (r .x21 + BitVec.ofNat 64 (8 * i')) 8 = true :=
    hwin.heap (by rw [t21 _ (by omega)]; omega) (by rw [t21 _ (by omega)]; omega)
  have hwR : inWindow (pR + BitVec.ofNat 64 (8 * i')) 8 = true :=
    hwin.heap (by rw [tR]; omega) (by rw [tR]; omega)
  have hal21 : (r .x21 + BitVec.ofNat 64 (8 * i')).toNat % 8 = 0 := by rw [t21 _ (by omega)]; omega
  have halR : (pR + BitVec.ofNat 64 (8 * i')).toNat % 8 = 0 := by rw [tR]; omega
  have r18' : r .x18 = pR + BitVec.ofNat 64 (8 * i') := by rw [r18, hpR']
  have hR := And.intro h2 (And.intro r18' (And.intro r20 (And.intro r19 hP.2.2.2.2.2.2.2.2.1)))
  unfold AtV at k2 k3 ⊢
  rv_introT hR
  rv_symTH hp stop [118, 166] with [hL] using [hInv]
  · exact hwR
  · exact hw21
  · exact (hwin.after (hret1_17.trans hcode)).noCodeAt hw21 (by decide)
  all_goals
    have hF1 : FrameW (fun a : Word => (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) ∨
        b0.Mem a.toNat) M m1 := by
      have h14 : FrameW (StackW X.env X.sp fun _ => False) M m1 := hret1_14
      exact h14.mono fun a ha => ha.elim Or.inl False.elim
    have hF2 : FrameW (fun a : Word => (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) ∨
        b0.Mem a.toNat) M (m1.setMem (r .x21 + BitVec.ofNat 64 (8 * i'))
          (Model.kInv (M.getMem (pR + BitVec.ofNat 64 (8 * i'))))) :=
      hF1.setMem (Or.inr (by unfold Hole.Mem Hole.stop; rw [t21 _ (by omega)]; omega))
    obtain ⟨hP2, hA2⟩ := b2_post hH hP hA hbR0 hb0 (hd1 b0 (by simp)) hd2 hF2
      (MachineState.code_setMem.trans hret1_17) (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..)
      ((Tactic.rf_get_x9 ..).trans hP.2.2.2.2.2.2.2.2.1.symm) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
    have k148 : (m1.setMem (r .x21 + BitVec.ofNat 64 (8 * i'))
        (Model.kInv (M.getMem (pR + BitVec.ofNat 64 (8 * i'))))).getMem (X.at_ 0x148) = pR := by
      refine (hF2 _ fun hw => ?_).trans hpR'
      simp only at hw
      rw [hH.at_toNat (by decide)] at hw
      rcases hw with ⟨-, h⟩ | hm
      · omega
      · unfold Hole.Mem Hole.stop at hm; omega
    have hinv' : ∀ t (ht : t < roots.length), t < i' + 1 →
        (m1.setMem (r .x21 + BitVec.ofNat 64 (8 * i')) (Model.kInv (M.getMem (pR + BitVec.ofNat 64 (8 * i'))))).getMem
          (r .x21 + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * t)) = Model.kInv (roots[t]).toBitVec := by
      intro t ht hti
      by_cases e : t = i'
      · subst e; rw [MachineState.getMem_setMem_eq, hroot]
      · rw [MachineState.getMem_setMem_ne fun he => e (by
          have := congrArg BitVec.toNat he
          simp only [GenF.Layouts.K.byteSize] at this
          rw [t21 _ (by omega), t21 _ (by omega)] at this; omega)]
        rw [hret1_14 _ fun hs => by
          rcases hs with ⟨h, -⟩ | h
          · simp only [GenF.Layouts.K.byteSize] at h; rw [t21 _ (by omega)] at h; omega
          · exact h]
        exact hinv t ht (by omega)
  · -- the next root
    have hi1 : i' + 1 < roots.length := by
      refine lt_of_le_of_ne (by omega) fun e => hc ?_
      rw [hpR', show (8 * i' : Nat) = GenF.Layouts.K.byteSize * i' from rfl, add8, e]
    refine k2 _ _ ⟨hP2, hi1, ⟨.inr ⟨by simp only [GenF.Layouts.K.byteSize]; omega, b0, rfl, hb0a, hb0s⟩, hlt21,
      ?_⟩, ?_, ?_, ?_, ⟨h, lv, hA2, hperm, hfr, hhi⟩⟩
    · rw [Tactic.rf_get_x21]; exact hinv'
    · rw [Tactic.rf_get_x18, k148, show (8 * i' : Nat) = GenF.Layouts.K.byteSize * i' from rfl, add8]
    · rw [Tactic.rf_get_x19, k148, hpR']
    · rw [Tactic.rf_get_x20, Tactic.rf_get_x21, add8]
  · -- the roots done
    have hi1 : i' + 1 = roots.length := by
      have e := hc
      rw [hpR', show (8 * i' : Nat) = GenF.Layouts.K.byteSize * i' from rfl, add8] at e
      have := congrArg BitVec.toNat e
      simp only [GenF.Layouts.K.byteSize] at this
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    refine k3 _ _ ⟨hP2, ⟨.inr ⟨by simp only [GenF.Layouts.K.byteSize]; omega, b0, rfl, hb0a, hb0s⟩, ?_, ?_⟩,
      fun e => absurd hi (by simp [e]), ⟨h, lv, hA2, hperm, hfr, hhi⟩⟩
    · rw [Tactic.rf_get_x13]; exact hlt21
    · rw [Tactic.rf_get_x13]; exact fun t ht _ => hinv' t ht (by omega)

/-- info: 'Rv64mc.ProofF.Whir.GluedEval.b2_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.GluedEval.b2_proof

end Rv64mc.ProofF.Whir.GluedEval
