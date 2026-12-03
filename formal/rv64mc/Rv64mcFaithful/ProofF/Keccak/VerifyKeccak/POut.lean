/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.POut

  **Part H of `verify_keccak`** (labels 682 to 822): `POutHead`'s labels 682 to 763, then the rest of the inlined
  `next_scalar` (`duplex` at 768 when four values wait, `absorb`'s push), the check `weights[0] * word == value` on a
  checked transcript (`E::mul` at 790, to 929), the outputs' point `[instance, slot].concat()` built at `0x1c0`
  (`concat`, label 806) and the slot's buffer freed where its capacity is nonzero (`deallocate`, label 818), to 823.

  `absorb`'s bounds check (the panic at 1240) never fails: after the `duplex`, fewer than four values wait.

  ## Main definitions

  * `P773`, `P786`, `P796`, `P812`: the cuts inside part H after label 764

  ## Main results

  * `b764`, `b773`, `b786`, `b796`, `b812`: labels 764 to 822, cut to cut
  * `outputs_proof`: `OutputsGoal`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.POutHead

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto
open Rv64mc.GenF.Verifier.Keccak.VerifyKeccak (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Needs} {need : Nat}

set_option hygiene false in
/-- An infeasible arm: a branch hypothesis `hc*` against `h`. -/
local macro "arm_absurd " h:term : tactic => `(tactic| first
  | with_reducible exact absurd hc $h | with_reducible exact absurd hc_1 $h
  | with_reducible exact absurd hc_2 $h | with_reducible exact absurd hc_3 $h
  | with_reducible exact absurd $h hc | with_reducible exact absurd $h hc_1
  | with_reducible exact absurd $h hc_2 | with_reducible exact absurd $h hc_3)

/-! ## Labels 764 to 772: `duplex` where four values wait -/

/-- **Label 773, `absorb`'s queue**: label 764's facts, the transcript's sponge `nsBase` of the Model's, its count
in `x10`. -/
def P773 (X : Ctx) (V : Vals) (os : List E × List E × E) (t6 : Model.TState) (w : E) (r : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ bS bL bF bC bOs t5, Ho X V bS bL bF bC r M ∧ RunL X V 12 t5 ∧
    Cont X (kTail X.shape X.inst (V.first X) V.cl V.c) (vkTailFail X.shape (V.first X) V.cl V.c) t5 ∧
    (Model.openRust X.shape (V.first X) 1 (X.shape.segments - 1) V.c).run t5 = some (os, t6) ∧
    t6.proof.stream[t6.streamOffset]? = some w ∧ t6.sponge.ground = none ∧
    Heap X (bOs ++ bC ++ bF ++ bL ++ bS) (vkS 20 X.ls) M ∧
    Tr X { t6 with streamOffset := t6.streamOffset + 1, sponge := nsBase t6.sponge } M ∧
    EVecW M (r .x18) (r .x21) (r .x20) os.1 bOs ∧
    M.getMem (X.at_ 0x80) = (Model.limbs os.2.2).1 ∧ M.getMem (X.at_ 0x30) = (Model.limbs os.2.2).2 ∧
    M.getMem (X.at_ 0x40) = (Model.limbs w).1 ∧ M.getMem (X.at_ 0x38) = (Model.limbs w).2 ∧
    r .x8 = 4#64 ∧ r .x10 = BitVec.ofNat 64 (nsBase t6.sponge).nPending ∧ r .x12 = (Model.limbs w).1 ∧
    r .x13 = (Model.limbs w).2 ∧ r .x16 = (Model.limbs (os.2.1.getD 0 0)).1 ∧
    r .x19 = (Model.limbs (os.2.1.getD 0 0)).2

/-- **What labels 764 to 772 write**: the slot `0x28`, and `duplex`'s stack and the sponge. -/
def XW (X : Ctx) (a : Word) : Prop :=
  (X.sp.toNat + 0x28 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x30) ∨
    StackW X.env X.sp (fun a => X.tr.toNat ≤ a.toNat ∧ a.toNat < X.tr.toNat + GenF.Layouts.Sponge.byteSize) a

/-- **Label 773 from label 764** by a write of `XW` leaving the sponge `nsBase` of the Model's. -/
theorem post764 {X : Ctx} (G : Geo X) {V : Vals} {os : List E × List E × E} {t6 : Model.TState} {w : E}
    {r r' : Reg → Word} {M M' : MachineState} (hP : P764 X V os t6 w r M) (hk : FrameW (XW X) M M')
    (hc : M'.code = M.code) (hs : Spec.Transcript.SpongeAt M' X.tr (nsBase t6.sponge))
    (e2 : r' .x2 = X.sp) (e8 : r' .x8 = 4#64) (e9 : r' .x9 = r .x9)
    (e10 : r' .x10 = BitVec.ofNat 64 (nsBase t6.sponge).nPending) (e12 : r' .x12 = r .x12)
    (e13 : r' .x13 = r .x13) (e16 : r' .x16 = r .x16) (e19 : r' .x19 = r .x19) (e18 : r' .x18 = r .x18)
    (e21 : r' .x21 = r .x21) (e20 : r' .x20 = r .x20) (e22 : r' .x22 = r .x22) (e23 : r' .x23 = r .x23)
    (e24 : r' .x24 = r .x24) (e25 : r' .x25 = r .x25) (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) :
    P773 X V os t6 w r' M' := by
  obtain ⟨bS, bL, bF, bC, bOs, t5, hHo, hRL, hK, hrun, hw, hg, hH, hTr, hEV, s80, s30, s40, s38, f8, f10, f12, f13,
    f16, f19⟩ := hP
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have htr := tr_ge G
  have hXW : ∀ a, XW X a → X.env.stackLimit.toNat ≤ a.toNat ∧ (a.toNat < X.sp.toNat ∨
      X.sp.toNat + 0x28 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x30 ∨
      X.tr.toNat ≤ a.toNat ∧ a.toNat < X.tr.toNat + 328) := fun a ha => by
    unfold XW StackW at ha
    simp only [GenF.Layouts.Sponge.byteSize] at ha
    omega
  have hFr' : Fr X r' M' := Fr.keep_gen G hHo.1 hk (fun a ha => by
      have := hXW a ha
      have e : (X.regs .x11).toNat = X.tr.toNat := rfl
      rcases this.2 with h | h | h
      · exact ⟨.inl ⟨this.1, show a.toNat < (X.regs .x2).toNat by rw [G.x2]; omega⟩, .inl (by omega),
          .inr (by omega)⟩
      · exact ⟨.inl ⟨this.1, show a.toNat < (X.regs .x2).toNat by rw [G.x2]; omega⟩, .inl (by omega),
          .inr (by omega)⟩
      · exact ⟨.inr (.inl (.inr ⟨by omega, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)),
          .inr (by omega), .inr (by omega)⟩) hc e2
  obtain ⟨⟨g, hat, -⟩, -, -, -⟩ := id hH
  have nB : ∀ c ∈ bOs ++ bC ++ bF ++ bL ++ bS, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.stop →
      M'.getMem x = M.getMem x := fun c hc x h1 h2 => by
    have := block_heap hat (List.mem_append_left _ hc)
    exact hk x fun h => by have := hXW x h; simp only [Hole.stop] at h2; omega
  have sk : ∀ o, o < 0xa50 → 0x30 ≤ o → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho h =>
    hk _ fun h' => by have := hXW _ h'; have := G.at (o := o) ho; omega
  have hHo' := Ho.keep G hHo hFr' (fun o h1 h2 h3 => sk o (by omega) (by omega))
    (fun c hc => nB c (by
      simp only [List.mem_append] at hc ⊢; rcases hc with ((h | h) | h) | h <;> simp only [h, true_or, or_true]))
    e9 e22 e23 e24 e25 e26 e27
  have hlt := (List.getElem?_eq_some_iff.1 hw).1
  have hoff := hTr.1.streamOffset
  simp only [GenF.Layouts.Transcript.stream_offset] at hoff
  have hTr' := tr_upd G hTr hk (fun a ha => by
      have := hXW a ha
      refine ⟨by omega, by omega, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> subst e <;>
        rw [toNat_add_ofNat (by omega)] at this <;> omega)
    (s := nsBase t6.sponge) (o := t6.streamOffset + 1) hs (by simpa using hlt)
    ((hk _ fun h => by have := hXW _ h; rw [toNat_add_ofNat (by omega)] at this; omega).trans hoff)
  refine ⟨bS, bL, bF, bC, bOs, t5, hHo', hRL, hK, hrun, hw, hg,
    heap_keep (fun a ha => (hXW a ha).1) hH hk, hTr', ?_, (sk 0x80 (by norm_num) (by norm_num)).trans s80,
    (sk 0x30 (by norm_num) (by norm_num)).trans s30, (sk 0x40 (by norm_num) (by norm_num)).trans s40,
    (sk 0x38 (by norm_num) (by norm_num)).trans s38, e8, e10, e12.trans f12, e13.trans f13, e16.trans f16,
    e19.trans f19⟩
  rw [e18, e21, e20]
  exact evecW_move hEV fun c hc => nB c (by simp [hc])

set_option maxHeartbeats 4000000 in
set_option rv_sym.heap true in
/-- **Labels 764 to 772**: `duplex` where four values wait; to label 773. -/
theorem b764 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals}
    {os : List E × List E × E} {t6 : Model.TState} {w : E} {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (hP : P764 X V os t6 w r M)
    (k : ∀ r' M', P773 X V os t6 w r' M' → AtO p i Q ret X.top rest 1546 r' M') :
    AtO p i Q ret X.top rest 1528 r M := by
  have G := Geo.of he F hE
  subst he
  have hP0 := hP
  obtain ⟨bS, bL, bF, bC, bOs, t5, hHo, hRL, hK, hrun, hw, hg, hH, hTr, hEV, s80, s30, s40, s38, e8, e10, e12, e13,
    e16, e19⟩ := hP
  obtain ⟨hFr, -, -, -, -, -, -, -, -, -, -, h26, h9, h25, h22, h23, h24, h27⟩ := id hHo
  have hp := F.hp
  have hL := F.hL
  have h2 : r .x2 = X.sp := hFr.2.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  have hsp := G.sp
  have hlo := G.lo
  have htr := tr_ge G
  have hSt : X.env.Static M := hFr.2.2.2.2.1
  have hs0 := hTr.1.sponge
  simp only [GenF.Layouts.Transcript.sponge, BitVec.add_zero] at hs0
  have hi4 := hs0.inv.2.2
  have hR := And.intro h2 (And.intro e8 (And.intro e10 (And.intro h22 (And.intro e12 (And.intro e13 (And.intro e16
    (And.intro e19 (And.intro h23 (And.intro h24 (And.intro h26 (And.intro h9 (And.intro h25 h27))))))))))))
  replace hHo : True → Ho X V bS bL bF bC r M := fun _ => hHo
  replace hH : True → Heap X (bOs ++ bC ++ bF ++ bL ++ bS) (vkS 20 X.ls) M := fun _ => hH
  replace hTr : True → _ := fun _ => hTr
  replace hEV : True → _ := fun _ => hEV
  replace G : True → Geo X := fun _ => G
  replace hP0 : True → P764 X V os t6 w r M := fun _ => hP0
  by_cases h4 : t6.sponge.nPending = 4
  · have hnD : X.env.stackLimit.toNat + n.duplex + 0xa50 ≤ X.top.toNat := by
      have := F.room n.duplex (by simp [Needs.all]); omega
    have hDx := F.hDx
    have hdst : DstOk X.env X.sp X.tr GenF.Layouts.Sponge.byteSize :=
      .inr (.inl ⟨by omega, by simp only [GenF.Layouts.Sponge.byteSize]; omega⟩)
    have hs1 : ∀ v, Spec.Transcript.SpongeAt (M.setMem (X.sp + 40#64) v) X.tr t6.sponge := fun v =>
      hs0.keep (by simp only [Layouts.Sponge.byteSize]; omega) fun b hb => by
        unfold InRange at hb
        simp only [Layouts.Sponge.byteSize] at hb
        exact MachineState.getMem_setMem_ne (ne_toNat (by rw [(G trivial).fr (by norm_num)]; omega))
    have h4' : BitVec.ofNat 64 t6.sponge.nPending = 4#64 := by rw [h4]
    have hb4 : nsBase t6.sponge = t6.sponge.duplex := by unfold nsBase; simp only [h4, ↓reduceIte]
    clear hs0
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [1546] with [hL, hnD, h4'] using [hDx t6.sponge]
    all_goals try arm_absurd h4'
    · exact hs1 _
    refine k _ _ (post764 (G trivial) (hP0 trivial) (fun a ha => ?_) (by rw [hret1_17]; simp only
      [MachineState.code_setMem]) (by rw [hb4]; exact hret1_16) (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..)
      ((Tactic.rf_get_x9 ..).trans h9.symm) ((Tactic.rf_get_x10 ..).trans (by rw [hb4]; exact hret1_16.nPending))
      ((Tactic.rf_get_x12 ..).trans (s40.trans e12.symm)) ((Tactic.rf_get_x13 ..).trans (s38.trans e13.symm))
      ((Tactic.rf_get_x16 ..).trans e16.symm) ((Tactic.rf_get_x19 ..).trans e19.symm) (Tactic.rf_get_x18 ..)
      (Tactic.rf_get_x21 ..) (Tactic.rf_get_x20 ..) ((Tactic.rf_get_x22 ..).trans h22.symm)
      ((Tactic.rf_get_x23 ..).trans h23.symm) ((Tactic.rf_get_x24 ..).trans h24.symm)
      ((Tactic.rf_get_x25 ..).trans h25.symm) ((Tactic.rf_get_x26 ..).trans h26.symm)
      ((Tactic.rf_get_x27 ..).trans h27.symm))
    rw [hret1_14 a fun h => ha (.inr h)]
    refine MachineState.getMem_setMem_ne fun e => ha (.inl ?_)
    subst e
    rw [(G trivial).fr (by norm_num)]
    omega
  · have h4' : ¬ BitVec.ofNat 64 t6.sponge.nPending = 4#64 := fun e => h4 (by
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this)
    have hb4 : nsBase t6.sponge = t6.sponge := by unfold nsBase; simp only [h4, ↓reduceIte]
    replace hs0 : True → _ := fun _ => hs0
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [1546] with [hL, h4']
    all_goals try arm_absurd h4'
    exact k _ _ (post764 (G trivial) (hP0 trivial) (FrameW.refl _ _) rfl (by rw [hb4]; exact hs0 trivial)
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) ((Tactic.rf_get_x9 ..).trans h9.symm)
      ((Tactic.rf_get_x10 ..).trans (by rw [hb4])) ((Tactic.rf_get_x12 ..).trans e12.symm)
      ((Tactic.rf_get_x13 ..).trans e13.symm) ((Tactic.rf_get_x16 ..).trans e16.symm)
      ((Tactic.rf_get_x19 ..).trans e19.symm) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x20 ..)
      ((Tactic.rf_get_x22 ..).trans h22.symm) ((Tactic.rf_get_x23 ..).trans h23.symm)
      ((Tactic.rf_get_x24 ..).trans h24.symm) ((Tactic.rf_get_x25 ..).trans h25.symm)
      ((Tactic.rf_get_x26 ..).trans h26.symm) ((Tactic.rf_get_x27 ..).trans h27.symm))


/-! ## Labels 773 to 785: `absorb`'s push -/

/-- **Label 786, the word taken**: what part H keeps, the Model's `open` and `next_scalar`, the transcript at `t7`,
the slot's `Vec` in `x18`, `x21`, `x20`, the value's limbs at `0x80`, `0x30`, the word's at `0x40`, `0x38` and in
`x12`, `x13`, the row's first in `x16`, `x19`, the transcript's `checked` byte in `x15`. -/
def P786 (X : Ctx) (V : Vals) (os : List E × List E × E) (w : E) (t7 : Model.TState) (r : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ bS bL bF bC bOs t5 t6, Ho X V bS bL bF bC r M ∧ RunL X V 12 t5 ∧
    Cont X (kTail X.shape X.inst (V.first X) V.cl V.c) (vkTailFail X.shape (V.first X) V.cl V.c) t5 ∧
    (Model.openRust X.shape (V.first X) 1 (X.shape.segments - 1) V.c).run t5 = some (os, t6) ∧
    Model.TM.nextScalar.run t6 = some (w, t7) ∧ Heap X (bOs ++ bC ++ bF ++ bL ++ bS) (vkS 20 X.ls) M ∧
    Tr X t7 M ∧ EVecW M (r .x18) (r .x21) (r .x20) os.1 bOs ∧
    M.getMem (X.at_ 0x80) = (Model.limbs os.2.2).1 ∧ M.getMem (X.at_ 0x30) = (Model.limbs os.2.2).2 ∧
    M.getMem (X.at_ 0x40) = (Model.limbs w).1 ∧ M.getMem (X.at_ 0x38) = (Model.limbs w).2 ∧
    r .x12 = (Model.limbs w).1 ∧ r .x13 = (Model.limbs w).2 ∧ r .x16 = (Model.limbs (os.2.1.getD 0 0)).1 ∧
    r .x19 = (Model.limbs (os.2.1.getD 0 0)).2 ∧ (r .x15 = 0#64 ↔ ¬ t7.checked)

theorem nsBase_lt' {s : Model.SpongeRust} (h : (nsBase s).Inv) : (nsBase s).nPending < 4 := by
  by_cases hs : s.nPending = 4 <;> simp only [nsBase, hs, ↓reduceIte] at h ⊢
  · simp [Model.SpongeRust.duplex]
  · have := h.2.2; omega

/-- **Label 786 from label 773** by `absorb`'s push into slot `kk`. -/
theorem post773 {X : Ctx} (G : Geo X) {V : Vals} {os : List E × List E × E} {t6 : Model.TState} {w : E}
    {r r' : Reg → Word} {M M' : MachineState} {kk : Nat} (hP : P773 X V os t6 w r M)
    (hkk : (nsBase t6.sponge).nPending = kk)
    (hM : M' = Proof.Transcript.pushMem M X.tr kk (Model.limbs w).1 (Model.limbs w).2 1#64) (e2 : r' .x2 = X.sp)
    (e9 : r' .x9 = r .x9) (e12 : r' .x12 = r .x12) (e13 : r' .x13 = r .x13) (e16 : r' .x16 = r .x16)
    (e19 : r' .x19 = r .x19) (e15 : r' .x15 = BitVec.zeroExtend 64 (M.getByte (X.tr + 352#64))) (e18 : r' .x18 = r .x18)
    (e21 : r' .x21 = r .x21) (e20 : r' .x20 = r .x20) (e22 : r' .x22 = r .x22) (e23 : r' .x23 = r .x23)
    (e24 : r' .x24 = r .x24) (e25 : r' .x25 = r .x25) (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) :
    P786 X V os w { t6 with streamOffset := t6.streamOffset + 1, sponge := (nsBase t6.sponge).push (w, 1#64) } r'
      M' := by
  subst hkk hM
  obtain ⟨bS, bL, bF, bC, bOs, t5, hHo, hRL, hK, hrun, hw, hg, hH, hTr, hEV, s80, s30, s40, s38, f8, f10, f12, f13,
    f16, f19⟩ := hP
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have htr := tr_ge G
  have hs0 := hTr.1.sponge
  simp only [GenF.Layouts.Transcript.sponge, BitVec.add_zero] at hs0
  have hk4 := nsBase_lt' hs0.inv
  have hak : ∀ j, j ≤ 360 → (X.tr + BitVec.ofNat 64 j).toNat = X.tr.toNat + j := fun j hj =>
    toNat_add_ofNat (by omega)
  have hk : FrameW (fun a => X.tr.toNat ≤ a.toNat ∧ a.toNat < X.tr.toNat + 328) M
      (Proof.Transcript.pushMem M X.tr (nsBase t6.sponge).nPending (Model.limbs w).1 (Model.limbs w).2 1#64) :=
    ((((FrameW.refl _ _).setMem (by rw [hak _ (by omega)]; omega)).setMem (by rw [hak _ (by omega)]; omega)).setMem
      (by rw [hak _ (by omega)]; omega)).setMem (by rw [hak 320 (by omega)]; omega)
  have hFr' := Fr.keep_gen G hHo.1 hk (fun a ha => by
      have e : (X.regs .x11).toNat = X.tr.toNat := rfl
      exact ⟨.inr (.inl (.inr ⟨by omega, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)),
        .inr (by omega), .inr (by omega)⟩) (by simp only [MachineState.code_setMem]) e2
  obtain ⟨⟨g, hat, -⟩, -, -, -⟩ := id hH
  have nB : ∀ c ∈ bOs ++ bC ++ bF ++ bL ++ bS, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.stop →
      MachineState.getMem (Proof.Transcript.pushMem M X.tr (nsBase t6.sponge).nPending (Model.limbs w).1
        (Model.limbs w).2 1#64) x = M.getMem x := fun c hc x h1 h2 => by
    have := block_heap hat (List.mem_append_left _ hc)
    exact hk x fun h => by simp only [Hole.stop] at h2; omega
  have sk : ∀ o, o < 0xa50 → MachineState.getMem (Proof.Transcript.pushMem M X.tr (nsBase t6.sponge).nPending
      (Model.limbs w).1 (Model.limbs w).2 1#64) (X.at_ o) = M.getMem (X.at_ o) := fun o ho =>
    hk _ fun h' => by have := G.at (o := o) ho; omega
  have hHo' := Ho.keep G hHo hFr' (fun o h1 h2 h3 => sk o (by omega))
    (fun c hc => nB c (by
      simp only [List.mem_append] at hc ⊢; rcases hc with ((h | h) | h) | h <;> simp only [h, true_or, or_true]))
    e9 e22 e23 e24 e25 e26 e27
  have hlt := (List.getElem?_eq_some_iff.1 hw).1
  have hoff := hTr.1.streamOffset
  simp only [GenF.Layouts.Transcript.stream_offset] at hoff
  have hTr' := tr_upd G hTr hk (fun a ha => by
      refine ⟨by omega, by omega, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> subst e <;>
        rw [hak _ (by omega)] at ha <;> omega)
    (s := (nsBase t6.sponge).push (w, 1#64)) (o := t6.streamOffset + 1) (hs0.push (by omega) hk4 w 1#64)
    (by simpa using hlt) ((hk _ fun h => by beta_reduce at h; rw [hak 336 (by omega)] at h; omega).trans hoff)
  have hck := hTr.1.checked
  simp only [GenF.Layouts.Transcript.checked] at hck
  refine ⟨bS, bL, bF, bC, bOs, t5, t6, hHo', hRL, hK, hrun, ns_run_some hw hg, heap_keep (fun a ha => by omega) hH hk,
    hTr', by rw [e18, e21, e20]; exact evecW_move hEV fun c hc => nB c (by simp [hc]),
    (sk 0x80 (by norm_num)).trans s80, (sk 0x30 (by norm_num)).trans s30, (sk 0x40 (by norm_num)).trans s40,
    (sk 0x38 (by norm_num)).trans s38, e12.trans f12, e13.trans f13, e16.trans f16, e19.trans f19, ?_⟩
  rw [e15, show (352#64 : Word) = BitVec.ofNat 64 352 from rfl, hck]
  cases t6.checked <;> decide

set_option maxHeartbeats 4000000 in
set_option rv_sym.heap true in
/-- **Labels 773 to 785**: `absorb`'s push; to label 786. -/
theorem b773 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals}
    {os : List E × List E × E} {t6 : Model.TState} {w : E} {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (hP : P773 X V os t6 w r M)
    (k : ∀ t7 r' M', P786 X V os w t7 r' M' → AtO p i Q ret X.top rest 1572 r' M') :
    AtO p i Q ret X.top rest 1546 r M := by
  have G := Geo.of he F hE
  subst he
  have hP0 := hP
  obtain ⟨bS, bL, bF, bC, bOs, t5, hHo, hRL, hK, hrun, hw, hg, hH, hTr, hEV, s80, s30, s40, s38, e8, e10, e12, e13,
    e16, e19⟩ := hP
  obtain ⟨hFr, -, -, -, -, -, -, -, -, -, -, h26, h9, h25, h22, h23, h24, h27⟩ := id hHo
  have hp := F.hp
  have hL := F.hL
  have h2 : r .x2 = X.sp := hFr.2.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  have hsp := G.sp
  have hlo := G.lo
  have htr := tr_ge G
  have h8 := (trq G hTr).1
  have hs0 := hTr.1.sponge
  simp only [GenF.Layouts.Transcript.sponge, BitVec.add_zero] at hs0
  have hk4 := nsBase_lt' hs0.inv
  have hcnt : M.getMem (X.tr + 320#64) = BitVec.ofNat 64 (nsBase t6.sponge).nPending := hs0.nPending
  obtain ⟨kk, hkk⟩ : ∃ kk, (nsBase t6.sponge).nPending = kk := ⟨_, rfl⟩
  rw [hkk] at e10 hcnt hk4
  have hR := And.intro h2 (And.intro e8 (And.intro e10 (And.intro h22 (And.intro e12 (And.intro e13 (And.intro e16
    (And.intro e19 (And.intro h23 (And.intro h24 (And.intro h26 (And.intro h9 (And.intro h25 h27))))))))))))
  replace hHo : True → Ho X V bS bL bF bC r M := fun _ => hHo
  replace hH : True → Heap X (bOs ++ bC ++ bF ++ bL ++ bS) (vkS 20 X.ls) M := fun _ => hH
  replace hTr : True → _ := fun _ => hTr
  replace hEV : True → _ := fun _ => hEV
  replace G : True → Geo X := fun _ => G
  replace hP0 : True → P773 X V os t6 w r M := fun _ => hP0
  replace hs0 : True → _ := fun _ => hs0
  clear e8 e10 e12 e13 e16 e19
  interval_cases kk
  all_goals
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [1572, 2480] with [hL]
  all_goals
    rw [hcnt]
    apply k
    refine post773 (G trivial) (hP0 trivial) hkk (by simp only [Proof.Transcript.pushMem]) (Tactic.rf_get_x2 ..)
      ((Tactic.rf_get_x9 ..).trans h9.symm)
      ((Tactic.rf_get_x12 ..).trans hR_5.symm) ((Tactic.rf_get_x13 ..).trans hR_6.symm)
      ((Tactic.rf_get_x16 ..).trans hR_7.symm) ((Tactic.rf_get_x19 ..).trans hR_8.symm) (Tactic.rf_get_x15 ..)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x20 ..) ((Tactic.rf_get_x22 ..).trans h22.symm)
      ((Tactic.rf_get_x23 ..).trans h23.symm) ((Tactic.rf_get_x24 ..).trans h24.symm)
      ((Tactic.rf_get_x25 ..).trans h25.symm) ((Tactic.rf_get_x26 ..).trans h26.symm)
      ((Tactic.rf_get_x27 ..).trans h27.symm)


/-! ## Labels 786 to 795: the check -/

/-- **Label 796, the check passed or skipped**: what part H keeps, `RunO` and the continuation from the inputs on,
the transcript at `t7`, the slot's `Vec` in `x18`, `x21`, `x20`, the word at `0x40`, `0x38`. -/
def P796 (X : Ctx) (V : Vals) (t7 : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bC bOs, Ho X V bS bL bF bC r M ∧ RunO X V t7 ∧
    Cont X (kInputs X.shape V.cl (V.outs X)) (vkInputsFail X.shape V.cl) t7 ∧
    Heap X (bOs ++ bC ++ bF ++ bL ++ bS) (vkS 20 X.ls) M ∧ Tr X t7 M ∧
    EVecW M (r .x18) (r .x21) (r .x20) V.os.1 bOs ∧
    M.getMem (X.at_ 0x40) = (Model.limbs V.w).1 ∧ M.getMem (X.at_ 0x38) = (Model.limbs V.w).2

/-- The check passes. -/
theorem wc_pass {t : Model.TState} {c : Prop} [Decidable c] (h : c) :
    (Model.TM.whenChecked (Model.TM.require c)).run t = some ((), t) := by
  by_cases hc : t.checked <;>
    simp [Model.TM.whenChecked, Model.TM.checked, Model.TM.require, StateT.run, bind, StateT.bind, h, hc]; rfl

/-- **Label 786's facts but the registers of the word and the row, through `E::mul`'s frame.** -/
theorem p786_mul {X : Ctx} (G : Geo X) {V : Vals} {os : List E × List E × E} {w : E} {t7 : Model.TState}
    {r r' : Reg → Word} {M M' : MachineState} (hP : P786 X V os w t7 r M)
    (hk : FrameW (StackW X.env X.sp (fun _ => False)) M M') (hc : M'.code = M.code)
    (e2 : r' .x2 = X.sp) (e9 : r' .x9 = r .x9) (e18 : r' .x18 = r .x18) (e21 : r' .x21 = r .x21)
    (e20 : r' .x20 = r .x20) (e22 : r' .x22 = r .x22) (e23 : r' .x23 = r .x23) (e24 : r' .x24 = r .x24)
    (e25 : r' .x25 = r .x25) (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) :
    ∃ bS bL bF bC bOs t5 t6, Ho X V bS bL bF bC r' M' ∧ RunL X V 12 t5 ∧
      Cont X (kTail X.shape X.inst (V.first X) V.cl V.c) (vkTailFail X.shape (V.first X) V.cl V.c) t5 ∧
      (Model.openRust X.shape (V.first X) 1 (X.shape.segments - 1) V.c).run t5 = some (os, t6) ∧
      Model.TM.nextScalar.run t6 = some (w, t7) ∧ Heap X (bOs ++ bC ++ bF ++ bL ++ bS) (vkS 20 X.ls) M' ∧
      Tr X t7 M' ∧ EVecW M' (r' .x18) (r' .x21) (r' .x20) os.1 bOs ∧
      M'.getMem (X.at_ 0x40) = (Model.limbs w).1 ∧ M'.getMem (X.at_ 0x38) = (Model.limbs w).2 := by
  obtain ⟨bS, bL, bF, bC, bOs, t5, t6, hHo, hRL, hK, hrun, hw, hH, hTr, hEV, -, -, s40, s38, -⟩ := hP
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hW : ∀ a, StackW X.env X.sp (fun _ => False) a → X.env.stackLimit.toNat ≤ a.toNat ∧
      a.toNat < X.sp.toNat := fun a ha => by rcases ha with h | h; exacts [h, h.elim]
  have hFr' := Fr.keep_gen G hHo.1 hk (fun a ha => by
      have := hW a ha
      exact ⟨.inl ⟨this.1, show a.toNat < (X.regs .x2).toNat by rw [G.x2]; omega⟩, .inl (by omega),
        .inr (by omega)⟩) hc e2
  obtain ⟨⟨g, hat, -⟩, -, -, -⟩ := id hH
  have nB : ∀ c ∈ bOs ++ bC ++ bF ++ bL ++ bS, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.stop →
      M'.getMem x = M.getMem x := fun c hc x h1 h2 => by
    have := block_heap hat (List.mem_append_left _ hc)
    exact hk x fun h => by have := hW x h; simp only [Hole.stop] at h2; omega
  have sk : ∀ o, o < 0xa50 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho =>
    hk _ fun h' => by have := hW _ h'; have := G.at (o := o) ho; omega
  have hHo' := Ho.keep G hHo hFr' (fun o h1 h2 h3 => sk o (by omega))
    (fun c hc => nB c (by
      simp only [List.mem_append] at hc ⊢; rcases hc with ((h | h) | h) | h <;> simp only [h, true_or, or_true]))
    e9 e22 e23 e24 e25 e26 e27
  refine ⟨bS, bL, bF, bC, bOs, t5, t6, hHo', hRL, hK, hrun, hw, heap_keep (fun a ha => (hW a ha).1) hH hk,
    tr_keep G hTr hk fun a ha => ⟨(hW a ha).1, by have := (hW a ha).2; omega⟩, ?_,
    (sk 0x40 (by norm_num)).trans s40, (sk 0x38 (by norm_num)).trans s38⟩
  rw [e18, e21, e20]
  exact evecW_move hEV fun c hc => nB c (by simp [hc])

/-- **Label 796 from label 786**, through `E::mul`'s frame, where the check passed or was skipped. -/
theorem post786 {X : Ctx} (G : Geo X) {V : Vals} {os : List E × List E × E} {w : E} {t7 : Model.TState}
    {r r' : Reg → Word} {M M' : MachineState} (hP : P786 X V os w t7 r M)
    (hwc : (Model.TM.whenChecked (Model.TM.require (os.2.1.getD 0 0 * w = os.2.2))).run t7 = some ((), t7))
    (hk : FrameW (StackW X.env X.sp (fun _ => False)) M M') (hc : M'.code = M.code)
    (e2 : r' .x2 = X.sp) (e9 : r' .x9 = r .x9) (e18 : r' .x18 = r .x18) (e21 : r' .x21 = r .x21)
    (e20 : r' .x20 = r .x20) (e22 : r' .x22 = r .x22) (e23 : r' .x23 = r .x23) (e24 : r' .x24 = r .x24)
    (e25 : r' .x25 = r .x25) (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) :
    P796 X { V with os := os, w := w } t7 r' M' := by
  obtain ⟨bS, bL, bF, bC, bOs, t5, t6, hHo, hRL, hK, hrun, hw, hH, hTr, hEV, s40, s38⟩ :=
    p786_mul G hP hk hc e2 e9 e18 e21 e20 e22 e23 e24 e25 e26 e27
  have hO := out_ok (Ctx.depth12 hHo.1.1) hRL hK hrun hw hwc
  exact ⟨bS, bL, bF, bC, bOs, hHo, hO.1, hO.2, hH, hTr, hEV, s40, s38⟩

/-- **Label 929 from label 786** where the check failed, through `E::mul`'s frame. -/
theorem e929_of {X : Ctx} (G : Geo X) {V : Vals} {os : List E × List E × E} {w : E} {t7 : Model.TState}
    {r r' : Reg → Word} {M M' : MachineState} (hP : P786 X V os w t7 r M) (hc7 : t7.checked)
    (hne : os.2.1.getD 0 0 * w ≠ os.2.2)
    (hk : FrameW (StackW X.env X.sp (fun _ => False)) M M') (hc : M'.code = M.code)
    (e2 : r' .x2 = X.sp) (e9 : r' .x9 = r .x9) (e18 : r' .x18 = r .x18) (e21 : r' .x21 = r .x21)
    (e20 : r' .x20 = r .x20) (e22 : r' .x22 = r .x22) (e23 : r' .x23 = r .x23) (e24 : r' .x24 = r .x24)
    (e25 : r' .x25 = r .x25) (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) (e12 : r' .x12 = 8#64) :
    E929 X r' M' := by
  obtain ⟨bS, bL, bF, bC, bOs, t5, t6, hHo, hRL, hK, hrun, hw, hH, hTr, hEV, -, -⟩ :=
    p786_mul G hP hk hc e2 e9 e18 e21 e20 e22 e23 e24 e25 e26 e27
  obtain ⟨hFr, -, hSr, -, -, -, -, -, -, -, -, h26, h9, -, -, h23, -, -⟩ := id hHo
  exact ⟨⟨bS, bL, bF, bC, bOs, ⟨hFr, mnone_out (Ctx.depth12 hFr.1) hK hrun hw hc7 hne, hSr.1, h23⟩,
    hH.mono (vkS_le 20 X.ls), hHo.drops, evecW_eb hEV, h26, h9⟩, .inl e12⟩

/-- A slot of this frame is off a callee's stack. -/
theorem nstk {X : Ctx} (G : Geo X) {o : Nat} (ho : o < 0xa50) :
    ¬ StackW X.env X.sp (fun _ => False) (X.sp + BitVec.ofNat 64 o) := by
  have := G.fr ho
  rintro (h | h)
  · omega
  · exact h

set_option maxHeartbeats 4000000 in
set_option rv_sym.heap true in
/-- **Labels 786 to 795**: on a checked transcript `E::mul` and the two limb compares (to 929); to label 796. -/
theorem b786 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals}
    {os : List E × List E × E} {w : E} {t7 : Model.TState} {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (hP : P786 X V os w t7 r M)
    (k : ∀ r' M', P796 X { V with os := os, w := w } t7 r' M' → AtO p i Q ret X.top rest 1592 r' M')
    (k929 : ∀ r' M', E929 X r' M' → AtO p i Q ret X.top rest 1858 r' M') :
    AtO p i Q ret X.top rest 1572 r M := by
  have G := Geo.of he F hE
  subst he
  have hP0 := hP
  obtain ⟨bS, bL, bF, bC, bOs, t5, t6, hHo, hRL, hK, hrun, hw, hH, hTr, hEV, s80, s30, s40, s38, e12, e13, e16, e19,
    e15⟩ := hP
  obtain ⟨hFr, -, hSr, -, -, -, -, -, -, -, -, h26, h9, h25, h22, h23, h24, h27⟩ := id hHo
  have hd12 := Ctx.depth12 hFr.1
  have hp := F.hp
  have hL := F.hL
  have h2 : r .x2 = X.sp := hFr.2.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  have hsp := G.sp
  have hlo := G.lo
  have hal : X.top.toNat % 16 = 0 := F.al
  have hSt : X.env.Static M := hFr.2.2.2.2.1
  have hR := And.intro h2 (And.intro e12 (And.intro e13 (And.intro e16 (And.intro e19 (And.intro h22 (And.intro h23
    (And.intro h24 (And.intro h26 (And.intro h9 (And.intro h25 h27))))))))))
  replace hHo : True → Ho X V bS bL bF bC r M := fun _ => hHo
  replace hH : True → Heap X (bOs ++ bC ++ bF ++ bL ++ bS) (vkS 20 X.ls) M := fun _ => hH
  replace hTr : True → _ := fun _ => hTr
  replace hEV : True → _ := fun _ => hEV
  replace G : True → Geo X := fun _ => G
  replace hP0 : True → P786 X V os w t7 r M := fun _ => hP0
  by_cases hc7 : t7.checked
  · have h15 : ¬ r .x15 = 0#64 := fun h => (e15.1 h) hc7
    have hroom := F.room n.mul (by simp [Needs.all])
    have hM := F.hM
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [1592, 1858] with [hL] using [hM]
    all_goals try arm_absurd h15
    all_goals
      have hpd := prod_limbs (a := os.2.1.getD 0 0) (x10 := (Model.limbs w).1) (x11 := (Model.limbs w).2) rfl rfl
      have m80 : m1.getMem (X.sp + 128#64) = (Model.limbs os.2.2).1 :=
        (hret1_14 _ (nstk (G trivial) (by norm_num))).trans s80
      have m30 : m1.getMem (X.sp + 48#64) = (Model.limbs os.2.2).2 :=
        (hret1_14 _ (nstk (G trivial) (by norm_num))).trans s30
    · rw [hpd, m80] at hc
      exact k929 _ _ (e929_of (G trivial) (hP0 trivial) hc7 (fun e => hc (by rw [e])) hret1_14 hret1_18
        (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x9 ..).trans h9.symm) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x21 ..)
        (Tactic.rf_get_x20 ..) ((Tactic.rf_get_x22 ..).trans h22.symm) ((Tactic.rf_get_x23 ..).trans h23.symm)
        ((Tactic.rf_get_x24 ..).trans h24.symm) ((Tactic.rf_get_x25 ..).trans h25.symm)
        ((Tactic.rf_get_x26 ..).trans h26.symm) ((Tactic.rf_get_x27 ..).trans h27.symm) (Tactic.rf_get_x12 ..))
    · rw [hpd, m30] at hc
      exact k929 _ _ (e929_of (G trivial) (hP0 trivial) hc7 (fun e => hc (by rw [e])) hret1_14 hret1_18
        (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x9 ..).trans h9.symm) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x21 ..)
        (Tactic.rf_get_x20 ..) ((Tactic.rf_get_x22 ..).trans h22.symm) ((Tactic.rf_get_x23 ..).trans h23.symm)
        ((Tactic.rf_get_x24 ..).trans h24.symm) ((Tactic.rf_get_x25 ..).trans h25.symm)
        ((Tactic.rf_get_x26 ..).trans h26.symm) ((Tactic.rf_get_x27 ..).trans h27.symm) (Tactic.rf_get_x12 ..))
    · rw [hpd, m80] at hc_2
      rw [hpd, m30] at hc
      exact k _ _ (post786 (G trivial) (hP0 trivial) (wc_pass (limbs_inj' (Prod.ext hc_2 hc))) hret1_14 hret1_18
        (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x9 ..).trans h9.symm) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x21 ..)
        (Tactic.rf_get_x20 ..) ((Tactic.rf_get_x22 ..).trans h22.symm) ((Tactic.rf_get_x23 ..).trans h23.symm)
        ((Tactic.rf_get_x24 ..).trans h24.symm) ((Tactic.rf_get_x25 ..).trans h25.symm)
        ((Tactic.rf_get_x26 ..).trans h26.symm) ((Tactic.rf_get_x27 ..).trans h27.symm))
  · have h15 : r .x15 = 0#64 := e15.2 hc7
    have hR' := And.intro h15 hR
    unfold AtO
    rv_introT hR'
    rv_symTH hp stop [1592, 1858] with [hL]
    exact k _ _ (post786 (G trivial) (hP0 trivial) (whenChecked_skip' (by simpa using hc7) _) (FrameW.refl _ _) rfl
      (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x9 ..).trans h9.symm) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x20 ..) ((Tactic.rf_get_x22 ..).trans h22.symm) ((Tactic.rf_get_x23 ..).trans h23.symm)
      ((Tactic.rf_get_x24 ..).trans h24.symm) ((Tactic.rf_get_x25 ..).trans h25.symm)
      ((Tactic.rf_get_x26 ..).trans h26.symm) ((Tactic.rf_get_x27 ..).trans h27.symm))

/-! ## Labels 796 to 811: the outputs' point by `concat` -/

/-- **The memory after labels 796 to 801**: the table of `instance` and the slot at `0x5c0`. -/
abbrev st796 (X : Ctx) (M : MachineState) (a b : Word) : MachineState :=
  (((M.setMem (X.sp + 1472#64) (M.getMem (X.sp + 80#64))).setMem (X.sp + 1480#64) (M.getMem (X.sp + 136#64))).setMem
    (X.sp + 1488#64) a).setMem (X.sp + 1496#64) b

/-- The words labels 796 to 811 write in this frame: the slots `0x28`, `0x30`, the point's header at `0x1c0`, the
table. -/
def W796 (X : Ctx) (a : Word) : Prop :=
  (X.sp.toNat + 0x28 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x38) ∨
    (X.sp.toNat + 0x1c0 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x1d8) ∨
    (X.sp.toNat + 0x5c0 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x5e0)

theorem fw796 {X : Ctx} (G : Geo X) (M : MachineState) (a b : Word) : FrameW (W796 X) M (st796 X M a b) := by
  have w : ∀ o, 0x5c0 ≤ o → o < 0x5e0 → W796 X (X.sp + BitVec.ofNat 64 o) := fun o h1 h2 => by
    have := G.fr (o := o) (by omega); exact .inr (.inr ⟨by omega, by omega⟩)
  exact ((((FrameW.refl _ M).setMem (w 1472 (by norm_num) (by norm_num))).setMem
    (w 1480 (by norm_num) (by norm_num))).setMem (w 1488 (by norm_num) (by norm_num))).setMem
    (w 1496 (by norm_num) (by norm_num))

theorem st796_rd {X : Ctx} (G : Geo X) (M : MachineState) (a b : Word) :
    (st796 X M a b).getMem (X.sp + 1472#64) = M.getMem (X.sp + 80#64) ∧
    (st796 X M a b).getMem (X.sp + 1480#64) = M.getMem (X.sp + 136#64) ∧
    (st796 X M a b).getMem (X.sp + 1488#64) = a ∧ (st796 X M a b).getMem (X.sp + 1496#64) = b := by
  have nf : ∀ o o', o < 0xa50 → o' < 0xa50 → o ≠ o' →
      X.sp + BitVec.ofNat 64 o ≠ X.sp + BitVec.ofNat 64 o' :=
    fun o o' h1 h2 h3 => ne_toNat (by rw [G.fr h1, G.fr h2]; omega)
  simp only [st796]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals repeat (first
    | rw [MachineState.getMem_setMem_eq]
    | rw [MachineState.getMem_setMem_ne (nf _ _ (by norm_num) (by norm_num) (by norm_num))])

/-- **A slice of a `Vec<E>`** whose buffer is a block in use, read through the table: readable, apart from the
point's header at `0x1c0`, off the free heap. -/
theorem slice796 {X : Ctx} (G : Geo X) (DG : Drops.Geo X) {M M' : MachineState} {g : LHeap} {lv : List Hole}
    (hat : AllocAt X.env.alloc M g lv) {cap ptr len : Word} {es : List E} {b : List Hole}
    (h : EVecW M cap ptr len es b) (hb : ∀ c ∈ b, c ∈ lv) (hk : FrameW (W796 X) M M') {a : Word}
    (h0 : M'.getMem a = ptr) (h1 : M'.getMem (a + 8#64) = len) :
    SliceEAt X.env X.sp M' a es ∧ (es = [] ∨ Apart (M'.getMem a) (eB * es.length) (X.sp + 448#64) vecB ∧
      OffFree X.env lv (M'.getMem a) (eB * es.length)) := by
  have hs := ESliceH.of_evecW (sp := X.sp) h DG.hae (fun c hc => block_heap hat (hb c hc))
  have hstk := DG.stk
  have hroom := DG.room
  have hsp := sp_toNat DG.top (X := X)
  have i2 : X.env.alloc.top = 0x78000000 := by rw [DG.hae]; rfl
  have t448 : (X.sp + 448#64).toNat = X.sp.toNat + 448 := G.fr (o := 448) (by norm_num)
  obtain ⟨hl, hle, hlt, hB, hES⟩ := h
  have hblk : es = [] ∨ ∃ c, c ∈ b ∧ c.addr = ptr.toNat ∧ 16 * es.length ≤ c.size := by
    rcases hB with ⟨h0', -⟩ | ⟨-, c, rfl, hca, hcs⟩
    · left; apply List.length_eq_zero_iff.1; omega
    · right; exact ⟨c, by simp, hca, by have := le_alignSize (16 * cap.toNat); omega⟩
  refine ⟨sliceAt_of h0 h1 ⟨hs.1, elist_frame hs.2.1 hk fun w hw1 hw2 hw => ?_, hs.2.2⟩, ?_⟩
  · simp only [List.length_map] at hw2
    rcases hblk with h0' | ⟨c, hc, hca, hcs⟩
    · rw [h0'] at hw2; simp at hw2; omega
    · have := block_heap hat (hb c hc)
      rcases hw with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  · rcases hblk with h0' | ⟨c, hc, hca, hcs⟩
    · exact .inl h0'
    · right
      rw [h0]
      have := block_heap hat (hb c hc)
      refine ⟨.inl (by simp only [eB, GenF.Layouts.E.byteSize]; omega),
        .inr (.inr ⟨c, hb c hc, by omega, by simp only [eB, GenF.Layouts.E.byteSize]; omega⟩)⟩

/-- **The outputs' point's two slices** for `concat`: `instance` and the slot, read through the table the stores
of labels 796 to 801 lay at `0x5c0`. -/
theorem sl796 {X : Ctx} (G : Geo X) (DG : Drops.Geo X) {M : MachineState} {g : LHeap} {lv : List Hole}
    (hat : AllocAt X.env.alloc M g lv) (hlv : ∀ c ∈ X.live, c ∈ lv) (hIn : InstH X M) (hq : ReqOk X)
    (s50 : M.getMem (X.at_ 0x50) = X.ip) (s88 : M.getMem (X.at_ 0x88) = BitVec.ofNat 64 X.ls)
    {cap ptr len : Word} {es : List E} {b : List Hole} (hEV : EVecW M cap ptr len es b) (hb : ∀ c ∈ b, c ∈ lv)
    (k : Nat) (hk : k < [X.inst, es].length) :
    SliceEAt X.env X.sp (st796 X M ptr len) (X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * k)) [X.inst, es][k] ∧
      ([X.inst, es][k] = [] ∨
        Apart ((st796 X M ptr len).getMem (X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * k)))
          (eB * [X.inst, es][k].length) (X.sp + 448#64) vecB ∧
        OffFree X.env lv ((st796 X M ptr len).getMem (X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * k)))
          (eB * [X.inst, es][k].length)) := by
  have hsp := G.sp
  have hlo := G.lo
  have hhi := G.hi
  have hrd := st796_rd G M ptr len
  have hfw := fw796 G M ptr len
  have t1472 : (X.sp + 1472#64).toNat = X.sp.toNat + 1472 := G.fr (o := 1472) (by norm_num)
  have t448 : (X.sp + 448#64).toNat = X.sp.toNat + 448 := G.fr (o := 448) (by norm_num)
  simp only [List.length_cons, List.length_nil] at hk
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · obtain ⟨-, -, -, -, -, ⟨⟨-, -, hw⟩, hoff, -⟩, -⟩ := G.pre
    rw [G.x2] at hw
    rw [show X.regs .x14 = X.ip from rfl] at hw hoff
    have hlen := hq.1
    have e0 : (st796 X M ptr len).getMem (X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * 0)) = X.ip := by
      rw [show X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * 0) = X.sp + 1472#64 by simp]; exact hrd.1.trans s50
    have e1 : (st796 X M ptr len).getMem (X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * 0) + 8#64) =
        X.regs .x15 := by
      rw [show X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * 0) + 8#64 = X.sp + 1480#64 by
        rw [BitVec.add_assoc, BitVec.add_assoc]; rfl, hrd.2.1, hIn.1]
      exact s88.trans (by rw [hlen])
    have hw' : X.ip.toNat + 16 * X.inst.length ≤ X.env.stackLimit.toNat ∨ X.top.toNat ≤ X.ip.toNat := by
      rcases hw with h0 | ⟨-, -, h⟩
      · have := hq.2.2; rw [h0] at hlen; simp at hlen; omega
      · simpa [GenF.Layouts.E.byteSize] using h
    refine ⟨sliceAt_of e0 e1 ⟨hIn.1, elist_frame hIn.2.1 hfw fun w h1 h2 hW => ?_, hIn.2.2⟩, .inr ?_⟩
    · simp only [List.getElem_cons_zero, List.length_map] at h2
      change X.ip.toNat ≤ w.toNat at h1
      rcases hW with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
    refine of_get (P := fun x => Apart x (eB * X.inst.length) (X.sp + 448#64) vecB ∧
      OffFree X.env lv x (eB * X.inst.length)) e0 ⟨?_, ?_⟩
    · unfold Apart; simp only [eB, vecB, GenF.Layouts.E.byteSize, GenF.Layouts.Vec.byteSize]
      omega
    · simp only [eB, GenF.Layouts.E.byteSize] at hoff ⊢
      rcases hoff with h0 | ⟨h1, h2⟩ | ⟨b, hb, h1, h2⟩
      · exact .inl h0
      · exact .inr (.inl ⟨by omega, by omega⟩)
      · exact .inr (.inr ⟨b, hlv b hb, by omega, by omega⟩)
  · exact slice796 G DG hat hEV hb hfw (by rw [BitVec.add_assoc]; exact hrd.2.2.1)
      (by rw [BitVec.add_assoc, BitVec.add_assoc]; exact hrd.2.2.2)

/-- The two slices' lengths read back from the table: `log_steps` and `6`. -/
theorem sum796 {X : Ctx} (G : Geo X) {m : MachineState} (h0 : m.getMem (X.sp + 1480#64) = BitVec.ofNat 64 X.ls)
    (h1 : m.getMem (X.sp + 1496#64) = BitVec.ofNat 64 6) (hls : X.ls ≤ 0x10000000) :
    (List.map (fun k => (m.getMem (X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * k + sliceLen))).toNat)
      (List.range 2)).sum = X.ls + 6 := by
  have hsp := G.sp
  have hhi := G.hi
  have t1472 : (X.sp + 1472#64).toNat = X.sp.toNat + 1472 := G.fr (o := 1472) (by norm_num)
  have hsl : sliceB = 16 ∧ sliceLen = 8 := ⟨rfl, rfl⟩
  have t8 : X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * 0 + sliceLen) = X.sp + 1480#64 := by
    apply BitVec.eq_of_toNat_eq
    have t2 : (X.sp + 1480#64).toNat = X.sp.toNat + 1480 := G.fr (o := 1480) (by norm_num)
    rw [Rv64mc.toNat_add_ofNat (by rw [t1472, hsl.1, hsl.2]; omega), t1472, t2, hsl.1, hsl.2]
  have t24 : X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * 1 + sliceLen) = X.sp + 1496#64 := by
    apply BitVec.eq_of_toNat_eq
    have t2 : (X.sp + 1496#64).toNat = X.sp.toNat + 1496 := G.fr (o := 1496) (by norm_num)
    rw [Rv64mc.toNat_add_ofNat (by rw [t1472, hsl.1, hsl.2]; omega), t1472, t2, hsl.1, hsl.2]
  rw [range2_sum]
  show (m.getMem (X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * 0 + sliceLen))).toNat +
    (m.getMem (X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * 1 + sliceLen))).toNat = _
  rw [t8, t24, h0, h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem vkS21_eq (ls : Nat) : vkS 21 ls = vkS 20 ls + allocP (16 * (ls + 6)) := by
  rw [vkS_succ]; simp [charges]

/-- **No room for `concat`** (the stop at label 806). -/
theorem noRoom806 {X : Ctx} (G : Geo X) (h : ReqOk X)
    (hnr : ¬ Room X.env.alloc (X.τ + vkS 20 X.ls) (allocP (16 * (X.ls + 6)))) :
    ¬ Room X.env.alloc X.τ (vkPR X.regs X.m) := by
  intro hr
  apply hnr
  have hP := vkS_le 21 X.ls
  rw [vkS21_eq] at hP
  unfold Room at hr ⊢
  rw [vkPR_eq G h] at hr
  omega

/-- **The heap after a call that allocates**: its new blocks first, the bound raised by its charge, under any frame
that keeps the blocks in use. -/
theorem heap_new {X : Ctx} {W : Word → Prop} {bs bufs : List Hole} {δ D : Nat} {M M' : MachineState}
    {h' : LHeap} {live' : List Hole} (hH : Heap X bs δ M) (hA' : AllocAt X.env.alloc M' h' live')
    (hr : PostRel (bs ++ X.live) [] (X.τ + δ) D live') (hp : live'.Perm (bufs ++ (bs ++ X.live)))
    (hfr : ∀ b ∈ bufs, b ∉ bs ++ X.live) (hk : FrameW W M M')
    (hnb : ∀ c ∈ bs ++ X.live, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.addr + c.size → ¬ W x) :
    Heap X (bufs ++ bs) (δ + D) M' := by
  obtain ⟨⟨g, hat, hhi⟩, hnd, hown, hlv⟩ := hH
  have hbt : X.env.alloc.bottom ≤ X.env.alloc.top := by have := X.env.alloc_ok; unfold AllocEnv.Ok at this; omega
  have hhi2 : h'.list.hi ≤ X.τ + δ + D := by
    by_cases hroom : X.τ + δ + D ≤ X.env.alloc.top
    · exact PostRel.hi_le hat.1 hhi hA'.1 hr hroom
        (le_trans (by have := GhostOk.bottom_le_hi hat.1 hbt; have := hat.1.1; omega) hhi)
    · have h1 := hA'.1.2.2.1.hi_le_top
      have h2 := hA'.1.2.1
      omega
  have hp' : live'.Perm (bufs ++ bs ++ X.live) := by simpa only [List.append_assoc] using hp
  have hnd' := hp'.nodup_iff.1 (canon_nodup hA'.1.2.2.1)
  refine ⟨⟨h', BytecodeNew.AllocAt.perm hA' hp', by omega⟩, (List.nodup_append.1 hnd').1, fun c hc => ?_,
    fun b hb a ha => ?_⟩
  · rcases List.mem_append.1 hc with hc | hc
    · have hc' : c ∈ live' := hp.mem_iff.2 (List.mem_append_left _ hc)
      have hnl := hfr c hc
      exact ⟨fun h => hnl (List.mem_append_right _ h), by have := hr.2 c hc' hnl; omega,
        (block_heap hA' hc').2.2⟩
    · obtain ⟨h1, h2, h3⟩ := hown c hc
      exact ⟨h1, by omega, h3⟩
  · have hbl : b ∈ bs ++ X.live := List.mem_append_right _ hb
    unfold Hole.Mem at ha
    simp only [Hole.stop] at ha
    rw [hk a (hnb b hbl a ha.1 ha.2)]
    exact hlv b hb a (by unfold Hole.Mem; simp only [Hole.stop]; exact ha)

/-- **The transcript kept** by a step at `sp` and stores into the stack. -/
theorem tr_keepS {X : Ctx} (G : Geo X) (DG : Drops.Geo X) {lv : List Hole} (hlv : ∀ b ∈ X.live, b ∈ lv)
    {W : Word → Prop} {t : Model.TState} {M M' : MachineState} (hT : Tr X t M) (hk : FrameW W M M')
    (hW : ∀ a, W a → StepW X.env lv X.sp a ∨ (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat)) :
    Tr X t M' := by
  have hsp := G.sp
  have hlo := G.lo
  have htr := tr_ge G
  have hstk := DG.stk
  have hs := hT.1.sponge
  simp only [GenF.Layouts.Transcript.sponge, BitVec.add_zero] at hs
  have hs' : Rv64mc.Spec.Transcript.SpongeAt M' X.tr t.sponge :=
    hs.keep (by simp only [Layouts.Sponge.byteSize]; omega) fun x hx => by
      have h1 := hx.1
      have h2 := hx.2
      simp only [Layouts.Sponge.byteSize] at h2
      refine hk x fun h => ?_
      rcases hW x h with h | h
      · rcases DG.stepW h with h | h | h <;> omega
      · omega
  exact tr_gen G DG.hae hT hk (fun a h => (hW a h).elim (fun h => .inl (h.mono hlv (by omega)))
    fun h => .inl (StepW.stack h.1 h.2)) hs'

/-- **Label 812, the outputs' point made**: at `0x1c0` (`bO`) with its capacity in `x19`, its pointer and length
copied to `0x30`, `0x28`; the slot's buffer `bOs` left to free (`x18` its capacity, `x21` its pointer). -/
def P812 (X : Ctx) (V : Vals) (t7 : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bC bOs bO, Ho X V bS bL bF bC r M ∧ RunO X V t7 ∧
    Cont X (kInputs X.shape V.cl (V.outs X)) (vkInputsFail X.shape V.cl) t7 ∧
    Heap X (bO ++ bOs ++ bC ++ bF ++ bL ++ bS) (vkS 21 X.ls) M ∧ Tr X t7 M ∧ EB (r .x21) (r .x18) bOs ∧
    EVecAtH M (X.at_ 0x1c0) ((X.inst ++ V.os.1).map Model.limbs) bO ∧ r .x19 = M.getMem (X.at_ 0x1c0) ∧
    M.getMem (X.at_ 0x30) = M.getMem (X.at_ 0x1c8) ∧ M.getMem (X.at_ 0x28) = M.getMem (X.at_ 0x1d0) ∧
    M.getMem (X.at_ 0x40) = (Model.limbs V.w).1 ∧ M.getMem (X.at_ 0x38) = (Model.limbs V.w).2

/-- The slots `0x28` and `0x30`, written by labels 808 to 811. -/
def W28 (X : Ctx) (a : Word) : Prop := X.sp.toNat + 0x28 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x38

/-- The words labels 796 to 811 write: this frame's (`W796`) and `concat`'s step. -/
def W806 (X : Ctx) (lv : List Hole) (a : Word) : Prop := W796 X a ∨ StepW X.env lv X.sp a

set_option maxHeartbeats 1600000 in
/-- **Label 812, the outputs' point made**, from `concat`'s frame and post and the copies of labels 807 to 811. -/
theorem post796 {X : Ctx} (G : Geo X) (DG : Drops.Geo X) {V : Vals} {t7 : Model.TState} {r r' : Reg → Word}
    {M m1 M' : MachineState} {bS bL bF bC bOs : List Hole} {h' : LHeap} {live' bufs : List Hole}
    (hHo : Ho X V bS bL bF bC r M) (hRO : RunO X V t7)
    (hK : Cont X (kInputs X.shape V.cl (V.outs X)) (vkInputsFail X.shape V.cl) t7)
    (hH : Heap X (bOs ++ bC ++ bF ++ bL ++ bS) (vkS 20 X.ls) M) (hTr : Tr X t7 M)
    (hEV : EVecW M (r .x18) (r .x21) (r .x20) V.os.1 bOs)
    (s40 : M.getMem (X.at_ 0x40) = (Model.limbs V.w).1) (s38 : M.getMem (X.at_ 0x38) = (Model.limbs V.w).2)
    (h14 : ∀ a, ¬(StepW X.env (bOs ++ bC ++ bF ++ bL ++ bS ++ X.live) X.sp a ∨
      ((X.sp + 448#64).toNat ≤ a.toNat ∧ a.toNat < (X.sp + 448#64).toNat + 24)) →
      m1.getMem a = (st796 X M (r .x21) (r .x20)).getMem a) (hc1 : m1.code = M.code)
    (hA' : AllocAt X.env.alloc m1 h' live')
    (hr : PostRel (bOs ++ bC ++ bF ++ bL ++ bS ++ X.live) [] (X.τ + vkS 20 X.ls) (allocP (16 * (X.ls + 6))) live')
    (hp : live'.Perm (bufs ++ (bOs ++ bC ++ bF ++ bL ++ bS ++ X.live)))
    (hfr : ∀ b ∈ bufs, b ∉ bOs ++ bC ++ bF ++ bL ++ bS ++ X.live)
    (hEV' : EVecAtH m1 (X.sp + 448#64) ((X.inst ++ V.os.1).map Model.limbs) bufs)
    (hM : M' = (m1.setMem (X.sp + 48#64) (m1.getMem (X.sp + 456#64))).setMem (X.sp + 40#64)
      (m1.getMem (X.sp + 464#64)))
    (e2 : r' .x2 = X.sp) (e9 : r' .x9 = r .x9) (e18 : r' .x18 = r .x18) (e19 : r' .x19 = m1.getMem (X.sp + 448#64))
    (e21 : r' .x21 = r .x21) (e22 : r' .x22 = r .x22) (e23 : r' .x23 = r .x23) (e24 : r' .x24 = r .x24)
    (e25 : r' .x25 = r .x25) (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) : P812 X V t7 r' M' := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hstk := DG.stk
  have i2 : X.env.alloc.top = 0x78000000 := by rw [DG.hae]; rfl
  have t448 : (X.sp + 448#64).toNat = X.sp.toNat + 448 := G.fr (o := 448) (by norm_num)
  have t48 : (X.sp + 48#64).toNat = X.sp.toNat + 48 := G.fr (o := 48) (by norm_num)
  have t40 : (X.sp + 40#64).toNat = X.sp.toNat + 40 := G.fr (o := 40) (by norm_num)
  obtain ⟨⟨g, hat, -⟩, -, -, -⟩ := id hH
  have hk1 : FrameW (W806 X (bOs ++ bC ++ bF ++ bL ++ bS ++ X.live)) M m1 := fun a ha =>
    (h14 a fun h => ha (h.elim (fun h => .inr h) fun h => .inl (.inr (.inl ⟨by omega, by omega⟩)))).trans
      (fw796 G M _ _ a fun h => ha (.inl h))
  have hk2 : FrameW (W28 X) m1 M' := by
    rw [hM]; exact ((FrameW.refl _ m1).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩
  have hk0 : FrameW (W806 X (bOs ++ bC ++ bF ++ bL ++ bS ++ X.live)) M M' := fun a ha =>
    (hk2 a fun h => ha (.inl (.inl h))).trans (hk1 a ha)
  have hlv : ∀ c ∈ X.live, c ∈ bOs ++ bC ++ bF ++ bL ++ bS ++ X.live := fun c hc => List.mem_append_right _ hc
  have hW : ∀ a, W806 X (bOs ++ bC ++ bF ++ bL ++ bS ++ X.live) a → X.Wr a ∧
      (a.toNat < X.sp.toNat + 0x9e8 ∨ X.top.toNat ≤ a.toNat) ∧
      (a.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ a.toNat) := fun a h => by
    rcases h with h | h
    · have : X.sp.toNat + 0x28 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x5e0 := by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      exact ⟨.inl ⟨by omega, show a.toNat < (X.regs .x2).toNat by rw [G.x2]; omega⟩, .inl (by omega),
        .inr (by omega)⟩
    · exact stepW_fr G (h.mono hlv (le_refl _))
  have hFr' : Fr X r' _ := Fr.keep_gen G hHo.1 hk0 hW (by rw [hM]; simp only [MachineState.code_setMem]; exact hc1) e2
  have nW : ∀ c ∈ bOs ++ bC ++ bF ++ bL ++ bS ++ X.live, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.addr + c.size →
      ¬ W806 X (bOs ++ bC ++ bF ++ bL ++ bS ++ X.live) x := fun c hc x h1 h2 h => by
    have := block_heap hat hc
    rcases h with (⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩) | h
    any_goals omega
    exact DG.notW_blk hat.1 hc x h1 h2 h
  have sk : ∀ o, o < 0xa50 → (o + 8 ≤ 0x28 ∨ (0x38 ≤ o ∧ o + 8 ≤ 0x1c0) ∨ (0x1d8 ≤ o ∧ o + 8 ≤ 0x5c0) ∨ 0x5e0 ≤ o) →
      M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho h' => hk0 _ fun h => by
    have := G.at ho
    rcases h with (⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩) | h
    any_goals omega
    rcases DG.stepW h with h | h | h <;> omega
  have s2 : ∀ o, o < 0xa50 → (o + 8 ≤ 0x28 ∨ 0x38 ≤ o) →
      M'.getMem (X.at_ o) = m1.getMem (X.at_ o) := fun o ho h' => hk2 _ fun h => by
    have := G.at ho
    unfold W28 at h; omega
  have hHo' := Ho.keep G hHo hFr' (fun o h1 h2 h3 => sk o (by omega) (by omega))
    (fun c hc x h1 h2 => hk0 x (nW c (by
      simp only [List.mem_append] at hc ⊢; rcases hc with ((h | h) | h) | h <;> simp only [h, true_or, or_true])
      x h1 (by simpa only [Hole.stop] using h2))) e9 e22 e23 e24 e25 e26 e27
  have hH1 := heap_new hH hA' hr hp hfr hk1 nW
  rw [← vkS21_eq] at hH1
  have hH2 := heap_keep (fun a ha => by unfold W28 at ha; omega) hH1 hk2
  have hEVo : EVecAtH M' (X.at_ 0x1c0) ((X.inst ++ V.os.1).map Model.limbs) bufs := by
    have hEV2 : EVecAtH m1 (X.at_ 0x1c0) ((X.inst ++ V.os.1).map Model.limbs) bufs := hEV'
    refine EVecAtH.move hEV2 (fun o ho => ?_) fun c hc y h1 h2 => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr,
        GenF.Layouts.Vec.len] at ho
      rcases ho with rfl | rfl | rfl <;> rw [Drops.at_add] <;> exact s2 _ (by norm_num) (by norm_num)
    · have := block_heap hA' (hp.mem_iff.2 (List.mem_append_left _ hc))
      exact hk2 y fun h => by unfold W28 at h; simp only [Hole.stop] at h2; omega
  have n4840 : X.sp + 48#64 ≠ X.sp + 40#64 := ne_toNat (by rw [t48, t40]; omega)
  refine ⟨bS, bL, bF, bC, bOs, bufs, hHo', hRO, hK, by simpa only [List.append_assoc] using hH2,
    tr_keepS G DG hlv hTr hk0 fun a h => h.elim (fun h => .inr (by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩)) .inl,
    by rw [e21, e18]; exact evecW_eb hEV, hEVo, e19.trans (s2 0x1c0 (by norm_num) (by norm_num)).symm, ?_,
    ?_, (sk 0x40 (by norm_num) (by norm_num)).trans s40, (sk 0x38 (by norm_num) (by norm_num)).trans s38⟩
  · rw [s2 0x1c8 (by norm_num) (by norm_num), hM]
    show MachineState.getMem (MachineState.setMem _ (X.sp + 40#64) _) (X.sp + 48#64) = _
    rw [MachineState.getMem_setMem_ne n4840, MachineState.getMem_setMem_eq]; rfl
  · rw [s2 0x1d0 (by norm_num) (by norm_num), hM]
    show MachineState.getMem (MachineState.setMem _ (X.sp + 40#64) _) (X.sp + 40#64) = _
    rw [MachineState.getMem_setMem_eq]; rfl

set_option maxHeartbeats 4000000 in
set_option rv_sym.heap true in
/-- **Labels 796 to 811**: the table of `instance` and the slot, the outputs' point by `concat` at `0x1c0`, its
header copied. -/
theorem b796 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t7 : Model.TState}
    {r : Reg → Word} {M : MachineState} (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret)
    (hst : Stops X p Q) (hP : P796 X V t7 r M) (k : ∀ r' M', P812 X V t7 r' M' → AtO p i Q ret X.top rest 1624 r' M') :
    AtO p i Q ret X.top rest 1592 r M := by
  have G := Geo.of he F hE
  have hP0 := hP
  obtain ⟨bS, bL, bF, bC, bOs, hHo, hRO, hK, hH, hTr, hEV, s40, s38⟩ := hP
  obtain ⟨hFr, -, -, ⟨s50, s88⟩, -, -, -, -, -, -, -, h26, h9, h25, h22, h23, h24, h27⟩ := id hHo
  have DG := Drops.Geo.of he F hFr.1
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  subst he
  have hH0 := hH
  obtain ⟨⟨g, hat, hhi⟩, -, -, -⟩ := hH
  have hp := F.hp
  have hL := F.hL
  have hCc := F.hCc
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  obtain ⟨i1, i2, i3, i4, -, i6, -, -, -, -, i11, i12⟩ := imgFacts hae
  obtain ⟨af1, af2, af3, af4⟩ := allocFacts X.env hWM
  have hsp := G.sp
  have hlo := G.lo
  have hroom : X.env.stackLimit.toNat + 0xa50 + n.concat ≤ X.top.toNat := F.room _ (by simp [Needs.all])
  have h2 : r .x2 = X.sp := hFr.2.1
  have hl := X.env.layout
  have hstl := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hal := F.al
  obtain ⟨t5, t6, hRL, -⟩ := id hRO
  have hq : ReqOk X := RunL.req G hRL
  have hls := ls_le G hq
  have hos6 := (RunO.os_length (Ctx.depth12 hFr.1) hRO).1
  have hIn : InstH X M := instH_of G hFr.2.2.2.1
  have hSt : X.env.Static M := hFr.2.2.2.2.1
  have h20 : r .x20 = BitVec.ofNat 64 6 := hEV.1.trans (by rw [hos6])
  replace G : True → Geo X := fun _ => G
  replace hFr : True → Fr X r M := fun _ => hFr
  replace hTr : True → Tr X t7 M := fun _ => hTr
  replace hH0 : True → Heap X (bOs ++ bC ++ bF ++ bL ++ bS) (vkS 20 X.ls) M := fun _ => hH0
  replace hHo : True → Ho X V bS bL bF bC r M := fun _ => hHo
  replace hIn : True → InstH X M := fun _ => hIn
  replace hEV : True → EVecW M (r .x18) (r .x21) (r .x20) V.os.1 bOs := fun _ => hEV
  replace hP0 : True → P796 X V t7 r M := fun _ => hP0
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE
  unfold AtO
  rv_introT h2
  have t1472 : (X.sp + 1472#64).toNat = X.sp.toNat + 1472 := (G trivial).fr (o := 1472) (by norm_num)
  have t448 : (X.sp + 448#64).toNat = X.sp.toNat + 448 := (G trivial).fr (o := 448) (by norm_num)
  have hrd0 := fun (_ : True) => st796_rd (G trivial) M (r .x21) (r .x20)
  rv_symTH hp stop [1624] with [hL] using [hCc [X.inst, V.os.1] (bOs ++ bC ++ bF ++ bL ++ bS ++ X.live) []
    (X.τ + vkS 20 X.ls)]
  · simp
  · rfl
  · right
    simp only [sliceB, GenF.Layouts.SliceE.byteSize, List.length_cons, List.length_nil]
    rw [inWindow_iff, BitVec.toNat_ofNat, t1472]
    omega
  · right; left
    simp only [sliceB, GenF.Layouts.SliceE.byteSize, List.length_cons, List.length_nil]
    rw [t1472]
    omega
  · exact sl796 (G trivial) DG hat (fun c hc => List.mem_append_right _ hc) (hIn trivial) hq s50 s88 (hEV trivial)
      (fun c hc => by simp [hc])
  · right; left
    simp only [vecB, GenF.Layouts.Vec.byteSize]
    rw [t448]
    omega
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append, hos6, hq.1, eB,
      GenF.Layouts.E.byteSize]
    omega
  · exact ⟨g, allocAt_frame hat (fw796 (G trivial) M _ _) fun a h => keepA_out hat.1 (by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega), by simp, hhi⟩
  · intro fr st r' m' hs hacc
    refine hst fr st r' m' ⟨hs.1, .inl (noRoom806 (G trivial) hq fun hr => hs.2 ?_)⟩ hacc
    convert hr using 3
    exact sum796 (G trivial) ((hrd0 trivial).2.1.trans s88) ((hrd0 trivial).2.2.2.trans h20) hls
  obtain ⟨h', live', hA', hr, bufs, hperm, hfr, hEV'⟩ := hret1_16
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hEV'
  apply k
  refine post796 (G trivial) DG (hHo trivial) hRO hK (hH0 trivial) (hTr trivial) (hEV trivial) s40 s38
    (fun a ha => hret1_14 a fun hw => ha ?_) (by rw [hret1_17]; simp only [MachineState.code_setMem]) hA' ?_ hperm
    hfr hEV' rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rcases hw with h | ⟨h1, h2⟩ | h
    · exact .inl (.inl h)
    · exact .inr ⟨h1, h2⟩
    · exact .inl (.inr (.inr h))
  · convert hr using 3
    exact (sum796 (G trivial) ((hrd0 trivial).2.1.trans s88) ((hrd0 trivial).2.2.2.trans h20) hls).symm
  all_goals dsimp only [Tactic.rf]

/-! ## Labels 812 to 822: the slot's buffer freed -/

/-- **Label 823 from what part H keeps**, the point at `0x1c0` and the word. -/
theorem c823_of {X : Ctx} {V : Vals} {t7 : Model.TState} {bS bL bF bC bO : List Hole} {r : Reg → Word}
    {M : MachineState} (hHo : Ho X V bS bL bF bC r M) (hH : Heap X (bO ++ bC ++ bF ++ bL ++ bS) (vkS 21 X.ls) M)
    (hRO : RunO X V t7) (hTr : Tr X t7 M)
    (hK : Cont X (kInputs X.shape V.cl (V.outs X)) (vkInputsFail X.shape V.cl) t7)
    (hEV : EVecAtH M (X.at_ 0x1c0) ((X.inst ++ V.os.1).map Model.limbs) bO) (h19 : r .x19 = M.getMem (X.at_ 0x1c0))
    (s30 : M.getMem (X.at_ 0x30) = M.getMem (X.at_ 0x1c8)) (s28 : M.getMem (X.at_ 0x28) = M.getMem (X.at_ 0x1d0))
    (s40 : M.getMem (X.at_ 0x40) = (Model.limbs V.w).1) (s38 : M.getMem (X.at_ 0x38) = (Model.limbs V.w).2)
    (h20 : r .x20 = r .x26) : C823 X V t7 r M := by
  obtain ⟨hFr, hSh, hSr, hSi, hSB, hEVL, hcF, s70, s100, hcC, hSz, e26, e9, e25, e22, e23, e24, e27⟩ := hHo
  exact ⟨bS, bL, bF, bC, bO, ⟨hFr, hSr, hSB, hEVL, hcF, s70, s100, hcC, hSz, h20.trans e26, e9, e23, e27⟩, hH, hRO,
    hTr, hK, hSh, hSi.2, hEV, h19, s30, s28, s40, s38, e25, e22, e24⟩

/-- `Ho` under other registers that agree on the ones it reads. -/
theorem Ho.regs {X : Ctx} (G : Geo X) {V : Vals} {bS bL bF bC : List Hole} {r r' : Reg → Word} {M : MachineState}
    (h : Ho X V bS bL bF bC r M) (h2 : r' .x2 = X.sp) (h9 : r' .x9 = r .x9) (h22 : r' .x22 = r .x22)
    (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24) (h25 : r' .x25 = r .x25) (h26 : r' .x26 = r .x26)
    (h27 : r' .x27 = r .x27) : Ho X V bS bL bF bC r' M :=
  Ho.keep G h ⟨h.1.1, h2, h.1.2.2⟩ (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) h9 h22 h23 h24 h25 h26 h27

set_option maxHeartbeats 1600000 in
/-- **Label 823 after the free**: from `P812`'s facts with the slot's block `blk` first, `deallocate`'s frame and
post at `m1` and the `used` store. -/
theorem post818 {X : Ctx} (G : Geo X) (DG : Drops.Geo X) {V : Vals} {t7 : Model.TState}
    {bS bL bF bC bO : List Hole} {blk : Hole} {r r' : Reg → Word} {M m1 : MachineState} {g : LHeap} {l' : HoleList}
    {used' : Nat} {v : Word} (hHo : Ho X V bS bL bF bC r M)
    (hH : Heap X (blk :: (bO ++ bC ++ bF ++ bL ++ bS)) (vkS 21 X.ls) M) (hRO : RunO X V t7) (hTr : Tr X t7 M)
    (hK : Cont X (kInputs X.shape V.cl (V.outs X)) (vkInputsFail X.shape V.cl) t7)
    (hEV : EVecAtH M (X.at_ 0x1c0) ((X.inst ++ V.os.1).map Model.limbs) bO) (h19 : r .x19 = M.getMem (X.at_ 0x1c0))
    (s30 : M.getMem (X.at_ 0x30) = M.getMem (X.at_ 0x1c8)) (s28 : M.getMem (X.at_ 0x28) = M.getMem (X.at_ 0x1d0))
    (s40 : M.getMem (X.at_ 0x40) = (Model.limbs V.w).1) (s38 : M.getMem (X.at_ 0x38) = (Model.limbs V.w).2)
    (hat : AllocAt X.env.alloc M g (blk :: (bO ++ bC ++ bF ++ bL ++ bS) ++ X.live))
    (hhi : g.list.hi ≤ X.τ + vkS 21 X.ls) (hd : g.list.deallocate blk.addr blk.size = some l')
    (hf : FrameW (StepW X.env (bO ++ bC ++ bF ++ bL ++ bS ++ X.live) X.sp) M m1)
    (hS : X.env.Static m1) (hc : m1.code = M.code)
    (hA : AllocAtS X.env (m1.setMem allocA v) ⟨l', used'⟩ (bO ++ bC ++ bF ++ bL ++ bS ++ X.live))
    (e2 : r' .x2 = X.sp) (e9 : r' .x9 = r .x9) (e19 : r' .x19 = r .x19) (e20 : r' .x20 = r .x26)
    (e22 : r' .x22 = r .x22) (e23 : r' .x23 = r .x23) (e24 : r' .x24 = r .x24) (e25 : r' .x25 = r .x25)
    (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) : C823 X V t7 r' (m1.setMem allocA v) := by
  obtain ⟨hEnt, -, hsv, hFW, -, hcode⟩ := hHo.1
  obtain ⟨-, hnd, hbs, hlv⟩ := hH
  have hsA : StepW X.env (bO ++ bC ++ bF ++ bL ++ bS ++ X.live) X.sp allocA :=
    StepW.static (by rw [DG.hae]; decide) (by rw [DG.hae]; decide)
  have hf2 : FrameW (StepW X.env (bO ++ bC ++ bF ++ bL ++ bS ++ X.live) X.sp) M (m1.setMem allocA v) :=
    hf.setMem hsA
  have hlv2 : ∀ c ∈ X.live, c ∈ bO ++ bC ++ bF ++ bL ++ bS ++ X.live := fun c hc => List.mem_append_right _ hc
  have hgl := hat.1
  have hcode2 : (m1.setMem allocA v).code = X.m.code := by rw [MachineState.code_setMem, hc, hcode]
  have hsl := DG.stk
  have hroom := DG.room
  have hg := hA.get.1
  have hFr' : Fr X r' (m1.setMem allocA v) := by
    refine ⟨hEnt, e2, fun k hk => ?_, FrameW.trans hFW hf2 fun a h => StepW.heapW h (fun c hc _ => hlv2 c hc)
      (by rw [hEnt.1, sp_toNat DG.top]; omega), X.env.static_setMem hS ?_, hcode2⟩
    · have hk' : k < 13 := by simpa [savedRegs] using hk
      rw [DG.slot hf2 (by omega)]; exact hsv k hk
    · have := X.env.layout
      have hok := X.env.alloc_ok
      unfold AllocEnv.Ok at hok
      rw [DG.hae] at hok this; simp only [AllocEnv.image] at hok this
      show 0xa0002008 < _ ∨ _ ≤ 0xa0002008; omega
  have sl : ∀ o, o < 0xa50 → (m1.setMem allocA v).getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho => DG.slot hf2 ho
  have hHo' := Ho.keep G hHo hFr' (fun o _ h2 _ => sl o (by omega))
    (fun c hc x h1 h2 => hf2 x (DG.notW_blk hg (by
      simp only [List.mem_append] at hc ⊢; rcases hc with ((h | h) | h) | h <;> simp only [h, true_or, or_true])
      x h1 (by simpa only [Hole.stop] using h2))) e9 e22 e23 e24 e25 e26 e27
  refine c823_of hHo' ⟨⟨_, hA.get, le_trans (free_hi hgl (List.mem_cons_self ..) hd) hhi⟩, hnd.of_cons,
      fun c hc => hbs c (List.mem_cons_of_mem _ hc), fun c hc a ha => ?_⟩ hRO (tr_keep_step G DG hlv2 hTr hf2) hK
    (DG.evec hg (fun c hc => by simp [hc]) hf2 (by norm_num) hEV) (by rw [e19, h19, sl _ (by norm_num)])
    (by rw [sl _ (by norm_num), sl _ (by norm_num)]; exact s30)
    (by rw [sl _ (by norm_num), sl _ (by norm_num)]; exact s28)
    ((sl _ (by norm_num)).trans s40) ((sl _ (by norm_num)).trans s38) (e20.trans e26.symm)
  simp only [Hole.Mem, Hole.stop] at ha
  exact (hf2 _ (DG.notW_blk hg (hlv2 c hc) a (by omega) (by omega))).trans (hlv c hc a (by
    simp only [Hole.Mem, Hole.stop]; omega))

set_option maxHeartbeats 4000000 in
/-- **Labels 812 to 822**: the slot's buffer freed where its capacity is nonzero, `x20` set to the claim's `mu`
capacity. -/
theorem b812 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t7 : Model.TState}
    {r : Reg → Word} {M : MachineState} (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret)
    (hP : P812 X V t7 r M) (k : ∀ r' M', C823 X V t7 r' M' → AtO p i Q ret X.top rest 1646 r' M') :
    AtO p i Q ret X.top rest 1624 r M := by
  have G := Geo.of he F hE
  obtain ⟨bS, bL, bF, bC, bOs, bO, hHo, hRO, hK, hH, hTr, hEB, hEV, h19, s30, s28, s40, s38⟩ := hP
  have hFr := hHo.1
  have DG := Drops.Geo.of he F hFr.1
  subst he
  have hp := F.hp
  have hL := F.hL
  have hae := DG.hae
  have hwin := DG.win
  have h2 : r .x2 = X.sp := hFr.2.1
  have h23 : r .x23 = allocA := hHo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  by_cases h0 : r .x18 = 0#64
  · rw [h0] at hEB
    rw [eb_zero hEB, List.append_nil] at hH
    have hR := And.intro h2 (And.intro h23 h0)
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [1646] with [hL]
    all_goals try exact absurd rfl hc
    exact k _ _ (c823_of (Ho.regs G hHo (Tactic.rf_get_x2 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x22 ..)
      ((Tactic.rf_get_x23 ..).trans h23.symm) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..)
      (Tactic.rf_get_x27 ..)) hH hRO hTr hK hEV ((Tactic.rf_get_x19 ..).trans h19) s30 s28 s40 s38
      ((Tactic.rf_get_x20 ..).trans (Tactic.rf_get_x26 ..).symm))
  · obtain ⟨blk, rfl, hba, hbsz⟩ := eb_one hEB h0
    have hH' : Heap X (blk :: (bO ++ bC ++ bF ++ bL ++ bS)) (vkS 21 X.ls) M :=
      hH.perm (List.perm_iff_count.2 fun a => by
        simp only [List.count_append, List.count_cons, List.count_nil]; omega)
    obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hH'
    obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hat.1.2.2.1 (List.mem_cons_self ..)
    have hgD := F.hD.site hae (b := blk)
      (lv := blk :: (bO ++ bC ++ bF ++ bL ++ bS ++ X.live)) (List.mem_cons_self ..)
      (List.erase_cons_head ..) hd' (A := allocA) (by rw [hae]; rfl)
    have hA' : AllocAtS X.env M g (blk :: (bO ++ bC ++ bF ++ bL ++ bS ++ X.live)) := AllocAtS.intro hat
    have hroom := DG.room
    have hsp := sp_toNat DG.top
    have hWs : WindowsH X.env X.sp M := (hwin.after hFr.2.2.2.2.2).callee (by omega)
    have hR := And.intro h2 h23
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [1646] with [hL] using [hgD]
    all_goals try exact absurd hc h0
    · exact hFr.2.2.2.2.1
    · rw [hae]; rfl
    · decide
    any_goals (first | decide | exact (hwin.after (hret1_19.trans hFr.2.2.2.2.2)).noCodeAt (by decide) (by decide))
    apply k
    exact post818 G DG hHo hH' hRO hTr hK hEV h19 s30 s28 s40 s38 hat hhi hd' hret1_14 hret1_15 hret1_19
      hret1_18 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..)
      (Tactic.rf_get_x22 ..)
      ((Tactic.rf_get_x23 ..).trans h23.symm) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..)
      (Tactic.rf_get_x27 ..)

/-! ## Part H -/

/-- **H**: labels 682 to 822, the outputs' `open`, the word, its check, their point, the slot freed; or the three
`Err`s. -/
theorem outputs_proof : OutputsGoal env p i L n need := by
  intro X Q ret rest V t5 r M he F hE hst hC k k917 k925 k929
  exact b682 he F hE hst hC fun _ _ h1 =>
    b734 he F hE h1 (fun _ _ _ _ _ h2 => b764 he F hE h2 fun _ _ h3 => b773 he F hE h3 fun _ _ _ h4 =>
      b786 he F hE h4 (fun _ _ h5 => b796 he F hE hst h5 fun _ _ h6 => b812 he F hE h6 fun _ _ h7 => k _ _ _ _ h7)
        k929) k917 k925

end Rv64mc.ProofF.Keccak.VerifyKeccak

/--
info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.outputs_proof' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs in #print axioms Rv64mc.ProofF.Keccak.VerifyKeccak.outputs_proof
