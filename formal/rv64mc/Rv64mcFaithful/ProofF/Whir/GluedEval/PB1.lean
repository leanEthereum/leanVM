/-
  Rv64mcFaithful.ProofF.Whir.GluedEval.PB1

  **`B1Goal`** (labels 0 to 58, 68 to 82, 1494, 1495): from the entry G0, the prologue (the thirteen saves) and the
  variant's test; `Ood`'s `eq_eval` and its `Ok` stored, or the dimension check's `Err` stored, to GX; else the
  weight's fields to the frame, `subspace_roots(ml)`, `n` and `8 n` (never `n = 0`: the roots are `ml + 1`), the
  inverses' buffer from `allocate_first_fit(ALLOC + 8, 8, 8 n)` (its failure to `halt`, the stop's `¬ Room`), `used +=
  size`, to the inverses' loop head G2 at root 0. Six executor runs: `s0` (label 0), `s1` (1 to 19), `sOod` (68 to
  76), `sErr` (77 to 81), `sR` (20 to 40, to `N41`), `sA` (41 to 58, 1494, 1495).

  ## Main definitions

  * `B1.sv`: the memory after the saves; `B1.N41`: the state after the roots

  ## Main results

  * `B1.pro_fr`: the frame after the prologue
  * `B1.wt_of`: the weight and the point kept by a step at the entry's top
  * `B1.n41_of`, `B1.g2_of`: the state after the roots, G2 after the inverses' buffer
  * `b1_proof`
-/

import Rv64mcFaithful.ProofF.Whir.GluedEval.PB2

namespace Rv64mc.ProofF.Whir.GluedEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Heap (StepW allocAt_keep toNat_neg)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr allocFacts keepA_out allocAt_frame)

namespace B1

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.GluedWeight.Evaluate.Link}
  {n need : Nat} {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}

/-! ## Words -/

theorem ne_tn {a b : Word} (h : a.toNat ≠ b.toNat) : a ≠ b := fun e => h (congrArg BitVec.toNat e)

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => h (by
  have := congrArg BitVec.toNat e
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this)

theorem sm_off {M : MachineState} {t v : Word} {c d : Nat} (hc : c < 2 ^ 64) (hd : d < 2 ^ 64) (h : c ≠ d) :
    (M.setMem (t + BitVec.ofNat 64 d) v).getMem (t + BitVec.ofNat 64 c) = M.getMem (t + BitVec.ofNat 64 c) :=
  MachineState.getMem_setMem_ne fun he => ofNat_ne hc hd h ((BitVec.add_right_inj t).1 he)

theorem fws {P : Word → Prop} {M M' : MachineState} {q v : Word} (h : FrameW P M M') (hq : P q) :
    FrameW P M (M'.setMem q v) := h.setMem hq

/-! ## The prologue -/

/-- **The thirteen saves** (labels 1 to 13). -/
def sv (X : Ctx) : MachineState :=
  ((((((((((((X.m.setMem (X.sp + 440#64) (X.regs Reg.x1)).setMem (X.sp + 432#64) (X.regs Reg.x8)).setMem
    (X.sp + 424#64) (X.regs Reg.x9)).setMem (X.sp + 416#64) (X.regs Reg.x18)).setMem
    (X.sp + 408#64) (X.regs Reg.x19)).setMem (X.sp + 400#64) (X.regs Reg.x20)).setMem
    (X.sp + 392#64) (X.regs Reg.x21)).setMem (X.sp + 384#64) (X.regs Reg.x22)).setMem
    (X.sp + 376#64) (X.regs Reg.x23)).setMem (X.sp + 368#64) (X.regs Reg.x24)).setMem
    (X.sp + 360#64) (X.regs Reg.x25)).setMem (X.sp + 352#64) (X.regs Reg.x26)).setMem
    (X.sp + 344#64) (X.regs Reg.x27)

/-- The words of the entry's stack below its top. -/
def StkW (X : Ctx) (a : Word) : Prop := X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat

theorem at_stk (hH : Hyp env p i L n need X Q ret top) {o : Nat} (ho : o < 0x1c0) :
    StkW X (X.sp + BitVec.ofNat 64 o) := by
  have := hH.sp_add_toNat ho
  have := hH.sp_toNat
  have := hH.room
  unfold StkW
  rw [hH.x2]
  omega

theorem stk_step {lv : List Hole} {a : Word} (h : StkW X a) : StepW X.env lv (X.regs .x2) a :=
  StepW.stack h.1 h.2

/-- A word apart from the frame reads through the saves. -/
theorem sv_get (hH : Hyp env p i L n need X Q ret top) {a : Word}
    (h : a.toNat < X.sp.toNat ∨ top.toNat ≤ a.toNat) : (sv X).getMem a = X.m.getMem a := by
  have := hH.sp_toNat
  have := hH.room
  have hn : ∀ o, o < 0x1c0 → a ≠ X.sp + BitVec.ofNat 64 o := fun o ho =>
    ne_tn (by rw [hH.sp_add_toNat ho]; omega)
  unfold sv
  simp (disch := exact hn _ (by decide)) only [MachineState.getMem_setMem_ne]

theorem pro_stk (hH : Hyp env p i L n need X Q ret top) : FrameW (StkW X) X.m (sv X) := by
  unfold sv
  repeat refine fws ?_ (at_stk hH (by decide))
  exact FrameW.refl _ _

/-- **The frame after the prologue.** -/
theorem pro_fr (hH : Hyp env p i L n need X Q ret top) (hS0 : X.env.Static X.m) {r : Reg → Word}
    (h2 : r .x2 = X.sp) : Fr X r (sv X) := by
  have hk := pro_stk hH
  have hwf := hH.wf
  unfold WinFacts at hwf
  refine ⟨h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 13
  · exact hk.mono fun a ha => HeapW.stack ha.1 ha.2
  · exact X.env.static_frameW hS0 hk fun a ha => .inr (by unfold StkW at ha; omega)
  · unfold sv; simp only [MachineState.code_setMem]
  all_goals unfold sv Ctx.at_; simp (disch := omega) only [sm_off, MachineState.getMem_setMem_eq]

/-! ## The weight's header -/

/-- **The weight's header words are in a window.** -/
theorem hdr_win (hH : Hyp env p i L n need X Q ret top) {c : Nat} (hc : c + 8 ≤ 56) :
    inWindow (X.regs .x11 + BitVec.ofNat 64 c) 8 = true := by
  obtain ⟨-, ha, hR, -⟩ := hH.pre
  have e := (hH.hdr_out (c := c) (by omega)).1
  unfold ReadOk at hR
  rcases hR with h0 | ⟨hw, -⟩
  · simp [GenF.Layouts.GluedWeight.byteSize] at h0
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  have hlt := (X.regs .x11).isLt
  rw [inWindow_iff] at hw ⊢
  rw [BitVec.toNat_ofNat, h64, Nat.mod_eq_of_lt (by omega)] at hw
  simp only [GenF.Layouts.GluedWeight.byteSize] at hw
  rw [e]
  omega

theorem hdr_win0 (hH : Hyp env p i L n need X Q ret top) : inWindow (X.regs .x11) 8 = true := by
  simpa using hdr_win hH (c := 0) (by decide)

/-- **The weight's header reads through the saves.** -/
theorem hdr_sv (hH : Hyp env p i L n need X Q ret top) {c : Nat} (hc : c < 56) :
    (sv X).getMem (X.regs .x11 + BitVec.ofNat 64 c) = X.m.getMem (X.regs .x11 + BitVec.ofNat 64 c) := by
  have := hH.sp_toNat
  have := hH.room
  refine sv_get hH ?_
  rcases (hH.hdr_out hc).2.2 with h | h <;> omega

theorem hdr_sv0 (hH : Hyp env p i L n need X Q ret top) : (sv X).getMem (X.regs .x11) = X.m.getMem (X.regs .x11) := by
  simpa using hdr_sv hH (c := 0) (by decide)

/-! ## The first runs -/

set_option rv_sym.heap true in
/-- **The frame's allocation** (label 0). -/
theorem s0 (hH : Hyp env p i L n need X Q ret top)
    (k2 : AtV p i Q ret top rest 2 (updReg X.regs .x2 X.sp) X.m) : AtV p i Q ret top rest 0 X.regs X.m := by
  have hp := hH.2.1.hp
  have hL := hH.2.1.hL
  have hW := hH.win
  have hx2 := hH.x2
  unfold AtV at k2 ⊢
  rv_symTH hp stop [2] with [hL]
  exact k2

set_option rv_sym.heap true in
/-- **The prologue and the variant's test** (labels 1 to 19): `Ood` to label 68, a dimension mismatch to 77, else
to 20. -/
theorem s1 (hH : Hyp env p i L n need X Q ret top)
    (k136 : ∀ r, r .x2 = X.sp → r .x11 = X.regs .x11 → r .x12 = X.regs .x12 → r .x13 = X.regs .x13 →
      r .x15 = X.regs .x10 → X.m.getMem (X.regs .x11) = 18446744073709551615#64 →
      AtV p i Q ret top rest 136 r (sv X))
    (k154 : ∀ r, r .x2 = X.sp → r .x15 = X.regs .x10 → X.m.getMem (X.regs .x11) ≠ 18446744073709551615#64 →
      X.regs .x13 ≠ X.m.getMem (X.regs .x11 + 48#64) → AtV p i Q ret top rest 154 r (sv X))
    (k40 : ∀ r, r .x2 = X.sp → r .x11 = X.regs .x11 → r .x12 = X.regs .x12 → r .x13 = X.regs .x13 →
      r .x15 = X.regs .x10 → X.m.getMem (X.regs .x11) ≠ 18446744073709551615#64 →
      X.regs .x13 = X.m.getMem (X.regs .x11 + 48#64) → AtV p i Q ret top rest 40 r (sv X)) :
    AtV p i Q ret top rest 2 (updReg X.regs .x2 X.sp) X.m := by
  have hp := hH.2.1.hp
  have hL := hH.2.1.hL
  have hW := hH.win
  have hx2 := hH.x2
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hroom := hH.room
  have hsp := hH.sp_toNat
  have w0 := hdr_win0 hH
  have w48 := hdr_win hH (c := 48) (by decide)
  have g0 := hdr_sv0 hH
  have g48 := hdr_sv hH (c := 48) (by decide)
  unfold AtV at k136 k154 k40 ⊢
  unfold sv at g0 g48
  rv_symTH hp stop [136, 154, 40] with [hL]
  · exact w0
  · rw [g0] at hc
    exact k136 _ (by simp [updReg_apply]) (by simp [updReg_apply]) (by simp [updReg_apply])
      (by simp [updReg_apply]) (by simp [updReg_apply]) hc
  · exact w48
  · rw [g0] at hc_1
    rw [g48] at hc
    exact k154 _ (by simp [updReg_apply]) (by simp [updReg_apply]) hc_1 hc
  · rw [g0] at hc_1
    rw [g48] at hc
    exact k40 _ (by simp [updReg_apply]) (by simp [updReg_apply]) (by simp [updReg_apply])
      (by simp [updReg_apply]) (by simp [updReg_apply]) hc_1 hc

/-! ## The slices -/

/-- **A slice of the entry's memory** outside the frame, read through the saves by a callee at the frame's base. -/
theorem esl_sv (hH : Hyp env p i L n need X Q ret top) {sp' ptr len : Word} {xs : List E}
    (h : ESliceH X.env sp' ptr len xs X.m) (hs : top.toNat ≤ sp'.toNat) : ESliceH X.env X.sp ptr len xs (sv X) := by
  have := hH.sp_toNat
  have := hH.room
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, elist_keep h2 fun b hb1 hb2 => ?_, ?_⟩
  · rcases h3 with rfl | ⟨-, -, h4⟩
    · simp at hb2; omega
    · simp only [List.length_map, GenF.Layouts.E.byteSize] at hb2 h4
      exact sv_get hH (by omega)
  · rcases h3 with h | ⟨a, w, h4⟩
    · exact .inl h
    · exact .inr ⟨a, w, by omega⟩

/-- **A `Vec<E>` in blocks of the heap is a slice** at its pointer and length words. -/
theorem evec_slice {e : EnvH} {M : MachineState} {a sp : Word} {xs : List E} {bs : List Hole}
    (h : EVecAtH M a (xs.map Model.limbs) bs) (hb : ∀ b ∈ bs, InHeapB e b)
    (hw : 0x10000000 ≤ e.alloc.bottom ∧ e.alloc.top ≤ 0x78000000) :
    ESliceH e sp (M.getMem (a + 8#64)) (M.getMem (a + 16#64)) xs M := by
  obtain ⟨cap, ptr, buf, ebs, -, hp, hl, hle, -, hpl, hbuf, hn, hel, rfl⟩ := h
  have hlay := e.layout
  simp only [List.length_map, GenF.Layouts.E.byteSize] at hl hle hel hpl hbuf hn
  change M.getMem (a + BitVec.ofNat 64 8) = ptr at hp
  change M.getMem (a + BitVec.ofNat 64 16) = _ at hl
  refine ⟨hl, ⟨by rw [hp, List.length_map]; simp only [GenF.Layouts.E.byteSize]; omega, fun k hk => by
    rw [hp]; simpa using (hel k (by simpa using hk) (by rw [hn]; simpa using hk)).1⟩, ?_⟩
  by_cases hx : xs = []
  · exact .inl hx
  · right
    have hx0 : 0 < xs.length := List.length_pos_iff.2 hx
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · omega
    · obtain ⟨hb1, hb2, hb3⟩ := hb b (by simp)
      have hal := le_alignSize (16 * cap)
      rw [hp]
      simp only [GenF.Layouts.E.byteSize]
      refine ⟨by omega, ?_, .inl (by omega)⟩
      rw [inWindow_iff]; left; omega

/-! ## `Ood` and the dimension check -/

/-- **The frame and the heap at GX** on a path that owns no block: `M1` after a callee's stack from the saves, `M2`
after the slot's stores. -/
theorem gx_frame (hH : Hyp env p i L n need X Q ret top) (hS0 : X.env.Static X.m) {h0 : LHeap}
    (hA0 : AllocAt X.env.alloc X.m h0 X.live) (hh0 : h0.list.hi ≤ X.τ) {r : Reg → Word} {M1 M2 : MachineState}
    (hF1 : FrameW (StackW X.env X.sp fun _ => False) (sv X) M1) (hc1 : M1.code = (sv X).code)
    (hF2 : FrameW (fun a => (X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + 24) M1 M2)
    (hc2 : M2.code = M1.code) (h2 : r .x2 = X.sp) : Fr X r M2 ∧ Hp X M2 [] 0 := by
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hsp := hH.sp_toNat
  have hroom := hH.room
  have hx2 := hH.x2
  have hA1 : AllocAt X.env.alloc M1 h0 X.live := by
    refine allocAt_keep (allocAt_keep hA0 (pro_stk hH) fun a ha => ?_) hF1 fun a ha => ?_
    · unfold StkW at ha; constructor <;> omega
    · rcases ha with ha | ha
      · constructor <;> omega
      · exact ha.elim
  have hok := fun (x : Word) (hx : (X.regs .x10).toNat ≤ x.toNat ∧ x.toNat < (X.regs .x10).toNat + 24) =>
    slot_ok hH hA1 (fun b hb => hb) hx.1 hx.2
  have hFr1 : Fr X r M1 := fr_keepW (pro_fr hH hS0 h2) hF1
    (fun o ho hw => hw.elim (fun hw => by rw [hH.at_toNat ho] at hw; omega) id)
    (fun a ha => ha.elim (fun ha => HeapW.stack ha.1 (by rw [hx2]; omega)) False.elim)
    (fun a ha => ha.elim (fun ha => by omega) False.elim) hc1 h2
  refine ⟨fr_keepW hFr1 hF2 (fun o ho hx => (hok _ hx).1 o ho rfl) (fun a ha => .inr (.inl ha))
    (fun a ha => (hok a ha).2.2.2) hc2 h2,
    ⟨h0, X.live, allocAt_frame hA1 hF2 fun a ha => (hok a ha).2.2.1, by simp, fun b hb => absurd hb (by simp),
      by omega⟩⟩

/-- **The slot's words are in a window.** -/
theorem slot_win (hH : Hyp env p i L n need X Q ret top) {c : Nat} (hc : c ≤ 16) :
    inWindow (X.regs .x10 + BitVec.ofNat 64 c) 8 = true := by
  have hlt := slot_lt hH
  obtain ⟨⟨-, hw, -⟩, -⟩ := hH.pre
  have hw' := inWindow_iff.1 hw
  simp only [GenF.Layouts.ResultE.byteSize] at hw'
  rw [inWindow_iff, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem slot_win0 (hH : Hyp env p i L n need X Q ret top) : inWindow (X.regs .x10) 8 = true := by
  simpa using slot_win hH (c := 0) (by decide)

theorem slot_mem (hH : Hyp env p i L n need X Q ret top) {c : Nat} (hc : c < 24) :
    (X.regs .x10).toNat ≤ (X.regs .x10 + BitVec.ofNat 64 c).toNat ∧
      (X.regs .x10 + BitVec.ofNat 64 c).toNat < (X.regs .x10).toNat + 24 := by
  have hlt := slot_lt hH
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem slot_mem0 :
    (X.regs .x10).toNat ≤ (X.regs .x10).toNat ∧ (X.regs .x10).toNat < (X.regs .x10).toNat + 24 :=
  ⟨le_rfl, by omega⟩

set_option rv_sym.heap true in
/-- **`Ood`** (labels 68 to 76): `eq_eval(point, x)`, its value stored as `Ok`, to GX; its stop the contract's. -/
theorem sOod (hH : Hyp env p i L n need X Q ret top) {pt : List E} (hg : X.g = .ood pt) {h0 : LHeap}
    (hA0 : AllocAt X.env.alloc X.m h0 X.live) (hh0 : h0.list.hi ≤ X.τ)
    (hgw : GluedWeightAtH X.m (X.regs .x11) X.g X.gb) (hgb : ∀ b ∈ X.gb, b ∈ X.live ∧ InHeapB X.env b)
    (kX : ∀ r M, GXAt X r M → AtV p i Q ret top rest 2958 r M) (r : Reg → Word)
    (r2 : r .x2 = X.sp) (r11 : r .x11 = X.regs .x11) (r12 : r .x12 = X.regs .x12) (r13 : r .x13 = X.regs .x13)
    (r15 : r .x15 = X.regs .x10) : AtV p i Q ret top rest 136 r (sv X) := by
  have hpre := hH.pre
  have w16 := hdr_win hH (c := 16) (by decide)
  have w24 := hdr_win hH (c := 24) (by decide)
  have wS := slot_win hH (c := 8) (by decide)
  have wS' := slot_win hH (c := 16) (by decide)
  have wS0 := slot_win0 hH
  have hlt := slot_lt hH
  have hwf := hH.wf
  unfold WinFacts at hwf
  rw [hg] at hgw
  obtain ⟨-, hev⟩ := hgw
  have hY := esl_sv hH (sp' := top) (evec_slice hev (fun b hb => (hgb b hb).2) ⟨hwf.2.2.2.2.1, hwf.2.2.2.2.2.2.1⟩)
    le_rfl
  have a16 : X.regs .x11 + BitVec.ofNat 64 GenF.Layouts.GluedWeight.Ood.f0 + 8#64 = X.regs .x11 + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  have a24 : X.regs .x11 + BitVec.ofNat 64 GenF.Layouts.GluedWeight.Ood.f0 + 16#64 = X.regs .x11 + 24#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [a16, a24, ← hdr_sv hH (c := 16) (by decide), ← hdr_sv hH (c := 24) (by decide)] at hY
  have hXs := esl_sv hH hpre.2.2.2.2.2.1 (by rw [hH.x2])
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hS0 : X.env.Static X.m := hE.1.2.2.1
  have hal := F.al
  have hroom := F.room
  have hsp : X.sp.toNat = top.toNat - 448 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 448) rfl (by omega)
  have hWM : WindowsH X.env top (sv X) := hW.after (by unfold sv; simp only [MachineState.code_setMem])
  have hSv : X.env.Static (sv X) := (pro_fr ⟨rfl, F, hE, hS⟩ hS0 (r := r) r2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hEq := F.hEq pt X.x
  have hR := And.intro r2 (And.intro r11 (And.intro r12 (And.intro r13 r15)))
  unfold AtV at kX ⊢
  rv_introT hR
  rv_symTH hp stop [2958] with [hL] using [hEq]
  any_goals first
    | exact w16 | exact w24 | exact hY.2.1.2 | exact hY.2.2 | exact hXs.2.1.2 | exact hXs.2.2 | exact wS
    | exact wS' | exact wS0
  · intro fr st r' m' ⟨h10, hnone⟩ ha
    exact hS fr st r' m' ⟨h10, .inr ⟨pt, hg, fun e => by simp [Model.eqEvalRust, e] at hnone⟩⟩ ha
  · exact (hWM.after hret1_17).noCodeAt wS0 (by decide)
  · exact (hWM.after (by simp only [MachineState.code_setMem]; exact hret1_17)).noCodeAt wS (by decide)
  · exact (hWM.after (by simp only [MachineState.code_setMem]; exact hret1_17)).noCodeAt wS' (by decide)
  · obtain ⟨v, hv, h10, h11⟩ := hret1_16
    rw [h10, h11]
    have hF2 : FrameW (fun a => (X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + 24) m1
        (((m1.setMem (X.regs .x10) 0#64).setMem (X.regs .x10 + 8#64) (Model.limbs v).1).setMem (X.regs .x10 + 16#64)
          (Model.limbs v).2) :=
      fws (fws (fws (FrameW.refl _ _) slot_mem0) (slot_mem ⟨rfl, F, hE, hS⟩ (c := 8) (by decide)))
        (slot_mem ⟨rfl, F, hE, hS⟩ (c := 16) (by decide))
    obtain ⟨hFr, hHp⟩ := gx_frame ⟨rfl, F, hE, hS⟩ hS0 hA0 hh0 hret1_14 hret1_17 hF2
      (by simp only [MachineState.code_setMem]) (Tactic.rf_get_x2 ..)
    have hev : X.g.evaluate X.x = some v := by rw [hg]; exact hv
    have hδ : gluedP X.g X.x = 0 := by rw [hg]; rfl
    refine kX _ _ ⟨hFr, ?_, hδ ▸ hHp⟩
    rw [hev]
    exact res_store hlt

set_option rv_sym.heap true in
/-- **The dimension check's `Err`** (labels 77 to 81): `InducedBasisDimensions` stored, to GX. -/
theorem sErr (hH : Hyp env p i L n need X Q ret top) {ml : Nat} {qs : List Word} {qw : List E}
    (hg : X.g = .queries ml qs qw) (hml : ml ≠ X.x.length) {h0 : LHeap}
    (hA0 : AllocAt X.env.alloc X.m h0 X.live) (hh0 : h0.list.hi ≤ X.τ)
    (kX : ∀ r M, GXAt X r M → AtV p i Q ret top rest 2958 r M) (r : Reg → Word)
    (r2 : r .x2 = X.sp) (r15 : r .x15 = X.regs .x10) : AtV p i Q ret top rest 154 r (sv X) := by
  have wS := slot_win hH (c := 8) (by decide)
  have wS0 := slot_win0 hH
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hS0 : X.env.Static X.m := hE.1.2.2.1
  have hWM : WindowsH X.env top (sv X) := hW.after (by unfold sv; simp only [MachineState.code_setMem])
  have hR := And.intro r2 r15
  unfold AtV at kX ⊢
  rv_introT hR
  rv_symTH hp stop [2958] with [hL]
  · exact wS0
  · exact hWM.noCodeAt wS0 (by decide)
  · exact wS
  · exact (hWM.after (by simp only [MachineState.code_setMem])).noCodeAt wS (by decide)
  have hF2 : FrameW (fun a => (X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + 24) (sv X)
      (((sv X).setMem (X.regs .x10) 1#64).setMem (X.regs .x10 + 8#64) 18#64) :=
    fws (fws (FrameW.refl _ _) slot_mem0) (slot_mem ⟨rfl, F, hE, hS⟩ (c := 8) (by decide))
  obtain ⟨hFr, hHp⟩ := gx_frame ⟨rfl, F, hE, hS⟩ hS0 hA0 hh0 (FrameW.refl _ _) rfl hF2
    (by simp only [MachineState.code_setMem]) (Tactic.rf_get_x2 ..)
  have hev : X.g.evaluate X.x = none := by
    rw [hg]; simp [Model.GluedWeightRust.evaluate, Model.inducedWeightRust, Ne.symm hml]
  have hδ : gluedP X.g X.x = 0 := by rw [hg]; simp [gluedP, hml]
  have hne : X.regs .x10 + 8#64 ≠ X.regs .x10 := ne_tn (by
    have := (slot_mem ⟨rfl, F, hE, hS⟩ (c := 8) (by decide)); have := slot_lt ⟨rfl, F, hE, hS⟩
    rw [BitVec.toNat_add, show (8#64 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega)
  refine kX _ _ ⟨hFr, ?_, hδ ▸ hHp⟩
  rw [hev]
  refine ⟨?_, ?_, ?_⟩
  · show MachineState.getMem _ _ = _
    rw [MachineState.getMem_setMem_ne hne.symm, MachineState.getMem_setMem_eq]
  · show (MachineState.getMem _ _).toNat < _
    rw [MachineState.getMem_setMem_eq]; decide
  · rintro ⟨pt, h, -⟩
    rw [hg] at h
    cases h


/-! ## The roots -/

theorem rootsLoop_some : ∀ (n : Nat) (roots layer : List BF64), n ≤ layer.length →
    ∃ out, Model.subspaceRootsLoop n roots layer = some out ∧ out.length = roots.length + n
  | 0, roots, _, _ => ⟨roots, rfl, rfl⟩
  | n + 1, roots, layer, h => by
    simp only [Model.subspaceRootsLoop]
    split
    · next he => rw [List.map_eq_nil_iff] at he; subst he; simp at h
    · next first rest he =>
      have hl := congrArg List.length he
      simp only [List.length_map, List.length_cons] at hl
      obtain ⟨out, h1, h2⟩ := rootsLoop_some n (roots ++ [first]) rest (by omega)
      exact ⟨out, h1, by simp at h2; omega⟩

/-- **`subspace_roots(ml)` returns `ml + 1` roots.** -/
theorem roots_len (mu : Nat) : ∃ roots, Model.subspaceRootsRust mu = some roots ∧ roots.length = mu + 1 := by
  obtain ⟨out, h1, h2⟩ := rootsLoop_some mu [1] ((List.range' 1 mu).map Model.kShl) (by simp)
  exact ⟨out, h1, by simpa [Nat.add_comm] using h2⟩

/-- **`subspace_roots(ml)`'s result**: the roots, `ml + 1` of them, at `0x140` owning fresh `bR`. -/
theorem roots_of {lv live' : List Hole} {τ : Nat} {regs r1 : Reg → Word} {m m1 : MachineState} {ml : Nat}
    (h10 : regs .x10 = X.sp + 320#64) (h11 : (regs .x11).toNat = ml) (h : RootsPost lv [] τ regs m r1 m1 live') :
    ∃ roots bR, Model.subspaceRootsRust ml = some roots ∧ roots.length = ml + 1 ∧
      KVecAtH m1 (X.at_ 0x140) (roots.map BF64.toBitVec) bR ∧ FreshH lv live' bR ∧
      m1.getMem (X.sp + 336#64) = BitVec.ofNat 64 roots.length ∧ 8 * roots.length < 2 ^ 64 := by
  obtain ⟨roots, hr, hl⟩ := roots_len ml
  unfold RootsPost at h
  rw [h11, hr] at h
  obtain ⟨bR, hk, hf⟩ := h
  rw [h10] at hk
  refine ⟨roots, bR, hr, hl, hk, hf, ?_, ?_⟩
  · obtain ⟨-, -, -, -, -, -, hlen, -⟩ := hk
    simp only [GenF.Layouts.Vec.len, List.length_map] at hlen
    rw [BitVec.add_assoc] at hlen
    exact hlen
  · unfold KVecAtH PVecAtH VecAtH at hk
    obtain ⟨cap, ptr, -, -, -, -, -, hle, -, hend, -⟩ := hk
    simp only [List.length_map] at hle
    have : GenF.Layouts.K.byteSize = 8 := rfl
    rw [this] at hend
    omega

/-- **`subspace_roots`' write set from the frame** (its slot at `0x140`): a step's at the entry's top. -/
theorem rootsW (hH : Hyp env p i L n need X Q ret top) {regs : Reg → Word} {M : MachineState} {a : Word}
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.sp + 320#64)
    (hw : HeapW X.env X.live [] (SretOut GenF.Layouts.Vec.byteSize) regs M a) :
    StepW X.env X.live (X.regs .x2) a := by
  have := hH.sp_toNat
  have := hH.room
  have e := hH.sp_add_toNat (o := 320) (by decide)
  unfold HeapW MayWriteH at hw
  rw [h2] at hw
  rw [hH.x2]
  rcases hw with h | h | h | h
  · exact .inl ⟨h.1, by omega⟩
  · unfold SretOut at h
    rw [h10, e] at h
    simp only [GenF.Layouts.Vec.byteSize] at h
    exact .inl ⟨by omega, by omega⟩
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- **The weight and the point kept** by a step at the entry's top from the entry's memory. -/
theorem wt_of (hH : Hyp env p i L n need X Q ret top) {ml : Nat} {qs : List Word} {qw : List E} {M : MachineState}
    (hgw : GluedWeightAtH X.m (X.regs .x11) X.g X.gb) (hgb : ∀ b ∈ X.gb, b ∈ X.live ∧ InHeapB X.env b)
    (hg : X.g = .queries ml qs qw) (hF : FrameW (StepW X.env X.live (X.regs .x2)) X.m M) : Wt X M := by
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hwr : ∀ a, StepW X.env X.live (X.regs .x2) a → X.Wr a := fun a ha =>
    StepW.heapW ha (fun b hb _ => hb) le_rfl
  refine ⟨?_, ?_⟩
  · show GluedWeightAtH M (X.regs .x11) X.g X.gb
    rw [hg] at hgw ⊢
    refine gw_keep hgw hF (fun c hc hw => (hH.hdr_out hc).2.1 (hwr _ hw)) fun b hb x h1 h2 hw => ?_
    obtain ⟨hbl, hbh⟩ := hgb b hb
    unfold InHeapB at hbh
    rcases hw with h | h | h | ⟨-, -, h3⟩
    · omega
    · exact h
    · omega
    · exact h3 ⟨b, hbl, List.not_mem_nil, h1, h2⟩
  · obtain ⟨-, -, -, -, -, hX, hK, -, -⟩ := hH.pre
    refine elist_keep hX.2.1 fun a h1 h2' => hF a fun hw => ?_
    simp only [List.length_map] at h2'
    exact hK a h1 (by simpa [GenF.Layouts.E.byteSize] using h2') hw

/-- **A header word is no frame slot.** -/
theorem hdr_ne (hH : Hyp env p i L n need X Q ret top) {c o : Nat} (hc : c < 56) (ho : o < 0x1c0) :
    X.regs .x11 + BitVec.ofNat 64 c ≠ X.sp + BitVec.ofNat 64 o := by
  have h := (hH.hdr_out hc)
  have := hH.sp_toNat
  have := hH.room
  have := hH.sp_add_toNat ho
  refine ne_tn ?_
  rw [h.1, this]
  omega

/-- **After the roots** (label 41): before the subspace, `n > 0` roots owning `bR`, `ALLOC` in `x19`, `8 n` in
`x20`, a step's frame from the entry, the top at most `τ` plus `subspace_roots`' peak. -/
def N41 (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (roots : List K) (bR : List Hole)
    (r : Reg → Word) (M : MachineState) : Prop :=
  PF X ml qs qw roots bR r M ∧ 0 < roots.length ∧ r .x19 = BitVec.ofNat 64 X.env.alloc.heap ∧
    r .x20 = BitVec.ofNat 64 (8 * roots.length) ∧ FrameW (StepW X.env X.live (X.regs .x2)) X.m M ∧
    Hp X M bR (48 * ml + 128)

/-- **`N41` from the state after the roots' call and the stores** of labels 37 to 39. -/
theorem n41_of (hH : Hyp env p i L n need X Q ret top) (hS0 : X.env.Static X.m) {h0 : LHeap}
    (hA0 : AllocAt X.env.alloc X.m h0 X.live) (hh0 : h0.list.hi ≤ X.τ)
    (hgw : GluedWeightAtH X.m (X.regs .x11) X.g X.gb) (hgb : ∀ b ∈ X.gb, b ∈ X.live ∧ InHeapB X.env b)
    {ml : Nat} {qs : List Word} {qw : List E} (hg : X.g = .queries ml qs qw) (hml : ml = X.x.length)
    {Mc : MachineState} {w1 w2 vA : Word} {regs r1 r' : Reg → Word} {m1 : MachineState}
    (hMc : Mc = (((sv X).setMem (X.sp + 24#64) (X.regs .x10)).setMem (X.sp + 88#64) w1).setMem (X.sp + 80#64) w2)
    (hw1 : w1 = X.m.getMem (X.regs .x11 + 8#64)) (hw2 : w2 = X.m.getMem (X.regs .x11 + 32#64))
    (hvA : vA = BitVec.ofNat 64 X.env.alloc.heap)
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.sp + 320#64) (h11 : (regs .x11).toNat = ml)
    (hk : ∀ a, ¬ HeapW X.env X.live [] (SretOut GenF.Layouts.Vec.byteSize) regs Mc a → m1.getMem a = Mc.getMem a)
    (hc : m1.code = Mc.code)
    (hpost : ∃ h' live', AllocAt X.env.alloc m1 h' live' ∧ PostRel X.live [] X.τ (rootsP regs Mc) live' ∧
      RootsPost X.live [] X.τ regs Mc r1 m1 live')
    (r2 : r' .x2 = X.sp) (r8 : r' .x8 = BitVec.ofNat 64 qs.length) (r9 : r' .x9 = X.regs .x12)
    (r19 : r' .x19 = vA) (r20 : r' .x20 = m1.getMem (X.sp + 336#64) <<< 3)
    (r26 : r' .x26 = BitVec.ofNat 64 qw.length) (r27 : r' .x27 = X.regs .x13) :
    ∃ roots bR, N41 X ml qs qw roots bR r' (((m1.setMem (X.sp + 56#64) vA).setMem (X.sp + 32#64)
      (m1.getMem (X.sp + 336#64))).setMem (X.sp + 16#64) (m1.getMem (X.sp + 336#64) <<< 3)) := by
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hsp := hH.sp_toNat
  have hroom := hH.room
  have hx2 := hH.x2
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have e320 := hH.sp_add_toNat (o := 320) (by decide)
  obtain ⟨h', live', hA', hpr, hm⟩ := hpost
  obtain ⟨roots, bR, hr, hrl, hkv, ⟨hperm, hfr⟩, h336, h8n⟩ := roots_of h10 h11 hm
  have hst : ∀ o, o < 0x1c0 → StepW X.env X.live (X.regs .x2) (X.sp + BitVec.ofNat 64 o) := fun o ho =>
    stk_step (at_stk hH ho)
  have hkc : FrameW (StepW X.env X.live (X.regs .x2)) (sv X) Mc := by
    rw [hMc]; exact fws (fws (fws (FrameW.refl _ _) (hst 24 (by decide))) (hst 88 (by decide))) (hst 80 (by decide))
  have hk1 : FrameW (StepW X.env X.live (X.regs .x2)) Mc m1 := fun a ha => hk a fun hw => ha (rootsW hH h2 h10 hw)
  have hkf : FrameW (StepW X.env X.live (X.regs .x2)) m1 (((m1.setMem (X.sp + 56#64) vA).setMem (X.sp + 32#64)
      (m1.getMem (X.sp + 336#64))).setMem (X.sp + 16#64) (m1.getMem (X.sp + 336#64) <<< 3)) :=
    fws (fws (fws (FrameW.refl _ _) (hst 56 (by decide))) (hst 32 (by decide))) (hst 16 (by decide))
  have hFs := (hkc.trans hk1 fun _ h => h).trans hkf fun _ h => h
  have hFm := ((pro_stk hH).mono fun a ha => stk_step ha).trans hFs fun _ h => h
  have kf : ∀ o, o < 0x1c0 → o ≠ 56 → o ≠ 32 → o ≠ 16 →
      (((m1.setMem (X.sp + 56#64) vA).setMem (X.sp + 32#64) (m1.getMem (X.sp + 336#64))).setMem (X.sp + 16#64)
        (m1.getMem (X.sp + 336#64) <<< 3)).getMem (X.at_ o) = m1.getMem (X.at_ o) := fun o ho a b c => by
    simp only [Ctx.at_]
    rw [sm_off (by omega) (by omega) c, sm_off (by omega) (by omega) b, sm_off (by omega) (by omega) a]
  have hm1 : ∀ o, o < 0x1c0 → (o + 8 ≤ 0x140 ∨ 0x158 ≤ o) → m1.getMem (X.at_ o) = Mc.getMem (X.at_ o) :=
    fun o ho hs => hk _ fun hw => by
      unfold HeapW MayWriteH at hw
      rw [h2] at hw
      have eo := hH.at_toNat ho
      rcases hw with h | h | h | ⟨-, h1, -⟩
      · omega
      · unfold SretOut at h
        rw [h10, e320] at h
        simp only [GenF.Layouts.Vec.byteSize] at h
        omega
      · omega
      · omega
  have kc : ∀ o, o < 0x1c0 → o ≠ 24 → o ≠ 88 → o ≠ 80 → Mc.getMem (X.at_ o) = (sv X).getMem (X.at_ o) :=
    fun o ho a b c => by
      rw [hMc]
      simp only [Ctx.at_]
      rw [sm_off (by omega) (by omega) c, sm_off (by omega) (by omega) b, sm_off (by omega) (by omega) a]
  have kw : ∀ c, c < 56 → (((m1.setMem (X.sp + 56#64) vA).setMem (X.sp + 32#64) (m1.getMem (X.sp + 336#64))).setMem
      (X.sp + 16#64) (m1.getMem (X.sp + 336#64) <<< 3)).getMem (X.regs .x11 + BitVec.ofNat 64 c) =
        X.m.getMem (X.regs .x11 + BitVec.ofNat 64 c) := fun c hc =>
    hFm _ fun hw => (hH.hdr_out hc).2.1 (StepW.heapW hw (fun b hb _ => hb) le_rfl)
  have nst : ∀ o, o < 0x1c0 → ∀ b ∈ live', ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size →
      x ≠ X.sp + BitVec.ofNat 64 o := fun o ho b hb x h1 h2 => ne_tn (by
    have := allocAt_block hA' hb
    rw [hH.sp_add_toNat ho]
    omega)
  refine ⟨roots, bR, ⟨⟨fr_keep (pro_fr hH hS0 r2) hFs (fun o ho => ?_) r2 ?_, wt_of hH hgw hgb hg hFm, hg, hml,
    hr,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, r8, r9, r26, r27⟩, by omega, r19.trans hvA, by rw [r20, h336, shl3], hFm,
    ⟨h', live', ?_, hperm, hfr, ?_⟩⟩⟩
  · simp only [frSlots, List.mem_cons, List.not_mem_nil, or_false] at ho
    rw [kf o (by omega) (by omega) (by omega) (by omega), hm1 o (by omega) (by omega),
      kc o (by omega) (by omega) (by omega) (by omega)]
  · simp only [MachineState.code_setMem]
    rw [hc, hMc]
    simp only [MachineState.code_setMem]
  · rw [kf _ (by decide) (by decide) (by decide) (by decide), hm1 _ (by decide) (by decide), hMc]
    simp only [Ctx.at_]
    rw [sm_off (by omega) (by omega) (by decide), sm_off (by omega) (by omega) (by decide),
      MachineState.getMem_setMem_eq]
  · rw [kw 8 (by decide), kf _ (by decide) (by decide) (by decide) (by decide), hm1 _ (by decide) (by decide), hMc]
    simp only [Ctx.at_]
    rw [sm_off (by omega) (by omega) (by decide), MachineState.getMem_setMem_eq, hw1]
  · rw [kw 32 (by decide), kf _ (by decide) (by decide) (by decide) (by decide), hm1 _ (by decide) (by decide), hMc]
    simp only [Ctx.at_]
    rw [MachineState.getMem_setMem_eq, hw2]
  · simp only [Ctx.at_]
    rw [sm_off (by omega) (by omega) (by decide), sm_off (by omega) (by omega) (by decide),
      MachineState.getMem_setMem_eq, hvA]
  · simp only [Ctx.at_]
    rw [sm_off (by omega) (by omega) (by decide), MachineState.getMem_setMem_eq, h336]
  · simp only [Ctx.at_]
    rw [MachineState.getMem_setMem_eq, h336, shl3]
  · have hF3 : FrameW (fun a : Word => a = X.sp + 56#64 ∨ a = X.sp + 32#64 ∨ a = X.sp + 16#64) m1
        (((m1.setMem (X.sp + 56#64) vA).setMem (X.sp + 32#64) (m1.getMem (X.sp + 336#64))).setMem (X.sp + 16#64)
          (m1.getMem (X.sp + 336#64) <<< 3)) :=
      fws (fws (fws (FrameW.refl _ _) (.inl rfl)) (.inr (.inl rfl))) (.inr (.inr rfl))
    have n3 : ∀ o, o < 0x1c0 → o ≠ 56 → o ≠ 32 → o ≠ 16 →
        ¬ (X.sp + BitVec.ofNat 64 o = X.sp + 56#64 ∨ X.sp + BitVec.ofNat 64 o = X.sp + 32#64 ∨
          X.sp + BitVec.ofNat 64 o = X.sp + 16#64) := fun o ho a b c h => by
      rcases h with h | h | h <;> exact ofNat_ne (by omega) (by omega) ‹_› ((BitVec.add_right_inj _).1 h)
    refine KVecAtH.keep hkv hF3 ⟨?_, ?_, ?_⟩ fun b hb x h1 h2 hw => ?_
    · simp only [GenF.Layouts.Vec.cap, at_add]; exact n3 _ (by decide) (by decide) (by decide) (by decide)
    · simp only [GenF.Layouts.Vec.ptr, at_add]; exact n3 _ (by decide) (by decide) (by decide) (by decide)
    · simp only [GenF.Layouts.Vec.len, at_add]; exact n3 _ (by decide) (by decide) (by decide) (by decide)
    · have hb' : b ∈ live' := hperm.symm.subset (List.mem_append_left _ hb)
      rcases hw with h | h | h
      · exact nst 56 (by decide) b hb' x h1 h2 h
      · exact nst 32 (by decide) b hb' x h1 h2 h
      · exact nst 16 (by decide) b hb' x h1 h2 h
  · have ko : ∀ o, o < 0x1c0 → Rv64mc.ProofF.Auto.KeepA X.env h' (X.sp + BitVec.ofNat 64 o) := fun o ho =>
      keepA_out hA'.1 (by rw [hH.sp_add_toNat ho]; constructor <;> omega)
    exact Rv64mc.ProofF.Auto.allocAt_setMem (Rv64mc.ProofF.Auto.allocAt_setMem
      (Rv64mc.ProofF.Auto.allocAt_setMem hA' (ko 56 (by decide))) (ko 32 (by decide))) (ko 16 (by decide))
  · have := hi_post hok.2.1 hA0.1 hh0 hA'.1 hpr
    simp only [rootsP, h11] at this
    exact this

set_option maxHeartbeats 250000 in -- one symbolic run over the stretch, with `subspace_roots`' call
set_option rv_sym.heap true in
/-- **The weight's fields and the roots** (labels 20 to 40): to `N41`; `subspace_roots`' stop to `Stops`. -/
theorem sR (hH : Hyp env p i L n need X Q ret top) {ml : Nat} {qs : List Word} {qw : List E}
    (hg : X.g = .queries ml qs qw) (hml : ml = X.x.length) {h0 : LHeap}
    (hA0 : AllocAt X.env.alloc X.m h0 X.live) (hh0 : h0.list.hi ≤ X.τ)
    (hgw : GluedWeightAtH X.m (X.regs .x11) X.g X.gb) (hgb : ∀ b ∈ X.gb, b ∈ X.live ∧ InHeapB X.env b)
    (k82 : ∀ roots bR r M, N41 X ml qs qw roots bR r M → AtV p i Q ret top rest 82 r M) (r : Reg → Word)
    (r2 : r .x2 = X.sp) (r11 : r .x11 = X.regs .x11) (r12 : r .x12 = X.regs .x12) (r13 : r .x13 = X.regs .x13)
    (r15 : r .x15 = X.regs .x10) : AtV p i Q ret top rest 40 r (sv X) := by
  have hpre := hH.pre
  have w8 := hdr_win hH (c := 8) (by decide)
  have w16 := hdr_win hH (c := 16) (by decide)
  have w32 := hdr_win hH (c := 32) (by decide)
  have w40 := hdr_win hH (c := 40) (by decide)
  have hgw' := hgw
  rw [hg] at hgw'
  obtain ⟨-, bq, bw, -, hq, hw, -⟩ := hgw'
  have hx : X.regs .x13 = BitVec.ofNat 64 X.x.length := hpre.2.2.2.2.2.1.1
  have hxl : X.x.length < 2 ^ 64 := by
    have := hpre.2.2.2.2.2.1.2.1.1
    simp only [List.length_map, GenF.Layouts.E.byteSize] at this
    omega
  have h13 : (X.regs .x13).toNat = ml := by rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxl, hml]
  -- the loaded words
  have g16 : X.m.getMem (X.regs .x11 + 16#64) = BitVec.ofNat 64 qs.length := by
    obtain ⟨-, -, -, -, -, -, h, -⟩ := hq
    simpa [GenF.Layouts.GluedWeight.Queries.queries, GenF.Layouts.Vec.len] using h
  have g40 : X.m.getMem (X.regs .x11 + 40#64) = BitVec.ofNat 64 qw.length := by
    obtain ⟨-, -, -, -, -, -, h, -⟩ := hw
    simp only [GenF.Layouts.GluedWeight.Queries.query_weights, GenF.Layouts.Vec.len, List.length_map,
      BitVec.add_assoc] at h
    exact h
  have l8 : ((sv X).setMem (X.sp + 24#64) (X.regs .x10)).getMem (X.regs .x11 + 8#64) =
      X.m.getMem (X.regs .x11 + 8#64) := by
    rw [MachineState.getMem_setMem_ne (hdr_ne hH (c := 8) (o := 24) (by decide) (by decide)),
      hdr_sv hH (c := 8) (by decide)]
  have l16 : (((sv X).setMem (X.sp + 24#64) (X.regs .x10)).setMem (X.sp + 88#64)
      (((sv X).setMem (X.sp + 24#64) (X.regs .x10)).getMem (X.regs .x11 + 8#64))).getMem (X.regs .x11 + 16#64) =
      BitVec.ofNat 64 qs.length := by
    rw [MachineState.getMem_setMem_ne (hdr_ne hH (c := 16) (o := 88) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hdr_ne hH (c := 16) (o := 24) (by decide) (by decide)),
      hdr_sv hH (c := 16) (by decide), g16]
  have l32 : (((sv X).setMem (X.sp + 24#64) (X.regs .x10)).setMem (X.sp + 88#64)
      (((sv X).setMem (X.sp + 24#64) (X.regs .x10)).getMem (X.regs .x11 + 8#64))).getMem (X.regs .x11 + 32#64) =
      X.m.getMem (X.regs .x11 + 32#64) := by
    rw [MachineState.getMem_setMem_ne (hdr_ne hH (c := 32) (o := 88) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hdr_ne hH (c := 32) (o := 24) (by decide) (by decide)),
      hdr_sv hH (c := 32) (by decide)]
  have l40 : ((((sv X).setMem (X.sp + 24#64) (X.regs .x10)).setMem (X.sp + 88#64)
      (((sv X).setMem (X.sp + 24#64) (X.regs .x10)).getMem (X.regs .x11 + 8#64))).setMem (X.sp + 80#64)
      ((((sv X).setMem (X.sp + 24#64) (X.regs .x10)).setMem (X.sp + 88#64)
        (((sv X).setMem (X.sp + 24#64) (X.regs .x10)).getMem (X.regs .x11 + 8#64))).getMem
          (X.regs .x11 + 32#64))).getMem (X.regs .x11 + 40#64) = BitVec.ofNat 64 qw.length := by
    rw [MachineState.getMem_setMem_ne (hdr_ne hH (c := 40) (o := 80) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hdr_ne hH (c := 40) (o := 88) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hdr_ne hH (c := 40) (o := 24) (by decide) (by decide)),
      hdr_sv hH (c := 40) (by decide), g40]
  have hδ : 48 * ml + 128 ≤ gluedP X.g X.x := by
    rw [hg]; simp only [gluedP, ← hml, ite_true, subspaceP]; omega
  have hH' := hH
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hS0 : X.env.Static X.m := hE.1.2.2.1
  have hal := F.al
  have hroom := F.room
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hsp : X.sp.toNat = top.toNat - 448 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 448) rfl (by omega)
  have hWM : WindowsH X.env top (sv X) := hW.after (by unfold sv; simp only [MachineState.code_setMem])
  have hSv : X.env.Static (sv X) := (pro_fr hH' hS0 (r := r) r2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAv : AllocAt X.env.alloc (sv X) h0 X.live :=
    allocAt_keep hA0 (pro_stk hH') fun a ha => by unfold StkW at ha; constructor <;> omega
  have ko : ∀ o, o < 0x1c0 → Rv64mc.ProofF.Auto.KeepA X.env h0 (X.sp + BitVec.ofNat 64 o) := fun o ho =>
    keepA_out hA0.1 (by rw [hH'.sp_add_toNat ho]; constructor <;> omega)
  have hDA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = BitVec.ofNat 64 X.env.alloc.heap := by
    rw [(hL.d_ALLOCATOR).trans F.hDA, F.hae]; rfl
  have hRt := F.hRoots X.live [] X.τ
  have hR := And.intro r2 (And.intro r11 (And.intro r12 (And.intro r13 r15)))
  unfold AtV at k82 ⊢
  rv_introT hR
  rv_symTH hp stop [82, 164] with [hL] using [hRt]
  any_goals first | exact w8 | exact w16 | exact w32 | exact w40
  · exact ⟨h0, Rv64mc.ProofF.Auto.allocAt_setMem (Rv64mc.ProofF.Auto.allocAt_setMem
      (Rv64mc.ProofF.Auto.allocAt_setMem hAv (ko 24 (by decide))) (ko 88 (by decide))) (ko 80 (by decide)),
      by simp, hh0⟩
  · intro fr st r' m' ⟨h10, hs⟩ ha
    simp only [rootsP, updReg_apply, reduceCtorEq, ite_false, Tactic.rf, h13] at hs
    exact hS fr st r' m' ⟨h10, .inl fun hR => hs (by unfold Room at hR ⊢; omega)⟩ ha
  · obtain ⟨_, _, _, _, hm⟩ := hret1_16
    obtain ⟨roots, -, -, hl, -, -, h336, h8n⟩ := roots_of (h := hm) rfl h13
    rw [hc] at h336
    have h0' := congrArg BitVec.toNat h336
    simp only [BitVec.toNat_ofNat] at h0'
    omega
  · obtain ⟨roots, bR, hN⟩ := n41_of hH' hS0 hA0 hh0 hgw hgb hg hml rfl l8 l32 hDA rfl rfl h13 hret1_14 hret1_17
      hret1_16 (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x8 ..).trans l16) (Tactic.rf_get_x9 ..)
      (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) ((Tactic.rf_get_x26 ..).trans l40) (Tactic.rf_get_x27 ..)
    exact k82 roots bR _ _ hN

/-- **`x` is short**: its bytes lie in a window. -/
theorem xlen (hH : Hyp env p i L n need X Q ret top) : X.x.length < 2 ^ 32 := by
  rcases hH.pre.2.2.2.2.2.1.2.2 with h | ⟨-, hw, -⟩
  · simp [h]
  · rw [inWindow_iff] at hw
    simp only [GenF.Layouts.E.byteSize] at hw
    omega

/-- **The inverses' allocation failed**: no room for `gluedP`. -/
theorem a1_stop {ml : Nat} {qs : List Word} {qw : List E} {roots : List K} {g : LHeap} {lv : List Hole}
    (hg : X.g = .queries ml qs qw) (hml : ml = X.x.length) (hr : Model.subspaceRootsRust ml = some roots)
    (hpos : 0 < roots.length) (hG : GhostOk X.env.alloc g lv) (hhi : g.list.hi ≤ X.τ + (48 * ml + 128))
    (hn : galloc g (8 * roots.length) 8 = none) : ¬ Room X.env.alloc X.τ (gluedP X.g X.x) := by
  intro hR
  refine Rv64mc.ProofF.Heap.galloc_none_not_room hG hhi ⟨1, rfl⟩ hn ?_
  rw [hg] at hR
  simp only [gluedP, ← hml, ite_true, subspaceP, rootsLen, hr, Option.map_some, Option.getD_some, allocP,
    GenF.Layouts.K.byteSize, show 8 * roots.length ≠ 0 by omega, ite_false] at hR
  unfold Room at hR ⊢
  omega

/-- **G2 at inverse 0** from the inverses' allocation (`AffNew` at the slot `0x110`) and `used` raised. -/
theorem g2_of (hH : Hyp env p i L n need X Q ret top) {ml : Nat} {qs : List Word} {qw : List E} {roots : List K}
    {bR : List Hole} {r r' : Reg → Word} {M m1 : MachineState} {g g' : LHeap} {lv : List Hole} {q : Nat}
    (hP : PF X ml qs qw roots bR r M) (hpos : 0 < roots.length)
    (hperm : lv.Perm (bR ++ X.live)) (hfr : ∀ b ∈ bR, b ∉ X.live) (hAt : AllocAt X.env.alloc M g lv)
    (hF1 : ∀ a, ¬(StepW X.env lv X.sp a ∨ a = X.sp + 272#64 ∨ a = X.sp + 272#64 + 8 ∨
      a = X.sp + 272#64 + 16) → m1.getMem a = M.getMem a)
    (hC1 : m1.code = M.code)
    (hN : AffNew X.env g lv (X.τ + (48 * ml + 128)) (8 * roots.length) 8 q g' (X.sp + 272#64).toNat
      (BitVec.ofNat 64 X.env.alloc.heap) m1)
    (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8) (r9 : r' .x9 = r .x9) (r18 : r' .x18 = M.getMem (X.sp + 328#64))
    (r19 : r' .x19 = M.getMem (X.sp + 328#64) + BitVec.ofNat 64 (8 * roots.length))
    (r20 : r' .x20 = m1.getMem (X.sp + 272#64)) (r21 : r' .x21 = m1.getMem (X.sp + 272#64))
    (r26 : r' .x26 = r .x26) (r27 : r' .x27 = r .x27) :
    G2At X ml qs qw roots 0 bR [⟨q, alignSize (8 * roots.length)⟩] r'
      (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap)
        (m1.getMem (BitVec.ofNat 64 X.env.alloc.heap) + m1.getMem (X.sp + 288#64))) := by
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hsp := hH.sp_toNat
  have hroom := hH.room
  have hx2 := hH.x2
  have hst := X.env.stat_le_stack
  have hl := X.env.layout
  have hao := X.env.alloc_ok.2.2.1
  have hlim := X.env.stackLimit.isLt
  have e : ∀ k, k < 0x1c0 → (X.sp + BitVec.ofNat 64 k).toNat = X.sp.toNat + k := fun k hk => hH.sp_add_toNat hk
  have hA8 : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hD := hN.done (X.sp + 288#64) (by rw [e 288 (by decide), e 272 (by decide)])
  have hq := hD.hi
  have hs8 := le_alignSize (8 * roots.length)
  have hptr : (m1.getMem (X.sp + 272#64)).toNat = q := hN.ptr _ rfl
  have hlv : ∀ b ∈ X.live, b ∈ lv := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  have nA : ∀ a : Word, X.sp.toNat ≤ a.toNat → a ≠ BitVec.ofNat 64 X.env.alloc.heap := fun a ha h => by
    rw [h, hA8] at ha; omega
  -- the write set: a step's at `sp`, the slot's three words, `used`
  let W : Word → Prop := fun a => (StepW X.env lv X.sp a ∨ a = X.sp + 272#64 ∨ a = X.sp + 272#64 + 8 ∨
    a = X.sp + 272#64 + 16) ∨ a = BitVec.ofNat 64 X.env.alloc.heap
  have hFW : FrameW W M (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap)
      (m1.getMem (BitVec.ofNat 64 X.env.alloc.heap) + m1.getMem (X.sp + 288#64))) := fun a ha => by
    rw [MachineState.getMem_setMem_ne fun h => ha (.inr h)]
    exact hF1 a fun h => ha (.inl h)
  have e8 : X.sp + 272#64 + 8 = X.sp + 280#64 := by rw [BitVec.add_assoc]; rfl
  have e16 : X.sp + 272#64 + 16 = X.sp + 288#64 := by rw [BitVec.add_assoc]; rfl
  have hWs : ∀ a, W a → StepW X.env X.live (X.regs .x2) a := by
    intro a ha
    rcases ha with (h | rfl | rfl | rfl) | rfl
    · exact h.mono hlv (by rw [hx2]; omega)
    · exact StepW.stack (by rw [e 272 (by decide)]; omega) (by rw [e 272 (by decide), hx2]; omega)
    · rw [e8]; exact StepW.stack (by rw [e 280 (by decide)]; omega) (by rw [e 280 (by decide), hx2]; omega)
    · rw [e16]; exact StepW.stack (by rw [e 288 (by decide)]; omega) (by rw [e 288 (by decide), hx2]; omega)
    · exact .inr (.inr (.inl ⟨by omega, by omega⟩))
  have hWfr : ∀ o, o < 0x1c0 → (o + 8 ≤ 0x110 ∨ 0x128 ≤ o) → ¬ W (X.at_ o) := by
    intro o ho hs hw
    have eo := hH.at_toNat ho
    simp only [Ctx.at_] at eo
    rcases hw with (h | h | h | h) | h
    · rcases h with h | h | h | ⟨-, h, -⟩ <;> simp only [Ctx.at_] at h <;> omega
    · simp only [Ctx.at_] at h
      exact ofNat_ne (by omega) (by omega) (show o ≠ 272 by omega) ((BitVec.add_right_inj _).1 h)
    · simp only [Ctx.at_] at h
      rw [e8] at h; exact ofNat_ne (by omega) (by omega) (show o ≠ 280 by omega) ((BitVec.add_right_inj _).1 h)
    · simp only [Ctx.at_] at h
      rw [e16] at h; exact ofNat_ne (by omega) (by omega) (show o ≠ 288 by omega) ((BitVec.add_right_inj _).1 h)
    · exact nA _ (by simp only [Ctx.at_]; omega) h
  have hWbR : ∀ b ∈ bR, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x := by
    intro b hb x h1 h2 hw
    have hb' : b ∈ lv := hperm.symm.subset (List.mem_append_left _ hb)
    have := allocAt_block hAt hb'
    rcases hw with (h | rfl | rfl | rfl) | rfl
    · rcases h with h | h | h | ⟨-, -, h3⟩
      · omega
      · exact h
      · omega
      · exact h3 ⟨b, hb', List.not_mem_nil, h1, h2⟩
    · rw [e 272 (by decide)] at h2; omega
    · rw [e8, e 280 (by decide)] at h2; omega
    · rw [e16, e 288 (by decide)] at h2; omega
    · rw [hA8] at h1; omega
  have kA : ∀ o, o < 0x1c0 → (o + 8 ≤ 0x110 ∨ 0x128 ≤ o) →
      (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap)
        (m1.getMem (BitVec.ofNat 64 X.env.alloc.heap) + m1.getMem (X.sp + 288#64))).getMem (X.at_ o) =
        M.getMem (X.at_ o) := fun o ho hs => hFW _ (hWfr o ho hs)
  have hn64 : q + 8 * roots.length < 2 ^ 64 := by omega
  refine ⟨pf_keep hH hP hFW hWs hWfr hWbR (by simp only [MachineState.code_setMem]; exact hC1) r2 r8 r9 r26 r27,
    hpos, ⟨.inr ⟨by simp only [GenF.Layouts.K.byteSize]; omega, _, rfl, by rw [r21, hptr], by rfl⟩,
      by rw [r21, hptr]; simp only [GenF.Layouts.K.byteSize]; omega, fun t _ ht => absurd ht (Nat.not_lt_zero _)⟩,
    ?_, ?_, ?_, ⟨g', _, hD.mem, ?_, ?_, ?_⟩⟩
  · rw [r18, kA 0x148 (by decide) (by decide)]
    simp [Ctx.at_]
  · rw [r19, kA 0x148 (by decide) (by decide)]
    simp [Ctx.at_, GenF.Layouts.K.byteSize]
  · rw [r20, r21]
    simp
  · rw [List.append_assoc, List.singleton_append]
    exact (hperm.cons _).trans List.perm_middle.symm
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hfr c hc
    · rw [List.mem_singleton.1 hc]
      exact fun h => hD.fresh (hlv _ h)
  · have := hD.top
    simp only [qδ, allocP, GenF.Layouts.K.byteSize, show 8 * roots.length ≠ 0 by omega, ite_false]
    omega

set_option rv_sym.heap true in
/-- **The inverses' buffer** (labels 41 to 58): `allocate_first_fit(ALLOC + 8, 8, 8 n)`, to G2 at inverse 0; its
`Err` to `halt`. -/
theorem sA (hH : Hyp env p i L n need X Q ret top) {ml : Nat} {qs : List Word} {qw : List E} {roots : List K}
    {bR : List Hole} (k118 : ∀ bI r M, G2At X ml qs qw roots 0 bR bI r M → AtV p i Q ret top rest 118 r M)
    (r : Reg → Word) (M : MachineState) (hN : N41 X ml qs qw roots bR r M) : AtV p i Q ret top rest 82 r M := by
  obtain ⟨hPF, hpos, r19, r20, hFm, hHp⟩ := hN
  have hH' := hH
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hal := F.al
  have hroom := F.room
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hsp : X.sp.toNat = top.toNat - 448 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 448) rfl (by omega)
  have hWM : WindowsH X.env top M := hW.after hPF.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSv : X.env.Static M := hPF.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨g, lv, hAt, hperm, hfr, hhi⟩ := hHp
  have hA8 : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by rw [F.hae]; rfl
  have ha := F.hA.site F.hae (g := g) (lv := lv) hhi hA8
  have hHt := F.hH
  have hR := And.intro hPF.1.1 (And.intro r19 r20)
  unfold AtV at k118 ⊢
  rv_introT hR
  have hxl := xlen hH'
  have hrl : roots.length = ml + 1 := by
    obtain ⟨r0, hr0, hl0⟩ := roots_len ml
    rw [hPF.2.2.2.2.1] at hr0
    cases hr0
    exact hl0
  have hml := hPF.2.2.2.1
  have hsz : (BitVec.ofNat 64 (8 * roots.length)).toNat = 8 * roots.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rv_symTH hp stop [118] with [hL] using [ha, hHt]
  · exact ⟨hAt⟩
  · rw [hsz]; show _ + 8 ≤ _; omega
  · rw [hsz, show (8#64 : Word).toNat = 8 from rfl] at hret1_16
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 (w := X.sp + 280#64)
      (by rw [hH'.sp_add_toNat (o := 280) (by decide), hH'.sp_add_toNat (o := 272) (by decide)]) hc
    exact k118 _ _ _ (g2_of hH' hPF hpos hperm hfr hAt hret1_14 hret1_17 hN (Tactic.rf_get_x2 ..)
      ((Tactic.rf_get_x8 ..)) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..)
      (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..))
  · rw [hsz, show (8#64 : Word).toNat = 8 from rfl] at hret1_16
    have hnz := AffErr.of_eq hret1_16 (w := X.sp + 280#64)
      (by rw [hH'.sp_add_toNat (o := 280) (by decide), hH'.sp_add_toNat (o := 272) (by decide)]) hc
    intro fr st r' m' h10 hac
    exact hS fr st r' m' ⟨h10, .inl (a1_stop hPF.2.2.1 hml hPF.2.2.2.2.1 hpos hAt.1 hhi hnz)⟩ hac

/-! ## The variant -/

theorem tag_ood {M : MachineState} {a : Word} {pt : List E} {bs : List Hole}
    (h : GluedWeightAtH M a (.ood pt) bs) : M.getMem a = 18446744073709551615#64 := by
  have := h.1
  simp only [GenF.Layouts.GluedWeight.tagOffset, BitVec.add_zero] at this
  exact this

theorem tag_q {M : MachineState} {a : Word} {ml : Nat} {qs : List Word} {qw : List E} {bs : List Hole}
    (h : GluedWeightAtH M a (.queries ml qs qw) bs) : M.getMem a ≠ 18446744073709551615#64 := by
  obtain ⟨-, bq, bw, -, hq, -⟩ := h
  unfold U64VecAtH PVecAtH VecAtH at hq
  obtain ⟨cap, ptr, -, -, hcap, -, -, -, -, hend, -⟩ := hq
  simp only [GenF.Layouts.GluedWeight.Queries.queries, GenF.Layouts.Vec.cap, BitVec.add_zero] at hcap
  rw [hcap]
  intro e
  have := congrArg BitVec.toNat e
  have hk : GenF.Layouts.K.byteSize = 8 := rfl
  rw [hk] at hend
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  simp at this
  omega

theorem ml_q {M : MachineState} {a : Word} {ml : Nat} {qs : List Word} {qw : List E} {bs : List Hole}
    (h : GluedWeightAtH M a (.queries ml qs qw) bs) : M.getMem (a + 48#64) = BitVec.ofNat 64 ml ∧ ml < 2 ^ 64 :=
  ⟨h.2.choose_spec.choose_spec.2.2.2, h.1⟩

end B1

open B1 in
/-- **Part B1**: the prologue and the variant; `Ood` and the dimension check's `Err` to GX; the roots and the
inverses' buffer to G2 at inverse 0. -/
theorem b1_proof {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.GluedWeight.Evaluate.Link}
    {n need : Nat} : B1Goal env p i L n need := by
  intro X Q ret top rest hH kX k2 _ r M h0
  obtain ⟨rfl, rfl, -, hgw, hgb, h0, hA0, hh0⟩ := h0
  have hx : X.regs .x13 = BitVec.ofNat 64 X.x.length := hH.pre.2.2.2.2.2.1.1
  have hxl := xlen hH
  refine s0 hH (s1 hH ?_ ?_ ?_)
  · intro r r2 r11 r12 r13 r15 hd
    cases hg : X.g with
    | ood pt => exact sOod hH hg hA0 hh0 hgw hgb kX r r2 r11 r12 r13 r15
    | queries ml qs qw => rw [hg] at hgw; exact absurd hd (tag_q hgw)
  · intro r r2 r15 hd hne
    cases hg : X.g with
    | ood pt => rw [hg] at hgw; exact absurd (tag_ood hgw) hd
    | queries ml qs qw =>
      rw [hg] at hgw
      refine sErr hH hg (fun e => hne ?_) hA0 hh0 kX r r2 r15
      rw [hx, (ml_q hgw).1, e]
  · intro r r2 r11 r12 r13 r15 hd heq
    cases hg : X.g with
    | ood pt => rw [hg] at hgw; exact absurd (tag_ood hgw) hd
    | queries ml qs qw =>
      have hgw' := hgw
      rw [hg] at hgw'
      obtain ⟨hm, hml⟩ := ml_q hgw'
      have e := congrArg BitVec.toNat ((heq.trans hm).symm.trans hx)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hml, Nat.mod_eq_of_lt (by omega)] at e
      exact sR hH hg e hA0 hh0 hgw hgb (fun roots bR r M hN => sA hH (fun bI r M h => k2 _ _ _ _ _ _ _ _ h) r M hN)
        r r2 r11 r12 r13 r15

/-- info: 'Rv64mc.ProofF.Whir.GluedEval.b1_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.GluedEval.b1_proof

end Rv64mc.ProofF.Whir.GluedEval
