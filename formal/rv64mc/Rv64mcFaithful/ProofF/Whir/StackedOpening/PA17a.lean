import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA17

/-!
# A17, first run: `vec![None; μ]` (labels 1804 to 1809)

`a17_r1` runs from C14 (as `K17`) through `from_elem` to label 1810 (`S1810`).
-/

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open LeanVM.Protocol.Verifier (FoldRound)

/-- C14's budget. -/
abbrev c14P (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) (al : List E) : Nat :=
  freadsP X cfg ℓ al + (cfg.queries.getD ℓ 0) * queryFP (foldOf cfg ℓ) (X.logN - al.length)

/-- The registers C14 gives and A17's interior keeps until `sumcheck`. -/
def R14 (X : Ctx) (c : E) (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x19 = (if t'.checked then 1#64 else 0#64) ∧ (t'.checked = false ∨ r .x20 = M.getMem (X.at_ 0x1c0)) ∧
    r .x21 = (Model.limbs c).1 ∧ r .x23 = BitVec.ofNat 64 X.env.alloc.heap ∧ r .x25 = X.regs .x10

/-- **At label 1810**: `K17` with the equalities `vec![None; μ]` at `0x2a8` (owning `bO`) allocated. -/
def S1810 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ g lv bO, K17 X cfg sc ℓ s al rs sub F (!t'.checked) bO
      (c14P X cfg ℓ al + allocP (GenF.Layouts.OptionE.byteSize * (X.logN - al.length))) g lv r M ∧
    OptEVecAtH M (X.at_ 0x2a8) (List.replicate (X.logN - al.length) none) bO ∧ Tr X M t' ∧
    ESl X M 0x1d0 0x1c8 c ∧ R14 X c t' r M


/-! ## Frame slots and calls writing one slot -/

/-- **A frame object of `w` bytes at slot `o`** is readable for a callee at `sp` (`ReadOk`'s aligned form). -/
theorem slot_rd {X : Ctx} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) (hal : (X.regs .x2).toNat % 8 = 0)
    (hst : 0xa0000000 ≤ X.env.stackLimit.toNat)
    {o w : Nat} (ho : o + w ≤ 0x380) (hw0 : 0 < w) :
    w = 0 ∨ inWindow (BitVec.ofNat 64 ((X.at_ o).toNat / 8 * 8)) (((X.at_ o).toNat + w + 7) / 8 * 8 -
      (X.at_ o).toNat / 8 * 8) = true ∧ (((X.at_ o).toNat + w + 7) / 8 * 8 ≤ X.env.stackLimit.toNat ∨
        X.sp.toNat ≤ (X.at_ o).toNat / 8 * 8) := by
  have e := Ctx.at_toNat hlo hhi (o := o) (by omega)
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have h64 : (X.at_ o).toNat / 8 * 8 < 2 ^ 64 := by omega
  right
  refine ⟨inWindow_iff.2 (.inr ⟨?_, ?_⟩), .inr (by omega)⟩ <;> rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64] <;>
    omega

/-- **A frame object at slot `o`** is off the heap and the allocator's static. -/
theorem slot_off17 {X : Ctx} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) (htop : X.env.alloc.top ≤ X.env.stackLimit.toNat) {o w : Nat}
    (ho : o + w ≤ 0x380) (hw0 : 0 < w) {lv : List Hole} :
    w = 0 ∨ ((X.at_ o).toNat + w ≤ X.env.alloc.bottom ∨ X.env.alloc.top ≤ (X.at_ o).toNat) ∧
      ((X.at_ o).toNat + w ≤ X.env.alloc.heap ∨ X.env.alloc.heap + X.env.alloc.statSize ≤ (X.at_ o).toNat) ∨
    ∃ b ∈ lv, b.addr ≤ (X.at_ o).toNat ∧ (X.at_ o).toNat + w ≤ b.addr + b.size := by
  have e := Ctx.at_toNat hlo hhi (o := o) (by omega)
  have hss := X.env.stat_le_stack
  right; left
  constructor <;> right <;> omega

/-- **A call writing the slot `[o, o + w)`** writes within a step's set. -/
theorem outW_step {X : Ctx} {lv : List Hole} {regs : Reg → Word} {M : MachineState} {a : Word} {o w : Nat}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ o) (how : o + w ≤ 0x380) (hw0 : 0 < w)
    (hw : HeapW X.env lv [] (SlotOut w) regs M a) : StepW X.env lv (X.regs .x2) a := by
  have e := Ctx.at_toNat hlo hhi (o := o) (by omega)
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  unfold HeapW MayWriteH SlotOut at hw
  rw [h2, h10] at hw
  rcases hw with h | h | h | h
  · exact .inl ⟨h.1, by omega⟩
  · exact .inl ⟨by have := X.env.layout; omega, by omega⟩
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- **A call writing the slot `[o, o + w)` keeps the other slots.** -/
theorem out_keep {X : Ctx} {lv : List Hole} {regs : Reg → Word} {M M' : MachineState} {o w : Nat}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ o) (how : o + w ≤ 0x380)
    (htop : X.env.alloc.top ≤ X.env.stackLimit.toNat) (hw0 : 0 < w)
    (hk : FrameW (HeapW X.env lv [] (SlotOut w) regs M) M M') {o' : Nat} (ho' : o' + 8 ≤ 0x380)
    (hd : o' + 8 ≤ o ∨ o + w ≤ o') : M'.getMem (X.at_ o') = M.getMem (X.at_ o') := by
  refine hk _ fun hw => ?_
  have e := Ctx.at_toNat hlo hhi (o := o) (by omega)
  have e' := Ctx.at_toNat hlo hhi (o := o') (by omega)
  have hss := X.env.stat_le_stack
  unfold HeapW MayWriteH SlotOut at hw
  rw [h2, h10] at hw
  rcases hw with h | h | h | ⟨h1, h3, -⟩
  · have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
    omega
  · omega
  · omega
  · omega

/-- A store to slot `o₁` keeps slot `o`. -/
theorem set_keep {X : Ctx} {M : MachineState} {v : Word} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) {o o₁ : Nat} (ho : o < 0x380) (ho₁ : o₁ < 0x380) (hne : o ≠ o₁) :
    (M.setMem (X.at_ o₁) v).getMem (X.at_ o) = M.getMem (X.at_ o) := by
  have e := Ctx.at_toNat hlo hhi (o := o) ho
  have e₁ := Ctx.at_toNat hlo hhi (o := o₁) ho₁
  exact ((FrameW.refl (· = X.at_ o₁) M).setMem (v := v) rfl) _ fun h => hne (by
    have := congrArg BitVec.toNat h; omega)

/-- A frame slot is in a step's write set. -/
theorem slot_step {X : Ctx} {lv : List Hole} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) {o : Nat} (ho : o < 0x380) : StepW X.env lv (X.regs .x2) (X.at_ o) :=
  StepW.stack (by have := Ctx.at_toNat hlo hhi ho; omega) (by have := Ctx.at_toNat hlo hhi ho; omega)

/-- **A stop without room at a bound within `vsoP`** is `Stops`' disjunct. -/
theorem stop17 {X : Ctx} {p : Lprog (Op Reg) Reg} {Q : State rvIsa → Prop} (hS : Stops X p Q) {B P : Nat}
    (hB : B + P ≤ vsoP X.logN X.rate X.cs) {regs : Reg → Word} {m : MachineState} :
    ∀ (fr : Frame) (st : List Frame) (r' : rvIsa.Reg → Word) (m' : rvIsa.M),
      HeapStop X.env.alloc (X.τ + B) P regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
        Q ⟨fr :: st, r', m'⟩ := fun fr st r' m' h ha =>
  hS fr st r' m' ⟨h.1, .inl fun hr => h.2 (by unfold Room at hr ⊢; omega)⟩ ha

/-- **The live set after a call that allocated `bs`.** -/
theorem perm_grow {lv lv' bs ex : List Hole} {live : List Hole} (h : lv'.Perm (bs ++ lv)) :
    ∀ L, lv.Perm (L ++ ex ++ live) → lv'.Perm (L ++ (ex ++ bs) ++ live) := fun L hL =>
  h.trans ((hL.append_left bs).trans (List.perm_iff_count.2 fun a => by simp only [List.count_append]; omega))

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

set_option maxHeartbeats 800000 in -- one executor run through `from_elem`
set_option rv_sym.heap true in
/-- **Labels 1804 to 1809**: `None` at `0x300`, `vec![None; μ]` into `0x2a8`. -/
theorem a17_r1 {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top) {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat}
    {s : Model.WhirLocals} {c : E} {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads}
    {t' : Model.TState} {g : LHeap} {lv : List Hole} {r : Reg → Word} {M : MachineState}
    (hP7 : P17 X cfg ℓ s al rs sub F)
    (k : ∀ r M, S1810 X cfg sc ℓ s c al rs sub F t' r M → AtV p i Q ret top rest 3620 r M)
    (hK : K17 X cfg sc ℓ s al rs sub F (!t'.checked) [] (c14P X cfg ℓ al) g lv r M) (hTr : Tr X M t')
    (hE : ESl X M 0x1d0 0x1c8 c) (hR4 : R14 X c t' r M) :
    AtV p i Q ret top rest 3608 r M := by
  obtain ⟨hXe, Fx, hEn, hS⟩ := hH
  subst hXe
  have hW := Fx.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := Fx.room
  have hx2 : X.regs .x2 = top := hEn.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := Fx.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hEn.1.2.2.2.1.1.2
  obtain ⟨bRd, bSub, bFo, bQ, bWd, qc, bV, bS, bR, bF, bA, bG, hV, hLc, hAt, hpm, hfr, hhi, hRd, hSb, hFo, r27,
    hQ, hWd, w1e0, hRp, hJ, hLl⟩ := id hK
  have hFr := hV.1
  have h2 : r .x2 = X.sp := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env top M := hW.after hcode
  have w160 : M.getMem (X.at_ 0x160) = BitVec.ofNat 64 (X.logN - al.length) := hLl.2.2.2
  have hp := Fx.hp
  have hL := Fx.hL
  have hFe := Fx.hFe none lv [] (X.τ + (c14P X cfg ℓ al + grownP al.length s.glued.length))
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hal8 : (X.regs .x2).toNat % 8 = 0 := by have := Fx.al; rw [hx2]; omega
  have e768 : (X.sp + 768#64).toNat = X.sp.toNat + 768 := toNat_add_ofNat (by omega)
  have w160' : M.getMem (X.sp + 352#64) = BitVec.ofNat 64 (X.logN - al.length) := by
    rw [show X.sp + 352#64 = X.at_ 0x160 from rfl]; exact w160
  have hsum := foldsSum_le hP7.1
  have hμ64 : X.logN - al.length < 2 ^ 64 := by omega
  have htop : X.env.alloc.top ≤ X.env.stackLimit.toNat := by have := hwf; omega
  have hR := h2
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [3620] with [hL] using [hFe]
  · exact slot_rd hlo hhi2 hal8 hwf.1 (o := 0x300) (w := GenF.Layouts.OptionE.byteSize) (by decide) (by decide)
  · exact slot_off17 hlo hhi2 htop (o := 0x300) (w := GenF.Layouts.OptionE.byteSize) (by decide) (by decide)
  · exact slot_off17 hlo hhi2 htop (o := 0x2a8) (w := vecB) (by decide) (by decide)
  · rw [w160', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hμ64]; simp only [GenF.Layouts.OptionE.byteSize]; omega
  · exact ⟨g, Auto.allocAt_setMem hAt (Auto.keepA_out hAt.1 (by rw [e768]; omega)), by simp, hhi⟩
  · intro fr st r' m'
    refine stop17 hS ?_ fr st r' m'
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rw [w160', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hμ64]
    have := a17_budget (δ := c14P X cfg ℓ al + allocP (GenF.Layouts.OptionE.byteSize * (X.logN - al.length))) hP7
      (by unfold c15P c14P; omega)
    omega
  · obtain ⟨h', lv', hA1, hpr, bO, hpmO, hfrO, hO⟩ := hret1_16
    have hok := X.env.alloc_ok
    unfold AllocEnv.Ok at hok
    have hfw : FrameW (StepW X.env lv (X.regs .x2)) M m1 :=
      ((FrameW.refl (StepW X.env lv (X.regs .x2)) M).setMem (a := X.at_ 0x300) (v := 0#64)
        (slot_step hlo hhi2 (by decide))).trans
        hret1_14 fun a ha => outW_step hlo hhi2 rfl rfl (o := 0x2a8) (w := vecB) (by decide) (by decide) ha
    have hsl : ∀ o, o + 8 ≤ 0x380 → (o + 8 ≤ 0x2a8 ∨ 0x2c0 ≤ o) → o ≠ 0x300 →
        m1.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o h1 h2 h3 =>
      (out_keep hlo hhi2 rfl rfl (o := 0x2a8) (w := vecB) (by decide) htop (by decide) hret1_14 h1 h2).trans
        (set_keep hlo hhi2 (by omega) (by decide) h3)
    have hkey : ∀ o ∈ k17Slots, o + 8 ≤ 0x380 ∧ (o + 8 ≤ 0x2a8 ∨ 0x2c0 ≤ o) ∧ o ≠ 0x300 := by decide
    have hlvX : ∀ b ∈ X.live, b ∈ lv := fun b hb => hpm.symm.subset (List.mem_append_right _ hb)
    have hhi' := hi_post hAt.1 hhi hA1.1 hpr hok.2.1
    rw [w160', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hμ64] at hhi' hO
    obtain ⟨g0, hA0, -⟩ := hEn.1.2.2.2.1.2
    have hTr' := tr_keep (by omega) Fx.hae hP hA0 (hfw.mono fun a h => StepW.mono h hlvX le_rfl) hTr
    obtain ⟨r19, r20, r21, r23, r25⟩ := hR4
    refine k _ _ ⟨h', lv', bO, k17_keep (ex' := bO) (δ' := c14P X cfg ℓ al + allocP (GenF.Layouts.OptionE.byteSize *
      (X.logN - al.length))) hlo hP hK hAt.1 (fun b hb _ => hb) (hfw.mono fun a h => .inl h)
      (fun o ho => hsl o (hkey o ho).1 (hkey o ho).2.1 (hkey o ho).2.2) hA1 (fun L h => perm_grow hpmO L h)
      (fun b hb hl => hfrO b hb (hlvX b hl)) (by omega) (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..)
      (fun _ => Tactic.rf_get_x20 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
      hret1_17, hO, hTr', ?_, ?_⟩
    · exact ⟨(hsl 0x1d0 (by decide) (by decide) (by decide)).trans hE.1,
      (hsl 0x1c8 (by decide) (by decide) (by decide)).trans hE.2⟩
    refine ⟨(Tactic.rf_get_x19 ..).trans r19, ?_, (Tactic.rf_get_x21 ..).trans r21, (Tactic.rf_get_x23 ..).trans r23,
      (Tactic.rf_get_x25 ..).trans r25⟩
    rcases r20 with h | h
    · exact .inl h
    · exact .inr ((Tactic.rf_get_x20 ..).trans (h.trans (hsl 0x1c0 (by decide) (by decide) (by decide)).symm))

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a17_r1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a17_r1

end Rv64mc.ProofF.Whir.StackedOpening
