/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.PA4

  **Part A4 of `verify_stacked_opening`** (labels 368 to 524): the round's inner sum
  `u0 + c + alpha w + beta (c0 + c1)` by nine calls of `clmul` and the reductions the code inlines, with `beta c0`'s
  Karatsuba pieces left in the frame for the next round. The part writes only frame slots outside `Lv`'s, `rounds`'
  and the table's (`a4Slots`), so `RoundIn` is kept from C3a's state (`roundIn_keep`).

  ## Main results

  * `inner_limbs`: the inner sum's limbs from the products' words.
  * `roundIn_keep`: `RoundIn` kept by a frame over the stack that keeps every slot outside `a4Slots`.
  * `a4_r1`, `a4_r2`: the products of `beta c0` and `alpha w` (to label 406), the rest (to C3b).
  * `a4_proof`: `A4Goal`.
-/

import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA3
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open LeanVM.Protocol.Verifier (FoldRound)
open Rv64mc.Spec.Field

/-! ## The frame -/

/-- The slots A4 writes, none of them read by `RoundIn`. -/
def a4Slots : List Nat :=
  [0x1d8, 0x188, 0x1b0, 0x1a0, 0x1a8, 0x150, 0x198, 0x180, 0x170, 0x158, 0x168, 0x160, 0x128, 0x130, 0x148, 0x140,
    0x138, 0x190]

/-- **A step's memory from `M0`**: a frame over the stack below the entry's `sp`, the code, every slot outside
`a4Slots`. -/
def G4 (X : Ctx) (M0 M : MachineState) : Prop :=
  FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat) M0 M ∧ M.code = M0.code ∧
    ∀ o, o + 8 ≤ 0x380 → o ∉ a4Slots → M.getMem (X.at_ o) = M0.getMem (X.at_ o)

theorem g4_step {X : Ctx} {M0 M M' : MachineState} (h : G4 X M0 M)
    (hk : FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat) M M')
    (hc : M'.code = M.code) (hs : ∀ o, o + 8 ≤ 0x380 → o ∉ a4Slots → M'.getMem (X.at_ o) = M.getMem (X.at_ o)) :
    G4 X M0 M' :=
  ⟨h.1.trans hk fun _ h => h, hc.trans h.2.1, fun o ho hn => (hs o ho hn).trans (h.2.2 o ho hn)⟩

/-- `clmul`'s write set lies below the frame. -/
theorem sw_w {X : Ctx} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) {a : Word}
    (h : StackW X.env X.sp (fun _ => False) a) :
    X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat := by
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  simp only [StackW, or_false] at h
  omega

/-- A store to a frame slot keeps a word outside the stack. -/
theorem sm_w {X : Ctx} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) {a : Word}
    (ha : ¬(X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat)) {m : MachineState} {o : Nat}
    {v : Word} (ho : o + 8 ≤ 0x380) : (m.setMem (X.sp + BitVec.ofNat 64 o) v).getMem a = m.getMem a :=
  MachineState.getMem_setMem_ne fun he => by
    have e := at_stack hlo hhi ho
    have := congrArg BitVec.toNat he
    omega

/-- `clmul` keeps every frame slot. -/
theorem cw {X : Ctx} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) {m m' : MachineState}
    (h : ∀ a, ¬StackW X.env X.sp (fun _ => False) a → m'.getMem a = m.getMem a) :
    ∀ o, o + 8 ≤ 0x380 → m'.getMem (X.sp + BitVec.ofNat 64 o) = m.getMem (X.sp + BitVec.ofNat 64 o) :=
  fun o ho => h _ fun hs => by
    have e := Ctx.at_toNat hlo hhi (o := o) (by omega)
    have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
    unfold Ctx.at_ at e
    simp only [StackW, or_false] at hs
    omega

/-- **`RoundIn` kept by a step that keeps every slot outside `a4Slots`.** -/
theorem roundIn_keep {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals}
    {j : Nat} {c : E} {al : List E} {rs : List FoldRound} {table : List E} {alpha beta : E} {t' : Model.TState}
    {r r' : Reg → Word} {M M' : MachineState} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (h : RoundIn X cfg sc ℓ s j c al rs table alpha beta t' r M) (hG : G4 X M M') (h2 : r' .x2 = X.sp) :
    RoundIn X cfg sc ℓ s j c al rs table alpha beta t' r' M' := by
  obtain ⟨hj, htl, ⟨bRd, bT, ⟨hOk, hG', bV, bS, bR, bF, bA, bG, hVF, hLc, hHp, hTr⟩, hRd, hV⟩, hrl, hRF, ⟨c1, c2⟩,
    ⟨u1, u2⟩, h178, h1b8, hal, hgl, hRs, hPRs⟩ := h
  obtain ⟨hk, hcode, sl⟩ := hG
  have hkey : ∀ o ∈ lvSlots, o + 8 ≤ 0x380 ∧ o ∉ a4Slots := by decide
  obtain ⟨hN', hT', hag⟩ := lvN_stores (r' := r') hlo hae hP ⟨hOk, hG', bV, bS, bR, bF, bA, bG, hVF, hLc, hHp⟩ hTr
    hk (fun o ho => sl o (hkey o ho).1 (hkey o ho).2) h2 hcode
  refine ⟨hj, htl, ⟨bRd, bT, lv_of hN' hT',
    RdAt.agree hRd (sl _ (by decide) (by decide)) (sl _ (by decide) (by decide)) (sl _ (by decide) (by decide))
      (fun b hb => hag b (List.mem_append_left _ hb)), ?_⟩, hrl,
    rf_keep hRF fun o ho => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl <;> exact sl _ (by decide) (by decide),
    ⟨(sl _ (by decide) (by decide)).trans c1, (sl _ (by decide) (by decide)).trans c2⟩,
    ⟨(sl _ (by decide) (by decide)).trans u1, (sl _ (by decide) (by decide)).trans u2⟩,
    (sl _ (by decide) (by decide)).trans h178, (sl _ (by decide) (by decide)).trans h1b8, hal, hgl, hRs, hPRs⟩
  refine SlotsVecH.agree hV (by decide) (sl _ (by decide) (by decide)) (sl _ (by decide) (by decide))
    (fun o h => by cases h) (fun b hb => hag b (List.mem_append_right _ hb)) fun p x hp ha he => ?_
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize] at he hp ha ⊢
  exact ⟨(agree_word ha (k := 0) (by omega) (by omega) (by omega)).trans he.1,
    (agree_word ha (k := 8) (by omega) (by omega) (by omega)).trans he.2⟩

/-- **The inner sum's limbs**: `u0 + c`, `alpha w` and `beta (c0 + c1)` added limb by limb. -/
theorem inner_limbs (c : E) (table : List E) (alpha beta : E) : Model.limbs (innerOf c table alpha beta) =
    Model.eAdd (Model.eAdd (Model.eAdd (Model.limbs (table.getD 0 0)) (Model.limbs c))
      (Model.eMul (Model.limbs alpha) (Model.limbs (table.getD 1 0))))
      (Model.eMul (Model.limbs beta) (Model.eAdd (Model.limbs (table.getD 2 0)) (Model.limbs (table.getD 3 0)))) := by
  simp only [innerOf, ← Model.eAdd_eq, ← Model.eMul_eq]

/-! ## The cut at label 406 -/

/-- **After the sixth product** (label 406): C3a's state `M0` and a step from it, `beta` and `c0` in their registers,
`alpha`'s high limb in `x27`, `alpha w`'s three products in `x22`, `x20`; `x24`, `x25`; `x10`, `x11`, `alpha`'s low
limb in `0x1d8`, the limbs' sums of `alpha` in `0x170` and of `beta` in `0x150`, `beta c0`'s pieces, `c1`'s low limb
in `0x190`. -/
def N406 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (j : Nat) (c : E)
    (al : List E) (rs : List FoldRound) (table : List E) (alpha beta : E) (t' : Model.TState) (r : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ r0 M0, C3aAt X cfg sc ℓ s j c al rs table alpha beta t' r0 M0 ∧ G4 X M0 M ∧ r .x2 = X.sp ∧
    EReg r .x23 .x9 beta ∧ EReg r .x26 .x18 (table.getD 2 0) ∧ r .x27 = (Model.limbs alpha).2 ∧
    ClAt X r M (.rg .x22, .rg .x20) (Model.clmul (Model.limbs alpha).1 (Model.limbs (table.getD 1 0)).1) ∧
    ClAt X r M (.rg .x24, .rg .x25) (Model.clmul (Model.limbs alpha).2 (Model.limbs (table.getD 1 0)).2) ∧
    ClAt X r M (.rg .x10, .rg .x11) (Model.clmul ((Model.limbs alpha).2 ^^^ (Model.limbs alpha).1)
      ((Model.limbs (table.getD 1 0)).2 ^^^ (Model.limbs (table.getD 1 0)).1)) ∧
    M.getMem (X.at_ 0x1d8) = (Model.limbs alpha).1 ∧
    M.getMem (X.at_ 0x170) = (Model.limbs alpha).2 ^^^ (Model.limbs alpha).1 ∧
    M.getMem (X.at_ 0x150) = (Model.limbs beta).1 ^^^ (Model.limbs beta).2 ∧ BetaC0At X r M table beta ∧
    M.getMem (X.at_ 0x190) = (Model.limbs (table.getD 3 0)).1

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

set_option maxHeartbeats 470000 in -- one executor run: six calls of `clmul`
set_option rv_sym.heap true in
/-- **The six products** (labels 368 to 405): to `N406`. -/
theorem a4_r1 (X : Ctx) Q ret top rest cfg sc ℓ s j c al rs table alpha beta (hH : Hyp env p i L n need X Q ret top)
    (t' : Model.TState)
    (k : ∀ r M, N406 X cfg sc ℓ s j c al rs table alpha beta t' r M → AtV p i Q ret top rest 812 r M)
    (r : Reg → Word) (M : MachineState) (hC : C3aAt X cfg sc ℓ s j c al rs table alpha beta t' r M) :
    AtV p i Q ret top rest 736 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hC' := hC
  obtain ⟨⟨hj, htl, ⟨bRd, bT, hLv, hRd, hVt⟩, hrl, hRF, hc, hu, h178, h1b8, hal, hgl, hRs, hPRs⟩, ⟨a8, a27⟩,
    ⟨b23, b9⟩, ⟨w19, w21⟩, ⟨c26, c18⟩, h190, k24, k25⟩ := hC
  have hV := hLv.2.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hFr := hV.1
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have h2 : r .x2 = X.sp := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWM : WindowsH X.env top M := hW.after hcode
  have hR := And.intro h2 (And.intro a8 (And.intro a27 (And.intro b23 (And.intro b9 (And.intro w19
    (And.intro w21 (And.intro c26 (And.intro c18 (And.intro k24 k25)))))))))
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [812] with [hL] using [F.hCl]
  have e472 : m5.getMem (X.sp + 472#64) = (Model.limbs alpha).1 := by
    simp (disch := omega) only [cw hlo hhi2 hret5_14, cw hlo hhi2 hret4_14, cw hlo hhi2 hret3_14,
      cw hlo hhi2 hret2_14, cw hlo hhi2 hret1_14, sm_off, MachineState.getMem_setMem_eq]
  have hs6 := cw hlo hhi2 hret6_14
  have hs5 := cw hlo hhi2 hret5_14
  have hs4 := cw hlo hhi2 hret4_14
  have hs3 := cw hlo hhi2 hret3_14
  have hs2 := cw hlo hhi2 hret2_14
  have hs1 := cw hlo hhi2 hret1_14
  simp only [Ctx.at_] at h190
  refine k _ _ ⟨r, M, hC', ⟨fun a ha => ?_, ?_, fun o ho hn => ?_⟩, Tactic.rf_get_x2 ..,
    ⟨Tactic.rf_get_x23 .., Tactic.rf_get_x9 ..⟩, ⟨Tactic.rf_get_x26 .., Tactic.rf_get_x18 ..⟩, Tactic.rf_get_x27 ..,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩,
    ?_, ?_, ?_, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · have hs : ¬StackW X.env X.sp (fun _ => False) a := fun h => ha (sw_w hlo h)
    simp (disch := omega) only [hret6_14 a hs, hret5_14 a hs, hret4_14 a hs, hret3_14 a hs, hret2_14 a hs,
      hret1_14 a hs, sm_w hlo hhi2 ha]
  · simp only [hret6_18, hret5_18, hret4_18, hret3_18, hret2_18, hret1_18, MachineState.code_setMem]
  · simp only [a4Slots, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    simp only [Ctx.at_]
    simp (disch := omega) only [hs6, hs5, hs4, hs3, hs2, hs1, sm_off]
  all_goals simp only [Ctx.at_, Pl.get, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x22, Tactic.rf_get_x20,
    Tactic.rf_get_x24, Tactic.rf_get_x25]
  all_goals try simp (disch := omega) only [hs6, hs5, hs4, hs3, hs2, hs1, sm_off, MachineState.getMem_setMem_eq,
    h190]
  all_goals simp only [lo128, hi128, BitVec.xor_comm (Model.limbs (table.getD 2 0)).1]

set_option maxHeartbeats 470000 in -- one executor run: three calls of `clmul`, the reductions, the value
set_option rv_sym.heap true in
/-- **The reductions and `beta (c0 + c1)`** (labels 406 to 524): to C3b. -/
theorem a4_r2 (X : Ctx) Q ret top rest cfg sc ℓ s j c al rs table alpha beta (hH : Hyp env p i L n need X Q ret top)
    (t' : Model.TState)
    (k : ∀ t' r M, C3bAt X cfg sc ℓ s j c al rs table alpha beta t' r M → AtV p i Q ret top rest 1050 r M)
    (r : Reg → Word) (M : MachineState) (hC : N406 X cfg sc ℓ s j c al rs table alpha beta t' r M) :
    AtV p i Q ret top rest 812 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨r0, M0, hC0, hG, h2, ⟨b23, b9⟩, ⟨d26, d18⟩, a27, ⟨p0l, p0h⟩, ⟨p1l, p1h⟩, ⟨pml, pmh⟩, s1d8, s170, s150,
    hK, s190⟩ := hC
  have hLv := hC0.1.2.2.1.choose_spec.choose_spec.1
  have hV := hLv.2.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hFr := hV.1
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hcode : M.code = X.m.code := hG.2.1.trans hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env top M := hW.after hcode
  have hSt : X.env.Static M := X.env.static_frameW hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hG.1 fun a ha =>
    .inr (by have := X.env.layout; omega)
  have p0l' : r .x22 = lo128 (Model.clmul (Model.limbs alpha).1 (Model.limbs (table.getD 1 0)).1) := p0l
  have p0h' : r .x20 = hi128 (Model.clmul (Model.limbs alpha).1 (Model.limbs (table.getD 1 0)).1) := p0h
  have p1l' : r .x24 = lo128 (Model.clmul (Model.limbs alpha).2 (Model.limbs (table.getD 1 0)).2) := p1l
  have p1h' : r .x25 = hi128 (Model.clmul (Model.limbs alpha).2 (Model.limbs (table.getD 1 0)).2) := p1h
  have pml' : r .x10 = lo128 (Model.clmul ((Model.limbs alpha).2 ^^^ (Model.limbs alpha).1)
      ((Model.limbs (table.getD 1 0)).2 ^^^ (Model.limbs (table.getD 1 0)).1)) := pml
  have pmh' : r .x11 = hi128 (Model.clmul ((Model.limbs alpha).2 ^^^ (Model.limbs alpha).1)
      ((Model.limbs (table.getD 1 0)).2 ^^^ (Model.limbs (table.getD 1 0)).1)) := pmh
  have hR := And.intro h2 (And.intro b23 (And.intro b9 (And.intro d26 (And.intro d18 (And.intro a27
    (And.intro p0l' (And.intro p0h' (And.intro p1l' (And.intro p1h' (And.intro pml' pmh'))))))))))
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1050] with [hL] using [F.hCl]
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨-, -, -, -, -, ⟨c1, c2⟩, ⟨u1, u2⟩, h178, -⟩ := hC0.1
  have g1d0 := (hG.2.2 0x1d0 (by decide) (by decide)).trans c1
  have g1c8 := (hG.2.2 0x1c8 (by decide) (by decide)).trans c2
  have g1e0 := (hG.2.2 0x1e0 (by decide) (by decide)).trans u1
  have g1e8 := (hG.2.2 0x1e8 (by decide) (by decide)).trans u2
  have g178 := (hG.2.2 0x178 (by decide) (by decide)).trans h178
  obtain ⟨⟨q0l, q0h⟩, ⟨q1l, q1h⟩, ⟨qml, qmh⟩⟩ := hK
  simp only [Ctx.at_, Pl.get] at g1d0 g1c8 g1e0 g1e8 g178 s1d8 s170 s150 s190 q0l q0h q1l q1h qml qmh
  have hs3 := cw hlo hhi2 hret3_14
  have hs2 := cw hlo hhi2 hret2_14
  have hs1 := cw hlo hhi2 hret1_14
  have hG' : G4 X M0 m3 := g4_step hG (fun a ha => by
      have hs : ¬StackW X.env X.sp (fun _ => False) a := fun h => ha (sw_w hlo h)
      simp (disch := omega) only [hret3_14 a hs, hret2_14 a hs, hret1_14 a hs, sm_w hlo hhi2 ha])
    (by simp only [hret3_18, hret2_18, hret1_18, MachineState.code_setMem]) fun o ho hn => by
      simp only [a4Slots, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
      simp only [Ctx.at_]
      simp (disch := omega) only [hs3, hs2, hs1, sm_off]
  refine k t' _ _ ⟨roundIn_keep hlo F.hae hP hC0.1 hG' (Tactic.rf_get_x2 ..), ⟨?_, Tactic.rf_get_x27 ..⟩, ?_,
    Tactic.rf_get_x23 .., ?_, ⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals simp only [Ctx.at_, Pl.get, Tactic.rf_get_x24, Tactic.rf_get_x19, Tactic.rf_get_x20]
  all_goals simp (disch := omega) only [hs3, hs2, hs1, sm_off, MachineState.getMem_setMem_eq, g1d0, g1c8, g1e0,
    g1e8, g178, s1d8, s170, s150, s190, q0l, q0h, q1l, q1h, qml, qmh]
  · exact BitVec.xor_comm _ _
  all_goals
    rw [inner_limbs, eMul_eq_halves' (Model.limbs alpha), eMul_eq_halves (Model.limbs beta)]
    simp only [Model.eAdd]
    rw [BitVec.xor_comm (Model.limbs (table.getD 2 0)).1, BitVec.xor_comm (Model.limbs (table.getD 2 0)).2]
    try rw [BitVec.xor_comm ((Model.limbs (table.getD 3 0)).1 ^^^ (Model.limbs (table.getD 2 0)).1)]
    field_norm
    generalize Model.clmul (Model.limbs alpha).1 (Model.limbs (table.getD 1 0)).1 = P0
    generalize Model.clmul (Model.limbs alpha).2 (Model.limbs (table.getD 1 0)).2 = P1
    generalize Model.clmul ((Model.limbs alpha).2 ^^^ (Model.limbs alpha).1) _ = PM
    generalize Model.clmul (Model.limbs beta).1 _ = Q0
    generalize Model.clmul (Model.limbs beta).2 _ = Q1
    generalize Model.clmul ((Model.limbs beta).1 ^^^ (Model.limbs beta).2) _ = QM
    ac_rfl

theorem a4_proof : A4Goal env p i L n need := by
  intro X Q ret top rest cfg sc ℓ s j c al rs table alpha beta hH k t' r M hC
  exact a4_r1 X Q ret top rest cfg sc ℓ s j c al rs table alpha beta hH t'
    (a4_r2 X Q ret top rest cfg sc ℓ s j c al rs table alpha beta hH t' k) r M hC

end Rv64mc.ProofF.Whir.StackedOpening

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a4_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.StackedOpening.a4_proof
