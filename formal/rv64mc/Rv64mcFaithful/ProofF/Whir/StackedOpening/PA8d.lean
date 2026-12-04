/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.PA8d

  **Part A8d of `verify_stacked_opening`** (labels 1494 to 1555, R19): from A8's four `Err` entries (`E1494`,
  `E1498`, `E1503`, `E1508`, in `PA8I`) to `D0`. Each entry loads the result word and falls into a chain of frees,
  each skipped where the capacity is zero: the weights (`a8d_w`), the queries (`a8d_q`), the OOD point (`a8d_o`) and
  `high` (`a8d_h`, then `D0` by `d0At_of`). Between the frees `B8` keeps the level's frame and the blocks still to
  free (`b8_free`, by `lvE_free`).

  ## Main results

  * `lvE_free`, `b8_free`: `LvE` and `B8` after a free.
  * `a8d_proof`: the four entries to `D0`.
-/

import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA8I
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA11

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open LeanVM.Protocol.Verifier (FoldRound)

/-! ## A free inside `B8` -/

theorem stepW_top {env : EnvH} {lv : List Hole} {sp sp' a : Word} (h : StepW env lv sp a)
    (hsp : sp.toNat ≤ sp'.toNat) : StepW env lv sp' a := by
  rcases h with h | h | h | h
  · exact .inl ⟨h.1, by omega⟩
  · exact h.elim
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

theorem lvE_perm {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {more more' : List Hole} {δ : Nat}
    {r : Reg → Word} {M : MachineState} (h : LvE X cfg sc ℓ al gl root more δ r M) (hp : more.Perm more') :
    LvE X cfg sc ℓ al gl root more' δ r M := by
  obtain ⟨h1, h2, bV, bS, bR, bF, bA, bG, h3, h4, ⟨g, lv, hA, hperm, hfr, hhi⟩⟩ := h
  exact ⟨h1, h2, bV, bS, bR, bF, bA, bG, h3, h4, ⟨g, lv, hA, hperm.trans ((hp.append_left _).append_right _),
    fun c hc => hfr c ((hp.append_left _).mem_iff.2 hc), hhi⟩⟩

theorem b8_perm {X : Ctx} {more more' : List Hole} {r : Reg → Word} {M : MachineState} (h : B8 X more r M)
    (hp : more.Perm more') : B8 X more' r M := by
  obtain ⟨cfg, sc, ℓ, al, gl, root, δ, f, rs, sub, bRd, bSub, bH, hv, hN, hR⟩ := h
  exact ⟨cfg, sc, ℓ, al, gl, root, δ, f, rs, sub, bRd, bSub, bH, hv, lvE_perm hN (hp.append_left _), hR⟩

/-- **`LvE` after a free** of the block `b` heading `more`: the frame's slots and the other blocks kept. -/
theorem lvE_free {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {δ : Nat} {rem : List Hole}
    {r r2 : Reg → Word} {M m1 : MachineState} {b : Hole} {g g' : LHeap} {lv : List Hole} {w : Word}
    {bV bS bR bF bA bG : List Hole}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hOk : LvOk X cfg ℓ) (hGF : ∀ c ∈ gl, GluedFits X cfg ℓ al c)
    (hVF : VFr X cfg sc r M bV bS bR bF) (hLc : LcAt X M ℓ al gl root bA bG)
    (hA : AllocAt X.env.alloc M g lv) (hperm : lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (b :: rem) ++ X.live))
    (hfr : ∀ c ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (b :: rem), c ∉ X.live)
    (hhi' : g.list.hi ≤ X.τ + (δ + grownP al.length gl.length))
    (hk : ∀ a, ¬ StepW X.env (lv.erase b) X.sp a → m1.getMem a = M.getMem a)
    (hA2 : AllocAt X.env.alloc (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w) g' (lv.erase b))
    (hc : m1.code = M.code) (h2 : r2 .x2 = X.sp) :
    LvE X cfg sc ℓ al gl root rem δ r2 (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w) ∧
      (∀ o, o < 0x380 → (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w).getMem (X.at_ o) = M.getMem (X.at_ o)) ∧
      ∀ c ∈ rem, Agree M (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w) (c.addr / 8 * 8) (c.addr + c.size) := by
  set M2 := m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w with hM2
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hl := X.env.layout
  have hss := X.env.stat_le_stack
  have hsl0 := X.env.stackLimit.isLt
  have hs0 : 0 < X.env.alloc.statSize := by rw [hae]; decide
  have hAd : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hnd := hperm.nodup_iff.1 (canon_nodup hA.1.2.2.1)
  have hpe : (lv.erase b).Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ rem ++ X.live) := by
    have h3 : (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (b :: rem) ++ X.live).Perm
        (b :: (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ rem ++ X.live)) := by
      simpa only [List.append_assoc, List.cons_append] using
        (List.perm_middle (l₁ := bV ++ bS ++ bR ++ bF ++ bA ++ bG) (a := b) (l₂ := rem ++ X.live))
    have h4 := h3.erase b
    rw [List.erase_cons_head] at h4
    exact (hperm.erase b).trans h4
  have hsub : ∀ c ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ X.live, c ∈ lv.erase b := fun c hc => hpe.mem_iff.2 (by
    simp only [List.mem_append] at hc ⊢
    rcases hc with ((((((h | h) | h) | h) | h) | h) | h) <;> simp only [h, true_or, or_true])
  have hheapW : StepW X.env (lv.erase b) (X.regs .x2) (BitVec.ofNat 64 X.env.alloc.heap) :=
    StepW.static (by rw [hAd]) (by rw [hAd]; omega)
  have hk' : FrameW (fun a => StepW X.env (lv.erase b) (X.regs .x2) a ∨ ((X.regs .x10).toNat ≤ a.toNat ∧
      a.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize)) M M2 := fun a ha => by
    rw [hM2, MachineState.getMem_setMem_ne (fun e => ha (.inl (by rw [e]; exact hheapW)))]
    exact hk a fun h => ha (.inl (stepW_top h (by omega)))
  have hcs : ∀ o, o < 0x380 → (X.at_ o).toNat = (X.regs .x2).toNat - 0x380 + o := fun o ho => by
    have e := Ctx.at_toNat hlo hhi ho
    unfold Ctx.at_ at e ⊢; omega
  have hsl2 : ∀ o, o < 0x380 → M2.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => by
    rw [hM2, MachineState.getMem_setMem_ne (ne_tn' (by rw [hcs o ho, hAd]; omega))]
    exact hk _ (slot_nW hlo hhi ho)
  have hkey : ∀ o ∈ lvSlots, o < 0x380 := by decide
  have hc2 : M2.code = M.code := by simp only [hM2, MachineState.code_setMem, hc]
  obtain ⟨hV', hLc'⟩ := lvParts_keepT (r' := r2) hlo hP hA2.1 hsub (fun c hc => hfr c (by
      simp only [List.mem_append] at hc ⊢
      rcases hc with (((((h | h) | h) | h) | h) | h) <;> simp only [h, true_or, or_true]))
    hVF hLc hk' (fun o ho => hsl2 o (hkey o ho)) h2 hc2
  have hbt : X.env.alloc.bottom ≤ X.env.alloc.top := by rw [hae]; decide
  have hhi2 : g'.list.hi ≤ g.list.hi := by
    have e1 := hA.1.1
    have e2 := hA.1.2.1
    have e3 := hA2.1.1
    have e4 := hA2.1.2.1
    have := GhostOk.bottom_le_hi hA.1 hbt
    have := hA.1.2.2.1.hi_le_top
    exact hA2.1.2.2.1.hi_le (by omega) (by omega) fun c hc => hA.1.2.2.1.stop_le_hi (List.mem_of_mem_erase hc)
  refine ⟨⟨hOk, hGF, bV, bS, bR, bF, bA, bG, hV', hLc', ⟨g', lv.erase b, hA2, hpe, fun c hc => hfr c ?_, by omega⟩⟩,
    hsl2, fun c hc => free_agree hlo hae hA (hperm.mem_iff.2 (by simp)) (hperm.mem_iff.2 (by simp [hc])) ?_ hk⟩
  · simp only [List.mem_append, List.mem_cons] at hc ⊢
    rcases hc with ((((((h | h) | h) | h) | h) | h) | h) <;> simp only [h, true_or, or_true]
  · rintro rfl
    have hc' := List.nodup_iff_count_le_one.1 hnd c
    have h3 := List.count_pos_iff.2 hc
    simp only [List.count_append, List.count_cons_self] at hc' h3
    omega

/-- **The subspace kept** where its six header words and its blocks are. -/
theorem sub_keep {X : Ctx} {M M' : MachineState} {sub : Model.SubspaceRust} {bSub : List Hole}
    (h : SubspaceAtH M (X.at_ 0x220) sub bSub)
    (hs : ∀ q ∈ [0x220, 0x228, 0x230, 0x238, 0x240, 0x248], M'.getMem (X.at_ q) = M.getMem (X.at_ q))
    (hb : ∀ b ∈ bSub, Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) : SubspaceAtH M' (X.at_ 0x220) sub bSub := by
  obtain ⟨b1, b2, h1, h2, rfl⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
  refine ⟨b1, b2, kvec_agree h1 ?_ ?_ ?_ (fun b hb' => hb b (List.mem_append_left _ hb')),
    kvec_agree h2 ?_ ?_ ?_ (fun b hb' => hb b (List.mem_append_right _ hb')), rfl⟩ <;>
    simp only [GenF.Layouts.Subspace.roots, GenF.Layouts.Subspace.inverses, GenF.Layouts.Vec.cap,
      GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, Ctx.at_add] <;> simp only [hs]

/-- **`B8` after a free** of its first block `b`: given `deallocate`'s post at the allocator `g`, `lv` of `B8`'s
blocks, `B8` without `b`, the frame's slots and the other blocks kept. -/
theorem b8_free {X : Ctx} {b : Hole} {rest : List Hole} {r : Reg → Word} {M : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (h : B8 X (b :: rest) r M) :
    ∃ g lv, AllocAt X.env.alloc M g lv ∧ b ∈ lv ∧ ∀ (m1 : MachineState) (g' : LHeap) (w : Word) (r2 : Reg → Word),
      (∀ a, ¬ StepW X.env (lv.erase b) X.sp a → m1.getMem a = M.getMem a) →
      AllocAt X.env.alloc (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w) g' (lv.erase b) → m1.code = M.code →
      r2 .x2 = X.sp → r2 .x21 = r .x21 → r2 .x23 = r .x23 →
      B8 X rest r2 (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w) ∧
        (∀ o, o < 0x380 → (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w).getMem (X.at_ o) = M.getMem (X.at_ o)) ∧
        ∀ c ∈ rest, Agree M (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w) (c.addr / 8 * 8) (c.addr + c.size) := by
  obtain ⟨cfg, sc, ℓ, al, gl, root, δ, f, rs, sub, bRd, bSub, bH, hv, hN, hRd, hS, hH, hJ, h21, h23⟩ := h
  obtain ⟨hOk, hGF, bV, bS, bR, bF, bA, bG, hVF, hLc, ⟨g, lv, hA, hperm, hfr, hhi'⟩⟩ :=
    lvE_perm hN (more' := b :: (bRd ++ bSub ++ bH ++ rest)) List.perm_middle
  refine ⟨g, lv, hA, hperm.mem_iff.2 (by simp), fun m1 g' w r2 hk hA2 hc h2 h21' h23' => ?_⟩
  obtain ⟨hN', hsl, hag⟩ := lvE_free hlo hhi hae hP hOk hGF hVF hLc hA hperm hfr hhi' hk hA2 hc h2
  have ag : ∀ c ∈ bRd ++ bSub ++ bH, Agree M (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w) (c.addr / 8 * 8)
      (c.addr + c.size) := fun c hc => hag c (List.mem_append_left _ hc)
  obtain ⟨j1, j2, j3⟩ := hJ
  refine ⟨⟨cfg, sc, ℓ, al, gl, root, δ, f, rs, sub, bRd, bSub, bH, hv, hN',
    RdAt.agree hRd (hsl _ (by decide)) (hsl _ (by decide)) (hsl _ (by decide)) (fun c hc => ag c (by simp [hc])),
    sub_keep hS (fun q hq => hsl q (by simp at hq; omega)) (fun c hc => ag c (by simp [hc])),
    SlotsVecH.agree hH (by decide) (hsl _ (by decide)) (hsl _ (by decide)) (fun o h => by cases h)
      (fun c hc => ag c (by simp [hc])) eel_keep,
    ⟨by rw [hsl _ (by decide), hsl _ (by decide), j1], by rw [hsl _ (by decide), hsl _ (by decide), j2],
      by rw [hsl _ (by decide), hsl _ (by decide), j3]⟩,
    by rw [h21', h21, hsl _ (by decide)], h23'.trans h23⟩, hsl,
    fun c hc => hag c (List.mem_append_right _ hc)⟩

theorem b8_regs {X : Ctx} {more : List Hole} {r r' : Reg → Word} {M : MachineState} (h : B8 X more r M)
    (h2 : r' .x2 = X.sp) (h21 : r' .x21 = r .x21) (h23 : r' .x23 = r .x23) : B8 X more r' M := by
  obtain ⟨cfg, sc, ℓ, al, gl, root, δ, f, rs, sub, bRd, bSub, bH, hv, hN, hRd, hS, hH, hJ, e21, e23⟩ := h
  obtain ⟨h1, hg, bV, bS, bR, bF, bA, bG, hV, hLc, hHp⟩ := hN
  exact ⟨cfg, sc, ℓ, al, gl, root, δ, f, rs, sub, bRd, bSub, bH, hv,
    ⟨h1, hg, bV, bS, bR, bF, bA, bG, ⟨⟨h2, hV.1.2⟩, hV.2⟩, hLc, hHp⟩, hRd, hS, hH, hJ, h21.trans e21, h23.trans e23⟩

/-- `B8`'s frame facts: the stack pointer, the code, the static data. -/
theorem b8_fr {X : Ctx} {more : List Hole} {r : Reg → Word} {M : MachineState} (h : B8 X more r M) :
    r .x2 = X.sp ∧ M.code = X.m.code ∧ X.env.Static M ∧ r .x23 = BitVec.ofNat 64 X.env.alloc.heap := by
  obtain ⟨cfg, sc, ℓ, al, gl, root, δ, f, rs, sub, bRd, bSub, bH, hv, hN, -, -, -, -, -, e23⟩ := h
  obtain ⟨-, -, bV, bS, bR, bF, bA, bG, hV, -⟩ := hN
  exact ⟨hV.1.1, hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, e23⟩

/-- **`D0` from `B8` with nothing left to free.** -/
theorem d0_of_b8 {X : Ctx} {r : Reg → Word} {M : MachineState}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (h : B8 X [] r M)
    (h18 : r .x18 = M.getMem (X.at_ 0x40)) (hw : ErrW X (r .x9)) : D0At X r M := by
  obtain ⟨cfg, sc, ℓ, al, gl, root, δ, f, rs, sub, bRd, bSub, bH, hv, hN, hRd, hS, hH, hJ, h21, h23⟩ := h
  exact d0At_of hP.2.2.2.2.2.2.2.2.2.2.2.2.1 (by simpa only [List.append_nil] using hN) hRd hS hH hJ h18 h21 h23
    ⟨fun he => (hw.2.2 he).elim, fun _ => hw.1, fun _ => hw.2.1⟩

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

/-! ## `high`'s free (labels 1545 to 1555) -/

/-- **Before `high`'s free** (label 1545): `B8` owning `high`'s blocks, the result word in `x9`, `x18` the
inverses' size. -/
def F1545 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ high bHi, B8 X bHi r M ∧ SlotsVecH GenF.Layouts.E.byteSize EEl X M 0xa8 0x158 (some 0x150) high bHi ∧
    ErrW X (r .x9) ∧ r .x18 = M.getMem (X.at_ 0x40)

set_option maxHeartbeats 375000 in -- both branches of the capacity test, `deallocate` and the hand-over
set_option rv_sym.heap true in
/-- **`high` freed** (labels 1545 to 1555): to `D0`. -/
theorem a8d_h (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (kD0 : ∀ r M, D0At X r M → AtV p i Q ret top rest 3112 r M) (r : Reg → Word) (M : MachineState)
    (hC : F1545 X r M) : AtV p i Q ret top rest 3090 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hae := F.hae
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hp := F.hp
  have hL := F.hL
  obtain ⟨high, bHi, hB, ⟨cap, hcap, -, hle, hcl, hov, hbuf, -⟩, hw, h18⟩ := hC
  obtain ⟨h2, hcode, hSt, h23⟩ := b8_fr hB
  have hWM : WindowsH X.env top M := hW.after hcode
  have hAd : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
    have := X.env.stat_le_stack
    have := X.env.stackLimit.isLt
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  simp only [GenF.Layouts.E.byteSize] at hov hbuf
  simp only [Ctx.at_] at hcap h18
  rcases hbuf with ⟨h0, rfl⟩ | ⟨hpos, bw, rfl, hba, hbs⟩
  · have hR := And.intro h2 (And.intro h18 (And.intro h23 hcap))
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [3112, 3104] with [hL]
    · exact kD0 _ _ (d0_of_b8 hP (b8_regs hB (Tactic.rf_get_x2 ..) (Tactic.rf_get_x21 ..)
        ((Tactic.rf_get_x23 ..).trans h23.symm)) (Tactic.rf_get_x18 ..) (by rw [Tactic.rf_get_x9]; exact hw))
    · exact absurd (by rw [hcap, show cap = 0 by omega]) hc
  · obtain ⟨g, lv, hA, hb, hfree⟩ := b8_free hlo hhi2 hae hP hB
    obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := F.hD.site hae (b := bw) (lv := lv) hb rfl hd' hAd
    have hR := And.intro h2 (And.intro h18 (And.intro h23 hcap))
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [3112] with [hL] using [hgD]
    · exact absurd (ofNat_ne0 hcl (hcap.symm.trans hc)) (by omega)
    · exact ⟨hA⟩
    · exact hba.symm
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
      rw [hcap, shlN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hbs]
      norm_num
    · obtain ⟨hB', hsl, -⟩ := hfree _ _ _ _ hret1_14 hret1_18.get hret1_19 (Tactic.rf_get_x2 ..)
        (Tactic.rf_get_x21 ..) ((Tactic.rf_get_x23 ..).trans h23.symm)
      exact kD0 _ _ (d0_of_b8 hP hB' ((Tactic.rf_get_x18 ..).trans (hsl 0x40 (by decide)).symm)
        (by rw [Tactic.rf_get_x9]; exact hw))

/-! ## The OOD point's free (labels 1533 to 1544) -/

/-- **Before the OOD point's free** (label 1534): `B8` owning `high`'s and the OOD point's blocks, the result word in
`x19`, `x18` the inverses' size, the OOD point's pointer and capacity in `x9`, `x13`. -/
def F1534 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ high z bHi bO, B8 X (bHi ++ bO) r M ∧
    SlotsVecH GenF.Layouts.E.byteSize EEl X M 0xa8 0x158 (some 0x150) high bHi ∧
    SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x70 0xc8 (some 0x68) z bO ∧ ErrW X (r .x19) ∧
    r .x18 = M.getMem (X.at_ 0x40) ∧ r .x9 = M.getMem (X.at_ 0xc8) ∧ r .x13 = M.getMem (X.at_ 0x70)

set_option rv_sym.heap true in
/-- **The OOD point freed** (labels 1534 to 1544): to `F1545`. -/
theorem a8d_o (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (k : ∀ r M, F1545 X r M → AtV p i Q ret top rest 3090 r M) (r : Reg → Word) (M : MachineState)
    (hC : F1534 X r M) : AtV p i Q ret top rest 3068 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hae := F.hae
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hp := F.hp
  have hL := F.hL
  obtain ⟨high, z, bHi, bO, hB, hHi, ⟨cap, hcap, -, hle, hcl, hov, hbuf, -⟩, hw, h18, h9, h13⟩ := hC
  obtain ⟨h2, hcode, hSt, h23⟩ := b8_fr hB
  have hWM : WindowsH X.env top M := hW.after hcode
  have hAd : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
    have := X.env.stat_le_stack
    have := X.env.stackLimit.isLt
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  simp only [GenF.Layouts.E.byteSize] at hov hbuf
  simp only [Ctx.at_] at hcap h18 h9 h13
  rcases hbuf with ⟨h0, rfl⟩ | ⟨hpos, bw, rfl, hba, hbs⟩
  · have hR := And.intro h2 (And.intro h18 (And.intro h23 (And.intro h9 (And.intro h13 hcap))))
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [3090, 3080] with [hL]
    · exact k _ _ ⟨high, bHi, b8_regs (by simpa only [List.append_nil] using hB) (Tactic.rf_get_x2 ..)
        (Tactic.rf_get_x21 ..) ((Tactic.rf_get_x23 ..).trans h23.symm), hHi, by rw [Tactic.rf_get_x9]; exact hw,
        Tactic.rf_get_x18 ..⟩
    · exact absurd (by rw [hcap, show cap = 0 by omega]) hc
  · obtain ⟨g, lv, hA, hb, hfree⟩ := b8_free hlo hhi2 hae hP (b8_perm hB (List.perm_append_comm (l₂ := [bw])))
    obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := F.hD.site hae (b := bw) (lv := lv) hb rfl hd' hAd
    have hR := And.intro h2 (And.intro h18 (And.intro h23 (And.intro h9 (And.intro h13 hcap))))
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [3090] with [hL] using [hgD]
    · exact absurd (ofNat_ne0 hcl (hcap.symm.trans hc)) (by omega)
    · exact ⟨hA⟩
    · exact hba.symm
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
      rw [hcap, shlN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hbs]
      norm_num
    · obtain ⟨hB', hsl, hag⟩ := hfree _ _ _ _ hret1_14 hret1_18.get hret1_19 (Tactic.rf_get_x2 ..)
        (Tactic.rf_get_x21 ..) ((Tactic.rf_get_x23 ..).trans h23.symm)
      exact k _ _ ⟨high, bHi, hB', SlotsVecH.agree hHi (by decide) (hsl _ (by decide)) (hsl _ (by decide))
        (fun o h => by cases h; exact hsl _ (by decide)) hag eel_keep, by rw [Tactic.rf_get_x9]; exact hw,
        (Tactic.rf_get_x18 ..).trans (hsl 0x40 (by decide)).symm⟩

/-! ## The queries' free (labels 1521 to 1532) -/

/-- **Before the queries' free** (label 1521): `B8` owning `high`'s, the OOD point's and the queries' blocks, the
result word in `0x118`, `x18` the inverses' size, the OOD point's pointer in `x9`. -/
def F1521 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ high z qs bHi bO bQ, B8 X (bHi ++ bO ++ bQ) r M ∧
    SlotsVecH GenF.Layouts.E.byteSize EEl X M 0xa8 0x158 (some 0x150) high bHi ∧
    SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x70 0xc8 (some 0x68) z bO ∧
    SlotsVecH 8 WEl X M 0x38 0x148 (some 0x140) qs bQ ∧ ErrW X (M.getMem (X.at_ 0x118)) ∧
    r .x18 = M.getMem (X.at_ 0x40) ∧ r .x9 = M.getMem (X.at_ 0xc8)

set_option maxHeartbeats 680000 in -- both branches of the capacity test, `deallocate` and the hand-over
set_option rv_sym.heap true in
/-- **The queries freed** (labels 1521 to 1533): to `F1534`. -/
theorem a8d_q (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (k : ∀ r M, F1534 X r M → AtV p i Q ret top rest 3068 r M) (r : Reg → Word) (M : MachineState)
    (hC : F1521 X r M) : AtV p i Q ret top rest 3042 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hae := F.hae
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hp := F.hp
  have hL := F.hL
  obtain ⟨high, z, qs, bHi, bO, bQ, hB, hHi, hO, ⟨cap, hcap, -, hle, hcl, hov, hbuf, -⟩, hw, h18, h9⟩ := hC
  obtain ⟨h2, hcode, hSt, h23⟩ := b8_fr hB
  have hWM : WindowsH X.env top M := hW.after hcode
  have hAd : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
    have := X.env.stat_le_stack
    have := X.env.stackLimit.isLt
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  simp only [Ctx.at_] at hcap h18 h9
  rcases hbuf with ⟨h0, rfl⟩ | ⟨hpos, bw, rfl, hba, hbs⟩
  · have hR := And.intro h2 (And.intro h18 (And.intro h23 (And.intro h9 hcap)))
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [3068, 3058] with [hL]
    · exact k _ _ ⟨high, z, bHi, bO, b8_regs (by simpa only [List.append_nil] using hB) (Tactic.rf_get_x2 ..)
        (Tactic.rf_get_x21 ..) ((Tactic.rf_get_x23 ..).trans h23.symm), hHi, hO,
        by rw [Tactic.rf_get_x19]; exact hw, Tactic.rf_get_x18 .., Tactic.rf_get_x9 .., Tactic.rf_get_x13 ..⟩
    · exact absurd (by rw [hcap, show cap = 0 by omega]) hc
  · obtain ⟨g, lv, hA, hb, hfree⟩ := b8_free hlo hhi2 hae hP (b8_perm hB (List.perm_append_comm (l₂ := [bw])))
    obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := F.hD.site hae (b := bw) (lv := lv) hb rfl hd' hAd
    have hR := And.intro h2 (And.intro h18 (And.intro h23 (And.intro h9 hcap)))
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [3068] with [hL] using [hgD]
    · exact absurd (ofNat_ne0 hcl (hcap.symm.trans hc)) (by omega)
    · exact ⟨hA⟩
    · exact hba.symm
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
      rw [hcap, shlN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hbs]
      norm_num
    · obtain ⟨hB', hsl, hag⟩ := hfree _ _ _ _ hret1_14 hret1_18.get hret1_19 (Tactic.rf_get_x2 ..)
        (Tactic.rf_get_x21 ..) ((Tactic.rf_get_x23 ..).trans h23.symm)
      exact k _ _ ⟨high, z, bHi, bO, hB', SlotsVecH.agree hHi (by decide) (hsl _ (by decide)) (hsl _ (by decide))
          (fun o h => by cases h; exact hsl _ (by decide)) (fun c hc => hag c (by simp [hc])) eel_keep,
        SlotsVecH.agree hO (by decide) (hsl _ (by decide)) (hsl _ (by decide))
          (fun o h => by cases h; exact hsl _ (by decide)) (fun c hc => hag c (by simp [hc])) eel_keep,
        by rw [Tactic.rf_get_x19]; exact hw, (Tactic.rf_get_x18 ..).trans (hsl 0x40 (by decide)).symm,
        (Tactic.rf_get_x9 ..).trans (hsl 0xc8 (by decide)).symm, (Tactic.rf_get_x13 ..).trans
          ((hret1_14 _ (slot_nW hlo hhi2 (o := 0x70) (by decide))).trans (hsl 0x70 (by decide)).symm)⟩

/-! ## The weights' free (labels 1508 to 1520) -/

set_option maxHeartbeats 600000 in -- both branches of the capacity test, `deallocate` and the hand-over
set_option rv_sym.heap true in
/-- **`merkle`'s `Err`: the weights freed** (labels 1508 to 1520): from `E1508` to `F1521`. -/
theorem a8d_w (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (k : ∀ r M, F1521 X r M → AtV p i Q ret top rest 3042 r M) (r : Reg → Word) (M : MachineState)
    (hC : E1508 X r M) : AtV p i Q ret top rest 3016 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hae := F.hae
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hp := F.hp
  have hL := F.hL
  obtain ⟨high, z, qs, ws, bHi, bO, bQ, bW, hB, hHi, hO, hQ, ⟨cap, ptr, buf, ebs, hcap, hptr, -, -, hcl, hov, hbuf,
    hebl, he, rfl⟩, hw⟩ := hC
  have hnil : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl' => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl'
    exact (he j (by rw [hebl] at hj; exact hj) hj).2
  rw [hnil, List.append_nil] at hB
  obtain ⟨h2, hcode, hSt, h23⟩ := b8_fr hB
  have hWM : WindowsH X.env top M := hW.after hcode
  have hAd : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
    have := X.env.stat_le_stack
    have := X.env.stackLimit.isLt
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  simp only [GenF.Layouts.E.byteSize] at hov hbuf
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, X.at_add] at hcap hptr
  simp only [Ctx.at_] at hcap hptr
  subst hptr
  rcases hbuf with ⟨h0, rfl⟩ | ⟨hpos, bw, rfl, hba, hbs⟩
  · have hR := And.intro h2 (And.intro h23 hcap)
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [3042, 3034] with [hL]
    · exact k _ _ ⟨high, z, qs, bHi, bO, bQ, b8_regs (by simpa only [List.append_nil] using hB) (Tactic.rf_get_x2 ..)
        (Tactic.rf_get_x21 ..) ((Tactic.rf_get_x23 ..).trans h23.symm), hHi, hO, hQ, hw, Tactic.rf_get_x18 ..,
        Tactic.rf_get_x9 ..⟩
    · exact absurd (by rw [hcap, show cap = 0 by omega]) hc
  · obtain ⟨g, lv, hA, hb, hfree⟩ := b8_free hlo hhi2 hae hP (b8_perm hB (List.perm_append_comm (l₂ := [bw])))
    obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := F.hD.site hae (b := bw) (lv := lv) hb rfl hd' hAd
    have hR := And.intro h2 (And.intro h23 hcap)
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [3042] with [hL] using [hgD]
    · exact absurd (ofNat_ne0 hcl (hcap.symm.trans hc)) (by omega)
    · exact ⟨hA⟩
    · exact hba.symm
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
      rw [hcap, shlN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hbs]
      norm_num
    · obtain ⟨hB', hsl, hag⟩ := hfree _ _ _ _ hret1_14 hret1_18.get hret1_19 (Tactic.rf_get_x2 ..)
        (Tactic.rf_get_x21 ..) ((Tactic.rf_get_x23 ..).trans h23.symm)
      exact k _ _ ⟨high, z, qs, bHi, bO, bQ, hB',
        SlotsVecH.agree hHi (by decide) (hsl _ (by decide)) (hsl _ (by decide))
          (fun o h => by cases h; exact hsl _ (by decide)) (fun c hc => hag c (by simp [hc])) eel_keep,
        SlotsVecH.agree hO (by decide) (hsl _ (by decide)) (hsl _ (by decide))
          (fun o h => by cases h; exact hsl _ (by decide)) (fun c hc => hag c (by simp [hc])) eel_keep,
        SlotsVecH.agree hQ (by decide) (hsl _ (by decide)) (hsl _ (by decide))
          (fun o h => by cases h; exact hsl _ (by decide)) (fun c hc => hag c (by simp [hc]))
          (fun p x h1 h2 he => (h2 p (by omega) (by omega)).trans he),
        by rw [hsl 0x118 (by decide)]; exact hw, (Tactic.rf_get_x18 ..).trans (hsl 0x40 (by decide)).symm,
        (Tactic.rf_get_x9 ..).trans (hsl 0xc8 (by decide)).symm⟩

/-! ## The other entries (labels 1494 to 1507) -/

set_option rv_sym.heap true in
/-- **`read_ood`'s `Err`** (labels 1494 to 1497): from `E1494` to `F1545`. -/
theorem a8d_e1494 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (k : ∀ r M, F1545 X r M → AtV p i Q ret top rest 3090 r M) (r : Reg → Word) (M : MachineState)
    (hC : E1494 X r M) : AtV p i Q ret top rest 2988 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by have := F.al; omega)
  have hp := F.hp
  have hL := F.hL
  obtain ⟨high, bHi, hB, hHi, hw⟩ := hC
  obtain ⟨h2, hcode, hSt, h23⟩ := b8_fr hB
  have hWM : WindowsH X.env top M := hW.after hcode
  have hR := And.intro h2 h23
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [3090] with [hL]
  exact k _ _ ⟨high, bHi, b8_regs hB (Tactic.rf_get_x2 ..) (Tactic.rf_get_x21 ..)
    ((Tactic.rf_get_x23 ..).trans h23.symm), hHi,
    by rw [Tactic.rf_get_x9]; exact hw, Tactic.rf_get_x18 ..⟩

set_option rv_sym.heap true in
/-- **`grind_check`'s `Err`** (labels 1498 to 1502): from `E1498` to `F1534`. -/
theorem a8d_e1498 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (k : ∀ r M, F1534 X r M → AtV p i Q ret top rest 3068 r M) (r : Reg → Word) (M : MachineState)
    (hC : E1498 X r M) : AtV p i Q ret top rest 2996 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by have := F.al; omega)
  have hp := F.hp
  have hL := F.hL
  obtain ⟨high, z, bHi, bO, hB, hHi, hO, hw⟩ := hC
  obtain ⟨h2, hcode, hSt, h23⟩ := b8_fr hB
  have hWM : WindowsH X.env top M := hW.after hcode
  have hR := And.intro h2 h23
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [3068] with [hL]
  exact k _ _ ⟨high, z, bHi, bO, b8_regs hB (Tactic.rf_get_x2 ..) (Tactic.rf_get_x21 ..)
    ((Tactic.rf_get_x23 ..).trans h23.symm),
    hHi, hO, by rw [Tactic.rf_get_x19]; exact hw, Tactic.rf_get_x18 .., Tactic.rf_get_x9 .., Tactic.rf_get_x13 ..⟩

set_option rv_sym.heap true in
/-- **`sample_queries`' `Err`** (labels 1503 to 1507, 1533): from `E1503` to `F1534`. -/
theorem a8d_e1503 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (k : ∀ r M, F1534 X r M → AtV p i Q ret top rest 3068 r M) (r : Reg → Word) (M : MachineState)
    (hC : E1503 X r M) : AtV p i Q ret top rest 3006 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by have := F.al; omega)
  have hp := F.hp
  have hL := F.hL
  obtain ⟨high, z, bHi, bO, hB, hHi, hO, hw⟩ := hC
  obtain ⟨h2, hcode, hSt, h23⟩ := b8_fr hB
  have hWM : WindowsH X.env top M := hW.after hcode
  have hR := And.intro h2 h23
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [3068] with [hL]
  exact k _ _ ⟨high, z, bHi, bO, b8_regs hB (Tactic.rf_get_x2 ..) (Tactic.rf_get_x21 ..)
    ((Tactic.rf_get_x23 ..).trans h23.symm),
    hHi, hO, by rw [Tactic.rf_get_x19]; exact hw, Tactic.rf_get_x18 .., Tactic.rf_get_x9 .., Tactic.rf_get_x13 ..⟩

/-! ## A8d -/

/-- **A8d** (labels 1494 to 1555): R19's cleanup from each of A8's `Err` entries to `D0`. -/
theorem a8d_proof (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (kD0 : ∀ r M, D0At X r M → AtV p i Q ret top rest 3112 r M) :
    (∀ r M, E1494 X r M → AtV p i Q ret top rest 2988 r M) ∧
      (∀ r M, E1498 X r M → AtV p i Q ret top rest 2996 r M) ∧
      (∀ r M, E1503 X r M → AtV p i Q ret top rest 3006 r M) ∧
      (∀ r M, E1508 X r M → AtV p i Q ret top rest 3016 r M) := by
  have kH := a8d_h X Q ret top rest hH kD0
  have kO := a8d_o X Q ret top rest hH kH
  exact ⟨a8d_e1494 X Q ret top rest hH kH, a8d_e1498 X Q ret top rest hH kO, a8d_e1503 X Q ret top rest hH kO,
    a8d_w X Q ret top rest hH (a8d_q X Q ret top rest hH kO)⟩

end Rv64mc.ProofF.Whir.StackedOpening

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a8d_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.StackedOpening.a8d_proof
