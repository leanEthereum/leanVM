/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.PA12

  **Part A12 of `verify_stacked_opening`** (labels 976 to 1071, 1305 to 1308): from C9 to C10. `lambda^2` is
  computed (`a12_s1`), its products with `batched` stored and `glued`'s capacity loaded (`a12_s2`), `glued` grown
  where full (`a12_s3`, `lvG_grow`), and the queries' claim pushed, the queries' and weights' vectors moving into it
  (`a12_s4`, `c10_of` by `lv_push`). Between the steps `GQ` keeps the frame and the blocks the glue reads
  (`gq_keep`).

  ## Main results

  * `gq_keep`: `GQ` kept by a step that keeps its slots and blocks.
  * `c10_of`: C10 from the push's stores.
  * `a12_proof`: `A12Goal`.
-/

import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA11
import Rv64mcFaithful.ProofF.Field.Powers.Cut

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open LeanVM.Protocol.Verifier (FoldRound)
open Rv64mc.Spec.Field
open Rv64mc.ProofF.Alloc.Hyps (GrowSpecT oldBlocks growLive hdrCap hdrPtr HdrOk Copied)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

/-! ## `lambda^2` (labels 976 to 1027) -/

/-- **After `lambda^2`** (label 1028): from C9 at `r0`, `M0`, the stack below `sp` written; `lambda^2` in `x22`,
`x21`, `batched` in `x8`, `x27`, `x18`, `x23`, `x25`, `x26` as at C9. -/
def N1028 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (b : E) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ r0 M0, C9At X cfg sc ℓ s c al rs sub R b t' r0 M0 ∧
    FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat) M0 M ∧ M.code = M0.code ∧
    (∀ o, o + 8 ≤ 0x380 → M.getMem (X.at_ o) = M0.getMem (X.at_ o)) ∧
    r .x2 = X.sp ∧ EReg r .x22 .x21 (R.lambda * R.lambda) ∧ EReg r .x8 .x27 b ∧ r .x18 = r0 .x18 ∧
    r .x23 = r0 .x23 ∧ r .x25 = r0 .x25 ∧ r .x26 = r0 .x26

set_option rv_sym.heap true in
/-- **`lambda^2`** (labels 976 to 1027): to `N1028`. -/
theorem a12_s1 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub R b (hH : Hyp env p i L n need X Q ret top)
    (t' : Model.TState) (k : ∀ r M, N1028 X cfg sc ℓ s c al rs sub R b t' r M → AtV p i Q ret top rest 2056 r M)
    (r : Reg → Word) (M : MachineState) (hC : C9At X cfg sc ℓ s c al rs sub R b t' r M) :
    AtV p i Q ret top rest 1952 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hC' := hC
  obtain ⟨⟨bRd, bSub, bH, bHi, bQ, bW, hLv, -⟩, -, ⟨h19, h21⟩, -, ⟨b8, b27⟩, -, -, -, -, h9, -⟩ := hC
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
  have hR := And.intro h2 (And.intro b8 (And.intro b27 (And.intro h19 (And.intro h21 h9))))
  clear hLv hV
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [2056] with [hL] using [F.hCl]
  have hs3 := cw hlo hhi2 hret3_14
  have hs2 := cw hlo hhi2 hret2_14
  have hs1 := cw hlo hhi2 hret1_14
  refine k _ _ ⟨r, M, hC', fun a ha => ?_, ?_, fun o ho => ?_, Tactic.rf_get_x2 .., ⟨?_, ?_⟩,
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x27 ..⟩, Tactic.rf_get_x18 .., Tactic.rf_get_x23 .., Tactic.rf_get_x25 ..,
    Tactic.rf_get_x26 ..⟩
  · have hs : ¬StackW X.env X.sp (fun _ => False) a := fun h => ha (sw_w hlo h)
    simp only [hret3_14 a hs, hret2_14 a hs, hret1_14 a hs]
  · simp only [hret3_18, hret2_18, hret1_18]
  · simp only [Ctx.at_]
    simp only [hs3 o ho, hs2 o ho, hs1 o ho]
  all_goals
    simp only [Tactic.rf_get_x22, Tactic.rf_get_x21]
    rw [show Model.limbs (R.lambda * R.lambda) = Model.eMul (Model.limbs R.lambda) (Model.limbs R.lambda) by
      simp only [← Model.eMul_eq], eMul_eq_halves]
    field_norm
    generalize Model.clmul (Model.limbs R.lambda).1 _ = P0
    generalize Model.clmul (Model.limbs R.lambda).2 _ = P1
    generalize Model.clmul ((Model.limbs R.lambda).1 ^^^ (Model.limbs R.lambda).2) _ = PM
    ac_rfl


/-! ## `lambda^2 batched`'s products (labels 1028 to 1046) -/

/-- **After `lambda^2 batched`'s products** (label 1047): from C9 at `r0`, `M0`, the stack below `sp` written but
the frame's slots other than `0x1a8`, `0x1b0`; `lambda^2` in `x22`, `x21`, `Lam2BAt`, `glued`'s capacity in `x10`,
`x18`, `x23`, `x25`, `x26` as at C9. -/
def N1047 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (b : E) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ r0 M0, C9At X cfg sc ℓ s c al rs sub R b t' r0 M0 ∧
    FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat) M0 M ∧ M.code = M0.code ∧
    (∀ o, o + 8 ≤ 0x380 → o ≠ 0x1a8 → o ≠ 0x1b0 → M.getMem (X.at_ o) = M0.getMem (X.at_ o)) ∧
    r .x2 = X.sp ∧ EReg r .x22 .x21 (R.lambda * R.lambda) ∧ Lam2BAt X r M R b ∧ r .x18 = r0 .x18 ∧
    r .x23 = r0 .x23 ∧ r .x25 = r0 .x25 ∧ r .x26 = r0 .x26 ∧ r .x10 = M.getMem (X.at_ 0x278)

set_option rv_sym.heap true in
/-- **`lambda^2 batched`'s products** (labels 1028 to 1046): from `N1028` to `N1047`. -/
theorem a12_s2 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub R b (hH : Hyp env p i L n need X Q ret top)
    (t' : Model.TState) (k : ∀ r M, N1047 X cfg sc ℓ s c al rs sub R b t' r M → AtV p i Q ret top rest 2094 r M)
    (r : Reg → Word) (M : MachineState) (hC : N1028 X cfg sc ℓ s c al rs sub R b t' r M) :
    AtV p i Q ret top rest 2056 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨r0, M0, hC9, hfw, hcd, hsl, h2, ⟨h22, h21⟩, ⟨b8, b27⟩, h18, h23, h25, h26⟩ := hC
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
  have hLv0 := hC9.1.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hV0 := hLv0.2.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hcode : M.code = X.m.code := hcd.trans hV0.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := X.env.static_frameW hV0.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hfw fun a ha =>
    .inr (by have := X.env.layout; omega)
  have hWM : WindowsH X.env top M := hW.after hcode
  have hR := And.intro h2 (And.intro h22 (And.intro h21 (And.intro b8 (And.intro b27 (And.intro h18
    (And.intro h23 (And.intro h25 h26)))))))
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [2094] with [hL] using [F.hCl]
  have hs3 := cw hlo hhi2 hret3_14
  have hs2 := cw hlo hhi2 hret2_14
  have hs1 := cw hlo hhi2 hret1_14
  refine k _ _ ⟨r0, M0, hC9, fun a ha => ?_, ?_, fun o ho h1 h2 => ?_, Tactic.rf_get_x2 ..,
    ⟨Tactic.rf_get_x22 .., Tactic.rf_get_x21 ..⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, Tactic.rf_get_x18 ..,
    Tactic.rf_get_x23 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 .., Tactic.rf_get_x10 ..⟩
  · have hs : ¬StackW X.env X.sp (fun _ => False) a := fun h => ha (sw_w hlo h)
    simp (disch := omega) only [hret3_14 a hs, hret2_14 a hs, hret1_14 a hs, sm_w hlo hhi2 ha]
    exact hfw a ha
  · simp only [hret3_18, hret2_18, hret1_18, MachineState.code_setMem, hcd]
  · rw [← hsl o ho]
    simp only [Ctx.at_]
    simp (disch := omega) only [hs3, hs2, hs1, sm_off]
  all_goals simp only [Ctx.at_, Pl.get, Tactic.rf_get_x8, Tactic.rf_get_x20, Tactic.rf_get_x24,
    Tactic.rf_get_x27]
  all_goals try simp (disch := omega) only [hs3, hs2, MachineState.getMem_setMem_eq, sm_off]
  all_goals simp only [lo128, hi128, BitVec.xor_comm (Model.limbs b).2,
    BitVec.xor_comm (Model.limbs (R.lambda * R.lambda)).2]


/-! ## Room for the queries' claim (labels 1047, 1305 to 1308) -/

theorem a12_qwLen (R : Reads) : R.qw.length = R.queries.length := by
  simp only [Reads.qw, List.length_map, Field.Powers.powersM_eq_pst, Field.Powers.pst_len]

/-- **`Gl`'s frame but `Lv`**: `rounds`, the subspace, the halves, `high`, the queries and their weights owning
`bRd` to `bW`; `Cf1`, the claim, `next_root`'s words, `RpAt`, `JAt`, `LvlAt`, `80 gn` in `0x1a0`, the OOD value and
`lambda`. -/
def GQ (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) (c : E) (al : List E) (rs : List FoldRound)
    (sub : Model.SubspaceRust) (R : Reads) (gn : Nat) (bRd bSub bH bHi bQ bW : List Hole) (M : MachineState) :
    Prop :=
  RdAt X M (foldOf cfg ℓ) rs bRd ∧ SubspaceAtH M (X.at_ 0x220) sub bSub ∧
    (∃ hv, hv.length = 2 ∧ SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x128 0x0 none hv bH) ∧
    (∃ hi, SlotsVecH GenF.Layouts.E.byteSize EEl X M 0xa8 0x158 (some 0x150) hi bHi) ∧
    SlotsVecH 8 WEl X M 0x38 0x148 (some 0x140) R.queries bQ ∧ EVecAtH M (X.at_ 0x2e8) (R.qw.map Model.limbs) bW ∧
    Cf1 X M cfg (ℓ + 1) ∧ ESl X M 0x1d0 0x1c8 c ∧ RootWordsAt X M R.nextRoot ∧ RpAt X M ∧ JAt X M ∧
    LvlAt X M al none (X.logN - al.length) ∧
    M.getMem (X.at_ 0x1a0) = BitVec.ofNat 64 (GenF.Layouts.GluedClaim.byteSize * gn) ∧
    ESl X M 0x8 0x28 R.oodValue ∧ ESl X M 0x10 0x18 R.lambda

/-- The frame slots `GQ` reads. -/
def gqSlots : List Nat :=
  [0x290, 0x298, 0x2a0, 0x220, 0x228, 0x230, 0x238, 0x240, 0x248, 0x128, 0x0, 0xa8, 0x158, 0x150, 0x38, 0x148,
    0x140, 0x2e8, 0x2f0, 0x2f8, 0x78, 0x80, 0xc0, 0x1d0, 0x1c8, 0x48, 0x50, 0x58, 0x30, 0x178, 0x130, 0x138, 0x40,
    0x170, 0x160, 0x1a0, 0x8, 0x28, 0x10, 0x18]

/-- **`GQ` kept** by a memory that keeps `gqSlots` and the blocks. -/
theorem gq_keep {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {c : E} {al : List E} {rs : List FoldRound}
    {sub : Model.SubspaceRust} {R : Reads} {gn : Nat} {bRd bSub bH bHi bQ bW : List Hole} {M M' : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (ha : (X.regs .x2).toNat % 8 = 0) (h : GQ X cfg ℓ c al rs sub R gn bRd bSub bH bHi bQ bW M)
    (sl : ∀ o ∈ gqSlots, M'.getMem (X.at_ o) = M.getMem (X.at_ o))
    (hb : ∀ b ∈ bRd ++ bSub ++ bH ++ bHi ++ bQ ++ bW, Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) :
    GQ X cfg ℓ c al rs sub R gn bRd bSub bH bHi bQ bW M' := by
  obtain ⟨hRd, ⟨b1, b2, hr1, hr2, rfl⟩, ⟨hv, hvl, hH⟩, ⟨hi, hHi⟩, hQ, hW, ⟨f1, f2, f3⟩, ⟨c1, c2⟩,
    ⟨hrl, w1, w2, w3, w4⟩, hRp, ⟨j1, j2, j3⟩, ⟨v1, -, v3, v4⟩, h1a, ⟨o1, o2⟩, ⟨l1, l2⟩⟩ := h
  have ag : ∀ b, b ∈ bRd ++ (b1 ++ b2) ++ bH ++ bHi ++ bQ ++ bW → Agree M M' (b.addr / 8 * 8) (b.addr + b.size) :=
    hb
  have hd : ∀ o k, o + k ∈ gqSlots →
      M'.getMem (X.at_ o + BitVec.ofNat 64 k) = M.getMem (X.at_ o + BitVec.ofNat 64 k) :=
    fun o k h => by rw [X.at_add]; exact sl _ h
  refine ⟨RdAt.agree hRd (sl _ (by decide)) (sl _ (by decide)) (sl _ (by decide)) fun b hb => ag b (by simp [hb]),
    ⟨b1, b2, ?_, ?_, rfl⟩, ⟨hv, hvl, SlotsVecH.agree hH (by decide) (sl _ (by decide)) (sl _ (by decide))
      (fun o h => by cases h) (fun b hb => ag b (by simp [hb])) eel_keep⟩,
    ⟨hi, SlotsVecH.agree hHi (by decide) (sl _ (by decide)) (sl _ (by decide))
      (fun o h => by cases h; exact sl _ (by decide)) (fun b hb => ag b (by simp [hb])) eel_keep⟩,
    SlotsVecH.agree hQ (by decide) (sl _ (by decide)) (sl _ (by decide))
      (fun o h => by cases h; exact sl _ (by decide)) (fun b hb => ag b (by simp [hb]))
      (fun p x h1 h2 he => (h2 p (by omega) (by omega)).trans he),
    EVecAtH.agree hW (hd _ _ (by decide)) (hd _ _ (by decide)) (hd _ _ (by decide)) (fun b hb => ag b (by simp [hb])),
    ⟨(sl _ (by decide)).trans f1, (sl _ (by decide)).trans f2, (sl _ (by decide)).trans f3⟩,
    ⟨(sl _ (by decide)).trans c1, (sl _ (by decide)).trans c2⟩, ⟨hrl, ?_, ?_, ?_, ?_⟩, ?_,
    ⟨by rw [sl _ (by decide), sl _ (by decide)]; exact j1, by rw [sl _ (by decide), sl _ (by decide)]; exact j2,
      by rw [sl _ (by decide), sl _ (by decide)]; exact j3⟩,
    ⟨(sl _ (by decide)).trans v1, trivial, (sl _ (by decide)).trans v3, (sl _ (by decide)).trans v4⟩,
    (sl _ (by decide)).trans h1a, ⟨(sl _ (by decide)).trans o1, (sl _ (by decide)).trans o2⟩,
    ⟨(sl _ (by decide)).trans l1, (sl _ (by decide)).trans l2⟩⟩
  · refine kvec_agree hr1 ?_ ?_ ?_ fun b hb => ag b (by simp only [List.mem_append, hb, true_or, or_true]) <;>
      simp only [GenF.Layouts.Subspace.roots, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len,
        Ctx.at_add] <;> exact sl _ (by simp [gqSlots])
  · refine kvec_agree hr2 ?_ ?_ ?_ fun b hb => ag b (by simp only [List.mem_append, hb, true_or, or_true]) <;>
      simp only [GenF.Layouts.Subspace.inverses, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len,
        Ctx.at_add] <;> exact sl _ (by simp [gqSlots])
  · exact bytes_slot hlo hhi ha (by decide) (by decide) (by simp) w1 (sl _ (by decide))
  · exact bytes_slot hlo hhi ha (by decide) (by decide) (by simp) w2 (sl _ (by decide))
  · exact bytes_slot hlo hhi ha (by decide) (by decide) (by simp) w3 (sl _ (by decide))
  · exact bytes_slot hlo hhi ha (by decide) (by decide) (by simp [hrl]) w4 (sl _ (by decide))
  · unfold RpAt at hRp ⊢; rw [sl _ (by decide), sl _ (by decide), hRp]

/-- `Lam2BAt` kept by a step that keeps its two slots and four registers. -/
theorem lam2b_keep {X : Ctx} {r r' : Reg → Word} {M M' : MachineState} {R : Reads} {b : E}
    (h : Lam2BAt X r M R b) (h20 : r' .x20 = r .x20) (h24 : r' .x24 = r .x24) (h8 : r' .x8 = r .x8)
    (h27 : r' .x27 = r .x27) (s1 : M'.getMem (X.at_ 0x1a8) = M.getMem (X.at_ 0x1a8))
    (s2 : M'.getMem (X.at_ 0x1b0) = M.getMem (X.at_ 0x1b0)) : Lam2BAt X r' M' R b := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := h
  simp only [Pl.get] at a1 a2 b1 b2 c1 c2 ⊢
  exact ⟨⟨s1.trans a1, s2.trans a2⟩, ⟨h20.trans b1, h24.trans b2⟩, ⟨h8.trans c1, h27.trans c2⟩⟩

/-- **The level's pure facts** the queries' push reads: not the last level, `|al|`, `|s.glued|`, `|queries|`. -/
def P12 (cfg : Model.WhirConfigRust) (ℓ : Nat) (s : Model.WhirLocals) (al : List E) (R : Reads) : Prop :=
  ℓ ≠ cfg.folds.length - 1 ∧ al.length = aBefore cfg ℓ + foldOf cfg ℓ ∧ s.glued.length = 2 * ℓ ∧
    R.queries.length = cfg.queries.getD ℓ 0

/-- **`N1047` at its own memory**: the level's `Lv` with the OOD claim pushed, owning the queries' and weights'
blocks first; `GQ`, `P12`, the registers. -/
theorem n1047_full {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {R : Reads} {b : E} {t' : Model.TState}
    {r : Reg → Word} {M : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (ha : (X.regs .x2).toNat % 8 = 0)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (h : N1047 X cfg sc ℓ s c al rs sub R b t' r M) :
    (∃ bRd bSub bH bHi bQ bW, Lv X cfg sc ℓ al (s.glued ++ [⟨R.lambda, al.length, .ood R.oodPoint⟩])
        s.currentRoot ((bQ ++ bW) ++ (bRd ++ bSub ++ bH ++ bHi)) (prefixP X.logN cfg X.cs ℓ + levelP X.logN cfg X.cs ℓ)
        t' r M ∧
      GQ X cfg ℓ c al rs sub R s.glued.length bRd bSub bH bHi bQ bW M) ∧
    P12 cfg ℓ s al R ∧ EReg r .x22 .x21 (R.lambda * R.lambda) ∧ Lam2BAt X r M R b ∧ LamOodAt X r M R ∧
    r .x23 = BitVec.ofNat 64 s.glued.length ∧ r .x25 = BitVec.ofNat 64 al.length ∧
    r .x26 = BitVec.ofNat 64 (s.glued.length + 1) ∧ r .x10 = M.getMem (X.at_ 0x278) := by
  obtain ⟨r0, M0, ⟨⟨bRd, bSub, bH, bHi, bQ, bW, hLv, hRd, hSub, hH, hHi, hQW, hCf, hc, hRW, hRp, hJ, hLvl, h1a0,
    hal, hgl, hq, ho, hl⟩, hne, -, -, -, h23, h26, h25, -, -, hK, -, -⟩, hfw, hcd, hsl, h2, h22, hL2, h18, h23',
    h25', h26', h10⟩ := h
  obtain ⟨hQ, hW⟩ : SlotsVecH 8 WEl X M0 0x38 0x148 (some 0x140) R.queries bQ ∧
      EVecAtH M0 (X.at_ 0x2e8) (R.qw.map Model.limbs) bW := by
    rcases hQW with h | h
    · cases h
    · exact h
  have hgs : ∀ o ∈ gqSlots ++ lvSlots ++ [0x1c0, 0x1e8, 0x1e0, 0x1d8, 0x1b8],
      o + 8 ≤ 0x380 ∧ o ≠ 0x1a8 ∧ o ≠ 0x1b0 := by decide
  have hk : ∀ o ∈ gqSlots ++ lvSlots ++ [0x1c0, 0x1e8, 0x1e0, 0x1d8, 0x1b8], M.getMem (X.at_ o) = M0.getMem (X.at_ o) :=
    fun o ho => hsl o (hgs o ho).1 (hgs o ho).2.1 (hgs o ho).2.2
  obtain ⟨h1, h2', bV, bS, bR, bF, bA, bG, hV, hLc, hHp, hTr⟩ := hLv
  obtain ⟨hN, hT, hag⟩ := lvN_stores (r' := r) hlo hae hP ⟨h1, h2', bV, bS, bR, bF, bA, bG, hV, hLc, hHp⟩ hTr hfw
    (fun o ho => hk o (by simp [ho])) h2 hcd
  refine ⟨⟨bRd, bSub, bH, bHi, bQ, bW, lv_perm (lv_of hN hT) (by simp only [↓reduceIte]; exact List.perm_append_comm),
    gq_keep hlo hhi ha ⟨hRd, hSub, hH, hHi, hQ, hW, hCf, hc, hRW, hRp, hJ, hLvl, h1a0, ho, hl⟩
      (fun o ho => hk o (by simp [ho])) fun c hc => hag c ?_⟩, ⟨hne, hal, hgl, hq⟩, h22, hL2,
    lamOod_keep hK h18 fun o ho => hk o (by simp [ho]), h23'.trans h23, h25'.trans h25,
    h26'.trans h26, h10⟩
  simp only [List.mem_append, ↓reduceIte] at hc ⊢
  rcases hc with (((((h | h) | h) | h) | h) | h) <;> simp only [h, true_or, or_true]

/-- **Room for the queries' claim** (label 1048): the level's `LvG` with the OOD claim pushed, owning the queries'
and weights' blocks first; `GQ`, `P12`, the registers. -/
def N1048 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (b : E) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  (∃ bRd bSub bH bHi bQ bW, LvG X cfg sc ℓ al (s.glued ++ [⟨R.lambda, al.length, .ood R.oodPoint⟩])
      s.currentRoot ((bQ ++ bW) ++ (bRd ++ bSub ++ bH ++ bHi)) (prefixP X.logN cfg X.cs ℓ + levelP X.logN cfg X.cs ℓ)
      t' r M ∧
    GQ X cfg ℓ c al rs sub R s.glued.length bRd bSub bH bHi bQ bW M) ∧
    P12 cfg ℓ s al R ∧ EReg r .x22 .x21 (R.lambda * R.lambda) ∧ Lam2BAt X r M R b ∧ LamOodAt X r M R ∧
    r .x23 = BitVec.ofNat 64 s.glued.length ∧ r .x25 = BitVec.ofNat 64 al.length ∧
    r .x26 = BitVec.ofNat 64 (s.glued.length + 1)

/-- **`glued`'s grow out of room: no room for `vsoP`**, with the OOD claim pushed. -/
theorem a12_room {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {al : List E} {gl : List Model.GluedClaimRust}
    (hOk : LvOk X cfg ℓ) (hal : al.length = aBefore cfg ℓ + foldOf cfg ℓ) (hne : ℓ ≠ cfg.folds.length - 1)
    (hgl : gl.length = 2 * ℓ + 1) (hfull : gl.length = collectCap gl.length)
    (h : ¬ Room X.env.alloc (X.τ + (prefixP X.logN cfg X.cs ℓ + levelP X.logN cfg X.cs ℓ +
      grownP al.length gl.length)) (alignSize (80 * collectCap (gl.length + 1)))) :
    ¬ Room X.env.alloc X.τ (vsoP X.logN X.rate X.cs) := by
  have hl := hOk.2.2.2
  have hfs := foldsSum_le hOk
  have hna := a11_na hOk hal
  have hb := a11_le hOk hna (ng := gl.length + 1) (by omega)
  have hp := growGluedP_grow hfull (by omega)
  simp only [GenF.Layouts.GluedClaim.byteSize] at hp
  unfold grownP at hb h
  rw [hp] at hb
  unfold Room at h ⊢
  omega

set_option maxHeartbeats 520000 in -- one executor run: the test, `glued`'s grow and the two hand-overs
set_option rv_sym.heap true in
/-- **Room for the queries' claim** (labels 1047, 1305 to 1308): from `N1047` to `N1048`. -/
theorem a12_s3 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub R b (hH : Hyp env p i L n need X Q ret top)
    (t' : Model.TState) (k : ∀ r M, N1048 X cfg sc ℓ s c al rs sub R b t' r M → AtV p i Q ret top rest 2096 r M)
    (r : Reg → Word) (M : MachineState) (hC : N1047 X cfg sc ℓ s c al rs sub R b t' r M) :
    AtV p i Q ret top rest 2094 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have ha8 : (X.regs .x2).toNat % 8 = 0 := by have := F.al; rw [hx2]; omega
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨⟨bRd, bSub, bH, bHi, bQ, bW, hLv, hGQ⟩, hP12, ⟨h22, h21⟩, hL2, hK, h23, h25, h26, h10⟩ :=
    n1047_full hlo hhi2 ha8 F.hae hP hC
  obtain ⟨hne, hal, hgl, hP12q⟩ := hP12
  generalize hgd : s.glued ++ [(⟨R.lambda, al.length, .ood R.oodPoint⟩ : Model.GluedClaimRust)] = gl at hLv
  have hgll : gl.length = s.glued.length + 1 := by rw [← hgd]; simp
  have hLv0 := hLv
  obtain ⟨hOk, hGF, bV, bS, bR, bF, bA, bG, hVF, ⟨l1, hlA, hlAc, hVG, hGc, hlD⟩, ⟨g, lv, hA, hperm, hfr, hhi⟩, hTr⟩ :=
    hLv
  have hFr := hVF.1
  have hp := F.hp
  have hL := F.hL
  have h2 : r .x2 = X.sp := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWM : WindowsH X.env top M := hW.after hcode
  have hfs := foldsSum_le hOk
  have hsm : gl.length < 2 ^ 62 := by have := hOk.2.2.2; omega
  have hcl := cap_le (n := gl.length) (by omega)
  obtain ⟨buf, ebs, hbG, hold, harr, hov, hbuf⟩ := glued_hdr hVG hGc hsm
  have hlw : M.getMem (X.at_ 0x278 + BitVec.ofNat 64 GenF.Layouts.Vec.len) = BitVec.ofNat 64 gl.length :=
    hVG.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  subst hbG
  simp only [Nat.add_zero] at hhi hlAc
  have hAS := Auto.AllocAtS.intro hA
  have hg := F.hGG.siteHdr F.hae (g := g) (lv := lv) hhi (a := X.sp + 632#64) (cap := collectCap gl.length)
    (ptr := (M.getMem (X.at_ 0x278 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)).toNat) (s := 80)
    (n := collectCap (gl.length + 1)) hold
  have hsp' : X.sp.toNat = (X.regs .x2).toNat - 0x380 := by rw [hx2]; exact hsp
  have hGc' : M.getMem (X.at_ 0x278) = BitVec.ofNat 64 (collectCap gl.length) := by
    simpa only [GenF.Layouts.Vec.cap, BitVec.add_zero] using hGc
  have e632 : (X.sp + 632#64).toNat = X.sp.toNat + 632 := toNat_add_ofNat (by omega)
  have h10' : r .x10 = BitVec.ofNat 64 (collectCap gl.length) := by
    rw [h10, hGc']
  have h26' : r .x26 = BitVec.ofNat 64 gl.length := by rw [h26, hgll]
  have hhc : ∀ r : Reg → Word, r .x10 = X.sp + 632#64 → hdrCap r M = collectCap gl.length := fun r h => by
    unfold hdrCap
    rw [h, memNat_word rfl]
    change (M.getMem (X.at_ 0x278)).toNat = _
    rw [hGc', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hhp : ∀ r : Reg → Word, r .x10 = X.sp + 632#64 →
      hdrPtr r M = (M.getMem (X.at_ 0x278 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)).toNat := fun r h => by
    unfold hdrPtr
    have e : (X.at_ 0x278 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr).toNat = (X.sp + 632#64).toNat + 8 := by
      rw [X.at_add, Ctx.at_toNat hlo hhi2 (by simp only [GenF.Layouts.Vec.ptr]; omega), e632]
      simp only [GenF.Layouts.Vec.ptr]
      omega
    rw [h, memNat_word e]
  have hfit : ∀ e : BitVec.ofNat 64 gl.length = BitVec.ofNat 64 (collectCap gl.length),
      gl.length = collectCap gl.length := fun e => by
    have := congrArg BitVec.toNat e
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  have hR := And.intro h2 (And.intro h22 (And.intro h21 (And.intro h23 (And.intro h25 (And.intro h10' h26')))))
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [2096] with [hL] using [hg]
  · refine ⟨rfl, hhc _ rfl, hhp _ rfl, rfl, ?_⟩
    rw [hhc _ rfl]
    exact (caps_grow (hfit hc) hsm).1.symm
  · exact Or.inl ⟨by rw [e632]; omega, by rw [e632]; omega⟩
  · exact fun b hb => hperm.mem_iff.2 (by simp [hb])
  · rintro fr st r' m' ⟨h10, hnr⟩ hacc
    exact hS fr st r' m' ⟨h10, .inl (a12_room hOk hal hne (by omega) (hfit hc) hnr)⟩ hacc
  · obtain ⟨q, g', hN, hc1, hq1, hcp⟩ := hret1_16
    have hG' := fun (r' : Reg → Word) (h2' : r' .x2 = X.sp) => lvG_grow (r' := r') hlo hhi2 F.hae hP hOk hGF hVF l1
      hlA hlAc hlD hlw harr hov hold hA hperm hfr hTr (hfit hc) hsm hN hc1 hq1 hcp hret1_14 rfl hret1_17 h2'
    have hG := hG' r h2
    have hgs : ∀ o ∈ gqSlots ++ [0x1c0, 0x1e8, 0x1e0, 0x1d8, 0x1b8, 0x1a8, 0x1b0],
        o + 8 ≤ 0x380 ∧ o ≠ 0x278 ∧ o ≠ 0x280 := by
      decide
    have hk' : ∀ o ∈ gqSlots ++ [0x1c0, 0x1e8, 0x1e0, 0x1d8, 0x1b8, 0x1a8, 0x1b0],
        m1.getMem (X.at_ o) = M.getMem (X.at_ o) :=
      fun o ho => hG.2.2 o (hgs o ho).1 (hgs o ho).2.1 (hgs o ho).2.2
    subst hgd
    refine k _ _ ⟨⟨bRd, bSub, bH, bHi, bQ, bW, (hG' _ (Tactic.rf_get_x2 ..)).1, gq_keep hlo hhi2 ha8 hGQ
      (fun o ho => hk' o (by simp [ho])) fun c hc => hG.2.1 c ?_⟩, ⟨hne, hal, hgl, hP12q⟩,
      ⟨Tactic.rf_get_x22 .., Tactic.rf_get_x21 ..⟩,
      lam2b_keep hL2 (Tactic.rf_get_x20 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x27 ..)
        (hk' _ (by decide)) (hk' _ (by decide)),
      lamOod_keep hK (Tactic.rf_get_x18 ..) fun o ho => hk' o (by simp at ho ⊢; omega),
      Tactic.rf_get_x23 .., Tactic.rf_get_x25 .., (Tactic.rf_get_x26 ..).trans (by rw [hgll])⟩
    simp only [List.mem_append] at hc ⊢
    rcases hc with (((((h | h) | h) | h) | h) | h) <;> simp only [h, true_or, or_true]
  · have hn : gl.length ≠ collectCap gl.length := fun e => hc (by rw [← e])
    subst hgd
    exact k _ _ ⟨⟨bRd, bSub, bH, bHi, bQ, bW, lvG_fit (lv_regs hLv0 (Tactic.rf_get_x2 ..)) hn hsm, hGQ⟩,
      ⟨hne, hal, hgl, hP12q⟩, ⟨Tactic.rf_get_x22 .., Tactic.rf_get_x21 ..⟩,
      lam2b_keep hL2 (Tactic.rf_get_x20 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x27 ..) rfl
        rfl, lamOod_keep hK (Tactic.rf_get_x18 ..) fun _ _ => rfl, Tactic.rf_get_x23 .., Tactic.rf_get_x25 ..,
      (Tactic.rf_get_x26 ..).trans (by rw [hgll])⟩

/-! ## The queries' claim's push (labels 1048 to 1071) -/

theorem a12_off {P : Word} (h : P.toNat + 80 ≤ 0x78000000) (o : Nat) (ho : o ≤ 80) :
    (P + BitVec.ofNat 64 o).toNat = P.toNat + o :=
  toNat_add_ofNat (by omega)

/-- **A `Vec<u64>` from its slots**, its header copied to `q`, its blocks kept. -/
theorem slots_u64 {X : Ctx} {M M' : MachineState} {lc lp ll : Nat} {xs : List Word} {bs : List Hole} {q : Word}
    (h : SlotsVecH 8 WEl X M lc lp (some ll) xs bs)
    (h0 : M'.getMem q = M.getMem (X.at_ lc)) (h8 : M'.getMem (q + 8#64) = M.getMem (X.at_ lp))
    (h16 : M'.getMem (q + 16#64) = M.getMem (X.at_ ll))
    (hb : ∀ b ∈ bs, ∀ y : Word, b.addr ≤ y.toNat → y.toNat < b.stop → M'.getMem y = M.getMem y) :
    U64VecAtH M' q xs bs := by
  obtain ⟨cap, hc, hl, hle, hcl, hov, hbuf, hel⟩ := h
  simp only [Option.elim] at hl
  refine ⟨cap, M.getMem (X.at_ lp), bs, List.replicate xs.length [], ?_, ?_, ?_, hle, hcl,
    by simp only [GenF.Layouts.K.byteSize]; omega, by simpa only [GenF.Layouts.K.byteSize] using hbuf, by simp,
    fun k hk hk' => ⟨?_, by simp⟩, by simp⟩
  · simpa only [GenF.Layouts.Vec.cap, BitVec.add_zero] using h0.trans hc
  · simpa only [GenF.Layouts.Vec.ptr] using h8
  · simpa only [GenF.Layouts.Vec.len] using h16.trans hl
  · have hx : (M.getMem (X.at_ lp) + BitVec.ofNat 64 (8 * k)).toNat = (M.getMem (X.at_ lp)).toNat + 8 * k :=
      toNat_add_lt (by omega)
    simp only [GenF.Layouts.K.byteSize]
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · omega
    · have hal := le_alignSize (8 * cap)
      exact (hb b (by simp) _ (by rw [hx, hba]; omega) (by simp only [Hole.stop]; rw [hx, hba, hbs]; omega)).trans
        (hel k hk)

/-- **C10 from `N1048` and the push's stores** (labels 1048 to 1071): the queries' claim's ten words at `P`, the end
of `glued`'s buffer, `|s.glued| + 2` in `glued`'s length. -/
theorem c10_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {R : Reads} {b : E} {t' : Model.TState}
    {r0 r : Reg → Word} {M : MachineState} {P : Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (ha : (X.regs .x2).toNat % 8 = 0) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hb0 : 268435456 ≤ X.env.alloc.bottom) (hT0 : X.env.alloc.top ≤ 2013265920)
    (hS0 : 2684354560 ≤ X.env.stackLimit.toNat) (hN : N1048 X cfg sc ℓ s c al rs sub R b t' r0 M)
    (hRest : Rest X (levelRest X cfg sc (ℓ + 1) ⟨claim' c R b, al, glued' s al (X.logN - al.length) R, R.nextRoot⟩) t')
    (hPRest : PRest X (levelFail X cfg sc (ℓ + 1) ⟨claim' c R b, al, glued' s al (X.logN - al.length) R,
      R.nextRoot⟩) t')
    (hPe : P = M.getMem (X.sp + 640#64) +
      (BitVec.ofNat 64 (s.glued.length + 1) <<< 6 + BitVec.ofNat 64 (s.glued.length + 1) <<< 4))
    (h2 : r .x2 = X.sp) (h22 : r .x22 = (Model.limbs (R.lambda * R.lambda)).1)
    (h21 : r .x21 = (Model.limbs (R.lambda * R.lambda)).2) (h9 : r .x9 = M.getMem (X.sp + 640#64))
    (h11 : r .x11 = M.getMem (X.sp + 352#64)) (h13 : r .x13 = M.getMem (X.sp + 760#64))
    (h14 : r .x14 = M.getMem (X.sp + 320#64)) (h19 : r .x19 = BitVec.ofNat 64 s.glued.length + 2#64)
    (h25 : r .x25 = BitVec.ofNat 64 al.length) (h18 : r .x18 = r0 .x18) (h20 : r .x20 = r0 .x20)
    (h24 : r .x24 = r0 .x24) (h8 : r .x8 = r0 .x8) (h27 : r .x27 = r0 .x27) :
    C10At X cfg sc ℓ s c al rs sub R b t' r
      (((((((((((M.setMem P (M.getMem (X.sp + 56#64))).setMem (P + 8#64) (M.getMem (X.sp + 328#64))).setMem
        (P + 16#64) (M.getMem (X.sp + 320#64))).setMem (P + 24#64) (M.getMem (X.sp + 744#64))).setMem (P + 32#64)
        (M.getMem (X.sp + 752#64))).setMem (P + 40#64) (M.getMem (X.sp + 760#64))).setMem (P + 48#64)
        (M.getMem (X.sp + 352#64))).setMem (P + 56#64) (Model.limbs (R.lambda * R.lambda)).1).setMem (P + 64#64)
        (Model.limbs (R.lambda * R.lambda)).2).setMem (P + 72#64) (BitVec.ofNat 64 al.length)).setMem
        (X.sp + 648#64) (BitVec.ofNat 64 s.glued.length + 2#64)) := by
  obtain ⟨⟨bRd, bSub, bH, bHi, bQ, bW, hLv, hGQ⟩, ⟨hne, hal, hgl, hq⟩, -, hL2, hK, -, -, -⟩ := hN
  have hfs0 := foldsSum_le hLv.1
  have hlt := hLv.1.2.2.2
  have hsm : (s.glued ++ [(⟨R.lambda, al.length, .ood R.oodPoint⟩ : Model.GluedClaimRust)]).length < 2 ^ 62 := by
    simp only [List.length_append, List.length_singleton]; omega
  obtain ⟨hP8, hPlo, hPhi, -, -, -, -, -, -, hPe'⟩ := a11_P hb0 hT0 hLv hsm P
    (by simpa only [List.length_append, List.length_singleton] using hPe)
  have hP1 := a12_off hPhi 8 (by decide)
  have hP2 := a12_off hPhi 16 (by decide)
  have hP3 := a12_off hPhi 24 (by decide)
  have hP4 := a12_off hPhi 32 (by decide)
  have hP5 := a12_off hPhi 40 (by decide)
  have hP6 := a12_off hPhi 48 (by decide)
  have hP7 := a12_off hPhi 56 (by decide)
  have hP8' := a12_off hPhi 64 (by decide)
  have hP9 := a12_off hPhi 72 (by decide)
  have hGQ0 := hGQ
  obtain ⟨-, -, -, -, ⟨capQ, -, hQ140, -⟩, hW0, -, -, -, -, -, ⟨-, -, -, h160⟩, -, -, -⟩ := hGQ0
  simp only [Option.elim] at hQ140
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have eo : ∀ o, o < 0x380 → (X.sp + BitVec.ofNat 64 o).toNat = X.sp.toNat + o := fun o ho =>
    toNat_add_ofNat (by omega)
  have e648 := eo 648 (by decide)
  set M' := ((((((((((M.setMem P (M.getMem (X.sp + 56#64))).setMem (P + 8#64) (M.getMem (X.sp + 328#64))).setMem
    (P + 16#64) (M.getMem (X.sp + 320#64))).setMem (P + 24#64) (M.getMem (X.sp + 744#64))).setMem (P + 32#64)
    (M.getMem (X.sp + 752#64))).setMem (P + 40#64) (M.getMem (X.sp + 760#64))).setMem (P + 48#64)
    (M.getMem (X.sp + 352#64))).setMem (P + 56#64) (Model.limbs (R.lambda * R.lambda)).1).setMem (P + 64#64)
    (Model.limbs (R.lambda * R.lambda)).2).setMem (P + 72#64) (BitVec.ofNat 64 al.length)).setMem
    (X.sp + 648#64) (BitVec.ofNat 64 s.glued.length + 2#64) with hM'
  have hfs : ∀ o, o + 8 ≤ 0x380 → o ≠ 0x288 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := by
    intro o ho h1
    have e := eo o (by omega)
    unfold Ctx.at_
    simp (disch := (apply ne_tn'; omega)) only [hM', MachineState.getMem_setMem_ne]
  have g0 : M'.getMem P = M.getMem (X.sp + 56#64) := by
    simp (disch := (apply ne_tn'; omega)) only [hM', MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  have g8 : M'.getMem (P + 8#64) = M.getMem (X.sp + 328#64) := by
    simp (disch := (apply ne_tn'; omega)) only [hM', MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  have g16 : M'.getMem (P + 16#64) = M.getMem (X.sp + 320#64) := by
    simp (disch := (apply ne_tn'; omega)) only [hM', MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  have g24 : M'.getMem (P + 24#64) = M.getMem (X.sp + 744#64) := by
    simp (disch := (apply ne_tn'; omega)) only [hM', MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  have g32 : M'.getMem (P + 32#64) = M.getMem (X.sp + 752#64) := by
    simp (disch := (apply ne_tn'; omega)) only [hM', MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  have g40 : M'.getMem (P + 40#64) = M.getMem (X.sp + 760#64) := by
    simp (disch := (apply ne_tn'; omega)) only [hM', MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  have g48 : M'.getMem (P + 48#64) = M.getMem (X.sp + 352#64) := by
    simp (disch := (apply ne_tn'; omega)) only [hM', MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  have g56 : M'.getMem (P + 56#64) = (Model.limbs (R.lambda * R.lambda)).1 := by
    simp (disch := (apply ne_tn'; omega)) only [hM', MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  have g64 : M'.getMem (P + 64#64) = (Model.limbs (R.lambda * R.lambda)).2 := by
    simp (disch := (apply ne_tn'; omega)) only [hM', MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  have g72 : M'.getMem (P + 72#64) = BitVec.ofNat 64 al.length := by
    simp (disch := (apply ne_tn'; omega)) only [hM', MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  have hlen : M'.getMem (X.at_ 0x288) = BitVec.ofNat 64
      ((s.glued ++ [(⟨R.lambda, al.length, .ood R.oodPoint⟩ : Model.GluedClaimRust)]).length + 1) := by
    unfold Ctx.at_
    rw [hM', MachineState.getMem_setMem_eq]
    simp only [List.length_append, List.length_singleton, Nat.add_assoc, Nat.reduceAdd]
    exact (BitVec.ofNat_add _ _).symm
  have hk : ∀ y : Word, ¬ (X.env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < (X.regs .x2).toNat) →
      ¬ ((M.getMem (X.at_ 0x280) + BitVec.ofNat 64
          (80 * (s.glued ++ [(⟨R.lambda, al.length, .ood R.oodPoint⟩ : Model.GluedClaimRust)]).length)).toNat ≤
          y.toNat ∧
        y.toNat < (M.getMem (X.at_ 0x280) + BitVec.ofNat 64
          (80 * (s.glued ++ [(⟨R.lambda, al.length, .ood R.oodPoint⟩ : Model.GluedClaimRust)]).length)).toNat + 80) →
      M'.getMem y = M.getMem y := fun y hy1 hy2 => by
    rw [← hPe'] at hy2
    simp (disch := (apply ne_tn'; omega)) only [hM', MachineState.getMem_setMem_ne]
  have hkey : ∀ o ∈ lvSlots, o + 8 ≤ 0x380 := by decide
  have hgs : ∀ o ∈ gqSlots ++ [0x1c0, 0x1e8, 0x1e0, 0x1d8, 0x1b8, 0x1a8, 0x1b0, 0x280], o + 8 ≤ 0x380 ∧ o ≠ 0x288 := by
    decide
  have hfg : ∀ o ∈ gqSlots ++ [0x1c0, 0x1e8, 0x1e0, 0x1d8, 0x1b8, 0x1a8, 0x1b0, 0x280],
      M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => hfs o (hgs o ho).1 (hgs o ho).2
  have hfx : GluedFits X cfg ℓ al ⟨R.lambda * R.lambda, al.length, .queries (X.logN - al.length) R.queries R.qw⟩ := by
    refine ⟨le_refl _, fun ml qs qw h => ?_⟩
    simp only [Model.GluedWeightRust.queries.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    exact ⟨ℓ, by omega, by omega, by simp only [muOf, hal], hq⟩
  have hx : (∀ b ∈ bQ ++ bW, ∀ y : Word, b.addr ≤ y.toNat → y.toNat < b.stop → M'.getMem y = M.getMem y) →
      GluedClaimAtH M' (M.getMem (X.at_ 0x280) + BitVec.ofNat 64
          (80 * (s.glued ++ [(⟨R.lambda, al.length, .ood R.oodPoint⟩ : Model.GluedClaimRust)]).length))
        ⟨R.lambda * R.lambda, al.length, .queries (X.logN - al.length) R.queries R.qw⟩ (bQ ++ bW) := fun hag => by
    rw [← hPe']
    obtain ⟨-, -, -, -, hQ, hW, -⟩ := hGQ
    simp only [GluedClaimAtH, GluedWeightAtH, EAtH, GenF.Layouts.GluedClaim.weight, GenF.Layouts.GluedClaim.scalar,
      GenF.Layouts.GluedClaim.fold_start, GenF.Layouts.GluedWeight.Queries.queries,
      GenF.Layouts.GluedWeight.Queries.query_weights, GenF.Layouts.GluedWeight.Queries.message_log,
      GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero, add_add_ofNat]
    refine ⟨⟨by omega, bQ, bW, rfl, slots_u64 hQ g0 g8 g16 fun b hb => hag b (by simp [hb]),
      EVecAtH.move hW ?_ fun b hb => hag b (by simp [hb]), g48.trans h160⟩, ⟨g56, g64⟩,
      by have := a11_na hLv.1 hal; omega, g72⟩
    intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;>
      simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, add_add_ofNat, BitVec.add_zero,
        X.at_add]
    · exact g24
    · exact g32
    · exact g40
  obtain ⟨hLv', hag⟩ := lv_push (r' := r) hlo hae hP hLv hsm hfx hx hk
    (fun o ho h => hfs o (hkey o ho) h) hlen h2 (by simp only [hM', MachineState.code_setMem])
  have hGQ' := gq_keep hlo hhi ha hGQ (fun o ho => hfg o (by simp [ho]))
    fun c hc => hag c (by
      simp only [List.mem_append] at hc ⊢
      rcases hc with (((((h | h) | h) | h) | h) | h) <;> simp only [h, true_or, or_true])
  obtain ⟨hRd, hSub, hH, hHi, -, -, hCf, hc, hRW, hRp, hJ, hLvl, h1a0, ho, hl⟩ := hGQ'
  have eg : s.glued ++ glued' ⟨0, [], [], []⟩ al (X.logN - al.length) R =
      s.glued ++ [(⟨R.lambda, al.length, .ood R.oodPoint⟩ : Model.GluedClaimRust)] ++
        [⟨R.lambda * R.lambda, al.length, .queries (X.logN - al.length) R.queries R.qw⟩] := by
    simp [glued']
  have hl13 : r .x13 = BitVec.ofNat 64 R.queries.length := by
    have := hW0.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
    simp only [GenF.Layouts.Vec.len, X.at_add, List.length_map, a12_qwLen] at this
    exact h13.trans this
  refine ⟨⟨bRd, bSub, bH, bHi, bQ, bW, ?_, hRd, hSub, hH, hHi, .inl rfl, hCf, hc, hRW, hRp, hJ, hLvl, h1a0, hal, hgl,
    hq, ho, hl⟩, hne, hl13, (h14.trans hQ140).trans hl13.symm, h11.trans h160, h25, ⟨h22, h21⟩,
    h9.trans (hfg 0x280 (by decide)).symm, h19.trans (BitVec.ofNat_add _ _).symm,
    lam2b_keep hL2 h20 h24 h8 h27 (hfg _ (by decide)) (hfg _ (by decide)),
    lamOod_keep hK h18 fun o ho => hfg o (by simp at ho ⊢; omega), hRest, hPRest⟩
  rw [eg]
  exact lv_perm hLv' (by simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]; exact List.Perm.refl _)

set_option rv_sym.heap true in
/-- **The queries' claim pushed** (labels 1048 to 1071): from `N1048` to C10. -/
theorem a12_s4 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub R b (hH : Hyp env p i L n need X Q ret top)
    (t' : Model.TState) (k : ∀ t' r M, C10At X cfg sc ℓ s c al rs sub R b t' r M → AtV p i Q ret top rest 2144 r M)
    (hRest : Rest X (levelRest X cfg sc (ℓ + 1) ⟨claim' c R b, al, glued' s al (X.logN - al.length) R, R.nextRoot⟩) t')
    (hPRest : PRest X (levelFail X cfg sc (ℓ + 1) ⟨claim' c R b, al, glued' s al (X.logN - al.length) R,
      R.nextRoot⟩) t')
    (r : Reg → Word) (M : MachineState) (hC : N1048 X cfg sc ℓ s c al rs sub R b t' r M) :
    AtV p i Q ret top rest 2096 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have ha8 : (X.regs .x2).toNat % 8 = 0 := by have := F.al; rw [hx2]; omega
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hC' := hC
  obtain ⟨⟨bRd, bSub, bH, bHi, bQ, bW, hLv, hGQ⟩, hP12, ⟨h22, h21⟩, hL2, hK, h23, h25, h26⟩ := hC
  have hsm : (s.glued ++ [(⟨R.lambda, al.length, .ood R.oodPoint⟩ : Model.GluedClaimRust)]).length < 2 ^ 62 := by
    have := foldsSum_le hLv.1; have := hLv.1.2.2.2; have := hP12.2.2.1; simp; omega
  obtain ⟨hP8, hPlo, hPhi, -, -, -, -, -, -, hPe⟩ := a11_P hwf.2.2.2.2.1 hwf.2.2.2.2.2.2.1 hLv hsm _ rfl
  simp only [List.length_append, List.length_singleton] at hP8 hPlo hPhi hPe
  have hP1 := a12_off hPhi 8 (by decide)
  have hP2 := a12_off hPhi 16 (by decide)
  have hP3 := a12_off hPhi 24 (by decide)
  have hP4 := a12_off hPhi 32 (by decide)
  have hP5 := a12_off hPhi 40 (by decide)
  have hP6 := a12_off hPhi 48 (by decide)
  have hP7 := a12_off hPhi 56 (by decide)
  have hP8' := a12_off hPhi 64 (by decide)
  have hP9 := a12_off hPhi 72 (by decide)
  have hVF := hLv.2.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hFr := hVF.1
  have hp := F.hp
  have hL := F.hL
  have h2 : r .x2 = X.sp := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWM : WindowsH X.env top M := hW.after hcode
  have hR := And.intro h2 (And.intro h22 (And.intro h21 (And.intro h23 (And.intro h25 h26))))
  have stash := Stash11.mk (And.intro hC' <| And.intro hRest <| And.intro hPRest <| And.intro hP <| And.intro hlo <|
    And.intro hhi2 <| And.intro ha8 <| And.intro hS <| And.intro hE <| And.intro hP12 <| And.intro hK hL2)
  clear hLv hVF hGQ hC' hRest hPRest hP hlo hhi2 ha8 hS hE hP12 hK hL2 hFr hPe hsm
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [2144] with [hL]
  obtain ⟨hC', hRest, hPRest, hP, hlo, hhi2, ha8, -⟩ := stash.out
  exact k t' _ _ (c10_of hlo hhi2 ha8 F.hae hP hwf.2.2.2.2.1 hwf.2.2.2.2.2.2.1 hwf.1 hC' hRest hPRest rfl
    (Tactic.rf_get_x2 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x11 ..)
    (Tactic.rf_get_x13 ..) (Tactic.rf_get_x14 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x25 ..)
    (Tactic.rf_get_x18 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x27 ..))

theorem a12_proof : A12Goal env p i L n need := by
  intro X Q ret top rest cfg sc ℓ s c al rs sub R b hH k t' r M hC
  exact a12_s1 X Q ret top rest cfg sc ℓ s c al rs sub R b hH t'
    (a12_s2 X Q ret top rest cfg sc ℓ s c al rs sub R b hH t'
      (a12_s3 X Q ret top rest cfg sc ℓ s c al rs sub R b hH t'
        (a12_s4 X Q ret top rest cfg sc ℓ s c al rs sub R b hH t' k hC.2.2.2.2.2.2.2.2.2.2.2.1
          hC.2.2.2.2.2.2.2.2.2.2.2.2))) r M hC

end Rv64mc.ProofF.Whir.StackedOpening

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a12_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.StackedOpening.a12_proof
