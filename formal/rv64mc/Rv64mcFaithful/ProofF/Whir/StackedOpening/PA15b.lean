import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA15I

/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.PA15b

  **A15b** (labels 1473 to 1487, 2050 to 2053): `folded` stored (`0x128`, `x24`), `grind_check(17)`, to `N1686` on
  `Ok`; on `Err` to the join `E2050`, and from it to `D1` or `D2`.

  ## Main results

  * `a15b_r1`, `a15b_r2`, `a15_e2050`
-/

namespace Rv64mc.ProofF.Whir.StackedOpening.A15

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open LeanVM.Protocol.Verifier (FoldRound)
open Rv64mc.ProofF.Shared (nextScalarsFail grindFail)

open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link)
open Rv64mc.ProofF.Auto (allocFacts)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

set_option rv_sym.heap true in
/-- **The `Err` exits' join** (labels 2050 to 2053): to `D1`, or `D2` when `folded` has no buffer. -/
theorem a15_e2050 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (kD1 : ∀ r M, D1At X r M → AtV p i Q ret top rest 3122 r M)
    (kD2 : ∀ r M, D2At X r M → AtV p i Q ret top rest 3138 r M) (r : Reg → Word) (M : MachineState)
    (hC : E2050 X r M) : AtV p i Q ret top rest 4100 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨hB, hw, h18, h21⟩ := hC
  have hp := F.hp
  have hL := F.hL
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨h2, hcd, hst, h23⟩ := b15_fr hB
  have hW := F.win
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hR := And.intro h2 h23
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [3122, 3138]
  · exact kD2 _ _ (d2_of15 hP (b15_regs hB (Tactic.rf_get_x2 ..) (Tactic.rf_get_x24 ..)
      ((Tactic.rf_get_x23 ..).trans h23.symm))
      hc ((Tactic.rf_get_x18 ..).trans h18) ((Tactic.rf_get_x21 ..).trans h21) ((Tactic.rf_get_x9 ..) ▸ hw))
  · exact kD1 _ _ (d1_of15 hP (b15_regs hB (Tactic.rf_get_x2 ..) (Tactic.rf_get_x24 ..)
      ((Tactic.rf_get_x23 ..).trans h23.symm))
      (Tactic.rf_get_x13 ..) ((Tactic.rf_get_x11 ..).trans (Tactic.rf_get_x24 ..).symm)
      (fun h => hc ((Tactic.rf_get_x13 ..).symm.trans h)) ((Tactic.rf_get_x18 ..).trans h18)
      ((Tactic.rf_get_x21 ..).trans h21) ((Tactic.rf_get_x9 ..) ▸ hw))

/-! ## `folded` stored (labels 1473 to 1479) -/

/-- **Before the grind** (label 1480): `folded` (`FoAt`), its capacity in `0x128`. -/
def N1480 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ t0 t1 fo bRd bSub bFo, (Model.TM.nextScalars (nF X cfg ℓ al)).run t0 = some (fo, t1) ∧
    Rest X (fb X cfg sc ℓ s c al rs sub) t0 ∧ PRest X (fbf X cfg sc ℓ s c al rs sub) t0 ∧
    LvN X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bSub ++ bFo) (P0 X cfg ℓ al + collectP (nF X cfg ℓ al)) r M ∧
    Tr X M t1 ∧ RdAt X M (foldOf cfg ℓ) rs bRd ∧ SubspaceAtH M (X.at_ 0x220) sub bSub ∧ FoAt X r M fo bFo ∧
    F15 X cfg ℓ s c al rs sub M ∧ r .x23 = BitVec.ofNat 64 X.env.alloc.heap ∧ r .x25 = X.regs .x10 ∧
    r .x9 = 0xffffffffffffffff#64 ∧ r .x18 = BitVec.ofNat 64 (leafWordsOf ℓ (foldOf cfg ℓ)) ∧
    r .x20 = blOf X.logN (rateOf cfg ℓ) al ∧ r .x21 = M.getMem (X.at_ 0x298) ∧
    r .x19 = BitVec.ofNat 64 (2 ^ ((X.logN - al.length) % 64))

theorem e2c8 (X : Ctx) : X.at_ 0x2c0 + BitVec.ofNat 64 8 = X.sp + 712#64 := by
  unfold Ctx.at_; rw [BitVec.add_assoc]; rfl

theorem e2d0 (X : Ctx) : X.at_ 0x2c0 + BitVec.ofNat 64 16 = X.sp + 720#64 := by
  unfold Ctx.at_; rw [BitVec.add_assoc]; rfl

/-- **`N1480` from the state after the loads and the store** of labels 1473 to 1479. -/
theorem n1480_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {t0 t1 : Model.TState} {fo : List E}
    {bRd bSub bFo : List Hole} {r r' : Reg → Word} {M M2 : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hrun : (Model.TM.nextScalars (nF X cfg ℓ al)).run t0 = some (fo, t1))
    (hRs : Rest X (fb X cfg sc ℓ s c al rs sub) t0) (hPRs : PRest X (fbf X cfg sc ℓ s c al rs sub) t0)
    (hN : LvN X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bSub ++ bFo) (P0 X cfg ℓ al + collectP (nF X cfg ℓ al))
      r M)
    (hTr : Tr X M t1) (hRd : RdAt X M (foldOf cfg ℓ) rs bRd) (hSub : SubspaceAtH M (X.at_ 0x220) sub bSub)
    (hev : EVecAtH M (X.at_ 0x2c0) (fo.map Model.limbs) bFo) (hF : F15 X cfg ℓ s c al rs sub M)
    (hk : FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat) M M2)
    (hsl : ∀ o, o + 8 ≤ 0x380 → o ≠ 0x128 → M2.getMem (X.at_ o) = M.getMem (X.at_ o)) (hc : M2.code = M.code)
    (w128 : M2.getMem (X.at_ 0x128) = M.getMem (X.sp + 704#64))
    (r2 : r' .x2 = X.sp) (r23 : r' .x23 = BitVec.ofNat 64 X.env.alloc.heap) (r25 : r' .x25 = X.regs .x10)
    (r9 : r' .x9 = 0xffffffffffffffff#64) (r8 : r' .x8 = M.getMem (X.sp + 720#64))
    (r24 : r' .x24 = M.getMem (X.sp + 712#64))
    (r18 : r' .x18 = BitVec.ofNat 64 (leafWordsOf ℓ (foldOf cfg ℓ))) (r20 : r' .x20 = blOf X.logN (rateOf cfg ℓ) al)
    (r21 : r' .x21 = M.getMem (X.at_ 0x298)) (r19 : r' .x19 = BitVec.ofNat 64 (2 ^ ((X.logN - al.length) % 64))) :
    N1480 X cfg sc ℓ s c al rs sub r' M2 := by
  obtain ⟨cap, hcap, hlen, hbody⟩ := evec_facts hev
  rw [e2d0] at hlen
  rw [e2c8] at hbody
  have hkey : ∀ o ∈ lvSlots, o + 8 ≤ 0x380 ∧ o ≠ 0x128 := by decide
  obtain ⟨hN', hT', hag⟩ := lvN_stores hlo hae hP hN hTr hk (fun o ho => hsl o (hkey o ho).1 (hkey o ho).2) r2 hc
  have hk6 : ∀ q ∈ [0x220, 0x228, 0x230, 0x238, 0x240, 0x248], q + 8 ≤ 0x380 ∧ q ≠ 0x128 := by decide
  have hk8 : ∀ q ∈ f15Slots, q + 8 ≤ 0x380 ∧ q ≠ 0x128 := by decide
  have hcl := hbody.2.1
  refine ⟨t0, t1, fo, bRd, bSub, bFo, hrun, hRs, hPRs, hN', hT',
    RdAt.agree hRd (hsl _ (by decide) (by decide)) (hsl _ (by decide) (by decide)) (hsl _ (by decide) (by decide))
      (fun b hb => hag b (by simp [hb])),
    sub_agree hSub (fun q hq => hsl q (hk6 q hq).1 (hk6 q hq).2) (fun b hb => hag b (by simp [hb])),
    ⟨?_, r8.trans hlen⟩, f15_keep hF (fun q hq => hsl q (hk8 q hq).1 (hk8 q hq).2), r23, r25, r9, r18, r20,
    r21.trans (hsl _ (by decide) (by decide)).symm, r19⟩
  rw [w128, show X.sp + 704#64 = X.at_ 0x2c0 from rfl, hcap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl, r24]
  exact body_agree hbody fun b hb => hag b (by simp [hb])

set_option rv_sym.heap true in
/-- **`folded` stored** (labels 1473 to 1479): its `Ok` tag, then its capacity to `0x128`, its pointer to `x24`. -/
theorem a15b_r1 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub (hH : Hyp env p i L n need X Q ret top)
    (k1480 : ∀ r M, N1480 X cfg sc ℓ s c al rs sub r M → AtV p i Q ret top rest 2960 r M) (r : Reg → Word)
    (M : MachineState) (hC : N1473 X cfg sc ℓ s c al rs sub r M) : AtV p i Q ret top rest 2946 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨t0, t1, fo, bRd, bSub, bFo, hrun, hRs, hPRs, hN, hTr, hRd, hSb, hev, hF, ⟨k23, k24, k25⟩, e18, e20, e21,
    e19⟩ := hC
  obtain ⟨-, -, bV, bS, bR, bF, bA, bG, hV, -⟩ := id hN
  have hFr := hV.1
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have h2 : r .x2 = X.sp := hFr.1
  have hWM : WindowsH X.env top M := hW.after hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨cap, hcap, -, hbody⟩ := evec_facts hev
  have hR := And.intro h2 (And.intro k23 (And.intro k24 (And.intro k25 (And.intro e18 (And.intro e20
    (And.intro e21 e19))))))
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [2960, 3142]
  · exfalso
    rw [show X.sp + 704#64 = X.at_ 704 from rfl, hcap] at hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbody.2.1,
      show (18446744073709551615#64 : Word).toNat = 18446744073709551615 from rfl] at this
    have := hbody.2.2.1
    simp only [GenF.Layouts.E.byteSize] at this
    omega
  · have hae := F.hae
    have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
    have hwf := hW.winFacts
    unfold WinFacts at hwf
    have hal16 := F.al
    have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
    have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
    refine k1480 _ _ (n1480_of hlo hae hP hrun hRs hPRs hN hTr hRd hSb hev hF
      (fw_store (fun _ _ => rfl) (at_stack hlo hhi2 (o := 296) (by decide))) (fun o ho hn => ?_)
      (by simp only [MachineState.code_setMem]) (MachineState.getMem_setMem_eq ..) (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x23 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x9 ..)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x18 ..)
      (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x19 ..))
    unfold Ctx.at_
    exact sm_off (by omega) (by omega) hn

/-! ## `grind_check(17)` (labels 1480 to 1487) -/

/-- **The level's state kept by a call** that writes only its stack and the caller's transcript. -/
theorem fo_callW {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {fo : List E} {bRd bSub bFo : List Hole}
    {δ : Nat} {r r' : Reg → Word} {M M' : MachineState}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hN : LvN X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bSub ++ bFo) δ r M)
    (hRd : RdAt X M (foldOf cfg ℓ) rs bRd) (hSub : SubspaceAtH M (X.at_ 0x220) sub bSub)
    (hFo : FoAt X r M fo bFo) (hF : F15 X cfg ℓ s c al rs sub M)
    (hk : FrameW (fun a => (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) ∨
      ((X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize)) M M')
    (hc : M'.code = M.code) (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8) (r24 : r' .x24 = r .x24) :
    LvN X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bSub ++ bFo) δ r' M' ∧ RdAt X M' (foldOf cfg ℓ) rs bRd ∧
      SubspaceAtH M' (X.at_ 0x220) sub bSub ∧ FoAt X r' M' fo bFo ∧ F15 X cfg ℓ s c al rs sub M' ∧
      ∀ o, o < 0x380 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := by
  have sl : ∀ o, o < 0x380 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => callW_slot hP hlo hhi hk ho
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  obtain ⟨hN', hag⟩ := lvN_callW hlo hP hN (hk.mono fun a ha => ha.elim (fun h => .inl ⟨h.1, by omega⟩) .inr)
    (fun o ho => sl o (by simp only [lvSlots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega)) r2 hc
  have hk6 : ∀ q ∈ [0x220, 0x228, 0x230, 0x238, 0x240, 0x248], q < 0x380 := by decide
  have hk8 : ∀ q ∈ f15Slots, q < 0x380 := by decide
  refine ⟨hN', RdAt.agree hRd (sl _ (by decide)) (sl _ (by decide)) (sl _ (by decide))
      (fun b hb => hag b (by simp [hb])),
    sub_agree hSub (fun q hq => sl q (hk6 q hq)) (fun b hb => hag b (by simp [hb])),
    ⟨?_, r8.trans hFo.2⟩, f15_keep hF (fun q hq => sl q (hk8 q hq)), sl⟩
  rw [sl _ (by decide), r24]
  exact body_agree hFo.1 fun b hb => hag b (by simp [hb])

/-- **`N1686` after the grind's `Ok`.** -/
theorem n1686_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {t0 t1 t2 : Model.TState} {fo : List E}
    {bRd bSub bFo : List Hole} {r r' : Reg → Word} {M M' : MachineState}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hrun : (Model.TM.nextScalars (nF X cfg ℓ al)).run t0 = some (fo, t1))
    (hgg : (Model.TM.grindCheck 17).run t1 = some ((), t2))
    (hRs : Rest X (fb X cfg sc ℓ s c al rs sub) t0) (hPRs : PRest X (fbf X cfg sc ℓ s c al rs sub) t0)
    (hN : LvN X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bSub ++ bFo) (P0 X cfg ℓ al + collectP (nF X cfg ℓ al))
      r M)
    (hTr : Tr X M t1) (hRd : RdAt X M (foldOf cfg ℓ) rs bRd) (hSub : SubspaceAtH M (X.at_ 0x220) sub bSub)
    (hFo : FoAt X r M fo bFo) (hF : F15 X cfg ℓ s c al rs sub M)
    (hk : FrameW (fun a => (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) ∨
      ((X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize)) M M')
    (hc : M'.code = M.code) (hT2 : TranscriptAtH X.env M' (X.regs .x10) t2 X.bs)
    (hq : proofAddr M' (X.regs .x10) = proofAddr M (X.regs .x10)) (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8)
    (r24 : r' .x24 = r .x24) (r23 : r' .x23 = BitVec.ofNat 64 X.env.alloc.heap) (r25 : r' .x25 = X.regs .x10)
    (r9 : r' .x9 = 0xffffffffffffffff#64) (r10 : r' .x10 = 0xffffffffffffffff#64)
    (r18 : r' .x18 = BitVec.ofNat 64 (leafWordsOf ℓ (foldOf cfg ℓ))) (r20 : r' .x20 = blOf X.logN (rateOf cfg ℓ) al)
    (r19 : r' .x19 = BitVec.ofNat 64 (2 ^ ((X.logN - al.length) % 64))) :
    N1686 X cfg sc ℓ s c al rs sub r' M' := by
  obtain ⟨hN', hRd', hSub', hFo', hF', -⟩ := fo_callW hP hlo hhi hN hRd hSub hFo hF hk hc r2 r8 r24
  exact ⟨t2, fo, bRd, bSub, bFo, Model.Returns.nextScalars _ t0 fo t1 hrun, rest_gr hrun hgg hRs,
    prest_gr hrun hgg hPRs, hN', ⟨hT2, hq.trans hTr.2⟩, hRd', hSub', hFo', hF', r23, r25, r9, r10, r18, r20, r19⟩

/-- **`E2050` after the grind's `Err`.** -/
theorem e2050_gr {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {fo : List E} {bRd bSub bFo : List Hole}
    {δ : Nat} {r r' : Reg → Word} {M M' : MachineState}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hN : LvN X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bSub ++ bFo) δ r M)
    (hRd : RdAt X M (foldOf cfg ℓ) rs bRd) (hSub : SubspaceAtH M (X.at_ 0x220) sub bSub)
    (hFo : FoAt X r M fo bFo) (hF : F15 X cfg ℓ s c al rs sub M) (h21 : r .x21 = M.getMem (X.at_ 0x298))
    (hk : FrameW (fun a => (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) ∨
      ((X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize)) M M')
    (hc : M'.code = M.code) (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8) (r24 : r' .x24 = r .x24)
    (r23 : r' .x23 = BitVec.ofNat 64 X.env.alloc.heap) (r21 : r' .x21 = r .x21)
    (r18 : r' .x18 = M'.getMem (X.sp + 64#64)) (hw : ErrW X (r' .x9)) : E2050 X r' M' := by
  obtain ⟨hN', hRd', hSub', hFo', hF', sl⟩ := fo_callW hP hlo hhi hN hRd hSub hFo hF hk hc r2 r8 r24
  refine ⟨⟨cfg, sc, ℓ, al, s.glued, s.currentRoot, δ, foldOf cfg ℓ, rs, sub, bRd, bSub, bFo, fo,
    (M'.getMem (X.at_ 0x128)).toNat, by simpa only [List.append_nil] using lvE_of hN' r2, hRd', hSub',
    by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq], hFo'.1, hF'.2.2.2.2.2.2.1, hF'.2.2.2.2.2.1, r23⟩, hw, r18,
    r21.trans (h21.trans (sl _ (by decide)).symm)⟩

set_option rv_sym.heap true in
/-- **`grind_check(17)`** (labels 1480 to 1487): to `N1686`, `E2050` or the stop. -/
theorem a15b_r2 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub (hH : Hyp env p i L n need X Q ret top)
    (k1686 : ∀ r M, N1686 X cfg sc ℓ s c al rs sub r M → AtV p i Q ret top rest 3372 r M)
    (k2050 : ∀ r M, E2050 X r M → AtV p i Q ret top rest 4100 r M) (r : Reg → Word) (M : MachineState)
    (hC : N1480 X cfg sc ℓ s c al rs sub r M) : AtV p i Q ret top rest 2960 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨t0, t1, fo, bRd, bSub, bFo, hrun, hRs, hPRs, hN, hTr, hRd, hSb, hFo, hF, e23, e25, e9, e18, e20, e21,
    e19⟩ := hC
  obtain ⟨-, -, bV, bS, bR, bF, bA, bG, hV, -⟩ := id hN
  have hFr := hV.1
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have h2 : r .x2 = X.sp := hFr.1
  have hpre := trPre_of hP hTr (by rw [hx2]; omega)
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hal16 := F.al
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hR := And.intro h2 (And.intro e23 (And.intro e25 (And.intro e9 (And.intro e18 (And.intro e20
    (And.intro e21 e19))))))
  have hGr := F.hGr t1 X.bs
  have hK := Hid.mk andI[hFr, hP, hN, hTr, hRd, hSb, hFo, hF, hrun, hRs, hPRs]
  clear * - hp hL hW hroom hal16 hx2 hsp hlo hhi2 hpre hR hK hS hGr k1686 k2050
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [3372, 4100] with [hL] using [hGr]
  all_goals obtain ⟨hFr, hP, hN, hTr, hRd, hSb, hFo, hF, hrun, hRs, hPRs⟩ := hK.get
  · exact hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hpre.1
  · exact hpre.2.2.1
  · exact hpre.2.2.2
  · exact (hW.after hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).callee (by show X.sp.toNat ≤ top.toNat; omega)
  · intro fr st r' m' ⟨h10, hf⟩ ha
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, show (17#64 : Word).toNat = 17 from rfl] at hf
    exact hS fr st r' m' ⟨h10, .inr (stop_gr hrun hf hPRs)⟩ ha
  all_goals
    rw [show (17#64 : Word).toNat = 17 from rfl] at hret1_16
    rcases hgg : (Model.TM.grindCheck 17).run t1 with _ | ⟨⟨⟩, t2⟩ <;> rw [hgg] at hret1_16
  · exact absurd (hc.trans (by decide)) (GrindCheckC.err_ne_ok hret1_16.1)
  · exact k1686 _ _ (n1686_of hP hlo hhi2 hrun hgg hRs hPRs hN hTr hRd hSb hFo hF hret1_14 hret1_17
      hret1_16.2.1 hret1_16.2.2 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x24 ..)
      (Tactic.rf_get_x23 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x9 ..) ((Tactic.rf_get_x10 ..).trans hc)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x19 ..))
  · exact k2050 _ _ (e2050_gr hP hlo hhi2 hN hRd hSb hFo hF hR_7 hret1_14 hret1_17 (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x23 ..)
      ((Tactic.rf_get_x21 ..).trans hR_7.symm) (Tactic.rf_get_x18 ..)
      ⟨run_none_gr hrun hgg hRs, nofail_gr hrun hgg hret1_16.2 hPRs,
        fun h => GrindCheckC.err_ne_ok hret1_16.1 ((Tactic.rf_get_x9 ..).symm.trans h)⟩)
  · exact absurd (hret1_16.1.trans (by decide)) hc
end Rv64mc.ProofF.Whir.StackedOpening.A15
