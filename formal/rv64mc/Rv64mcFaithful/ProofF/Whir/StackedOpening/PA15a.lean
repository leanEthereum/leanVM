import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA15I

/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.PA15a

  **A15a** (labels 1466 to 1477, 1488, 1489): from C11, `x19 = 2^μ`, `next_scalars(2^μ + f)` for `folded`, to
  `N1473` on `Ok`; on `Err` to `D3`.

  ## Main results

  * `a15a_r1`, `a15a_r1e`
-/

namespace Rv64mc.ProofF.Whir.StackedOpening.A15

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link)
open LeanVM.Protocol.Verifier (FoldRound)
open Rv64mc.ProofF.Shared (nextScalarsFail grindFail)


theorem x19_eq (mu : Nat) : 1#64 <<< (BitVec.ofNat 64 mu &&& 63#64).toNat = BitVec.ofNat 64 (2 ^ (mu % 64)) := by
  rw [and63, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide), show (1#64 : Word) = BitVec.ofNat 64 1 from rfl,
    shlN, Nat.mul_one]

theorem cnt_ok (mu f : Nat) (hf : f ≤ 6) :
    (1#64 <<< (BitVec.ofNat 64 mu &&& 63#64).toNat + BitVec.ofNat 64 f).toNat = 2 ^ (mu % 64) + f := by
  have h : 2 ^ (mu % 64) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [x19_eq, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem e2c0 (X : Ctx) : X.sp + 704#64 = X.at_ 0x2c0 := rfl

/-- **After `folded`'s call** (label 1473): `N1473` on `Ok`, `N1473e` on `Err`. -/
theorem n1473_post {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {t' : Model.TState} {r' regs : Reg → Word}
    {M m1 : MachineState} {bV bS bR bF bA bG bRd bSub lv : List Hole} {g : LHeap} {w : Word} {r : Reg → Word}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hOk : LvOk X cfg ℓ) (hG : ∀ g ∈ s.glued, GluedFits X cfg ℓ al g)
    (hV : VFr X cfg sc r M bV bS bR bF) (hLc : LcAt X M ℓ al s.glued s.currentRoot bA bG)
    (hAt : AllocAt X.env.alloc M g lv)
    (hperm : lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub) ++ X.live))
    (hfr : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub), b ∉ X.live)
    (hhi' : g.list.hi ≤ X.τ + (P0 X cfg ℓ al + grownP al.length s.glued.length))
    (hTr : Tr X M t') (hRd : RdAt X M (foldOf cfg ℓ) rs bRd) (hSub : SubspaceAtH M (X.at_ 0x220) sub bSub)
    (hF : F15 X cfg ℓ s c al rs sub M)
    (hRs : Rest X (fb X cfg sc ℓ s c al rs sub) t') (hPRs : PRest X (fbf X cfg sc ℓ s c al rs sub) t')
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ 0x2c0) (h11 : regs .x11 = X.regs .x10)
    (hk : ∀ a, ¬ HeapW X.env lv [] (fun regs _ a =>
      ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecE.byteSize) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)) regs M a →
      m1.getMem a = M.getMem a)
    (hc : m1.code = M.code)
    (hpost : ∃ h' live', AllocAt X.env.alloc m1 h' live' ∧
      PostRel lv [] (X.τ + (P0 X cfg ℓ al + grownP al.length s.glued.length)) (collectP w.toNat) live' ∧
      match (Model.TM.nextScalars w.toNat).run t' with
      | some (vs, t'') => ∃ bufs, live'.Perm (bufs ++ lv) ∧ (∀ b ∈ bufs, b ∉ lv) ∧
          ResultVecEAt m1 (X.sp + 704#64) (some (vs.map Model.limbs)) bufs ∧
          m1.getMem (X.sp + 704#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 (collectCap w.toNat) ∧
          TranscriptAtH X.env m1 (X.regs .x10) t'' X.bs ∧ proofAddr m1 (X.regs .x10) = proofAddr M (X.regs .x10)
      | none => live'.Perm lv ∧ ResultVecEAt m1 (X.sp + 704#64) none [] ∧
          m1.getMem (X.sp + 704#64 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0) =
            BitVec.ofNat 64 GenF.Layouts.VerifierError.StreamExhausted.tag ∧
          ¬ nextScalarsFail w.toNat t')
    (hw : w.toNat = nF X cfg ℓ al)
    (r2 : r' .x2 = X.sp) (rK : Kp X r')
    (r18 : r' .x18 = BitVec.ofNat 64 (leafWordsOf ℓ (foldOf cfg ℓ))) (r20 : r' .x20 = blOf X.logN (rateOf cfg ℓ) al)
    (r21 : r' .x21 = M.getMem (X.at_ 0x298))
    (r19 : r' .x19 = 1#64 <<< (BitVec.ofNat 64 (X.logN - al.length) &&& 63#64).toNat) :
    N1473 X cfg sc ℓ s c al rs sub r' m1 ∨ N1473e X r' m1 := by
  rw [hw] at hpost
  rw [x19_eq] at r19
  obtain ⟨h', live', hA', hpr, hm⟩ := hpost
  have keep : (∀ q, q + 8 ≤ 0x380 → (q + 8 ≤ 0x2c0 ∨ 0x2c0 + 24 ≤ q) →
      m1.getMem (X.at_ q) = M.getMem (X.at_ q)) → (∀ b ∈ bRd ++ bSub, Agree M m1 (b.addr / 8 * 8) (b.addr + b.size)) →
      RdAt X m1 (foldOf cfg ℓ) rs bRd ∧ SubspaceAtH m1 (X.at_ 0x220) sub bSub ∧ F15 X cfg ℓ s c al rs sub m1 ∧
        m1.getMem (X.at_ 0x298) = M.getMem (X.at_ 0x298) := by
    intro hsl hag
    have sl : ∀ q, q + 8 ≤ 0x2c0 → m1.getMem (X.at_ q) = M.getMem (X.at_ q) := fun q hq =>
      hsl q (by omega) (.inl hq)
    have hs6 : ∀ q ∈ [0x220, 0x228, 0x230, 0x238, 0x240, 0x248], m1.getMem (X.at_ q) = M.getMem (X.at_ q) := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> exact sl _ (by decide)
    have hs8 : ∀ q ∈ f15Slots, m1.getMem (X.at_ q) = M.getMem (X.at_ q) := by
      intro q hq
      simp only [f15Slots, List.mem_cons, List.not_mem_nil, or_false] at hq
      exact sl q (by omega)
    exact ⟨RdAt.agree hRd (sl _ (by decide)) (sl _ (by decide)) (sl _ (by decide))
        (fun b hb => hag b (List.mem_append_left _ hb)),
      sub_agree hSub hs6 (fun b hb => hag b (List.mem_append_right _ hb)), f15_keep hF hs8, sl _ (by decide)⟩
  rcases hrun : (Model.TM.nextScalars (nF X cfg ℓ al)).run t' with _ | ⟨fo, t1⟩ <;> simp only [hrun] at hm
  · obtain ⟨hp', ⟨-, htag⟩, hf0, hnf⟩ := hm
    obtain ⟨hN, hsl, hag⟩ := call_post (bufs := []) (n := GenF.Layouts.ResultVecE.byteSize) hP hlo hhi (by decide)
      (by decide) (by decide) hOk hG hV hLc hAt hperm hfr hhi' h2 h10 h11 hk hc r2 hA' hpr
      (by simpa using hp') (by simp)
    obtain ⟨hRd', hSub', hF', e298⟩ := keep hsl hag
    rw [e2c0, X.at_add, show 704 + GenF.Layouts.ResultVecE.Err.f0 = 0x2c8 from rfl] at hf0
    rw [e2c0, X.at_add, show 704 + GenF.Layouts.ResultVecE.tagOffset = 0x2c0 from rfl] at htag
    have htag' : m1.getMem (X.at_ 0x2c0) = 0xffffffffffffffff#64 := htag
    right
    refine ⟨⟨run_none_ns hrun hRs, nofail_ns hrun hnf hPRs, by rw [hf0]; decide⟩, htag',
      cfg, sc, ℓ, al, s.glued, s.currentRoot, _, _, rs, sub, bRd, bSub, by simpa using hN, hRd', hSub',
      hF'.2.2.2.2.2.2.1, r21.trans e298.symm, rK.1⟩
  · obtain ⟨bufs, hp', hfrs, hev, -, hT1, hq1⟩ := hm
    obtain ⟨hN, hsl, hag⟩ := call_post (n := GenF.Layouts.ResultVecE.byteSize) hP hlo hhi (by decide)
      (by decide) (by decide) hOk hG hV hLc hAt hperm hfr hhi' h2 h10 h11 hk hc r2 hA' hpr hp' hfrs
    obtain ⟨hRd', hSub', hF', e298⟩ := keep hsl hag
    left
    exact ⟨t', t1, fo, bRd, bSub, bufs, hrun, hRs, hPRs, by simpa only [List.append_assoc] using hN,
      ⟨hT1, hq1.trans hTr.2⟩, hRd', hSub', hev, hF', rK, r18, r20, r21.trans e298.symm, r19⟩

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

-- The symbolic run through `next_scalars(2^μ + f)`'s contract at the call.
set_option rv_sym.heap true in
theorem a15a_r1 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub (hH : Hyp env p i L n need X Q ret top)
    (k1473 : ∀ r M, N1473 X cfg sc ℓ s c al rs sub r M → AtV p i Q ret top rest 2946 r M)
    (k1473e : ∀ r M, N1473e X r M → AtV p i Q ret top rest 2946 r M) (t' : Model.TState) (r : Reg → Word)
    (M : MachineState) (hC : C11At X cfg sc ℓ s c al rs sub t' r M) : AtV p i Q ret top rest 2932 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨⟨hsub, ⟨bRd, bSub, ⟨hOk, hG, bV, bS, bR, bF, bA, bG, hV, hLc, ⟨g, lv, hAt, hperm, hfr, hhi⟩, hTr⟩, hRd,
    hSb⟩, hrl, hRF, ⟨k23, k24, k25⟩, hc, -, e9, -, -, e20, e18, e21, hRp, hJ, hLl, hal, hgl⟩, heq, e12, hRs,
    hPRs⟩ := hC
  have hFr := hV.1
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hae := F.hae
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hroom := F.room
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have h2 : r .x2 = X.sp := hFr.1
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hal16 := F.al
  have hts := tslot_of (o := 0x2c0) (n := 24) hP hTr (fun b hb => hperm.symm.subset (List.mem_append_right _ hb))
    (by rw [hx2]; omega) (by rw [hx2]; omega) (by rw [hx2]; omega) (by decide) (by decide) (by decide)
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hF : F15 X cfg ℓ s c al rs sub M := ⟨hsub, heq, hrl, hRF, hc, hRp, hJ, hLl, hal, hgl⟩
  have hf6 := (foldOf_mem hOk).2
  have hR := And.intro h2 (And.intro k23 (And.intro k24 (And.intro k25 (And.intro e9 (And.intro e12
    (And.intro e18 (And.intro e20 e21)))))))
  have hNs := F.hNs t' X.bs lv [] (X.τ + (P0 X cfg ℓ al + grownP al.length s.glued.length))
  have hK := Hid.mk andI[hFr, hts, hlo, hhi2, hP, hOk, hG, hV, hLc, hAt, hperm, hfr, hhi, hTr, hRd, hSb, hF,
    hRs, hPRs, heq, hal, hgl, hf6]
  clear * - hp hL hW hae hroom hal16 hx2 hsp hlo hhi2 hts hR hK hS hNs k1473 k1473e
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [2946] with [hL] using [hNs]
  all_goals obtain ⟨hFr, hts, hlo, hhi2, hP, hOk, hG, hV, hLc, hAt, hperm, hfr, hhi, hTr, hRd, hSb, hF, hRs,
    hPRs, heq, hal, hgl, hf6⟩ := hK.get
  · exact hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hts.1
  · exact hts.2.1.1
  · exact hts.2.1.2.2.1
  · exact hts.2.1.2.2.2
  · exact hts.2.2.1
  · exact hts.2.2.2.1
  · exact hts.2.2.2.2.2.2.1
  · exact hts.2.2.2.2.2.2.2.1
  · exact hts.2.2.2.2.2.2.2.2.1
  · exact hts.2.2.2.2.2.2.2.2.2
  · exact ⟨g, hAt, by simp, by simpa using hhi⟩
  · exact (hW.after hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).callee (by show X.sp.toNat ≤ top.toNat; omega)
  · intro fr st r' m' ⟨h10, hs⟩ ha
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, cnt_ok _ _ hf6] at hs
    rcases hs with hr | hf
    · exact hS fr st r' m' ⟨h10, .inl (a15_room (δ := P0 X cfg ℓ al) (P := collectP (nF X cfg ℓ al)) hOk heq hal hgl
        (by simp only [freadsP, P0, nF]; omega) hr)⟩ ha
    · exact hS fr st r' m' ⟨h10, .inr (stop_ns hf hPRs)⟩ ha
  · rcases n1473_post hP hlo hhi2 hOk hG hV hLc hAt hperm hfr (by simpa using hhi) hTr hRd hSb hF hRs hPRs
      rfl rfl rfl hret1_14 hret1_17 hret1_16 (cnt_ok _ _ hf6) (Tactic.rf_get_x2 ..)
      ⟨Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., Tactic.rf_get_x25 ..⟩
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x19 ..) with h | h
    · exact k1473 _ _ h
    · exact k1473e _ _ h

set_option rv_sym.heap true in
/-- **A15a's `Err` exit** (labels 1473 to 1477, 1488, 1489): to `D3`. -/
theorem a15a_r1e (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (kD3 : ∀ r M, D3At X r M → AtV p i Q ret top rest 3142 r M) (r : Reg → Word) (M : MachineState)
    (hC : N1473e X r M) : AtV p i Q ret top rest 2946 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨hw, htag, cfg, sc, ℓ, al, gl, root, δ, f, rs, sub, bRd, bSub, hN, hRd, hSb, hJ, h21, h23⟩ := hC
  have hp := F.hp
  have hL := F.hL
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨-, -, bV, bS, bR, bF, bA, bG, hV, -⟩ := id hN
  have h2 : r .x2 = X.sp := hV.1.1
  have hW := F.win
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := F.win.after hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hR := And.intro h2 (And.intro h21 h23)
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [3142, 2956]
  · exact kD3 _ _ (d3At_of hP.2.2.2.2.2.2.2.2.2.2.2.2.1 (lvE_of hN (Tactic.rf_get_x2 ..)) hRd hSb hJ
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x23 ..) (res_of hw))
  · exact absurd htag hc

end Rv64mc.ProofF.Whir.StackedOpening.A15
