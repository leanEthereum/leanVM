/-
  Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Call

  **The call of `stack_point`** (labels 47 to 57): the placement copied to the frame, `stack_point(sp + 8,
  &placement, claim.point, stack_log)` through `ContractTH.call` with the blocks in use at the loop's state, to
  label 58 (`I58`) or `stack_point`'s stop.
-/

import Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Keep

namespace Rv64mc.ProofF.Multilinear.ExtendClaims

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Shared.Contracts (ClaimArrH capTo growsP claimCost extendP ExtendClaimsPre ExtendClaimsFail
  StackPointPre stackPointP ESliceH)
open Rv64mc.GenF.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45 (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needE : Nat} {top : Word}
  {R0 : Reg → Word} {m0 : MachineState} {cs : List (Model.StackWeightRust × E)} {claims : List ColumnClaim}
  {l : Model.LayoutRust} {cbs : List (List Hole)} {bc : Word} {lbs live own : List Hole} {τ : Nat}
  {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

/-- **Claim `j`'s point's blocks** are in use and not owned. -/
theorem Fx.cblk (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) {j : Nat} (hj : j < cbs.length)
    {b : Hole} (hb : b ∈ cbs[j]) : b ∈ live ∧ b ∉ own := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hbs, -⟩ := F.pre
  obtain ⟨h1, h2, -⟩ := hbs b (List.mem_append_left _ (List.mem_flatten.2 ⟨cbs[j], List.getElem_mem hj, hb⟩))
  exact ⟨h1, h2⟩

/-- **A claim's placement fits `stack_log`.** -/
theorem Fx.varLe (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) {c : ColumnClaim}
    (hc : c ∈ claims) {pl : Model.PlacementRust} (h : l.placements.getD c.column none = some pl) :
    pl.variableCount ≤ l.stackLog := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hv⟩ := F.pre
  exact hv c hc pl h

theorem getD_some {l : Model.LayoutRust} {k : Nat} {pl : Model.PlacementRust}
    (h : l.placements[k]? = some (some pl)) : l.placements.getD k none = some pl := by
  simp [List.getD_eq_getElem?_getD, h]

theorem claimCost_some {l : Model.LayoutRust} {c : ColumnClaim} {pl : Model.PlacementRust}
    (h : l.placements.getD c.column none = some pl) :
    claimCost l c = stackPointP c.point.length (l.stackLog - pl.variableCount) := by
  unfold claimCost; rw [h]

/-- **Label 57, the call of `stack_point`**, with the placement's words stored at `sp + 80`; to `I58` or the
callee's stop. -/
theorem callSP (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) {j : Nat}
    {c : ColumnClaim} {pl : Model.PlacementRust} {R R1 : Reg → Word} {M : MachineState}
    (hI : I47 env top R0 m0 cs claims l live own τ j c pl R M)
    (hstop : ∀ fr st r' m', r' .x10 = 2 →
      (¬ Room env.alloc τ (extendP l claims (memNat m0 (R0 .x10).toNat) cs.length) ∨ ExtendClaimsFail claims l) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (h1 : R1 .x1 = L.s0.hi) (h2 : R1 .x2 = top + 0xffffffffffffff60#64) (h8 : R1 .x8 = R .x8)
    (h9 : R1 .x9 = R .x9) (h18 : R1 .x18 = R .x18) (h19 : R1 .x19 = R .x19) (h20 : R1 .x20 = R .x20)
    (h21 : R1 .x21 = R .x21) (h22 : R1 .x22 = R .x22) (hsv : Sv R0 R1) (h10 : R1 .x10 = R .x9)
    (h11 : R1 .x11 = top + 0xffffffffffffffb0#64) (h12 : R1 .x12 = M.getMem (R .x18 + 8#64))
    (h13 : R1 .x13 = M.getMem (R .x18 + 16#64)) (h14 : R1 .x14 = M.getMem (R .x20 + 168#64))
    (hk : ∀ R M, I58 env top R0 m0 cs claims l live own τ j c pl R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 116, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 115, ret, top⟩ :: rest, R1,
      (M.setMem (top + 0xffffffffffffffb0#64) (M.getMem (R .x10 + 8#64))).setMem (top + 0xffffffffffffffb8#64)
        (M.getMem (R .x10 + 16#64))⟩ := by
  have hp := F.hp
  have hL := F.hL
  obtain ⟨hcj, hpl, hnf, hst, hs, e18, e22, e10⟩ := hI
  obtain ⟨r2, r8, r9, r19, r20, r21, rsv, hK, hF, hS, hcd⟩ := id hst
  obtain ⟨g, lv, bufs, hA, hperm, hSC, hbufs, hhi, hcap⟩ := hs
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have ht := F.room
  have hal := F.al
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hW
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hcj
  have hgd := getD_some hpl
  have hcost := claimCost_some hgd
  have hvle := F.varLe (List.getElem_mem hj) hgd
  have hlv : ∀ b ∈ live, b ∉ own → b ∈ lv := fun b hb ho =>
    hperm.mem_iff.2 (List.mem_append_right _ (List.mem_diff_of_mem hb ho))
  have hbl : ∀ b ∈ bufs, b ∈ lv := fun b hb => hperm.mem_iff.2 (List.mem_append_left _ hb)
  have e160 : (top + 0xffffffffffffff60#64).toNat = top.toNat - 160 := toNat_neg rfl (by omega)
  have e152 : (top + 0xffffffffffffff68#64).toNat = top.toNat - 152 := toNat_neg rfl (by omega)
  have e80 : (top + 0xffffffffffffffb0#64).toNat = top.toNat - 80 := toNat_neg rfl (by omega)
  have e72 : (top + 0xffffffffffffffb8#64).toNat = top.toNat - 72 := toNat_neg rfl (by omega)
  have hF2s : FrameW (fun y => top.toNat - 80 ≤ y.toNat ∧ y.toNat < top.toNat - 64) M
      ((M.setMem (top + 0xffffffffffffffb0#64) (M.getMem (R .x10 + 8#64))).setMem (top + 0xffffffffffffffb8#64)
        (M.getMem (R .x10 + 16#64))) :=
    ((FrameW.refl _ M).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩
  generalize hMc : (M.setMem (top + 0xffffffffffffffb0#64) (M.getMem (R .x10 + 8#64))).setMem
    (top + 0xffffffffffffffb8#64) (M.getMem (R .x10 + 16#64)) = Mc at hF2s ⊢
  have hr80 : Mc.getMem (top + 0xffffffffffffffb0#64) = M.getMem (R .x10 + 8#64) := by
    rw [← hMc]; simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  have hr72 : Mc.getMem (top + 0xffffffffffffffb8#64) = M.getMem (R .x10 + 16#64) := by
    rw [← hMc]; simp (disch := decide) only [MachineState.getMem_setMem_eq]
  have hcdc : Mc.code = m0.code := by rw [← hMc]; simp only [MachineState.code_setMem]; exact hcd
  have hSc : env.Static Mc := by
    rw [← hMc]
    rv_staticTH
  have hAc : AllocAt env.alloc Mc g lv := allocAt_keep hA hF2s fun a h => ⟨by omega, by omega⟩
  obtain ⟨hKc, hFc, hSCc, hcapc⟩ := F.keepStep (Out := fun _ _ y => top.toNat - 80 ≤ y.toNat ∧ y.toNat <
    top.toNat - 64) (r := R) hA hlv hbl (by rw [r2, e160]; omega) (fun y h => ⟨by omega, h.2⟩) hK hF hSC
    (hF2s.mono fun a h => .inr (.inl h))
  -- the placement's words
  obtain ⟨pw, pa, -, -, popt⟩ := F.plc hF (List.getElem?_eq_some_iff.1 hpl).1
  rw [(List.getElem?_eq_some_iff.1 hpl).2] at popt
  obtain ⟨-, hvlt, hvar, hidx⟩ := popt
  simp only [GenF.Layouts.OptionPlacement.Some.f0, GenF.Layouts.Placement.variables,
    GenF.Layouts.Placement.index] at hvar hidx
  rw [← e10] at pw pa hvar hidx
  have hplc : PlacementAtH Mc (top + 0xffffffffffffffb0#64) pl := by
    refine ⟨hvlt, ?_, ?_⟩
    · simp only [GenF.Layouts.Placement.variables, BitVec.add_zero]
      rw [hr80]; exact hvar
    · simp only [GenF.Layouts.Placement.index]
      rw [show top + 0xffffffffffffffb0#64 + BitVec.ofNat 64 8 = top + 0xffffffffffffffb8#64 by
        rw [BitVec.add_assoc]; rfl, hr72]
      exact hidx
  -- the claim's point
  obtain ⟨-, hcbl, hcs⟩ := F.arr_at hF
  have hjc : j < cbs.length := hcbl ▸ hj
  obtain ⟨hpv, -, -, -⟩ := hcs j hj hjc
  simp only [GenF.Layouts.ColumnClaim.point, GenF.Layouts.ColumnClaim.byteSize, BitVec.add_zero] at hpv
  rw [← e18] at hpv
  have hsub : ∀ b ∈ cbs[j], b ∈ lv := fun b hb => hlv b (F.cblk hjc hb).1 (F.cblk hjc hb).2
  have hwin : 0x10000000 ≤ env.alloc.bottom ∧ env.alloc.top ≤ 0x78000000 := by
    rw [F.hae]; exact ⟨by decide, by decide⟩
  have hsl0 : ESliceH env top (M.getMem (R .x18 + 8#64)) (M.getMem (R .x18 + 16#64)) claims[j].point M :=
    ESliceH.of_eVecAtH_allocAt hpv hA hsub hwin
  have hoff := Contracts.EVecAtH.offFree (env := env) hpv hsub
  simp only [List.length_map, GenF.Layouts.Vec.ptr] at hoff
  have hptS : claims[j].point = [] ∨ ((M.getMem (R .x18 + 8#64)).toNat + 16 * claims[j].point.length ≤
      env.stackLimit.toNat ∨ top.toNat ≤ (M.getMem (R .x18 + 8#64)).toNat) := by
    rcases hsl0.2.2 with h | ⟨-, -, h⟩
    · exact .inl h
    · exact .inr h
  have hslc : ESliceH env (top + 0xffffffffffffff60#64) (M.getMem (R .x18 + 8#64)) (M.getMem (R .x18 + 16#64))
      claims[j].point Mc :=
    eslice_lower (eslice_congr hsl0 fun y h1 h2 => hF2s y fun hw => by
      rcases hptS with h | h
      · simp [h] at h2; omega
      · omega) (by omega)
  have hslog : M.getMem (R .x20 + 168#64) = BitVec.ofNat 64 l.stackLog := by
    rw [r20]; exact (F.lay_at hF).2.2.2.2.2.2.2.2.1
  have hslt : l.stackLog < 2 ^ 64 := (F.lay_at hF).2.2.1
  have u2 : ∀ v, updReg R1 .x1 v .x2 = R1 .x2 := fun _ => rfl
  have u10 : ∀ v, updReg R1 .x1 v .x10 = R1 .x10 := fun _ => rfl
  have u11 : ∀ v, updReg R1 .x1 v .x11 = R1 .x11 := fun _ => rfl
  have u12 : ∀ v, updReg R1 .x1 v .x12 = R1 .x12 := fun _ => rfl
  have u13 : ∀ v, updReg R1 .x1 v .x13 = R1 .x13 := fun _ => rfl
  have u14 : ∀ v, updReg R1 .x1 v .x14 = R1 .x14 := fun _ => rfl
  have hsc := spent_cost_le (l := l) (cap := memNat m0 (R0 .x10).toNat) (len := cs.length) hcj
  have hsl := spent_le (l := l) (claims := claims) (cap := memNat m0 (R0 .x10).toNat) (len := cs.length) (j := j + 1)
  rw [hcost] at hsc
  refine ContractTH.call (F.hS pl claims[j].point l.stackLog) (live := lv) (own := [])
    (τ := τ + spent l claims (memNat m0 (R0 .x10).toNat) cs.length j) hp rfl
    (callee_site hL.stackPoint hL.s0 h1) (by rw [h2, e160]; omega) hSc (by rw [h2, e160]; omega)
    ((hW.after hcdc).callee (by rw [h2, e160]; omega)) hAc (by simp) hhi ?_ ?_ ?_
  · have hvb : GenF.Layouts.Vec.byteSize = 24 := rfl
    have hpb : GenF.Layouts.Placement.byteSize = 16 := rfl
    simp only [StackPointPre, u2, u10, u11, u12, u13, u14, h2, h10, h11, h12, h13, h14, r9]
    refine ⟨trivial, ⟨?_, ?_, .inl ⟨?_, ?_⟩⟩, hplc, ?_, ?_, ?_, hslc, ?_, .inr ?_, hslt, hslog, hvle, .inl ?_, ?_⟩
    · rw [e152]; omega
    · exact hW.stack (by rw [e152]; omega) (by rw [hvb, e152]; omega)
    · rw [e152, e160]; omega
    · simp only [GenF.Layouts.Vec.byteSize]; rw [e152]; omega
    · rw [e80]; omega
    · exact readOk_of (by rw [e80]; omega) (by decide) (hW.stack (by rw [e80]; omega) (by rw [hpb, e80]; omega))
        (.inr (by rw [e80, e160]; omega))
    · exact kept_of_offFree hW hAc (.inr (.inl ⟨.inr (by rw [e80]; omega), .inr (by rw [e80]; omega)⟩))
        (.inr (by rw [e80, e160]; omega))
    · rcases hptS with h | h
      · intro x h1 h2; simp [h] at h2; omega
      · exact kept_of_offFree hW hAc hoff (by simp only [GenF.Layouts.E.byteSize]; rw [e160]; omega)
    · exact hoff
    · simp only [GenF.Layouts.Vec.byteSize]; rw [e152, e80]; omega
    · rcases hptS with h | h
      · exact .inl h
      · simp only [GenF.Layouts.Vec.byteSize, GenF.Layouts.E.byteSize]; rw [e152]; omega
  · intro fr st r' m' ⟨h10', hr⟩
    refine hstop fr st r' m' h10' (.inl fun hroom => hr ?_)
    unfold Room at hroom ⊢
    omega
  · rintro r' m' g' live' hA' hrel ⟨⟨spb, ⟨hperm', hfresh⟩, hvec⟩, -, -⟩ habi hfr' hst' hcode'
    obtain ⟨a2, a8, a9, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27⟩ := habi
    have hD := hrel.2
    have hhi' := hi_after hAc hhi hA' hrel
    obtain ⟨hK', hF', hSC', hcap'⟩ := F.keepStep hAc hlv hbl (by rw [u2, h2, e160]; omega)
      (fun y hy => by
        have hy' : (R1 .x10).toNat ≤ y.toNat ∧ y.toNat < (R1 .x10).toNat + 24 := hy
        rw [h10, r9, e152] at hy'; omega) hKc hFc hSCc hfr'
    rw [u10, h10, r9] at hvec
    rw [List.diff_nil] at hperm'
    refine hk r' m' ⟨hcj, hpl, hnf, ⟨a2.trans h2, a8.trans (h8.trans r8), a9.trans (h9.trans r9),
      a19.trans (h19.trans r19), a20.trans (h20.trans r20), a21.trans (h21.trans r21),
      ⟨a23.trans hsv.1, a24.trans hsv.2.1, a25.trans hsv.2.2.1, a26.trans hsv.2.2.2.1, a27.trans hsv.2.2.2.2⟩,
      hK', hF', hst', hcode'.trans hcdc⟩, a18.trans (h18.trans e18), a22.trans (h22.trans e22),
      g', live', bufs, spb, hA', hperm'.trans (List.Perm.append_left spb hperm), hSC', hbufs, fun b hb => ?_,
      by rw [hcost]; exact hhi', hcap'.trans (hcapc.trans hcap), hvec⟩
    have hnl : b ∉ lv := by
      rcases hfresh b hb with h | h
      · exact h
      · simp at h
    refine ⟨?_, fun _ => by rw [hcost]; exact hD b (hperm'.mem_iff.2 (List.mem_append_left _ hb)) hnl⟩
    by_cases ho : b ∈ own
    · exact .inr ho
    · exact .inl fun hl => hnl (hlv b hl ho)

set_option rv_sym.heap true in
/-- **Labels 47 to 57**: the placement's words stored at `sp + 80`, `stack_point`'s arguments loaded, its call; to
`I58` or the callee's stop. -/
theorem call47 (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) {j : Nat}
    {c : ColumnClaim} {pl : Model.PlacementRust} {R : Reg → Word} {M : MachineState}
    (hI : I47 env top R0 m0 cs claims l live own τ j c pl R M)
    (hstop : ∀ fr st r' m', r' .x10 = 2 →
      (¬ Room env.alloc τ (extendP l claims (memNat m0 (R0 .x10).toNat) cs.length) ∨ ExtendClaimsFail claims l) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ R M, I58 env top R0 m0 cs claims l live own τ j c pl R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 116, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 94, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  obtain ⟨hcj, hpl, hnf, hst, hs, h18, h22, h10⟩ := hI
  obtain ⟨h2, h8, h9, h19, h20, h21, hsv, hK, hF, hS, hcd⟩ := id hst
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have ht := F.room
  have hal := F.al
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hcj
  obtain ⟨pw, pa, -, -, -⟩ := F.plc hF (List.getElem?_eq_some_iff.1 hpl).1
  rw [← h10] at pw pa
  have pend := win_end pw
  have w8 : inWindow (R .x18 + 8#64) 8 = true := by rw [h18]; exact F.claimWin hj (by omega)
  have w16 : inWindow (R .x18 + 16#64) 8 = true := by rw [h18]; exact F.claimWin hj (by omega)
  obtain ⟨l8, lw, -⟩ := F.lay
  have le := win_end lw
  have wsl : inWindow (R .x20 + 168#64) 8 = true := by
    rw [h20]; exact win_sub lw (by rw [toNat_add_ofNat (k := 168) (by omega)]; omega)
      (by rw [toNat_add_ofNat (k := 168) (by omega)]; omega)
  have pe8 : (R .x10 + 8#64).toNat = (R .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have pe16 : (R .x10 + 16#64).toNat = (R .x10).toNat + 16 := toNat_add_ofNat (by omega)
  obtain ⟨-, -, hne⟩ := F.arr
  rcases hne with h0 | ⟨p8, pwa, -, -⟩
  · subst h0; simp at hj
  have pend' := win_end pwa
  have e18 : (R .x18).toNat = (m0.getMem (R0 .x11)).toNat + 48 * j := by rw [h18, toNat_add_ofNat (by omega)]
  have e18a : (R .x18 + 8#64).toNat = (R .x18).toNat + 8 := toNat_add_ofNat (by omega)
  have e18b : (R .x18 + 16#64).toNat = (R .x18).toNat + 16 := toNat_add_ofNat (by omega)
  have e168 : (R .x20 + 168#64).toNat = (R .x20).toNat + 168 := by
    rw [h20]; exact toNat_add_ofNat (k := 168) (by omega)
  rv_introT h2
  rv_symTH hp stop [115] with [hL]
  · exact win_sub pw (by omega) (by omega)
  · exact win_sub pw (by omega) (by omega)
  · exact w8
  · exact w16
  · exact wsl
  · exact callSP F ⟨hcj, hpl, hnf, hst, hs, h18, h22, h10⟩ hstop rfl rfl rfl rfl rfl rfl rfl rfl rfl hsv rfl rfl rfl
      rfl rfl hk

end Rv64mc.ProofF.Multilinear.ExtendClaims
