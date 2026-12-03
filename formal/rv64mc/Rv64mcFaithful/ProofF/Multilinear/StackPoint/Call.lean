/-
  Rv64mcFaithful.ProofF.Multilinear.StackPoint.Call

  **The call of `concat`** (label 70) on the two slices the code stored at `sp` (the point, then the selector point
  at `q`, empty when `d = 0`), entered with the blocks `lv1` in use and the top at most `τ1 = τ + allocP (16 d)`:
  `ConcatSliceEC` through `ContractTH.call`, its `Pre` from `StackPointPre` (the point's `OffFree`, the slot's
  `SretOk`), the frame's slices and the environment (the stack lies above the heap and the allocator's static), its
  stop the caller's (`HeapStop.mono`), its post `I71`.

  ## Main results

  * `callC`
-/

import Rv64mcFaithful.ProofF.Multilinear.StackPoint.Cut

namespace Rv64mc.ProofF.Multilinear.StackPoint

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.ProofF.Shared.Contracts (stackPointP StackPointPre ESliceH)
open Rv64mc.ProofF.Multilinear.EqAbove (eslice_frame kept_not)
open Rv64mc.GenF.Verifier.Multilinear.Placement.StackPoint (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needE : Nat} {top : Word}
  {m0 : MachineState} {live : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

/-- Two slices' lengths summed as `concat`'s peak reads them. -/
theorem sum2 (f : Nat → Nat) : ((List.range 2).map f).sum = f 0 + f 1 := by
  simp [List.range_succ]

/-- An address `t + c + o` folded to `t + e`. -/
theorem addr3 (t c o₁ o₂ e : Word) (h : c + o₁ + o₂ = e) : t + c + o₁ + o₂ = t + e := by
  rw [← h, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]

/-- An address `t + c + o` folded to `t + e`. -/
theorem addr2 (t c o e : Word) (h : c + o = e) : t + c + o = t + e := by
  rw [← h, BitVec.add_assoc]

/-- **The frame's slot words** below the saved registers. -/
theorem w4 {top c : Word} {k : Nat} (ht : 112 ≤ top.toNat) (hc : c.toNat + k = 2 ^ 64) (h1 : 80 < k)
    (h2 : k ≤ 112) : top.toNat - 112 ≤ (top + c).toNat ∧ (top + c).toNat < top.toNat - 80 := by
  rw [toNat_neg hc (by omega)]; omega

/-- **Label 70, the call of `concat`**: the slices `[point, selector point]` at `sp`, the selector point at `q`, its
`d` coordinates in `lv1`'s last block or empty; to label 71 (`I71`) or `concat`'s stop. -/
theorem callC (F : Fx env p i L needE top m0) {regs : Reg → Word} {τ : Nat} {pl : Model.PlacementRust}
    {pt : List E} {stackLog : Nat} (h2r : regs .x2 = top)
    (hpre : StackPointPre env pl pt stackLog live [] τ regs m0)
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (stackPointP pt.length (stackLog - pl.variableCount)) regs m0 r'
      m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    {lv1 : List Hole} {τ1 : Nat} {q a16 a24 : Word} {R : Reg → Word} {M : MachineState}
    (hS : St env L top live (fun _ _ _ => False) pl regs m0 R M)
    (h1 : R .x1 = L.s2.hi) (h10 : R .x10 = regs .x10) (h11 : R .x11 = top + 0xffffffffffffff90#64)
    (h12 : R .x12 = 2#64) (h8 : R .x8 = q) (h20 : R .x20 = BitVec.ofNat 64 (stackLog - pl.variableCount))
    (ha16 : a16 = q) (ha24 : a24 = BitVec.ofNat 64 (stackLog - pl.variableCount))
    (hd : 16 * (stackLog - pl.variableCount) < 2 ^ 32) (hlv : ∀ b ∈ live, b ∈ lv1)
    (hA : ∃ g, AllocAt env.alloc M g lv1 ∧ g.list.hi ≤ τ1)
    (hτ1 : τ1 = τ + allocP (16 * (stackLog - pl.variableCount)))
    (hsel : ESliceH env (top + 0xffffffffffffff90#64) q (BitVec.ofNat 64 (stackLog - pl.variableCount))
      (Model.selectorPointRust (pl.index >>> (pl.variableCount % 64)) (stackLog - pl.variableCount)) M)
    (hselLo : stackLog - pl.variableCount = 0 ∨ q.toNat + 16 * (stackLog - pl.variableCount) ≤ env.stackLimit.toNat)
    (hselOk : stackLog - pl.variableCount = 0 ∨
      (Rv64mc.Spec.Transcript.Apart q (16 * (stackLog - pl.variableCount)) (regs .x10) 24 ∧
        OffFree env lv1 q (16 * (stackLog - pl.variableCount))))
    (hk : ∀ R' M', I71 env L top live pl pt stackLog regs m0 lv1 τ1 q R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 142, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 141, ret, top⟩ :: rest, R,
      (((M.setMem (top + 0xffffffffffffff90#64) (regs .x12)).setMem (top + 0xffffffffffffff98#64)
        (regs .x13)).setMem (top + 0xffffffffffffffa0#64) a16).setMem (top + 0xffffffffffffffa8#64) a24⟩ := by
  rw [ha16, ha24]
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hal := F.al
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hW
  obtain ⟨-, hslot, -, -, -, -, hsl, hkpt, hoff, -, -, -, -, hapt⟩ := hpre
  obtain ⟨h2, h19, h21, h9, hsv, hkeep, hF, hSt, hcode⟩ := id hS
  obtain ⟨g, hAg, hτg⟩ := hA
  have e90 : (top + 0xffffffffffffff90#64).toNat = top.toNat - 112 := toNat_neg rfl (by omega)
  have hlS : (Model.selectorPointRust (pl.index >>> (pl.variableCount % 64)) (stackLog - pl.variableCount)).length =
      stackLog - pl.variableCount := by simp [Model.selectorPointRust]
  have hn : 16 * pt.length ≤ 0xc0000000 := by
    rcases hsl.2.2 with h | ⟨-, h, -⟩
    · simp [h]
    · rw [inWindow_iff] at h; simp only [GenF.Layouts.E.byteSize] at h; omega
  have hn13 : (regs .x13).toNat = pt.length := by rw [hsl.1, BitVec.toNat_ofNat]; omega
  have hdn : (BitVec.ofNat 64 (stackLog - pl.variableCount)).toNat = stackLog - pl.variableCount := by
    rw [BitVec.toNat_ofNat]; omega
  -- the four stores
  have hF4 : FrameW (fun a => top.toNat - 112 ≤ a.toNat ∧ a.toNat < top.toNat - 80) M
      ((((M.setMem (top + 0xffffffffffffff90#64) (regs .x12)).setMem (top + 0xffffffffffffff98#64)
        (regs .x13)).setMem (top + 0xffffffffffffffa0#64) q).setMem (top + 0xffffffffffffffa8#64)
          (BitVec.ofNat 64 (stackLog - pl.variableCount))) :=
    ((((FrameW.refl _ M).setMem (w4 (k := 112) (by omega) rfl (by omega) (by omega))).setMem
      (w4 (k := 104) (by omega) rfl (by omega) (by omega))).setMem
        (w4 (k := 96) (by omega) rfl (by omega) (by omega))).setMem (w4 (k := 88) (by omega) rfl (by omega) (by omega))
  generalize hMc : (((M.setMem (top + 0xffffffffffffff90#64) (regs .x12)).setMem (top + 0xffffffffffffff98#64)
        (regs .x13)).setMem (top + 0xffffffffffffffa0#64) q).setMem (top + 0xffffffffffffffa8#64)
          (BitVec.ofNat 64 (stackLog - pl.variableCount)) = Mc at hF4 ⊢
  have hr0 : Mc.getMem (top + 0xffffffffffffff90#64) = regs .x12 := by
    rw [← hMc]; simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  have hr8 : Mc.getMem (top + 0xffffffffffffff98#64) = regs .x13 := by
    rw [← hMc]; simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  have hr16 : Mc.getMem (top + 0xffffffffffffffa0#64) = q := by
    rw [← hMc]; simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  have hr24 : Mc.getMem (top + 0xffffffffffffffa8#64) = BitVec.ofNat 64 (stackLog - pl.variableCount) := by
    rw [← hMc]; simp (disch := decide) only [MachineState.getMem_setMem_eq]
  have hcodeC : Mc.code = M.code := by rw [← hMc]; simp only [MachineState.code_setMem]
  have hStC : env.Static Mc := by
    rw [← hMc]
    rv_staticTH
  have hSc := St.stk hS h2r (by omega) hF4 (fun a h => ⟨by omega, h.2⟩) hcodeC hStC h2 h19 h21 h9 hsv
  obtain ⟨-, -, -, -, -, hkeepC, hFC, -, hcodeC0⟩ := id hSc
  have hAc : AllocAt env.alloc Mc g lv1 := allocAt_keep hAg hF4 fun a h => ⟨by omega, by omega⟩
  have hpt : ESliceH env (top + 0xffffffffffffff90#64) (regs .x12) (regs .x13) pt Mc :=
    eslice_frame hsl hFC (kept_not hkpt) (by rw [e90, h2r]; omega)
  have hselC : ESliceH env (top + 0xffffffffffffff90#64) q (BitVec.ofNat 64 (stackLog - pl.variableCount))
      (Model.selectorPointRust (pl.index >>> (pl.variableCount % 64)) (stackLog - pl.variableCount)) Mc :=
    eslice_frame hsel hF4 (fun a h1 h2 hw => by rw [hlS] at h2; rcases hselLo with h0 | h0 <;> omega) le_rfl
  -- the concatenation's size
  have hPv : ∀ v : Word, allocP (eB * ((List.range (updReg R .x1 v .x12).toNat).map fun k =>
      (Mc.getMem (updReg R .x1 v .x11 + BitVec.ofNat 64 (sliceB * k + sliceLen))).toNat).sum) =
      allocP (16 * (pt.length + (stackLog - pl.variableCount))) := fun v => by
    have u11 : updReg R .x1 v .x11 = R .x11 := rfl
    have u12 : updReg R .x1 v .x12 = R .x12 := rfl
    rw [u11, u12, h11, h12, show (2#64 : Word).toNat = 2 from rfl, sum2]
    have a8 : top + 0xffffffffffffff90#64 + BitVec.ofNat 64 (sliceB * 0 + sliceLen) = top + 0xffffffffffffff98#64 :=
      addr2 _ _ _ _ (by decide)
    have a24 : top + 0xffffffffffffff90#64 + BitVec.ofNat 64 (sliceB * 1 + sliceLen) =
        top + 0xffffffffffffffa8#64 := addr2 _ _ _ _ (by decide)
    rw [a8, a24, hr8, hr24, hn13, hdn]
  have hflat : [pt, Model.selectorPointRust (pl.index >>> (pl.variableCount % 64))
      (stackLog - pl.variableCount)].flatten = pl.stackPoint pt stackLog := by simp [Model.PlacementRust.stackPoint]
  refine ContractTH.call (F.hC [pt, Model.selectorPointRust (pl.index >>> (pl.variableCount % 64))
    (stackLog - pl.variableCount)]) (live := lv1) (own := []) (τ := τ1) hp rfl
    (callee_site hL.concat hL.s2 h1) (by rw [h2, e90]; omega) hStC (by rw [h2, e90]; omega)
    ((hW.after (hcodeC.trans hcode)).callee (by rw [h2, e90]; omega)) hAc (by simp) hτg ?_ ?_ ?_
  · -- `ConcatSliceEC`'s `Pre`
    have u2 : updReg R .x1 (L.base + 284#64) .x2 = R .x2 := rfl
    have u10 : updReg R .x1 (L.base + 284#64) .x10 = R .x10 := rfl
    have u11 : updReg R .x1 (L.base + 284#64) .x11 = R .x11 := rfl
    have u12 : updReg R .x1 (L.base + 284#64) .x12 = R .x12 := rfl
    obtain ⟨sal, -, hs⟩ := hslot
    have hsb : top.toNat ≤ (regs .x10).toNat ∨ (regs .x10).toNat + 24 ≤ env.alloc.top := by
      rcases hs with ⟨hs1, -⟩ | ⟨b, hb, -, -, hb2⟩
      · rw [h2r] at hs1; exact .inl hs1
      · obtain ⟨-, bb2, -⟩ := allocAt_block hAc (hlv b hb)
        simp only [Hole.stop, GenF.Layouts.Vec.byteSize] at hb2
        exact .inr (by omega)
    have hsr : SretOk env lv1 (updReg R .x1 (L.base + 284#64)) := by
      unfold SretOk
      rw [u2, u10, h2, h10]
      rcases hs with ⟨hs1, hs2⟩ | ⟨b, hb, -, hb1, hb2⟩
      · rw [h2r] at hs1
        simp only [GenF.Layouts.Vec.byteSize] at hs2
        exact ⟨.inr (.inl ⟨by omega, by simp only [vecB, GenF.Layouts.Vec.byteSize]; omega⟩), sal,
          .inr (.inl ⟨.inr (by omega), .inr (by omega)⟩)⟩
      · obtain ⟨bb1, bb2, -⟩ := allocAt_block hAc (hlv b hb)
        simp only [Hole.stop, GenF.Layouts.Vec.byteSize] at hb2
        exact ⟨.inr (.inr ⟨by omega, by simp only [vecB, GenF.Layouts.Vec.byteSize]; omega⟩), sal,
          .inr (.inr ⟨b, hlv b hb, hb1, by simp only [vecB, GenF.Layouts.Vec.byteSize]; omega⟩)⟩
    clear hs
    refine ⟨rfl, List.cons_ne_nil _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [u11, h11]; omega
    · rw [u12, h12]; rfl
    · rw [u2, u11, h2, h11]
      refine .inr ⟨?_, .inr ?_⟩
      · rw [inWindow_iff, BitVec.toNat_ofNat]
        simp only [List.length_cons, List.length_nil, sliceB, GenF.Layouts.SliceE.byteSize]
        omega
      · omega
    · rw [u11, h11]
      exact .inr (.inl ⟨.inr (by omega), .inr (by omega)⟩)
    · intro k hk
      rcases k with _ | _ | k
      · simp only [List.getElem_cons_zero]
        have ea : top + 0xffffffffffffff90#64 + BitVec.ofNat 64 (sliceB * 0) = top + 0xffffffffffffff90#64 :=
          addr2 _ _ _ _ (by decide)
        have eb : top + 0xffffffffffffff90#64 + BitVec.ofNat 64 (sliceB * 0) +
            BitVec.ofNat 64 GenF.Layouts.SliceE.ptr = top + 0xffffffffffffff90#64 := addr3 _ _ _ _ _ (by decide)
        have ec : top + 0xffffffffffffff90#64 + BitVec.ofNat 64 (sliceB * 0) + BitVec.ofNat 64 sliceLen =
            top + 0xffffffffffffff98#64 := addr3 _ _ _ _ _ (by decide)
        refine ⟨?_, ?_⟩
        · unfold SliceEAt; rw [u2, u11, h2, h11, eb, ec, hr0, hr8]; exact hpt
        · rw [u11, u10, h11, h10, ea, hr0]
          rcases hapt with h | h
          · exact .inl h
          rcases hoff with h' | h'
          · exact .inl h'
          refine .inr ⟨?_, offFree_mono h' hlv⟩
          unfold Rv64mc.Spec.Transcript.Apart
          simp only [eB, vecB, GenF.Layouts.Vec.byteSize, GenF.Layouts.E.byteSize] at h ⊢
          omega
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        have ea : top + 0xffffffffffffff90#64 + BitVec.ofNat 64 (sliceB * (0 + 1)) = top + 0xffffffffffffffa0#64 :=
          addr2 _ _ _ _ (by decide)
        have eb : top + 0xffffffffffffff90#64 + BitVec.ofNat 64 (sliceB * (0 + 1)) +
            BitVec.ofNat 64 GenF.Layouts.SliceE.ptr = top + 0xffffffffffffffa0#64 := addr3 _ _ _ _ _ (by decide)
        have ec : top + 0xffffffffffffff90#64 + BitVec.ofNat 64 (sliceB * (0 + 1)) + BitVec.ofNat 64 sliceLen =
            top + 0xffffffffffffffa8#64 := addr3 _ _ _ _ _ (by decide)
        refine ⟨?_, ?_⟩
        · unfold SliceEAt; rw [u2, u11, h2, h11, eb, ec, hr16, hr24]; exact hselC
        · rw [u11, u10, h11, h10, ea, hr16]
          rcases hselOk with h0 | ⟨hap, hof⟩
          · exact .inl (List.eq_nil_of_length_eq_zero (by rw [hlS]; exact h0))
          · exact .inr ⟨by rw [hlS]; exact hap, by rw [hlS]; exact hof⟩
      · exact absurd hk (by simp)
    · exact hsr
    · rw [u10, u11, h10, h11]
      unfold Rv64mc.Spec.Transcript.Apart
      simp only [List.length_cons, List.length_nil, sliceB, vecB, GenF.Layouts.SliceE.byteSize,
        GenF.Layouts.Vec.byteSize]
      omega
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append, hlS, eB,
        GenF.Layouts.E.byteSize]
      omega
  · -- its stop is the caller's
    intro fr st r' m' ⟨h10', hr⟩
    refine hstop fr st r' m' ⟨h10', fun hroom => hr ?_⟩
    rw [hPv]
    unfold Room at hroom ⊢
    unfold stackPointP at hroom
    simp only [GenF.Layouts.E.byteSize] at hroom
    omega
  · -- the state after the call
    intro r' m' g' live' hA' hrel ⟨bufs, hperm, hfresh, hvec⟩ habi hfr' hst' hcode'
    have u2 : updReg R .x1 (L.base + 284#64) .x2 = R .x2 := rfl
    have u8 : updReg R .x1 (L.base + 284#64) .x8 = R .x8 := rfl
    have u9 : updReg R .x1 (L.base + 284#64) .x9 = R .x9 := rfl
    have u10 : updReg R .x1 (L.base + 284#64) .x10 = R .x10 := rfl
    have u19 : updReg R .x1 (L.base + 284#64) .x19 = R .x19 := rfl
    have u20 : updReg R .x1 (L.base + 284#64) .x20 = R .x20 := rfl
    have u21 : updReg R .x1 (L.base + 284#64) .x21 = R .x21 := rfl
    have u25 : updReg R .x1 (L.base + 284#64) .x25 = R .x25 := rfl
    have u26 : updReg R .x1 (L.base + 284#64) .x26 = R .x26 := rfl
    have u27 : updReg R .x1 (L.base + 284#64) .x27 = R .x27 := rfl
    obtain ⟨a2, a8, a9, -, a19, a20, a21, -, -, -, a25, a26, a27⟩ := habi
    obtain ⟨-, -, hs⟩ := hslot
    have hsb : top.toNat ≤ (regs .x10).toNat ∨ (regs .x10).toNat + 24 ≤ env.alloc.top := by
      rcases hs with ⟨hs1, -⟩ | ⟨b, hb, -, -, hb2⟩
      · rw [h2r] at hs1; exact .inl hs1
      · obtain ⟨-, bb2, -⟩ := allocAt_block hAc (hlv b hb)
        simp only [Hole.stop, GenF.Layouts.Vec.byteSize] at hb2
        exact .inr (by omega)
    clear hs
    rw [u10, h10, hflat] at hvec
    have hD := hrel.2
    rw [hPv] at hD
    refine hk r' m' ⟨⟨by rw [a2, h2], by rw [a19, u19, h19], by rw [a21, u21, h21], by rw [a9, u9, h9],
      ⟨by rw [a25, u25, hsv.1], by rw [a26, u26, hsv.2.1], by rw [a27, u27, hsv.2.2]⟩, ?_, ?_, hst',
        hcode'.trans hcodeC0⟩, by rw [a8, u8, h8], by rw [a20, u20, h20], g', live', bufs, hA', hperm,
      fun b hb => ⟨hfresh b hb, hD b (hperm.mem_iff.2 (List.mem_append_left _ hb)) (hfresh b hb)⟩, hvec⟩
    · refine keep_frame hkeepC hfr' (by omega) fun a h => ?_
      rcases h with h | h | h | ⟨-, h1, -⟩
      · rw [u2, h2] at h; exact .inl (by omega)
      · rw [u10, h10] at h; simp only [vecB, GenF.Layouts.Vec.byteSize] at h; omega
      · exact .inl (by omega)
      · exact .inl (by omega)
    · refine FrameW.trans (hFC.mono fun a h => heapW_slot h) hfr' fun a h => ?_
      rcases h with h | h | h | ⟨h1, h3, hpr⟩
      · rw [u2, h2] at h; exact .inl ⟨h.1, by rw [h2r]; omega⟩
      · rw [u10, h10] at h; exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr ⟨h1, h3, fun ⟨b, hb, hbo, hm⟩ => hpr ⟨b, hlv b hb, hbo, hm⟩⟩))

end Rv64mc.ProofF.Multilinear.StackPoint
