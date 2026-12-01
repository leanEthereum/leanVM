module

public import X86.Pilot.FoldDispCall

/-!
# `Lanes::fold`: `dispatch`'s precondition at the call

What `FoldDispFam` asks of the dispatch entry (`atD`), and `dispatch`'s precondition over `FoldDispFam.famB`
(`preD`): `dispatch`'s stack inside the entry's, apart from the inputs and the buffer; the ranges' chunks inside the
buffer, apart from the inputs (fresh bytes against the entry's data memory) and from each other; the tasks from
`New_call_33`'s contract.
-/

namespace X86.Pilot.FoldDisp

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.FoldDispWalks X86.Pilot.FoldDispVal X86.Pilot.FoldDispFam
open X86.Pilot.TransposeProg (ofNatT mapped_in fresh_none inN)
open X86.End (stackWin)

@[expose] public section

/-- With chunks, `self`'s lane buffer is not empty. -/
theorem vPos_of {m : MachineData} (hc : 0 < chunks m) : 0 < vNv (lwE m) := by
  have hnp : 0 < np m := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    unfold chunks tot at hc
    rw [h0, Nat.mul_zero] at hc
    omega
  have hc0 : 0 < (cntV m).toNat := by unfold np at hnp; omega
  unfold cntV at hc0
  rw [BitVec.toNat_udiv] at hc0
  by_cases hs : lwE m 0 = BitVec.allOnes 64
  · have hs' : stkv (lwE m) = true := by
      unfold stkv
      rw [hs, LanesCount.niche_eq]
      exact beq_self_eq_true _
    simp only [hs, ↓reduceIte] at hc0
    unfold vNv
    rw [hs']
    rcases Nat.eq_zero_or_pos (lwE m 24).toNat with h0 | h0
    · rw [h0, Nat.zero_div] at hc0; omega
    · simp only [↓reduceIte]; omega
  · have hs' : stkv (lwE m) = false := by
      unfold stkv
      rw [← LanesCount.niche_eq] at hs
      exact beq_eq_false_iff_ne.mpr hs
    simp only [hs, ↓reduceIte] at hc0
    unfold vNv
    rw [hs']
    rcases Nat.eq_zero_or_pos (lwE m 16).toNat with h0 | h0
    · rw [h0, Nat.zero_div] at hc0; omega
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega



section
variable [AllocModel] [XHostV] {D : Nat} {m d : MachineData} {p : BitVec 64}

/-- **What `FoldDispFam` asks at the call.** -/
theorem atD (h : Pre D m) (hA : AtCall D m p d) : FoldDispFam.At d := by
  have hN := nums h
  have hV := vals h hA
  have tb := hN.tb
  have ct := hN.ct
  have st8 := hN.st8
  have s8 := hN.s8
  have b32 := hN.b32
  have bH := hN.bHi
  have r8 := hN.r8
  obtain ⟨b0m, b0n, -, -, b0l, -, -, -, -⟩ := reg0 h
  have hk := hA.cfF.kept
  have b0nw := b0n
  unfold NoWrap at b0nw
  have hb : ∀ o, o < 384 → (B m + BitVec.ofNat 64 o).toNat = (B m).toNat + o := fun o ho ↦
    toNat_add_ofNat _ _ (by omega)
  have hown := hA.own
  have h128 : 128 * chunks m = 16 * tot m := by omega
  have fm : ∀ o n, o + n ≤ 384 → Mapped d.dmem (B m + BitVec.ofNat 64 o) n := fun o n h' ↦
    (b0m.shift h').of_kept hk
  have fn : ∀ o n, o + n ≤ 384 → 0 < n → NoWrap (B m + BitVec.ofNat 64 o) n := fun o n h' h0 ↦ b0n.shift h' h0
  have ap : ∀ (a : BitVec 64) (n : Nat), 0 < chunks m → 0 < n → Mapped m.dmem a n →
      Apart p (16 * tot m) a n := fun a n hc hn hm ↦
    apart_of_notIn (by omega) hn fun q hq hk' ↦ outNot hown (mapped_in hm hk') hq
  have apF : ∀ o n, 0 < chunks m → 0 < n → o + n ≤ 384 → Apart p (16 * tot m) (B m + BitVec.ofNat 64 o) n :=
    fun o n hc hn h' ↦ ap _ _ hc hn (b0m.shift h')
  have r0 := roW h hA h.rMap h.rNw h.rW h.rG (o := 0) (by decide)
  rw [BitVec.add_zero] at r0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hV.data]; exact fm 320 40 (by decide)
  · rw [hV.data]; exact fn 320 40 (by decide) (by decide)
  · rw [hV.sp]; exact fm 48 8 (by decide)
  · rw [hV.sp]; exact fn 48 8 (by decide) (by decide)
  · rw [hV.ln]; exact h.lMap.of_kept hk
  · rw [hV.ln]; exact h.lNw
  · rw [hV.sp, hV.ln]; exact frame_apart_out b0l b0n (by decide) (by decide)
  · rw [hV.al]; exact fm 64 128 (by decide)
  · rw [hV.al]; exact fn 64 128 (by decide) (by decide)
  · rw [hV.al, hb 64 (by decide)]; omega
  · rw [hV.be]; exact fm 192 128 (by decide)
  · rw [hV.be]; exact fn 192 128 (by decide) (by decide)
  · rw [hV.be, hb 192 (by decide)]; omega
  · rw [hV.v.1, hV.v.2]; exact h.vMap.of_kept hk
  · rw [hV.v.1, hV.v.2]; exact h.vNw
  · rw [hV.v.1, hV.v.2]; exact h.vX
  · rw [hV.v.2, hV.n]; exact vPos_of
  · exact h.xMap.of_kept hk
  · exact h.xNw
  · exact h.x8
  · exact h.rMap.of_kept hk
  · exact h.rNw
  · rw [r0]; exact h.r0
  · rw [roW h hA h.rMap h.rNw h.rW h.rG (by decide)]; exact h.r1
  · rw [hV.out, hV.n, h128]
    by_cases h0 : tot m = 0
    · rw [h0]; exact fun i hi ↦ absurd hi (by omega)
    · exact (hown h0).2.2.2.1
  · rw [hV.out, hV.n, h128]
    by_cases h0 : tot m = 0
    · rw [h0]; unfold NoWrap; have := p.isLt; omega
    · exact (hown h0).2.1
  · rw [hV.out, hV.n, h128, hV.data]; exact fun hc ↦ apF 320 40 (by omega) (by decide) (by decide)
  · rw [hV.out, hV.n, h128, hV.sp]; exact fun hc ↦ apF 48 8 (by omega) (by decide) (by decide)
  · rw [hV.out, hV.n, h128, hV.ln]; exact fun hc ↦ ap _ _ (by omega) (by decide) h.lMap
  · rw [hV.out, hV.n, h128, hV.al]; exact fun hc ↦ apF 64 128 (by omega) (by decide) (by decide)
  · rw [hV.out, hV.n, h128, hV.be]; exact fun hc ↦ apF 192 128 (by omega) (by decide) (by decide)
  · rw [hV.out, hV.n, h128, hV.v.1, hV.v.2]; exact fun hc ↦ ap _ _ (by omega) (vPos_of hc) h.vMap
  · rw [hV.out, hV.n, h128]; exact fun hc ↦ ap _ _ (by omega) (by decide) h.xMap
  · rw [hV.out, hV.n, h128]; exact fun hc ↦ ap _ _ (by omega) (by decide) h.rMap
  · rw [hV.n]; omega
  · rw [hV.S]; omega
  · rw [hV.S]; exact s8

/-- A range's chunks, from the buffer. -/
theorem outR (hA : Pre D m) (hC : AtCall D m p d) {s e : Nat} {q : BitVec 64} (h : famB.out d s e q) :
    e ≤ chunks m ∧ InRange (p + BitVec.ofNat 64 (128 * s)) (128 * (e - s)) q := by
  have hV := vals hA hC
  obtain ⟨h1, h2⟩ := h
  unfold rowQ at h2
  rw [hV.out] at h2
  rw [hV.n] at h1
  exact ⟨h1, h2⟩

/-- **`dispatch`'s precondition** at the call. -/
theorem preD (h : Pre D m) (hA : AtCall D m p d) (h33 : Spec (Labels.label taskL) NC33Model.Pre NC33Model.Post)
    (hc : callOf d = Labels.label taskL) : DispatchKit.Pre D famB d := by
  have hN := nums h
  have hV := vals h hA
  have tb := hN.tb
  have ct := hN.ct
  have zR := hN.zR
  have r8 := hN.r8
  have kN := hN.kN
  have bL := hN.bLo
  have bH := hN.bHi
  have b32 := hN.b32
  unfold Z at zR kN
  obtain ⟨b0m, b0n, -, -, -, -, -, -, -⟩ := reg0 h
  have b0nw := b0n
  unfold NoWrap at b0nw
  have hown := hA.own
  have hb : ∀ o, o < 384 → (B m + BitVec.ofNat 64 o).toNat = (B m).toNat + o := fun o ho ↦
    toNat_add_ofNat _ _ (by omega)
  have kN' : (K D m).toNat + (stack + D + 1824) = (rspOf m).toNat := by rw [kN]; exact Nat.sub_add_cancel zR
  clear kN
  have h24 : D + 1376 ≤ (B m + BitVec.ofNat 64 24).toNat := by rw [hb 24 (by decide)]; omega
  have hW' : (stackWin (D + 1376) d).toNat + (D + 1376) = (B m).toNat + 24 := by
    unfold stackWin
    rw [hA.rsp, toNat_below h24, Nat.sub_add_cancel h24, hb 24 (by decide)]
  obtain ⟨wm, -, -, -, wl, -, wv, wx, wr⟩ := sub h (b := stackWin (D + 1376) d) (n := D + 1384)
    (by omega) (by unfold Z; lia)
  unfold Apart at wl wv wx wr
  have lnw := h.lNw
  have vnw := h.vNw
  have xnw := h.xNw
  have rnw := h.rNw
  unfold NoWrap at lnw vnw xnw rnw
  have inpM : ∀ q, inp d q → (m.dmem.get? q).isSome := fun q hq ↦ by
    rcases hq with hq | hq | hq | hq | hq | hq | hq | hq
    · rw [hV.data] at hq; exact mapped_in (b0m.shift (o := 320) (n' := 40) (by decide)) hq
    · rw [hV.sp] at hq; exact mapped_in (b0m.shift (o := 48) (n' := 8) (by decide)) hq
    · rw [hV.ln] at hq; exact mapped_in h.lMap hq
    · rw [hV.al] at hq; exact mapped_in (b0m.shift (o := 64) (n' := 128) (by decide)) hq
    · rw [hV.be] at hq; exact mapped_in (b0m.shift (o := 192) (n' := 128) (by decide)) hq
    · rw [hV.v.1, hV.v.2] at hq; exact mapped_in h.vMap hq
    · exact mapped_in h.xMap hq
    · exact mapped_in h.rMap hq
  have pnw : 0 < chunks m → p.toNat + 128 * chunks m ≤ 2 ^ 64 := fun hc0 ↦ by
    have := (hown (by omega)).2.1
    unfold NoWrap at this
    omega
  have pS : ∀ s, s < chunks m → 0 < chunks m →
      (p + BitVec.ofNat 64 (128 * s)).toNat = p.toNat + 128 * s := fun s hs hc0 ↦ by
    have := pnw hc0
    have : 128 * s < 128 * chunks m := Nat.mul_lt_mul_of_pos_left hs (by decide)
    exact toNat_add_ofNat _ _ (by omega)
  have out0 : ∀ q, famB.out d 0 (nOf d) q → InRange p (16 * tot m) q := fun q hq ↦ by
    obtain ⟨-, h2⟩ := outR h hA hq
    rw [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, hV.n] at h2
    rwa [show 16 * tot m = 128 * chunks m by omega]
  have hstk : StackOk d (D + famB.S) := by
    show StackOk d (D + 1376)
    refine ⟨by rw [hA.rsp, hb 24 (by decide)]; omega, by rw [hA.rsp, hb 24 (by decide)]; omega, wm.of_kept hA.cfF.kept⟩
  refine ⟨hstk, by rw [hA.rsp, hb 24 (by decide)]; omega, hA.df, fun q hq hx ↦ ?_, fun s e q hs he hq ↦ ?_,
    fun s1 e1 s2 e2 q h1 hle h2 he2 r1 r2 ↦ ?_, tasks h33 hc (atD h hA)⟩
  · -- The window misses the inputs and the outputs.
    change InRange (stackWin (D + 1376) d) (D + 1376 + 8) q at hq
    have hq1 := inN (by lia) hq
    rcases hx with hx | hx
    · rcases hx with hx | hx | hx | hx | hx | hx | hx | hx
      · rw [hV.data] at hx
        have := inN (by rw [hb 320 (by decide)]; omega) hx
        rw [hb 320 (by decide)] at this
        omega
      · rw [hV.sp] at hx
        have := inN (by rw [hb 48 (by decide)]; omega) hx
        rw [hb 48 (by decide)] at this
        omega
      · rw [hV.ln] at hx
        have := inN lnw hx
        omega
      · rw [hV.al] at hx
        have := inN (by rw [hb 64 (by decide)]; omega) hx
        rw [hb 64 (by decide)] at this
        omega
      · rw [hV.be] at hx
        have := inN (by rw [hb 192 (by decide)]; omega) hx
        rw [hb 192 (by decide)] at this
        omega
      · rw [hV.v.1, hV.v.2] at hx
        have := inN vnw hx
        omega
      · have := inN xnw hx
        omega
      · have := inN rnw hx
        omega
    · exact outNot hown (mapped_in wm hq) (out0 q hx)
  · -- A range's chunks inside the buffer, apart from the inputs.
    obtain ⟨-, h2⟩ := outR h hA hq
    have hn : 0 < chunks m := by rw [hV.n] at he; omega
    have hin : InRange p (128 * chunks m) q := h2.widen0 (by
      have : 128 * s + 128 * (e - s) = 128 * e := by omega
      have : 128 * e ≤ 128 * chunks m := Nat.mul_le_mul_left _ (by rw [hV.n] at he; exact he)
      omega) (by unfold NoWrap; exact pnw hn)
    refine ⟨⟨Nat.le_refl _, ?_⟩, fun hi ↦ outNot hown (inpM q hi)
      (by rwa [show 16 * tot m = 128 * chunks m by omega])⟩
    unfold rowQ
    rw [hV.out, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, hV.n]
    exact hin
  · -- Two ranges apart.
    obtain ⟨he1, q1⟩ := outR h hA r1
    obtain ⟨he2', q2⟩ := outR h hA r2
    have hn : 0 < chunks m := by omega
    have := pnw hn
    have m1 : 128 * e1 ≤ 128 * chunks m := Nat.mul_le_mul_left _ he1
    have m2 : 128 * e2 ≤ 128 * chunks m := Nat.mul_le_mul_left _ he2'
    have m3 : 128 * e1 ≤ 128 * s2 := Nat.mul_le_mul_left _ hle
    have q1' := inN (by rw [pS s1 (by omega) hn]; omega) q1
    have q2' := inN (by rw [pS s2 (by omega) hn]; omega) q2
    rw [pS s1 (by omega) hn] at q1'
    rw [pS s2 (by omega) hn] at q2'
    omega

end

end

end X86.Pilot.FoldDisp
