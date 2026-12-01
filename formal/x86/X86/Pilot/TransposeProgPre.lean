module

public import X86.Pilot.TransposeProgDisp

/-!
# `Folded::transpose`: `dispatch`'s precondition at the call

Over the bounded family (`TransposeDispatch.famB`): `dispatch`'s stack inside the entry's, apart from the closure,
the cells, `v` and the buffer; the ranges' chunks inside the buffer, apart from the inputs (fresh bytes against the
entry's data memory) and from each other; the tasks from `New_call_32`'s contract.
-/

namespace X86.Pilot.TransposeProg

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.TransposeProgWalks X86.Pilot.TransposeDispatch
open X86.End (stackWin)

@[expose] public section

theorem inN {a q : BitVec 64} {n : Nat} (hn : a.toNat + n ≤ 2 ^ 64) (h : InRange a n q) :
    a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + n := (inRange_iff hn).mp h

section
variable [AllocModel] [XHostV] {D : Nat} {m d : MachineData} {p : BitVec 64}

/-- A range's chunks, from the buffer. -/
theorem outR (hA : Pre D m) (hC : AtCall D m p d) {s e : Nat} {q : BitVec 64} (h : famB.out d s e q) :
    e ≤ chunks m ∧ InRange (p + BitVec.ofNat 64 (128 * s)) (128 * (e - s)) q := by
  have hV := vals hA hC
  obtain ⟨h1, h2⟩ := h
  unfold rowA at h2
  rw [hV.outP] at h2
  rw [hV.n] at h1
  exact ⟨h1, h2⟩

/-- **`dispatch`'s precondition** at the call, over the bounded family. -/
theorem preD (h : Pre D m) (hA : AtCall D m p d) (h32 : Spec (Labels.label taskL) NC32.Pre NC32.Post)
    (hc : callOf d = Labels.label taskL) : DispatchKit.Pre D famB d := by
  have hN := nums h
  have hV := vals h hA
  have tb := hN.tb
  have ct := hN.ct
  have bN := hN.bN
  have zR := hN.zR
  have r8 := hN.r8
  have kN := hN.kN
  have sb := hN.sb
  unfold Z at zR kN
  obtain ⟨b0m, b0n, -, -, -⟩ := reg0 h
  have hk := hA.cf.kept
  have hown := hA.own
  have hb : ∀ o, o < 136 → (B0 m + BitVec.ofNat 64 o).toNat = (B0 m).toNat + o := fun o ho ↦
    toNat_add_ofNat _ _ (by omega)
  have hW : (stackWin (D + 320) d).toNat = (B0 m).toNat - (D + 320) := by
    unfold stackWin
    rw [hA.rsp]
    exact toNat_below (by omega)
  obtain ⟨wm, -, -, -, wS⟩ := sub h (b := stackWin (D + 320) d) (n := D + 328)
    (by rw [kN, hW, bN]; omega_only [zR]) (by rw [hW, kN, bN]; unfold Z; omega_only [zR])
  have sW := wS
  unfold Apart at sW
  have inpM : ∀ q, inp d q → (m.dmem.get? q).isSome := fun q hq ↦ by
    rcases hq with hq | hq | hq | hq | hq
    · rw [hV.data] at hq; exact mapped_in (b0m.shift (o := 32) (n' := 48) (by decide)) hq
    · rw [hV.wP] at hq; exact mapped_in (b0m.shift (o := 16) (n' := 8) (by decide)) hq
    · rw [hV.hP] at hq; exact mapped_in (b0m.shift (o := 8) (n' := 8) (by decide)) hq
    · rw [hV.nP] at hq; exact mapped_in (b0m.shift (o := 24) (n' := 8) (by decide)) hq
    · rw [hV.srcP, hV.sLen] at hq; exact mapped_in h.sMap hq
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
  have hstk : StackOk d (D + 320) := ⟨by rw [hA.rsp]; omega, by rw [hA.rsp]; omega, wm.of_kept hk⟩
  refine ⟨hstk, by rw [hA.rsp]; have := h.al; omega, hA.df, fun q hq hx ↦ ?_, fun s e q hs he hq ↦ ?_,
    fun s1 e1 s2 e2 q _ hle _ _ h1 h2 ↦ ?_, tasksB h32 hc (atD h hA)⟩
  · -- The window misses the inputs and the outputs.
    change InRange (stackWin (D + 320) d) (D + 320 + 8) q at hq
    have hq1 := inN (by rw [hW]; omega_only [bN, zR, r8]) hq
    rw [hW] at hq1
    rcases hx with hx | hx
    · rcases hx with hx | hx | hx | hx | hx
      · rw [hV.data] at hx
        have := inN (by rw [hb 32 (by decide)]; omega) hx
        rw [hb 32 (by decide)] at this
        omega
      · rw [hV.wP] at hx
        have := inN (by rw [hb 16 (by decide)]; omega) hx
        rw [hb 16 (by decide)] at this
        omega
      · rw [hV.hP] at hx
        have := inN (by rw [hb 8 (by decide)]; omega) hx
        rw [hb 8 (by decide)] at this
        omega
      · rw [hV.nP] at hx
        have := inN (by rw [hb 24 (by decide)]; omega) hx
        rw [hb 24 (by decide)] at this
        omega
      · rw [hV.srcP, hV.sLen] at hx
        have := inN sb hx
        rw [hW] at sW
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
    unfold rowA
    rw [hV.outP, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, hV.n]
    exact hin
  · -- Two ranges apart.
    obtain ⟨he1, r1⟩ := outR h hA h1
    obtain ⟨he2, r2⟩ := outR h hA h2
    rcases Nat.lt_or_ge s1 e1 with c1 | c1
    · rcases Nat.lt_or_ge s2 e2 with c2 | c2
      · have hn : 0 < chunks m := by omega
        have := pnw hn
        have m1 : 128 * e1 ≤ 128 * chunks m := Nat.mul_le_mul_left _ he1
        have m2 : 128 * e2 ≤ 128 * chunks m := Nat.mul_le_mul_left _ he2
        have m3 : 128 * e1 ≤ 128 * s2 := Nat.mul_le_mul_left _ hle
        have q1 := inN (by rw [pS s1 (by omega) hn]; omega) r1
        have q2 := inN (by rw [pS s2 (by omega) hn]; omega) r2
        rw [pS s1 (by omega) hn] at q1
        rw [pS s2 (by omega) hn] at q2
        omega
      · unfold InRange at r2
        omega
    · unfold InRange at r1
      omega

end

end

end X86.Pilot.TransposeProg
