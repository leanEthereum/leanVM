module

public import X86.Pilot.StackOpenHeadPs
public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open_f2283302
public import X86.Sym

/-!
# `stack_open::open`'s head: the stack's geometry, and what every cut keeps through a callee

The walks' region 0 is `G m`, 32 bytes below the body's RSP `B m`, 5456 bytes up to the return address's end; it lies
in the precondition's stack (`Stack K m`), so it is data memory, does not wrap and misses the registry (`stackPart`).
A step that writes only bytes outside `PsBytes`, the prover state's 280 and the entry's data memory keeps the prover
state (`ps_keep`) and its vectors (`psOk_keep`).
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The walks' region 0: 32 bytes below the body's RSP. -/
def G (m : MachineData) : BitVec 64 := R 5448 m

omit [XHostV] in
theorem stack_eq (K : Nat) (m : MachineData) : Stack K m = (W (5464 + K) m, stack + 5472 + K) := by
  unfold Stack FR
  rw [show 5416 + 48 + K = 5464 + K by omega, show stack + 5416 + 48 + K + 8 = stack + 5472 + K by omega]

/-- **The stack as numbers.** -/
theorem geo {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) :
    (B m).toNat = (rspOf m).toNat - 5416 ∧ (G m).toNat = (rspOf m).toNat - 5448 ∧
      (Stack K m).1.toNat = (rspOf m).toNat - (stack + 5464 + K) ∧ (Stack K m).2 = stack + 5472 + K ∧
      stack + 5464 + K ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have hs := hpre.stk
  simp only [FR] at hs
  obtain ⟨hW, -⟩ := hs.nat
  have h0 := hs.sp
  have hn := hs.wNw
  unfold NoWrap at hn
  rw [stack_eq]
  refine ⟨toNat_below (by unfold FR; omega), toNat_below (by omega), ?_, rfl, by omega, by omega⟩
  show (W (5464 + K) m).toNat = _
  rw [show 5464 + K = 5416 + 48 + K by omega, hW]
  omega

/-- **A part of the stack**: data memory at the entry, not wrapping, apart from the registry. -/
theorem stackPart {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {b : BitVec 64} {n : Nat}
    (h1 : (rspOf m).toNat - (stack + 5464 + K) ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m).toNat + 8) :
    Mapped m.dmem b n ∧ NoWrap b n ∧ Apart b n base size := by
  have hs := hpre.stk
  simp only [FR] at hs
  obtain ⟨hW, -⟩ := hs.nat
  have g := hs.wG
  have w0 := hs.wNw
  have h0 := hs.sp
  unfold NoWrap at w0
  unfold Apart at g
  obtain ⟨hm, hn⟩ := part_ok hs.wMap hs.wNw (Kept.refl _) (b := b) (n := n) (by omega) (by omega)
  exact ⟨hm, hn, by unfold Apart; omega⟩

/-- A byte of a part of the stack is in `Stack`. -/
theorem stack_in {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {b q : BitVec 64} {n : Nat}
    (h1 : (rspOf m).toNat - (stack + 5464 + K) ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m).toNat + 8)
    (h : InRange b n q) : InRange (Stack K m).1 (Stack K m).2 q := by
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨-, hn, -⟩ := stackPart hpre h1 h2
  rw [inRange_iff hn] at h
  rw [inRange_iff (by rw [hS1, hS2]; omega), hS1, hS2]
  omega

/-- A frame address from region 0. -/
theorem aG {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) (o : Nat) :
    at' (B m) o = G m + BitVec.ofNat 64 (32 + o) := by
  obtain ⟨hB, hG, -, -, h0, h8⟩ := geo hpre
  have e : B m = G m + BitVec.ofNat 64 32 :=
    BitVec.eq_of_toNat_eq (by rw [hB, toNat_add_ofNat _ _ (by omega), hG]; omega)
  rw [e]
  show G m + BitVec.ofNat 64 32 + BitVec.ofNat 64 o = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ## The prover state through a step -/

/-- **The prover state kept**: a step whose writes miss the bytes `Pre` keeps apart (the stack, the registry, the
entry's data memory) keeps every byte `psOf` reads. -/
theorem ps_keep {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {d : DataMem} {X : BitVec 64 → Prop}
    (hf : SameOutside m.dmem d X)
    (hX : ∀ q, X q → InRange (Stack K m).1 (Stack K m).2 q ∨ InRange base size q ∨ m.dmem.get? q = none) :
    ∀ q, PsBytes m.dmem (psP m) q → d.get? q = m.dmem.get? q := fun q hq => hf q fun hx => by
  obtain ⟨hs, hnS, hnG⟩ := hpre.psR q hq
  rcases hX q hx with h | h | h
  · exact hnS h
  · exact hnG h
  · rw [h] at hs; exact absurd hs (by decide)

omit [XHostV] in
/-- A vector through a change that keeps its header, its block's entry and data memory. -/
theorem vecAt_keep {d d' : DataMem} {v : BitVec 64} {e : Nat} (h : VecAt d v e) (hc : word d' v = word d v)
    (hp : ptrAt d' v = ptrAt d v) (hl : lenAt d' v = lenAt d v)
    (hlive : capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v)) (hk : Kept d d') : VecAt d' v e := by
  have hc' : capAt d' v = capAt d v := by unfold capAt; rw [hc]
  refine ⟨by rw [hl, hc']; exact h.le, by rw [hc']; exact h.capOk, fun h0 => ?_⟩
  rw [hc'] at h0 ⊢
  rw [hp]
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := h.own h0
  exact ⟨o1, by rw [hlive h0]; exact o2, o3.of_kept hk, o4, o5, o6⟩

omit [XHostV] in
/-- **The prover state's vectors kept** through a change keeping its 280 bytes, data memory and every registry entry
at a byte of the entry's data memory. -/
theorem psOk_keep {m : MachineData} {d : DataMem} (h : PSOk m.dmem (psP m))
    (h280 : ∀ q, InRange (psP m) 280 q → d.get? q = m.dmem.get? q) (hk : Kept m.dmem d)
    (hl : ∀ q, (m.dmem.get? q).isSome → live d q = live m.dmem q) : PSOk d (psP m) := by
  have k1 := hdr_in (a := psP m) (o := 232) (by decide) h280
  have k2 := hdr_in (a := psP m) (o := 256) (by decide) h280
  have w1 := word_in (a := psP m) (o := 232) (by decide) h280
  have w2 := word_in (a := psP m) (o := 256) (by decide) h280
  have own : ∀ {v : BitVec 64} {e : Nat}, 0 < e → VecAt m.dmem v e → capAt m.dmem v ≠ 0 →
      live d (ptrAt m.dmem v) = live m.dmem (ptrAt m.dmem v) := fun he hv h0 => by
    obtain ⟨-, -, o3, -, -, -⟩ := hv.own h0
    have := o3 0 (Nat.mul_pos (Nat.pos_of_ne_zero h0) he)
    rw [BitVec.add_zero] at this
    exact hl _ this
  exact ⟨vecAt_keep h.stream w1 k1.1 k1.2 (own (by decide) h.stream) hk,
    vecAt_keep h.merkle w2 k2.1 k2.2 (own (by decide) h.merkle) hk⟩

end

end

end X86.Pilot.StackOpenHead
