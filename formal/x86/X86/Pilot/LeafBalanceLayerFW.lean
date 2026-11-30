module

public import X86.Pilot.LeafBalanceLayerKit

/-!
# `prove_balance`: the frame and the bytes a step writes

Region 0 of every walk is the frame from `b0 m = B m - 32` (2400 bytes), mapped (`frame_ok`). `FW m lim`: the bytes a
walk writes in region 0 (`frR`'s ranges); `limOk lim` (decided) puts them in the stack, apart from what `LC` reads,
the fixed words and the saves (`fw_*`). `BW`: the stack's bytes below the frame, where the callees write (`bw_*`).
-/

namespace X86.Pilot.LeafBalanceLayer

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr

@[expose] public section

/-- Region 0's base. -/
def b0 (m : MachineData) : BitVec 64 := B m - BitVec.ofNat 64 32

theorem b0_add (m : MachineData) : b0 m + BitVec.ofNat 64 32 = B m := below_add _ _

/-- The offsets (from `b0`) a walk must not write: what `LC` reads, the fixed words. -/
def avoidL : List (Nat × Nat) :=
  [(112, 136), (160, 176), (432, 576), (1760, 1832), (2112, 2376), (80, 88), (176, 192), (400, 408), (656, 664)]

/-- A walk's write ranges in region 0: in the frame, above the return slot, missing `avoidL`. -/
def limOk (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun p => p.1 == 0 && decide (24 ≤ p.2.1) && decide (p.2.2 ≤ 2400) &&
    avoidL.all fun r => decide (p.2.2 ≤ r.1) || decide (r.2 ≤ p.2.1)

theorem limOk_mem {lim : List (Nat × Nat × Nat)} (h : limOk lim = true) {p : Nat × Nat × Nat} (hp : p ∈ lim) :
    24 ≤ p.2.1 ∧ p.2.2 ≤ 2400 ∧ ∀ r ∈ avoidL, p.2.2 ≤ r.1 ∨ r.2 ≤ p.2.1 := by
  have := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at this
  exact ⟨this.1.1.2, this.1.2, this.2⟩

/-- The bytes a walk writes in region 0. -/
def FW (m : MachineData) (lim : List (Nat × Nat × Nat)) (q : BitVec 64) : Prop :=
  ∃ p ∈ lim, (b0 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (b0 m).toNat + p.2.2

section
variable [XHost] [AllocModel]

/-- The stack's bytes below the frame. -/
def BW (K : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (Stack K m).1 (Stack K m).2 q ∧ q.toNat < (B m).toNat

variable {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}

theorem b0_toNat (hpre : Pre C I K m) (hK : 32 ≤ K) : (b0 m).toNat = (B m).toNat - 32 ∧ 32 ≤ (B m).toNat := by
  obtain ⟨g1, g2, -⟩ := geo hpre
  have : 32 ≤ (B m).toNat := by omega
  exact ⟨toNat_below this, this⟩

/-- The stack as numbers. -/
theorem inStack_iff (hpre : Pre C I K m) (q : BitVec 64) :
    InRange (Stack K m).1 (Stack K m).2 q ↔ (Stack K m).1.toNat ≤ q.toNat ∧ q.toNat < (Stack K m).1.toNat +
      (Stack K m).2 := X86.Sym.inRange_iff (LeafBalanceStepKit.stack_ok hpre).1

/-- **The stack mapped** at every cut. -/
theorem stack_mapped (hpre : Pre C I K m) {st : MachineState} (hbd : Body K m st) :
    Mapped st.data.dmem (Stack K m).1 (Stack K m).2 := fun i hi =>
  hbd.ko _ (fun hb => hpre.pbS _ hb (inRange_add (LeafBalanceStepKit.stack_ok hpre).1 hi))
    (hpre.stk.wMap i (by simp only [Stack] at hi; omega))

/-- A part of the stack, mapped and not wrapping. -/
theorem stack_part (hpre : Pre C I K m) {st : MachineState} (hbd : Body K m st) {b : BitVec 64} {n : Nat}
    (h1 : (Stack K m).1.toNat ≤ b.toNat) (h2 : b.toNat + n ≤ (Stack K m).1.toNat + (Stack K m).2) :
    Mapped st.data.dmem b n ∧ NoWrap b n :=
  part_ok (stack_mapped hpre hbd) (LeafBalanceStepKit.stack_ok hpre).1 (Kept.refl _) h1 h2

/-- **The frame region** mapped. -/
theorem frame_ok (hpre : Pre C I K m) (hK : 32 ≤ K) {st : MachineState} (hbd : Body K m st) :
    Mapped st.data.dmem (b0 m) 2400 ∧ NoWrap (b0 m) 2400 := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, -⟩ := b0_toNat hpre hK
  exact stack_part hpre hbd (by omega) (by omega)

theorem fw_stack (hpre : Pre C I K m) (hK : 32 ≤ K) {lim : List (Nat × Nat × Nat)} (hlim : limOk lim = true)
    {q : BitVec 64} (hq : FW m lim q) : InRange (Stack K m).1 (Stack K m).2 q := by
  obtain ⟨p, hp, h1, h2⟩ := hq
  obtain ⟨l1, l2, -⟩ := limOk_mem hlim hp
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, -⟩ := b0_toNat hpre hK
  rw [inStack_iff hpre]
  omega

theorem fw_lc (hpre : Pre C I K m) (hK : 32 ≤ K) {lim : List (Nat × Nat × Nat)} (hlim : limOk lim = true)
    {q : BitVec 64} (hq : FW m lim q) : ¬InRange (fa m 80) 24 q ∧ ¬InRange (fa m 128) 16 q ∧
      ¬InRange (fa m 400) 144 q ∧ ¬InRange (fa m 1728) 72 q ∧ ¬InRange (fa m 2080) 264 q := by
  obtain ⟨p, hp, h1, h2⟩ := hq
  obtain ⟨-, -, l3⟩ := limOk_mem hlim hp
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  have a1 := l3 (112, 136) (by simp [avoidL])
  have a2 := l3 (160, 176) (by simp [avoidL])
  have a3 := l3 (432, 576) (by simp [avoidL])
  have a4 := l3 (1760, 1832) (by simp [avoidL])
  have a5 := l3 (2112, 2376) (by simp [avoidL])
  simp only [] at a1 a2 a3 a4 a5
  rw [inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide),
    inF_iff hpre (by decide)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · omega_only [h1, h2, e0, eB, a1]
  · omega_only [h1, h2, e0, eB, a2]
  · omega_only [h1, h2, e0, eB, a3]
  · omega_only [h1, h2, e0, eB, a4]
  · omega_only [h1, h2, e0, eB, a5]

theorem fw_fix (hpre : Pre C I K m) (hK : 32 ≤ K) {lim : List (Nat × Nat × Nat)} (hlim : limOk lim = true) :
    ∀ p ∈ fixW m, ∀ i < 8, ¬FW m lim (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
  intro p hp i hi ⟨w, hw, h1, h2⟩
  obtain ⟨-, -, l3⟩ := limOk_mem hlim hw
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  have ho : p.1 = 48 ∨ p.1 = 144 ∨ p.1 = 152 ∨ p.1 = 368 ∨ p.1 = 624 := by
    simp only [fixW, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
  have e : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (B m).toNat + (p.1 + i) := by
    rw [b_add]; exact fa_toNat hpre (by omega)
  rw [e] at h1 h2
  rcases ho with ho | ho | ho | ho | ho
  · have a := l3 (80, 88) (by simp [avoidL]); simp only [] at a; omega_only [h1, h2, e0, eB, a, ho, hi]
  · have a := l3 (176, 192) (by simp [avoidL]); simp only [] at a; omega_only [h1, h2, e0, eB, a, ho, hi]
  · have a := l3 (176, 192) (by simp [avoidL]); simp only [] at a; omega_only [h1, h2, e0, eB, a, ho, hi]
  · have a := l3 (400, 408) (by simp [avoidL]); simp only [] at a; omega_only [h1, h2, e0, eB, a, ho, hi]
  · have a := l3 (656, 664) (by simp [avoidL]); simp only [] at a; omega_only [h1, h2, e0, eB, a, ho, hi]

/-- The saves' bytes as numbers: above the frame. -/
theorem sa_toNat (hpre : Pre C I K m) {o : Nat} (ho : o < 56) :
    (SA m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 48 + o := by
  obtain ⟨g1, g2, g3, -⟩ := geo hpre
  unfold SA
  rw [X86.Sym.toNat_add_ofNat _ _ (by rw [toNat_below (by omega)]; omega), toNat_below (by omega)]

theorem fw_sv (hpre : Pre C I K m) (hK : 32 ≤ K) {lim : List (Nat × Nat × Nat)} (hlim : limOk lim = true) :
    ∀ p ∈ svWs m, ∀ i < 8, ¬FW m lim (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
  intro p hp i hi ⟨w, hw, h1, h2⟩
  obtain ⟨-, l2, -⟩ := limOk_mem hlim hw
  obtain ⟨g1, g2, g3, -⟩ := geo hpre
  obtain ⟨e0, -⟩ := b0_toNat hpre hK
  have ho : p.1 ≤ 48 := by
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, sa_toNat hpre (by omega)] at h1 h2
  omega

theorem bw_lc (hpre : Pre C I K m) {q : BitVec 64} (hq : q.toNat < (B m).toNat) :
    ¬InRange (fa m 80) 24 q ∧ ¬InRange (fa m 128) 16 q ∧ ¬InRange (fa m 400) 144 q ∧ ¬InRange (fa m 1728) 72 q ∧
      ¬InRange (fa m 2080) 264 q := by
  rw [inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide),
    inF_iff hpre (by decide)]
  omega

theorem bw_fix (hpre : Pre C I K m) {X : BitVec 64 → Prop} (hX : ∀ q, X q → q.toNat < (B m).toNat) :
    ∀ p ∈ fixW m, ∀ i < 8, ¬X (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
  intro p hp i hi hx
  have ho : p.1 ≤ 624 := by
    simp only [fixW, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
  have h := hX _ hx
  rw [b_add, fa_toNat hpre (by omega)] at h
  omega

theorem bw_sv (hpre : Pre C I K m) {X : BitVec 64 → Prop} (hX : ∀ q, X q → q.toNat < (B m).toNat) :
    ∀ p ∈ svWs m, ∀ i < 8, ¬X (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
  intro p hp i hi hx
  obtain ⟨g1, g2, g3, -⟩ := geo hpre
  have ho : p.1 ≤ 48 := by
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have h := hX _ hx
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, sa_toNat hpre (by omega)] at h
  omega

end

end

end X86.Pilot.LeafBalanceLayer
