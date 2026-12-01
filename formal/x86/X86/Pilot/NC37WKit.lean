module

public import X86.Pilot.NC37QKit

/-!
# `induce_basis`' tables task: a walk's writes in the frame

`frOk` decides that a walk's write ranges lie in the frame below the return address and miss the closure's fields;
`wr_frame` turns its frame (`Match.sameOutside_within`) into the bytes a step may write (`Wr`), away from the
registry.
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel

@[expose] public section

/-- The closure's fields' offsets. -/
def fwOffs : List Nat := [32, 40, 136, 160, 168, 176, 184, 208]

/-- Write ranges in the frame (region 0) below the return address, missing the closure's fields. -/
def frOk (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => q.1 == 0 && decide (q.2.2 ≤ 376) &&
    fwOffs.all fun o => decide (q.2.2 ≤ o) || decide (o + 8 ≤ q.2.1)

theorem fw_offs (m : MachineData) : ∀ p ∈ NC37Model.fw m, p.1 ∈ fwOffs := by
  intro p hp
  simp only [NC37Model.fw, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [fwOffs]

section
variable [XHostV] [AllocModel]

/-- **Writes in bytes `lo..hi` of the frame** below the return address, missing the closure's fields: in the window,
away from the closure's fields and the registry. -/
theorem wr_nat {m : MachineData} (hpre : Pre m) {lo hi : Nat} (hhi : hi ≤ 376)
    (hoffs : (fwOffs.all fun o => decide (hi ≤ o) || decide (o + 8 ≤ lo)) = true) {a : BitVec 64}
    (h1 : (B m).toNat + lo ≤ a.toNat) (h2 : a.toNat < (B m).toNat + hi) :
    (InRange (Wn m) (stack + 664) a ∧ NotFw m a) ∧ ¬InRange base size a := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hw := hpre.stk.wNw
  rw [show W 664 m = Wn m from rfl] at hw
  unfold NoWrap at hw
  have hg := apartRG hpre
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at hg
  unfold NoWrap at b0
  refine ⟨⟨?_, fun p' hp' j hj he => ?_⟩, fun hx => ?_⟩
  · rw [inRange_iff (by omega_only [hw]), g1]
    omega_only [h1, h2, g0, g2, hhi]
  · have ho := List.all_eq_true.mp hoffs _ (fw_offs m p' hp')
    simp only [Bool.or_eq_true, decide_eq_true_eq] at ho
    have hpl := fw_le p' hp'
    have e2 : (B m + BitVec.ofNat 64 p'.1 + BitVec.ofNat 64 j).toNat = (B m).toNat + (p'.1 + j) := by
      rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega_only [g0, g2, g3, hpl.2, hj])]
    rw [he, e2] at h1 h2
    omega_only [h1, h2, ho, hj]
  · rw [inRange_iff b0] at hx
    omega_only [hx, hg, h1, h2, g2, hhi]

/-- **A walk's writes in the frame**: in the window, away from the closure's fields and the registry. -/
theorem wr_frame {m : MachineData} (hpre : Pre m) {d : MachineData} {R : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} (hR : R[0]? = some (B m, 384)) {lim : List (Nat × Nat × Nat)}
    (hl : frOk lim = true) {a : BitVec 64}
    (h : ∃ p ∈ lim, ∃ b sz, (Env.ofMachine d R vars ret).regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) :
    (InRange (Wn m) (stack + 664) a ∧ NotFw m a) ∧ ¬InRange base size a := by
  obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := h
  have hq := List.all_eq_true.mp hl p hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
  obtain ⟨⟨hp0, hp2⟩, hoffs⟩ := hq
  rw [show (Env.ofMachine d R vars ret).regions = R from rfl, hp0, hR, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  exact wr_nat hpre hp2 hoffs h1 h2

omit [XHostV] in
/-- The registry's entries through writes away from the registry. -/
theorem live_nreg {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (h : ∀ a, X a → ¬InRange base size a) : ∀ q, live d' q = live d q :=
  MallocKit.live_eq hf fun _ hi hx => h _ hx (inRange_add base_nw hi)

end

end

end X86.Pilot.NC37Model
