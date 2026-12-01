module

public import X86.Pilot.ADFam1
public import X86.Pilot.ADModel
public import X86.Pilot.ADEntry2

/-!
# `aggregate_deferred_claims`'s dot products: the tasks

On a range's entry the task's sums are the model's `dotC` over the slice's elements and the row's words at
`dispatch`'s entry (`aLo_eq`); the task's contract gives the family's (`tasks`).
-/

namespace X86.Pilot.ADFam

open X86 X86.Model X86.Sym X86.Pilot.DispatchKit X86.Pilot.ADModel X86.Pilot.SampleVecModel

@[expose] public section

/-- The slice's element `j` and row `i`'s word `j` at `dispatch`'s entry. -/
def wv (d : DataMem) (a : Addr) (j : Nat) : V := word128 d (a.Lp + BitVec.ofNat 64 (16 * j))
def rv (d : DataMem) (a : Addr) (i j : Nat) : BitVec 64 := word d (a.R + BitVec.ofNat 64 (8 * (1024 * i + j)))

/-- Row `i`'s dot product with the slice. -/
def dvOf (d : DataMem) (a : Addr) (i : Nat) : V := dotV (wv d a) (rv d a i) 1024

theorem pair_hl (c : V) : pair (ADModel.hi c) (ADModel.lo c) = c :=
  BitVec.eq_of_lanes128 (ADEntry.lo_pair _ _) (ADEntry.hi_pair _ _)

section
variable {a : Addr} {dv : Nat → BitVec 128} {m m1 : MachineData} {s e : Nat}

/-- **The task's sums are the model's**, on a range's entry. -/
theorem aLo_eq (h : DAt a m) (hi : TaskIn (fam a dv) m s e m1) (hs : s < e) (he : e ≤ a.nr) {i c : Nat}
    (hi2 : i < e) (hc : c < 2) :
    ∀ k ≤ 1024, DotRowsTask.aLo m1 c i k = (dotC (wv m.dmem a) (rv m.dmem a i) c k).1 ∧
      DotRowsTask.aHi m1 c i k = (dotC (wv m.dmem a) (rv m.dmem a i) c k).2 := by
  have hS := same h hi hs he
  have ag : ∀ p, RO a p → m1.dmem.get? p = m.dmem.get? p := fun p hp => hi.shared p (.inl hp)
  have hwt : ∀ j < 1024, DotRowsTask.wt m1 c j = limb (wv m.dmem a j) c := fun j hj => by
    unfold DotRowsTask.wt limb wv
    rw [hS.wtp, word_of_agree (o := 16 * j + 8 * c) h.lN (by omega) fun p hp => ag p (.inr (.inr (.inr (.inl hp))))]
    rw [show word128 m.dmem (a.Lp + BitVec.ofNat 64 (16 * j)) = pair (word m.dmem (a.Lp + BitVec.ofNat 64 (16 * j) +
      BitVec.ofNat 64 8)) (word m.dmem (a.Lp + BitVec.ofNat 64 (16 * j))) from rfl]
    by_cases c0 : c = 0
    · subst c0; rw [ite_eq_left rfl, ADEntry.lo_pair]; rfl
    · have c1 : c = 1 := by omega
      subst c1
      rw [ite_eq_right (by decide), ADEntry.hi_pair, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hrw : ∀ j < 1024, DotRowsTask.rowW m1 i j = rv m.dmem a i j := fun j hj => by
    unfold DotRowsTask.rowW rv
    rw [hS.rows, hS.w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 1024 < 2 ^ 64 by decide)]
    have : 1024 * i + j < 1024 * a.nr := by omega
    exact word_of_agree h.rN (by omega) fun p hp => ag p (.inr (.inr (.inr (.inr hp))))
  intro k
  induction k with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨i1, i2⟩ := ih (by omega)
    constructor
    · simp only [DotRowsTask.aLo, DotRowsTask.pLo, dotC, i1, hwt k (by omega), hrw k (by omega)]
    · simp only [DotRowsTask.aHi, DotRowsTask.pHi, dotC, i2, hwt k (by omega), hrw k (by omega)]

/-- **A range's result**: the task's two limbs are the model's dot product. -/
theorem dot_eq (h : DAt a m) (hi : TaskIn (fam a dv) m s e m1) (hs : s < e) (he : e ≤ a.nr) {i : Nat}
    (hi2 : i < e) : pair (DotRowsTask.dotOf m1 i 1) (DotRowsTask.dotOf m1 i 0) = dvOf m.dmem a i := by
  have hS := same h hi hs he
  obtain ⟨a0, b0⟩ := aLo_eq h hi hs he hi2 (c := 0) (by decide) 1024 (Nat.le_refl _)
  obtain ⟨a1, b1⟩ := aLo_eq h hi hs he hi2 (c := 1) (by decide) 1024 (Nat.le_refl _)
  unfold DotRowsTask.dotOf dvOf dotV
  rw [hS.n, a0, b0, a1, b1]

end

section
variable [XHostV] {a : Addr} {m : MachineData}

/-- **The tasks' contracts** from `dot_rows`' task. -/
theorem tasks (h : DAt a m) (ht : Spec (callOf m) DotRowsTask.Pre DotRowsTask.Post) :
    Tasks (fam a (dvOf m.dmem a)) m := by
  have hn : DispatchKit.nOf m = a.nr := by
    unfold DispatchKit.nOf; rw [h.n, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := h.nr; omega)
  refine tasks_of ht (fun s e m1 hs he hi => pre_of h hi hs (by omega)) fun s e m1 m1' hs he hi hq => ?_
  have he' : e ≤ a.nr := by omega
  have hS := same h hi hs he'
  obtain ⟨hv, hf, hsv⟩ := hq
  refine ⟨fun i h1 h2 => ?_, hf.mono fun p hp => ?_, hsv⟩
  · obtain ⟨w0, w1⟩ := hv i (by rw [hS.s]; exact h1) (by rw [hS.e]; exact h2)
    unfold DotRowsTask.outAt at w0 w1
    rw [hS.outB] at w0 w1
    rw [← dot_eq h hi hs he' h2, ← w0, ← w1]
    rfl
  · unfold DotRowsTask.outR DotRowsTask.outAt DotRowsTask.oN at hp
    rw [hS.outB, hS.s, hS.e] at hp
    rcases hp with hp | hp
    · exact .inl hp
    · exact .inr hp

end

end

end X86.Pilot.ADFam
