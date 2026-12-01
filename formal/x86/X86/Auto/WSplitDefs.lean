module

public import X86.Auto.ViewSpec
public import X86.Auto.ViewVec

/-!
# `witness::split_stack`: the contract as views

`split_stack(q, placements)` carves `q` into one window per placement: the levels `30` down to `0`, each level's
placements in order, take `2^level` words from the front of what is left (`Vec<&mut [F64]>`, `(ptr, len)` pairs);
a placement of a level above `30` keeps an empty window. `PreV`: the window with the return slot (`__rust_alloc`'s
and the frame's) and the output's header owned, the placements (16 bytes each, `n_vars` first) read-only; `n > 0`,
`16 n` far from overflow, and the sum of the windows' lengths at most `q`'s (`tot`, which excludes the underflow trap).
`PostV`: the block `PostB` adds, the output `Vec` of `n` windows, window `i` at `q + 8 off_i`, `off_i` the lengths of
the windows before it in that order (`Ts`).
-/

namespace X86.Auto.WSplit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Auto.V

@[expose] public section

/-- The lengths of the windows before position `(v, j)` among the first `c` placements: those of a level `<= 30`
above `v`, or at `v` with an index below `j`. -/
def Ts (lv : Nat → Nat) (v j : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => Ts lv v j i + (if lv i ≤ 30 ∧ (v < lv i ∨ (lv i = v ∧ i < j)) then 2 ^ lv i else 0)

/-- Placement `i`'s window `(ptr, len)`. -/
def winOf (lv : Nat → Nat) (q : BitVec 64) (n i : Nat) : BitVec 64 × BitVec 64 :=
  if lv i ≤ 30 then (q + BitVec.ofNat 64 (8 * Ts lv (lv i) i n), BitVec.ofNat 64 (2 ^ lv i)) else (8#64, 0#64)

theorem Ts_succ (lv : Nat → Nat) (v j c : Nat) :
    Ts lv v (j + 1) c = Ts lv v j c + (if j < c ∧ lv j = v ∧ lv j ≤ 30 then 2 ^ v else 0) := by
  induction c with
  | zero => simp [Ts]
  | succ c ih =>
    simp only [Ts, ih]
    rcases Nat.lt_trichotomy j c with h | h | h
    · have e1 : ¬ c < j + 1 := by omega
      have e2 : j < c + 1 := by omega
      have e3 : ¬ c < j := by omega
      simp only [e1, e2, e3, h, and_false, or_false, true_and]
      split <;> split <;> omega
    · subst h
      by_cases hv : lv j = v
      · subst hv
        repeat' split
        all_goals omega
      · repeat' split
        all_goals omega
    · have e1 : c < j + 1 := by omega
      have e2 : ¬ j < c + 1 := by omega
      have e3 : c < j := by omega
      have e4 : ¬ j < c := by omega
      simp only [e1, e2, e3, e4, false_and, and_true, ↓reduceIte]
      split <;> omega

theorem Ts_mono (lv : Nat → Nat) {v j v' j' : Nat} (h : ∀ i, lv i ≤ 30 ∧ (v < lv i ∨ (lv i = v ∧ i < j)) →
    lv i ≤ 30 ∧ (v' < lv i ∨ (lv i = v' ∧ i < j'))) (c : Nat) : Ts lv v j c ≤ Ts lv v' j' c := by
  induction c with
  | zero => exact Nat.le_refl _
  | succ c ih =>
    simp only [Ts]
    by_cases hp : lv c ≤ 30 ∧ (v < lv c ∨ (lv c = v ∧ c < j))
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hp), ite_eq_left_of_eq_true _ _ (eq_true (h c hp))]
      omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)]
      have := Nat.two_pow_pos (lv c)
      split <;> omega

/-- Moving to the next level once every index is passed. -/
theorem Ts_level (lv : Nat → Nat) (v n c : Nat) (hc : c ≤ n) (hv : 0 < v) : Ts lv v n c = Ts lv (v - 1) 0 c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    have := ih (by omega)
    simp only [Ts, this]
    repeat' split
    all_goals omega

section
variable [XHostV] [AllocModel]

def outP (m : MachineData) : BitVec 64 := reg m .rdi
def qP (m : MachineData) : BitVec 64 := reg m .rsi
def qL (m : MachineData) : Nat := (reg m .rdx).toNat
def plP (m : MachineData) : BitVec 64 := reg m .rcx
def nOf (m : MachineData) : Nat := (reg m .r8).toNat

/-- Placement `i`'s `n_vars`, from the entry's memory. -/
def lvOf (m : MachineData) (i : Nat) : Nat := (word m.dmem (plP m + BitVec.ofNat 64 (16 * i))).toNat

/-- The owned cells: the window with the return slot (`__rust_alloc`'s and the frame's), the output's header. -/
def own (m : MachineData) : List Rng := [(W 112 m, stack + 120), (outP m, 24)]

/-- The read-only cells: the placements. -/
def ro (m : MachineData) : List Rng := [(plP m, 16 * nOf m)]

/-- **The precondition as views.** -/
structure PreV (m : MachineData) : Prop where
  sep : Sep m.dmem (own m) (ro m)
  sp : stack + 112 ≤ (rspOf m).toNat
  df : m.df = false
  n0 : 0 < nOf m
  n59 : nOf m < 2 ^ 59
  tot : Ts (lvOf m) 0 (nOf m) (nOf m) ≤ qL m

/-- The output's block. -/
def blk (m m' : MachineData) : BitVec 64 := word m'.dmem (outP m + BitVec.ofNat 64 8)

/-- **The postcondition as views**: the block `__rust_alloc` made, the output the `n` windows. -/
def PostV (m m' : MachineData) : Prop :=
  PostB m m' [(W 112 m, stack + 112), (outP m, 24)] (blk m m') (16 * nOf m) ∧
    VecV decPair m'.dmem (outP m) (blk m m') (nOf m) (nOf m) (winOf (lvOf m) (qP m) (nOf m))

end

end

end X86.Auto.WSplit
