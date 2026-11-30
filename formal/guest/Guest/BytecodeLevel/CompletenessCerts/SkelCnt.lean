/-
  Guest.BytecodeLevel.CompletenessCerts.SkelCnt

  The skeleton's counts, six fields of `24` bits: what `cAdd`, `cMax`, `cLe`, `cOfL` and a
  segment's `sCnt` are field by field.
-/

module

public import Guest.BytecodeLevel.CompletenessCerts.SkelSpec
public import Guest.BytecodeLevel.CompletenessCerts.SoundSegRun

namespace LeanVM.Guest.BytecodeLevel.CompletenessCerts

open LeanVM.Guest LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- The count of opcode `op` in packed counts `c`. -/
def cnt (c : ℕ) (op : Opcode) : ℕ := cF c (opF op)

theorem opF_lt (op : Opcode) : opF op < 6 := by cases op <;> decide

theorem cF_eq (c k : ℕ) : cF c k = c / 2 ^ (24 * k) % 2 ^ 24 := bits_eq _ _ _

theorem lor_shift {x y m : ℕ} (hx : x < 2 ^ m) : Nat.lor x (Nat.shiftLeft y m) = x + 2 ^ m * y := by
  rw [show Nat.lor x (Nat.shiftLeft y m) = y <<< m ||| x from Nat.lor_comm _ _,
    ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq]
  ring

theorem lor_shift2 {x y m d : ℕ} (hx : x < 2 ^ d) :
    Nat.lor (Nat.shiftLeft x m) (Nat.shiftLeft y (m + d)) = Nat.shiftLeft (x + 2 ^ d * y) m := by
  rw [← lor_shift hx]
  change (x <<< m) ||| (y <<< (m + d)) = (x ||| (y <<< d)) <<< m
  rw [Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add, Nat.add_comm d m]

/-- Counts packed from six fields below `2^24`. -/
theorem cOf_eq {a b c d e f : ℕ} (ha : a < 2 ^ 24) (hb : b < 2 ^ 24) (hc : c < 2 ^ 24) (hd : d < 2 ^ 24)
    (he : e < 2 ^ 24) :
    cOf a b c d e f = a + 2 ^ 24 * (b + 2 ^ 24 * (c + 2 ^ 24 * (d + 2 ^ 24 * (e + 2 ^ 24 * f)))) := by
  unfold cOf
  rw [show (120 : ℕ) = 96 + 24 from rfl, lor_shift2 he, show (96 : ℕ) = 72 + 24 from rfl,
    lor_shift2 hd, show (72 : ℕ) = 48 + 24 from rfl, lor_shift2 hc, show (48 : ℕ) = 24 + 24 from rfl,
    lor_shift2 hb, lor_shift ha]

theorem cF_add_lo {a R : ℕ} (ha : a < 2 ^ 24) : cF (a + 2 ^ 24 * R) 0 = a := by
  rw [cF_eq, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem cF_add_hi {a R : ℕ} (ha : a < 2 ^ 24) (k : ℕ) : cF (a + 2 ^ 24 * R) (k + 1) = cF R k := by
  rw [cF_eq, cF_eq, show 24 * (k + 1) = 24 + 24 * k by ring, Nat.pow_add, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha, Nat.zero_add]

theorem cF_small {f : ℕ} (hf : f < 2 ^ 24) : cF f 0 = f := by
  rw [cF_eq, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hf]

theorem cF_cOf {a b c d e f : ℕ} (ha : a < 2 ^ 24) (hb : b < 2 ^ 24) (hc : c < 2 ^ 24) (hd : d < 2 ^ 24)
    (he : e < 2 ^ 24) (hf : f < 2 ^ 24) (k : ℕ) (hk : k < 6) :
    cF (cOf a b c d e f) k = [a, b, c, d, e, f].getD k 0 := by
  rw [cOf_eq ha hb hc hd he]
  rcases k with _ | _ | _ | _ | _ | _ | k
  · exact cF_add_lo ha
  · rw [cF_add_hi ha, cF_add_lo hb]; rfl
  · rw [cF_add_hi ha, cF_add_hi hb, cF_add_lo hc]; rfl
  · rw [cF_add_hi ha, cF_add_hi hb, cF_add_hi hc, cF_add_lo hd]; rfl
  · rw [cF_add_hi ha, cF_add_hi hb, cF_add_hi hc, cF_add_hi hd, cF_add_lo he]; rfl
  · rw [cF_add_hi ha, cF_add_hi hb, cF_add_hi hc, cF_add_hi hd, cF_add_hi he, cF_small hf]; rfl
  · omega

theorem cF_lt (c k : ℕ) : cF c k < 2 ^ 24 := bits_lt _ _ _

/-- `cMax`, field by field. -/
theorem cnt_cMax (a b : ℕ) (op : Opcode) : cnt (cMax a b) op = max (cnt a op) (cnt b op) := by
  unfold cnt cMax
  rw [cF_cOf (by simp only [Nat.max_def]; split <;> exact cF_lt _ _) (by simp only [Nat.max_def]; split <;> exact cF_lt _ _)
    (by simp only [Nat.max_def]; split <;> exact cF_lt _ _) (by simp only [Nat.max_def]; split <;> exact cF_lt _ _)
    (by simp only [Nat.max_def]; split <;> exact cF_lt _ _) (by simp only [Nat.max_def]; split <;> exact cF_lt _ _)
    _ (opF_lt op)]
  cases op <;> rfl

/-- `cLe`, field by field. -/
theorem cnt_le_of_cLe {a b : ℕ} (h : cLe a b = true) (op : Opcode) : cnt a op ≤ cnt b op := by
  unfold cLe at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  unfold cnt
  cases op
  · exact Nat.le_of_ble_eq_true h0
  · exact Nat.le_of_ble_eq_true h1
  · exact Nat.le_of_ble_eq_true h2
  · exact Nat.le_of_ble_eq_true h3
  · exact Nat.le_of_ble_eq_true h4
  · exact Nat.le_of_ble_eq_true h5

/-- `cAdd`, field by field. -/
theorem cnt_cAdd {a b s : ℕ} (h : cAdd a b = some s) (op : Opcode) : cnt s op = cnt a op + cnt b op := by
  simp only [cAdd, Exec.natSeq_eq] at h
  obtain ⟨hb, h⟩ := cond_none h
  cases h
  simp only [Bool.and_eq_true, Nat.blt_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩, ha4⟩, ha5⟩, hb0⟩, hb1⟩, hb2⟩, hb3⟩, hb4⟩, hb5⟩, ha⟩, hbb⟩ := hb
  have ha' : a / 2 ^ 144 = 0 := by
    rw [← Nat.shiftRight_eq_div_pow]; exact Nat.lt_one_iff.mp ha
  have hb' : b / 2 ^ 144 = 0 := by
    rw [← Nat.shiftRight_eq_div_pow]; exact Nat.lt_one_iff.mp hbb
  clear ha hbb
  simp only [cF_eq] at ha0 ha1 ha2 ha3 ha4 ha5 hb0 hb1 hb2 hb3 hb4 hb5
  unfold cnt; rw [cF_eq, cF_eq, cF_eq]
  cases op <;> simp only [opF] <;> norm_num at * <;> omega

/-- A segment's counts, field by field. -/
theorem cnt_sCnt (x : ℕ) (op : Opcode) : cnt (sCnt x) op = bits x (80 + 20 * opF op) 20 := by
  unfold cnt sCnt
  have h : ∀ o, bits x o 20 < 2 ^ 24 := fun o ↦ lt_of_lt_of_le (bits_lt _ _ _) (by norm_num)
  rw [cF_cOf (h _) (h _) (h _) (h _) (h _) (h _) _ (opF_lt op)]
  cases op <;> rfl

/-- `cOfL` of fields below `2^24`. -/
theorem cnt_cOfL {l : List ℕ} (hl : ∀ x ∈ l, x < 2 ^ 24) (op : Opcode) : cnt (cOfL l) op = l.getD (opF op) 0 := by
  have h : ∀ i, l.getD i 0 < 2 ^ 24 := fun i ↦ by
    rw [List.getD_eq_getElem?_getD]
    cases hi : l[i]? with
    | none => simp
    | some x => exact hl x (List.mem_of_getElem? hi)
  unfold cnt cOfL
  rw [cF_cOf (h _) (h _) (h _) (h _) (h _) (h _) _ (opF_lt op)]
  cases op <;> rfl

end
end LeanVM.Guest.BytecodeLevel.CompletenessCerts
