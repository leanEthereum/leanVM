module

public import X86.Spec.CallStep

/-!
# Lemmas the step tactics close goals with

What pilots restated one by one: a register a walk decided as the machine's (`reg_of`, `reg_all`, `reg_cs`), a literal
offset's `ofInt` (`ofInt_natLit`), a walk's frame in one region as intervals of addresses (`frR`), a word outside a
frame (`keepW`), the ranges of a decided `lim` (`inLim`, `outLim`), and the comparisons and arithmetic of numbers below
`2 ^ 64` (`eqN`, `ultN`, `andZ`, `addN`, `mulN`, `udivN`, `umodN`). `X86.Cfg.Tac` builds the tactics on them.
-/

namespace X86.Cfg

open X86.Sym

@[expose] public section

/-! ## Values -/

theorem ofInt_natLit (n : Nat) : BitVec.ofInt 64 (no_index (OfNat.ofNat n : Int)) = BitVec.ofNat 64 n :=
  BitVec.ofInt_natCast 64 n

theorem add_ofNat_zero (x : BitVec 64) : x + BitVec.ofNat 64 0 = x := BitVec.add_zero x

theorem lt64 {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem addN (a b : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  exact (BitVec.ofNat_add a b).symm

theorem mulN (a b : Nat) : BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  exact (BitVec.ofNat_mul a b).symm

theorem udivN {a : Nat} (ha : a < 2 ^ 64) (x : BitVec 64) :
    BinOp.apply .udiv .W64 (BitVec.ofNat 64 a) x = BitVec.ofNat 64 (a / x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem umodN {a : Nat} (ha : a < 2 ^ 64) (x : BitVec 64) :
    BinOp.apply .umod .W64 (BitVec.ofNat 64 a) x = BitVec.ofNat 64 (a % x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha)]

/-- A 64-bit equality test, as numbers. -/
theorem eqN (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = decide (x.toNat = y.toNat) := by
  simp only [CmpOp.apply, low_W64]
  rcases h : decide (x.toNat = y.toNat) with _ | _
  · simp only [decide_eq_false_iff_not] at h
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact fun he => h (by rw [he])
  · simp only [decide_eq_true_eq] at h
    simp only [beq_iff_eq]
    exact BitVec.eq_of_toNat_eq h

/-- A 64-bit unsigned comparison, as numbers. -/
theorem ultN (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = decide (x.toNat < y.toNat) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult]

/-- `TEST x, x` then `JE`: `x` is zero. -/
theorem andZ (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]

/-! ## Registers a walk decided -/

/-- A register the walk's state gives. -/
theorem reg_of [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {q : Reg64} {s : Sym}
    (h : S.reg q = some s) : d.regs.get64 q = s.eval E :=
  hm.regs q s h

/-- A register of a list the walk keeps (`qs.all fun q => S.reg q == some (.reg q)`). -/
theorem reg_all [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {qs : List Reg64}
    (h : (qs.all fun q => S.reg q == some (.reg q)) = true) {q : Reg64} (hq : q ∈ qs) :
    d.regs.get64 q = E.regs q :=
  hm.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp h q hq))

/-- A callee-saved register the walk keeps (`csOk`). -/
theorem reg_cs [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) (h : csOk S = true) {q : Reg64}
    (hq : calleeSaved q = true) : d.regs.get64 q = E.regs q :=
  hm.calleeSaved h q hq

/-! ## Frames -/

/-- A word outside a frame keeps its value. -/
theorem keepW {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {a : BitVec 64}
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hX : ∀ p, X p → p.toNat < a.toNat ∨ a.toNat + 8 ≤ p.toNat) : word d' a = word d a :=
  hf.word fun i hi h => by
    have := hX _ h
    rw [toNat_add_ofNat _ _ (by omega)] at this
    omega

/-- **A walk's frame in region `r`, as intervals**: every range of `lim` in region `r` at `b`. -/
theorem frR [Labels] {d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {m : MachineData} (hm : Match (Env.ofMachine d R vars ret) S m)
    (hwf : (Env.ofMachine d R vars ret).WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) {r : Nat}
    {b : BitVec 64} {sz : Nat} (hr : R[r]? = some (b, sz)) (hl : lim.all (fun p => p.1 == r) = true) :
    SameOutside d.dmem m.dmem (fun q => ∃ p ∈ lim, b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2) :=
  (hm.sameOutside_within hwf hw).mono fun q ⟨p, hp, b', sz', hbq, h1, h2⟩ => ⟨p, hp, by
    have hpr := beq_iff_eq.mp (List.all_eq_true.mp hl p hp)
    simp only [Env.ofMachine_regions] at hbq
    rw [hpr, hr] at hbq
    cases hbq
    exact ⟨h1, h2⟩⟩

/-- A decided `lim`'s ranges lie in `[lo, hi)`. -/
theorem inLim {g x : Nat} {lim : List (Nat × Nat × Nat)} {lo hi : Nat}
    (hl : lim.all (fun q => decide (lo ≤ q.2.1) && decide (q.2.2 ≤ hi)) = true)
    (h : ∃ q ∈ lim, g + q.2.1 ≤ x ∧ x < g + q.2.2) : g + lo ≤ x ∧ x < g + hi := by
  obtain ⟨q, hq, h1, h2⟩ := h
  have := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  omega

/-- A decided `lim`'s ranges miss `[o, o + n)`. -/
theorem outLim {g x : Nat} {lim : List (Nat × Nat × Nat)} {o n : Nat}
    (hl : lim.all (fun q => decide (q.2.2 ≤ o) || decide (o + n ≤ q.2.1)) = true)
    (h : ∃ q ∈ lim, g + q.2.1 ≤ x ∧ x < g + q.2.2) : x < g + o ∨ g + o + n ≤ x := by
  obtain ⟨q, hq, h1, h2⟩ := h
  have := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  omega

/-- **Through a walk writing only the frame's region** (`CallFrame.walk` with nothing else written). -/
theorem CallFrame.walk1 [Labels] {m0 d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {st : MachineState} {B : BitVec 64} {ws : List (Nat × BitVec 64)}
    (h : CallFrame m0 B ws d) (hm : Match (Env.ofMachine d R vars ret) S st.data)
    (hwf : (Env.ofMachine d R vars ret).WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    {r sz : Nat} (hr : R[r]? = some (B, sz)) (hav : wordsAvoid ws r sz lim = true)
    (hl : lim.all (fun p => p.1 == r) = true) : CallFrame m0 B ws st.data :=
  h.walk hm hwf hw hr hav fun q hq hne => absurd (beq_iff_eq.mp (List.all_eq_true.mp hl q hq)) hne

end

end X86.Cfg
