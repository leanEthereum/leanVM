module

public import LeanVM.Ram.Simulate

/-!
# The bridge: the compiled program's output

The prelude reads the input into an array and calls function `0` on it (`prelude_spec`), the
simulation runs the call (`simulate_all`), the epilogue writes the output list out
(`epilogue_spec`): `compile_runs`. So where function `0` maps the input array to the list `out` at
price `c` on the compiler's machine, and `heapBound P n c` has at most `a` limbs:

* **`outputWithin_compile`**: the compiled program outputs `out` within any size bound above its
  size and any budget above
  `ramPrice P a n o c = (20a + 16)(c + 1) + (3a + 5)n + (5a + 5)o + preludePrice`,
  `n` the input's length and `o` the output's (`3a + 5` per number read, `5a + 5` per number
  written, `preludePrice` the static cells, `heapBase + 16a` in all, `preludePrice_layoutOf`);
* `outputWithin_compile_eq`: any output it gives within any bounds is `out`.

The prelude's memory is followed through `Agrees img m b`: `m` holds `img`'s values at `rZero`,
`rOne` and the cells from `regEnd` below `b`, which grows as the prelude writes the static cells
and the input (`preImg`), and `0` from `b + 3` on, so the prelude leaves the dictionary empty
(`Ram/Output.lean`).
-/

namespace LeanVM.Ram

open LeanVM.Cost (MachineValue MachineProgram Term PrimitiveOperation encodeValue limbs_mono)
open LeanVM.Machine (Instruction Program State Op limbs)

@[expose] public section

/-! ## Code pieces, prices -/

/-- The piece of `code` at offset `j`. -/
theorem CodeAt.sub {Q : Program} {pc : ℕ} {code : List Instruction} (h : CodeAt Q pc code)
    (j : ℕ) {c : List Instruction} (hj : (code.drop j).take c.length = c) :
    CodeAt Q (pc + j) c := by
  rw [codeAt_iff] at h ⊢
  intro i x hx
  have hi : i < c.length := (List.getElem?_eq_some_iff.1 hx).1
  rw [← hj, List.getElem?_take_of_lt hi, List.getElem?_drop] at hx
  rw [Nat.add_assoc]; exact h _ _ hx

theorem price_add_le_limbs {x y a : ℕ} (h : limbs (x + y) ≤ a) : Op.price .add x y ≤ a :=
  price_add_le h le_rfl

theorem price_lt_le {x y a : ℕ} (h : limbs x ≤ a) : Op.price .lessThan x y ≤ a :=
  Nat.le_trans (Nat.min_le_left _ _) h

/-- Steps at price at most `c`, the output unchanged (the input may be read). -/
structure ReadsWithin (Q : Program) (s s' : State) (c : ℕ) : Prop where
  steps : Steps Q s s'
  cost_le : s'.cost ≤ s.cost + c
  output_eq : s'.output = s.output

theorem StepsWithin.reads {Q : Program} {s s' : State} {c : ℕ} (h : StepsWithin Q s s' c) :
    ReadsWithin Q s s' c :=
  ⟨h.steps, h.cost_le, h.output_eq⟩

theorem ReadsWithin.trans {Q : Program} {s₁ s₂ s₃ : State} {c₁ c₂ : ℕ}
    (h₁ : ReadsWithin Q s₁ s₂ c₁) (h₂ : ReadsWithin Q s₂ s₃ c₂) : ReadsWithin Q s₁ s₃ (c₁ + c₂) :=
  ⟨h₁.steps.trans h₂.steps, by have := h₁.cost_le; have := h₂.cost_le; omega,
    h₂.output_eq.trans h₁.output_eq⟩

theorem ReadsWithin.mono {Q : Program} {s s' : State} {c c' : ℕ} (h : ReadsWithin Q s s' c)
    (hc : c ≤ c') : ReadsWithin Q s s' c' :=
  ⟨h.steps, Nat.le_trans h.cost_le (Nat.add_le_add_left hc _), h.output_eq⟩

/-- Code at `pc` is at any `pc'` equal to it. -/
theorem CodeAt.pc_eq {Q : Program} {pc pc' : ℕ} {c : List Instruction} (h : CodeAt Q pc c)
    (e : pc = pc') : CodeAt Q pc' c :=
  e ▸ h

/-- Reads a cell through a chain of writes, each address decided by `omega`. -/
local macro "rd" : tactic =>
  `(tactic| simp (disch := first
    | (simp only [rZero, rOne, rHP, rFP, rRes, rT, rA, rB, rC, rP, rV, rS, rD, rE, rM, rG,
        regEnd]; done)
    | omega
    | (simp only [rZero, rOne, rHP, rFP, rRes, rT, rA, rB, rC, rP, rV, rS, rD, rE, rM, rG,
        regEnd]; omega))
    only [Function.update_apply, ite_eq_left, ite_eq_right, ↓reduceIte])

/-! ## The prelude's memory -/

/-- `m` holds `img`'s values at `rZero`, `rOne` and the cells from `regEnd` below `b`, and `0`
past the registers from `b + 3` on (the dictionary's cells, `Ram/Output.lean`). -/
def Agrees (img m : ℕ → ℕ) (b : ℕ) : Prop :=
  (∀ x, (x < 2 ∨ (regEnd ≤ x ∧ x < b)) → m x = img x) ∧
    ∀ x, b + 3 ≤ x → regEnd ≤ x → m x = 0

/-- A write to a scratch register. -/
theorem Agrees.reg {img m : ℕ → ℕ} {b r w : ℕ} (h : Agrees img m b)
    (hr : 2 ≤ r ∧ r < regEnd := by decide) : Agrees img (Function.update m r w) b :=
  ⟨fun x hx ↦ by rw [Function.update_of_ne (by unfold regEnd at *; omega)]; exact h.1 x hx,
    fun x hx hx' ↦ by rw [Function.update_of_ne (by omega)]; exact h.2 x hx hx'⟩

/-- A write from `b` on, below `b + 3`. -/
theorem Agrees.above {img m : ℕ → ℕ} {b y w : ℕ} (h : Agrees img m b) (hy : regEnd ≤ y)
    (hb : b ≤ y) (hb' : y < b + 3) : Agrees img (Function.update m y w) b :=
  ⟨fun x hx ↦ by rw [Function.update_of_ne (by unfold regEnd at *; omega)]; exact h.1 x hx,
    fun x hx hx' ↦ by rw [Function.update_of_ne (by omega)]; exact h.2 x hx hx'⟩

/-- The write of `img b` at `b`. -/
theorem Agrees.push {img m : ℕ → ℕ} {b w : ℕ} (h : Agrees img m b) (hb : regEnd ≤ b)
    (hw : w = img b) : Agrees img (Function.update m b w) (b + 1) := by
  refine ⟨fun x hx ↦ ?_, fun x hx hx' ↦ ?_⟩
  · by_cases e : x = b
    · subst e; rw [Function.update_self, hw]
    · rw [Function.update_of_ne e]; exact h.1 x (by unfold regEnd at *; omega)
  · rw [Function.update_of_ne (by omega)]; exact h.2 x (by omega) hx'

theorem Agrees.zero {img m : ℕ → ℕ} {b : ℕ} (h : Agrees img m b) : m rZero = img rZero :=
  h.1 _ (.inl (by decide))

theorem Agrees.one {img m : ℕ → ℕ} {b : ℕ} (h : Agrees img m b) : m rOne = img rOne :=
  h.1 _ (.inl (by decide))

/-- The cells the prelude writes: `rOne`, the pool, the tag records, the static data, the input
array (its length at `heapBase`, its numbers after). -/
def preImg (L : Layout) (l : List ℕ) (x : ℕ) : ℕ :=
  if x < 2 then x
  else if x < L.tagBase then x - L.poolBase
  else if x < L.jtBase then x - L.tagBase
  else if x < L.heapBase then L.jt (x - L.jtBase)
  else if x = L.heapBase then l.length
  else l.getD (x - L.heapBase - 1) 0

theorem preImg_facts {L : Layout} {l : List ℕ} (hpb : L.poolBase = regEnd)
    (htb : L.tagBase = L.poolBase + L.poolSize) (hjb : L.jtBase = L.tagBase + L.tagCount)
    (hhb : L.heapBase = L.jtBase + L.jtSize) :
    preImg L l 0 = 0 ∧ preImg L l 1 = 1 ∧
      (∀ j < L.poolSize, preImg L l (L.poolBase + j) = j) ∧
      (∀ k < L.tagCount, preImg L l (L.tagBase + k) = k) ∧
      (∀ i < L.jtSize, preImg L l (L.jtBase + i) = L.jt i) ∧
      preImg L l L.heapBase = l.length ∧
      ∀ j (h : j < l.length), preImg L l (L.heapBase + 1 + j) = l[j] := by
  unfold regEnd at hpb
  refine ⟨?_, ?_, fun j hj ↦ ?_, fun k hk ↦ ?_, fun i hi ↦ ?_, ?_, fun j hj ↦ ?_⟩ <;>
    unfold preImg
  · rw [ite_eq_left (show 0 < 2 by decide)]
  · rw [ite_eq_left (show 1 < 2 by decide)]
  · rw [ite_eq_right (show ¬ L.poolBase + j < 2 by omega),
      ite_eq_left (show L.poolBase + j < L.tagBase by omega)]
    omega
  · rw [ite_eq_right (show ¬ L.tagBase + k < 2 by omega),
      ite_eq_right (show ¬ L.tagBase + k < L.tagBase by omega),
      ite_eq_left (show L.tagBase + k < L.jtBase by omega)]
    omega
  · rw [ite_eq_right (show ¬ L.jtBase + i < 2 by omega),
      ite_eq_right (show ¬ L.jtBase + i < L.tagBase by omega),
      ite_eq_right (show ¬ L.jtBase + i < L.jtBase by omega),
      ite_eq_left (show L.jtBase + i < L.heapBase by omega), Nat.add_sub_cancel_left]
  · rw [ite_eq_right (show ¬ L.heapBase < 2 by omega),
      ite_eq_right (show ¬ L.heapBase < L.tagBase by omega),
      ite_eq_right (show ¬ L.heapBase < L.jtBase by omega),
      ite_eq_right (show ¬ L.heapBase < L.heapBase by omega), ite_eq_left rfl]
  · rw [ite_eq_right (show ¬ L.heapBase + 1 + j < 2 by omega),
      ite_eq_right (show ¬ L.heapBase + 1 + j < L.tagBase by omega),
      ite_eq_right (show ¬ L.heapBase + 1 + j < L.jtBase by omega),
      ite_eq_right (show ¬ L.heapBase + 1 + j < L.heapBase by omega),
      ite_eq_right (show ¬ L.heapBase + 1 + j = L.heapBase by omega),
      show L.heapBase + 1 + j - L.heapBase - 1 = j by omega, List.getD_eq_getElem _ _ hj]

theorem three_le_poolSize (P : MachineProgram) : 3 ≤ (layoutOf P).poolSize := by
  rw [layoutOf_poolSize]; omega

/-! ## The prelude -/

section Prelude

variable {Q : Program} {L : Layout} {img : ℕ → ℕ} {l : List ℕ} {a : ℕ}

/-- A run of `const (b + n) n`, `n < N`. -/
theorem constRun_spec {b pc : ℕ} (hb : regEnd ≤ b) :
    ∀ (N : ℕ) (s : State), CodeAt Q pc ((List.range N).map fun n ↦ Instruction.const (b + n) n) →
      s.pc = pc → (∀ n < N, img (b + n) = n) → Agrees img s.m b →
      ∃ s', StepsWithin Q s s' N ∧ s'.pc = pc + N ∧ Agrees img s'.m (b + N)
  | 0, s, _, hpc, _, hA => ⟨s, StepsWithin.refl Q s, hpc, hA⟩
  | N + 1, s, hc, hpc, himg, hA => by
    rw [List.range_succ, List.map_append, codeAt_append, List.length_map,
      List.length_range] at hc
    obtain ⟨s₁, h₁, hpc₁, hA₁⟩ :=
      constRun_spec hb N s hc.1 hpc (fun n hn ↦ himg n (by omega)) hA
    obtain ⟨s₂, h₂, hpc₂, hm₂⟩ := const_spec (Q := Q) (d := b + N) (n := N) hc.2 hpc₁
    refine ⟨s₂, h₁.trans h₂, by rw [hpc₂]; omega, ?_⟩
    rw [hm₂, ← Nat.add_assoc]
    exact hA₁.push (by omega) (himg N (by omega)).symm

/-- A run of `const (b + i) cs[i]`. -/
theorem dataRun_spec : ∀ (cs : List ℕ) (b : ℕ) (s : State), CodeAt Q s.pc (dataI b cs) →
    regEnd ≤ b → (∀ i (h : i < cs.length), img (b + i) = cs[i]) → Agrees img s.m b →
    ∃ s', StepsWithin Q s s' cs.length ∧ s'.pc = s.pc + cs.length ∧
      Agrees img s'.m (b + cs.length)
  | [], b, s, _, _, _, hA => ⟨s, StepsWithin.refl Q s, rfl, hA⟩
  | c :: cs, b, s, hc, hb, himg, hA => by
    obtain ⟨s₁, w₁, pc₁, m₁⟩ := const_spec hc.head rfl
    have hA₁ : Agrees img s₁.m (b + 1) := by
      have := himg 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at this
      rw [m₁]; exact hA.push hb this.symm
    obtain ⟨s', w', pc', hA'⟩ := dataRun_spec cs (b + 1) s₁ (by rw [pc₁]; exact hc.tail)
      (by omega) (fun i hi ↦ by
        rw [show b + 1 + i = b + (i + 1) by omega]; exact himg (i + 1) (by simp; omega))
      hA₁
    refine ⟨s', (w₁.trans w').mono (by simp; omega), by rw [pc', pc₁]; simp; omega, ?_⟩
    rw [show b + (c :: cs).length = b + 1 + cs.length by simp; omega]; exact hA'

/-- The input loop of `readInputI` at `p`, from its head (`pc = p + 5`) with `i` numbers read
and `k` left, to its end (`pc = p + 16`, `rHP` past the array). -/
theorem readLoop_spec {p : ℕ} (hc : CodeAt Q p (readInputI L p)) (hH : regEnd ≤ L.heapBase)
    (ha : limbs (L.heapBase + l.length + 1) ≤ a) (h0 : img rZero = 0) (h1 : img rOne = 1)
    (hl : ∀ j (h : j < l.length), img (L.heapBase + 1 + j) = l[j]) :
    ∀ k i (s : State), i + k = l.length → s.pc = p + 5 → s.m rD = L.heapBase + 1 + i →
      s.m rC = L.heapBase + 1 + l.length → s.input = l.drop i →
      Agrees img s.m (L.heapBase + 1 + i) →
      ∃ s', ReadsWithin Q s s' ((3 * a + 5) * k + (2 * a + 4)) ∧ s'.pc = p + 16 ∧
        s'.m rHP = L.heapBase + l.length + 1 ∧ Agrees img s'.m (L.heapBase + l.length + 1)
  | 0, i, s, hk, hpc, hD, hC, _, hA => by
    obtain rfl : i = l.length := by omega
    have hz : s.m rZero = 0 := hA.zero.trans h0
    have ho : s.m rOne = 1 := hA.one.trans h1
    obtain ⟨s₁, w₁, pc₁, m₁⟩ :=
      op_spec (o := .lessThan) (d := rS) (x := rD) (y := rC) (hc.sub 5 rfl) hpc
    have hS : s₁.m rS = 0 := by
      rw [m₁, Function.update_self, hD, hC]; simp [Op.eval]
    obtain ⟨s₂, w₂, pc₂, m₂⟩ := jnzI_not_taken (s := s₁) (C := rS) (ℓ := p + 10) (hc.sub 6 rfl)
      (by omega) (by decide) hS
    obtain ⟨s₃, w₃, pc₃, m₃⟩ := jmpI_spec (s := s₂) (ℓ := p + 15) (hc.sub 8 rfl) (by omega)
      (by rw [m₂, Function.update_of_ne (by decide), m₁, Function.update_of_ne (by decide), ho])
    obtain ⟨s₄, w₄, pc₄, m₄⟩ :=
      op_spec (s := s₃) (o := .add) (d := rHP) (x := rC) (y := rZero) (hc.sub 15 rfl) (by omega)
    have hC₃ : s₃.m rC = L.heapBase + 1 + l.length := by
      rw [m₃, Function.update_of_ne (by decide), m₂, Function.update_of_ne (by decide), m₁,
        Function.update_of_ne (by decide), hC]
    have hZ₃ : s₃.m rZero = 0 := by
      rw [m₃, Function.update_of_ne (by decide), m₂, Function.update_of_ne (by decide), m₁,
        Function.update_of_ne (by decide), hz]
    have hHP : s₄.m rHP = L.heapBase + l.length + 1 := by
      rw [m₄, Function.update_self, hC₃, hZ₃]; simp only [Op.eval]; omega
    refine ⟨s₄, ((w₁.trans w₂).trans (w₃.trans w₄)).reads.mono ?_, by omega, hHP, ?_⟩
    · have e₁ := price_lt_le (y := s.m rC) (a := a)
        (show limbs (s.m rD) ≤ a from limbs_le_of ha (by omega))
      have e₄ := price_add_le_limbs (x := s₃.m rC) (y := s₃.m rZero) (a := a)
        (by rw [hC₃, hZ₃]; exact limbs_le_of ha (by omega))
      omega
    · rw [m₄, m₃, m₂, m₁, show L.heapBase + l.length + 1 = L.heapBase + 1 + l.length by omega]
      exact hA.reg.reg.reg.reg
  | k + 1, i, s, hk, hpc, hD, hC, hin, hA => by
    have hi : i < l.length := by omega
    have ho : s.m rOne = 1 := hA.one.trans h1
    obtain ⟨s₁, w₁, pc₁, m₁⟩ :=
      op_spec (o := .lessThan) (d := rS) (x := rD) (y := rC) (hc.sub 5 rfl) hpc
    have hS : s₁.m rS = 1 := by
      rw [m₁, Function.update_self, hD, hC]; simp only [Op.eval]; split <;> omega
    obtain ⟨s₂, w₂, pc₂, m₂⟩ := jnzI_taken (s := s₁) (C := rS) (ℓ := p + 10) (hc.sub 6 rfl)
      (by omega) (by decide) (by rw [hS]; decide)
    obtain ⟨s₃, st₃, pc₃, m₃, c₃, in₃, out₃⟩ :=
      input_spec (s := s₂) (d := rV) (hc.sub 10 rfl) (by omega)
    obtain ⟨s₄, w₄, pc₄, m₄⟩ := store_spec (s := s₃) (x := rD) (v := rV) (hc.sub 11 rfl) (by omega)
    obtain ⟨s₅, w₅, pc₅, m₅⟩ :=
      op_spec (s := s₄) (o := .add) (d := rD) (x := rD) (y := rOne) (hc.sub 12 rfl) (by omega)
    have hD₃ : s₃.m rD = L.heapBase + 1 + i := by
      rw [m₃, Function.update_of_ne (by decide), m₂, Function.update_of_ne (by decide), m₁,
        Function.update_of_ne (by decide), hD]
    have hdrop := List.drop_eq_getElem_cons hi
    have hV₃ : s₃.m rV = l[i] := by
      rw [m₃, Function.update_self, w₂.input_eq, w₁.input_eq, hin, hdrop]; rfl
    have hA₄ : Agrees img s₄.m (L.heapBase + 1 + (i + 1)) := by
      rw [m₄, hD₃, hV₃, ← Nat.add_assoc]
      have hA₃ : Agrees img s₃.m (L.heapBase + 1 + i) := by
        rw [m₃, m₂, m₁]; exact hA.reg.reg.reg
      exact hA₃.push (by omega) (hl i hi).symm
    have hD₄ : s₄.m rD = L.heapBase + 1 + i := by
      rw [m₄, Function.update_of_ne (by rw [hD₃]; unfold rD regEnd at *; omega), hD₃]
    have hO₄ : s₄.m rOne = 1 := hA₄.one.trans h1
    obtain ⟨s₆, w₆, pc₆, m₆⟩ := jmpI_spec (s := s₅) (ℓ := p + 5) (hc.sub 13 rfl) (by omega)
      (by rw [m₅, Function.update_of_ne (by decide), hO₄])
    have hne : L.heapBase + 1 + i ≠ rC := by unfold rC regEnd at *; omega
    obtain ⟨s', w', pc', hp', hA'⟩ := readLoop_spec hc hH ha h0 h1 hl k (i + 1) s₆ (by omega) pc₆
      (by rw [m₆, Function.update_of_ne (by decide), m₅, Function.update_self, hD₄, hO₄]; rfl)
      (by
        rw [m₆, Function.update_of_ne (by decide), m₅, Function.update_of_ne (by decide), m₄,
          hD₃, Function.update_of_ne hne.symm, m₃, Function.update_of_ne (by decide), m₂,
          Function.update_of_ne (by decide), m₁, Function.update_of_ne (by decide), hC])
      (by
        rw [w₆.input_eq, w₅.input_eq, w₄.input_eq, in₃, w₂.input_eq, w₁.input_eq, hin, hdrop]
        rfl)
      (by rw [m₆, m₅]; exact hA₄.reg.reg)
    have st : ReadsWithin Q s₂ s₃ 1 := ⟨st₃, by omega, out₃⟩
    refine ⟨s', ((((w₁.reads.trans w₂.reads).trans st).trans
      ((w₄.trans w₅).trans w₆).reads).trans w').mono ?_, pc', hp', hA'⟩
    have e₁ := price_lt_le (y := s.m rC) (a := a)
      (show limbs (s.m rD) ≤ a from limbs_le_of ha (by omega))
    have e₄ : limbs (s₃.m rD) ≤ a := by rw [hD₃]; exact limbs_le_of ha (by omega)
    have e₅ := price_add_le_limbs (x := s₄.m rD) (y := s₄.m rOne) (a := a)
      (by rw [hD₄, hO₄]; exact limbs_le_of ha (by omega))
    rw [Nat.mul_succ]
    omega

/-- The input read by `readInputI` at `p`: its length at `heapBase`, its numbers after, `rHP` past
them. -/
theorem readInput_spec {p : ℕ} (hc : CodeAt Q p (readInputI L p)) (hH : regEnd ≤ L.heapBase)
    (ha : limbs (L.heapBase + l.length + 1) ≤ a) (h0 : img rZero = 0) (h1 : img rOne = 1)
    (iH : img L.heapBase = l.length)
    (hl : ∀ j (h : j < l.length), img (L.heapBase + 1 + j) = l[j]) (s : State) (hpc : s.pc = p)
    (hin : s.input = l.length :: l) (hA : Agrees img s.m L.heapBase) :
    ∃ s', ReadsWithin Q s s' ((3 * a + 5) * l.length + (5 * a + 6)) ∧ s'.pc = p + 16 ∧
      s'.m rHP = L.heapBase + l.length + 1 ∧ Agrees img s'.m (L.heapBase + l.length + 1) := by
  have hFa : ∀ x, x ≤ L.heapBase + l.length + 1 → limbs x ≤ a := fun x hx ↦ limbs_le_of ha hx
  have hH' := hH
  unfold regEnd at hH'
  obtain ⟨s₁, w₁, pc₁, m₁⟩ :=
    const_spec (s := s) (d := rHP) (n := L.heapBase) (hc.sub 0 rfl) (by omega)
  obtain ⟨s₂, st₂, pc₂, m₂, c₂, in₂, out₂⟩ :=
    input_spec (s := s₁) (d := rV) (hc.sub 1 rfl) (by omega)
  have hin₁ : s₁.input = l.length :: l := by rw [w₁.input_eq, hin]
  have hV₂ : s₂.m rV = l.length := by rw [m₂, Function.update_self, hin₁]; rfl
  have hHP₂ : s₂.m rHP = L.heapBase := by
    rw [m₂, Function.update_of_ne (by decide), m₁, Function.update_self]
  obtain ⟨s₃, w₃, pc₃, m₃⟩ := store_spec (s := s₂) (x := rHP) (v := rV) (hc.sub 2 rfl) (by omega)
  rw [hHP₂, hV₂] at m₃
  rw [hHP₂] at w₃
  have hA₃ : Agrees img s₃.m (L.heapBase + 1) := by
    rw [m₃]
    refine Agrees.push ?_ hH iH.symm
    rw [m₂, m₁]; exact Agrees.reg (r := rV) (Agrees.reg (r := rHP) hA)
  obtain ⟨s₄, w₄, pc₄, m₄⟩ :=
    op_spec (s := s₃) (o := .add) (d := rD) (x := rHP) (y := rOne) (hc.sub 3 rfl) (by omega)
  obtain ⟨s₅, w₅, pc₅, m₅⟩ :=
    op_spec (s := s₄) (o := .add) (d := rC) (x := rD) (y := rV) (hc.sub 4 rfl) (by omega)
  have hO₃ : s₃.m rOne = 1 := hA₃.one.trans h1
  have hHP₃ : s₃.m rHP = L.heapBase := by rw [m₃]; rd; exact hHP₂
  have hV₃ : s₃.m rV = l.length := by rw [m₃]; rd; exact hV₂
  have hD₄ : s₄.m rD = L.heapBase + 1 := by rw [m₄, Function.update_self, hHP₃, hO₃]; rfl
  have hD₅ : s₅.m rD = L.heapBase + 1 + 0 := by rw [m₅, Function.update_of_ne (by decide), hD₄]
  have hC₅ : s₅.m rC = L.heapBase + 1 + l.length := by
    rw [m₅, Function.update_self, hD₄, m₄, Function.update_of_ne (by decide), hV₃]; rfl
  obtain ⟨s₆, w₆, pc₆, hHP₆, hA₆⟩ := readLoop_spec (img := img) (l := l) hc hH ha h0 h1 hl
    l.length 0 s₅ (by omega) (by omega) hD₅ hC₅
    (by rw [w₅.input_eq, w₄.input_eq, w₃.input_eq, in₂, hin₁]; rfl)
    (by rw [m₅, m₄, Nat.add_zero]; exact Agrees.reg (r := rC) (Agrees.reg (r := rD) hA₃))
  have st : ReadsWithin Q s₁ s₂ 1 := ⟨st₂, by omega, out₂⟩
  refine ⟨s₆, ((((w₁.reads.trans st).trans w₃.reads).trans
    (w₄.trans w₅).reads).trans w₆).mono ?_, pc₆, hHP₆, hA₆⟩
  have e₃ : limbs L.heapBase ≤ a := hFa _ (by omega)
  have e₄ := price_add_le_limbs (x := s₃.m rHP) (y := s₃.m rOne) (a := a)
    (by rw [hHP₃, hO₃]; exact hFa _ (by omega))
  have e₅ := price_add_le_limbs (x := s₄.m rD) (y := s₄.m rV) (a := a)
    (by
      rw [hD₄, m₄, Function.update_of_ne (by decide), hV₃]
      exact hFa _ (by omega))
  omega

/-- The call of function `0` at `q`: the array's pointer `heapBase` and the return address `ret`
into the frame at `F = m[rHP]`, `rFP := F`, the jump to `e`. -/
theorem callSeq_spec {q ret e F : ℕ} (cE : CodeAt Q q [.const rV L.heapBase])
    (cF : CodeAt Q (q + 1) (fwdI L rHP 2 rV)) (cG : CodeAt Q (q + 3) (callCoreI L ret))
    (cJ : CodeAt Q (q + 8) (jmpI e)) (hpb : regEnd ≤ L.poolBase) (hpF : L.poolBase + 2 < F)
    (ha : limbs (F + 2) ≤ a) (h0 : img rZero = 0) (h1 : img rOne = 1)
    (hp1 : img (L.poolBase + 1) = 1) (hp2 : img (L.poolBase + 2) = 2) (s : State)
    (hpc : s.pc = q) (hHP : s.m rHP = F) (hA : Agrees img s.m F) :
    ∃ s', StepsWithin Q s s' (6 * a + 4) ∧ s'.pc = e ∧ s'.m rHP = F ∧ s'.m rFP = F ∧
      s'.m (F + 1) = ret ∧ s'.m (F + 2) = L.heapBase ∧ Agrees img s'.m F := by
  have hFa : ∀ x, x ≤ F + 2 → limbs x ≤ a := fun x hx ↦ limbs_le_of ha hx
  have hF : regEnd ≤ F := by omega
  unfold regEnd at hF hpb
  obtain ⟨s₁, w₁, pc₁, m₁⟩ := const_spec (s := s) (d := rV) (n := L.heapBase) cE hpc
  have hpool : ∀ j, j ≤ 2 → img (L.poolBase + j) = j → s₁.m (L.poolBase + j) = j :=
    fun j hj hi ↦ by
      have e : L.poolBase + j ≠ rV := by unfold rV; omega
      rw [m₁, Function.update_of_ne e,
        hA.1 (L.poolBase + j) (.inr ⟨by unfold regEnd; omega, by omega⟩), hi]
  have hHP₁ : s₁.m rHP = F := by rw [m₁]; rd; exact hHP
  have hV₁ : s₁.m rV = L.heapBase := by rw [m₁, Function.update_self]
  obtain ⟨s₂, w₂, pc₂, m₂⟩ := fwdI_spec (s := s₁) (X := rHP) (j := 2) (R := rV) (a := a) cF
    (by omega) (by decide) (hpool 2 (by omega) hp2) (by rw [hHP₁]; exact hFa _ (by omega))
  rw [hHP₁, hV₁] at m₂
  have hHP₂ : s₂.m rHP = F := by rw [m₂]; rd; exact hHP₁
  obtain ⟨s₃, w₃, pc₃, m₃⟩ :=
    store_spec (s := s₂) (x := rHP) (v := rFP) (cG.sub 0 rfl) (by omega)
  rw [hHP₂] at m₃ w₃
  have hP1 : s₃.m (L.poolBase + 1) = 1 := by
    rw [m₃, m₂]; rd; exact hpool 1 (by omega) hp1
  have hHP₃ : s₃.m rHP = F := by rw [m₃, m₂]; rd; exact hHP₁
  obtain ⟨s₄, w₄, pc₄, m₄⟩ := addrI_spec (s := s₃) (X := rHP) (j := 1) (a := a) (cG.sub 1 rfl)
    (by omega) hP1 (by rw [hHP₃]; exact hFa _ (by omega))
  rw [hHP₃] at m₄
  obtain ⟨s₅, w₅, pc₅, m₅⟩ :=
    const_spec (s := s₄) (d := rV) (n := ret) (cG.sub 2 rfl) (by omega)
  obtain ⟨s₆, w₆, pc₆, m₆⟩ := store_spec (s := s₅) (x := rT) (v := rV) (cG.sub 3 rfl) (by omega)
  have hT₅ : s₅.m rT = F + 1 := by rw [m₅, m₄]; rd
  have hV₅ : s₅.m rV = ret := by rw [m₅]; rd
  rw [hT₅, hV₅] at m₆
  rw [hT₅] at w₆
  obtain ⟨s₇, w₇, pc₇, m₇⟩ :=
    op_spec (s := s₆) (o := .add) (d := rFP) (x := rHP) (y := rZero) (cG.sub 4 rfl) (by omega)
  have hHP₆ : s₆.m rHP = F := by rw [m₆, m₅, m₄]; rd; exact hHP₃
  have hZ₆ : s₆.m rZero = 0 := by
    rw [m₆, m₅, m₄, m₃, m₂, m₁]; rd; exact hA.zero.trans h0
  rw [hHP₆, hZ₆] at m₇ w₇
  have hO₇ : s₇.m rOne = 1 := by
    rw [m₇, m₆, m₅, m₄, m₃, m₂, m₁]; rd; exact hA.one.trans h1
  obtain ⟨s₈, w₈, pc₈, m₈⟩ := jmpI_spec (s := s₇) (ℓ := e) cJ (by omega) hO₇
  refine ⟨s₈, (((((((w₁.trans w₂).trans w₃).trans w₄).trans w₅).trans w₆).trans w₇).trans
    w₈).mono ?_, pc₈, ?_, ?_, ?_, ?_, ?_⟩
  · have e₃ : limbs F ≤ a := hFa _ (by omega)
    have e₆ : limbs (F + 1) ≤ a := hFa _ (by omega)
    have e₇ := price_add_le_limbs (x := F) (y := 0) (a := a) (hFa _ (by omega))
    omega
  · rw [m₈, m₇]; rd; exact hHP₆
  · rw [m₈, m₇]; rd; rfl
  · rw [m₈, m₇, m₆]; rd
  · rw [m₈, m₇, m₆, m₅, m₄, m₃, m₂]; rd
  · rw [m₈, m₇, m₆, m₅, m₄, m₃, m₂, m₁]
    exact (((((((hA.reg (r := rV)).reg (r := rT)).above (by unfold regEnd; omega)
      (by omega) (by omega)).above (by unfold regEnd; omega) (by omega) (by omega)).reg
      (r := rT)).reg (r := rV)).above (by unfold regEnd; omega) (by omega) (by omega)).reg
      (r := rFP) |>.reg (r := rT)

end Prelude

/-- The static cells: `rOne`, the pool, the tag records, the static data. -/
theorem static_spec (P : MachineProgram) (l : List ℕ) :
    ∃ s, StepsWithin (compile P) (initState l) s
        (1 + (layoutOf P).poolSize + (layoutOf P).tagCount + (layoutOf P).jtSize) ∧
      s.pc = (layoutOf P).poolSize + (layoutOf P).tagCount + (layoutOf P).jtSize + 1 ∧
      Agrees (preImg (layoutOf P) l) s.m (layoutOf P).heapBase := by
  obtain ⟨i0, i1, ipool, itag, idata, -, -⟩ := preImg_facts (L := layoutOf P) (l := l)
    layoutOf_poolBase layoutOf_tagBase layoutOf_jtBase layoutOf_heapBase
  have hpb : (layoutOf P).poolBase = regEnd := layoutOf_poolBase
  have htb : (layoutOf P).tagBase = (layoutOf P).poolBase + (layoutOf P).poolSize :=
    layoutOf_tagBase
  have hjb : (layoutOf P).jtBase = (layoutOf P).tagBase + (layoutOf P).tagCount := layoutOf_jtBase
  have hhb : (layoutOf P).heapBase = (layoutOf P).jtBase + (layoutOf P).jtSize := layoutOf_heapBase
  have hdl : (litData (layoutOf P).jtBase (termsLits P.toList)).length = (layoutOf P).jtSize := by
    rw [litData_length, layoutOf_jtSize]
  have hjt : ∀ i (h : i < (litData (layoutOf P).jtBase (termsLits P.toList)).length),
      (layoutOf P).jt i = (litData (layoutOf P).jtBase (termsLits P.toList))[i] := fun i h ↦ by
    rw [layoutOf_jt, List.getD_eq_getElem _ _ h]
  have hc := compile_prelude_at P
  unfold regEnd at hpb
  set L := layoutOf P
  set ds := litData L.jtBase (termsLits P.toList)
  have hc' : CodeAt (compile P) 0 ([.const rOne 1] ++
      (List.range L.poolSize).map (fun n ↦ .const (L.poolBase + n) n) ++
      (List.range L.tagCount).map (fun k ↦ .const (L.tagBase + k) k) ++
      dataI L.jtBase ds ++ readInputI L (L.poolSize + L.tagCount + L.jtSize + 1) ++
      [.const rV L.heapBase] ++ fwdI L rHP 2 rV ++
      callCoreI L (L.poolSize + L.tagCount + L.jtSize + 1 + 26) ++ jmpI (L.entry 0)) := hc
  have cA := hc'.left.left.left.left.left.left.left.left
  have cB := (hc'.left.left.left.left.left.left.left.right).pc_eq (pc' := 1) (by simp)
  have cC := (hc'.left.left.left.left.left.left.right).pc_eq (pc' := 1 + L.poolSize)
    (by simp; omega)
  have cD := (hc'.left.left.left.left.left.right).pc_eq (pc' := 1 + L.poolSize + L.tagCount)
    (by simp; omega)
  clear hc hc'
  obtain ⟨s₁, w₁, pc₁, m₁⟩ := const_spec (s := initState l) cA rfl
  have hA₁ : Agrees (preImg L l) s₁.m L.poolBase := by
    refine ⟨fun x hx ↦ ?_, fun x _ hx ↦ ?_⟩
    · rw [hpb] at hx
      unfold regEnd at hx
      obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
      · rw [m₁, Function.update_of_ne (by decide)]; exact i0.symm
      · rw [m₁]; exact (Function.update_self _ _ _).trans i1.symm
    · rw [m₁, Function.update_of_ne (by unfold rOne regEnd at *; omega)]; rfl
  obtain ⟨s₂, w₂, pc₂, hA₂⟩ := constRun_spec (by rw [hpb]; decide) L.poolSize s₁ cB
    (by rw [pc₁]) ipool hA₁
  obtain ⟨s₃, w₃, pc₃, hA₃⟩ := constRun_spec (b := L.tagBase) (by unfold regEnd; omega)
    L.tagCount s₂ cC pc₂ itag (by rw [htb]; exact hA₂)
  obtain ⟨s₄, w₄, pc₄, hA₄⟩ := dataRun_spec (img := preImg L l) ds L.jtBase s₃
    (by rw [pc₃]; exact cD) (by unfold regEnd; omega)
    (fun i hi ↦ by rw [idata i (by omega), hjt i hi]) (by rw [hjb]; exact hA₃)
  rw [hdl, ← hhb] at hA₄
  refine ⟨s₄, (((w₁.trans w₂).trans w₃).trans w₄).mono (by rw [hdl]), ?_, hA₄⟩
  rw [pc₄, pc₃, hdl]; omega

/-- **The prelude**: from the initial state, the static cells and the input array at `heapBase`
written, at function `0`'s entry, its frame at `F = heapBase + n + 1` holding the array's
pointer and the return address, the epilogue's; the cells from `F + 3` on not written. -/
theorem prelude_spec {P : MachineProgram} {l : List ℕ} {a Hmax : ℕ}
    (hF : (layoutOf P).heapBase + l.length + 1 + 2 ≤ Hmax) (ha : limbs Hmax ≤ a) :
    ∃ s, ReadsWithin (compile P) (initState l) s ((3 * a + 5) * l.length +
        ((layoutOf P).poolSize + (layoutOf P).tagCount + (layoutOf P).jtSize + 11 * a + 11)) ∧
      s.pc = (layoutOf P).entry 0 ∧ s.m rHP = (layoutOf P).heapBase + l.length + 1 ∧
      Inv (layoutOf P) (fun x ↦ regEnd ≤ x ∧ x < (layoutOf P).heapBase + l.length + 1) s Hmax ∧
      CallFrame (layoutOf P) (fun x ↦ regEnd ≤ x ∧ x < (layoutOf P).heapBase + l.length + 1) s 0
        [encodeValue l.toArray] (s.m ((layoutOf P).heapBase + l.length + 1))
        (preludeLen (layoutOf P)) ∧
      ∀ x, (layoutOf P).heapBase + l.length + 1 + 3 ≤ x → s.m x = 0 := by
  have hps := three_le_poolSize P
  have hac := one_le_argCap (P := P)
  obtain ⟨i0, i1, ipool, itag, idata, iH, il⟩ := preImg_facts (L := layoutOf P) (l := l)
    layoutOf_poolBase layoutOf_tagBase layoutOf_jtBase layoutOf_heapBase
  have hpb : (layoutOf P).poolBase = regEnd := layoutOf_poolBase
  have htb : (layoutOf P).tagBase = (layoutOf P).poolBase + (layoutOf P).poolSize :=
    layoutOf_tagBase
  have hjb : (layoutOf P).jtBase = (layoutOf P).tagBase + (layoutOf P).tagCount := layoutOf_jtBase
  have hhb : (layoutOf P).heapBase = (layoutOf P).jtBase + (layoutOf P).jtSize := layoutOf_heapBase
  have hdl : (litData (layoutOf P).jtBase (termsLits P.toList)).length = (layoutOf P).jtSize := by
    rw [litData_length, layoutOf_jtSize]
  have hc := compile_prelude_at P
  obtain ⟨s₁, w₁, pc₁, hA₁⟩ := static_spec P l
  unfold regEnd at hpb
  set L := layoutOf P
  set ds := litData L.jtBase (termsLits P.toList)
  set p := L.poolSize + L.tagCount + L.jtSize + 1 with hp
  have hc' : CodeAt (compile P) 0 ([.const rOne 1] ++
      (List.range L.poolSize).map (fun n ↦ .const (L.poolBase + n) n) ++
      (List.range L.tagCount).map (fun k ↦ .const (L.tagBase + k) k) ++
      dataI L.jtBase ds ++ readInputI L p ++
      [.const rV L.heapBase] ++ fwdI L rHP 2 rV ++
      callCoreI L (p + 26) ++ jmpI (L.entry 0)) := hc
  have cR := (hc'.left.left.left.left.right).pc_eq (pc' := p) (by simp [dataI_length, hdl]; omega)
  have cE := (hc'.left.left.left.right).pc_eq (pc' := p + 16)
    (by simp [dataI_length, hdl, readInputI]; omega)
  have cF := (hc'.left.left.right).pc_eq (pc' := p + 16 + 1)
    (by simp [dataI_length, hdl, readInputI]; omega)
  have cG := (hc'.left.right).pc_eq (pc' := p + 16 + 3)
    (by simp [dataI_length, hdl, readInputI, fwdI, addrI]; omega)
  have cJ := (hc'.right).pc_eq (pc' := p + 16 + 8)
    (by simp [dataI_length, hdl, readInputI, fwdI, addrI, callCoreI]; omega)
  clear hc hc'
  obtain ⟨s₂, w₂, pc₂, hHP₂, hA₂⟩ := readInput_spec (Q := compile P) (img := preImg L l) (a := a)
    cR (by unfold regEnd; omega) (limbs_le_of ha (by omega)) i0 i1 iH il s₁ pc₁
    (by rw [w₁.input_eq]; rfl) hA₁
  obtain ⟨s₃, w₃, pc₃, hHP₃, hFP₃, hRet, hArg, hA⟩ := callSeq_spec (img := preImg L l) (a := a)
    cE cF cG cJ (by rw [hpb]; decide) (by omega) (limbs_le_of ha (by omega)) i0 i1
    (ipool 1 (by omega)) (ipool 2 (by omega)) s₂ pc₂ hHP₂ hA₂
  set H := L.heapBase with hH
  set n := l.length with hn
  have hcell : ∀ x, regEnd ≤ x → x < H + n + 1 → s₃.m x = preImg L l x := fun x h₁ h₂ ↦
    hA.1 x (.inr ⟨h₁, h₂⟩)
  refine ⟨s₃, ((w₁.reads.trans w₂).trans w₃.reads).mono (by omega), pc₃, hHP₃, ?_, ?_,
    fun x hx ↦ hA.2 x hx (by unfold regEnd; omega)⟩
  · -- the invariant
    refine ⟨(hA.zero).trans i0, (hA.one).trans i1, ⟨fun j hj ↦ ?_, fun k hk ↦ ?_, fun i hi ↦ ?_⟩,
      fun x hx ↦ hx.1, fun x hx hD ↦ by rw [hHP₃] at hx; omega, ⟨by omega, by omega⟩⟩
    · exact ⟨⟨by unfold regEnd; omega, by omega⟩,
        (hcell _ (by unfold regEnd; omega) (by omega)).trans (ipool j hj)⟩
    · exact ⟨⟨by unfold regEnd; omega, by omega⟩,
        (hcell _ (by unfold regEnd; omega) (by omega)).trans (itag k hk)⟩
    · exact ⟨⟨by unfold regEnd; omega, by omega⟩,
        (hcell _ (by unfold regEnd; omega) (by omega)).trans (idata i hi)⟩
  · -- the call frame
    refine ⟨?_, ?_, ?_, fun j v hv ↦ ?_, ?_⟩
    · rw [hHP₃, hFP₃]
    · rw [hFP₃]
    · rw [hFP₃, hRet, hp]; simp only [preludeLen]
    rotate_left
    · simpa using hac
    have hj : j = 0 := by
      cases j with
      | zero => rfl
      | succ j => simp at hv
    subst hj
    have hv' : v = encodeValue l.toArray := by simpa using hv.symm
    subst hv'
    rw [hFP₃, Nat.add_zero, hArg]
    refine ValRep.array ⟨by unfold regEnd; omega, by omega⟩
      (by rw [hcell _ (by unfold regEnd; omega) (by omega), iH]; simp [n]) ?_
    rw [fieldsRep_iff]
    intro i v hv
    simp only [Array.toList_map, List.getElem?_map, Option.map_eq_some_iff] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    have hi' : i < n := by simpa using hi
    refine ⟨⟨by unfold regEnd; omega, by omega⟩, ?_⟩
    rw [hcell _ (by unfold regEnd; omega) (by omega), il i hi']
    exact ValRep.nat _

/-! ## The epilogue -/

/-- Writes through scratch registers keep what `Inv` reads (`Kept`). -/
theorem kept_update {L : Layout} {D : ℕ → Prop} {s : State} {Hmax : ℕ} (h : Inv L D s Hmax)
    {m : ℕ → ℕ} {r w y : ℕ} (hy : Kept D y) (hr : rFP ≤ r ∧ r < regEnd := by decide) :
    Function.update m r w y = m y :=
  Function.update_of_ne (hy.ne_reg h hr.1 hr.2) _ _

/-- A frozen cell is below `Hmax`. -/
theorem Inv.limbs_le {L : Layout} {D : ℕ → Prop} {s : State} {Hmax a x : ℕ} (h : Inv L D s Hmax)
    (ha : limbs Hmax ≤ a) (hx : D x) : limbs x ≤ a := by
  refine limbs_le_of ha ?_
  by_contra hlt
  exact h.fresh x (by have := h.hp.2; omega) hx

/-- The epilogue's loop, at `E + 2` with the rest of the list at `rP`: each number output. -/
theorem epiLoop_spec {L : Layout} {Q : Program} {a Hmax E endPc : ℕ}
    (hc : CodeAt Q E (epilogueCode L E endPc)) (ha : limbs Hmax ≤ a) (hps : 3 ≤ L.poolSize) :
    ∀ (xs : List ℕ) (s : State) (D : ℕ → Prop), s.pc = E + 2 → Inv L D s Hmax →
      ValRep L D s.m (s.m rP) (encodeValue xs) →
      ∃ s', Steps Q s s' ∧ s'.pc = endPc ∧ s'.output = s.output ++ xs ∧
        s'.cost ≤ s.cost + (5 * a + 5) * xs.length + (a + 4)
  | [], s, D, hpc, h, hv => by
    obtain ⟨hDp, hk, -⟩ := ValRep.ctor_inv (k := 0) (fs := []) hv
    obtain ⟨s₁, w₁, pc₁, m₁⟩ := load_spec (d := rG) (x := rP) (hc.sub 2 rfl) hpc
    obtain ⟨s₂, w₂, pc₂, m₂⟩ := jnzI_not_taken (s := s₁) (C := rG) (ℓ := E + 7) (hc.sub 3 rfl)
      (by omega) (by decide) (by rw [m₁, Function.update_self, hk])
    obtain ⟨s₃, w₃, pc₃, m₃⟩ := jmpI_spec (s := s₂) (ℓ := endPc) (hc.sub 5 rfl) (by omega)
      (by rw [m₂, kept_update h (.inr (.inl rfl)), m₁, kept_update h (.inr (.inl rfl)), h.one])
    have w := (w₁.trans w₂).trans w₃
    refine ⟨s₃, w.steps, pc₃, by rw [w.output_eq]; simp, ?_⟩
    have := w.cost_le
    have := h.limbs_le ha hDp
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]
    omega
  | x :: xs, s, D, hpc, h, hv => by
    obtain ⟨hDp, hk, hf⟩ := ValRep.ctor_inv (k := 1) (fs := [.nat x, encodeValue xs]) hv
    obtain ⟨hDp1, hx, hf⟩ := hf.cons_inv
    obtain ⟨hDp2, hr, -⟩ := hf.cons_inv
    have hx' := hx.nat_inv
    set p := s.m rP with hp
    have K : ∀ y, D y → Kept D y := fun y hy ↦ .inr (.inr (.inr hy))
    have hpool : ∀ j < L.poolSize, D (L.poolBase + j) ∧ s.m (L.poolBase + j) = j :=
      h.static.1
    obtain ⟨s₁, w₁, pc₁, m₁⟩ := load_spec (d := rG) (x := rP) (hc.sub 2 rfl) hpc
    obtain ⟨s₂, w₂, pc₂, m₂⟩ := jnzI_taken (s := s₁) (C := rG) (ℓ := E + 7) (hc.sub 3 rfl)
      (by omega) (by decide) (by rw [m₁, Function.update_self, hk]; decide)
    have hP₂ : s₂.m rP = p := by rw [m₂, m₁]; rd; rfl
    obtain ⟨s₃, w₃, pc₃, m₃⟩ := addrI_spec (s := s₂) (X := rP) (j := 1) (a := a) (hc.sub 7 rfl)
      (by omega)
      (by
        rw [m₂, kept_update h (K _ (hpool 1 (by omega)).1), m₁,
          kept_update h (K _ (hpool 1 (by omega)).1), (hpool 1 (by omega)).2])
      (by rw [hP₂]; exact h.limbs_le ha hDp1)
    rw [hP₂] at m₃
    obtain ⟨s₄, w₄, pc₄, m₄⟩ := load_spec (s := s₃) (d := rV) (x := rT) (hc.sub 8 rfl) (by omega)
    have hT₃ : s₃.m rT = p + 1 := by rw [m₃, Function.update_self]
    rw [hT₃] at m₄ w₄
    have hx₄ : s₄.m rV = x := by
      rw [m₄, Function.update_self, m₃, kept_update h (K _ hDp1), m₂, kept_update h (K _ hDp1),
        m₁, kept_update h (K _ hDp1), hx']
    obtain ⟨s₅, st₅, pc₅, m₅, c₅, in₅, out₅⟩ :=
      output_spec (s := s₄) (v := rV) (hc.sub 9 rfl) (by omega)
    have hP₅ : s₅.m rP = p := by rw [m₅, m₄, m₃]; rd; exact hP₂
    obtain ⟨s₆, w₆, pc₆, m₆⟩ := addrI_spec (s := s₅) (X := rP) (j := 2) (a := a) (hc.sub 10 rfl)
      (by omega)
      (by
        rw [m₅, m₄, kept_update h (K _ (hpool 2 (by omega)).1), m₃,
          kept_update h (K _ (hpool 2 (by omega)).1), m₂,
          kept_update h (K _ (hpool 2 (by omega)).1), m₁,
          kept_update h (K _ (hpool 2 (by omega)).1), (hpool 2 (by omega)).2])
      (by rw [hP₅]; exact h.limbs_le ha hDp2)
    rw [hP₅] at m₆
    obtain ⟨s₇, w₇, pc₇, m₇⟩ := load_spec (s := s₆) (d := rP) (x := rT) (hc.sub 11 rfl) (by omega)
    have hT₆ : s₆.m rT = p + 2 := by rw [m₆, Function.update_self]
    rw [hT₆] at m₇ w₇
    have hK₆ : ∀ y, Kept D y → s₆.m y = s.m y := fun y hy ↦ by
      rw [m₆, kept_update h hy, m₅, m₄, kept_update h hy, m₃, kept_update h hy, m₂,
        kept_update h hy, m₁, kept_update h hy]
    have hO₇ : s₇.m rOne = 1 := by
      rw [m₇, kept_update h (.inr (.inl rfl)), hK₆ _ (.inr (.inl rfl)), h.one]
    obtain ⟨s₈, w₈, pc₈, m₈⟩ := jmpI_spec (s := s₇) (ℓ := E + 2) (hc.sub 12 rfl) (by omega) hO₇
    have hK₈ : ∀ y, Kept D y → s₈.m y = s.m y := fun y hy ↦ by
      rw [m₈, kept_update h hy, m₇, kept_update h hy, hK₆ y hy]
    have hP₈ : s₈.m rP = s.m (p + 2) := by
      rw [m₈, Function.update_of_ne (by decide), m₇, Function.update_self, hK₆ _ (K _ hDp2)]
    obtain ⟨s', st', pc', out', cost'⟩ := epiLoop_spec hc ha hps xs s₈ D pc₈
      (h.of_kept hK₈)
      (by rw [hP₈]; exact hr.mono (.of_eq fun y hy ↦ hK₈ y (K _ hy)))
    have wa := (w₁.trans w₂).trans w₃
    have wb := (w₆.trans w₇).trans w₈
    refine ⟨s', wa.steps.trans (w₄.steps.trans (st₅.trans (wb.steps.trans st'))), pc', ?_, ?_⟩
    · rw [out', wb.output_eq, out₅, w₄.output_eq, wa.output_eq, hx₄]; simp
    · have := wa.cost_le
      have := wb.cost_le
      have := w₄.cost_le
      have e₁ : limbs (s.m rP) ≤ a := h.limbs_le ha hDp
      have e₄ := h.limbs_le ha hDp1
      have e₇ : limbs (p + 2) ≤ a := h.limbs_le ha hDp2
      simp only [List.length_cons, Nat.mul_succ] at cost' ⊢
      omega

/-- **The epilogue**: from its start, the list at `rRes` output, then past the program's end. -/
theorem epilogue_spec {P : MachineProgram} {a Hmax : ℕ} {out : List ℕ} {s : State}
    {D : ℕ → Prop} (ha : limbs Hmax ≤ a) (hpc : s.pc = preludeLen (layoutOf P))
    (h : Inv (layoutOf P) D s Hmax) (hv : ValRep (layoutOf P) D s.m (s.m rRes) (encodeValue out)) :
    ∃ s', Steps (compile P) s s' ∧ s'.pc = compileLength P ∧ s'.output = s.output ++ out ∧
      s'.cost ≤ s.cost + (5 * a + 5) * out.length + (a + 6) := by
  have hc := compile_epilogue_at P
  obtain ⟨s₁, w₁, pc₁, m₁⟩ := copyI_spec (Dst := rP) (Src := rRes) (hc.sub 0 rfl) hpc
    (by decide) (by decide)
  have hK : ∀ y, Kept D y → s₁.m y = s.m y := fun y hy ↦ by
    rw [m₁, kept_update h hy, kept_update h hy]
  obtain ⟨s', st', pc', out', cost'⟩ := epiLoop_spec hc ha (three_le_poolSize P) out s₁ D
    (by omega) (h.of_kept hK)
    (by
      have e : s₁.m rP = s.m rRes := by rw [m₁, Function.update_self]
      rw [e]; exact hv.mono (.of_eq fun y hy ↦ hK y (.inr (.inr (.inr hy)))))
  refine ⟨s', w₁.steps.trans st', pc', by rw [out', w₁.output_eq], ?_⟩
  have := w₁.cost_le
  omega

/-! ## The bridge -/

theorem compile_runs {P : MachineProgram} (hP : RamSupported P = true) {l out : List ℕ} {c a : ℕ}
    (h : Cost.RunsBody P 0 [encodeValue l.toArray] (encodeValue out) c)
    (ha : limbs (heapBound P l.length c) ≤ a) :
    ∃ s', Steps (compile P) (initState l) s' ∧ (compile P)[s'.pc]? = none ∧ s'.output = out ∧
      s'.cost ≤ ramPrice P a l.length out.length c := by
  have hW : 2 * 1 ≤ ((layoutOf P).maxFrame + 2) * (c + 1) :=
    Nat.mul_le_mul (Nat.le_add_left 2 _) (Nat.le_add_left 1 c)
  obtain ⟨s₁, w₁, pc₁, hHP₁, h₁, hf₁, -⟩ := prelude_spec (P := P) (l := l)
    (Hmax := heapBound P l.length c) (by simp only [heapBound]; omega) ha
  obtain ⟨s₂, D₂, st₂, pc₂, -, h₂, -, -, hv₂, -, -, cost₂, -, out₂⟩ :=
    (simulate_all hP ha).2.2 0 _ _ c h pc₁ h₁ hf₁
      (by rw [hHP₁]; simp only [heapBound]; omega)
  obtain ⟨s₃, st₃, pc₃, out₃, cost₃⟩ := epilogue_spec ha pc₂ h₂ hv₂
  refine ⟨s₃, w₁.steps.trans (st₂.trans st₃), ?_, ?_, ?_⟩
  · rw [pc₃, ← compile_length]; exact List.getElem?_eq_none (Nat.le_refl _)
  · rw [out₃, out₂, w₁.output_eq]; rfl
  · have := w₁.cost_le
    simp only [ramPrice, preludePrice, priceFactor, reserve, bodyOverhead, initState,
      Nat.mul_succ] at cost₂ this ⊢
    omega

/-- **The bridge**: the compiled program outputs what function `0` returns, within `ramPrice`. -/
theorem outputWithin_compile {P : MachineProgram} (hP : RamSupported P = true) {l out : List ℕ}
    {c a S B : ℕ} (h : Cost.RunsBody P 0 [encodeValue l.toArray] (encodeValue out) c)
    (hS : (compile P).size ≤ S) (ha : limbs (heapBound P l.length c) ≤ a)
    (hB : ramPrice P a l.length out.length c ≤ B) :
    Machine.outputWithin (compile P) S B l = some out := by
  obtain ⟨s', hs, hend, hout, hcost⟩ := compile_runs hP h ha
  have hr : Machine.run (compile P) (B + 1) (initState l) = some s' :=
    run_of_steps hs hend (by simp only [initState]; omega)
  unfold Machine.outputWithin
  rw [ite_eq_left hS]
  change (Machine.run (compile P) (B + 1) (initState l)).bind _ = _
  rw [hr]
  simp only [Option.bind_some]
  rw [ite_eq_left (by omega), hout]

/-- Any output is the run's. -/
theorem outputWithin_compile_eq {P : MachineProgram} (hP : RamSupported P = true)
    {l out : List ℕ} {c S B : ℕ} {w : List ℕ}
    (h : Cost.RunsBody P 0 [encodeValue l.toArray] (encodeValue out) c)
    (hw : Machine.outputWithin (compile P) S B l = some w) : w = out := by
  obtain ⟨s', hs, hend, hout, -⟩ := compile_runs hP h (Nat.le_refl _)
  unfold Machine.outputWithin at hw
  split_ifs at hw
  change (Machine.run (compile P) (B + 1) (initState l)).bind _ = _ at hw
  obtain ⟨s'', hr, hw⟩ := Option.bind_eq_some_iff.1 hw
  rw [run_eq_of_steps hs hend hr] at hw
  split_ifs at hw
  cases hw
  exact hout

end

end LeanVM.Ram
