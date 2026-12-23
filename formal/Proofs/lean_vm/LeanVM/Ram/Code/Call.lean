module

public import LeanVM.Ram.Compile
public import LeanVM.Ram.Steps
import LeanVM.Ram.Code.Basic

/-!
# Calls' code

The arguments forwarded into the callee's frame (`fwdArgs_spec`), a closure's captured values copied
in front of them (`copyLoop_spec`), the return address and the jump (`callCoreI_spec`).
-/

namespace LeanVM.Ram

open LeanVM.Ram.Lang (MachineValue MachineProgram Term PrimitiveOperation limbs_mono one_le_limbs)
open LeanVM.CostMachine (Instruction Program State Op limbs)

@[expose] public section

/-! ## Layout facts -/

section LayoutFacts

variable (P : MachineProgram)

theorem pool_le_heapBase :
    (layoutOf P).poolBase + (layoutOf P).poolSize ≤ (layoutOf P).heapBase := by
  rw [layoutOf_heapBase, layoutOf_jtBase, layoutOf_tagBase]; omega

theorem maxFrame_add_three_le_poolSize : (layoutOf P).maxFrame + 3 ≤ (layoutOf P).poolSize := by
  rw [layoutOf_poolSize]; omega

theorem argCap_add_two_le_maxFrame : (layoutOf P).argCap + 2 ≤ (layoutOf P).maxFrame := by
  rw [layoutOf_maxFrame]; omega

end LayoutFacts

/-! ## Argument lists -/

theorem subOf_next_le {o? : Option Operand} {next : ℕ} {r : List Instruction × ℕ}
    (h : o? = none → next + 1 ≤ r.2) : next ≤ (subOf o? next r).2.2 := by
  cases o? with
  | some o => exact Nat.le_refl _
  | none => exact Nat.le_trans (Nat.le_succ _) (h rfl)

theorem compileArgs_next_le (L : Layout) (ops : List Operand) :
    ∀ (next pc : ℕ) (ts : List Term), next ≤ (compileArgs L ops next pc ts).2.2
  | _, _, [] => Nat.le_refl _
  | next, pc, t :: ts => by
    simp only [compileArgs]
    exact Nat.le_trans (subOf_next_le fun _ ↦ compileTerm_next_le ..) (compileArgs_next_le ..)

/-! ## Snippets -/

theorem upd_ne {m m' : ℕ → ℕ} {r v x : ℕ} (hm : m' = Function.update m r v) (hx : x ≠ r) :
    m' x = m x := by
  rw [hm, Function.update_of_ne hx]

theorem upd_eq {m m' : ℕ → ℕ} {r v : ℕ} (hm : m' = Function.update m r v) : m' r = v := by
  rw [hm, Function.update_self]

theorem CodeAt.get {Q : Program} {pc : ℕ} {code : List Instruction} (h : CodeAt Q pc code)
    {i : ℕ} {x : Instruction} (hx : code[i]? = some x) : CodeAt Q (pc + i) [x] :=
  codeAt_singleton.2 (codeAt_iff.1 h i x hx)

theorem StepsWithin.ofSteps {Q : Program} {s s' : State} {c : ℕ} (h : Steps Q s s')
    (hc : s'.cost ≤ s.cost + c) (hi : s'.input = s.input) (ho : s'.output = s.output) :
    StepsWithin Q s s' c :=
  ⟨h, hc, hi, ho⟩

theorem reg_ne {r x : ℕ} (hr : r < regEnd) (hx : regEnd ≤ x) : x ≠ r := by omega

/-- `fwdArgs`: operand `j` to `m[X] + j0 + j`, read from the frame at `fp`. -/
theorem fwdArgs_spec {Q : Program} {L : Layout} {a H B fp X : ℕ} (hXr : X < regEnd)
    (hXT : X ≠ rT) (hXV : X ≠ rV) (hrp : regEnd ≤ L.poolBase)
    (hpB : L.poolBase + L.poolSize ≤ B) (ha : limbs H ≤ a) (ha1 : 1 ≤ a) :
    ∀ (os : List Operand) (j0 : ℕ) {s : State} {pc : ℕ},
    CodeAt Q pc (fwdArgs L X j0 os) → s.pc = pc → s.m X = B → s.m rFP = fp →
    (∀ n, n < L.poolSize → s.m (L.poolBase + n) = n) →
    (∀ off, Operand.slot off ∈ os → off < L.poolSize ∧ regEnd ≤ fp + off ∧ fp + off < B) →
    j0 + os.length ≤ L.poolSize → B + j0 + os.length ≤ H →
    ∃ s', StepsWithin Q s s' (os.length * (4 * a)) ∧ s'.pc = pc + (fwdArgs L X j0 os).length ∧
      (∀ x, x ≠ rT → x ≠ rV → (x < B + j0 ∨ B + j0 + os.length ≤ x) → s'.m x = s.m x) ∧
      (∀ j o, os[j]? = some o → s'.m (B + j0 + j) = o.read s.m fp)
  | [], _, s, pc, _, hpc, _, _, _, _, _, _ =>
    ⟨s, (StepsWithin.refl _ s).mono (Nat.zero_le _), by rw [hpc]; rfl, fun _ _ _ _ ↦ rfl,
      fun _ _ h ↦ nomatch h⟩
  | o :: os, j0, s, pc, hc, hpc, hX, hfp, hpool, hslot, hj, hH => by
    have hB : regEnd ≤ B := by omega
    have hne : ∀ x, regEnd ≤ x → x ≠ rT ∧ x ≠ rV := fun x hx ↦
      ⟨reg_ne (by native_decide) hx, reg_ne (by native_decide) hx⟩
    simp only [List.length_cons] at hj hH
    have hslot0 : ∀ off, o = .slot off → off < L.poolSize ∧ regEnd ≤ fp + off ∧ fp + off < B :=
      fun off ho ↦ hslot off (ho ▸ List.mem_cons_self ..)
    have hc' := hc
    simp only [fwdArgs] at hc'
    obtain ⟨s₁, h₁, hpc₁, hm₁, hR₁, hcost₁, hin₁, hout₁⟩ := fetchI_spec (a := a) (R := rV)
      (by rw [hpc]; exact hc'.left.left)
      (fun off ho ↦ by rw [hfp]; exact (hne _ (hslot0 off ho).2.1).1) ha1
      (fun off ho ↦ hpool off (hslot0 off ho).1)
      (fun off ho ↦ by
        rw [hfp]; exact Nat.le_trans (limbs_mono (by have := hslot0 off ho; omega)) ha)
    have hX₁ : s₁.m X = B := (hm₁ X hXT hXV).trans hX
    obtain ⟨s₂, h₂, hpc₂, hm₂⟩ := fwdI_spec (a := a) hc'.left.right (by rw [hpc₁, hpc])
      (by native_decide)
      (by rw [hm₁ _ (hne _ (by omega)).1 (hne _ (by omega)).2]; exact hpool j0 (by omega))
      (by rw [hX₁]; exact Nat.le_trans (limbs_mono (by omega)) ha)
    rw [hX₁] at hm₂
    have hm₂' : ∀ x, x ≠ rT → x ≠ rV → x ≠ B + j0 → s₂.m x = s.m x := by
      intro x h1 h2 h3
      rw [hm₂, Function.update_of_ne h3, Function.update_of_ne h1, hm₁ x h1 h2]
    obtain ⟨s₃, h₃, hpc₃, hm₃, hcell₃⟩ := fwdArgs_spec hXr hXT hXV hrp hpB ha ha1 os (j0 + 1)
      hc'.right (by rw [hpc₂, List.length_append, fwdI_length, Nat.add_assoc])
      (by rw [hm₂' X hXT hXV (by omega), hX])
      (by rw [hm₂' rFP (by native_decide) (by native_decide) (reg_ne (by native_decide) (by omega)).symm, hfp])
      (fun n hn ↦ by
        rw [hm₂' _ (hne _ (by omega)).1 (hne _ (by omega)).2 (by omega)]; exact hpool n hn)
      (fun off ho ↦ hslot off (List.mem_cons_of_mem _ ho)) (by omega) (by omega)
    refine ⟨s₃, ((StepsWithin.ofSteps h₁ hcost₁ hin₁ hout₁).trans h₂ |>.trans h₃).mono ?_, ?_, ?_,
      ?_⟩
    · simp only [List.length_cons, Nat.succ_mul]; omega
    · rw [hpc₃]; simp only [fwdArgs, List.length_append, fwdI_length]; omega
    · intro x h1 h2 hx
      simp only [List.length_cons] at hx
      rw [hm₃ x h1 h2 (by omega), hm₂' x h1 h2 (by omega)]
    · intro j o' hj'
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj'
        subst hj'
        rw [Nat.add_zero, hm₃ _ (hne _ (by omega)).1 (hne _ (by omega)).2 (by omega), hm₂,
          Function.update_self, hR₁, hfp]
      | succ j =>
        simp only [List.getElem?_cons_succ] at hj'
        rw [show B + j0 + (j + 1) = B + (j0 + 1) + j by omega, hcell₃ j o' hj']
        cases o' with
        | slot off =>
          have := hslot off (List.mem_cons_of_mem _ (List.mem_of_getElem? hj'))
          simp only [Operand.read]
          exact hm₂' _ (hne _ (by omega)).1 (hne _ (by omega)).2 (by omega)
        | imm n => rfl

theorem add_price_le {x y a H : ℕ} (h : x + y ≤ H) (ha : limbs H ≤ a) :
    Op.price .add x y ≤ a := by
  simp only [Op.price, Op.eval]
  exact Nat.max_le.2 ⟨Nat.le_trans (limbs_mono h) ha, Nat.max_le.2
    ⟨Nat.le_trans (limbs_mono (by omega)) ha, Nat.le_trans (limbs_mono (by omega)) ha⟩⟩

theorem lt_price_le {x y a H : ℕ} (h : x ≤ H) (ha : limbs H ≤ a) :
    Op.price .lessThan x y ≤ a := by
  simp only [Op.price]
  exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (limbs_mono h) ha)

/-- `callCoreI`: the caller's frame pointer and the return address at `B = m[rHP]`,
`rFP := B`. -/
theorem callCoreI_spec {Q : Program} {L : Layout} {a pc ret B fp : ℕ} {s : State}
    (hc : CodeAt Q pc (callCoreI L ret)) (hpc : s.pc = pc) (hB : s.m rHP = B)
    (hfp : s.m rFP = fp) (h0 : s.m rZero = 0) (hp1 : s.m (L.poolBase + 1) = 1)
    (hBr : regEnd ≤ B) (hpB : L.poolBase + 1 < B) (ha : limbs (B + 1) ≤ a) :
    ∃ s', StepsWithin Q s s' (4 * a + 1) ∧ s'.pc = pc + 5 ∧ s'.m B = fp ∧ s'.m (B + 1) = ret ∧
      s'.m rFP = B ∧
      ∀ x, x ≠ rT → x ≠ rV → x ≠ rFP → x ≠ B → x ≠ B + 1 → s'.m x = s.m x := by
  have hBne : ∀ r, r < regEnd → r ≠ B ∧ r ≠ B + 1 := fun r hr ↦
    ⟨(reg_ne hr hBr).symm, (reg_ne hr (by omega)).symm⟩
  have ha1 : 1 ≤ a := Nat.le_trans (one_le_limbs _) ha
  obtain ⟨s₁, h₁, hpc₁, hm₁⟩ := store_spec (x := rHP) (v := rFP) (hc.get (i := 0) rfl)
    (by omega)
  rw [hB, hfp] at hm₁
  rw [hB] at h₁
  have hHP₁ : s₁.m rHP = B := by rw [upd_ne hm₁ (hBne _ (by native_decide)).1, hB]
  obtain ⟨s₂, h₂, hpc₂, hm₂⟩ := addrI_spec (L := L) (X := rHP) (j := 1) (a := a)
    (hc.get (i := 1) rfl) (by omega) (by rw [upd_ne hm₁ (by omega)]; exact hp1)
    (by rw [hHP₁]; exact ha)
  rw [hHP₁] at hm₂
  obtain ⟨s₃, h₃, hpc₃, hm₃⟩ := const_spec (d := rV) (n := ret) (hc.get (i := 2) rfl) (by omega)
  have hT₃ : s₃.m rT = B + 1 := by rw [upd_ne hm₃ (by native_decide), upd_eq hm₂]
  obtain ⟨s₄, h₄, hpc₄, hm₄⟩ := store_spec (x := rT) (v := rV) (hc.get (i := 3) rfl) (by omega)
  rw [hT₃, upd_eq hm₃] at hm₄
  rw [hT₃] at h₄
  have hlow₄ : ∀ x, x < regEnd → x ≠ rT → x ≠ rV → s₄.m x = s.m x := fun x hx h1 h2 ↦ by
    rw [upd_ne hm₄ (hBne x hx).2, upd_ne hm₃ h2, upd_ne hm₂ h1, upd_ne hm₁ (hBne x hx).1]
  obtain ⟨s₅, h₅, hpc₅, hm₅⟩ := op_spec (o := .add) (d := rFP) (x := rHP) (y := rZero)
    (hc.get (i := 4) rfl) (by omega)
  rw [hlow₄ rHP (by native_decide) (by native_decide) (by native_decide), hB,
    hlow₄ rZero (by native_decide) (by native_decide) (by native_decide), h0] at hm₅ h₅
  refine ⟨s₅, (((h₁.trans h₂).trans h₃).trans h₄ |>.trans h₅).mono ?_, by omega, ?_, ?_, ?_, ?_⟩
  · have := add_price_le (x := B) (y := 0) (Nat.le_succ B) ha
    have : limbs B ≤ limbs (B + 1) := limbs_mono (Nat.le_succ B)
    omega
  · rw [upd_ne hm₅ (hBne _ (by native_decide)).1.symm, upd_ne hm₄ (by omega), upd_ne hm₃
      (hBne _ (by native_decide)).1.symm, upd_ne hm₂ (hBne _ (by native_decide)).1.symm, upd_eq hm₁]
  · rw [upd_ne hm₅ (hBne _ (by native_decide)).2.symm, upd_eq hm₄]
  · rw [upd_eq hm₅]; rfl
  · intro x h1 h2 h3 h4 h5
    rw [upd_ne hm₅ h3, upd_ne hm₄ h5, upd_ne hm₃ h2, upd_ne hm₂ h1, upd_ne hm₁ h4]

/-! ## A body from its entry to its return -/

theorem argOps_getElem? {L : Layout} {i : ℕ} (hi : i < L.argCap) :
    (argOps L)[i]? = some (.slot (2 + i)) := by
  simp [argOps, hi]

theorem argOps_slot {L : Layout} {off : ℕ} (h : Operand.slot off ∈ argOps L) :
    off < 2 + L.argCap := by
  simp only [argOps, List.mem_map, List.mem_range, Operand.slot.injEq] at h
  obtain ⟨j, hj, rfl⟩ := h
  omega

/-! ## A call -/

@[simp] theorem callCoreI_length (L : Layout) (r : ℕ) : (callCoreI L r).length = 5 := rfl

theorem callI_length (L : Layout) (f : ℕ) (os : List Operand) (p : ℕ) (dest : Dest) :
    (callI L f os p dest).length = (fwdArgs L rHP 2 os).length + 9 := by
  simp only [callI, List.length_append, callCoreI_length, jmpI_length, putI_length]

/-! ## A child's operand -/

/-! ## The copy loop -/

theorem copyLoop_iter {Q : Program} {a H p src dst n : ℕ} {s₀ : State}
    (hc : CodeAt Q p (copyLoopI p rS rE rD)) (h1 : s₀.m rOne = 1) (hE : s₀.m rE = src + n)
    (hsd : src + n ≤ dst) (hsr : regEnd ≤ src) (hH : dst + n ≤ H) (ha : limbs H ≤ a) :
    ∀ (k i : ℕ) (s : State), i + k = n → s.pc = p + 6 → s.m rS = src + i → s.m rD = dst + i →
      (∀ x, x ≠ rT → x ≠ rV → x ≠ rC → x ≠ rS → x ≠ rD → (x < dst ∨ dst + i ≤ x) →
        s.m x = s₀.m x) →
      (∀ j, j < i → s.m (dst + j) = s₀.m (src + j)) →
      ∃ s', StepsWithin Q s s' (k * (5 * a + 2) + a + 2) ∧ s'.pc = p + 9 ∧ s'.m rD = dst + n ∧
        (∀ x, x ≠ rT → x ≠ rV → x ≠ rC → x ≠ rS → x ≠ rD → (x < dst ∨ dst + n ≤ x) →
          s'.m x = s₀.m x) ∧
        (∀ j, j < n → s'.m (dst + j) = s₀.m (src + j)) := by
  have i2 : CodeAt Q (p + 2) [.load rV rS] := hc.get (i := 2) rfl
  have i3 : CodeAt Q (p + 3) [.store rD rV] := hc.get (i := 3) rfl
  have i4 : CodeAt Q (p + 4) [.op .add rS rS rOne] := hc.get (i := 4) rfl
  have i5 : CodeAt Q (p + 5) [.op .add rD rD rOne] := hc.get (i := 5) rfl
  have i6 : CodeAt Q (p + 6) [.op .lessThan rC rS rE] := hc.get (i := 6) rfl
  have i7 : CodeAt Q (p + 7) [.const rT (p + 2)] := hc.get (i := 7) rfl
  have i8 : CodeAt Q (p + 8) [.jumpIf rC rT] := hc.get (i := 8) rfl
  have hlow : ∀ r, r < regEnd → r < dst := fun r hr ↦ by omega
  have hrd : ∀ r j, r < regEnd → r ≠ dst + j := fun r j hr ↦ (reg_ne hr (by omega)).symm
  have hrs : ∀ r j, r < regEnd → r ≠ src + j := fun r j hr ↦ (reg_ne hr (by omega)).symm
  intro k
  induction k with
  | zero =>
    intro i s hik hpc hS hD hkeep hcopy
    obtain rfl : i = n := by omega
    have hE' : s.m rE = src + i :=
      (hkeep rE (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
        (.inl (hlow _ (by native_decide)))).trans hE
    obtain ⟨s₁, h₁, hpc₁, hm₁⟩ := op_spec i6 hpc
    rw [hS, hE'] at hm₁ h₁
    obtain ⟨s₂, h₂, hpc₂, hm₂⟩ := const_spec i7 hpc₁
    obtain ⟨s₃, h₃, hpc₃, hm₃⟩ := jumpIf_spec i8 hpc₂
    have hC : s₂.m rC = 0 := by
      rw [upd_ne hm₂ (by native_decide), upd_eq hm₁]; simp [Op.eval]
    rw [hC] at hpc₃
    have hsame : ∀ x, x ≠ rT → x ≠ rC → s₃.m x = s.m x := fun x h1 h2 ↦ by
      rw [hm₃, upd_ne hm₂ h1, upd_ne hm₁ h2]
    refine ⟨s₃, ((h₁.trans h₂).trans h₃).mono ?_, by simp at hpc₃; omega, ?_, ?_, ?_⟩
    · have := lt_price_le (x := src + i) (y := src + i) (H := H) (by omega) ha
      omega
    · rw [hsame _ (by native_decide) (by native_decide), hD]
    · intro x h1 h2 h3 h4 h5 hx
      rw [hsame x h1 h3]; exact hkeep x h1 h2 h3 h4 h5 hx
    · intro j hj
      rw [hsame _ (hrd _ _ (by native_decide)).symm (hrd _ _ (by native_decide)).symm]; exact hcopy j hj
  | succ k ih =>
    intro i s hik hpc hS hD hkeep hcopy
    have hE' : s.m rE = src + n :=
      (hkeep rE (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
        (.inl (hlow _ (by native_decide)))).trans hE
    obtain ⟨s₁, h₁, hpc₁, hm₁⟩ := op_spec i6 hpc
    rw [hS, hE'] at hm₁ h₁
    obtain ⟨s₂, h₂, hpc₂, hm₂⟩ := const_spec i7 hpc₁
    obtain ⟨s₃, h₃, hpc₃, hm₃⟩ := jumpIf_spec i8 hpc₂
    have hC : s₂.m rC = 1 := by
      rw [upd_ne hm₂ (by native_decide), upd_eq hm₁]; simp [Op.eval]; omega
    rw [hC, upd_eq hm₂] at hpc₃
    simp only [ne_eq, one_ne_zero, not_false_eq_true, ite_true] at hpc₃
    have hs₃ : ∀ x, x ≠ rT → x ≠ rC → s₃.m x = s.m x := fun x h1 h2 ↦ by
      rw [hm₃, upd_ne hm₂ h1, upd_ne hm₁ h2]
    obtain ⟨s₄, h₄, hpc₄, hm₄⟩ := load_spec i2 hpc₃
    have hS₃ : s₃.m rS = src + i := by rw [hs₃ _ (by native_decide) (by native_decide), hS]
    have hv : s₃.m (src + i) = s₀.m (src + i) := by
      rw [hs₃ _ (hrs _ _ (by native_decide)).symm (hrs _ _ (by native_decide)).symm]
      exact hkeep _ (hrs _ _ (by native_decide)).symm (hrs _ _ (by native_decide)).symm
        (hrs _ _ (by native_decide)).symm (hrs _ _ (by native_decide)).symm (hrs _ _ (by native_decide)).symm
        (.inl (by omega))
    rw [hS₃, hv] at hm₄
    rw [hS₃] at h₄
    obtain ⟨s₅, h₅, hpc₅, hm₅⟩ := store_spec i3 hpc₄
    have hD₄ : s₄.m rD = dst + i := by
      rw [upd_ne hm₄ (by native_decide), hs₃ _ (by native_decide) (by native_decide), hD]
    rw [hD₄, upd_eq hm₄] at hm₅
    rw [hD₄] at h₅
    obtain ⟨s₆, h₆, hpc₆, hm₆⟩ := op_spec i4 hpc₅
    have hS₅ : s₅.m rS = src + i := by
      rw [upd_ne hm₅ (hrd _ _ (by native_decide)), upd_ne hm₄ (by native_decide), hS₃]
    have hO₅ : s₅.m rOne = 1 := by
      rw [upd_ne hm₅ (hrd _ _ (by native_decide)), upd_ne hm₄ (by native_decide),
        hs₃ _ (by native_decide) (by native_decide), hkeep _ (by native_decide) (by native_decide) (by native_decide) (by native_decide)
          (by native_decide) (.inl (hlow _ (by native_decide))), h1]
    rw [hS₅, hO₅] at hm₆ h₆
    obtain ⟨s₇, h₇, hpc₇, hm₇⟩ := op_spec i5 hpc₆
    have hD₆ : s₆.m rD = dst + i := by
      rw [upd_ne hm₆ (by native_decide), upd_ne hm₅ (hrd _ _ (by native_decide)), hD₄]
    have hO₆ : s₆.m rOne = 1 := by rw [upd_ne hm₆ (by native_decide), hO₅]
    rw [hD₆, hO₆] at hm₇ h₇
    have hs₇ : ∀ x, x ≠ rT → x ≠ rV → x ≠ rC → x ≠ rS → x ≠ rD → x ≠ dst + i →
        s₇.m x = s.m x := fun x h1 h2 h3 h4 h5 h6 ↦ by
      rw [upd_ne hm₇ h5, upd_ne hm₆ h4, upd_ne hm₅ h6, upd_ne hm₄ h2, hs₃ x h1 h3]
    obtain ⟨s', h', hpc', hD', hkeep', hcopy'⟩ := ih (i + 1) s₇ (by omega) (by rw [hpc₇])
      (by rw [upd_ne hm₇ (by native_decide), upd_eq hm₆]; rfl) (by rw [upd_eq hm₇]; rfl)
      (fun x h1 h2 h3 h4 h5 hx ↦ by
        rw [hs₇ x h1 h2 h3 h4 h5 (by omega)]; exact hkeep x h1 h2 h3 h4 h5 (by omega))
      (fun j hj ↦ by
        by_cases hji : j = i
        · subst hji
          rw [upd_ne hm₇ (hrd _ _ (by native_decide)).symm, upd_ne hm₆ (hrd _ _ (by native_decide)).symm,
            upd_eq hm₅]
        · rw [hs₇ _ (hrd _ _ (by native_decide)).symm (hrd _ _ (by native_decide)).symm
            (hrd _ _ (by native_decide)).symm (hrd _ _ (by native_decide)).symm (hrd _ _ (by native_decide)).symm
            (by omega)]
          exact hcopy j (by omega))
    refine ⟨s', ((((((h₁.trans h₂).trans h₃).trans h₄).trans h₅).trans h₆).trans h₇ |>.trans
      h').mono ?_, hpc', hD', hkeep', hcopy'⟩
    have := lt_price_le (x := src + i) (y := src + n) (H := H) (by omega) ha
    have := add_price_le (x := src + i) (y := 1) (H := H) (by omega) ha
    have := add_price_le (x := dst + i) (y := 1) (H := H) (by omega) ha
    have : limbs (src + i) ≤ a := Nat.le_trans (limbs_mono (by omega)) ha
    have : limbs (dst + i) ≤ a := Nat.le_trans (limbs_mono (by omega)) ha
    have : (k + 1) * (5 * a + 2) = k * (5 * a + 2) + (5 * a + 2) := Nat.succ_mul _ _
    omega

/-- The copy loop: `[src, src + n)` to `[dst, dst + n)`, `rD` left at `dst + n`. -/
theorem copyLoop_spec {Q : Program} {a H p src dst n : ℕ} {s : State}
    (hc : CodeAt Q p (copyLoopI p rS rE rD)) (hpc : s.pc = p) (h1 : s.m rOne = 1)
    (hS : s.m rS = src) (hE : s.m rE = src + n) (hD : s.m rD = dst)
    (hsd : src + n ≤ dst) (hsr : regEnd ≤ src) (hH : dst + n ≤ H) (ha : limbs H ≤ a) :
    ∃ s', StepsWithin Q s s' (n * (5 * a + 2) + a + 4) ∧ s'.pc = p + 9 ∧ s'.m rD = dst + n ∧
      (∀ x, x ≠ rT → x ≠ rV → x ≠ rC → x ≠ rS → x ≠ rD → (x < dst ∨ dst + n ≤ x) →
        s'.m x = s.m x) ∧
      (∀ i, i < n → s'.m (dst + i) = s.m (src + i)) := by
  obtain ⟨s₁, h₁, hpc₁, hm₁⟩ := jmpI_spec hc.left.left hpc h1
  obtain ⟨s', h', hpc', hD', hkeep', hcopy'⟩ := copyLoop_iter hc h1 hE hsd hsr hH ha n 0 s₁
    (by omega) hpc₁ (by rw [upd_ne hm₁ (by native_decide), hS]; rfl)
    (by rw [upd_ne hm₁ (by native_decide), hD]; rfl)
    (fun x h _ _ _ _ _ ↦ upd_ne hm₁ h) (fun _ h ↦ absurd h (Nat.not_lt_zero _))
  exact ⟨s', (h₁.trans h').mono (by omega), hpc', hD', hkeep', hcopy'⟩

/-! ## A closure's application -/

theorem CodeAt.of_eq {Q : Program} {pc pc' : ℕ} {code : List Instruction} (h : CodeAt Q pc code)
    (e : pc = pc') : CodeAt Q pc' code :=
  e ▸ h

end

end LeanVM.Ram
