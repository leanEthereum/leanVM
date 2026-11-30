module

public import LeanVM.Ram.Sim
public import LeanVM.Ram.Steps
public import LeanVM.Ram.Repr
public import LeanVM.Ram.SimLemmas
public import LeanVM.Ram.Code.Call

/-!
# The simulation of calls

A call (the arguments forwarded into the callee's frame, the return address, the jump; the result
from `rRes`), a closure's application (its captured values copied in front of the arguments), and
a body from its entry to its return.
-/

namespace LeanVM.Ram

open LeanVM.Cost (MachineValue MachineProgram Term PrimitiveOperation limbs_mono one_le_limbs)

open LeanVM.Machine (Instruction Program State Op limbs)

@[expose] public section

/-! ## Layout facts -/

section LayoutFacts

variable (P : MachineProgram)

end LayoutFacts

/-! ## Argument lists -/

/-! ## Snippets -/

/-! ## A body from its entry to its return -/

/-- A body from its entry to its return: the prologue allocates the frame and freezes the call's
cells, the body's code writes `rRes`, the epilogue restores `rFP` and jumps back. -/
theorem sim_body {P : MachineProgram} {a Hmax : ℕ} {f : ℕ} {b : Term} {vs : List MachineValue}
    {v : MachineValue} {c : ℕ} (hP : RamSupported P = true) (ha : limbs Hmax ≤ a)
    (hb : P[f]? = some b) (h : SimTerm P a Hmax vs b v c) :
    SimBody P a Hmax f vs v c := by
  intro s D callerFp ret
  dsimp only
  intro hpc hInv hCF hHeap
  have ha1 : 1 ≤ a := Nat.le_trans (one_le_limbs _) ha
  have hlim : ∀ x, x ≤ Hmax → limbs x ≤ a := fun x hx ↦ Nat.le_trans (limbs_mono hx) ha
  have hFS := frameSize_le_maxFrame (P := P) f
  have hA2 := two_add_argCap_le_frameSize (P := P) f
  have hPS := maxFrame_add_three_le_poolSize P
  have hRH := regEnd_le_heapBase (P := P)
  have hmul : ((layoutOf P).maxFrame + 2) * (c + 1) =
      ((layoutOf P).maxFrame + 2) * c + ((layoutOf P).maxFrame + 2) := Nat.mul_succ _ _
  have hfpH : (layoutOf P).heapBase ≤ s.m rFP := hCF.hpEq ▸ hInv.hp.1
  have hHP := hCF.hpEq
  have hcb := compile_body_at hP hb
  simp only [compileBody] at hcb
  have hcode : CodeAt (compile P) ((layoutOf P).entry f + 1)
      (compileTerm (layoutOf P) (argOps (layoutOf P)) (2 + (layoutOf P).argCap)
        ((layoutOf P).entry f + 1) .res b).1 := hcb.left.right
  -- the prologue
  obtain ⟨s₁, h₁, hpc₁, hm₁⟩ := op_spec (o := .add) (d := rHP) (x := rFP)
    (y := (layoutOf P).poolBase + (layoutOf P).frameSize f) hcb.left.left hpc
  rw [(hInv.static.1 _ (by omega)).2] at hm₁ h₁
  simp only [Op.eval] at hm₁
  have hHP₁ : s₁.m rHP = s.m rFP + (layoutOf P).frameSize f := upd_eq hm₁
  have hFP₁ : s₁.m rFP = s.m rFP := upd_ne hm₁ (by decide)
  have hsame₁ : ∀ x, x ≠ rHP → s₁.m x = s.m x := fun x hx ↦ upd_ne hm₁ hx
  let D₁ : ℕ → Prop := fun y ↦ D y ∨ y = s.m rFP ∨ y = s.m rFP + 1 ∨
    ∃ j, j < vs.length ∧ y = s.m rFP + 2 + j
  have hE₁ : Extends D D₁ s.m s₁.m := by
    have : Extends D D s.m s₁.m := by rw [hm₁]; exact Extends.update_reg (by decide) hInv.noReg
    exact this.trans (Extends.of_imp fun _ ↦ Or.inl)
  have hvs := hCF.argsLen
  have hInv₁ : Inv (layoutOf P) D₁ s₁ Hmax := by
    refine (hInv.bump hm₁ (by omega) (by omega)).extend (fun _ ↦ Or.inl) fun x hx ↦ ?_
    rcases hx with hx | rfl | rfl | ⟨j, hj, rfl⟩
    · exact .inl hx
    · exact .inr ⟨by omega, by omega⟩
    · exact .inr ⟨by omega, by omega⟩
    · exact .inr ⟨by omega, by omega⟩
  have hFI₁ : FrameInv (layoutOf P) D₁ s₁ f (s.m rFP) (2 + (layoutOf P).argCap) := by
    refine ⟨hFP₁, ⟨hfpH, by omega⟩, fun j hj hj' hD ↦ ?_⟩
    rcases hD with hD | hD | hD | ⟨j', hj'', hD⟩
    · exact hInv.fresh _ (by omega) hD
    · omega
    · omega
    · omega
  have hEnv₁ : EnvOK (layoutOf P) D₁ s₁.m (s.m rFP) (argOps (layoutOf P)) vs := by
    intro i u hu
    have hi : i < vs.length := (List.getElem?_eq_some_iff.1 hu).1
    refine ⟨_, argOps_getElem? (by omega), fun off ho ↦ ?_, ?_⟩
    · cases ho; exact .inr (.inr (.inr ⟨i, hi, by omega⟩))
    · show ValRep _ _ _ (s₁.m (s.m rFP + (2 + i))) u
      rw [hsame₁ _ (reg_ne (by decide) (by omega)), ← Nat.add_assoc]
      exact (hCF.args i u hu).mono hE₁
  obtain ⟨s₂, D₂, h₂, hpc₂, hInv₂, hFI₂, hE₂, hFp₂, hres₂, hHP₂, hHP₂', hcost₂, hin₂, hout₂⟩ :=
    h.2 ⟨f, b, hb, .refl⟩ hcode hpc₁
      (compileTerm_slots_le_temps hP hb _) hInv₁ hFI₁ hEnv₁ (fun _ ho ↦ argOps_slot ho) trivial
      (by omega)
  have hFP₂ : s₂.m rFP = s.m rFP := hFI₂.fpReg
  have hret₂ : s₂.m (s.m rFP + 1) = ret := by
    rw [(hE₂ _ (.inr (.inr (.inl rfl)))).2, hsame₁ _ (reg_ne (by decide) (by omega))]
    exact hCF.retAddr
  have hcal₂ : s₂.m (s.m rFP) = callerFp := by
    rw [(hE₂ _ (.inr (.inl rfl))).2, hsame₁ _ (reg_ne (by decide) (by omega))]
    exact hCF.caller
  have hlen : ∀ (X : List Instruction), (prologueI (layoutOf P) f ++ X).length = 1 + X.length :=
    fun X ↦ by simp only [prologueI, List.length_append, List.length_singleton]
  have hcr := hcb.right
  rw [hlen] at hcr
  -- the return
  obtain ⟨s₃, h₃, hpc₃, hm₃⟩ := addrI_spec (L := layoutOf P) (X := rFP) (j := 1) (a := a)
    (hcr.get (i := 0) rfl) (by omega) (hInv₂.static.1 1 (by omega)).2
    (hlim _ (by rw [hFP₂]; have := hFI₂.inHeap.2; have := hInv₂.hp.2; omega))
  rw [hFP₂] at hm₃
  obtain ⟨s₄, h₄, hpc₄, hm₄⟩ := load_spec (d := rT) (x := rT) (hcr.get (i := 1) rfl) (by omega)
  rw [upd_eq hm₃, upd_ne hm₃ (reg_ne (by decide) (by omega)), hret₂] at hm₄
  rw [upd_eq hm₃] at h₄
  obtain ⟨s₅, h₅, hpc₅, hm₅⟩ := load_spec (d := rFP) (x := rFP) (hcr.get (i := 2) rfl)
    (by omega)
  have hFP₄ : s₄.m rFP = s.m rFP := by rw [upd_ne hm₄ (by decide), upd_ne hm₃ (by decide), hFP₂]
  rw [hFP₄, upd_ne hm₄ (reg_ne (by decide) (by omega)), upd_ne hm₃ (reg_ne (by decide) (by omega)),
    hcal₂] at hm₅
  rw [hFP₄] at h₅
  obtain ⟨s₆, h₆, hpc₆, hm₆⟩ := jumpIf_spec (c := rOne) (x := rT) (hcr.get (i := 3) rfl)
    (by omega)
  have hsame₅ : ∀ x, x ≠ rT → x ≠ rFP → s₆.m x = s₂.m x := fun x h1 h2 ↦ by
    rw [hm₆, upd_ne hm₅ h2, upd_ne hm₄ h1, upd_ne hm₃ h1]
  have hInv₆ : Inv (layoutOf P) D₂ s₆ Hmax := by
    refine hInv₂.of_kept fun x hx ↦ hsame₅ x ?_ ?_
    · exact hx.ne_reg hInv₂ (by decide) (by decide)
    · exact hx.ne_reg hInv₂ (le_refl _) (by decide)
  have hE₆ : Extends D₂ D₂ s₂.m s₆.m := Extends.of_eq fun x hx ↦
    hsame₅ x (reg_ne (by decide) (hInv₂.noReg x hx)) (reg_ne (by decide) (hInv₂.noReg x hx))
  refine ⟨s₆, D₂, h₁.steps.trans (h₂.trans (h₃.steps.trans (h₄.steps.trans (h₅.steps.trans
    h₆.steps)))), ?_, ?_, hInv₆, (hE₁.trans hE₂).trans hE₆, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpc₆, hm₅]
    have : s₄.m rOne = 1 := by
      rw [upd_ne hm₄ (by decide), upd_ne hm₃ (by decide)]; exact hInv₂.one
    simp only [Function.update_of_ne (show rOne ≠ rFP by decide), this, ne_eq, one_ne_zero,
      not_false_eq_true, ite_true, Function.update_of_ne (show rT ≠ rFP by decide), upd_eq hm₄]
  · rw [hm₆, upd_eq hm₅]
  · intro x hx hx'
    by_cases hx₁ : D₁ x
    · rcases hx₁ with hx₁ | rfl | rfl | ⟨j, -, rfl⟩
      · exact absurd hx₁ hx'
      · exact le_refl _
      · omega
      · omega
    · rcases hFp₂ x hx hx₁ with hr | ⟨_, hd, _⟩ | hh
      · omega
      · cases hd
      · omega
  · rw [hsame₅ rRes (by decide) (by decide)]; exact ValRep.mono hres₂ hE₆
  · rw [hsame₅ rHP (by decide) (by decide)]; omega
  · rw [hsame₅ rHP (by decide) (by decide)]; omega
  · have c₃ := h₃.cost_le; have c₄ := h₄.cost_le; have c₅ := h₅.cost_le; have c₆ := h₆.cost_le
    have c₁ := h₁.cost_le
    have l₁ := add_price_le (x := s.m rFP) (y := (layoutOf P).frameSize f) (H := Hmax)
      (by omega) ha
    have l₄ := hlim (s.m rFP + 1) (by have := hFI₂.inHeap.2; have := hInv₂.hp.2; omega)
    have l₅ := hlim (s.m rFP) (by have := hFI₂.inHeap.2; have := hInv₂.hp.2; omega)
    unfold reserve bodyOverhead at *
    omega
  · rw [h₆.input_eq, h₅.input_eq, h₄.input_eq, h₃.input_eq, hin₂, h₁.input_eq]
  · rw [h₆.output_eq, h₅.output_eq, h₄.output_eq, h₃.output_eq, hout₂, h₁.output_eq]

/-! ## A call -/

/-- The result `m[rRes]` into the destination: a slot, written and frozen, or `rRes` itself. -/
theorem putRes_spec {Q : Program} {L : Layout} {D : ℕ → Prop} {s : State} {Hmax a pc fp : ℕ}
    {dest : Dest} {w : MachineValue} (hc : CodeAt Q pc (putI L dest rRes)) (hpc : s.pc = pc)
    (hInv : Inv L D s Hmax) (hfp : s.m rFP = fp) (ha1 : 1 ≤ a)
    (hslot : ∀ o, dest = .slot o → o < L.poolSize ∧ ¬ D (fp + o) ∧ regEnd ≤ fp + o ∧
      fp + o < s.m rHP ∧ limbs (fp + o) ≤ a)
    (hw : ValRep L D s.m (s.m rRes) w) :
    ∃ s' D', StepsWithin Q s s' (2 * a) ∧ s'.pc = pc + 2 ∧ Inv L D' s' Hmax ∧
      Extends D D' s.m s'.m ∧ (∀ x, D' x → ¬ D x → ∃ o, dest = .slot o ∧ x = fp + o) ∧
      DestHolds L D' s'.m fp dest w ∧ s'.m rHP = s.m rHP ∧ s'.m rFP = fp := by
  cases dest with
  | res =>
    obtain ⟨s', h', hpc', hm'⟩ := putI_res_spec hc hpc (by decide)
    have hsame : ∀ x, x ≠ rT → x ≠ rRes → s'.m x = s.m x := fun x h1 h2 ↦ by
      rw [hm', Function.update_of_ne h2, Function.update_of_ne h1]
    have hI : Inv L D {s with m := Function.update s.m rT rRes} Hmax :=
      hInv.update_reg rfl (by decide) (by decide)
    have hE : Extends D D s.m s'.m := Extends.of_eq fun x hx ↦
      hsame x (reg_ne (by decide) (hInv.noReg x hx)) (reg_ne (by decide) (hInv.noReg x hx))
    refine ⟨s', D, h'.mono (by omega), hpc', hI.update_reg hm' (by decide) (by decide), hE,
      fun x h1 h2 ↦ absurd h1 h2, ?_, hsame _ (by decide) (by decide),
      by rw [hsame _ (by decide) (by decide), hfp]⟩
    show ValRep L D s'.m (s'.m rRes) w
    rw [show s'.m rRes = s.m rRes by rw [hm', Function.update_self]]
    exact hw.mono hE
  | slot o =>
    obtain ⟨hp, hnD, hr, hlt, hla⟩ := hslot o rfl
    obtain ⟨s', h', hpc', hm'⟩ := putI_slot_spec (a := a) hc hpc (by decide)
      (hInv.static.1 o hp).2 (by rw [hfp]; exact hla)
    rw [hfp] at hm'
    have hI : Inv L D {s with m := Function.update s.m rT (fp + o)} Hmax :=
      hInv.update_reg rfl (by decide) (by decide)
    have hsame : ∀ x, x ≠ rT → x ≠ fp + o → s'.m x = s.m x := fun x h1 h2 ↦ by
      rw [hm', Function.update_of_ne h2, Function.update_of_ne h1]
    have hE : Extends D (fun y ↦ D y ∨ y = fp + o) s.m s'.m := by
      rw [hm']
      exact (Extends.update_reg (by decide) hInv.noReg).trans
        (Extends.update_fresh (m := Function.update s.m rT (fp + o)) hnD)
    refine ⟨s', fun y ↦ D y ∨ y = fp + o, h', hpc',
      hI.write_freeze hm' hr hnD (by
        show fp + o < Function.update s.m rT (fp + o) rHP
        rw [Function.update_of_ne (by decide)]; exact hlt),
      hE, fun x h1 h2 ↦ ⟨o, rfl, h1.resolve_left h2⟩, ⟨.inr rfl, ?_⟩,
      hsame _ (by decide) (reg_ne (by decide) hr).symm,
      by rw [hsame _ (by decide) (reg_ne (by decide) hr).symm, hfp]⟩
    rw [show s'.m (fp + o) = s.m rRes by rw [hm', Function.update_self]]
    exact hw.mono hE

/-- A call: the arguments forwarded into the frame at `rHP`, the caller's `fp` and the return
address stored, the jump to the entry; the result from `rRes` into the destination. -/
theorem sim_call {P : MachineProgram} {a Hmax : ℕ} {env : List MachineValue} {f : ℕ}
    {ts : List Term} {vs : List MachineValue} {w : MachineValue} {c d : ℕ}
    (_hP : RamSupported P = true) (ha : limbs Hmax ≤ a) (hl : SimList P a Hmax env ts vs c)
    (hb : SimBody P a Hmax f vs w d) :
    SimTerm P a Hmax env (.call f ts) w (c + d + 1) := by
  refine ⟨fun h ↦ by simp [isLeaf] at h, ?_⟩
  intro ops next pc dest s D g fp
  dsimp only
  intro hIP hc hpc hle hInv hFI hEnv hops hDF hHeap
  simp only [compileTerm] at hc hle ⊢
  have ha1 : 1 ≤ a := Nat.le_trans (one_le_limbs _) ha
  have hlim : ∀ x, x ≤ Hmax → limbs x ≤ a := fun x hx ↦ Nat.le_trans (limbs_mono hx) ha
  have hFS := frameSize_le_maxFrame (P := P) g
  have hPS := maxFrame_add_three_le_poolSize P
  have hRH := regEnd_le_heapBase (P := P)
  have hPH := pool_le_heapBase P
  have hAC := argCap_add_two_le_maxFrame P
  have hPB := layoutOf_poolBase (P := P)
  have hmul : ((layoutOf P).maxFrame + 2) * (c + d + 1) = ((layoutOf P).maxFrame + 2) * c +
      ((layoutOf P).maxFrame + 2) * d + ((layoutOf P).maxFrame + 2) := by ring
  have hmulD : ((layoutOf P).maxFrame + 2) * (d + 1) =
      ((layoutOf P).maxFrame + 2) * d + ((layoutOf P).maxFrame + 2) := Nat.mul_succ _ _
  have hts := argCap_of_call hIP
  have hosl := compileArgs_ops_length (layoutOf P) ops next pc ts
  have hn₁ := compileArgs_next_le (layoutOf P) ops next pc ts
  have hfpH := hFI.inHeap.1
  have hfpS := hFI.inHeap.2
  -- the arguments
  obtain ⟨s₁, D₁, h₁, hpc₁, hInv₁, hFI₁, hE₁, hFp₁, hEnv₁, hlen₁, hslot₁, hHP₁, hHP₁', hcost₁,
    hin₁, hout₁⟩ := hl (fun t ht ↦ hIP.of_child ht) hc.left hpc hle hInv hFI hEnv hops
      (by have := Nat.mul_le_mul_left ((layoutOf P).maxFrame + 2) (Nat.le_add_right c (d + 1))
          omega)
  generalize hra : compileArgs (layoutOf P) ops next pc ts = ra at *
  have hcc := hc.right
  simp only [callI] at hcc
  have hcA := hcc.left.left.left
  have hcB := hcc.left.left.right
  have hcC := hcc.left.right
  have hcD := hcc.right
  simp only [List.length_append, callCoreI_length, jmpI_length] at hcB hcC hcD
  have hB₁ := hInv₁.hp.1
  have hfB : fp + (layoutOf P).frameSize g ≤ s₁.m rHP := hFI₁.inHeap.2
  have hFP₁ : s₁.m rFP = fp := hFI₁.fpReg
  have hBH : s₁.m rHP + ((layoutOf P).maxFrame + 2) * (d + 1) ≤ Hmax := by omega
  -- the arguments forwarded
  obtain ⟨s₂, h₂, hpc₂, hm₂, hcell₂⟩ := fwdArgs_spec (X := rHP) (B := s₁.m rHP) (fp := fp)
    (H := Hmax) (by decide) (by decide) (by decide) (by omega) (by omega) ha ha1 ra.2.1 2 hcA
    (by omega) rfl hFP₁ (fun n hn ↦ (hInv₁.static.1 n hn).2)
    (fun off ho ↦ by have := hslot₁ off ho; exact ⟨by omega, by omega, by omega⟩)
    (by omega) (by omega)
  have hreg : ∀ x, x < regEnd → x < s₁.m rHP + 2 := fun x hx ↦ by omega
  have hlow₂ : ∀ x, x ≠ rT → x ≠ rV → x < s₁.m rHP + 2 → s₂.m x = s₁.m x := fun x h1 h2 h3 ↦
    hm₂ x h1 h2 (.inl h3)
  -- the call
  obtain ⟨s₃, h₃, hpc₃, hB₃, hret₃, hFP₃, hm₃⟩ := callCoreI_spec (a := a) (B := s₁.m rHP)
    (fp := fp) hcB (by omega) (hlow₂ _ (by decide) (by decide) (hreg _ (by decide)))
    (by rw [hlow₂ _ (by decide) (by decide) (hreg _ (by decide)), hFP₁])
    (by rw [hlow₂ _ (by decide) (by decide) (hreg _ (by decide))]; exact hInv₁.zero)
    (by rw [hlow₂ _ (reg_ne (by decide) (by omega)) (reg_ne (by decide) (by omega)) (by omega)]
        exact (hInv₁.static.1 1 (by omega)).2)
    (by omega) (by omega) (hlim _ (by omega))
  obtain ⟨s₄, h₄, hpc₄, hm₄⟩ := jmpI_spec (ℓ := (layoutOf P).entry f) hcC (by omega)
    (by rw [hm₃ _ (by decide) (by decide) (by decide) (reg_ne (by decide) (by omega)).symm
          (reg_ne (by decide) (by omega)).symm,
        hlow₂ _ (by decide) (by decide) (hreg _ (by decide))]; exact hInv₁.one)
  have hlow₄ : ∀ x, x ≠ rT → x ≠ rV → x ≠ rFP → x < s₁.m rHP → s₄.m x = s₁.m x :=
    fun x h1 h2 h3 h4 ↦ by
      rw [upd_ne hm₄ h1, hm₃ x h1 h2 h3 (by omega) (by omega), hlow₂ x h1 h2 (by omega)]
  have hregB : ∀ x, x < regEnd → x < s₁.m rHP := fun x hx ↦ by omega
  have hkeep : ∀ x, Kept D₁ x → s₄.m x = s₁.m x := by
    intro x hx
    rcases hx with rfl | rfl | rfl | hx
    · exact hlow₄ _ (by decide) (by decide) (by decide) (hregB _ (by decide))
    · exact hlow₄ _ (by decide) (by decide) (by decide) (hregB _ (by decide))
    · exact hlow₄ _ (by decide) (by decide) (by decide) (hregB _ (by decide))
    · have := hInv₁.noReg x hx
      exact hlow₄ _ (reg_ne (by decide) this) (reg_ne (by decide) this)
        (reg_ne (by decide) this) (Nat.lt_of_not_le fun h ↦ hInv₁.fresh x h hx)
  have hE₄ : Extends D₁ D₁ s₁.m s₄.m := Extends.of_eq fun x hx ↦ hkeep x (.inr (.inr (.inr hx)))
  have hHP₄ : s₄.m rHP = s₁.m rHP := hkeep _ (.inr (.inr (.inl rfl)))
  have hFP₄ : s₄.m rFP = s₁.m rHP := by rw [upd_ne hm₄ (by decide), hFP₃]
  have hvl : vs.length = ra.2.1.length := hlen₁.symm
  -- the body
  obtain ⟨s₅, D₅, h₅, hpc₅, hFP₅, hInv₅, hE₅, hnew₅, hres₅, hHP₅, hHP₅', hcost₅, hin₅,
    hout₅⟩ := hb hpc₄ (hInv₁.of_kept hkeep)
      { hpEq := by rw [hHP₄, hFP₄]
        caller := by rw [hFP₄, upd_ne hm₄ (reg_ne (by decide) (by omega)), hB₃]
        retAddr := by rw [hFP₄, upd_ne hm₄ (reg_ne (by decide) (by omega)), hret₃]
        args := fun j u hu ↦ by
          obtain ⟨o, ho, hok⟩ := hEnv₁ j u hu
          have hj : j < ra.2.1.length := (List.getElem?_eq_some_iff.1 ho).1
          rw [hFP₄, upd_ne hm₄ (reg_ne (by decide) (by omega)),
            hm₃ _ (reg_ne (by decide) (by omega)) (reg_ne (by decide) (by omega))
              (reg_ne (by decide) (by omega)) (by omega) (by omega), hcell₂ j o ho]
          exact hok.2.mono hE₄
        argsLen := by omega }
      (by omega)
  have hFB₄ : s₁.m rHP ≤ s₅.m rHP := hHP₄ ▸ hHP₅
  -- the result
  obtain ⟨s₆, D₆, h₆, hpc₆, hInv₆, hE₆, hnew₆, hdest₆, hHP₆, hFP₆⟩ := putRes_spec (w := w)
    hcD (by rw [hpc₅]; omega) hInv₅ hFP₅ ha1
    (fun o ho ↦ by
      subst ho
      obtain ⟨hon, hoD⟩ := hDF
      refine ⟨by omega, fun hD₅ ↦ ?_, by omega, by omega, hlim _ (by omega)⟩
      by_cases hD₁ : D₁ (fp + o)
      · rcases hFp₁ _ hD₁ hoD with hr | ⟨_, hd, _⟩ | hh
        · omega
        · cases hd
        · omega
      · have := hnew₅ _ hD₅ hD₁
        omega)
    hres₅
  refine ⟨s₆, D₆, h₁.trans (h₂.steps.trans (h₃.steps.trans (h₄.steps.trans (h₅.trans
    h₆.steps)))), ?_, hInv₆, ⟨hFP₆, ⟨hfpH, by omega⟩, ?_⟩, ?_, ?_, hdest₆, by omega, by omega, ?_,
    ?_, ?_⟩
  · rw [hpc₆, List.length_append, callI_length]; omega
  · intro j hj hj' hD
    by_cases hD₅ : D₅ (fp + j)
    · by_cases hD₁ : D₁ (fp + j)
      · exact hFI₁.unwritten j hj hj' hD₁
      · have := hnew₅ _ hD₅ hD₁
        omega
    · obtain ⟨o, rfl, ho⟩ := hnew₆ _ hD hD₅
      have := hDF.1
      omega
  · exact ((hE₁.trans hE₄).trans hE₅).trans hE₆
  · refine hFp₁.of_res.trans fun x hx hx₁ ↦ ?_
    by_cases hx₅ : D₅ x
    · have := hnew₅ x hx₅ hx₁
      exact .inr (.inr (by omega))
    · obtain ⟨o, ho, rfl⟩ := hnew₆ x hx hx₅
      exact .inr (.inl ⟨o, ho, rfl⟩)
  · have c₂ := h₂.cost_le; have c₃ := h₃.cost_le; have c₄ := h₄.cost_le; have c₆ := h₆.cost_le
    have hk : priceFactor a * (c + d + 1) =
        priceFactor a * c + priceFactor a * d + (20 * a + 16) := by unfold priceFactor; ring
    have hr : reserve a * vs.length = ra.2.1.length * (4 * a) := by
      rw [hvl]; unfold reserve; ring
    unfold bodyOverhead at hcost₅
    unfold reserve at hcost₅ ⊢
    omega
  · rw [h₆.input_eq, hin₅, h₄.input_eq, h₃.input_eq, h₂.input_eq, hin₁]
  · rw [h₆.output_eq, hout₅, h₄.output_eq, h₃.output_eq, h₂.output_eq, hout₁]

/-! ## A child's operand -/

/-- `sim_sub` for a child's code, operand and counter named `r`. -/
theorem sim_sub_of_eq {P : MachineProgram} {a Hmax : ℕ} {env : List MachineValue} {t : Term}
    {v : MachineValue} {c : ℕ} (ht : SimTerm P a Hmax env t v c) {ops : List Operand}
    {next pc : ℕ} {s : State} {D : ℕ → Prop} {g fp : ℕ} {r : List Instruction × Operand × ℕ}
    (hr : subOf (operand? (layoutOf P) ops t) next
      (compileTerm (layoutOf P) ops (next + 1) pc (.slot next) t) = r)
    (hIP : InProgram P t) (hc : CodeAt (compile P) pc r.1) (hpc : s.pc = pc)
    (hle : r.2.2 ≤ (layoutOf P).frameSize g) (hInv : Inv (layoutOf P) D s Hmax)
    (hFI : FrameInv (layoutOf P) D s g fp next) (hEnv : EnvOK (layoutOf P) D s.m fp ops env)
    (hops : ∀ off, Operand.slot off ∈ ops → off < next)
    (hHeap : s.m rHP + ((layoutOf P).maxFrame + 2) * c ≤ Hmax) :
    ∃ s' D', Steps (compile P) s s' ∧ s'.pc = pc + r.1.length ∧ Inv (layoutOf P) D' s' Hmax ∧
      FrameInv (layoutOf P) D' s' g fp r.2.2 ∧ Extends D D' s.m s'.m ∧
      Footprint D D' fp next r.2.2 .res (s.m rHP) ∧ OpOK (layoutOf P) D' s'.m fp r.2.1 v ∧
      (∀ off, r.2.1 = .slot off → off < r.2.2) ∧ next ≤ r.2.2 ∧ s.m rHP ≤ s'.m rHP ∧
      s'.m rHP ≤ s.m rHP + ((layoutOf P).maxFrame + 2) * c ∧
      s'.cost + reserve a ≤ s.cost + priceFactor a * c ∧ s'.input = s.input ∧
      s'.output = s.output := by
  subst hr
  obtain ⟨s', D', h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩ :=
    sim_sub ht hIP hc hpc hle hInv hFI hEnv hops hHeap
  exact ⟨s', D', h₁, h₂, h₃, h₄, h₅, h₆, h₇, fun off ho ↦ h₈ off (ho ▸ List.mem_cons_self), h₉,
    h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩

/-! ## The copy loop -/

/-! ## A closure's application -/

theorem low_ne_reg {x r B : ℕ} (hx : x < rFP ∨ (regEnd ≤ x ∧ x < B)) (hr : rFP ≤ r)
    (hr' : r < regEnd) : x ≠ r := by
  rcases hx with h | h <;> omega

theorem low_ne_heap {x y B : ℕ} (hx : x < rFP ∨ (regEnd ≤ x ∧ x < B)) (hy : B ≤ y)
    (hB : regEnd ≤ B) : x ≠ y := by
  have : rFP < regEnd := by decide
  rcases hx with h | h <;> omega

/-- A closure's application: the entry into `rA`, the captured values copied into the frame at
`rHP`, the arguments after them, the call through `rA`. -/
theorem sim_applyClosure {P : MachineProgram} {a Hmax : ℕ} {env : List MachineValue} {t : Term}
    {ts : List Term} {f : ℕ} {us vs : List MachineValue} {w : MachineValue} {c d e : ℕ}
    (_hP : RamSupported P = true) (ha : limbs Hmax ≤ a)
    (ht : SimTerm P a Hmax env t (.closure f us) c)
    (hl : SimList P a Hmax env ts vs d) (hb : SimBody P a Hmax f (us ++ vs) w e) :
    SimTerm P a Hmax env (.applyClosure t ts) w (c + d + e + us.length + 1) := by
  refine ⟨fun h ↦ by simp [isLeaf] at h, ?_⟩
  intro ops next pc dest s D g fp
  dsimp only
  intro hIP hc hpc hle hInv hFI hEnv hops hDF hHeap
  simp only [compileTerm] at hc hle ⊢
  generalize hr : subOf (operand? (layoutOf P) ops t) next
    (compileTerm (layoutOf P) ops (next + 1) pc (.slot next) t) = r at hc hle ⊢
  have ha1 : 1 ≤ a := Nat.le_trans (one_le_limbs _) ha
  have hlim : ∀ x, x ≤ Hmax → limbs x ≤ a := fun x hx ↦ Nat.le_trans (limbs_mono hx) ha
  have hFS := frameSize_le_maxFrame (P := P) g
  have hPS := maxFrame_add_three_le_poolSize P
  have hRH := regEnd_le_heapBase (P := P)
  have hPH := pool_le_heapBase P
  have hAC := argCap_add_two_le_maxFrame P
  have hPB := layoutOf_poolBase (P := P)
  have hcap := argCap_of_applyClosure hIP
  have hmul : ((layoutOf P).maxFrame + 2) * (c + d + e + us.length + 1) =
      ((layoutOf P).maxFrame + 2) * c + ((layoutOf P).maxFrame + 2) * d +
      ((layoutOf P).maxFrame + 2) * e + ((layoutOf P).maxFrame + 2) * us.length +
      ((layoutOf P).maxFrame + 2) := by ring
  have hmulE : ((layoutOf P).maxFrame + 2) * (e + 1) =
      ((layoutOf P).maxFrame + 2) * e + ((layoutOf P).maxFrame + 2) := Nat.mul_succ _ _
  have hosl := compileArgs_ops_length (layoutOf P) ops r.2.2 (pc + r.1.length) ts
  have hn₁ := compileArgs_next_le (layoutOf P) ops r.2.2 (pc + r.1.length) ts
  have hfpH := hFI.inHeap.1
  have hfpS := hFI.inHeap.2
  -- the closure
  obtain ⟨s₀, D₀, h₀, hpc₀, hInv₀, hFI₀, hE₀, hFp₀, hop₀, hogs, hnr, hHP₀, hHP₀', hcost₀, hin₀,
    hout₀⟩ := sim_sub_of_eq ht hr (hIP.of_child (by simp [Term.children])) hc.left.left hpc
      (Nat.le_trans hn₁ hle) hInv hFI hEnv hops
      (by have := Nat.mul_le_mul_left ((layoutOf P).maxFrame + 2)
            (Nat.le_add_right c (d + e + us.length + 1))
          omega)
  -- the arguments
  obtain ⟨s₁, D₁, h₁, hpc₁, hInv₁, hFI₁, hE₁, hFp₁, hEnv₁, hlen₁, hslot₁, hHP₁, hHP₁', hcost₁,
    hin₁, hout₁⟩ := hl (fun u hu ↦ hIP.of_child (by simp [Term.children, hu])) hc.left.right
      hpc₀ hle hInv₀ hFI₀ (hEnv.mono hE₀) (fun off ho ↦ Nat.lt_of_lt_of_le (hops off ho) hnr)
      (by have := Nat.mul_le_mul_left ((layoutOf P).maxFrame + 2)
            (Nat.le_add_right d (e + us.length + 1))
          omega)
  generalize hra : compileArgs (layoutOf P) ops r.2.2 (pc + r.1.length) ts = sa at *
  have hcA : CodeAt (compile P) (pc + r.1.length + sa.1.length)
      (applyI (layoutOf P) r.2.1 sa.2.1 (pc + r.1.length + sa.1.length) dest) :=
    hc.right.of_eq (by simp only [List.length_append]; omega)
  generalize hp : pc + r.1.length + sa.1.length = p at hcA hpc₁
  simp only [applyI] at hcA
  have hcPu := hcA.right
  have hcJ := hcA.left.right
  have hcCc := hcA.left.left.right
  have hcFw := hcA.left.left.left.right
  have hcE := hcA.left.left.left.left.right
  have hcDd := hcA.left.left.left.left.left.right
  have hcC := hcA.left.left.left.left.left.left.right
  have hcB := hcA.left.left.left.left.left.left.left.right
  have hcF := hcA.left.left.left.left.left.left.left.left
  simp only [List.length_append, List.length_cons, List.length_nil, addrI_length,
    copyLoopI_length, callCoreI_length] at hcPu hcJ hcCc hcFw hcE hcDd hcC hcB
  generalize hg : (fetchI (layoutOf P) rG r.2.1).length = gl at *
  generalize hF : (fwdArgs (layoutOf P) rD 0 sa.2.1).length = Fl at *
  -- facts after the arguments
  have hB₁ := hInv₁.hp.1
  have hfB : fp + (layoutOf P).frameSize g ≤ s₁.m rHP := hFI₁.inHeap.2
  have hFP₁ : s₁.m rFP = fp := hFI₁.fpReg
  have hBH : s₁.m rHP + ((layoutOf P).maxFrame + 2) * (e + 1) ≤ Hmax := by omega
  have hop₁ := hop₀.mono hE₁
  obtain ⟨G, hG⟩ : ∃ G, Operand.read s₁.m fp r.2.1 = G := ⟨_, rfl⟩
  obtain ⟨hGD, hG1D, hGe, hGm, hGcap, hGfs⟩ := (hG ▸ hop₁.2).closure_inv
  have hGr : regEnd ≤ G := hInv₁.noReg G hGD
  have hG1 : G + 1 < s₁.m rHP := Nat.lt_of_not_le fun h ↦ hInv₁.fresh _ h hG1D
  have hGus : G + 2 + us.length ≤ s₁.m rHP := by
    rcases Nat.eq_zero_or_pos us.length with h0 | hpos
    · omega
    · obtain ⟨u, hu⟩ : ∃ u, us[us.length - 1]? = some u :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have := Nat.lt_of_not_le fun h ↦ hInv₁.fresh _ h (hGfs.get hu).1
      omega
  have hvl : vs.length = sa.2.1.length := hlen₁.symm
  have hargs : us.length + sa.2.1.length ≤ (layoutOf P).argCap := by omega
  -- `Low`: the cells below the heap pointer and the registers below `rFP`
  have hreg : ∀ x, x < regEnd → x < s₁.m rHP := fun x hx ↦ by omega
  have hFPr : rFP < regEnd := by decide
  -- a. the closure's pointer into `rG`
  obtain ⟨sa', ha', hpca, hma, hGa, hcosta, hina, houta⟩ := fetchI_spec (a := a) (R := rG)
    (s := s₁) (by rw [hpc₁]; exact hcF)
    (fun off ho ↦ by
      rw [hFP₁]; have := hogs off ho; exact reg_ne (by decide) (by omega)) ha1
    (fun off ho ↦ by have := hogs off ho; exact (hInv₁.static.1 off (by omega)).2)
    (fun off ho ↦ by rw [hFP₁]; have := hogs off ho; exact hlim _ (by omega))
  rw [hFP₁, hG] at hGa
  rw [hg, hpc₁] at hpca
  have hla : ∀ x, (x < rFP ∨ (regEnd ≤ x ∧ x < s₁.m rHP)) → sa'.m x = s₁.m x := fun x hx ↦
    hma x (low_ne_reg hx (by decide) (by decide)) (low_ne_reg hx (by decide) (by decide))
  have hlowG : ∀ y, D₁ y → (y < rFP ∨ (regEnd ≤ y ∧ y < s₁.m rHP)) := fun y hy ↦
    .inr ⟨hInv₁.noReg y hy, Nat.lt_of_not_le fun h ↦ hInv₁.fresh _ h hy⟩
  -- b. the entry into `rA`
  obtain ⟨sb, hb', hpcb, hmb⟩ := load_spec (s := sa') (d := rA) (x := rG) hcB (by omega)
  rw [hGa, hla G (hlowG G hGD), hGe] at hmb
  rw [hGa] at hb'
  have hlb : ∀ x, (x < rFP ∨ (regEnd ≤ x ∧ x < s₁.m rHP)) → sb.m x = s₁.m x := fun x hx ↦ by
    rw [upd_ne hmb (low_ne_reg hx (by decide) (by decide)), hla x hx]
  -- c. `rT := G + 1`
  obtain ⟨sc, hc', hpcc, hmc⟩ := addrI_spec (s := sb) (L := layoutOf P) (X := rG) (j := 1)
    (a := a) hcC
    (by omega) (by rw [hlb _ (.inr ⟨by omega, by omega⟩)]; exact (hInv₁.static.1 1 (by omega)).2)
    (by rw [upd_ne hmb (by decide), hGa]; exact hlim _ (by omega))
  rw [upd_ne hmb (by decide), hGa] at hmc
  have hlc : ∀ x, (x < rFP ∨ (regEnd ≤ x ∧ x < s₁.m rHP)) → sc.m x = s₁.m x := fun x hx ↦ by
    rw [upd_ne hmc (low_ne_reg hx (by decide) (by decide)), hlb x hx]
  -- d. to g. `rM := |us|`, `rS := G + 2`, `rE := G + 2 + |us|`, `rD := rHP + 2`
  obtain ⟨sd, hd', hpcd, hmd⟩ := load_spec (s := sc) (d := rM) (x := rT) (hcDd.get (i := 0) rfl)
    (by omega)
  rw [upd_eq hmc, hlc _ (hlowG _ hG1D), hGm] at hmd
  rw [upd_eq hmc] at hd'
  obtain ⟨se, he', hpce, hme⟩ := op_spec (s := sd) (o := .add) (d := rS) (x := rT) (y := rOne)
    (hcDd.get (i := 1) rfl) (by omega)
  have hTd : sd.m rT = G + 1 := by rw [upd_ne hmd (by decide), upd_eq hmc]
  have hOd : sd.m rOne = 1 := by
    rw [upd_ne hmd (by decide), hlc _ (.inl (by decide))]; exact hInv₁.one
  rw [hTd, hOd] at hme he'
  obtain ⟨sf, hf', hpcf, hmf⟩ := op_spec (s := se) (o := .add) (d := rE) (x := rS) (y := rM)
    (hcDd.get (i := 2) rfl) (by omega)
  have hMe : se.m rM = us.length := by rw [upd_ne hme (by decide), upd_eq hmd]
  rw [upd_eq hme, hMe] at hmf hf'
  obtain ⟨sg, hg', hpcg, hmg⟩ := op_spec (s := sf) (o := .add) (d := rD) (x := rHP)
    (y := (layoutOf P).poolBase + 2) (hcDd.get (i := 3) rfl) (by omega)
  have hlf : ∀ x, (x < rFP ∨ (regEnd ≤ x ∧ x < s₁.m rHP)) → sf.m x = s₁.m x := fun x hx ↦ by
    rw [upd_ne hmf (low_ne_reg hx (by decide) (by decide)),
      upd_ne hme (low_ne_reg hx (by decide) (by decide)),
      upd_ne hmd (low_ne_reg hx (by decide) (by decide)), hlc x hx]
  rw [hlf _ (.inl (by decide)), hlf _ (.inr ⟨by omega, by omega⟩),
    (hInv₁.static.1 2 (by omega)).2] at hmg hg'
  have hlg : ∀ x, (x < rFP ∨ (regEnd ≤ x ∧ x < s₁.m rHP)) → sg.m x = s₁.m x := fun x hx ↦ by
    rw [upd_ne hmg (low_ne_reg hx (by decide) (by decide)), hlf x hx]
  have hAg : sg.m rA = (layoutOf P).entry f := by
    rw [upd_ne hmg (by decide), upd_ne hmf (by decide), upd_ne hme (by decide),
      upd_ne hmd (by decide), upd_ne hmc (by decide), upd_eq hmb]
  have hFPg : sg.m rFP = fp := by
    rw [upd_ne hmg (by decide), upd_ne hmf (by decide), upd_ne hme (by decide),
      upd_ne hmd (by decide), upd_ne hmc (by decide), upd_ne hmb (by decide),
      hma rFP (by decide) (by decide), hFP₁]
  have hmFS : ((layoutOf P).maxFrame + 2) ≤ ((layoutOf P).maxFrame + 2) * (e + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  -- h. the captured values copied to `rHP + 2`
  obtain ⟨sh, hh', hpch, hDh, hkh, hcph⟩ := copyLoop_spec (s := sg) (p := p + gl + 6)
    (src := G + 1 + 1) (dst := s₁.m rHP + 2) (n := us.length) (H := Hmax) (a := a)
    (hcE.of_eq (by omega)) (by omega) (by rw [hlg _ (.inl (by decide))]; exact hInv₁.one)
    (by rw [upd_ne hmg (by decide), upd_ne hmf (by decide), upd_eq hme]; rfl)
    (by rw [upd_ne hmg (by decide), upd_eq hmf]; rfl) (by rw [upd_eq hmg]; rfl)
    (by omega) (by omega) (by omega) ha
  have hlh : ∀ x, (x < rFP ∨ (regEnd ≤ x ∧ x < s₁.m rHP)) → sh.m x = s₁.m x := fun x hx ↦ by
    rw [hkh x (low_ne_reg hx (by decide) (by decide)) (low_ne_reg hx (by decide) (by decide))
      (low_ne_reg hx (by decide) (by decide)) (low_ne_reg hx (by decide) (by decide))
      (low_ne_reg hx (by decide) (by decide)) (.inl (by rcases hx with h | h <;> omega)),
      hlg x hx]
  have hFPh : sh.m rFP = fp := by
    rw [hkh _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (.inl (by have := hreg rFP (by decide); omega)), hFPg]
  have hAh : sh.m rA = (layoutOf P).entry f := by
    rw [hkh _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (.inl (by have := hreg rA (by decide); omega)), hAg]
  -- i. the arguments after them
  obtain ⟨si, hi', hpci, hmi, hcelli⟩ := fwdArgs_spec (s := sh) (X := rD)
    (B := s₁.m rHP + 2 + us.length) (fp := fp) (H := Hmax) (by decide) (by decide) (by decide)
    (by omega) (by omega) ha ha1 sa.2.1 0 hcFw (by omega) hDh hFPh
    (fun n hn ↦ by rw [hlh _ (.inr ⟨by omega, by omega⟩)]; exact (hInv₁.static.1 n hn).2)
    (fun off ho ↦ by have := hslot₁ off ho; exact ⟨by omega, by omega, by omega⟩)
    (by omega) (by omega)
  have hli : ∀ x, (x < rFP ∨ (regEnd ≤ x ∧ x < s₁.m rHP)) → si.m x = s₁.m x := fun x hx ↦ by
    rw [hmi x (low_ne_reg hx (by decide) (by decide)) (low_ne_reg hx (by decide) (by decide))
      (.inl (by rcases hx with h | h <;> omega)), hlh x hx]
  have hregi : ∀ x, x < regEnd → x ≠ rT → x ≠ rV → si.m x = sh.m x := fun x hx h1 h2 ↦
    hmi x h1 h2 (.inl (by omega))
  -- j. the call
  obtain ⟨sj, hj', hpcj, hBj, hretj, hFPj, hmj⟩ := callCoreI_spec (s := si) (a := a)
    (B := s₁.m rHP) (fp := fp) hcCc (by omega) (hli _ (.inl (by decide)))
    (by rw [hregi _ (by decide) (by decide) (by decide), hFPh])
    (by rw [hli _ (.inl (by decide))]; exact hInv₁.zero)
    (by rw [hli _ (.inr ⟨by omega, by omega⟩)]; exact (hInv₁.static.1 1 (by omega)).2)
    (by omega) (by omega) (hlim _ (by omega))
  have hlj : ∀ x, (x < rFP ∨ (regEnd ≤ x ∧ x < s₁.m rHP)) → sj.m x = s₁.m x := fun x hx ↦ by
    rw [hmj x (low_ne_reg hx (by decide) (by decide)) (low_ne_reg hx (by decide) (by decide))
      (low_ne_reg hx (le_refl _) (by decide)) (low_ne_heap hx (le_refl _) (by omega))
      (low_ne_heap hx (by omega) (by omega)), hli x hx]
  have hregj : ∀ x, x < regEnd → x ≠ rT → x ≠ rV → x ≠ rFP → sj.m x = sh.m x :=
    fun x hx h1 h2 h3 ↦ by
      rw [hmj x h1 h2 h3 (by omega) (by omega), hregi x hx h1 h2]
  -- k. the jump to the entry
  obtain ⟨sk, hk', hpck, hmk⟩ := jumpIf_spec (s := sj) (c := rOne) (x := rA) hcJ (by omega)
  rw [hlj _ (.inl (by decide)), hInv₁.one, hregj _ (by decide) (by decide) (by decide)
    (by decide), hAh] at hpck
  simp only [ne_eq, one_ne_zero, not_false_eq_true, ite_true] at hpck
  have hlk : ∀ x, (x < rFP ∨ (regEnd ≤ x ∧ x < s₁.m rHP)) → sk.m x = s₁.m x := fun x hx ↦ by
    rw [hmk, hlj x hx]
  have hkeep : ∀ x, Kept D₁ x → sk.m x = s₁.m x := by
    intro x hx
    rcases hx with rfl | rfl | rfl | hx
    · exact hlk _ (.inl (by decide))
    · exact hlk _ (.inl (by decide))
    · exact hlk _ (.inl (by decide))
    · exact hlk _ (hlowG x hx)
  have hEk : Extends D₁ D₁ s₁.m sk.m := Extends.of_eq fun x hx ↦ hlk x (hlowG x hx)
  have hHPk : sk.m rHP = s₁.m rHP := hlk _ (.inl (by decide))
  have hFPk : sk.m rFP = s₁.m rHP := by rw [hmk, hFPj]
  have hcellk : ∀ j, sk.m (s₁.m rHP + 2 + j) = si.m (s₁.m rHP + 2 + j) := fun j ↦ by
    rw [hmk, hmj _ (reg_ne (by decide) (by omega)) (reg_ne (by decide) (by omega))
      (reg_ne (by decide) (by omega)) (by omega) (by omega)]
  -- l. the body
  obtain ⟨sl, Dl, hl', hpcl, hFPl, hInvl, hEl, hnewl, hresl, hHPl, hHPl', hcostl, hinl,
    houtl⟩ := hb hpck (hInv₁.of_kept hkeep)
      { hpEq := by rw [hHPk, hFPk]
        caller := by rw [hFPk, hmk, hBj]
        retAddr := by rw [hFPk, hmk, hretj]
        args := fun j u hu ↦ by
          rw [hFPk, hcellk]
          by_cases hj : j < us.length
          · rw [List.getElem?_append_left hj] at hu
            obtain ⟨hD, hv⟩ := hGfs.get hu
            rw [hmi _ (reg_ne (by decide) (by omega)) (reg_ne (by decide) (by omega))
              (.inl (by omega)), hcph j hj, show G + 1 + 1 + j = G + 2 + j by omega,
              hlg _ (hlowG _ hD)]
            exact hv.mono hEk
          · rw [List.getElem?_append_right (by omega)] at hu
            obtain ⟨o, ho, hok⟩ := hEnv₁ _ u hu
            have hc := hcelli _ o ho
            rw [show s₁.m rHP + 2 + us.length + 0 + (j - us.length) = s₁.m rHP + 2 + j by omega]
              at hc
            rw [hc]
            have hrd : o.read sh.m fp = o.read s₁.m fp := by
              cases o with
              | slot off =>
                have := hslot₁ off (List.mem_of_getElem? ho)
                exact hlh _ (.inr ⟨by omega, by omega⟩)
              | imm n => rfl
            rw [hrd]
            exact hok.2.mono hEk
        argsLen := by simp only [List.length_append]; omega }
      (by omega)
  have hFBl : s₁.m rHP ≤ sl.m rHP := hHPk ▸ hHPl
  have hFp01 : Footprint D D₁ fp next sa.2.2 .res (s.m rHP) :=
    (hFp₀.mono le_rfl hn₁ le_rfl).trans (hFp₁.mono hnr le_rfl hHP₀)
  -- m. the result
  obtain ⟨sm, Dm, hm', hpcm, hInvm, hEm, hnewm, hdestm, hHPm, hFPm⟩ := putRes_spec (w := w)
    hcPu (by rw [hpcl]; omega) hInvl hFPl ha1
    (fun o ho ↦ by
      subst ho
      obtain ⟨hon, hoD⟩ := hDF
      refine ⟨by omega, fun hDl ↦ ?_, by omega, by omega, hlim _ (by omega)⟩
      by_cases hD₁ : D₁ (fp + o)
      · rcases hFp01 _ hD₁ hoD with hr | ⟨_, hd, _⟩ | hh
        · omega
        · cases hd
        · omega
      · have := hnewl _ hDl hD₁
        omega)
    hresl
  refine ⟨sm, Dm, h₀.trans (h₁.trans (ha'.trans (hb'.steps.trans (hc'.steps.trans
    (hd'.steps.trans (he'.steps.trans (hf'.steps.trans (hg'.steps.trans (hh'.steps.trans
    (hi'.steps.trans (hj'.steps.trans (hk'.steps.trans (hl'.trans hm'.steps))))))))))))), ?_,
    hInvm, ⟨hFPm, ⟨hfpH, by omega⟩, ?_⟩, ?_, ?_, hdestm, by omega, by omega, ?_, ?_, ?_⟩
  · rw [hpcm]
    simp only [applyI, List.length_append, List.length_cons, List.length_nil, addrI_length,
      copyLoopI_length, callCoreI_length, putI_length, hg, hF]
    omega
  · intro j hj hj' hD
    by_cases hDl : Dl (fp + j)
    · by_cases hD₁ : D₁ (fp + j)
      · exact hFI₁.unwritten j hj hj' hD₁
      · have := hnewl _ hDl hD₁
        omega
    · obtain ⟨o, rfl, ho⟩ := hnewm _ hD hDl
      have := hDF.1
      omega
  · exact (((hE₀.trans hE₁).trans hEk).trans hEl).trans hEm
  · refine hFp01.of_res.trans fun x hx hx₁ ↦ ?_
    by_cases hxl : Dl x
    · have := hnewl x hxl hx₁
      exact .inr (.inr (by omega))
    · obtain ⟨o, ho, rfl⟩ := hnewm x hx hxl
      exact .inr (.inl ⟨o, ho, rfl⟩)
  · have ca := hcosta; have cb := hb'.cost_le; have cc := hc'.cost_le; have cd := hd'.cost_le
    have ce := he'.cost_le; have cf := hf'.cost_le; have cg := hg'.cost_le
    have ch := hh'.cost_le; have ci := hi'.cost_le; have cj := hj'.cost_le
    have ck := hk'.cost_le; have cm := hm'.cost_le
    have lb : limbs G ≤ a := hlim _ (by omega)
    have ld : limbs (G + 1) ≤ a := hlim _ (by omega)
    have le := add_price_le (x := G + 1) (y := 1) (H := Hmax) (by omega) ha
    have lf : Op.price .add (Op.eval .add (G + 1) 1) us.length ≤ a :=
      add_price_le (H := Hmax) (by show G + 1 + 1 + us.length ≤ Hmax; omega) ha
    have lg := add_price_le (x := s₁.m rHP) (y := 2) (H := Hmax) (by omega) ha
    have hk : priceFactor a * (c + d + e + us.length + 1) = priceFactor a * c +
        priceFactor a * d + priceFactor a * e + priceFactor a * us.length + (20 * a + 16) := by
      unfold priceFactor; ring
    have hus : us.length * (5 * a + 2) ≤ priceFactor a * us.length := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by unfold priceFactor; omega)
    have hr : reserve a * vs.length = sa.2.1.length * (4 * a) := by
      rw [hvl]; unfold reserve; ring
    unfold bodyOverhead at hcostl
    unfold reserve at hcostl hcost₀ ⊢
    omega
  · rw [hm'.input_eq, hinl, hk'.input_eq, hj'.input_eq, hi'.input_eq, hh'.input_eq, hg'.input_eq,
      hf'.input_eq, he'.input_eq, hd'.input_eq, hc'.input_eq, hb'.input_eq, hina, hin₁, hin₀]
  · rw [hm'.output_eq, houtl, hk'.output_eq, hj'.output_eq, hi'.output_eq, hh'.output_eq,
      hg'.output_eq, hf'.output_eq, he'.output_eq, hd'.output_eq, hc'.output_eq, hb'.output_eq,
      houta, hout₁, hout₀]

end

end LeanVM.Ram
