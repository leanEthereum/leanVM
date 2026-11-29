module

public import LeanVM.Ram.Rules.CoreData
import LeanVM.Ram.SimCall

/-!
# Core rules: calls, closures applied, bodies

Today's `sim_call`, `sim_applyClosure`, `sim_body` (`Ram/SimCall.lean`) over the new judgment. A
body's price includes its prologue and return (`Price.body`), so a call's own price is the
caller's sequence and the result's put (`Price.call`). A closure's application pays the copy of
its captured values through `RunsAppS` (`Price.capture`). Specs of recursive functions are by
strong induction on a measure (`RunsBodyS.induction`, `Ram/Runs.lean`).

Every address the code computes is below `heapCap`, so of at most `A` limbs; the snippets' lemmas
take the bound `heapCap - 1` (`Ram/Rules/Kit.lean`). The cells from `heapCap` on, the
dictionary's, are never written here: each step's frame keeps `DictOK`.
-/

namespace LeanVM.Ram

open LeanVM.Cost (MachineValue MachineProgram Term limbs_mono)
open LeanVM.Machine (Instruction Program State Op limbs)

@[expose] public section

variable {P : MachineProgram} {env : List MachineValue}

/-! ## Below the dictionary -/

private theorem limbs_le_A {x : ℕ} (hx : x < heapCap) : limbs x ≤ A :=
  limbs_le limbs_heapTop (by omega)

/-- The cells a closure's application keeps: the registers below `rFP`, the cells from the
registers' end below `B`, the dictionary's. -/
private abbrev Out (B x : ℕ) : Prop := x < rFP ∨ (regEnd ≤ x ∧ x < B) ∨ heapCap ≤ x

private theorem Out.ne_reg {x r B : ℕ} (hx : Out B x) (hr : rFP ≤ r) (hr' : r < regEnd) :
    x ≠ r := by
  have := regEnd_lt_heapCap
  rcases hx with h | h | h <;> omega

private theorem Out.ne_heap {x y B : ℕ} (hx : Out B x) (hy : B ≤ y) (hy' : y < heapCap)
    (hB : regEnd ≤ B) : x ≠ y := by
  have : rFP < regEnd := by decide
  rcases hx with h | h | h <;> omega

/-- `putRes_spec`, with what it keeps: every cell but `rT` and the destination's. -/
private theorem putRes_spec' {Q : Program} {L : Layout} {D : ℕ → Prop} {s : State}
    {Hmax a pc fp : ℕ} {dest : Dest} {w : MachineValue} (hc : CodeAt Q pc (putI L dest rRes))
    (hpc : s.pc = pc) (hInv : Inv L D s Hmax) (hfp : s.m rFP = fp) (ha1 : 1 ≤ a)
    (hslot : ∀ o, dest = .slot o → o < L.poolSize ∧ ¬ D (fp + o) ∧ regEnd ≤ fp + o ∧
      fp + o < s.m rHP ∧ limbs (fp + o) ≤ a)
    (hw : ValRep L D s.m (s.m rRes) w) :
    ∃ s' D', StepsWithin Q s s' (2 * a) ∧ s'.pc = pc + 2 ∧ Inv L D' s' Hmax ∧
      Extends D D' s.m s'.m ∧ (∀ x, D' x → ¬ D x → ∃ o, dest = .slot o ∧ x = fp + o) ∧
      DestHolds L D' s'.m fp dest w ∧ s'.m rHP = s.m rHP ∧ s'.m rFP = fp ∧
      ∀ x, regEnd ≤ x → s.m rHP ≤ x → s'.m x = s.m x := by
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
      by rw [hsame _ (by decide) (by decide), hfp],
      fun x hx _ ↦ hsame x (reg_ne (by decide) hx) (reg_ne (by decide) hx)⟩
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
      by rw [hsame _ (by decide) (reg_ne (by decide) hr).symm, hfp],
      fun x hx hx' ↦ hsame x (reg_ne (by decide) hx) (by omega)⟩
    rw [show s'.m (fp + o) = s.m rRes by rw [hm', Function.update_self]]
    exact hw.mono hE

/-- `RunsS.sub` for a child's code, operand and counter named `r`. -/
private theorem runs_sub_of_eq {d d' : Dict} {t : Term} {v : MachineValue} {c : ℕ}
    (ht : RunsS P env d t v d' c) (hP : RamSupported P = true) (hin : InProgram P t)
    {ops : List Operand} {next pc : ℕ} {s : State} {D : ℕ → Prop} {f fp : ℕ}
    {r : List Instruction × Operand × ℕ}
    (hr : subOf (operand? (layoutOf P) ops t) next
      (compileTerm (layoutOf P) ops (next + 1) pc (.slot next) t) = r)
    (hc : CodeAt (compile P) pc r.1) (hpc : s.pc = pc) (hle : r.2.2 ≤ (layoutOf P).frameSize f)
    (hI : Inv (layoutOf P) D s heapCap) (hF : FrameInv (layoutOf P) D s f fp next)
    (hE : EnvOK (layoutOf P) D s.m fp ops env)
    (hops : ∀ off, Operand.slot off ∈ ops → off < next) (hd : DictOK s.m d)
    (hH : s.m rHP + ((layoutOf P).maxFrame + 2) * c ≤ heapCap) :
    ∃ s' D', Steps (compile P) s s' ∧ s'.pc = pc + r.1.length ∧
      Inv (layoutOf P) D' s' heapCap ∧ FrameInv (layoutOf P) D' s' f fp r.2.2 ∧
      Extends D D' s.m s'.m ∧ Footprint D D' fp next r.2.2 .res (s.m rHP) ∧
      OpOK (layoutOf P) D' s'.m fp r.2.1 v ∧ (∀ off, r.2.1 = .slot off → off < r.2.2) ∧
      next ≤ r.2.2 ∧ s.m rHP ≤ s'.m rHP ∧
      s'.m rHP ≤ s.m rHP + ((layoutOf P).maxFrame + 2) * c ∧ DictOK s'.m d' ∧
      s'.cost ≤ s.cost + c ∧ s'.input = s.input ∧ s'.output = s.output := by
  subst hr
  obtain ⟨s', D', h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅⟩ :=
    ht.sub hP hin hc hpc hle hI hF hE hops hd hH
  exact ⟨s', D', h₁, h₂, h₃, h₄, h₅, h₆, h₇, fun off ho ↦ h₈ off (ho ▸ List.mem_cons_self), h₉,
    h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅⟩

/-! ## A body -/

/-- A body from its entry to its return: the prologue allocates the frame, the term's code
writes `rRes`, the return. -/
theorem RunsBodyS.intro {d d' : Dict} {f : ℕ} {b : Term} {vs : List MachineValue}
    {v : MachineValue} {c : ℕ} (hb : P[f]? = some b) (h : RunsS P vs d b v d' c) :
    RunsBodyS P f d vs v d' (c + Price.body) := by
  intro hP s D callerFp ret
  dsimp only
  intro hpc hInv hCF hd hHeap
  have ha := limbs_heapTop
  have hrh := regEnd_lt_heapCap
  have hFS := frameSize_le_maxFrame (P := P) f
  have hA2 := two_add_argCap_le_frameSize (P := P) f
  have hPS := maxFrame_add_three_le_poolSize P
  have hRH := regEnd_le_heapBase (P := P)
  have hmul : ((layoutOf P).maxFrame + 2) * (c + Price.body) =
      ((layoutOf P).maxFrame + 2) * (c + Price.leaf) +
        ((layoutOf P).maxFrame + 2) * (4 * A + 1) := by
    unfold Price.body; ring
  have hW : (layoutOf P).maxFrame + 2 ≤ ((layoutOf P).maxFrame + 2) * (4 * A + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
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
  have hInv₁ : Inv (layoutOf P) D₁ s₁ heapCap := by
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
  -- the term
  obtain ⟨s₂, D₂, h₂, hpc₂, hInv₂, hFI₂, hE₂, hFp₂, hres₂, hHP₂, hHP₂', hd₂, hcost₂, hin₂,
    hout₂⟩ := RunsS.code h hP ⟨f, b, hb, .refl⟩ hcode hpc₁ (compileTerm_slots_le_temps hP hb _)
      hInv₁ hFI₁ hEnv₁ (fun _ ho ↦ argOps_slot ho) trivial
      (hd.frame fun x hx ↦ hsame₁ x (reg_ne (by decide) (by omega))) (by omega)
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
  have hlt₂ : s.m rFP + 1 < heapCap := by
    have := hFI₂.inHeap.2; have := hInv₂.hp.2; omega
  -- the return
  obtain ⟨s₃, h₃, hpc₃, hm₃⟩ := addrI_spec (L := layoutOf P) (X := rFP) (j := 1) (a := A)
    (hcr.get (i := 0) rfl) (by omega) (hInv₂.static.1 1 (by omega)).2
    (by rw [hFP₂]; exact limbs_le_A hlt₂)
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
  have hInv₆ : Inv (layoutOf P) D₂ s₆ heapCap := by
    refine hInv₂.of_kept fun x hx ↦ hsame₅ x ?_ ?_
    · exact hx.ne_reg hInv₂ (by decide) (by decide)
    · exact hx.ne_reg hInv₂ (le_refl _) (by decide)
  have hE₆ : Extends D₂ D₂ s₂.m s₆.m := Extends.of_eq fun x hx ↦
    hsame₅ x (reg_ne (by decide) (hInv₂.noReg x hx)) (reg_ne (by decide) (hInv₂.noReg x hx))
  refine ⟨s₆, D₂, h₁.steps.trans (h₂.trans (h₃.steps.trans (h₄.steps.trans (h₅.steps.trans
    h₆.steps)))), ?_, ?_, hInv₆, (hE₁.trans hE₂).trans hE₆, ?_, ?_, ?_, ?_,
    hd₂.frame fun x hx ↦ hsame₅ x (reg_ne (by decide) (by omega))
      (reg_ne (by decide) (by omega)), ?_, ?_, ?_⟩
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
    have l₁ := add_price_le (x := s.m rFP) (y := (layoutOf P).frameSize f) (H := heapCap - 1)
      (by omega) ha
    have l₄ := limbs_le_A hlt₂
    have l₅ := limbs_le_A (x := s.m rFP) (by omega)
    unfold Price.body
    omega
  · rw [h₆.input_eq, h₅.input_eq, h₄.input_eq, h₃.input_eq, hin₂, h₁.input_eq]
  · rw [h₆.output_eq, h₅.output_eq, h₄.output_eq, h₃.output_eq, hout₂, h₁.output_eq]

/-! ## A call -/

theorem RunsS.call {d₀ d₁ d₂ : Dict} {f : ℕ} {ts : List Term} {vs : List MachineValue}
    {w : MachineValue} {c e : ℕ} (hl : RunsListS P env d₀ ts vs d₁ c)
    (hb : RunsBodyS P f d₁ vs w d₂ e) :
    RunsS P env d₀ (.call f ts) w d₂ (c + e + Price.call ts.length) := by
  intro hP hIP
  refine ⟨fun h ↦ by simp [isLeaf] at h, fun _ ↦ ?_⟩
  intro ops next pc dest s D g fp
  dsimp only
  intro hc hpc hle hInv hFI hEnv hops hDF hd hHeap
  simp only [compileTerm] at hc hle ⊢
  have ha := limbs_heapTop
  have hrh := regEnd_lt_heapCap
  have hFS := frameSize_le_maxFrame (P := P) g
  have hPS := maxFrame_add_three_le_poolSize P
  have hRH := regEnd_le_heapBase (P := P)
  have hPH := pool_le_heapBase P
  have hAC := argCap_add_two_le_maxFrame P
  have hPB := layoutOf_poolBase (P := P)
  have hmul : ((layoutOf P).maxFrame + 2) * (c + e + Price.call ts.length) =
      ((layoutOf P).maxFrame + 2) * c + ((layoutOf P).maxFrame + 2) * e +
      ((layoutOf P).maxFrame + 2) * Price.call ts.length := by ring
  have hW : (layoutOf P).maxFrame + 2 ≤ ((layoutOf P).maxFrame + 2) * Price.call ts.length :=
    Nat.le_mul_of_pos_right _ (by unfold Price.call; omega)
  have hts := argCap_of_call hIP
  have hosl := compileArgs_ops_length (layoutOf P) ops next pc ts
  have hn₁ := compileArgs_next_le (layoutOf P) ops next pc ts
  have hfpH := hFI.inHeap.1
  have hfpS := hFI.inHeap.2
  -- the arguments
  obtain ⟨s₁, D₁, h₁, hpc₁, hInv₁, hFI₁, hE₁, hFp₁, hEnv₁, hlen₁, hslot₁, hHP₁, hHP₁', hd₁,
    hcost₁, hin₁, hout₁⟩ := hl hP (fun t ht ↦ hIP.of_child ht) hc.left hpc hle hInv hFI hEnv
      hops hd (by omega)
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
  have hBH : s₁.m rHP + ((layoutOf P).maxFrame + 2) ≤ heapCap := by omega
  have hBe : s₁.m rHP + ((layoutOf P).maxFrame + 2) * e ≤ heapCap := by omega
  -- the arguments forwarded
  obtain ⟨s₂, h₂, hpc₂, hm₂, hcell₂⟩ := fwdArgs_spec (X := rHP) (B := s₁.m rHP) (fp := fp)
    (H := heapCap - 1) (by decide) (by decide) (by decide) (by omega) (by omega) ha
    (by decide) ra.2.1 2 hcA (by omega) rfl hFP₁ (fun n hn ↦ (hInv₁.static.1 n hn).2)
    (fun off ho ↦ by have := hslot₁ off ho; exact ⟨by omega, by omega, by omega⟩)
    (by omega) (by omega)
  have hreg : ∀ x, x < regEnd → x < s₁.m rHP + 2 := fun x hx ↦ by omega
  have hlow₂ : ∀ x, x ≠ rT → x ≠ rV → x < s₁.m rHP + 2 → s₂.m x = s₁.m x := fun x h1 h2 h3 ↦
    hm₂ x h1 h2 (.inl h3)
  -- the call
  obtain ⟨s₃, h₃, hpc₃, hB₃, hret₃, hFP₃, hm₃⟩ := callCoreI_spec (a := A) (B := s₁.m rHP)
    (fp := fp) hcB (by omega) (hlow₂ _ (by decide) (by decide) (hreg _ (by decide)))
    (by rw [hlow₂ _ (by decide) (by decide) (hreg _ (by decide)), hFP₁])
    (by rw [hlow₂ _ (by decide) (by decide) (hreg _ (by decide))]; exact hInv₁.zero)
    (by rw [hlow₂ _ (reg_ne (by decide) (by omega)) (reg_ne (by decide) (by omega)) (by omega)]
        exact (hInv₁.static.1 1 (by omega)).2)
    (by omega) (by omega) (limbs_le_A (by omega))
  obtain ⟨s₄, h₄, hpc₄, hm₄⟩ := jmpI_spec (ℓ := (layoutOf P).entry f) hcC (by omega)
    (by rw [hm₃ _ (by decide) (by decide) (by decide) (reg_ne (by decide) (by omega)).symm
          (reg_ne (by decide) (by omega)).symm,
        hlow₂ _ (by decide) (by decide) (hreg _ (by decide))]; exact hInv₁.one)
  have hlow₄ : ∀ x, x ≠ rT → x ≠ rV → x ≠ rFP → x < s₁.m rHP → s₄.m x = s₁.m x :=
    fun x h1 h2 h3 h4 ↦ by
      rw [upd_ne hm₄ h1, hm₃ x h1 h2 h3 (by omega) (by omega), hlow₂ x h1 h2 (by omega)]
  have hhigh₄ : ∀ x, heapCap - 1 < x → s₄.m x = s₁.m x := fun x hx ↦ by
    have h1 : x ≠ rT := reg_ne (by decide) (by omega)
    have h2 : x ≠ rV := reg_ne (by decide) (by omega)
    rw [upd_ne hm₄ h1, hm₃ x h1 h2 (reg_ne (by decide) (by omega)) (by omega) (by omega),
      hm₂ x h1 h2 (.inr (by omega))]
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
  obtain ⟨s₅, D₅, h₅, hpc₅, hFP₅, hInv₅, hE₅, hnew₅, hres₅, hHP₅, hHP₅', hd₅, hcost₅, hin₅,
    hout₅⟩ := hb hP hpc₄ (hInv₁.of_kept hkeep)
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
      (hd₁.frame hhigh₄) (by omega)
  have hFB₄ : s₁.m rHP ≤ s₅.m rHP := hHP₄ ▸ hHP₅
  -- the result
  obtain ⟨s₆, D₆, h₆, hpc₆, hInv₆, hE₆, hnew₆, hdest₆, hHP₆, hFP₆, hm₆⟩ := putRes_spec' (w := w)
    (a := A) hcD (by rw [hpc₅]; omega) hInv₅ hFP₅ (by decide)
    (fun o ho ↦ by
      subst ho
      obtain ⟨hon, hoD⟩ := hDF
      refine ⟨by omega, fun hD₅ ↦ ?_, by omega, by omega, limbs_le_A (by omega)⟩
      by_cases hD₁ : D₁ (fp + o)
      · rcases hFp₁ _ hD₁ hoD with hr | ⟨_, hd, _⟩ | hh
        · omega
        · cases hd
        · omega
      · have := hnew₅ _ hD₅ hD₁
        omega)
    hres₅
  refine ⟨s₆, D₆, h₁.trans (h₂.steps.trans (h₃.steps.trans (h₄.steps.trans (h₅.trans
    h₆.steps)))), ?_, hInv₆, ⟨hFP₆, ⟨hfpH, by omega⟩, ?_⟩, ?_, ?_, hdest₆, by omega, by omega,
    hd₅.frame fun x hx ↦ hm₆ x (by omega) (by have := hInv₅.hp.2; omega), ?_, ?_, ?_⟩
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
    have hk : ra.2.1.length * (4 * A) = 4 * A * ts.length := by rw [hosl]; ring
    unfold Price.call
    omega
  · rw [h₆.input_eq, hin₅, h₄.input_eq, h₃.input_eq, h₂.input_eq, hin₁]
  · rw [h₆.output_eq, hout₅, h₄.output_eq, h₃.output_eq, h₂.output_eq, hout₁]

/-! ## A closure's application -/

theorem RunsS.applyClosure {d₀ d₁ d₂ d₃ : Dict} {t : Term} {ts : List Term} {g : MachineValue}
    {vs : List MachineValue} {w : MachineValue} {c e e' : ℕ} (ht : RunsS P env d₀ t g d₁ c)
    (hl : RunsListS P env d₁ ts vs d₂ e) (ha : RunsAppS P d₂ g vs w d₃ e') :
    RunsS P env d₀ (.applyClosure t ts) w d₃ (c + e + e' + Price.apply ts.length) := by
  obtain ⟨f, us, e₀, rfl, hb, he⟩ := ha
  intro hP hIP
  refine ⟨fun h ↦ by simp [isLeaf] at h, fun _ ↦ ?_⟩
  intro ops next pc dest s D g fp
  dsimp only
  intro hc hpc hle hInv hFI hEnv hops hDF hd hHeap
  simp only [compileTerm] at hc hle ⊢
  generalize hr : subOf (operand? (layoutOf P) ops t) next
    (compileTerm (layoutOf P) ops (next + 1) pc (.slot next) t) = r at hc hle ⊢
  have ha := limbs_heapTop
  have ha1 : 1 ≤ A := by decide
  have hrh := regEnd_lt_heapCap
  have hFS := frameSize_le_maxFrame (P := P) g
  have hPS := maxFrame_add_three_le_poolSize P
  have hRH := regEnd_le_heapBase (P := P)
  have hPH := pool_le_heapBase P
  have hAC := argCap_add_two_le_maxFrame P
  have hPB := layoutOf_poolBase (P := P)
  have hcap := argCap_of_applyClosure hIP
  have hmul : ((layoutOf P).maxFrame + 2) * (c + e + e' + Price.apply ts.length) =
      ((layoutOf P).maxFrame + 2) * c + ((layoutOf P).maxFrame + 2) * e +
      ((layoutOf P).maxFrame + 2) * e' +
      ((layoutOf P).maxFrame + 2) * Price.apply ts.length := by ring
  have hW : (layoutOf P).maxFrame + 2 ≤ ((layoutOf P).maxFrame + 2) * Price.apply ts.length :=
    Nat.le_mul_of_pos_right _ (by unfold Price.apply; omega)
  have hW₀ : ((layoutOf P).maxFrame + 2) * e₀ ≤ ((layoutOf P).maxFrame + 2) * e' :=
    Nat.mul_le_mul_left _ (by omega)
  have hosl := compileArgs_ops_length (layoutOf P) ops r.2.2 (pc + r.1.length) ts
  have hn₁ := compileArgs_next_le (layoutOf P) ops r.2.2 (pc + r.1.length) ts
  have hfpH := hFI.inHeap.1
  have hfpS := hFI.inHeap.2
  -- the closure
  obtain ⟨s₀, D₀, h₀, hpc₀, hInv₀, hFI₀, hE₀, hFp₀, hop₀, hogs, hnr, hHP₀, hHP₀', hd₀, hcost₀,
    hin₀, hout₀⟩ := runs_sub_of_eq ht hP (hIP.of_child (by simp [Term.children])) hr
      hc.left.left hpc (Nat.le_trans hn₁ hle) hInv hFI hEnv hops hd (by omega)
  -- the arguments
  obtain ⟨s₁, D₁, h₁, hpc₁, hInv₁, hFI₁, hE₁, hFp₁, hEnv₁, hlen₁, hslot₁, hHP₁, hHP₁', hd₁,
    hcost₁, hin₁, hout₁⟩ := hl hP (fun u hu ↦ hIP.of_child (by simp [Term.children, hu]))
      hc.left.right hpc₀ hle hInv₀ hFI₀ (hEnv.mono hE₀)
      (fun off ho ↦ Nat.lt_of_lt_of_le (hops off ho) hnr) hd₀ (by omega)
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
  have hBH : s₁.m rHP + ((layoutOf P).maxFrame + 2) ≤ heapCap := by omega
  have hBe : s₁.m rHP + ((layoutOf P).maxFrame + 2) * e₀ ≤ heapCap := by omega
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
  -- `Out`: the cells below the heap pointer, the registers below `rFP`, the dictionary
  have hreg : ∀ x, x < regEnd → x < s₁.m rHP := fun x hx ↦ by omega
  have hFPr : rFP < regEnd := by decide
  have hlowG : ∀ y, D₁ y → Out (s₁.m rHP) y := fun y hy ↦
    .inr (.inl ⟨hInv₁.noReg y hy, Nat.lt_of_not_le fun h ↦ hInv₁.fresh _ h hy⟩)
  -- a. the closure's pointer into `rG`
  obtain ⟨sa', ha', hpca, hma, hGa, hcosta, hina, houta⟩ := fetchI_spec (a := A) (R := rG)
    (s := s₁) (by rw [hpc₁]; exact hcF)
    (fun off ho ↦ by
      rw [hFP₁]; have := hogs off ho; exact reg_ne (by decide) (by omega)) ha1
    (fun off ho ↦ by have := hogs off ho; exact (hInv₁.static.1 off (by omega)).2)
    (fun off ho ↦ by rw [hFP₁]; have := hogs off ho; exact limbs_le_A (by omega))
  rw [hFP₁, hG] at hGa
  rw [hg, hpc₁] at hpca
  have hla : ∀ x, Out (s₁.m rHP) x → sa'.m x = s₁.m x := fun x hx ↦
    hma x (hx.ne_reg (by decide) (by decide)) (hx.ne_reg (by decide) (by decide))
  -- b. the entry into `rA`
  obtain ⟨sb, hb', hpcb, hmb⟩ := load_spec (s := sa') (d := rA) (x := rG) hcB (by omega)
  rw [hGa, hla G (hlowG G hGD), hGe] at hmb
  rw [hGa] at hb'
  have hlb : ∀ x, Out (s₁.m rHP) x → sb.m x = s₁.m x := fun x hx ↦ by
    rw [upd_ne hmb (hx.ne_reg (by decide) (by decide)), hla x hx]
  -- c. `rT := G + 1`
  obtain ⟨sc, hc', hpcc, hmc⟩ := addrI_spec (s := sb) (L := layoutOf P) (X := rG) (j := 1)
    (a := A) hcC (by omega)
    (by rw [hlb _ (.inr (.inl ⟨by omega, by omega⟩))]; exact (hInv₁.static.1 1 (by omega)).2)
    (by rw [upd_ne hmb (by decide), hGa]; exact limbs_le_A (by omega))
  rw [upd_ne hmb (by decide), hGa] at hmc
  have hlc : ∀ x, Out (s₁.m rHP) x → sc.m x = s₁.m x := fun x hx ↦ by
    rw [upd_ne hmc (hx.ne_reg (by decide) (by decide)), hlb x hx]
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
  have hlf : ∀ x, Out (s₁.m rHP) x → sf.m x = s₁.m x := fun x hx ↦ by
    rw [upd_ne hmf (hx.ne_reg (by decide) (by decide)),
      upd_ne hme (hx.ne_reg (by decide) (by decide)),
      upd_ne hmd (hx.ne_reg (by decide) (by decide)), hlc x hx]
  rw [hlf _ (.inl (by decide)), hlf _ (.inr (.inl ⟨by omega, by omega⟩)),
    (hInv₁.static.1 2 (by omega)).2] at hmg hg'
  have hlg : ∀ x, Out (s₁.m rHP) x → sg.m x = s₁.m x := fun x hx ↦ by
    rw [upd_ne hmg (hx.ne_reg (by decide) (by decide)), hlf x hx]
  have hAg : sg.m rA = (layoutOf P).entry f := by
    rw [upd_ne hmg (by decide), upd_ne hmf (by decide), upd_ne hme (by decide),
      upd_ne hmd (by decide), upd_ne hmc (by decide), upd_eq hmb]
  have hFPg : sg.m rFP = fp := by
    rw [upd_ne hmg (by decide), upd_ne hmf (by decide), upd_ne hme (by decide),
      upd_ne hmd (by decide), upd_ne hmc (by decide), upd_ne hmb (by decide),
      hma rFP (by decide) (by decide), hFP₁]
  -- h. the captured values copied to `rHP + 2`
  obtain ⟨sh, hh', hpch, hDh, hkh, hcph⟩ := copyLoop_spec (s := sg) (p := p + gl + 6)
    (src := G + 1 + 1) (dst := s₁.m rHP + 2) (n := us.length) (H := heapCap - 1) (a := A)
    (hcE.of_eq (by omega)) (by omega) (by rw [hlg _ (.inl (by decide))]; exact hInv₁.one)
    (by rw [upd_ne hmg (by decide), upd_ne hmf (by decide), upd_eq hme]; rfl)
    (by rw [upd_ne hmg (by decide), upd_eq hmf]; rfl) (by rw [upd_eq hmg]; rfl)
    (by omega) (by omega) (by omega) ha
  have hlh : ∀ x, Out (s₁.m rHP) x → sh.m x = s₁.m x := fun x hx ↦ by
    rw [hkh x (hx.ne_reg (by decide) (by decide)) (hx.ne_reg (by decide) (by decide))
      (hx.ne_reg (by decide) (by decide)) (hx.ne_reg (by decide) (by decide))
      (hx.ne_reg (by decide) (by decide)) (by rcases hx with h | h | h <;> omega),
      hlg x hx]
  have hFPh : sh.m rFP = fp := by
    rw [hkh _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (.inl (by have := hreg rFP (by decide); omega)), hFPg]
  have hAh : sh.m rA = (layoutOf P).entry f := by
    rw [hkh _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (.inl (by have := hreg rA (by decide); omega)), hAg]
  -- i. the arguments after them
  obtain ⟨si, hi', hpci, hmi, hcelli⟩ := fwdArgs_spec (s := sh) (X := rD)
    (B := s₁.m rHP + 2 + us.length) (fp := fp) (H := heapCap - 1) (by decide) (by decide)
    (by decide) (by omega) (by omega) ha ha1 sa.2.1 0 hcFw (by omega) hDh hFPh
    (fun n hn ↦ by
      rw [hlh _ (.inr (.inl ⟨by omega, by omega⟩))]; exact (hInv₁.static.1 n hn).2)
    (fun off ho ↦ by have := hslot₁ off ho; exact ⟨by omega, by omega, by omega⟩)
    (by omega) (by omega)
  have hli : ∀ x, Out (s₁.m rHP) x → si.m x = s₁.m x := fun x hx ↦ by
    rw [hmi x (hx.ne_reg (by decide) (by decide)) (hx.ne_reg (by decide) (by decide))
      (by rcases hx with h | h | h <;> omega), hlh x hx]
  have hregi : ∀ x, x < regEnd → x ≠ rT → x ≠ rV → si.m x = sh.m x := fun x hx h1 h2 ↦
    hmi x h1 h2 (.inl (by omega))
  -- j. the call
  obtain ⟨sj, hj', hpcj, hBj, hretj, hFPj, hmj⟩ := callCoreI_spec (s := si) (a := A)
    (B := s₁.m rHP) (fp := fp) hcCc (by omega) (hli _ (.inl (by decide)))
    (by rw [hregi _ (by decide) (by decide) (by decide), hFPh])
    (by rw [hli _ (.inl (by decide))]; exact hInv₁.zero)
    (by rw [hli _ (.inr (.inl ⟨by omega, by omega⟩))]; exact (hInv₁.static.1 1 (by omega)).2)
    (by omega) (by omega) (limbs_le_A (by omega))
  have hlj : ∀ x, Out (s₁.m rHP) x → sj.m x = s₁.m x := fun x hx ↦ by
    rw [hmj x (hx.ne_reg (by decide) (by decide)) (hx.ne_reg (by decide) (by decide))
      (hx.ne_reg (le_refl _) (by decide)) (hx.ne_heap (le_refl _) (by omega) (by omega))
      (hx.ne_heap (by omega) (by omega) (by omega)), hli x hx]
  have hregj : ∀ x, x < regEnd → x ≠ rT → x ≠ rV → x ≠ rFP → sj.m x = sh.m x :=
    fun x hx h1 h2 h3 ↦ by
      rw [hmj x h1 h2 h3 (by omega) (by omega), hregi x hx h1 h2]
  -- k. the jump to the entry
  obtain ⟨sk, hk', hpck, hmk⟩ := jumpIf_spec (s := sj) (c := rOne) (x := rA) hcJ (by omega)
  rw [hlj _ (.inl (by decide)), hInv₁.one, hregj _ (by decide) (by decide) (by decide)
    (by decide), hAh] at hpck
  simp only [ne_eq, one_ne_zero, not_false_eq_true, ite_true] at hpck
  have hlk : ∀ x, Out (s₁.m rHP) x → sk.m x = s₁.m x := fun x hx ↦ by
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
  obtain ⟨sl, Dl, hl', hpcl, hFPl, hInvl, hEl, hnewl, hresl, hHPl, hHPl', hdl, hcostl, hinl,
    houtl⟩ := hb hP hpck (hInv₁.of_kept hkeep)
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
                exact hlh _ (.inr (.inl ⟨by omega, by omega⟩))
              | imm n => rfl
            rw [hrd]
            exact hok.2.mono hEk
        argsLen := by simp only [List.length_append]; omega }
      (hd₁.frame fun x hx ↦ hlk x (.inr (.inr (by omega)))) (by omega)
  have hFBl : s₁.m rHP ≤ sl.m rHP := hHPk ▸ hHPl
  have hFp01 : Footprint D D₁ fp next sa.2.2 .res (s.m rHP) :=
    (hFp₀.mono le_rfl hn₁ le_rfl).trans (hFp₁.mono hnr le_rfl hHP₀)
  -- m. the result
  obtain ⟨sm, Dm, hm', hpcm, hInvm, hEm, hnewm, hdestm, hHPm, hFPm, hmm⟩ := putRes_spec' (w := w)
    hcPu (by rw [hpcl]; omega) hInvl hFPl ha1
    (fun o ho ↦ by
      subst ho
      obtain ⟨hon, hoD⟩ := hDF
      refine ⟨by omega, fun hDl ↦ ?_, by omega, by omega, limbs_le_A (by omega)⟩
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
    hInvm, ⟨hFPm, ⟨hfpH, by omega⟩, ?_⟩, ?_, ?_, hdestm, by omega, by omega,
    hdl.frame fun x hx ↦ hmm x (by omega) (by have := hInvl.hp.2; omega), ?_, ?_, ?_⟩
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
    have lb : limbs G ≤ A := limbs_le_A (by omega)
    have ld : limbs (G + 1) ≤ A := limbs_le_A (by omega)
    have le := add_price_le (x := G + 1) (y := 1) (H := heapCap - 1) (by omega) ha
    have lf : Op.price .add (Op.eval .add (G + 1) 1) us.length ≤ A :=
      add_price_le (H := heapCap - 1) (by show G + 1 + 1 + us.length ≤ heapCap - 1; omega) ha
    have lg := add_price_le (x := s₁.m rHP) (y := 2) (H := heapCap - 1) (by omega) ha
    have hk₁ : sa.2.1.length * (4 * A) = 4 * A * ts.length := by rw [hosl]; ring
    have hk₂ : us.length * (5 * A + 2) = Price.capture us.length := by
      unfold Price.capture; ring
    unfold Price.apply
    omega
  · rw [hm'.input_eq, hinl, hk'.input_eq, hj'.input_eq, hi'.input_eq, hh'.input_eq, hg'.input_eq,
      hf'.input_eq, he'.input_eq, hd'.input_eq, hc'.input_eq, hb'.input_eq, hina, hin₁, hin₀]
  · rw [hm'.output_eq, houtl, hk'.output_eq, hj'.output_eq, hi'.output_eq, hh'.output_eq,
      hg'.output_eq, hf'.output_eq, he'.output_eq, hd'.output_eq, hc'.output_eq, hb'.output_eq,
      houta, hout₁, hout₀]

/-! ## Without the dictionary -/

theorem Runs.call {f : ℕ} {ts : List Term} {vs : List MachineValue} {w : MachineValue} {c e : ℕ}
    (hl : RunsList P env ts vs c) (hb : RunsBody P f vs w e) :
    Runs P env (.call f ts) w (c + e + Price.call ts.length) := fun d ↦ RunsS.call (hl d) (hb d)

theorem Runs.applyClosure {t : Term} {ts : List Term} {g : MachineValue}
    {vs : List MachineValue} {w : MachineValue} {c e e' : ℕ} (ht : Runs P env t g c)
    (hl : RunsList P env ts vs e) (ha : RunsApp P g vs w e') :
    Runs P env (.applyClosure t ts) w (c + e + e' + Price.apply ts.length) :=
  fun d ↦ RunsS.applyClosure (ht d) (hl d) (ha d)

theorem RunsBody.intro {f : ℕ} {b : Term} {vs : List MachineValue} {v : MachineValue} {c : ℕ}
    (hb : P[f]? = some b) (h : Runs P vs b v c) : RunsBody P f vs v (c + Price.body) :=
  fun d ↦ RunsBodyS.intro hb (h d)

/-- A closure of function `f` with its captured values `us`, applied. -/
theorem RunsApp.of_body {f : ℕ} {us vs : List MachineValue} {w : MachineValue} {e : ℕ}
    (h : RunsBody P f (us ++ vs) w e) :
    RunsApp P (.closure f us) vs w (e + Price.capture us.length) :=
  fun d ↦ ⟨f, us, e, rfl, h d, Nat.le_refl _⟩

end

end LeanVM.Ram
