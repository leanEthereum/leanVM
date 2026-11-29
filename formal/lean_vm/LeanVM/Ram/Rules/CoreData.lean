module

public import LeanVM.Ram.Rules.Kit

/-!
# Core rules: leaves, lists, constructors, fields, closures, `let`, `case`

Today's `sim_*` lemmas (`Ram/SimData.lean`) over the new judgment: the same stepping, footprint
and representation arguments, the price a sum (the children's, then the construct's own
`Price`), the dictionary threaded through the children in code order and kept by every store
(each below `heapCap`, `DictOK.frame`). A leaf costs `0` (its consumer fetches it); a leaf in a
destination costs `Price.leaf` (`RunsS.code`), which `letIn`, `case` and `RunsBodyS.intro`
include. The construct's own code runs the snippets of `Ram/SimData.lean` at `heapCap - 1`
(`Ram/Rules/Kit.lean`).
-/

namespace LeanVM.Ram

open LeanVM.Cost (MachineValue MachineProgram Term)
open LeanVM.Machine (State limbs)

@[expose] public section

variable {P : MachineProgram} {env : List MachineValue}

/-! ## Leaves -/

/-- A leaf whose operand holds `v`. -/
theorem RunsS.leaf {d : Dict} {t : Term} {v : MachineValue} (hl : isLeaf t = true)
    (hop : RamSupported P = true → InProgram P t →
      ∀ ⦃ops : List Operand⦄ ⦃D : ℕ → Prop⦄ ⦃m : ℕ → ℕ⦄ ⦃fp : ℕ⦄,
      StaticOK (layoutOf P) D m → EnvOK (layoutOf P) D m fp ops env →
      OpOK (layoutOf P) D m fp (leafOp (layoutOf P) ops t) v) :
    RunsS P env d t v d 0 :=
  fun hP hin ↦ ⟨fun _ ↦ ⟨rfl, hop hP hin⟩, fun h ↦ by rw [hl] at h; cases h⟩

theorem RunsS.var {d : Dict} {i : ℕ} {v : MachineValue} (h : env[i]? = some v) :
    RunsS P env d (.position i) v d 0 :=
  RunsS.leaf rfl fun _ _ ops _ _ _ _ hE ↦ by
    obtain ⟨o, ho, hok⟩ := hE i v h
    have e : leafOp (layoutOf P) ops (.position i) = o := by
      simp [leafOp, List.getD_eq_getElem?_getD, ho]
    rw [e]; exact hok

theorem RunsS.val {d : Dict} (v : MachineValue) : RunsS P env d (.literal v) v d 0 :=
  RunsS.leaf rfl fun hP hin _ _ _ _ hS _ ↦ ⟨fun _ h ↦ (nomatch h), valRep_literal hP hin hS⟩

/-- A constructor without fields: its tag record. -/
theorem RunsS.tag {d : Dict} (k : ℕ) :
    RunsS P env d (.constructor k []) (.constructor k []) d 0 :=
  RunsS.leaf rfl fun _ hin _ _ _ _ hS _ ↦ by
    have hk : k < (layoutOf P).tagCount := emptyTag_lt_tagCount hin
    exact ⟨fun _ h ↦ by simp [leafOp] at h, .ctor (hS.2.1 k hk).1 (hS.2.1 k hk).2 (.nil _)⟩

/-- Any term into a destination, a leaf included (`leafI`: `fetch`, `put`). -/
theorem RunsS.code {d d' : Dict} {t : Term} {v : MachineValue} {c : ℕ}
    (h : RunsS P env d t v d' c) (hP : RamSupported P = true) (hin : InProgram P t) :
    RunsCode P env d t v d' (c + Price.leaf) := by
  cases hl : isLeaf t
  · exact ((h hP hin).2 hl).mono (Nat.le_add_right _ _)
  obtain ⟨rfl, hop⟩ := (h hP hin).1 hl
  intro ops next pc dest s D f fp
  dsimp only
  rw [compileTerm_leaf hl]
  intro hc hpc hle hI hF hE hops hdf hd hH
  dsimp only at hc hle ⊢
  unfold leafI at hc
  have hX : Price.leaf = 4 * A := rfl
  have hA : A = 3 := rfl
  have hL := regEnd_le_heapBase (P := P)
  have := heap_le (W := (layoutOf P).maxFrame + 2) (y := 1) (by omega)
    (Nat.add_le_add_left (by omega : 1 ≤ Price.leaf) c)
  have hI₀ := hI.below (by omega)
  obtain ⟨s₁, h₁, hpc₁, hk₁, hx₁, -, hv₁⟩ := fetch_op (R := rV) hc.left hpc limbs_heapTop hI₀
    hF (hop hI.static hE)
    (fun off ho ↦ Nat.lt_trans (Nat.lt_of_lt_of_le (hops off (leafOp_mem ho)) hle)
      (frameSize_lt_poolSize f))
    (by decide) (by decide)
  obtain ⟨hdl, -, -⟩ := destCell_lt hL (hI₀.keeps hk₁) (hF.keeps hk₁) hdf hle
  obtain ⟨s₂, h₂, hpc₂, hk₂, hw₂, hx₂⟩ :=
    put_word hc.right hpc₁ limbs_heapTop (hI₀.keeps hk₁) (hF.keeps hk₁) hdf hle (by decide)
  obtain ⟨hI', hF', hE', hfp', hd'⟩ := freeze_dest hL
    ((hI₀.keeps hk₁).keeps hk₂) ((hF.keeps hk₁).keeps hk₂) hdf hle
  have hk := hk₁.trans hk₂
  have hc₁ := h₁.cost_le
  have hc₂ := h₂.cost_le
  have := (hI₀.keeps hk₁).hp.2
  refine ⟨s₂, _, (h₁.trans h₂).steps, ?_, hI'.cap, hF', hk.ext.trans hE', hfp' _ _ _,
    destHolds_of (by rw [hw₂]; exact hv₁.mono (hk₂.ext.trans hE')) hd', by rw [hk.hp],
    by rw [hk.hp]; exact Nat.le_add_right _ _, hd.frame fun x hx ↦ ?_, by omega,
    by rw [h₂.input_eq, h₁.input_eq], by rw [h₂.output_eq, h₁.output_eq]⟩
  · rw [hpc₂, leafI, List.length_append, putI_length, Nat.add_assoc]
  · rw [hx₂ x (ne_of_heapTop hx) (by omega), hx₁ x (ne_of_heapTop hx) (ne_of_heapTop hx)]

/-! ## Lists of terms -/

theorem RunsListS.nil {d : Dict} : RunsListS P env d [] [] d 0 := by
  intro _ _ ops next pc s D f fp
  dsimp only
  intro _ hpc _ hI hF _ _ hd _
  refine ⟨s, D, .refl s, by simp [hpc, compileArgs], hI, hF, Extends.refl _ _, Footprint.refl,
    EnvOK.nil _, rfl, by simp [compileArgs], Nat.le_refl _, by simp, hd, by simp, rfl, rfl⟩

theorem RunsListS.cons {d₀ d₁ d₂ : Dict} {t : Term} {ts : List Term} {v : MachineValue}
    {vs : List MachineValue} {c e : ℕ} (ht : RunsS P env d₀ t v d₁ c)
    (hl : RunsListS P env d₁ ts vs d₂ e) : RunsListS P env d₀ (t :: ts) (v :: vs) d₂ (c + e) := by
  intro hP hin ops next pc s D f fp
  dsimp only
  intro hc hpc hle hI hF hE hops hd hH
  obtain ⟨hc₁, hc₂⟩ := codeAt_args_cons hc
  have hca : compileArgs (layoutOf P) ops next pc (t :: ts) =
      ((subTerm (layoutOf P) ops next pc t).1 ++ (compileArgs (layoutOf P) ops
        (subTerm (layoutOf P) ops next pc t).2.2
        (pc + (subTerm (layoutOf P) ops next pc t).1.length) ts).1,
      (subTerm (layoutOf P) ops next pc t).2.1 :: (compileArgs (layoutOf P) ops
        (subTerm (layoutOf P) ops next pc t).2.2
        (pc + (subTerm (layoutOf P) ops next pc t).1.length) ts).2.1,
      (compileArgs (layoutOf P) ops (subTerm (layoutOf P) ops next pc t).2.2
        (pc + (subTerm (layoutOf P) ops next pc t).1.length) ts).2.2) := rfl
  rw [hca] at hle ⊢
  dsimp only at hle ⊢
  have hrq := compileArgs_snd (layoutOf P) ops (subTerm (layoutOf P) ops next pc t).2.2
    (pc + (subTerm (layoutOf P) ops next pc t).1.length) ts
  replace hrq : (subTerm (layoutOf P) ops next pc t).2.2 ≤ (compileArgs (layoutOf P) ops
      (subTerm (layoutOf P) ops next pc t).2.2
      (pc + (subTerm (layoutOf P) ops next pc t).1.length) ts).2.2 := by omega
  have hW := Nat.mul_add ((layoutOf P).maxFrame + 2) c e
  obtain ⟨s₁, D₁, hs₁, hpc₁, hI₁, hF₁, hE₁, hfp₁, hop₁, hsl₁, hn₁, hhp₁, hhp₁', hd₁, hcost₁,
    hin₁, hout₁⟩ := ht.sub hP (hin t List.mem_cons_self) hc₁ hpc (Nat.le_trans hrq hle) hI hF hE
      hops hd (by omega)
  obtain ⟨s₂, D₂, hs₂, hpc₂, hI₂, hF₂, hE₂, hfp₂, hEnv₂, hlen₂, hsl₂, hhp₂, hhp₂', hd₂, hcost₂,
    hin₂, hout₂⟩ := hl hP (fun u hu ↦ hin u (List.mem_cons_of_mem _ hu)) hc₂ hpc₁ hle hI₁ hF₁
      (hE.mono hE₁) (fun off ho ↦ hsl₁ off (List.mem_cons_of_mem _ ho)) hd₁ (by omega)
  generalize subTerm (layoutOf P) ops next pc t = r at *
  generalize compileArgs (layoutOf P) ops r.2.2 (pc + r.1.length) ts = q at *
  refine ⟨s₂, D₂, hs₁.trans hs₂, by rw [hpc₂, List.length_append, Nat.add_assoc], hI₂, hF₂,
    hE₁.trans hE₂,
    (hfp₁.mono (Nat.le_refl _) hrq (Nat.le_refl _)).trans (hfp₂.mono hn₁ (Nat.le_refl _) hhp₁),
    EnvOK.cons (hop₁.mono hE₂) hEnv₂, by simp [hlen₂], fun off ho ↦ ?_, by omega, by omega, hd₂,
    by omega, by rw [hin₂, hin₁], by rw [hout₂, hout₁]⟩
  rcases List.mem_cons.1 ho with ho | ho
  · exact Nat.lt_of_lt_of_le (hsl₁ off (ho ▸ List.mem_cons_self)) hrq
  · exact hsl₂ off ho

/-! ## Constructors, fields, closures -/

/-- A constructor with fields (without: `RunsS.tag`). -/
theorem RunsS.ctor {d d' : Dict} {k : ℕ} {ts : List Term} {vs : List MachineValue} {c : ℕ}
    (hts : ts ≠ []) (hl : RunsListS P env d ts vs d' c) :
    RunsS P env d (.constructor k ts) (.constructor k vs) d' (c + Price.ctor ts.length) := by
  intro hP hin
  obtain ⟨t, ts, rfl⟩ := List.exists_cons_of_ne_nil hts
  refine ⟨fun h ↦ by simp [isLeaf] at h, fun _ ↦ ?_⟩
  intro ops next pc dest s D f fp
  dsimp only
  intro hc hpc hle hI hF hE hops hdf hd hH
  obtain ⟨hc₁, hc₂⟩ := codeAt_constructor hc
  have hct : compileTerm (layoutOf P) ops next pc dest (.constructor k (t :: ts)) =
      ((compileArgs (layoutOf P) ops next pc (t :: ts)).1 ++ ctorI (layoutOf P) k
        (compileArgs (layoutOf P) ops next pc (t :: ts)).2.1 dest,
      (compileArgs (layoutOf P) ops next pc (t :: ts)).2.2) := rfl
  rw [hct] at hle ⊢
  have hrw : (layoutOf P).maxFrame + recordWidth (.constructor k (t :: ts)) + 3 ≤
      (layoutOf P).poolSize := recordWidth_le_poolSize hin
  simp only [recordWidth] at hrw
  have hlen := compileArgs_ops_length (layoutOf P) ops next pc (t :: ts)
  generalize hn : (t :: ts).length = n at *
  simp only [List.length_cons] at hn
  have hX : Price.ctor n = 12 * n + 13 := by simp only [Price.ctor, A]
  have hA : A = 3 := rfl
  have hWr := heap_le (W := (layoutOf P).maxFrame + 2) (y := n + 2) (by omega)
    (Nat.add_le_add_left (by omega : n + 2 ≤ Price.ctor n) c)
  have hfr := hF.inHeap.2
  obtain ⟨s₁, D₁, hs₁, hpc₁, hI₁, hF₁, hE₁, hfp₁, hEnv₁, hlen₁, hsl₁, hhp₁, hhp₁', hd₁, hcost₁,
    hin₁, hout₁⟩ := hl hP (fun u hu ↦ hin.of_child (by simpa [Term.children] using hu)) hc₁ hpc
      hle hI hF hE hops hd (by omega)
  have hn₁ := compileArgs_snd (layoutOf P) ops next pc (t :: ts)
  generalize compileArgs (layoutOf P) ops next pc (t :: ts) = r at *
  replace hn₁ : next ≤ r.2.2 := by omega
  have hdf₁ : DestFree D₁ fp r.2.2 dest :=
    hdf.of_footprint hfp₁ hn₁ fun off ho ↦ by subst ho; have := hdf.1; omega
  have hL := regEnd_le_heapBase (P := P)
  have hI₁' := hI₁.below (by omega)
  unfold ctorI at hc₂
  rw [List.append_assoc, List.append_assoc] at hc₂
  obtain ⟨hcA, hcB⟩ := codeAt_append.1 hc₂
  obtain ⟨s₂, h₂, hpc₂, hm₂⟩ := const_spec hcA.head hpc₁
  have hk₂ : Keeps D₁ s₁.m s₂.m := by
    rw [hm₂]; exact Keeps.update_reg hI₁.noReg (by decide) (by decide)
  obtain ⟨s₃, h₃, hpc₃, hm₃⟩ := store_spec hcA.tail hpc₂
  have hh₂ : s₂.m rHP = s₁.m rHP := hk₂.hp
  have hv₂ : s₂.m rV = k := by rw [hm₂, Function.update_self]
  rw [hh₂, hv₂] at hm₃
  rw [hh₂] at h₃
  have hreg : regEnd ≤ s₁.m rHP := Nat.le_trans hL hI₁.hp.1
  have hk₃ : Keeps D₁ s₂.m s₃.m := by
    rw [hm₃]; exact Keeps.update_unfrozen hreg (hI₁.fresh _ (Nat.le_refl _))
  have hk₁₃ := hk₂.trans hk₃
  have hh₃ : s₃.m rHP = s₁.m rHP := hk₁₃.hp
  obtain ⟨s₄, D', h₄, hpc₄, hI₄, hF₄, hE₄, hfp₄, hhp₄, hD₄, hhead₄, hfs₄, hdest₄, hx₄⟩ :=
    alloc_tail (j₀ := 1) limbs_heapTop hcB
      (by simp only [hpc₃, List.length_cons, List.length_nil]) (hI₁'.keeps hk₁₃)
      (hF₁.keeps hk₁₃) (hEnv₁.mono hk₁₃.ext) hlen₁ hsl₁ hdf₁ hle (by omega) (by rw [hh₃]; omega)
  rw [hh₃] at hhp₄ hD₄ hhead₄ hfs₄ hdest₄
  have hc₂' := h₂.cost_le
  have hc₃ := h₃.cost_le
  have hc₄ := h₄.cost_le
  have hlim : limbs (s₁.m rHP) ≤ A := limbs_le limbs_heapTop hI₁'.hp.2
  refine ⟨s₄, D', hs₁.trans (h₂.trans (h₃.trans h₄)).steps, ?_, hI₄.cap, hF₄,
    hE₁.trans (hk₁₃.ext.trans hE₄),
    hfp₁.of_res.trans (hfp₄ next r.2.2 (s.m rHP) (by rw [hh₃]; exact hhp₁)),
    hdest₄ _ (.ctor (hD₄ _ (Nat.le_refl _) (by omega)) ?_ hfs₄), by omega, by omega,
    hd₁.frame fun x hx ↦ ?_, ?_, by rw [h₄.input_eq, h₃.input_eq, h₂.input_eq, hin₁],
    by rw [h₄.output_eq, h₃.output_eq, h₂.output_eq, hout₁]⟩
  · simp only [hpc₄, ctorI, List.length_append, List.length_cons, List.length_nil,
      putI_length]; omega
  · rw [hhead₄ _ (Nat.le_refl _) (by omega), hm₃, Function.update_self]
  · have := hI₁'.hp.2
    rw [hx₄ x hx, hm₃, Function.update_of_ne (by omega), hm₂,
      Function.update_of_ne (ne_of_heapTop hx)]
  · simp only [reserve, hlen, A] at hc₄
    omega

theorem RunsS.field {d d' : Dict} {i k : ℕ} {t : Term} {fs : List MachineValue}
    {v : MachineValue} {c : ℕ} (ht : RunsS P env d t (.constructor k fs) d' c)
    (hi : fs[i]? = some v) : RunsS P env d (.field i t) v d' (c + Price.field) := by
  intro hP hin
  refine ⟨fun h ↦ by simp [isLeaf] at h, fun _ ↦ ?_⟩
  intro ops next pc dest s D f fp
  dsimp only
  intro hc hpc hle hI hF hE hops hdf hd hH
  obtain ⟨hc₁, hc₂⟩ := codeAt_field hc
  have hct : compileTerm (layoutOf P) ops next pc dest (.field i t) =
      ((subTerm (layoutOf P) ops next pc t).1 ++
        fieldI (layoutOf P) i (subTerm (layoutOf P) ops next pc t).2.1 dest,
      (subTerm (layoutOf P) ops next pc t).2.2) := rfl
  rw [hct] at hle ⊢
  have hfr := hF.inHeap.2
  have hrw : (layoutOf P).maxFrame + recordWidth (.field i t) + 3 ≤ (layoutOf P).poolSize :=
    recordWidth_le_poolSize hin
  simp only [recordWidth] at hrw
  have hX : Price.field = 6 * A := rfl
  have hA : A = 3 := rfl
  have hWr := heap_le (W := (layoutOf P).maxFrame + 2) (y := 1) (by omega)
    (Nat.add_le_add_left (by omega : 1 ≤ Price.field) c)
  obtain ⟨s₁, D₁, hs₁, hpc₁, hI₁, hF₁, hE₁, hfp₁, hop₁, hsl₁, hn₁, hhp₁, hhp₁', hd₁, hcost₁,
    hin₁, hout₁⟩ := ht.sub hP (hin.of_child (by simp [Term.children])) hc₁ hpc hle hI hF hE
      hops hd (by omega)
  generalize subTerm (layoutOf P) ops next pc t = r at *
  have hI₁' := hI₁.below (by omega)
  have hdf₁ : DestFree D₁ fp r.2.2 dest :=
    hdf.of_footprint hfp₁ hn₁ fun off ho ↦ by subst ho; have := hdf.1; omega
  have hL := regEnd_le_heapBase (P := P)
  unfold fieldI at hc₂
  obtain ⟨hc₃, hcp⟩ := codeAt_append.1 hc₂
  obtain ⟨hc₄, hcl⟩ := codeAt_append.1 hc₃
  obtain ⟨hcf, hca⟩ := codeAt_append.1 hc₄
  -- the record's pointer into `rP`
  obtain ⟨s₂, h₂, hpc₂, hk₂, hx₂, -, hv₂⟩ := fetch_op (R := rP) hcf hpc₁ limbs_heapTop hI₁' hF₁
    hop₁ (fun off ho ↦ Nat.lt_trans (Nat.lt_of_lt_of_le (hsl₁ off (ho ▸ List.mem_cons_self)) hle)
      (frameSize_lt_poolSize f)) (by decide) (by decide)
  have hI₂ := hI₁'.keeps hk₂
  have hF₂ := hF₁.keeps hk₂
  obtain ⟨hp, -, hfs⟩ := hv₂.ctor_inv
  obtain ⟨hpi, hvi⟩ := hfs.get hi
  -- `rT := p + 1 + i`, `rV := m[rT]`
  obtain ⟨s₃, h₃, hpc₃, hm₃⟩ := addrI_spec (a := A) hca hpc₂ (hI₂.pool (by omega))
    (limbs_le limbs_heapTop (by have := hI₂.le_max hpi; omega))
  have hk₃ : Keeps D₁ s₂.m s₃.m := by
    rw [hm₃]; exact Keeps.update_reg hI₂.noReg (by decide) (by decide)
  have hpT : s₂.m rP + (1 + i) ≠ rT := fun h ↦ by
    have := hI₂.noReg _ hpi; rw [show s₂.m rP + 1 + i = s₂.m rP + (1 + i) by omega, h] at this
    exact absurd this (by decide)
  obtain ⟨s₄, h₄, hpc₄, hm₄⟩ := load_spec hcl
    (by rw [hpc₃]; simp only [List.length_append, addrI_length]; omega)
  have hk₄ : Keeps D₁ s₃.m s₄.m := by
    rw [hm₄]; exact Keeps.update_reg hI₂.noReg (by decide) (by decide)
  have hv₄ : s₄.m rV = s₂.m (s₂.m rP + 1 + i) := by
    rw [hm₄, Function.update_self, hm₃, Function.update_self, Function.update_of_ne hpT,
      Nat.add_assoc]
  have hlim₄ : limbs (s₃.m rT) ≤ A := by
    rw [hm₃, Function.update_self]
    exact limbs_le limbs_heapTop (by have := hI₂.le_max hpi; omega)
  have hk₂₄ := hk₂.trans (hk₃.trans hk₄)
  obtain ⟨hdl, -, -⟩ := destCell_lt hL (hI₁'.keeps hk₂₄) (hF₁.keeps hk₂₄) hdf₁ hle
  obtain ⟨s₅, h₅, hpc₅, hk₅, hw₅, hx₅⟩ := put_word hcp
    (by rw [hpc₄]; simp only [List.length_append, List.length_singleton]; omega) limbs_heapTop
    (hI₁'.keeps hk₂₄) (hF₁.keeps hk₂₄) hdf₁ hle (by decide)
  have hk := hk₂₄.trans hk₅
  obtain ⟨hI', hF', hE', hfp', hd'⟩ := freeze_dest hL (hI₁'.keeps hk) (hF₁.keeps hk) hdf₁ hle
  have hc₂' := h₂.cost_le
  have hc₃ := h₃.cost_le
  have hc₄ := h₄.cost_le
  have hc₅ := h₅.cost_le
  have := (hI₁'.keeps hk₂₄).hp.2
  refine ⟨s₅, _, (hs₁.trans (h₂.trans (h₃.trans (h₄.trans h₅))).steps), ?_, hI'.cap, hF',
    hE₁.trans (hk.ext.trans hE'),
    (hfp₁.of_res (dest := dest)).trans ((hfp' _ _ _).mono hn₁ (Nat.le_refl _) hhp₁),
    destHolds_of ?_ hd', by rw [hk.hp]; exact hhp₁, by rw [hk.hp]; omega,
    hd₁.frame fun x hx ↦ ?_, by omega, ?_, ?_⟩
  · rw [hpc₅]
    simp only [fieldI, List.length_append, addrI_length, List.length_singleton, putI_length]
    omega
  · rw [hw₅, hv₄]
    exact hvi.mono ((hk₃.trans hk₄).ext.trans (hk₅.ext.trans hE'))
  · rw [hx₅ x (ne_of_heapTop hx) (by omega), hm₄, Function.update_of_ne (ne_of_heapTop hx), hm₃,
      Function.update_of_ne (ne_of_heapTop hx), hx₂ x (ne_of_heapTop hx) (ne_of_heapTop hx)]
  · rw [h₅.input_eq, h₄.input_eq, h₃.input_eq, h₂.input_eq, hin₁]
  · rw [h₅.output_eq, h₄.output_eq, h₃.output_eq, h₂.output_eq, hout₁]

theorem RunsS.closure {d d' : Dict} {f : ℕ} {ts : List Term} {vs : List MachineValue} {c : ℕ}
    (hl : RunsListS P env d ts vs d' c) :
    RunsS P env d (.closure f ts) (.closure f vs) d' (c + Price.closure ts.length) := by
  intro hP hin
  refine ⟨fun h ↦ by simp [isLeaf] at h, fun _ ↦ ?_⟩
  intro ops next pc dest s D g fp
  dsimp only
  intro hc hpc hle hI hF hE hops hdf hd hH
  obtain ⟨hc₁, hc₂⟩ := codeAt_closure hc
  have hct : compileTerm (layoutOf P) ops next pc dest (.closure f ts) =
      ((compileArgs (layoutOf P) ops next pc ts).1 ++ closureI (layoutOf P) f
        (compileArgs (layoutOf P) ops next pc ts).2.1 dest,
      (compileArgs (layoutOf P) ops next pc ts).2.2) := rfl
  rw [hct] at hle ⊢
  have hrw : (layoutOf P).maxFrame + recordWidth (.closure f ts) + 3 ≤ (layoutOf P).poolSize :=
    recordWidth_le_poolSize hin
  simp only [recordWidth] at hrw
  have hcap := capMax_of_closure hin
  have hlen := compileArgs_ops_length (layoutOf P) ops next pc ts
  generalize hn : ts.length = n at *
  have hX : Price.closure n = 12 * n + 20 := by simp only [Price.closure, A]
  have hA : A = 3 := rfl
  have hWr := heap_le (W := (layoutOf P).maxFrame + 2) (y := n + 3) (by omega)
    (Nat.add_le_add_left (by omega : n + 3 ≤ Price.closure n) c)
  have hfr := hF.inHeap.2
  obtain ⟨s₁, D₁, hs₁, hpc₁, hI₁, hF₁, hE₁, hfp₁, hEnv₁, hlen₁, hsl₁, hhp₁, hhp₁', hd₁, hcost₁,
    hin₁, hout₁⟩ := hl hP (fun u hu ↦ hin.of_child (by simpa [Term.children] using hu)) hc₁ hpc
      hle hI hF hE hops hd (by omega)
  have hn₁ := compileArgs_snd (layoutOf P) ops next pc ts
  generalize compileArgs (layoutOf P) ops next pc ts = r at *
  replace hn₁ : next ≤ r.2.2 := by omega
  have hdf₁ : DestFree D₁ fp r.2.2 dest :=
    hdf.of_footprint hfp₁ hn₁ fun off ho ↦ by subst ho; have := hdf.1; omega
  have hL := regEnd_le_heapBase (P := P)
  have hI₁' := hI₁.below (by omega)
  unfold closureI at hc₂
  rw [List.append_assoc, List.append_assoc, List.append_assoc] at hc₂
  obtain ⟨hcA, hcB⟩ := codeAt_append.1 hc₂
  obtain ⟨hcF, hcB⟩ := codeAt_append.1 hcB
  -- `rV := entry f; m[h] := rV; rV := n; m[h + 1] := rV`
  obtain ⟨s₂, h₂, hpc₂, hm₂⟩ := const_spec hcA.head hpc₁
  have hk₂ : Keeps D₁ s₁.m s₂.m := by
    rw [hm₂]; exact Keeps.update_reg hI₁.noReg (by decide) (by decide)
  obtain ⟨s₃, h₃, hpc₃, hm₃⟩ := store_spec hcA.tail.head hpc₂
  have hh₂ : s₂.m rHP = s₁.m rHP := hk₂.hp
  have hv₂ : s₂.m rV = (layoutOf P).entry f := by rw [hm₂, Function.update_self]
  rw [hh₂, hv₂] at hm₃
  rw [hh₂] at h₃
  have hreg : regEnd ≤ s₁.m rHP := Nat.le_trans hL hI₁.hp.1
  have hk₃ : Keeps D₁ s₂.m s₃.m := by
    rw [hm₃]; exact Keeps.update_unfrozen hreg (hI₁.fresh _ (Nat.le_refl _))
  obtain ⟨s₄, h₄, hpc₄, hm₄⟩ := const_spec hcA.tail.tail.head hpc₃
  have hk₄ : Keeps D₁ s₃.m s₄.m := by
    rw [hm₄]; exact Keeps.update_reg hI₁.noReg (by decide) (by decide)
  have hk₁₄ := hk₂.trans (hk₃.trans hk₄)
  have hh₄ : s₄.m rHP = s₁.m rHP := hk₁₄.hp
  have hT : rT < regEnd := by decide
  have hV : rV < regEnd := by decide
  obtain ⟨s₅, h₅, hpc₅, hm₅⟩ := fwdI_spec (a := A) hcF
    (by simp only [hpc₄, List.length_cons, List.length_nil]) (by decide)
    ((hI₁.keeps hk₁₄).pool (by omega))
    (limbs_le limbs_heapTop (by rw [hh₄]; have := hI₁'.hp.2; omega))
  rw [hh₄] at hm₅
  have hk₅ : Keeps D₁ s₄.m s₅.m := by
    rw [hm₅]
    exact (Keeps.update_reg hI₁.noReg (by decide) (by decide)).trans
      (Keeps.update_unfrozen (by omega) (hI₁.fresh _ (Nat.le_succ _)))
  have hk₁₅ := hk₁₄.trans hk₅
  have hh₅ : s₅.m rHP = s₁.m rHP := hk₁₅.hp
  have hm₅₀ : s₅.m (s₁.m rHP) = (layoutOf P).entry f := by
    rw [hm₅, Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm₄,
      Function.update_of_ne (by omega), hm₃, Function.update_self]
  have hm₅₁ : s₅.m (s₁.m rHP + 1) = r.2.1.length := by
    rw [hm₅, Function.update_self, hm₄, Function.update_self]
  obtain ⟨s₆, D', h₆, hpc₆, hI₆, hF₆, hE₆, hfp₆, hhp₆, hD₆, hhead₆, hfs₆, hdest₆, hx₆⟩ :=
    alloc_tail (j₀ := 2) limbs_heapTop hcB (by simp only [hpc₅, fwdI_length])
      (hI₁'.keeps hk₁₅) (hF₁.keeps hk₁₅) (hEnv₁.mono hk₁₅.ext) hlen₁ hsl₁ hdf₁ hle (by omega)
      (by rw [hh₅]; omega)
  rw [hh₅] at hhp₆ hD₆ hhead₆ hfs₆ hdest₆
  have hc₂' := h₂.cost_le
  have hc₃ := h₃.cost_le
  have hc₄ := h₄.cost_le
  have hc₅ := h₅.cost_le
  have hc₆ := h₆.cost_le
  have hlim : limbs (s₁.m rHP) ≤ A := limbs_le limbs_heapTop hI₁'.hp.2
  have := hI₁'.hp.2
  refine ⟨s₆, D', hs₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans h₆)))).steps, ?_, hI₆.cap,
    hF₆, hE₁.trans (hk₁₅.ext.trans hE₆),
    hfp₁.of_res.trans (hfp₆ next r.2.2 (s.m rHP) (by rw [hh₅]; exact hhp₁)),
    hdest₆ _ (.closure (hD₆ _ (Nat.le_refl _) (by omega)) (hD₆ _ (Nat.le_succ _) (by omega))
      (by rw [hhead₆ _ (Nat.le_refl _) (by omega), hm₅₀])
      (by rw [hhead₆ _ (Nat.le_succ _) (by omega), hm₅₁, hlen₁]) (by omega) hfs₆),
    by omega, by omega, hd₁.frame fun x hx ↦ ?_, ?_,
    by rw [h₆.input_eq, h₅.input_eq, h₄.input_eq, h₃.input_eq, h₂.input_eq, hin₁],
    by rw [h₆.output_eq, h₅.output_eq, h₄.output_eq, h₃.output_eq, h₂.output_eq, hout₁]⟩
  · simp only [hpc₆, closureI, List.length_append, List.length_cons, List.length_nil,
      putI_length, fwdI_length]; omega
  · rw [hx₆ x hx, hm₅, Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm₄,
      Function.update_of_ne (by omega), hm₃, Function.update_of_ne (by omega), hm₂,
      Function.update_of_ne (by omega)]
  · simp only [reserve, hlen, A] at hc₆
    omega

/-! ## `let`, `case` -/

theorem RunsS.letIn {d₀ d₁ d₂ : Dict} {t b : Term} {v w : MachineValue} {c e : ℕ}
    (ht : RunsS P env d₀ t v d₁ c) (hb : RunsS P (v :: env) d₁ b w d₂ e) :
    RunsS P env d₀ (.letIn t b) w d₂ (c + e + Price.letIn) := by
  intro hP hin
  refine ⟨fun h ↦ by simp [isLeaf] at h, fun _ ↦ ?_⟩
  have hb' := hb.code hP (hin.of_child (by simp [Term.children]))
  intro ops next pc dest s D f fp
  dsimp only
  intro hc hpc hle hI hF hE hops hdf hd hH
  obtain ⟨hc₁, hc₂⟩ := codeAt_letIn hc
  have hct : compileTerm (layoutOf P) ops next pc dest (.letIn t b) =
      ((subTerm (layoutOf P) ops next pc t).1 ++ (compileTerm (layoutOf P)
        ((subTerm (layoutOf P) ops next pc t).2.1 :: ops) (subTerm (layoutOf P) ops next pc t).2.2
        (pc + (subTerm (layoutOf P) ops next pc t).1.length) dest b).1,
      (compileTerm (layoutOf P) ((subTerm (layoutOf P) ops next pc t).2.1 :: ops)
        (subTerm (layoutOf P) ops next pc t).2.2
        (pc + (subTerm (layoutOf P) ops next pc t).1.length) dest b).2) := rfl
  rw [hct] at hle ⊢
  have hrq := compileTerm_next_le (layoutOf P) ((subTerm (layoutOf P) ops next pc t).2.1 :: ops)
    (subTerm (layoutOf P) ops next pc t).2.2 (pc + (subTerm (layoutOf P) ops next pc t).1.length)
    dest b
  have hW : ((layoutOf P).maxFrame + 2) * (c + e + Price.letIn) =
      ((layoutOf P).maxFrame + 2) * c + ((layoutOf P).maxFrame + 2) * (e + Price.leaf) := by
    simp only [Price.letIn, Nat.add_assoc, Nat.mul_add]
  have hfr := hF.inHeap.2
  obtain ⟨s₁, D₁, hs₁, hpc₁, hI₁, hF₁, hE₁, hfp₁, hop₁, hsl₁, hn₁, hhp₁, hhp₁', hd₁, hcost₁,
    hin₁, hout₁⟩ := ht.sub hP (hin.of_child (by simp [Term.children])) hc₁ hpc
      (Nat.le_trans hrq hle) hI hF hE hops hd (by omega)
  obtain ⟨s₂, D₂, hs₂, hpc₂, hI₂, hF₂, hE₂, hfp₂, hdh₂, hhp₂, hhp₂', hd₂, hcost₂, hin₂, hout₂⟩ :=
    hb' hc₂ hpc₁ hle hI₁ hF₁ (EnvOK.cons hop₁ (hE.mono hE₁)) hsl₁
      (hdf.of_footprint hfp₁ hn₁ fun off ho ↦ by subst ho; have := hdf.1; omega) hd₁
      (by omega)
  generalize subTerm (layoutOf P) ops next pc t = r at *
  generalize compileTerm (layoutOf P) (r.2.1 :: ops) r.2.2 (pc + r.1.length) dest b = q at *
  have hX : Price.letIn = Price.leaf := rfl
  refine ⟨s₂, D₂, hs₁.trans hs₂, by rw [hpc₂, List.length_append, Nat.add_assoc], hI₂, hF₂,
    hE₁.trans hE₂,
    (hfp₁.of_res.mono (Nat.le_refl _) hrq (Nat.le_refl _)).trans
      (hfp₂.mono hn₁ (Nat.le_refl _) hhp₁), hdh₂, by omega, by omega, hd₂, by omega,
    by rw [hin₂, hin₁], by rw [hout₂, hout₁]⟩

/-- A `case` on a constructor of tag `k` with fields `fs`: alternative `k` with the fields in
front of the environment. -/
theorem RunsS.case {d₀ d₁ d₂ : Dict} {t b : Term} {alts : List Term} {ars : List ℕ} {k : ℕ}
    {fs : List MachineValue} {v : MachineValue} {c e : ℕ}
    (ht : RunsS P env d₀ t (.constructor k fs) d₁ c) (hb : alts[k]? = some b)
    (har : ars[k]? = some fs.length) (hr : RunsS P (fs ++ env) d₁ b v d₂ e) :
    RunsS P env d₀ (.case t alts ars) v d₂ (c + e + Price.fields fs.length + Price.case) := by
  intro hP hin
  refine ⟨fun h ↦ by simp [isLeaf] at h, fun _ ↦ ?_⟩
  have hbin : InProgram P b :=
    hin.of_child (List.mem_cons_of_mem _ (List.mem_of_getElem? hb))
  have hr' := hr.code hP hbin
  intro ops next pc dest s D f fp
  dsimp only
  intro hc hpc hle hI hF hE hops hdf hd hH
  have hend := case_end (L := layoutOf P) (ops := ops) (next := next) (pc := pc) (dest := dest)
    (t := t) (alts := alts) (ars := ars)
  have hsnd := compileTerm_case_snd (L := layoutOf P) (ops := ops) (next := next) (pc := pc)
    (dest := dest) (t := t) (alts := alts) (ars := ars)
  obtain ⟨hc₁, hc₂, hc₃, hc₄⟩ := codeAt_case hc
  dsimp only at hend hc₁ hc₂ hc₃ hc₄
  rw [hsnd] at hle ⊢
  rw [hend]
  have hk : k < alts.length := (List.getElem?_eq_some_iff.1 hb).1
  have har' : ars.getD k 0 = fs.length := by rw [List.getD_eq_getElem?_getD, har]; rfl
  have hslots := slotsAlts_take_le (ars := ars) hb
  have hrw : (layoutOf P).maxFrame + recordWidth (.case t alts ars) + 3 ≤ (layoutOf P).poolSize :=
    recordWidth_le_poolSize hin
  simp only [recordWidth] at hrw
  have hfw := getD_le_foldr_max ars k
  have hX : Price.case = 3 * A + 8 + Price.leaf := rfl
  have hY : Price.fields fs.length = 4 * A * fs.length := rfl
  have hZ : Price.leaf = 4 * A := rfl
  have hA : A = 3 := rfl
  have hWr := heap_le (W := (layoutOf P).maxFrame + 2) (x := c + (e + Price.leaf)) (y := 1)
    (by omega) (by omega : c + (e + Price.leaf) + 1 ≤ c + e + Price.fields fs.length + Price.case)
  have hW := Nat.mul_add ((layoutOf P).maxFrame + 2) c (e + Price.leaf)
  have hfr := hF.inHeap.2
  have hL := regEnd_le_heapBase (P := P)
  -- the scrutinee
  obtain ⟨s₁, D₁, hs₁, hpc₁, hI₁, hF₁, hE₁, hfp₁, hop₁, hsl₁, hn₁, hhp₁, hhp₁', hd₁, hcost₁,
    hin₁, hout₁⟩ := ht.sub hP (hin.of_child (List.mem_cons_self)) hc₁ hpc (by omega) hI hF hE
      hops hd (by omega)
  generalize subTerm (layoutOf P) ops next pc t = r at *
  have hI₁' := hI₁.below (by omega)
  have hdf₁ : DestFree D₁ fp r.2.2 dest :=
    hdf.of_footprint hfp₁ hn₁ fun off ho ↦ by subst ho; have := hdf.1; omega
  -- the alternatives' code
  have hstart := compileAlts_start (L := layoutOf P) (ops := ops) (next := r.2.2)
    (pc := pc + r.1.length + (flOf r.2.1.isSlot + 1) + dispatchLen alts.length)
    (endPc := pc + r.1.length + (flOf r.2.1.isSlot + 1) + dispatchLen alts.length +
      lenAlts (ops.map Operand.isSlot) ars alts) (dest := dest) (ars := ars) hk
  have h0 := compileAlts_start (L := layoutOf P) (ops := ops) (next := r.2.2)
    (pc := pc + r.1.length + (flOf r.2.1.isSlot + 1) + dispatchLen alts.length)
    (endPc := pc + r.1.length + (flOf r.2.1.isSlot + 1) + dispatchLen alts.length +
      lenAlts (ops.map Operand.isSlot) ars alts) (dest := dest) (ars := ars) (alts := alts)
    (k := 0) (by omega)
  have hlenA := compileAlts_starts_length (layoutOf P) ops r.2.2
    (pc + r.1.length + (flOf r.2.1.isSlot + 1) + dispatchLen alts.length)
    (pc + r.1.length + (flOf r.2.1.isSlot + 1) + dispatchLen alts.length +
      lenAlts (ops.map Operand.isSlot) ars alts) dest ars alts
  simp only [List.take_zero, lenAlts, Nat.add_zero] at h0
  have halt := codeAt_alt hc₄ hb
  dsimp only at halt
  rw [har'] at halt
  obtain ⟨hcF, hcB, hcJ⟩ := halt
  have hbsnd := compileTerm_snd (layoutOf P)
    (fieldOps (r.2.2 + slotsAlts ars (alts.take k)) fs.length ++ ops)
    (r.2.2 + slotsAlts ars (alts.take k) + fs.length)
    (pc + r.1.length + (flOf r.2.1.isSlot + 1) + dispatchLen alts.length +
      lenAlts (ops.map Operand.isSlot) ars (alts.take k) + 4 * fs.length) dest b
  have hblen := length_compileTerm (layoutOf P)
    (fieldOps (r.2.2 + slotsAlts ars (alts.take k)) fs.length ++ ops)
    (r.2.2 + slotsAlts ars (alts.take k) + fs.length)
    (pc + r.1.length + (flOf r.2.1.isSlot + 1) + dispatchLen alts.length +
      lenAlts (ops.map Operand.isSlot) ars (alts.take k) + 4 * fs.length) dest b
  rw [List.map_append, fieldOps_isSlot] at hblen
  generalize hpcD : pc + r.1.length + (flOf r.2.1.isSlot + 1) = pcD at *
  generalize hsl : r.2.2 + slotsAlts ars (alts.take k) = sl at *
  rw [har'] at hslots
  generalize pcD + dispatchLen alts.length + lenAlts (ops.map Operand.isSlot) ars (alts.take k) =
    ℓ at *
  -- `rP := p`, `rG := k`
  obtain ⟨s₂, h₂, hpc₂, hk₂, hx₂, -, hv₂⟩ := fetch_op (R := rP) hc₂.left hpc₁ limbs_heapTop hI₁'
    hF₁ hop₁ (fun off ho ↦ Nat.lt_trans (Nat.lt_of_lt_of_le (hsl₁ off (ho ▸ List.mem_cons_self))
      (by omega)) (frameSize_lt_poolSize f)) (by decide) (by decide)
  obtain ⟨hp, hpk, hfs⟩ := hv₂.ctor_inv
  obtain ⟨s₃, h₃, hpc₃, hm₃⟩ := load_spec hc₂.right hpc₂
  have hpc₃' : s₃.pc = pcD := by rw [hpc₃, ← hpcD, fetchI_length]; omega
  have hk₃ : Keeps D₁ s₂.m s₃.m := by
    rw [hm₃]; exact Keeps.update_reg hI₁.noReg (by decide) (by decide)
  have hG₃ : s₃.m rG = k := by rw [hm₃, Function.update_self, hpk]
  have hP₃ : s₃.m rP = s₂.m rP := by rw [hm₃, Function.update_of_ne (by decide)]
  have hk₁₃ := hk₂.trans hk₃
  have hone₃ : s₃.m rOne = 1 := by rw [hk₁₃ _ (.inr (.inl rfl))]; exact hI₁.one
  -- the dispatch to alternative `k`
  obtain ⟨s₄, h₄, hpc₄, hx₄⟩ :=
    dispatch_spec hP hc₃ hpc₃' hone₃ hG₃ hstart (by rw [hlenA]; exact h0)
  have hk₄ : Keeps D₁ s₃.m s₄.m := fun y hy ↦ hx₄ y (by
    rintro rfl
    rcases hy with h | h | h | h | h <;> first | exact absurd h (by decide) |
      exact absurd (hI₁.noReg _ h) (by decide))
  have hk₁₄ := hk₁₃.trans hk₄
  have hP₄ : s₄.m rP = s₂.m rP := by rw [hx₄ _ (by decide), hP₃]
  -- its fields
  obtain ⟨s₅, D₅, h₅, hpc₅, hI₅, hF₅, hE₅, -, hhp₅, hnew₅, hv₅, hx₅⟩ :=
    fields_spec (P := P) (f := f) (fp := fp) (sl := sl) (p := s₂.m rP) (fs := fs) limbs_heapTop
      fs.length _ s₄ D₁ hcF hpc₄ (hI₁'.keeps hk₁₄) ((hF₁.keeps hk₁₄).mono_next (by omega)) hP₄
      (hfs.mono (hk₃.trans hk₄).ext) (Nat.le_refl _) (by omega) (by omega)
  have hE₄₅ : Extends D₁ D₅ s₁.m s₅.m := hk₁₄.ext.trans hE₅
  have hfp₅ : Footprint D₁ D₅ fp sl (sl + fs.length) .res (s.m rHP) := fun x hx hx' ↦
    .inl (by have := hnew₅ x hx hx'; omega)
  have hdf₅ : DestFree D₅ fp (sl + fs.length) dest :=
    hdf₁.of_footprint (hfp₅.mono (by omega) (Nat.le_refl _) (Nat.le_refl _)) (by omega)
      fun off ho ↦ by subst ho; have := hdf.1; omega
  have hEf : EnvOK (layoutOf P) D₅ s₅.m fp (fieldOps sl fs.length) fs := by
    intro j w hw
    have hj : j < fs.length := (List.getElem?_eq_some_iff.1 hw).1
    obtain ⟨hD, hV⟩ := hv₅ j w hj hw
    exact ⟨.slot (sl + j), by simp [fieldOps, hj], fun off ho ↦ by cases ho; exact hD, hV⟩
  have hEb := EnvOK.append hEf (by simp [fieldOps]) (hE.mono (hE₁.trans hE₄₅))
  have hh₅ : s₅.m rHP = s₁.m rHP := by rw [hhp₅, hk₁₄.hp]
  have hd₅ : DictOK s₅.m d₁ := hd₁.frame fun x hx ↦ by
    rw [hx₅ x hx, hx₄ x (ne_of_heapTop hx), hm₃, Function.update_of_ne (ne_of_heapTop hx),
      hx₂ x (ne_of_heapTop hx) (ne_of_heapTop hx)]
  -- its body
  obtain ⟨s₆, D₆, hs₆, hpc₆, hI₆, hF₆, hE₆, hfp₆, hd₆, hhp₆, hhp₆', hdd₆, hcost₆, hin₆, hout₆⟩ :=
    hr' hcB hpc₅ (by rw [hbsnd]; omega) hI₅.cap hF₅ hEb
      (fun off ho ↦ by
        rcases List.mem_append.1 ho with ho | ho
        · simp only [fieldOps, List.mem_map, List.mem_range] at ho
          obtain ⟨j, hj, hj'⟩ := ho
          cases hj'
          omega
        · have := hops off ho; omega)
      hdf₅ hd₅ (by rw [hh₅]; omega)
  rw [hbsnd] at hF₆ hfp₆
  rw [hblen] at hpc₆
  -- the jump to the end
  obtain ⟨s₇, h₇, hpc₇, hm₇⟩ := jmpI_spec hcJ hpc₆ hI₆.one
  have hk₇ : Keeps D₆ s₆.m s₇.m := by
    rw [hm₇]; exact Keeps.update_reg hI₆.noReg (by decide) (by decide)
  have hc₂' := h₂.cost_le
  have hc₃ := h₃.cost_le
  have hc₄ := h₄.cost_le
  have hc₅ := h₅.cost_le
  have hc₇ := h₇.cost_le
  have hlim : limbs (s₂.m rP) ≤ A := limbs_le limbs_heapTop ((hI₁'.keeps hk₂).le_max hp)
  simp only [reserve] at hc₅
  refine ⟨s₇, D₆, hs₁.trans ((h₂.trans (h₃.trans h₄)).steps.trans
      (h₅.steps.trans (hs₆.trans h₇.steps))), hpc₇, hI₆.keeps hk₇,
    (hF₆.keeps hk₇).mono_next (by omega), hE₁.trans (hE₄₅.trans (hE₆.trans hk₇.ext)),
    ((hfp₁.of_res (dest := dest)).mono (Nat.le_refl _) (by omega) (Nat.le_refl _)).trans
      (((hfp₅.of_res (dest := dest)).mono (by omega) (by omega) (Nat.le_refl _)).trans
        (hfp₆.mono (by omega) (by omega) (by omega))),
    hd₆.mono hk₇.ext (fun _ ↦ by rw [hm₇, Function.update_of_ne (by decide)]),
    by rw [hk₇.hp]; omega, by rw [hk₇.hp]; omega,
    hdd₆.frame fun x hx ↦ by rw [hm₇, Function.update_of_ne (ne_of_heapTop hx)], by omega,
    by rw [h₇.input_eq, hin₆, h₅.input_eq, h₄.input_eq, h₃.input_eq, h₂.input_eq, hin₁],
    by rw [h₇.output_eq, hout₆, h₅.output_eq, h₄.output_eq, h₃.output_eq, h₂.output_eq, hout₁]⟩

/-! ## Without the dictionary -/

theorem Runs.toS {d : Dict} {t : Term} {v : MachineValue} {c : ℕ} (h : Runs P env t v c) :
    RunsS P env d t v d c := h d

theorem RunsList.toS {d : Dict} {ts : List Term} {vs : List MachineValue} {c : ℕ}
    (h : RunsList P env ts vs c) : RunsListS P env d ts vs d c := h d

theorem Runs.var {i : ℕ} {v : MachineValue} (h : env[i]? = some v) :
    Runs P env (.position i) v 0 := fun _ ↦ RunsS.var h

theorem Runs.val (v : MachineValue) : Runs P env (.literal v) v 0 := fun _ ↦ RunsS.val v

theorem Runs.tag (k : ℕ) : Runs P env (.constructor k []) (.constructor k []) 0 :=
  fun _ ↦ RunsS.tag k

theorem RunsList.nil : RunsList P env [] [] 0 := fun _ ↦ RunsListS.nil

theorem RunsList.cons {t : Term} {ts : List Term} {v : MachineValue} {vs : List MachineValue}
    {c e : ℕ} (ht : Runs P env t v c) (hl : RunsList P env ts vs e) :
    RunsList P env (t :: ts) (v :: vs) (c + e) := fun d ↦ RunsListS.cons (ht d) (hl d)

theorem Runs.ctor {k : ℕ} {ts : List Term} {vs : List MachineValue} {c : ℕ} (hts : ts ≠ [])
    (hl : RunsList P env ts vs c) :
    Runs P env (.constructor k ts) (.constructor k vs) (c + Price.ctor ts.length) :=
  fun d ↦ RunsS.ctor hts (hl d)

theorem Runs.field {i k : ℕ} {t : Term} {fs : List MachineValue} {v : MachineValue} {c : ℕ}
    (ht : Runs P env t (.constructor k fs) c) (hi : fs[i]? = some v) :
    Runs P env (.field i t) v (c + Price.field) := fun d ↦ RunsS.field (ht d) hi

theorem Runs.closure {f : ℕ} {ts : List Term} {vs : List MachineValue} {c : ℕ}
    (hl : RunsList P env ts vs c) :
    Runs P env (.closure f ts) (.closure f vs) (c + Price.closure ts.length) :=
  fun d ↦ RunsS.closure (hl d)

theorem Runs.letIn {t b : Term} {v w : MachineValue} {c e : ℕ} (ht : Runs P env t v c)
    (hb : Runs P (v :: env) b w e) : Runs P env (.letIn t b) w (c + e + Price.letIn) :=
  fun d ↦ RunsS.letIn (ht d) (hb d)

theorem Runs.case {t b : Term} {alts : List Term} {ars : List ℕ} {k : ℕ}
    {fs : List MachineValue} {v : MachineValue} {c e : ℕ} (ht : Runs P env t (.constructor k fs) c)
    (hb : alts[k]? = some b) (har : ars[k]? = some fs.length) (hr : Runs P (fs ++ env) b v e) :
    Runs P env (.case t alts ars) v (c + e + Price.fields fs.length + Price.case) :=
  fun d ↦ RunsS.case (ht d) hb har (hr d)

end

end LeanVM.Ram
