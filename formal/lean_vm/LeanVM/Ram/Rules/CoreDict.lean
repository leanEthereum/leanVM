module

public import LeanVM.Ram.Rules.CoreData
import LeanVM.Ram.SimCall
import LeanVM.Ram.SimPrim

/-!
# Core rules: the dictionary

`dictGet [k]` loads and `dictSet [k, w]` stores the cell `dictAddr k = (k + 1) <<< 64A`, above
the heap (`primBodyI`): its address in `rT` by an `add` and a shift, the value put, or the
dictionary's token (`rZero`). The only constructs that change the dictionary.
-/

namespace LeanVM.Ram

open LeanVM.Cost (MachineValue MachineProgram Term encodeValue limbs_mono)
open LeanVM.Machine (Instruction Program State Op limbs)

@[expose] public section

variable {P : MachineProgram} {env : List MachineValue}

theorem limbs_dictAddr (k : ℕ) : limbs (dictAddr k) = limbs (k + 1) + A := by
  have hk : k + 1 ≠ 0 := Nat.succ_ne_zero k
  have h : (dictAddr k).log2 = (k + 1).log2 + 64 * A := by
    rw [dictAddr, Nat.shiftLeft_eq,
      Nat.log2_eq_iff (Nat.mul_ne_zero hk (Nat.two_pow_pos _).ne'), Nat.pow_add,
      show (k + 1).log2 + 64 * A + 1 = (k + 1).log2 + 1 + 64 * A by omega, Nat.pow_add]
    exact ⟨Nat.mul_le_mul_right _ (Nat.log2_self_le hk),
      Nat.mul_lt_mul_of_pos_right ((Nat.log2_lt hk).1 (Nat.lt_succ_self _)) (Nat.two_pow_pos _)⟩
  show (dictAddr k).log2 / 64 + 1 = (k + 1).log2 / 64 + 1 + A
  rw [h]; omega

/-- The address code `add; const 64A; shl`: `rT := dictAddr k`, from `k` in `rA`. -/
private theorem dictAddr_run {Q : Program} {s : State} {k : ℕ} {rest : List Instruction}
    (hc : CodeAt Q s.pc
      (.op .add rT rA rOne :: .const rC (64 * A) :: .op .shiftLeft rT rT rC :: rest))
    (hA : s.m rA = k) (h1 : s.m rOne = 1) :
    ∃ s', StepsWithin Q s s' (Price.dictCell k) ∧ s'.pc = s.pc + 3 ∧
      s'.m = Function.update (Function.update (Function.update s.m rT (k + 1)) rC (64 * A)) rT
        (dictAddr k) := by
  obtain ⟨s₁, h₁, pc₁, m₁⟩ := op_spec (hc.get (i := 0) rfl) (Nat.add_zero _).symm
  obtain ⟨s₂, h₂, pc₂, m₂⟩ := const_spec (hc.get (i := 1) rfl) pc₁
  obtain ⟨s₃, h₃, pc₃, m₃⟩ := op_spec (hc.get (i := 2) rfl) (by rw [pc₂])
  rw [hA, h1] at h₁ m₁
  have hT₂ : s₂.m rT = k + 1 := by rw [upd_ne m₂ (by decide), upd_eq m₁]; rfl
  have hC₂ : s₂.m rC = 64 * A := upd_eq m₂
  rw [hT₂, hC₂] at h₃ m₃
  refine ⟨s₃, ((h₁.trans h₂).trans h₃).mono ?_, by omega, by rw [m₃, m₂, m₁]; rfl⟩
  have e₁ : Op.price .add k 1 ≤ limbs (k + 1) := by
    simp only [Op.price, Op.eval]
    exact Nat.max_le.2 ⟨le_rfl, Nat.max_le.2 ⟨limbs_mono (by omega), limbs_mono (by omega)⟩⟩
  have e₃ : Op.price .shiftLeft (k + 1) (64 * A) ≤ limbs (k + 1) + A := by
    simp only [Op.price, Op.eval]
    have h64 : limbs (64 * A) = 1 := limbs_eq_one (by decide)
    have := LeanVM.Cost.one_le_limbs (k + 1)
    exact Nat.max_le.2 ⟨(limbs_dictAddr k).le,
      Nat.max_le.2 ⟨Nat.le_add_right _ _, h64 ▸ Nat.le_trans this (Nat.le_add_right _ _)⟩⟩
  unfold Price.dictCell
  omega

/-- The writes to scratch registers keep what the invariants read. -/
private theorem keeps_regs {D : ℕ → Prop} {m m' : ℕ → ℕ} (hD : ∀ y, D y → regEnd ≤ y)
    (h : ∀ x, x < rT ∨ regEnd ≤ x → m' x = m x) : Keeps D m m' := fun y hy ↦ h y (by
  rcases hy with rfl | rfl | rfl | rfl | hy
  · exact .inl (by decide)
  · exact .inl (by decide)
  · exact .inl (by decide)
  · exact .inl (by decide)
  · exact .inr (hD y hy))

/-- The dictionary's value at `k`. -/
theorem RunsS.dictGet {d d' : Dict} {ts : List Term} {k : ℕ} {c : ℕ}
    (hl : RunsListS P env d ts [.nat k] d' c) :
    RunsS P env d (.primitive .dictGet ts) (.nat (d'.get k)) d' (c + Price.dictGet k) := by
  intro hP hin
  refine ⟨fun h ↦ by simp [isLeaf] at h, fun _ ↦ ?_⟩
  intro ops next pc dest s D f fp
  dsimp only
  intro hc hpc hle hI hF hE hops hdf hd hH
  obtain ⟨hc₁, hc₂⟩ := codeAt_primitive hc
  have hct : compileTerm (layoutOf P) ops next pc dest (.primitive .dictGet ts) =
      ((compileArgs (layoutOf P) ops next pc ts).1 ++ primI (layoutOf P) .dictGet
        (compileArgs (layoutOf P) ops next pc ts).2.1
        (pc + (compileArgs (layoutOf P) ops next pc ts).1.length) dest,
      (compileArgs (layoutOf P) ops next pc ts).2.2) := rfl
  rw [hct] at hle ⊢
  dsimp only at hle
  have hp1 : 1 ≤ Price.dictGet k := by simp only [Price.dictGet, Price.fetch, A]; omega
  have hWr := heap_le (W := (layoutOf P).maxFrame + 2) (y := 1) (by omega)
    (Nat.add_le_add_left hp1 c)
  obtain ⟨s₁, D₁, hs₁, hpc₁, hI₁, hF₁, hE₁, hfp₁, hEnv₁, hlen₁, hsl₁, hhp₁, hhp₁', hd₁, hcost₁,
    hin₁, hout₁⟩ := hl hP (fun u hu ↦ hin.of_child (by simpa [Term.children] using hu)) hc₁ hpc
      hle hI hF hE hops hd (by omega)
  have hn₁ := compileArgs_snd (layoutOf P) ops next pc ts
  generalize compileArgs (layoutOf P) ops next pc ts = r at *
  replace hn₁ : next ≤ r.2.2 := by omega
  have hdf₁ : DestFree D₁ fp r.2.2 dest :=
    hdf.of_footprint hfp₁ hn₁ fun off ho ↦ by subst ho; have := hdf.1; have := hF.inHeap.2; omega
  have hL := regEnd_le_heapBase (P := P)
  have hI₁' := hI₁.below (by omega)
  have hpool := maxFrame_lt_poolSize (P := P)
  have hfs := frameSize_le_maxFrame (P := P) f
  have hfr := hF₁.inHeap
  obtain ⟨hcF, hcB⟩ := codeAt_primI hc₂
  -- the key into `rA`
  obtain ⟨s₂, h₂, hpc₂, hk₂, hargs₂, hcost₂, hin₂, hout₂⟩ := fetchAll_spec (s := s₁)
    (by rw [hpc₁]; exact hcF) hI₁' hF₁.fpReg (by omega) hEnv₁ hlen₁
    (fun off h ↦ by have := hsl₁ off h; have := hI₁'.hp.2; exact ⟨by omega, by omega⟩)
    limbs_heapTop
  have hkA : s₂.m rA = k := hargs₂.nat (j := 0) (by decide) rfl
  have hk₁₂ : Keeps D₁ s₁.m s₂.m := keeps_regs hI₁.noReg hk₂
  have hcB' : CodeAt (compile P) s₂.pc (primBodyI (layoutOf P) .dictGet
      (pc + r.1.length + (fetchAllI (layoutOf P) r.2.1).length) dest) := by
    rw [hpc₂, hpc₁]; exact hcB
  simp only [primBodyI] at hcB'
  obtain ⟨hcX, hcP⟩ := codeAt_append.1 hcB'
  -- the cell's address, its word into `rV`
  obtain ⟨s₃, h₃, hpc₃, hm₃⟩ := dictAddr_run hcX hkA ((hk₁₂ _ (.inr (.inl rfl))).trans hI₁.one)
  obtain ⟨s₄, h₄, hpc₄, hm₄⟩ := load_spec (d := rV) (x := rT) (hcX.get (i := 3) rfl) hpc₃
  have hT₃ : s₃.m rT = dictAddr k := by rw [hm₃, Function.update_self]
  rw [hT₃] at h₄ hm₄
  have hk₂₄ : Keeps D₁ s₂.m s₄.m := by
    rw [hm₄, hm₃]
    exact (((Keeps.update_reg hI₁.noReg (by decide) (by decide)).trans
      (Keeps.update_reg hI₁.noReg (by decide) (by decide))).trans
      (Keeps.update_reg hI₁.noReg (by decide) (by decide))).trans
      (Keeps.update_reg hI₁.noReg (by decide) (by decide))
  have hhigh : ∀ x, heapCap - 1 < x → s₄.m x = s₁.m x := fun x hx ↦ by
    have := regEnd_lt_heapCap
    rw [hm₄, Function.update_of_ne (ne_of_heapTop hx), hm₃,
      Function.update_of_ne (ne_of_heapTop hx), Function.update_of_ne (ne_of_heapTop hx),
      Function.update_of_ne (ne_of_heapTop hx), hk₂ x (.inr (by omega))]
  have hD := heapCap_le_dictAddr k
  have hDk : heapCap - 1 < dictAddr k := by omega
  have hv₄ : s₄.m rV = d'.get k := by
    rw [hm₄, Function.update_self, hm₃, Function.update_of_ne (ne_of_heapTop hDk),
      Function.update_of_ne (ne_of_heapTop hDk), Function.update_of_ne (ne_of_heapTop hDk),
      hk₂ _ (.inr (by have := regEnd_lt_heapCap; omega)), hd₁ k]
  have hk₁₄ := hk₁₂.trans hk₂₄
  have hI₄ := hI₁'.keeps hk₁₄
  have hF₄ := hF₁.keeps hk₁₄
  obtain ⟨hdl, -, -⟩ := destCell_lt hL hI₄ hF₄ hdf₁ hle
  -- the word into the destination
  obtain ⟨s₅, h₅, hpc₅, hk₅, hw₅, hx₅⟩ := put_word hcP (by rw [hpc₄]; simp) limbs_heapTop
    hI₄ hF₄ hdf₁ hle (by decide)
  have hk := hk₁₄.trans hk₅
  obtain ⟨hI', hF', hE', hfp', hd'⟩ := freeze_dest hL (hI₁'.keeps hk) (hF₁.keeps hk) hdf₁ hle
  have := hI₄.hp.2
  refine ⟨s₅, _, hs₁.trans (h₂.trans (h₃.steps.trans (h₄.steps.trans h₅.steps))), ?_, hI'.cap,
    hF', hE₁.trans (hk.ext.trans hE'),
    (hfp₁.of_res (dest := dest)).trans ((hfp' _ _ _).mono hn₁ (Nat.le_refl _) hhp₁),
    destHolds_of ?_ hd', by rw [hk.hp]; exact hhp₁, by rw [hk.hp]; omega,
    hd₁.frame fun x hx ↦ ?_, ?_, ?_, ?_⟩
  · rw [hpc₅, hpc₂, hpc₁]
    simp only [primI, primBodyI, List.length_append, List.length_cons, List.length_nil,
      putI_length]
    omega
  · rw [hw₅, hv₄]; exact .nat _
  · rw [hx₅ x (ne_of_heapTop hx) (by omega), hhigh x hx]
  · have c₂ := hcost₂; have c₃ := h₃.cost_le; have c₄ := h₄.cost_le; have c₅ := h₅.cost_le
    have := limbs_dictAddr k
    simp only [List.length_cons, List.length_nil] at c₂
    unfold Price.dictGet Price.fetch Price.put
    omega
  · rw [h₅.input_eq, h₄.input_eq, h₃.input_eq, hin₂, hin₁]
  · rw [h₅.output_eq, h₄.output_eq, h₃.output_eq, hout₂, hout₁]

/-- The dictionary with key `k` set to `w`: its value is the token. -/
theorem RunsS.dictSet {d d' : Dict} {ts : List Term} {k w : ℕ} {c : ℕ}
    (hl : RunsListS P env d ts [.nat k, .nat w] d' c) :
    RunsS P env d (.primitive .dictSet ts) dictToken (d'.set k w) (c + Price.dictSet k) := by
  intro hP hin
  refine ⟨fun h ↦ by simp [isLeaf] at h, fun _ ↦ ?_⟩
  intro ops next pc dest s D f fp
  dsimp only
  intro hc hpc hle hI hF hE hops hdf hd hH
  obtain ⟨hc₁, hc₂⟩ := codeAt_primitive hc
  have hct : compileTerm (layoutOf P) ops next pc dest (.primitive .dictSet ts) =
      ((compileArgs (layoutOf P) ops next pc ts).1 ++ primI (layoutOf P) .dictSet
        (compileArgs (layoutOf P) ops next pc ts).2.1
        (pc + (compileArgs (layoutOf P) ops next pc ts).1.length) dest,
      (compileArgs (layoutOf P) ops next pc ts).2.2) := rfl
  rw [hct] at hle ⊢
  dsimp only at hle
  have hp1 : 1 ≤ Price.dictSet k := by simp only [Price.dictSet, Price.fetch, A]; omega
  have hWr := heap_le (W := (layoutOf P).maxFrame + 2) (y := 1) (by omega)
    (Nat.add_le_add_left hp1 c)
  obtain ⟨s₁, D₁, hs₁, hpc₁, hI₁, hF₁, hE₁, hfp₁, hEnv₁, hlen₁, hsl₁, hhp₁, hhp₁', hd₁, hcost₁,
    hin₁, hout₁⟩ := hl hP (fun u hu ↦ hin.of_child (by simpa [Term.children] using hu)) hc₁ hpc
      hle hI hF hE hops hd (by omega)
  have hn₁ := compileArgs_snd (layoutOf P) ops next pc ts
  generalize compileArgs (layoutOf P) ops next pc ts = r at *
  replace hn₁ : next ≤ r.2.2 := by omega
  have hdf₁ : DestFree D₁ fp r.2.2 dest :=
    hdf.of_footprint hfp₁ hn₁ fun off ho ↦ by subst ho; have := hdf.1; have := hF.inHeap.2; omega
  have hL := regEnd_le_heapBase (P := P)
  have hI₁' := hI₁.below (by omega)
  have hpool := maxFrame_lt_poolSize (P := P)
  have hfs := frameSize_le_maxFrame (P := P) f
  have hfr := hF₁.inHeap
  obtain ⟨hcF, hcB⟩ := codeAt_primI hc₂
  -- the key into `rA`, the value into `rB`
  obtain ⟨s₂, h₂, hpc₂, hk₂, hargs₂, hcost₂, hin₂, hout₂⟩ := fetchAll_spec (s := s₁)
    (by rw [hpc₁]; exact hcF) hI₁' hF₁.fpReg (by omega) hEnv₁ hlen₁
    (fun off h ↦ by have := hsl₁ off h; have := hI₁'.hp.2; exact ⟨by omega, by omega⟩)
    limbs_heapTop
  have hkA : s₂.m rA = k := hargs₂.nat (j := 0) (by decide) rfl
  have hwB : s₂.m rB = w := hargs₂.nat (j := 1) (by decide) rfl
  have hk₁₂ : Keeps D₁ s₁.m s₂.m := keeps_regs hI₁.noReg hk₂
  have hcB' : CodeAt (compile P) s₂.pc (primBodyI (layoutOf P) .dictSet
      (pc + r.1.length + (fetchAllI (layoutOf P) r.2.1).length) dest) := by
    rw [hpc₂, hpc₁]; exact hcB
  simp only [primBodyI] at hcB'
  obtain ⟨hcX, hcP⟩ := codeAt_append.1 hcB'
  -- the cell's address, the value stored
  obtain ⟨s₃, h₃, hpc₃, hm₃⟩ := dictAddr_run hcX hkA ((hk₁₂ _ (.inr (.inl rfl))).trans hI₁.one)
  obtain ⟨s₄, h₄, hpc₄, hm₄⟩ := store_spec (x := rT) (v := rB) (hcX.get (i := 3) rfl) hpc₃
  have hT₃ : s₃.m rT = dictAddr k := by rw [hm₃, Function.update_self]
  have hB₃ : s₃.m rB = w := by
    rw [hm₃, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), hwB]
  rw [hT₃, hB₃] at hm₄
  rw [hT₃] at h₄
  have hD := heapCap_le_dictAddr k
  have hDk : heapCap - 1 < dictAddr k := by omega
  have hk₂₃ : Keeps D₁ s₂.m s₃.m := by
    rw [hm₃]
    exact ((Keeps.update_reg hI₁.noReg (by decide) (by decide)).trans
      (Keeps.update_reg hI₁.noReg (by decide) (by decide))).trans
      (Keeps.update_reg hI₁.noReg (by decide) (by decide))
  have hk₁₃ := hk₁₂.trans hk₂₃
  have hk₃₄ : Keeps D₁ s₃.m s₄.m := by
    rw [hm₄]
    exact Keeps.update_unfrozen (by have := regEnd_lt_heapCap; omega)
      ((hI₁'.keeps hk₁₃).fresh _ (by have := (hI₁'.keeps hk₁₃).hp.2; omega))
  have hdict₃ : DictOK s₃.m d' := hd₁.frame fun x hx ↦ by
    have := regEnd_lt_heapCap
    rw [hm₃, Function.update_of_ne (ne_of_heapTop hx), Function.update_of_ne (ne_of_heapTop hx),
      Function.update_of_ne (ne_of_heapTop hx), hk₂ x (.inr (by omega))]
  have hdict₄ : DictOK s₄.m (d'.set k w) := hm₄ ▸ hdict₃.set k w
  have hk₁₄ := hk₁₃.trans hk₃₄
  have hI₄ := hI₁'.keeps hk₁₄
  have hF₄ := hF₁.keeps hk₁₄
  obtain ⟨hdl, -, -⟩ := destCell_lt hL hI₄ hF₄ hdf₁ hle
  -- the token into the destination
  obtain ⟨s₅, h₅, hpc₅, hk₅, hw₅, hx₅⟩ := put_word hcP (by rw [hpc₄]; simp) limbs_heapTop
    hI₄ hF₄ hdf₁ hle (by decide)
  have hk := hk₁₄.trans hk₅
  obtain ⟨hI', hF', hE', hfp', hd'⟩ := freeze_dest hL (hI₁'.keeps hk) (hF₁.keeps hk) hdf₁ hle
  have := hI₄.hp.2
  refine ⟨s₅, _, hs₁.trans (h₂.trans (h₃.steps.trans (h₄.steps.trans h₅.steps))), ?_, hI'.cap,
    hF', hE₁.trans (hk.ext.trans hE'),
    (hfp₁.of_res (dest := dest)).trans ((hfp' _ _ _).mono hn₁ (Nat.le_refl _) hhp₁),
    destHolds_of ?_ hd', by rw [hk.hp]; exact hhp₁, by rw [hk.hp]; omega,
    hdict₄.frame fun x hx ↦ hx₅ x (ne_of_heapTop hx) (by omega), ?_, ?_, ?_⟩
  · rw [hpc₅, hpc₂, hpc₁]
    simp only [primI, primBodyI, List.length_append, List.length_cons, List.length_nil,
      putI_length]
    omega
  · rw [hw₅, hk₁₄ _ (.inl rfl), hI₁.zero]; exact .nat 0
  · have c₂ := hcost₂; have c₃ := h₃.cost_le; have c₄ := h₄.cost_le; have c₅ := h₅.cost_le
    have := limbs_dictAddr k
    simp only [List.length_cons, List.length_nil] at c₂
    unfold Price.dictSet Price.fetch Price.put
    omega
  · rw [h₅.input_eq, h₄.input_eq, h₃.input_eq, hin₂, hin₁]
  · rw [h₅.output_eq, h₄.output_eq, h₃.output_eq, hout₂, hout₁]

/-! ## The rules on `Dict.get` and `Dict.set`

The dictionary of the Lean expression is the judgment's current one: a stale dictionary does not
unify, so it does not compile. -/

theorem Rule.dictGet {d₀ d₁ : Dict} {t : Term} {k c : ℕ}
    (h : RunsS P env d₀ t (encodeValue k) d₁ c) :
    RunsS P env d₀ (.primitive .dictGet [t]) (encodeValue (d₁.get k)) d₁ (c + Price.dictGet k) :=
  (RunsS.dictGet (RunsListS.cons h RunsListS.nil)).of_eq (by omega)

theorem Rule.dictSet {d₀ d₁ d₂ : Dict} {t u : Term} {k w c e : ℕ}
    (h : RunsS P env d₀ t (encodeValue k) d₁ c) (hu : RunsS P env d₁ u (encodeValue w) d₂ e) :
    RunsS P env d₀ (.primitive .dictSet [t, u]) (encodeValue (d₂.set k w)) (d₂.set k w)
      (c + e + Price.dictSet k) :=
  (RunsS.dictSet (RunsListS.cons h (RunsListS.cons hu RunsListS.nil))).of_eq (by omega)

end

end LeanVM.Ram
