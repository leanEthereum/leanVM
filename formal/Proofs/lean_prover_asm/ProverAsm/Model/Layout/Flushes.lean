module

public import ProverAsm.Model.Layout.Coord

/-!
# The tables' flush forms are shaped

Every coordinate of every tuple the tables flush (`tables`, `Flushes`) is a form whose monomials
have degree at most two and whose coefficients lie in `K` (`Shaped`): the prover's `tables::coord`
turns each into a coordinate without reaching its `assert!` or its `unreachable!`, and the
coordinate is the form (`value_coordOf`). The forms are built from constants in `K` (the
separators, powers of `g`, `0`), columns and products of two columns, by sums: each step keeps the
shape (`shaped_add`, `shaped_sum`, `FShaped.pair`).
-/

@[expose] public section

namespace ProverAsm.Model.Layout

open LeanVM.Parameters LeanVM.Protocol.Verifier

/-! ## `K` inside `E` -/

theorem inK_ofK (a : K) : InK (ofK a) := ⟨a, rfl⟩

@[simp] theorem inK_zero : InK 0 := ⟨0, map_zero ofKHom⟩

theorem inK_one : InK 1 := ⟨1, map_one ofKHom⟩

theorem inK_add {x y : E} (hx : InK x) (hy : InK y) : InK (x + y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, map_add ofKHom a b⟩

theorem inK_mul {x y : E} (hx : InK x) (hy : InK y) : InK (x * y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a * b, map_mul ofKHom a b⟩

theorem inK_pow {x : E} (hx : InK x) (n : Nat) : InK (x ^ n) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨a ^ n, map_pow ofKHom a n⟩

@[simp] theorem inK_gpow (n : Nat) : InK (gpow n) := inK_pow (inK_ofK _) n

@[simp] theorem inK_seps : InK sepState ∧ InK sepMem ∧ InK sepBytecode ∧ InK sepConstraint :=
  ⟨inK_one, inK_ofK _, inK_pow (inK_ofK _) 2, inK_pow (inK_ofK _) 3⟩

/-! ## Shaped forms -/

@[simp] theorem shaped_empty : Shaped {} := fun _ h ↦ nomatch h

@[simp] theorem shaped_const_iff (v : E) : Shaped (Form.const v) ↔ InK v := by
  simp [Shaped, Form.const]

theorem shaped_const {v : E} (hv : InK v) : Shaped (Form.const v) := (shaped_const_iff v).mpr hv

@[simp] theorem shaped_col (i e : Nat) : Shaped (Form.col i e) := by
  intro t ht
  simp only [Form.col, List.mem_singleton] at ht
  subst ht
  exact ⟨by simp, inK_gpow e⟩

@[simp] theorem shaped_prod (a b e : Nat) : Shaped (Form.prod a b e) := by
  intro t ht
  simp only [Form.prod, List.mem_singleton] at ht
  subst ht
  exact ⟨by simp, inK_gpow e⟩

/-- `addTerm` keeps every term's shape. -/
theorem addTerm_shaped (acc : List (List Nat × E)) (m : List Nat) (c : E)
    (hacc : ∀ t ∈ acc, t.1.length ≤ 2 ∧ InK t.2) (hm : m.length ≤ 2) (hc : InK c) :
    ∀ t ∈ addTerm acc m c, t.1.length ≤ 2 ∧ InK t.2 := by
  induction acc with
  | nil =>
    intro t ht
    simp only [addTerm, List.mem_singleton] at ht
    subst ht
    exact ⟨hm, inK_add inK_zero hc⟩
  | cons t' rest ih =>
    have ht' := hacc t' List.mem_cons_self
    have hrest := ih fun t ht ↦ hacc t (List.mem_cons_of_mem t' ht)
    intro t ht
    unfold addTerm at ht
    split at ht
    · simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ⟨ht'.1, inK_add ht'.2 hc⟩
      · exact hacc t (List.mem_cons_of_mem _ ht)
    · simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ht'
      · exact hrest t ht

theorem shaped_addScaled {f g : Form} {w : E} (hf : Shaped f) (hg : Shaped g) (hw : InK w) :
    Shaped (f.addScaled g w) := by
  unfold Form.addScaled Shaped
  simp only
  have key : ∀ (ts acc : List (List Nat × E)), (∀ t ∈ ts, t.1.length ≤ 2 ∧ InK t.2) →
      (∀ t ∈ acc, t.1.length ≤ 2 ∧ InK t.2) →
      ∀ t ∈ ts.foldl (fun acc t ↦ addTerm acc t.1 (w * t.2)) acc, t.1.length ≤ 2 ∧ InK t.2 := by
    intro ts
    induction ts with
    | nil => intro acc _ hacc; exact hacc
    | cons s ts ih =>
      intro acc hts hacc
      have hs := hts s List.mem_cons_self
      exact ih _ (fun t ht ↦ hts t (List.mem_cons_of_mem s ht))
        (addTerm_shaped acc s.1 _ hacc hs.1 (inK_mul hw hs.2))
  exact key g.terms f.terms hg hf

@[simp] theorem shaped_add {f g : Form} (hf : Shaped f) (hg : Shaped g) : Shaped (f.add g) :=
  shaped_addScaled hf hg inK_one

@[simp] theorem shaped_sum {forms : List Form} (h : ∀ g ∈ forms, Shaped g) : Shaped (Form.sum forms) := by
  unfold Form.sum
  have key : ∀ (fs : List Form) (acc : Form), (∀ g ∈ fs, Shaped g) → Shaped acc →
      Shaped (fs.foldl Form.add acc) := by
    intro fs
    induction fs with
    | nil => intro acc _ hacc; exact hacc
    | cons g fs ih =>
      intro acc hfs hacc
      exact ih _ (fun g' hg' ↦ hfs g' (List.mem_cons_of_mem g hg'))
        (shaped_add hacc (hfs g List.mem_cons_self))
  exact key forms {} h shaped_empty

@[simp] theorem shaped_layoutLimb (even odd : Option Nat) (flag : Nat) (missing : Option Nat) :
    Shaped (layoutLimb even odd flag missing) := by
  unfold layoutLimb
  generalize even.orElse (fun _ ↦ missing) = a
  generalize odd.orElse (fun _ ↦ missing) = b
  dsimp only
  split
  · cases a <;> simp
  · apply shaped_sum
    cases a <;> cases b <;> simp

/-! ## Shaped flushes -/

/-- Flushes whose every pushed and pulled coordinate is shaped. -/
def FShaped (fl : Flushes) : Prop :=
  (∀ tu ∈ fl.push, ∀ f ∈ tu, Shaped f) ∧ ∀ tu ∈ fl.pull, ∀ f ∈ tu, Shaped f

@[simp] theorem fshaped_empty : FShaped {} := ⟨fun _ h ↦ (nomatch h), fun _ h ↦ (nomatch h)⟩

@[simp] theorem fshaped_pair_iff (fl : Flushes) (push pull : List Form) :
    FShaped (fl.pair push pull) ↔
      FShaped fl ∧ (∀ f ∈ push, Shaped f) ∧ ∀ f ∈ pull, Shaped f := by
  simp only [FShaped, Flushes.pair, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun tu h ↦ h1 tu (.inl h), fun tu h ↦ h2 tu (.inl h)⟩, h1 _ (.inr rfl),
      h2 _ (.inr rfl)⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨fun tu h ↦ ?_, fun tu h ↦ ?_⟩
    · rcases h with h | rfl
      · exact h1 tu h
      · exact h3
    · rcases h with h | rfl
      · exact h2 tu h
      · exact h4

/-- A fold of flush steps each of which keeps the shape keeps it. -/
theorem fshaped_foldl {α : Type} (l : List α) (step : Flushes → α → Flushes)
    (hstep : ∀ fl x, FShaped fl → FShaped (step fl x)) :
    ∀ fl, FShaped fl → FShaped (l.foldl step fl) := by
  induction l with
  | nil => intro fl h; exact h
  | cons x l ih => intro fl h; exact ih _ (hstep fl x h)

/-- A fold of form steps each of which keeps the shape keeps it. -/
theorem shaped_foldl {α : Type} (l : List α) (step : Form → α → Form)
    (hstep : ∀ f x, Shaped f → Shaped (step f x)) :
    ∀ f, Shaped f → Shaped (l.foldl step f) := by
  induction l with
  | nil => intro f h; exact h
  | cons x l ih => intro f h; exact ih _ (hstep f x h)

/-! Each combinator of `Flushes` is a `pair` of tuples, shaped when its forms are. -/

@[simp] theorem fshaped_stateDerived_iff (fl : Flushes) (pc fp : Nat) (npc nfp : Form) :
    FShaped (fl.stateDerived pc fp npc nfp) ↔ FShaped fl ∧ Shaped npc ∧ Shaped nfp := by
  simp [Flushes.stateDerived]

@[simp] theorem fshaped_stateStep_iff (fl : Flushes) (pc fp : Nat) :
    FShaped (fl.stateStep pc fp) ↔ FShaped fl := by
  simp [Flushes.stateStep]

@[simp] theorem fshaped_constraints_iff (fl : Flushes) (cs : List Form) :
    FShaped (fl.constraints cs) ↔ FShaped fl ∧ ∀ f ∈ cs, Shaped f := by
  simp [Flushes.constraints]

@[simp] theorem fshaped_counted_iff (fl : Flushes) (pre : List Form) (counter : Form) (count : Nat)
    (suffix : List Form) :
    FShaped (fl.counted pre counter count suffix) ↔
      FShaped fl ∧ (∀ f ∈ pre, Shaped f) ∧ Shaped counter ∧ ∀ f ∈ suffix, Shaped f := by
  simp only [Flushes.counted, fshaped_pair_iff, List.forall_mem_append, List.forall_mem_singleton,
    shaped_col, and_true]
  constructor
  · rintro ⟨h, ⟨⟨hp, hc⟩, hs⟩, _⟩
    exact ⟨h, hp, hc, hs⟩
  · rintro ⟨h, hp, hc, hs⟩
    exact ⟨h, ⟨⟨hp, hc⟩, hs⟩, hp, hs⟩

@[simp] theorem fshaped_bytecode_iff (fl : Flushes) (pc count opcode : Nat) (operands : List Form) :
    FShaped (fl.bytecode pc count opcode operands) ↔ FShaped fl ∧ ∀ f ∈ operands, Shaped f := by
  simp [Flushes.bytecode]

@[simp] theorem fshaped_memory_iff (fl : Flushes) (address : Form) (count : Nat)
    (values : List Form) :
    FShaped (fl.memory address count values) ↔
      FShaped fl ∧ Shaped address ∧ ∀ f ∈ values, Shaped f := by
  simp [Flushes.memory]

@[simp] theorem fshaped_memoryIfAny_iff (fl : Flushes) (flags : List Nat) (address : Form)
    (count : Nat) (values : List Form) :
    FShaped (fl.memoryIfAny flags address count values) ↔
      FShaped fl ∧ Shaped address ∧ ∀ f ∈ values, Shaped f := by
  have hc : Shaped (Form.sum (Form.col count :: flags.flatMap fun flag ↦
      [Form.prod flag count 1, Form.prod flag count])) := by
    apply shaped_sum
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hg
    rcases hg with rfl | ⟨flag, _, rfl | rfl⟩ <;> simp
  simp [Flushes.memoryIfAny, hc]

@[simp] theorem fshaped_memoryCols_iff (fl : Flushes) (address : Form) (count : Nat)
    (columns : List Nat) :
    FShaped (fl.memoryCols address count columns) ↔ FShaped fl ∧ Shaped address := by
  have hv : ∀ f ∈ columns.map (Form.col ·) ++ List.replicate (3 - columns.length) (Form.const 0),
      Shaped f := by
    intro f hf
    simp only [List.mem_append, List.mem_map, List.mem_replicate] at hf
    rcases hf with ⟨a, _, rfl⟩ | ⟨_, rfl⟩ <;> simp
  simp only [Flushes.memoryCols, fshaped_memory_iff]
  exact ⟨fun ⟨h, ha, _⟩ ↦ ⟨h, ha⟩, fun ⟨h, ha⟩ ↦ ⟨h, ha, hv⟩⟩

theorem flushesSet_shaped : FShaped flushesSet := by
  simp [flushesSet]

theorem flushesArith_shaped (opcode : Nat) (multiply : Bool) :
    FShaped (flushesArith opcode multiply) := by
  cases multiply
  · simp [flushesArith]
  · simp only [flushesArith, ite_true, fshaped_memory_iff, fshaped_memoryCols_iff,
      fshaped_bytecode_iff, fshaped_stateStep_iff, fshaped_empty, shaped_prod, true_and]
    refine ⟨by simp, ?_⟩
    simp only [List.mem_map]
    rintro f ⟨lane, _, rfl⟩
    apply shaped_sum
    simp only [List.mem_map]
    rintro g ⟨⟨j, k⟩, _, rfl⟩
    exact shaped_prod _ _ _

theorem flushesDeref_shaped : FShaped flushesDeref := by
  simp [flushesDeref]

theorem flushesJump_shaped : FShaped flushesJump := by
  simp [flushesJump]

/-- `flushesKeccak`'s placed writes, a fold of sums of products onto a limb, keep its shape. -/
private theorem shaped_placed (k : Nat) (l : List (Nat × Nat)) (base : Form) (h : Shaped base) :
    Shaped (l.foldl (fun form x ↦ (form.add (Form.prod x.1 (keccakOut + k))).add
      (Form.sum ((keccakPlaceLimb x.2 k).map fun col ↦ Form.prod x.1 col))) base) :=
  shaped_foldl l _ (fun _ _ hf ↦ shaped_add (shaped_add hf (shaped_prod _ _ _))
    (shaped_sum (by simp))) base h

theorem flushesKeccak_shaped : FShaped flushesKeccak := by
  unfold flushesKeccak
  dsimp only
  apply fshaped_foldl
  · intro fl cell h
    split_ifs <;> simp [h, shaped_placed]
  · apply fshaped_foldl
    · intro fl k h
      simp only [fshaped_memory_iff, shaped_prod]
      refine ⟨h, trivial, ?_⟩
      intro f hf
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hf
      rcases hf with ⟨o, _, rfl⟩ | rfl
      · cases o <;> simp
      · simp
    · apply fshaped_foldl
      · intro fl cell h
        split_ifs <;> simp [h]
      · simp

end ProverAsm.Model.Layout

end
