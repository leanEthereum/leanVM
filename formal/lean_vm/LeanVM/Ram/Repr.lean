module

public import LeanVM.Ram.Defs

/-!
# Values in memory, as the memory grows

A representation over the frozen cells survives every step that extends them (`ValRep.mono`,
`EnvOK.mono`): a write to a fresh cell (`Extends.update_fresh`) or to a register
(`Extends.update_reg`). A list of numbers' cons records, as the epilogue walks them
(`valRep_ofList_nil`, `valRep_ofList_cons`).

The invariants under the writes the simulation makes: `Inv` and `FrameInv` read only a few cells
(`Inv.congr`, `FrameInv.congr`), a cell below the heap pointer may be frozen (`Inv.extend`,
`Inv.write_freeze`, `FrameInv.extend`), the heap pointer bumped (`Inv.bump`). `Footprint`
composes (`Footprint.trans`, `Footprint.mono`). Freezing `x` is `fun y ↦ D y ∨ y = x` throughout.
-/

namespace LeanVM.Ram

open LeanVM.Ram.Lang (MachineValue MachineProgram Term PrimitiveOperation MachineEncoding encodeValue)
open LeanVM.Machine (Instruction Program State Op limbs)

@[expose] public section

/-! ## Extending the frozen cells -/

theorem Extends.refl (D : ℕ → Prop) (m : ℕ → ℕ) : Extends D D m m :=
  fun _ h ↦ ⟨h, rfl⟩

theorem Extends.trans {D₁ D₂ D₃ : ℕ → Prop} {m₁ m₂ m₃ : ℕ → ℕ} (h₁ : Extends D₁ D₂ m₁ m₂)
    (h₂ : Extends D₂ D₃ m₂ m₃) : Extends D₁ D₃ m₁ m₃ :=
  fun x h ↦ ⟨(h₂ x (h₁ x h).1).1, (h₂ x (h₁ x h).1).2.trans (h₁ x h).2⟩

/-- A memory change outside the frozen cells. -/
theorem Extends.of_eq {D : ℕ → Prop} {m m' : ℕ → ℕ} (h : ∀ x, D x → m' x = m x) :
    Extends D D m m' :=
  fun x hx ↦ ⟨hx, h x hx⟩

/-- More frozen cells, the memory unchanged. -/
theorem Extends.of_imp {D D' : ℕ → Prop} {m : ℕ → ℕ} (h : ∀ x, D x → D' x) : Extends D D' m m :=
  fun x hx ↦ ⟨h x hx, rfl⟩

/-- A write to a cell not frozen. -/
theorem Extends.update_unfrozen {D : ℕ → Prop} {m : ℕ → ℕ} {x w : ℕ} (h : ¬ D x) :
    Extends D D m (Function.update m x w) :=
  .of_eq fun y hy ↦ Function.update_of_ne (by rintro rfl; exact h hy) _ _

/-- Freezing `x`. -/
theorem Extends.freeze {D : ℕ → Prop} {m : ℕ → ℕ} (x : ℕ) :
    Extends D (fun y ↦ D y ∨ y = x) m m :=
  .of_imp fun _ ↦ Or.inl

theorem Extends.update_fresh {D : ℕ → Prop} {m : ℕ → ℕ} {x w : ℕ} (h : ¬ D x) :
    Extends D (fun y ↦ D y ∨ y = x) m (Function.update m x w) :=
  (Extends.update_unfrozen h).trans (.freeze x)

theorem Extends.update_reg {D : ℕ → Prop} {m : ℕ → ℕ} {x w : ℕ} (h : x < regEnd)
    (hD : ∀ y, D y → regEnd ≤ y) : Extends D D m (Function.update m x w) :=
  .update_unfrozen fun hx ↦ absurd (hD x hx) (Nat.not_le.2 h)

/-! ## Representations -/

mutual
theorem ValRep.mono {L : Layout} {D D' : ℕ → Prop} {m m' : ℕ → ℕ} {w : ℕ} {v : MachineValue}
    (h : ValRep L D m w v) (he : Extends D D' m m') : ValRep L D' m' w v :=
  match h with
  | .nat n => .nat n
  | .ctor hp hk hf => .ctor (he _ hp).1 ((he _ hp).2.trans hk) (FieldsRep.mono hf he)
  | .array hp hk hf => .array (he _ hp).1 ((he _ hp).2.trans hk) (FieldsRep.mono hf he)
  | .closure hp hp₁ hk hl hc hf =>
    .closure (he _ hp).1 (he _ hp₁).1 ((he _ hp).2.trans hk) ((he _ hp₁).2.trans hl) hc
      (FieldsRep.mono hf he)

theorem FieldsRep.mono {L : Layout} {D D' : ℕ → Prop} {m m' : ℕ → ℕ} {q : ℕ}
    {vs : List MachineValue} (h : FieldsRep L D m q vs) (he : Extends D D' m m') :
    FieldsRep L D' m' q vs :=
  match h with
  | .nil q => .nil q
  | .cons hq hv hf =>
    .cons (he _ hq).1 (by rw [(he _ hq).2]; exact ValRep.mono hv he) (FieldsRep.mono hf he)
end

theorem ValRep.nat_inv {L : Layout} {D : ℕ → Prop} {m : ℕ → ℕ} {w n : ℕ}
    (h : ValRep L D m w (.nat n)) : w = n := by
  cases h; rfl

theorem ValRep.ctor_inv {L : Layout} {D : ℕ → Prop} {m : ℕ → ℕ} {w k : ℕ}
    {fs : List MachineValue} (h : ValRep L D m w (.constructor k fs)) :
    D w ∧ m w = k ∧ FieldsRep L D m (w + 1) fs := by
  cases h; exact ⟨‹_›, ‹_›, ‹_›⟩

theorem ValRep.array_inv {L : Layout} {D : ℕ → Prop} {m : ℕ → ℕ} {w : ℕ}
    {xs : Array MachineValue} (h : ValRep L D m w (.array xs)) :
    D w ∧ m w = xs.size ∧ FieldsRep L D m (w + 1) xs.toList := by
  cases h; exact ⟨‹_›, ‹_›, ‹_›⟩

theorem ValRep.closure_inv {L : Layout} {D : ℕ → Prop} {m : ℕ → ℕ} {w f : ℕ}
    {us : List MachineValue} (h : ValRep L D m w (.closure f us)) :
    D w ∧ D (w + 1) ∧ m w = L.entry f ∧ m (w + 1) = us.length ∧ us.length ≤ L.capMax ∧
      FieldsRep L D m (w + 2) us := by
  cases h; exact ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩

theorem FieldsRep.cons_inv {L : Layout} {D : ℕ → Prop} {m : ℕ → ℕ} {q : ℕ} {v : MachineValue}
    {vs : List MachineValue} (h : FieldsRep L D m q (v :: vs)) :
    D q ∧ ValRep L D m (m q) v ∧ FieldsRep L D m (q + 1) vs := by
  cases h; exact ⟨‹_›, ‹_›, ‹_›⟩

/-- Fields by index: entry `i` at `q + i`. -/
theorem fieldsRep_iff {L : Layout} {D : ℕ → Prop} {m : ℕ → ℕ} {q : ℕ} {vs : List MachineValue} :
    FieldsRep L D m q vs ↔
      ∀ (i : ℕ) v, vs[i]? = some v → D (q + i) ∧ ValRep L D m (m (q + i)) v := by
  induction vs generalizing q with
  | nil => exact ⟨fun _ _ _ h ↦ (nomatch h), fun _ ↦ .nil q⟩
  | cons v vs ih =>
    constructor
    · intro h i u hu
      obtain ⟨hq, hv, hf⟩ := h.cons_inv
      cases i with
      | zero => cases hu; exact ⟨hq, hv⟩
      | succ i => rw [show q + (i + 1) = q + 1 + i by omega]; exact ih.1 hf i u hu
    · intro h
      refine .cons (h 0 v rfl).1 (h 0 v rfl).2 (ih.2 fun i u hu ↦ ?_)
      rw [show q + 1 + i = q + (i + 1) by omega]; exact h (i + 1) u hu

theorem FieldsRep.get {L : Layout} {D : ℕ → Prop} {m : ℕ → ℕ} {q i : ℕ} {vs : List MachineValue}
    {v : MachineValue} (h : FieldsRep L D m q vs) (hv : vs[i]? = some v) :
    D (q + i) ∧ ValRep L D m (m (q + i)) v :=
  fieldsRep_iff.1 h i v hv

theorem fieldsRep_append {L : Layout} {D : ℕ → Prop} {m : ℕ → ℕ} {q : ℕ}
    {xs ys : List MachineValue} :
    FieldsRep L D m q (xs ++ ys) ↔ FieldsRep L D m q xs ∧ FieldsRep L D m (q + xs.length) ys := by
  induction xs generalizing q with
  | nil => exact ⟨fun h ↦ ⟨.nil q, h⟩, fun h ↦ h.2⟩
  | cons x xs ih =>
    have e : q + (x :: xs).length = q + 1 + xs.length := by simp only [List.length_cons]; omega
    rw [List.cons_append, e]
    constructor
    · intro h
      obtain ⟨hq, hv, hf⟩ := h.cons_inv
      exact ⟨.cons hq hv (ih.1 hf).1, (ih.1 hf).2⟩
    · rintro ⟨h, h'⟩
      obtain ⟨hq, hv, hf⟩ := h.cons_inv
      exact .cons hq hv (ih.2 ⟨hf, h'⟩)

theorem OpOK.mono {L : Layout} {D D' : ℕ → Prop} {m m' : ℕ → ℕ} {fp : ℕ} {o : Operand}
    {v : MachineValue} (h : OpOK L D m fp o v) (he : Extends D D' m m') : OpOK L D' m' fp o v := by
  refine ⟨fun off ho ↦ (he _ (h.1 off ho)).1, ?_⟩
  have hr : o.read m' fp = o.read m fp := by
    cases o with
    | slot off => exact (he _ (h.1 off rfl)).2
    | imm n => rfl
  rw [hr]; exact h.2.mono he

theorem EnvOK.mono {L : Layout} {D D' : ℕ → Prop} {m m' : ℕ → ℕ} {fp : ℕ} {ops : List Operand}
    {vals : List MachineValue} (h : EnvOK L D m fp ops vals) (he : Extends D D' m m') :
    EnvOK L D' m' fp ops vals := by
  intro i v hv
  obtain ⟨o, ho, hok⟩ := h i v hv
  exact ⟨o, ho, hok.mono he⟩

theorem EnvOK.nil {L : Layout} {D : ℕ → Prop} {m : ℕ → ℕ} {fp : ℕ} (ops : List Operand) :
    EnvOK L D m fp ops [] :=
  fun _ _ h ↦ nomatch h

theorem EnvOK.append {L : Layout} {D : ℕ → Prop} {m : ℕ → ℕ} {fp : ℕ} {ops₁ ops₂ : List Operand}
    {vs₁ vs₂ : List MachineValue} (h₁ : EnvOK L D m fp ops₁ vs₁) (hl : ops₁.length = vs₁.length)
    (h₂ : EnvOK L D m fp ops₂ vs₂) : EnvOK L D m fp (ops₁ ++ ops₂) (vs₁ ++ vs₂) := by
  intro i v hv
  by_cases hi : i < vs₁.length
  · rw [List.getElem?_append_left hi] at hv
    obtain ⟨o, ho, hok⟩ := h₁ i v hv
    exact ⟨o, by rw [List.getElem?_append_left (by omega)]; exact ho, hok⟩
  · rw [List.getElem?_append_right (Nat.not_lt.1 hi)] at hv
    obtain ⟨o, ho, hok⟩ := h₂ _ v hv
    exact ⟨o, by rw [List.getElem?_append_right (by omega), hl]; exact ho, hok⟩

theorem EnvOK.cons {L : Layout} {D : ℕ → Prop} {m : ℕ → ℕ} {fp : ℕ} {o : Operand}
    {ops : List Operand} {v : MachineValue} {vals : List MachineValue} (ho : OpOK L D m fp o v)
    (h : EnvOK L D m fp ops vals) : EnvOK L D m fp (o :: ops) (v :: vals) :=
  EnvOK.append (ops₁ := [o]) (vs₁ := [v])
    (fun i u hu ↦ by
      cases i with
      | zero => cases hu; exact ⟨o, rfl, ho⟩
      | succ i => exact nomatch hu) rfl h

theorem DestHolds.mono {L : Layout} {D D' : ℕ → Prop} {m m' : ℕ → ℕ} {fp : ℕ} {dest : Dest}
    {v : MachineValue} (h : DestHolds L D m fp dest v) (he : Extends D D' m m')
    (hres : dest = .res → m' rRes = m rRes) : DestHolds L D' m' fp dest v := by
  cases dest with
  | slot off => exact ⟨(he _ h.1).1, by rw [(he _ h.1).2]; exact h.2.mono he⟩
  | res => show ValRep L D' m' (m' rRes) v; rw [hres rfl]; exact ValRep.mono h he

/-! ## Lists of numbers -/

/-- The empty list's record: tag `0`. -/
theorem valRep_ofList_nil {L : Layout} {D : ℕ → Prop} {m : ℕ → ℕ} {w : ℕ}
    (h : ValRep L D m w (encodeValue ([] : List ℕ))) : m w = 0 :=
  (ValRep.ctor_inv (k := 0) (fs := []) h).2.1

/-- A cons record: tag `1`, the head, the pointer to the rest. -/
theorem valRep_ofList_cons {L : Layout} {D : ℕ → Prop} {m : ℕ → ℕ} {w x : ℕ} {xs : List ℕ}
    (h : ValRep L D m w (encodeValue (x :: xs))) :
    m w = 1 ∧ m (w + 1) = x ∧ ValRep L D m (m (w + 2)) (encodeValue xs) := by
  obtain ⟨-, hk, hf⟩ := ValRep.ctor_inv (k := 1) (fs := [.nat x, encodeValue xs]) h
  obtain ⟨-, hx, hf⟩ := hf.cons_inv
  obtain ⟨-, hr, -⟩ := hf.cons_inv
  exact ⟨hk, hx.nat_inv, hr⟩

/-! ## The invariants -/

/-- The cells `Inv` reads: `rZero`, `rOne`, `rHP` and the frozen cells. -/
def Kept (D : ℕ → Prop) (x : ℕ) : Prop := x = rZero ∨ x = rOne ∨ x = rHP ∨ D x

/-- A register from `rFP` on is not kept. -/
theorem Kept.ne_reg {L : Layout} {D : ℕ → Prop} {s : State} {Hmax x r : ℕ} (h : Inv L D s Hmax)
    (hx : Kept D x) (hr : rFP ≤ r) (hr' : r < regEnd) : x ≠ r := by
  rintro rfl
  rcases hx with hx | hx | hx | hx
  · exact absurd hr (by rw [hx]; decide)
  · exact absurd hr (by rw [hx]; decide)
  · exact absurd hr (by rw [hx]; decide)
  · exact absurd (h.noReg _ hx) (Nat.not_le.2 hr')

/-- A cell neither a register nor frozen is not kept. -/
theorem Kept.ne_unfrozen {D : ℕ → Prop} {x y : ℕ} (hx : Kept D x) (hy : ¬ D y) (hy' : regEnd ≤ y) :
    x ≠ y := by
  rintro rfl
  rcases hx with hx | hx | hx | hx
  · exact absurd hy' (by rw [hx]; decide)
  · exact absurd hy' (by rw [hx]; decide)
  · exact absurd hy' (by rw [hx]; decide)
  · exact hy hx

/-- `Inv` reads the memory at `rZero`, `rOne`, the frozen cells and `rHP`, which may grow. -/
theorem Inv.congr {L : Layout} {D : ℕ → Prop} {s s' : State} {Hmax : ℕ} (h : Inv L D s Hmax)
    (hm : ∀ x, x = rZero ∨ x = rOne ∨ D x → s'.m x = s.m x) (hhp : s.m rHP ≤ s'.m rHP)
    (hmax : s'.m rHP ≤ Hmax) : Inv L D s' Hmax where
  zero := (hm _ (.inl rfl)).trans h.zero
  one := (hm _ (.inr (.inl rfl))).trans h.one
  static := by
    obtain ⟨hp, ht, hj⟩ := h.static
    refine ⟨fun n hn ↦ ?_, fun k hk ↦ ?_, fun i hi ↦ ?_⟩
    · exact ⟨(hp n hn).1, (hm _ (.inr (.inr (hp n hn).1))).trans (hp n hn).2⟩
    · exact ⟨(ht k hk).1, (hm _ (.inr (.inr (ht k hk).1))).trans (ht k hk).2⟩
    · exact ⟨(hj i hi).1, (hm _ (.inr (.inr (hj i hi).1))).trans (hj i hi).2⟩
  noReg := h.noReg
  fresh x hx := h.fresh x (Nat.le_trans hhp hx)
  hp := ⟨Nat.le_trans h.hp.1 hhp, hmax⟩

/-- `Inv` survives a memory change outside the cells it reads (`Kept`). -/
theorem Inv.of_kept {L : Layout} {D : ℕ → Prop} {s s' : State} {Hmax : ℕ} (h : Inv L D s Hmax)
    (hm : ∀ x, Kept D x → s'.m x = s.m x) : Inv L D s' Hmax :=
  h.congr (fun x hx ↦ hm x (hx.imp_right (Or.imp_right Or.inr)))
    (Nat.le_of_eq (hm _ (.inr (.inr (.inl rfl)))).symm)
    (by rw [hm _ (.inr (.inr (.inl rfl)))]; exact h.hp.2)

/-- A write to a register from `rFP` on. -/
theorem Inv.update_reg {L : Layout} {D : ℕ → Prop} {s s' : State} {Hmax x w : ℕ}
    (h : Inv L D s Hmax) (hm : s'.m = Function.update s.m x w) (hx : rFP ≤ x) (hx' : x < regEnd) :
    Inv L D s' Hmax :=
  h.of_kept fun y hy ↦ by rw [hm, Function.update_of_ne (hy.ne_reg h hx hx')]

/-- A write to a cell neither a register nor frozen. -/
theorem Inv.update_unfrozen {L : Layout} {D : ℕ → Prop} {s s' : State} {Hmax x w : ℕ}
    (h : Inv L D s Hmax) (hm : s'.m = Function.update s.m x w) (hx : regEnd ≤ x) (hD : ¬ D x) :
    Inv L D s' Hmax :=
  h.of_kept fun y hy ↦ by rw [hm, Function.update_of_ne (hy.ne_unfrozen hD hx)]

/-- The heap pointer bumped within `Hmax`. -/
theorem Inv.bump {L : Layout} {D : ℕ → Prop} {s s' : State} {Hmax h' : ℕ} (h : Inv L D s Hmax)
    (hm : s'.m = Function.update s.m rHP h') (hle : s.m rHP ≤ h') (hmax : h' ≤ Hmax) :
    Inv L D s' Hmax :=
  h.congr (fun x hx ↦ by
      rw [hm, Function.update_of_ne]
      rintro rfl
      rcases hx with hx | hx | hx
      · exact absurd hx (by decide)
      · exact absurd hx (by decide)
      · exact absurd (h.noReg _ hx) (by decide))
    (by rw [hm, Function.update_self]; exact hle) (by rw [hm, Function.update_self]; exact hmax)

/-- More frozen cells, each new one past the registers and below the heap pointer. -/
theorem Inv.extend {L : Layout} {D D' : ℕ → Prop} {s : State} {Hmax : ℕ} (h : Inv L D s Hmax)
    (hsub : ∀ x, D x → D' x) (hnew : ∀ x, D' x → D x ∨ (regEnd ≤ x ∧ x < s.m rHP)) :
    Inv L D' s Hmax where
  zero := h.zero
  one := h.one
  static := by
    obtain ⟨hp, ht, hj⟩ := h.static
    exact ⟨fun n hn ↦ ⟨hsub _ (hp n hn).1, (hp n hn).2⟩,
      fun k hk ↦ ⟨hsub _ (ht k hk).1, (ht k hk).2⟩, fun i hi ↦ ⟨hsub _ (hj i hi).1, (hj i hi).2⟩⟩
  noReg x hx := (hnew x hx).elim (h.noReg x) And.left
  fresh x hx hD := (hnew x hD).elim (h.fresh x hx) fun h' ↦ absurd hx (Nat.not_le.2 h'.2)
  hp := h.hp

/-- Freezing a cell past the registers and below the heap pointer. -/
theorem Inv.freeze {L : Layout} {D : ℕ → Prop} {s : State} {Hmax x : ℕ} (h : Inv L D s Hmax)
    (hx : regEnd ≤ x) (hlt : x < s.m rHP) : Inv L (fun y ↦ D y ∨ y = x) s Hmax :=
  h.extend (fun _ ↦ Or.inl) fun y hy ↦ hy.imp_right fun e ↦ by subst e; exact ⟨hx, hlt⟩

/-- A write to a cell neither a register nor frozen, below the heap pointer, which it freezes. -/
theorem Inv.write_freeze {L : Layout} {D : ℕ → Prop} {s s' : State} {Hmax x w : ℕ}
    (h : Inv L D s Hmax) (hm : s'.m = Function.update s.m x w) (hx : regEnd ≤ x) (hD : ¬ D x)
    (hlt : x < s.m rHP) : Inv L (fun y ↦ D y ∨ y = x) s' Hmax := by
  have h' := h.update_unfrozen hm hx hD
  refine h'.freeze hx ?_
  rw [hm, Function.update_of_ne]; · exact hlt
  rintro rfl; exact absurd hx (by decide)

/-- `FrameInv` reads `rFP` and `rHP`, which may grow. -/
theorem FrameInv.congr {L : Layout} {D : ℕ → Prop} {s s' : State} {f fp next : ℕ}
    (h : FrameInv L D s f fp next) (hfp : s'.m rFP = s.m rFP) (hhp : s.m rHP ≤ s'.m rHP) :
    FrameInv L D s' f fp next :=
  ⟨hfp.trans h.fpReg, ⟨h.inHeap.1, Nat.le_trans h.inHeap.2 hhp⟩, h.unwritten⟩

theorem FrameInv.mono_next {L : Layout} {D : ℕ → Prop} {s : State} {f fp next next' : ℕ}
    (h : FrameInv L D s f fp next) (hn : next ≤ next') : FrameInv L D s f fp next' :=
  ⟨h.fpReg, h.inHeap, fun j hj ↦ h.unwritten j (Nat.le_trans hn hj)⟩

/-- More frozen cells, none in the frame's slots from `next` on. -/
theorem FrameInv.extend {L : Layout} {D D' : ℕ → Prop} {s : State} {f fp next : ℕ}
    (h : FrameInv L D s f fp next)
    (hnew : ∀ x, D' x → D x ∨ x < fp + next ∨ fp + L.frameSize f ≤ x) :
    FrameInv L D' s f fp next :=
  ⟨h.fpReg, h.inHeap, fun j hj hj' hD ↦ by
    rcases hnew _ hD with hD | hx | hx
    · exact h.unwritten j hj hj' hD
    · omega
    · omega⟩

/-- Freezing slot `j`, from `next` on: the slots from `j + 1` on stay unwritten. -/
theorem FrameInv.freeze_slot {L : Layout} {D : ℕ → Prop} {s : State} {f fp next j : ℕ}
    (h : FrameInv L D s f fp next) (hj : next ≤ j) :
    FrameInv L (fun y ↦ D y ∨ y = fp + j) s f fp (j + 1) :=
  ⟨h.fpReg, h.inHeap, fun k hk hk' hD ↦ hD.elim (h.unwritten k (by omega) hk') (by omega)⟩

/-- Freezing a slot below `next` (a destination). -/
theorem FrameInv.freeze_below {L : Layout} {D : ℕ → Prop} {s : State} {f fp next off : ℕ}
    (h : FrameInv L D s f fp next) (ho : off < next) :
    FrameInv L (fun y ↦ D y ∨ y = fp + off) s f fp next :=
  h.extend fun _ hx ↦ hx.imp_right fun e ↦ .inl (by omega)

/-- Freezing a cell at or above the heap pointer's. -/
theorem FrameInv.freeze_heap {L : Layout} {D : ℕ → Prop} {s : State} {f fp next x : ℕ}
    (h : FrameInv L D s f fp next) (hx : s.m rHP ≤ x) :
    FrameInv L (fun y ↦ D y ∨ y = x) s f fp next :=
  h.extend fun _ hy ↦ hy.imp_right fun e ↦ .inr (by have := h.inHeap.2; omega)

/-- A write to slot `j` (from `next` on, in the frame) that freezes it. -/
theorem Inv.write_slot {L : Layout} {D : ℕ → Prop} {s s' : State} {Hmax f fp next j w : ℕ}
    (h : Inv L D s Hmax) (hf : FrameInv L D s f fp next) (hL : regEnd ≤ L.heapBase)
    (hj : next ≤ j) (hj' : j < L.frameSize f) (hm : s'.m = Function.update s.m (fp + j) w) :
    Inv L (fun y ↦ D y ∨ y = fp + j) s' Hmax :=
  h.write_freeze hm (by have := hf.inHeap.1; omega) (hf.unwritten j hj hj')
    (by have := hf.inHeap.2; omega)

/-! ## Footprints -/

section Footprint

variable {D D₁ D₂ D₃ : ℕ → Prop} {fp lo hi : ℕ} {dest : Dest} {h : ℕ}

theorem Footprint.refl : Footprint D D fp lo hi dest h := fun _ h₁ h₂ ↦ absurd h₁ h₂

theorem Footprint.trans (h₁ : Footprint D₁ D₂ fp lo hi dest h)
    (h₂ : Footprint D₂ D₃ fp lo hi dest h) : Footprint D₁ D₃ fp lo hi dest h := by
  intro x hx hx₁
  by_cases hx₂ : D₂ x
  · exact h₁ x hx₂ hx₁
  · exact h₂ x hx hx₂

theorem Footprint.mono {lo' hi' h' : ℕ} (hf : Footprint D₁ D₂ fp lo hi dest h) (hlo : lo' ≤ lo)
    (hhi : hi ≤ hi') (hh : h' ≤ h) : Footprint D₁ D₂ fp lo' hi' dest h' := by
  intro x hx hx₁
  rcases hf x hx hx₁ with hr | hd | hh'
  · exact .inl ⟨by omega, by omega⟩
  · exact .inr (.inl hd)
  · exact .inr (.inr (by omega))

/-- No new cell at a destination: any destination. -/
theorem Footprint.of_res (hf : Footprint D₁ D₂ fp lo hi .res h) :
    Footprint D₁ D₂ fp lo hi dest h := by
  intro x hx hx₁
  rcases hf x hx hx₁ with hr | ⟨_, hd, _⟩ | hh
  · exact .inl hr
  · cases hd
  · exact .inr (.inr hh)

/-- A destination slot within the range. -/
theorem Footprint.res_of_slot {o : ℕ} (hf : Footprint D₁ D₂ fp lo hi (.slot o) h) (ho : lo ≤ o)
    (ho' : o < hi) : Footprint D₁ D₂ fp lo hi .res h := by
  intro x hx hx₁
  rcases hf x hx hx₁ with hr | ⟨_, hd, hxo⟩ | hh
  · exact .inl hr
  · cases hd; exact .inl ⟨by omega, by omega⟩
  · exact .inr (.inr hh)

/-- Freezing one allowed cell. -/
theorem Footprint.freeze {x : ℕ}
    (hx : (fp + lo ≤ x ∧ x < fp + hi) ∨ (∃ o, dest = .slot o ∧ x = fp + o) ∨ h ≤ x) :
    Footprint D (fun y ↦ D y ∨ y = x) fp lo hi dest h := by
  rintro y (hy | rfl) hy'
  · exact absurd hy hy'
  · exact hx

end Footprint

end

end LeanVM.Ram
