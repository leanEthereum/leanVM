module

public import LeanVM.Ram.Compile
public import LeanVM.Ram.Steps
import LeanVM.Ram.Repr
public import LeanVM.Ram.Code.Basic

/-!
# Data's code: invariants, destinations, fields, dispatch

The invariants survive a write that leaves the cells they read (`Keeps`): a scratch register, a
cell not frozen. A destination's cell is written by `put_word`, then frozen (`freeze_dest`). A
record's fields written in turn (`fields_spec`), a `case`'s jump to its alternative
(`dispatch_spec`).
-/

namespace LeanVM.Ram

open LeanVM.Ram.Lang (MachineValue MachineProgram Term PrimitiveOperation limbs_mono one_le_limbs)
open LeanVM.CostMachine (Instruction Program State Op limbs)

@[expose] public section

/-! ## Writes that keep the invariants -/

/-- The cells the invariants read keep their words: `rZero`, `rOne`, `rHP`, `rFP` and the frozen
cells. -/
def Keeps (D : ℕ → Prop) (m m' : ℕ → ℕ) : Prop :=
  ∀ y, (y = rZero ∨ y = rOne ∨ y = rHP ∨ y = rFP ∨ D y) → m' y = m y

section Keeps

variable {L : Layout} {D : ℕ → Prop} {m m₁ m₂ m₃ : ℕ → ℕ}

theorem Keeps.rfl' : Keeps D m m := fun _ _ ↦ rfl

theorem Keeps.trans (h₁ : Keeps D m₁ m₂) (h₂ : Keeps D m₂ m₃) : Keeps D m₁ m₃ :=
  fun y hy ↦ (h₂ y hy).trans (h₁ y hy)

/-- A write to a scratch register (past `rFP`). -/
theorem Keeps.update_reg (hD : ∀ y, D y → regEnd ≤ y) {x w : ℕ} (hx : rFP < x)
    (hx' : x < regEnd) : Keeps D m (Function.update m x w) := by
  intro y hy
  refine Function.update_of_ne ?_ _ _
  rintro rfl
  rcases hy with rfl | rfl | rfl | rfl | hy
  · exact absurd hx (by native_decide)
  · exact absurd hx (by native_decide)
  · exact absurd hx (by native_decide)
  · exact absurd hx (by native_decide)
  · exact absurd (hD _ hy) (by omega)

/-- A write to a cell past the registers, not frozen. -/
theorem Keeps.update_unfrozen {x w : ℕ} (hx : regEnd ≤ x) (hD : ¬ D x) :
    Keeps D m (Function.update m x w) := by
  intro y hy
  refine Function.update_of_ne ?_ _ _
  rintro rfl
  rcases hy with rfl | rfl | rfl | rfl | hy
  · exact absurd hx (by native_decide)
  · exact absurd hx (by native_decide)
  · exact absurd hx (by native_decide)
  · exact absurd hx (by native_decide)
  · exact hD hy

theorem Keeps.ext (h : Keeps D m₁ m₂) : Extends D D m₁ m₂ :=
  Extends.of_eq fun y hy ↦ h y (.inr (.inr (.inr (.inr hy))))

theorem Keeps.hp (h : Keeps D m₁ m₂) : m₂ rHP = m₁ rHP := h _ (.inr (.inr (.inl rfl)))

theorem Keeps.fp (h : Keeps D m₁ m₂) : m₂ rFP = m₁ rFP := h _ (.inr (.inr (.inr (.inl rfl))))

theorem Inv.keeps {s s' : State} {Hmax : ℕ} (h : Inv L D s Hmax) (hk : Keeps D s.m s'.m) :
    Inv L D s' Hmax :=
  h.of_kept fun y hy ↦ hk y (hy.imp_right (Or.imp_right (Or.imp_right Or.inr)))

theorem FrameInv.keeps {s s' : State} {f fp next : ℕ} (h : FrameInv L D s f fp next)
    (hk : Keeps D s.m s'.m) : FrameInv L D s' f fp next :=
  h.congr hk.fp (Nat.le_of_eq hk.hp.symm)

end Keeps

/-! ## Facts of the invariants -/

section Facts

variable {L : Layout} {D : ℕ → Prop} {s : State} {Hmax a : ℕ}

theorem Inv.pool (h : Inv L D s Hmax) {j : ℕ} (hj : j < L.poolSize) :
    s.m (L.poolBase + j) = j :=
  (h.static.1 j hj).2

theorem Inv.lt_hp (h : Inv L D s Hmax) {x : ℕ} (hx : D x) : x < s.m rHP :=
  Nat.lt_of_not_le fun h' ↦ h.fresh x h' hx

theorem Inv.le_max (h : Inv L D s Hmax) {x : ℕ} (hx : D x) : x ≤ Hmax :=
  Nat.le_of_lt (Nat.lt_of_lt_of_le (h.lt_hp hx) h.hp.2)

theorem one_le_of_limbs (ha : limbs Hmax ≤ a) : 1 ≤ a := Nat.le_trans (one_le_limbs _) ha

end Facts

section Layout

variable {P : MachineProgram}

theorem maxFrame_lt_poolSize : (layoutOf P).maxFrame + 3 ≤ (layoutOf P).poolSize := by
  show _ ≤ (layoutOf P).maxFrame + termsMax recordWidth P.toList + 3
  omega

theorem frameSize_lt_poolSize (f : ℕ) : (layoutOf P).frameSize f < (layoutOf P).poolSize := by
  have := frameSize_le_maxFrame (P := P) f
  have := maxFrame_lt_poolSize (P := P)
  omega

end Layout

/-! ## Operands and destinations -/

/-- `D` and the destination's cell. -/
def freezeDest (D : ℕ → Prop) (fp : ℕ) (dest : Dest) : ℕ → Prop :=
  fun y ↦ D y ∨ ∃ o, dest = .slot o ∧ y = fp + o

theorem DestFree.of_footprint {D D' : ℕ → Prop} {fp next next' hi h : ℕ} {dest : Dest}
    (hdf : DestFree D fp next dest) (hfp : Footprint D D' fp next hi .res h) (hn : next ≤ next')
    (hh : ∀ off, dest = .slot off → fp + off < h) : DestFree D' fp next' dest := by
  cases dest with
  | res => trivial
  | slot off =>
    refine ⟨Nat.lt_of_lt_of_le hdf.1 hn, fun hD ↦ ?_⟩
    rcases hfp _ hD hdf.2 with h₁ | ⟨_, h₂, _⟩ | h₃
    · have := hdf.1; omega
    · cases h₂
    · have := hh off rfl; omega

/-- Freezing the destination's cell (a slot below `next`). -/
theorem freeze_dest {L : Layout} {D : ℕ → Prop} {s : State} {Hmax f fp next : ℕ} {dest : Dest}
    (hL : regEnd ≤ L.heapBase) (hI : Inv L D s Hmax) (hF : FrameInv L D s f fp next)
    (hdf : DestFree D fp next dest) (hnext : next ≤ L.frameSize f) :
    Inv L (freezeDest D fp dest) s Hmax ∧ FrameInv L (freezeDest D fp dest) s f fp next ∧
      Extends D (freezeDest D fp dest) s.m s.m ∧
      (∀ lo hi h, Footprint D (freezeDest D fp dest) fp lo hi dest h) ∧
      (∀ o, dest = .slot o → freezeDest D fp dest (fp + o)) := by
  refine ⟨hI.extend (fun _ ↦ Or.inl) fun x hx ↦ ?_, hF.extend fun x hx ↦ ?_,
    Extends.of_imp fun _ ↦ Or.inl, fun lo hi h x hx hx' ↦ ?_, fun o ho ↦ .inr ⟨o, ho, rfl⟩⟩
  · rcases hx with hx | ⟨o, rfl, rfl⟩
    · exact .inl hx
    · have := hF.inHeap; have := hdf.1; omega
  · rcases hx with hx | ⟨o, rfl, rfl⟩
    · exact .inl hx
    · exact .inr (.inl (by have := hdf.1; omega))
  · rcases hx with hx | hx
    · exact absurd hx hx'
    · exact .inr (.inl hx)

theorem destHolds_of {L : Layout} {D : ℕ → Prop} {m : ℕ → ℕ} {fp : ℕ} {dest : Dest}
    {v : MachineValue} (hv : ValRep L D m (m (destCell fp dest)) v)
    (hd : ∀ o, dest = .slot o → D (fp + o)) : DestHolds L D m fp dest v := by
  cases dest with
  | slot o => exact ⟨hd o rfl, hv⟩
  | res => exact hv

/-! ## Fetching an operand, writing a destination -/

section Snippets

variable {P : MachineProgram} {a Hmax : ℕ} {s : State} {D : ℕ → Prop} {f fp next pc : ℕ}

/-- `fetchI` of an operand holding `v`: its word in `R`. -/
theorem fetch_op {R : ℕ} {o : Operand} {v : MachineValue}
    (hc : CodeAt (compile P) pc (fetchI (layoutOf P) R o)) (hpc : s.pc = pc)
    (ha : limbs Hmax ≤ a) (hI : Inv (layoutOf P) D s Hmax)
    (hF : FrameInv (layoutOf P) D s f fp next) (hok : OpOK (layoutOf P) D s.m fp o v)
    (hpool : ∀ off, o = .slot off → off < (layoutOf P).poolSize) (hR : rFP < R)
    (hR' : R < regEnd) :
    ∃ s', StepsWithin (compile P) s s' (2 * a) ∧
      s'.pc = pc + (fetchI (layoutOf P) R o).length ∧ Keeps D s.m s'.m ∧
      (∀ x, x ≠ rT → x ≠ R → s'.m x = s.m x) ∧ s'.m R = o.read s.m fp ∧
      ValRep (layoutOf P) D s'.m (s'.m R) v := by
  subst hpc
  have hfp := hF.fpReg
  obtain ⟨s', hs, hpc', hx, hRv, hcost, hin, hout⟩ := fetchI_spec (L := layoutOf P) (a := a) hc
    (fun off ho ↦ by
      have := hI.noReg _ (hok.1 off ho)
      rw [hfp]; intro h; rw [h] at this; exact absurd this (by native_decide))
    (one_le_of_limbs ha) (fun off ho ↦ hI.pool (hpool off ho))
    (fun off ho ↦ limbs_le_of ha (by rw [hfp]; exact hI.le_max (hok.1 off ho)))
  rw [hfp] at hRv
  have hk : Keeps D s.m s'.m := fun y hy ↦ hx y
    (by
      rintro rfl
      rcases hy with h | h | h | h | h <;> first | exact absurd h (by native_decide) |
        exact absurd (hI.noReg _ h) (by native_decide))
    (by
      rintro rfl
      rcases hy with h | h | h | h | h
      · rw [h] at hR; exact absurd hR (by native_decide)
      · rw [h] at hR; exact absurd hR (by native_decide)
      · rw [h] at hR; exact absurd hR (by native_decide)
      · rw [h] at hR; exact absurd hR (by native_decide)
      · exact absurd (hI.noReg _ h) (by omega))
  refine ⟨s', ⟨hs, hcost, hin, hout⟩, hpc', hk, hx, hRv, ?_⟩
  rw [hRv]; exact hok.2.mono hk.ext

/-- `putI`: the destination's cell `:= m[R]` (a slot not frozen, or `rRes`). -/
theorem put_word {R : ℕ} {dest : Dest} (hc : CodeAt (compile P) pc (putI (layoutOf P) dest R))
    (hpc : s.pc = pc) (ha : limbs Hmax ≤ a) (hI : Inv (layoutOf P) D s Hmax)
    (hF : FrameInv (layoutOf P) D s f fp next) (hdf : DestFree D fp next dest)
    (hnext : next ≤ (layoutOf P).frameSize f) (hR : R ≠ rT) :
    ∃ s', StepsWithin (compile P) s s' (2 * a) ∧ s'.pc = pc + 2 ∧ Keeps D s.m s'.m ∧
      s'.m (destCell fp dest) = s.m R ∧
      (∀ y, y ≠ rT → y ≠ destCell fp dest → s'.m y = s.m y) := by
  have hfp := hF.fpReg
  have hL := regEnd_le_heapBase (P := P)
  cases dest with
  | slot off =>
    have hoff : off < (layoutOf P).frameSize f := Nat.lt_of_lt_of_le hdf.1 hnext
    have hlt : fp + off < s.m rHP := by have := hF.inHeap.2; omega
    have hreg : regEnd ≤ fp + off := by have := hF.inHeap.1; omega
    obtain ⟨s', hs, hpc', hm⟩ := putI_slot_spec (a := a) hc hpc hR
      (hI.pool (Nat.lt_trans hoff (frameSize_lt_poolSize f)))
      (limbs_le_of ha (by rw [hfp]; have := hI.hp.2; omega))
    rw [hfp] at hm
    have hT : fp + off ≠ rT := fun h ↦ by rw [h] at hreg; exact absurd hreg (by native_decide)
    refine ⟨s', hs.mono (Nat.le_refl _), hpc', ?_, ?_, fun y h₁ h₂ ↦ ?_⟩
    · rw [hm]
      exact (Keeps.update_reg hI.noReg (x := rT) (by native_decide) (by native_decide)).trans
        (Keeps.update_unfrozen hreg hdf.2)
    · rw [hm]; exact Function.update_self ..
    · simp only [destCell] at h₂
      rw [hm, Function.update_of_ne h₂, Function.update_of_ne h₁]
  | res =>
    obtain ⟨s', hs, hpc', hm⟩ := putI_res_spec (L := layoutOf P) hc hpc hR
    refine ⟨s', hs.mono (by have := one_le_of_limbs ha; omega), hpc', ?_, ?_, fun y h₁ h₂ ↦ ?_⟩
    · rw [hm]
      exact (Keeps.update_reg hI.noReg (x := rT) (by native_decide) (by native_decide)).trans
        (Keeps.update_reg hI.noReg (x := rRes) (by native_decide) (by native_decide))
    · rw [hm]; exact Function.update_self ..
    · simp only [destCell] at h₂
      rw [hm, Function.update_of_ne h₂, Function.update_of_ne h₁]

end Snippets

/-! ## Prices -/

/-! ## Leaves -/

/-! ## Positions, literals, lists -/

/-! ## `let`, field -/

/-! ## Records at the heap pointer -/

theorem Operand.read_keeps {D : ℕ → Prop} {m m' : ℕ → ℕ} {fp : ℕ} {o : Operand}
    (hk : Keeps D m m') (ho : ∀ off, o = .slot off → D (fp + off)) :
    o.read m' fp = o.read m fp := by
  cases o with
  | slot off => exact hk _ (.inr (.inr (.inr (.inr (ho off rfl)))))
  | imm n => rfl

/-- `fwdArgs` at the heap pointer `h`: operand `i` into cell `h + j + i`. -/
theorem fwdArgs_spec_inv {P : MachineProgram} {a Hmax : ℕ} {D : ℕ → Prop} {f fp next : ℕ}
    (ha : limbs Hmax ≤ a) :
    ∀ (os : List Operand) (vs : List MachineValue) (j pc : ℕ) (s : State),
      CodeAt (compile P) pc (fwdArgs (layoutOf P) rHP j os) → s.pc = pc →
      Inv (layoutOf P) D s Hmax → FrameInv (layoutOf P) D s f fp next →
      EnvOK (layoutOf P) D s.m fp os vs → os.length = vs.length →
      (∀ off, Operand.slot off ∈ os → off < (layoutOf P).poolSize) →
      j + os.length < (layoutOf P).poolSize → s.m rHP + j + os.length ≤ Hmax →
      ∃ s', StepsWithin (compile P) s s' (4 * a * os.length) ∧
        s'.pc = pc + (fwdArgs (layoutOf P) rHP j os).length ∧ Keeps D s.m s'.m ∧
        (∀ y, y ≠ rT → y ≠ rV → (y < s.m rHP + j ∨ s.m rHP + j + os.length ≤ y) →
          s'.m y = s.m y) ∧
        (∀ (i : ℕ) o, os[i]? = some o → s'.m (s.m rHP + j + i) = o.read s.m fp)
  | [], _, j, pc, s, _, hpc, _, _, _, _, _, _, _ =>
    ⟨s, (StepsWithin.refl _ _).mono (Nat.zero_le _), by simp [fwdArgs, hpc], Keeps.rfl',
      fun _ _ _ _ ↦ rfl, fun _ _ h ↦ nomatch h⟩
  | o :: os, vs, j, pc, s, hc, hpc, hI, hF, hE, hlen, hsl, hj, hH => by
    obtain ⟨v, vs, rfl⟩ : ∃ v vs', vs = v :: vs' := by
      cases vs with
      | nil => simp at hlen
      | cons v vs' => exact ⟨v, vs', rfl⟩
    simp only [List.length_cons] at hlen hj hH
    unfold fwdArgs at hc
    obtain ⟨hc₁, hc₃⟩ := codeAt_append.1 hc
    obtain ⟨hc₁, hc₂⟩ := codeAt_append.1 hc₁
    obtain ⟨o', ho', hok⟩ := hE 0 v rfl
    cases ho'
    have hL := regEnd_le_heapBase (P := P)
    obtain ⟨s₁, h₁, hpc₁, hk₁, hx₁, hv₁, -⟩ := fetch_op (R := rV) hc₁ hpc ha hI hF hok
      (fun off ho ↦ hsl off (ho ▸ List.mem_cons_self)) (by native_decide) (by native_decide)
    have hh₁ : s₁.m rHP = s.m rHP := hk₁.hp
    obtain ⟨s₂, h₂, hpc₂, hm₂⟩ := fwdI_spec (a := a) hc₂ hpc₁ (by native_decide)
      (by rw [(hI.keeps hk₁).pool (by omega)])
      (limbs_le_of ha (by rw [hh₁]; omega))
    rw [hh₁] at hm₂
    have hreg : regEnd ≤ s.m rHP + j := by have := hI.hp.1; omega
    have hk₂ : Keeps D s₁.m s₂.m := by
      rw [hm₂]
      exact (Keeps.update_reg hI.noReg (x := rT) (by native_decide) (by native_decide)).trans
        (Keeps.update_unfrozen hreg fun hD ↦ hI.fresh _ (Nat.le_add_right _ _) hD)
    have hk := hk₁.trans hk₂
    obtain ⟨s₃, h₃, hpc₃, hk₃, hx₃, hv₃⟩ := fwdArgs_spec_inv ha os vs (j + 1) _ s₂ hc₃
      (by rw [hpc₂, List.length_append, fwdI_length, Nat.add_assoc])
      (hI.keeps hk) (hF.keeps hk)
      (fun i u hu ↦ (hE (i + 1) u hu).imp fun _ h ↦ ⟨h.1, h.2.mono hk.ext⟩)
      (by omega) (fun off ho ↦ hsl off (List.mem_cons_of_mem _ ho)) (by omega)
      (by rw [hk.hp]; omega)
    rw [hk.hp] at hx₃ hv₃
    simp only [List.length_cons]
    have hT : rT < regEnd := by native_decide
    have hV : rV < regEnd := by native_decide
    have hrd₂ : s₂.m (s.m rHP + j) = o.read s.m fp := by
      rw [hm₂, Function.update_self, hv₁]
    refine ⟨s₃, (h₁.trans (h₂.trans h₃)).mono (by rw [Nat.mul_succ]; omega),
      by rw [hpc₃]; simp only [fwdArgs, List.length_append, fwdI_length]; omega,
      hk.trans hk₃, fun y h₁ h₂ h₃ ↦ ?_, fun i u hu ↦ ?_⟩
    · rw [hx₃ y h₁ h₂ (by omega), hm₂, Function.update_of_ne (by omega),
        Function.update_of_ne h₁, hx₁ y h₁ h₂]
    · cases i with
      | zero =>
        cases hu
        rw [Nat.add_zero, hx₃ _ (by omega) (by omega) (by omega), hrd₂]
      | succ i =>
        simp only [List.getElem?_cons_succ] at hu
        rw [show s.m rHP + j + (i + 1) = s.m rHP + (j + 1) + i by omega, hv₃ i u hu]
        have hi : i < vs.length := by have := (List.getElem?_eq_some_iff.1 hu).1; omega
        obtain ⟨u', hu', hok'⟩ := hE (i + 1) vs[i] (by simp [hi])
        simp only [List.getElem?_cons_succ, hu, Option.some.injEq] at hu'
        subst hu'
        exact Operand.read_keeps hk hok'.1

/-- The destination's cell is below the heap pointer, neither `rHP` nor `rT`. -/
theorem destCell_lt {L : Layout} {D : ℕ → Prop} {s : State} {Hmax f fp next : ℕ} {dest : Dest}
    (hL : regEnd ≤ L.heapBase) (hI : Inv L D s Hmax) (hF : FrameInv L D s f fp next)
    (hdf : DestFree D fp next dest) (hnext : next ≤ L.frameSize f) :
    destCell fp dest < s.m rHP ∧ destCell fp dest ≠ rHP ∧ destCell fp dest ≠ rT := by
  have := hI.hp.1
  cases dest with
  | slot off =>
    have := hF.inHeap; have := hdf.1
    have h₁ : regEnd ≤ fp + off := by omega
    refine ⟨by simp only [destCell]; omega, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      simp only [destCell] at h <;>
      rw [h] at h₁ <;> exact absurd h₁ (by native_decide)
  | res =>
    have h₁ : rRes < regEnd := by native_decide
    exact ⟨by simp only [destCell]; omega, by simp [destCell, rRes, rHP],
      by simp [destCell, rRes, rT]⟩

/-- The rest of a record at the heap pointer `h` (its first `j₀` cells written): the operands
into the cells from `h + j₀`, `h` into the destination, the heap pointer past the record, whose
cells and the destination's are then frozen. -/
theorem alloc_tail {P : MachineProgram} {a Hmax : ℕ} {s : State} {D : ℕ → Prop}
    {f fp next pc j₀ : ℕ} {os : List Operand} {vs : List MachineValue} {dest : Dest}
    (ha : limbs Hmax ≤ a)
    (hc : CodeAt (compile P) pc (fwdArgs (layoutOf P) rHP j₀ os ++ (putI (layoutOf P) dest rHP ++
      [.op .add rHP rHP ((layoutOf P).poolBase + (os.length + j₀))])))
    (hpc : s.pc = pc) (hI : Inv (layoutOf P) D s Hmax) (hF : FrameInv (layoutOf P) D s f fp next)
    (hE : EnvOK (layoutOf P) D s.m fp os vs) (hlen : os.length = vs.length)
    (hsl : ∀ off, Operand.slot off ∈ os → off < next) (hdf : DestFree D fp next dest)
    (hnext : next ≤ (layoutOf P).frameSize f) (hj : j₀ + os.length < (layoutOf P).poolSize)
    (hH : s.m rHP + j₀ + os.length ≤ Hmax) :
    ∃ s' D', StepsWithin (compile P) s s' (reserve a * os.length + 3 * a) ∧
      s'.pc = pc + (fwdArgs (layoutOf P) rHP j₀ os).length + 3 ∧ Inv (layoutOf P) D' s' Hmax ∧
      FrameInv (layoutOf P) D' s' f fp next ∧ Extends D D' s.m s'.m ∧
      (∀ lo hi h₀, h₀ ≤ s.m rHP → Footprint D D' fp lo hi dest h₀) ∧
      s'.m rHP = s.m rHP + j₀ + os.length ∧
      (∀ x, s.m rHP ≤ x → x < s.m rHP + j₀ + os.length → D' x) ∧
      (∀ x, s.m rHP ≤ x → x < s.m rHP + j₀ → s'.m x = s.m x) ∧
      FieldsRep (layoutOf P) D' s'.m (s.m rHP + j₀) vs ∧
      (∀ w, ValRep (layoutOf P) D' s'.m (s.m rHP) w →
        DestHolds (layoutOf P) D' s'.m fp dest w) ∧ ∀ x, Hmax < x → s'.m x = s.m x := by
  have hL := regEnd_le_heapBase (P := P)
  have hT : rT < regEnd := by native_decide
  have hV : rV < regEnd := by native_decide
  have hHP : rHP < regEnd := by native_decide
  have hfr := hF.inHeap.2
  have hhb := hI.hp.1
  obtain ⟨hc₁, hc₂₃⟩ := codeAt_append.1 hc
  obtain ⟨hc₂, hc₃⟩ := codeAt_append.1 hc₂₃
  obtain ⟨s₁, h₁, hpc₁, hk₁, hx₁, hv₁⟩ := fwdArgs_spec_inv ha os vs j₀ pc s hc₁ hpc hI hF hE hlen
    (fun off ho ↦ Nat.lt_trans (Nat.lt_of_lt_of_le (hsl off ho) hnext) (frameSize_lt_poolSize f))
    hj hH
  obtain ⟨s₂, h₂, hpc₂, hk₂, hw₂, hx₂⟩ :=
    put_word hc₂ hpc₁ ha (hI.keeps hk₁) (hF.keeps hk₁) hdf hnext (R := rHP) (by native_decide)
  have hk := hk₁.trans hk₂
  have hh₂ : s₂.m rHP = s.m rHP := hk.hp
  obtain ⟨hdl, hdh, hdt⟩ := destCell_lt hL hI hF hdf hnext
  obtain ⟨s₃, h₃, hpc₃, hm₃⟩ := op_spec hc₃ (by rw [hpc₂, putI_length])
  have hpool : s₂.m ((layoutOf P).poolBase + (os.length + j₀)) = os.length + j₀ :=
    (hI.keeps hk).pool (by omega)
  rw [hpool, hh₂] at hm₃ h₃
  simp only [Op.eval] at hm₃
  have hcost₃ : Op.price .add (s.m rHP) (os.length + j₀) ≤ a := by
    simp only [Op.price, Op.eval]
    exact Nat.max_le.2 ⟨limbs_le_of ha (by omega), Nat.max_le.2 ⟨limbs_le_of ha (by omega),
      limbs_le_of ha (by omega)⟩⟩
  -- the record's cells, then the destination's
  let D₁ : ℕ → Prop := fun y ↦ D y ∨ (s.m rHP ≤ y ∧ y < s.m rHP + j₀ + os.length)
  have hI₃ : Inv (layoutOf P) D s₃ Hmax :=
    (hI.keeps hk).bump hm₃ (by rw [hh₂]; omega) (by omega)
  have hhp₃ : s₃.m rHP = s.m rHP + j₀ + os.length := by
    rw [hm₃, Function.update_self]; omega
  have hI₁ : Inv (layoutOf P) D₁ s₃ Hmax :=
    hI₃.extend (fun _ ↦ Or.inl) fun y hy ↦ hy.imp_right fun h ↦ ⟨by omega, by omega⟩
  have hfp₃ : s₃.m rFP = s₂.m rFP := by rw [hm₃, Function.update_of_ne (by native_decide)]
  have hF₃ : FrameInv (layoutOf P) D s₃ f fp next :=
    (hF.keeps hk).congr hfp₃ (by rw [hhp₃, hh₂]; omega)
  have hF₁ : FrameInv (layoutOf P) D₁ s₃ f fp next :=
    hF₃.extend fun y hy ↦ hy.imp_right fun h ↦ .inr (by omega)
  have hdf₁ : DestFree D₁ fp next dest := by
    cases dest with
    | res => trivial
    | slot off =>
      refine ⟨hdf.1, fun h ↦ h.elim hdf.2 fun h ↦ ?_⟩
      have := hdf.1; omega
  obtain ⟨hI', hF', hE', hfp', hd'⟩ := freeze_dest hL hI₁ hF₁ hdf₁ hnext
  have hext : Extends D (freezeDest D₁ fp dest) s.m s₃.m :=
    (hk.ext.trans (by rw [hm₃]; exact Extends.update_reg hHP (hI.keeps hk).noReg)).trans
      (Extends.of_imp fun y hy ↦ .inl (.inl hy))
  have hmem : ∀ x, s.m rHP ≤ x → x ≠ destCell fp dest → s₃.m x = s₁.m x := fun x hx hd ↦ by
    rw [hm₃, Function.update_of_ne (by omega), hx₂ x (by omega) hd]
  refine ⟨s₃, freezeDest D₁ fp dest, (h₁.trans (h₂.trans h₃)).mono (by
      simp only [reserve]; omega), by simp only [hpc₃, putI_length], hI', hF', hext,
    fun lo hi h₀ hh₀ x hx hx' ↦ ?_, hhp₃, fun x h₁ h₂ ↦ .inl (.inr ⟨h₁, h₂⟩),
    fun x h₁ h₂ ↦ by rw [hmem x h₁ (by omega), hx₁ x (by omega) (by omega) (.inl h₂)],
    fieldsRep_iff.2 fun i w hw ↦ ?_, fun w hw ↦ destHolds_of ?_ hd', fun x hx ↦ ?_⟩
  · rcases hx with (hx | ⟨hx₁, -⟩) | hx
    · exact absurd hx hx'
    · exact .inr (.inr (by omega))
    · exact .inr (.inl hx)
  · obtain ⟨o, ho, hok⟩ := hE i w hw
    have hi : i < os.length := (List.getElem?_eq_some_iff.1 ho).1
    refine ⟨.inl (.inr ⟨by omega, by omega⟩), ?_⟩
    rw [hmem _ (by omega) (by omega), hv₁ i o ho]
    exact hok.2.mono hext
  · have e : s₃.m (destCell fp dest) = s.m rHP := by
      rw [hm₃, Function.update_of_ne hdh, hw₂, hk₁.hp]
    rw [e]; exact hw
  · have := hI.hp.2
    rw [hmem x (by omega) (by omega), hx₁ x (by omega) (by omega) (.inr (by omega))]

/-! ## Constructors, closures -/

/-! ## `case` -/

theorem price_add_one {x y : ℕ} (h : x + y < 2 ^ 64) : Op.price .add x y = 1 := by
  simp only [Op.price, Op.eval]
  rw [limbs_eq_one h, limbs_eq_one (by omega : x < 2 ^ 64), limbs_eq_one (by omega : y < 2 ^ 64)]
  rfl

/-- A `case`'s dispatch at `pcD` on the tag `k` in `rG`: to alternative `k`'s start, only `rT`
written. -/
theorem dispatch_spec {P : MachineProgram} (hP : RamSupported P = true) {s : State}
    {pcD k ℓ : ℕ} {starts : List ℕ} (hc : CodeAt (compile P) pcD (dispatchI pcD starts))
    (hpc : s.pc = pcD) (hone : s.m rOne = 1) (hG : s.m rG = k) (hk : starts[k]? = some ℓ)
    (h0 : starts[0]? = some (pcD + dispatchLen starts.length)) :
    ∃ s', StepsWithin (compile P) s s' 6 ∧ s'.pc = ℓ ∧ ∀ x, x ≠ rT → s'.m x = s.m x := by
  match starts, hc, hk, h0 with
  | [l0], _, hk, h0 =>
    obtain rfl : k = 0 := by
      have := (List.getElem?_eq_some_iff.1 hk).1; simp only [List.length_singleton] at this
      omega
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk h0
    exact ⟨s, (StepsWithin.refl _ _).mono (Nat.zero_le _), by
      rw [hpc, ← hk, h0]; rfl, fun _ _ ↦ rfl⟩
  | [l0, l1], hc, hk, h0 =>
    rw [dispatchI_pair] at hc
    have hkl := (List.getElem?_eq_some_iff.1 hk).1
    simp only [List.length_cons, List.length_nil] at hkl
    obtain ⟨s', h', hpc', hm'⟩ := jnzI_spec hc hpc (by native_decide)
    refine ⟨s', h'.mono (by omega), ?_, fun x hx ↦ by rw [hm', Function.update_of_ne hx]⟩
    rw [hpc', hG]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hk h0
      split
      · next h => exact absurd rfl h
      · rw [← hk, h0]; rfl
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hk
      split
      · exact hk
      · next h => exact absurd (by native_decide) h
  | l0 :: l1 :: l2 :: ls, hc, hk, _ =>
    obtain ⟨hcD, hcJ⟩ := codeAt_dispatch hc (by simp) hk
    have hlt : pcD + 4 + 2 * k < 2 ^ 64 := by
      have h₁ := hcJ 0 (by simp)
      have h₂ := (List.getElem?_eq_some_iff.1 h₁).1
      rw [compile_length] at h₂
      have := compileLength_lt hP
      omega
    have hT : rT ≠ rG := by native_decide
    obtain ⟨s₁, h₁, hpc₁, hm₁⟩ := const_spec hcD.head hpc
    obtain ⟨s₂, h₂, hpc₂, hm₂⟩ := op_spec hcD.tail.head hpc₁
    obtain ⟨s₃, h₃, hpc₃, hm₃⟩ := op_spec hcD.tail.tail.head hpc₂
    obtain ⟨s₄, h₄, hpc₄, hm₄⟩ := jumpIf_spec hcD.tail.tail.tail hpc₃
    have hG₁ : s₁.m rG = k := by rw [hm₁, Function.update_of_ne hT.symm, hG]
    have hT₁ : s₁.m rT = pcD + 4 := by rw [hm₁, Function.update_self]
    have hG₂ : s₂.m rG = k := by rw [hm₂, Function.update_of_ne hT.symm, hG₁]
    have hT₂ : s₂.m rT = pcD + 4 + k := by rw [hm₂, Function.update_self, hT₁, hG₁]; rfl
    have hT₃ : s₃.m rT = pcD + 4 + 2 * k := by
      rw [hm₃, Function.update_self, hT₂, hG₂]; simp only [Op.eval]; omega
    have hone₃ : s₃.m rOne = 1 := by
      rw [hm₃, Function.update_of_ne (by native_decide), hm₂, Function.update_of_ne (by native_decide), hm₁,
        Function.update_of_ne (by native_decide), hone]
    rw [hT₁, hG₁] at h₂
    rw [hT₂, hG₂] at h₃
    rw [price_add_one (by omega)] at h₂ h₃
    obtain ⟨s₅, h₅, hpc₅, hm₅⟩ := jmpI_spec hcJ (by
      rw [hpc₄, hone₃, hT₃]; rfl) (by rw [hm₄, hone₃])
    refine ⟨s₅, (h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))).mono (by omega), hpc₅,
      fun x hx ↦ ?_⟩
    rw [hm₅, Function.update_of_ne hx, hm₄, hm₃, Function.update_of_ne hx, hm₂,
      Function.update_of_ne hx, hm₁, Function.update_of_ne hx]

/-- A `case` alternative's first `n` fields, from the record at `m[rP] = p`, into the slots from
`sl`. -/
theorem fields_spec {P : MachineProgram} {a Hmax : ℕ} {f fp sl p : ℕ} {fs : List MachineValue}
    (ha : limbs Hmax ≤ a) :
    ∀ (n pc : ℕ) (s : State) (D : ℕ → Prop),
      CodeAt (compile P) pc (fieldsI (layoutOf P) sl n) → s.pc = pc →
      Inv (layoutOf P) D s Hmax → FrameInv (layoutOf P) D s f fp sl → s.m rP = p →
      FieldsRep (layoutOf P) D s.m (p + 1) fs → n ≤ fs.length →
      sl + n ≤ (layoutOf P).frameSize f → n < (layoutOf P).poolSize →
      ∃ s' D', StepsWithin (compile P) s s' (reserve a * n) ∧ s'.pc = pc + 4 * n ∧
        Inv (layoutOf P) D' s' Hmax ∧ FrameInv (layoutOf P) D' s' f fp (sl + n) ∧
        Extends D D' s.m s'.m ∧ s'.m rP = p ∧ s'.m rHP = s.m rHP ∧
        (∀ x, D' x → ¬ D x → fp + sl ≤ x ∧ x < fp + sl + n) ∧
        (∀ (j : ℕ) v, j < n → fs[j]? = some v →
          D' (fp + (sl + j)) ∧ ValRep (layoutOf P) D' s'.m (s'.m (fp + (sl + j))) v) ∧
        ∀ x, Hmax < x → s'.m x = s.m x
  | 0, pc, s, D, _, hpc, hI, hF, hp, _, _, _, _ =>
    ⟨s, D, (StepsWithin.refl _ _).mono (Nat.zero_le _), by rw [hpc]; rfl, hI, hF,
      Extends.refl _ _, hp, rfl, fun _ h h' ↦ absurd h h', fun _ _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ _ ↦ rfl⟩
  | n + 1, pc, s, D, hc, hpc, hI, hF, hp, hfs, hn, hsl, hpool => by
    obtain ⟨hc₁, hc₂⟩ := codeAt_append.1 hc
    obtain ⟨s₁, D₁, h₁, hpc₁, hI₁, hF₁, hE₁, hp₁, hhp₁, hnew₁, hv₁, hhi₁⟩ :=
      fields_spec ha n pc s D hc₁ hpc hI hF hp hfs (by omega) (by omega) (by omega)
    rw [fieldsI_length] at hc₂
    obtain ⟨hc₃, hcp⟩ := codeAt_append.1 hc₂
    obtain ⟨hca, hcl⟩ := codeAt_append.1 hc₃
    have hL := regEnd_le_heapBase (P := P)
    obtain ⟨v, hv⟩ : ∃ v, fs[n]? = some v := ⟨fs[n], List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨hpn, hvn⟩ := (hfs.mono hE₁).get hv
    rw [← hp₁] at hpn hvn
    obtain ⟨s₂, h₂, hpc₂, hm₂⟩ := addrI_spec (a := a) hca hpc₁ (hI₁.pool (by omega))
      (limbs_le_of ha (by have := hI₁.le_max hpn; omega))
    have hT : s₁.m rP + (1 + n) ≠ rT := fun h ↦ by
      have := hI₁.noReg _ hpn; rw [show s₁.m rP + 1 + n = s₁.m rP + (1 + n) by omega, h] at this
      exact absurd this (by native_decide)
    obtain ⟨s₃, h₃, hpc₃, hm₃⟩ := load_spec hcl (by rw [hpc₂, addrI_length])
    have hk₂ : Keeps D₁ s₁.m s₂.m := by
      rw [hm₂]; exact Keeps.update_reg hI₁.noReg (by native_decide) (by native_decide)
    have hk₃ : Keeps D₁ s₂.m s₃.m := by
      rw [hm₃]; exact Keeps.update_reg hI₁.noReg (by native_decide) (by native_decide)
    have hk := hk₂.trans hk₃
    have hv₃ : s₃.m rV = s₁.m (s₁.m rP + 1 + n) := by
      rw [hm₃, Function.update_self, hm₂, Function.update_self, Function.update_of_ne hT,
        Nat.add_assoc]
    have hlim : limbs (s₂.m rT) ≤ a := by
      rw [hm₂, Function.update_self]; exact limbs_le_of ha (by have := hI₁.le_max hpn; omega)
    have hF₁' := (hF₁.keeps hk).mono_next (Nat.le_succ (sl + n))
    have hdf : DestFree D₁ fp (sl + n + 1) (.slot (sl + n)) :=
      ⟨Nat.lt_succ_self _, hF₁.unwritten _ (Nat.le_refl _) (by omega)⟩
    obtain ⟨s₄, h₄, hpc₄, hk₄, hw₄, hx₄⟩ := put_word hcp
      (by rw [hpc₃, List.length_append, addrI_length]; rfl) ha (hI₁.keeps hk) hF₁' hdf
      (by omega) (by native_decide)
    obtain ⟨hI', hF', hE', -, hd'⟩ := freeze_dest hL ((hI₁.keeps hk).keeps hk₄)
      (hF₁'.keeps hk₄) hdf (by omega)
    have hk' := hk.trans hk₄
    have hc₂' := h₂.cost_le
    have hc₃' := h₃.cost_le
    have hc₄' := h₄.cost_le
    have hrP : s₄.m rP = p := by
      have hreg : regEnd ≤ fp + (sl + n) := by have := hF₁.inHeap.1; omega
      rw [hx₄ _ (by native_decide) (fun h ↦ by
        simp only [destCell] at h; rw [← h] at hreg; exact absurd hreg (by native_decide)), hm₃,
        Function.update_of_ne (by native_decide), hm₂, Function.update_of_ne (by native_decide), hp₁]
    have e : Extends D₁ (freezeDest D₁ fp (.slot (sl + n))) s₁.m s₄.m := hk'.ext.trans hE'
    refine ⟨s₄, freezeDest D₁ fp (.slot (sl + n)), (h₁.trans (h₂.trans (h₃.trans h₄))).mono ?_,
      ?_, hI', by rw [← Nat.add_assoc]; exact hF', hE₁.trans e, hrP,
      by rw [hk'.hp, hhp₁], fun x hx hx' ↦ ?_, fun j w hj hw ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [reserve] at *; rw [Nat.mul_succ]; omega
    · rw [hpc₄]; simp only [List.length_append, addrI_length, List.length_singleton]; omega
    · rcases hx with hx | ⟨o, ho, rfl⟩
      · have := hnew₁ x hx hx'; omega
      · cases ho; omega
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · obtain ⟨hD, hV⟩ := hv₁ j w hj hw
        exact ⟨(e _ hD).1, by rw [(e _ hD).2]; exact hV.mono e⟩
      · rw [hv] at hw; cases hw
        refine ⟨hd' _ rfl, ?_⟩
        have hw₄' : s₄.m (fp + (sl + j)) = s₃.m rV := hw₄
        rw [hw₄', hv₃]; exact hvn.mono e
    · have := hI₁.hp; have := hF₁.inHeap.2
      have : rT < regEnd := by native_decide
      have : rV < regEnd := by native_decide
      rw [hx₄ x (by omega) (by simp only [destCell]; omega), hm₃, Function.update_of_ne (by omega),
        hm₂, Function.update_of_ne (by omega), hhi₁ x hx]

end

end LeanVM.Ram
