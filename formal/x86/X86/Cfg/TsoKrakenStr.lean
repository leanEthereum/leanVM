module

public import X86.Cfg.TsoKrakenWr
import all Kraken.Mem

/-!
# A string instruction that does not fault stores to every byte of its range

At a 64-bit address size, `movs` and `stos` (with or without `rep`) store element by element from RDI, up or down by
DF, and each store that does not fault found its bytes mapped; the elements cover `stringRange` (`wr_movs`,
`wr_stos`). At a 32-bit address size the pointer wraps at `2^32`, which `stringRange` does not model, so these hold
for the 64-bit address size only.
-/

namespace X86.Conc

open Std

@[expose] public section

theorem div_facts {d w : Nat} (hw : 0 < w) : (d / w) * w ≤ d ∧ d - (d / w) * w < w := by
  refine ⟨Nat.div_mul_le_self d w, ?_⟩
  have := Nat.mod_lt d hw
  have := Nat.div_add_mod d w
  rw [Nat.mul_comm] at this
  omega

/-- An upward range of `c` elements of `w` bytes is covered by its elements. -/
theorem range_up {ptr q : BitVec 64} {c w : Nat} (hw : 0 < w) (h : InRange ptr (c * w) q) :
    ∃ j < c, InRange (ptr + BitVec.ofInt 64 ((j : Int) * (w : Int))) w q := by
  unfold InRange at h ⊢
  generalize hd : (q - ptr).toNat = d at h
  refine ⟨d / w, (Nat.div_lt_iff_lt_mul hw).mpr h, ?_⟩
  obtain ⟨hM, hm⟩ := div_facts (d := d) hw
  rw [← Int.natCast_mul, BitVec.ofInt_natCast]
  generalize hMv : d / w * w = M at hM hm
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at hd ⊢
  omega

/-- A downward range of `c` elements of `w` bytes ending at `ptr + w` is covered by its elements. -/
theorem range_down {ptr q : BitVec 64} {c w : Nat} (hw : 0 < w)
    (h : InRange (ptr - BitVec.ofNat 64 ((c - 1) * w)) (c * w) q) :
    ∃ j < c, InRange (ptr + BitVec.ofInt 64 ((j : Int) * -(w : Int))) w q := by
  obtain ⟨k, hk, hq⟩ := range_up hw h
  refine ⟨c - 1 - k, by omega, ?_⟩
  have e2 : (c - 1) * w = (c - 1 - k) * w + k * w := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have e : ptr + BitVec.ofInt 64 (((c - 1 - k : Nat) : Int) * -(w : Int)) =
      ptr - BitVec.ofNat 64 ((c - 1) * w) + BitVec.ofInt 64 ((k : Int) * (w : Int)) := by
    rw [Int.mul_neg, ← Int.natCast_mul, ← Int.natCast_mul, BitVec.ofInt_neg, BitVec.ofInt_natCast,
      BitVec.ofInt_natCast, e2, BitVec.ofNat_add]
    generalize BitVec.ofNat 64 ((c - 1 - k) * w) = X
    generalize BitVec.ofNat 64 (k * w) = Y
    apply BitVec.eq_of_toNat_eq
    have := X.isLt
    have := Y.isLt
    have := ptr.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_neg]
    omega
  rw [e]
  exact hq

section
variable {K : DataMem}

theorem wr_mono {R R' : BitVec 64 → Prop} {e : Effects} (h : Wr K R' e) (hR : ∀ q, R q → R' q) : Wr K R e :=
  fun hT q hq ↦ h hT q (hR q hq)

theorem mem_storeInt_iff {d : DataMem} {a : BitVec 64} {n : Nat} {i : Int} (v : Int)
    (hl : Mem.loadInt d a n = some i) (q : BitVec 64) : q ∈ Mem.storeInt d a n v ↔ q ∈ d := by
  unfold Mem.storeInt Mem.storeBytes
  rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
  refine ⟨fun h ↦ h.elim id fun h ↦ ?_, Or.inl⟩
  have := isSome_of_mem_store hl h
  rwa [ExtHashMap.get?_eq_getElem?, ← ExtHashMap.mem_iff_isSome_getElem?] at this

/-- A store that does not fault covers its bytes, and its continuation the rest. -/
theorem wr_store_cont {R R' : BitVec 64 → Prop} {s : MachineData} (hK : ∀ q, q ∈ s.dmem ↔ q ∈ K) {a : BitVec 64}
    {w : Width} {v : w.type} {k : MachineData → Effects} (hR : ∀ q, R q → InRange a w.bytes q ∨ R' q)
    (hk : (∀ q, q ∈ Mem.storeInt s.dmem a w.bytes v.toInt ↔ q ∈ K) →
      Wr K R' (k { s with dmem := Mem.storeInt s.dmem a w.bytes v.toInt })) :
    Wr K R (s.store a v k) := by
  intro hT q hq
  unfold MachineData.store at hT
  rw [Effects.All_require_write_access] at hT
  revert hT
  cases h : Mem.loadInt s.dmem a w.bytes with
  | none => exact fun hT ↦ hT.elim
  | some i =>
    intro hT
    rcases hR q hq with hq | hq
    · exact (hK q).mp (mem_of_loadInt h hq)
    · exact hk (fun q ↦ (mem_storeInt_iff _ h q).trans (hK q)) hT q hq

/-- RDI. -/
def rdiOf (s : MachineData) : BitVec 64 := s.regs.rdi.toBitVec

theorem stringPtr_rdi (s : MachineData) : @MachineData.stringPtr ⟨.W64⟩ s .rdi = rdiOf s := by
  simp [MachineData.stringPtr, Reg64s.get, Reg64s.get64, BitVec.take, BitVec.drop, Reg.base, Reg.offset, rdiOf]

theorem rdiOf_stepString (s : MachineData) (d : Int) :
    rdiOf (@MachineData.stepString ⟨.W64⟩ s .rdi d) = rdiOf s + BitVec.ofInt 64 d := by
  simp [MachineData.stepString, Reg64s.get, Reg64s.set, Reg64s.get64, Reg64s.set64, BitVec.take, BitVec.drop,
    Reg.base, Reg.offset, rdiOf]

theorem dmem_stepString (s : MachineData) (r : Reg64) (d : Int) :
    (@MachineData.stepString ⟨.W64⟩ s r d).dmem = s.dmem := rfl

theorem rdiOf_stepString_rcx (s : MachineData) (d : Int) :
    rdiOf (@MachineData.stepString ⟨.W64⟩ s .rcx d) = rdiOf s := rfl

/-- **A string loop covers its elements**, each step storing at RDI and moving it by `δ`. -/
theorem wr_repeat {w : Width} {δ : Int} {step : MachineData → (MachineData → Effects) → Effects}
    (hstep : ∀ s k (R' : BitVec 64 → Prop), (∀ q, q ∈ s.dmem ↔ q ∈ K) →
      (∀ t, (∀ q, q ∈ t.dmem ↔ q ∈ K) → rdiOf t = rdiOf s + BitVec.ofInt 64 δ → Wr K R' (k t)) →
      Wr K (fun q ↦ InRange (rdiOf s) w.bytes q ∨ R' q) (step s k)) (c : Nat) :
    ∀ s (next : MachineData → Effects), (∀ q, q ∈ s.dmem ↔ q ∈ K) →
      Wr K (fun q ↦ ∃ j < c, InRange (rdiOf s + BitVec.ofInt 64 ((j : Int) * δ)) w.bytes q)
        (@MachineData.repeatString ⟨.W64⟩ step c s next) := by
  induction c with
  | zero => exact fun _ _ _ _ _ ⟨_, hj, _⟩ ↦ absurd hj (Nat.not_lt_zero _)
  | succ c ih =>
    intro s next hK
    refine wr_mono (hstep s _ (fun q ↦ ∃ j < c,
      InRange (rdiOf s + BitVec.ofInt 64 δ + BitVec.ofInt 64 ((j : Int) * δ)) w.bytes q) hK fun t ht hp ↦ ?_) ?_
    · have := ih (@MachineData.stepString ⟨.W64⟩ t .rcx (-1)) next (by rw [dmem_stepString]; exact ht)
      rw [rdiOf_stepString_rcx, hp] at this
      exact this
    · rintro q ⟨j, hj, hq⟩
      cases j with
      | zero =>
        left
        simpa using hq
      | succ j =>
        right
        refine ⟨j, by omega, ?_⟩
        have e : ((j + 1 : Nat) : Int) * δ = δ + (j : Int) * δ := by
          rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul, Int.add_comm]
        rwa [e, BitVec.ofInt_add, ← BitVec.add_assoc] at hq

end

/-- `stringRange`'s pointer at a 64-bit address size is RDI. -/
theorem stringRange_ptr (regs : Reg64s) :
    (regs.get (.low .rdi .W64)).zeroExtend 64 = regs.rdi.toBitVec := by
  simp [Reg64s.get, Reg64s.get64, BitVec.take, BitVec.drop, Reg.base, Reg.offset]

/-- The elements of a string instruction cover its range. -/
theorem stringRange_cover {regs : Reg64s} {w : Width} {df rep : Bool} {c : Nat}
    (hc : c = if rep then (regs.get (.low .rcx .W64)).toNat else 1) {q : BitVec 64}
    (h : InRange (stringRange .W64 w regs df rep).1 (stringRange .W64 w regs df rep).2 q) :
    ∃ j < c, InRange (regs.rdi.toBitVec + BitVec.ofInt 64 ((j : Int) *
      (if df = true then -(w.bytes : Int) else (w.bytes : Int)))) w.bytes q := by
  have hw : 0 < w.bytes := by cases w <;> decide
  unfold stringRange at h
  simp only [stringRange_ptr, ← hc] at h
  cases df
  · simpa using range_up hw (by simpa using h)
  · simpa using range_down hw (by simpa using h)

/-- **`movs` at a 64-bit address size stores to every byte of its range**, if it does not fault. -/
theorem wr_movs [Labels] {w : Width} (rep : Bool) (p : Std.Rco Int64) (m : MachineData)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    Wr m.dmem (InRange (stringRange .W64 w m.regs m.df rep).1 (stringRange .W64 w m.regs m.df rep).2)
      (@Operation.interp _ ⟨.W64⟩ w (.movs rep) p m next jmp) := by
  cases rep
  · simp only [Operation.interp, Bool.false_eq_true, ↓reduceIte]
    refine wr_mono (R' := fun q ↦ InRange (rdiOf m) w.bytes q ∨ False)
      (wr_load fun _ ↦ wr_store_cont (R' := fun _ ↦ False) (fun _ ↦ Iff.rfl) ?_ fun _ _ q h ↦ h.elim) fun q h ↦ ?_
    · intro q h
      rw [stringPtr_rdi]
      exact h
    · obtain ⟨j, hj, hq⟩ := stringRange_cover (c := 1) (by simp) h
      obtain rfl : j = 0 := by omega
      exact .inl (show InRange m.regs.rdi.toBitVec w.bytes q by simpa using hq)
  · simp only [Operation.interp, ↓reduceIte]
    unfold MachineData.repString
    simp only [show (Width.W64 == Width.W32) = false from rfl, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    refine wr_mono (wr_repeat (w := w) (δ := if m.df = true then -(w.bytes : Int) else (w.bytes : Int))
      (fun s k R' hK hk ↦ ?_) _ m next fun _ ↦ Iff.rfl) ?_
    · exact wr_load fun _ ↦ wr_store_cont hK (fun q h ↦ by rwa [stringPtr_rdi])
        fun hK' ↦ hk _ hK' (by rw [rdiOf_stepString]; rfl)
    · exact fun q h ↦ stringRange_cover (by simp) h

/-- **`stos` at a 64-bit address size stores to every byte of its range**, if it does not fault. -/
theorem wr_stos [Labels] {w : Width} (rep : Bool) (p : Std.Rco Int64) (m : MachineData)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    Wr m.dmem (InRange (stringRange .W64 w m.regs m.df rep).1 (stringRange .W64 w m.regs m.df rep).2)
      (@Operation.interp _ ⟨.W64⟩ w (.stos rep) p m next jmp) := by
  cases rep
  · simp only [Operation.interp, Bool.false_eq_true, ↓reduceIte]
    refine wr_mono (R' := fun q ↦ InRange (rdiOf m) w.bytes q ∨ False)
      (wr_store_cont (R' := fun _ ↦ False) (fun _ ↦ Iff.rfl) ?_ fun _ _ q h ↦ h.elim) fun q h ↦ ?_
    · intro q h
      rw [stringPtr_rdi]
      exact h
    · obtain ⟨j, hj, hq⟩ := stringRange_cover (c := 1) (by simp) h
      obtain rfl : j = 0 := by omega
      exact .inl (show InRange m.regs.rdi.toBitVec w.bytes q by simpa using hq)
  · simp only [Operation.interp, ↓reduceIte]
    unfold MachineData.repString
    simp only [show (Width.W64 == Width.W32) = false from rfl, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    refine wr_mono (wr_repeat (w := w) (δ := if m.df = true then -(w.bytes : Int) else (w.bytes : Int))
      (fun s k R' hK hk ↦ ?_) _ m next fun _ ↦ Iff.rfl) ?_
    · exact wr_store_cont hK (fun q h ↦ by rwa [stringPtr_rdi]) fun hK' ↦ hk _ hK' (by rw [rdiOf_stepString]; rfl)
    · exact fun q h ↦ stringRange_cover (by simp) h

end

end X86.Conc
