module

public import Elf.X64.Sym.Run

/-!
# Frames, words and ranges for the cut framework

What `Sym.Cfg` (`Elf.X64.Sym.Cfg.Cut`, `Elf.X64.Sym.Cfg.At`) needs besides the executor: the algebra
of `Kept` and `SameOutside` (a function's frame composes and widens), what is kept across a call that may
release memory (`KeptRel`, `SavedRel`), a word of memory (`word`, the
8 bytes `ret` pops) and its bytes (`get?_of_word`), a pointer's value (`eval_ptr`), and a walk's
writes inside ranges of regions (`writesWithin`, `Match.sameOutside_within`).

Ported from `X86.Spec.Frame`, `X86.Spec.Word` and `X86.Sym.Facts` of Tom Wambsgans's pull request 909.
-/

namespace NativeRustcX64

@[expose] public section

theorem Kept.refl (d : DataMem) : Kept d d := fun _ h => h

theorem Kept.trans {d₁ d₂ d₃ : DataMem} (h₁ : Kept d₁ d₂) (h₂ : Kept d₂ d₃) : Kept d₁ d₃ :=
  fun p hp => h₂ p (h₁ p hp)

/-- What a run keeps of its data memory: with `rel = none`, every byte (`Kept`, by definition); with
`rel = some R`, every byte outside `R`. `R` holds the bytes that a call may release to the operating
system: the C library may unmap its own pages. (An `Option`, not a set that may be empty, so that
the fact of a function that calls no such code is `Kept` itself.) -/
def KeptRel (rel : Option (BitVec 64 → Prop)) (d d' : DataMem) : Prop :=
  match rel with
  | none => Kept d d'
  | some R => ∀ p, ¬R p → (d.get? p).isSome → (d'.get? p).isSome

/-- What a function keeps from `m` to `m'`: `Saved` with `rel = none` (by definition); with
`rel = some R` the callee-saved registers and every byte of data memory outside `R`. -/
def SavedRel (rel : Option (BitVec 64 → Prop)) (m m' : MachineData) : Prop :=
  match rel with
  | none => Saved m m'
  | some R => (∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) ∧
      ∀ p, ¬R p → (m.dmem.get? p).isSome → (m'.dmem.get? p).isSome

section
variable {rel : Option (BitVec 64 → Prop)} {d₁ d₂ d₃ : DataMem} {p : BitVec 64}

theorem Kept.toRel (h : Kept d₁ d₂) : KeptRel rel d₁ d₂ := by
  cases rel with
  | none => exact h
  | some R => exact fun p _ hp => h p hp

theorem KeptRel.trans (h₁ : KeptRel rel d₁ d₂) (h₂ : Kept d₂ d₃) : KeptRel rel d₁ d₃ := by
  cases rel with
  | none => exact Kept.trans h₁ h₂
  | some R => exact fun p hR hp => h₂ p (h₁ p hR hp)

/-- A byte that is not released is kept. -/
theorem KeptRel.get (h : KeptRel rel d₁ d₂) (hR : ∀ R, rel = some R → ¬R p) (hp : (d₁.get? p).isSome) :
    (d₂.get? p).isSome := by
  cases rel with
  | none => exact h p hp
  | some R => exact h p (hR R rfl) hp

/-- What is not data memory after a run was not before it, or the run may have released it. -/
theorem KeptRel.isNone (h : KeptRel rel d₁ d₂) (hn : (d₂.get? p).isNone) :
    (∃ R, rel = some R ∧ R p) ∨ (d₁.get? p).isNone := by
  refine Classical.byContradiction fun hc => ?_
  have hp : (d₁.get? p).isSome := by
    cases h1 : d₁.get? p with
    | none => exact absurd (.inr (by rw [h1]; rfl)) hc
    | some _ => rfl
  have := h.get (fun R hR hr => hc (.inl ⟨R, hR, hr⟩)) hp
  rw [Option.isNone_iff_eq_none.mp hn] at this
  cases this

theorem SavedRel.of {m m' : MachineData}
    (hr : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r)
    (hk : KeptRel rel m.dmem m'.dmem) : SavedRel rel m m' := by
  cases rel with
  | none => exact ⟨hr, hk⟩
  | some R => exact ⟨hr, hk⟩

end

theorem SameOutside.refl (d : DataMem) (R : BitVec 64 → Prop) : SameOutside d d R := fun _ _ => rfl

theorem SameOutside.trans {d₁ d₂ d₃ : DataMem} {R₁ R₂ : BitVec 64 → Prop}
    (h₁ : SameOutside d₁ d₂ R₁) (h₂ : SameOutside d₂ d₃ R₂) :
    SameOutside d₁ d₃ fun p => R₁ p ∨ R₂ p :=
  fun p hp => (h₂ p fun h => hp (.inr h)).trans (h₁ p fun h => hp (.inl h))

theorem SameOutside.mono {d d' : DataMem} {R R' : BitVec 64 → Prop} (h : SameOutside d d' R)
    (hR : ∀ p, R p → R' p) : SameOutside d d' R' :=
  fun p hp => h p fun h => hp (hR p h)

/-- The 8 bytes at `a`, little-endian, as Kraken loads them. -/
def word (d : DataMem) (a : BitVec 64) : BitVec 64 :=
  BitVec.ofInt 64 ((Mem.loadInt d a 8).getD 0)

/-- Where `ret` goes from `m`: the word at RSP. -/
theorem retOf_eq_word (m : MachineData) : retOf m = Int64.ofBitVec (word m.dmem (rspOf m)) := rfl

theorem calleeSaved_mem {q : Reg64} (h : calleeSaved q = true) :
    q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15] := by
  cases q <;> simp_all [calleeSaved]

namespace Sym

/-- The bytes of a mapped word. -/
theorem get?_of_word {d : DataMem} {a : BitVec 64} (hmap : Mapped d a 8) {i : Nat} (hi : i < 8) :
    d.get? (a + BitVec.ofNat 64 i) = some (byteOf (word d a) i) := by
  have hget : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) =
      some ((d.get? (a + BitVec.ofNat 64 i)).getD 0) := fun i hi => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hmap i hi)
    rw [hy]
    rfl
  have hw : word d a = BitVec.ofInt 64 (Int.ofBytes ((List.range 8).map fun i =>
      (d.get? (a + BitVec.ofNat 64 i)).getD 0)) := by
    unfold word
    rw [loadInt_of_get? d a 8 _ hget]
    rfl
  have hb := byteOf_load (env := (Env.ofMachine ({ dmem := d } : MachineData) [(a, 8)])) (r := 0) (off := 0) hi (by decide)
  have hl : (Env.ofMachine ({ dmem := d } : MachineData) [(a, 8)]).load 0 0 8 = word d a := by
    rw [hw]
    unfold Env.load
    simp only [Nat.zero_add]
    rfl
  rw [hl] at hb
  rw [hb]
  show d.get? (a + BitVec.ofNat 64 i) = some ((d.get? (a + BitVec.ofNat 64 (0 + i))).getD 0)
  rw [Nat.zero_add]
  exact hget i hi

theorem _root_.NativeRustcX64.Mapped.of_kept {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (h : Mapped d a n) (hk : Kept d d') : Mapped d' a n :=
  fun i hi => hk _ (h i hi)

/-- Part of a mapped range is mapped. -/
theorem _root_.NativeRustcX64.Mapped.shift {d : DataMem} {a : BitVec 64} {n : Nat}
    (h : Mapped d a n) {o n' : Nat} (hle : o + n' ≤ n) : Mapped d (a + BitVec.ofNat 64 o) n' := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega)

/-- Part of a range that does not wrap does not wrap. -/
theorem _root_.NativeRustcX64.NoWrap.shift {a : BitVec 64} {n : Nat} (h : NoWrap a n) {o n' : Nat}
    (hle : o + n' ≤ n) (hpos : 0 < n') : NoWrap (a + BitVec.ofNat 64 o) n' := by
  unfold NoWrap at h ⊢
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- **An element of a slice**: the byte at `i < len` of data memory that was data memory at `m0`
is data memory later, does not wrap and is apart from a range `g17` apart from the slice. Slices of
runtime length are not regions; their elements are. -/
theorem elem_ok {m0 d : MachineData} {base g17 : BitVec 64} {len i m : Nat}
    (hm : Mapped m0.dmem base len) (hk : Kept m0.dmem d.dmem) (nw : NoWrap base len)
    (ap : Apart g17 m base len) (hi : i < len) :
    Mapped d.dmem (base + BitVec.ofNat 64 i) 1 ∧ NoWrap (base + BitVec.ofNat 64 i) 1 ∧
      Apart (base + BitVec.ofNat 64 i) 1 g17 m := by
  refine ⟨(hm.shift (o := i) (n' := 1) (by omega)).of_kept hk,
    NoWrap.shift nw (by omega) (by omega), ?_⟩
  unfold Apart at ap ⊢
  unfold NoWrap at nw
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

variable [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}

/-- **A pointer's value**: the region's base and the offset. -/
theorem eval_ptr {r : Nat} {b : BitVec 64} {sz : Nat} (h : env.regions[r]? = some (b, sz))
    (n : Nat) : (Sym.ptr r (n : Int)).eval env = b + BitVec.ofNat 64 n := by
  show env.base r + BitVec.ofInt 64 (n : Int) = _
  rw [Env.base_eq h, BitVec.ofInt_natCast]

/-- The writes of `S` lie in bytes `[lo, hi)` of a region `r` for some `(r, lo, hi)` of `lim`. -/
def writesWithin (S : SState) (lim : List (Nat × Nat × Nat)) : Bool :=
  S.mem.all fun w =>
    lim.any fun p => p.1 == w.r && decide (p.2.1 ≤ w.off) && decide (w.off + w.n ≤ p.2.2)

/-- **The frame of a walk, by ranges**: memory outside the ranges of `lim` is as it was. -/
theorem Match.sameOutside_within (hm : Match env S m) (hwf : env.WFRo)
    {lim : List (Nat × Nat × Nat)} (h : writesWithin S lim = true) :
    SameOutside env.mem0 m.dmem fun a => ∃ p ∈ lim, ∃ b sz, env.regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2 := by
  refine (hm.sameOutside_ro hwf).mono fun a ⟨w, hw, b, sz, hb, h1, h2⟩ => ?_
  obtain ⟨p, hp, hpw⟩ := List.any_eq_true.mp (List.all_eq_true.mp h w hw)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpw
  obtain ⟨⟨hr, hlo⟩, hle⟩ := hpw
  exact ⟨p, hp, b, sz, hr ▸ hb, by omega, by omega⟩

end Sym

end

end NativeRustcX64
