module

public import ProverX64V3Clmul.Field.Powers.Mul

/-!
# `powers`' facts at its cuts

- `Labs`: the label regions' bases, ghosts 18 to 20.
- `Mal`: what `malloc` did: the call's states `m1` and `m2` and the runtime's step (`Allocated`),
  the buffer (ghost 21), memory since `m2` changed only on the stack, at `out` and in the buffer,
  the direction flag clear.
- `Elems x d buf c`: the first `c` elements at `buf` are `x^j`.
- `Iter`: the loop's index `c` (ghost 28), its byte offset (29), the element's base (30), `x`
  (22 to 24), the accumulator `x^c` (25 to 27).

`buf_ne`: a byte mapped at `malloc`'s call and not the runtime's is no byte of the buffer, and
`apart_of_ne`: ranges that share no byte and do not wrap are apart.
-/

namespace ProverX64V3Clmul.Field.Powers

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.FieldE ProverAsm.Runtime
open LeanVM.Parameters

@[expose] public section

/-- The number of elements, RDX at the entry. -/
abbrev nOf (m0 : MachineData) : Nat := (reg m0 .rdx).toNat

/-- The function's frame below the entry's RSP. -/
abbrev Frame (m0 : MachineData) : BitVec 64 → Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 powersFrame) powersFrame

/-- The label regions' bases. -/
structure Labs [Kraken.Labels] (g : Nat → BitVec 64) : Prop where
  got : g 18 = gotAddr "malloc"
  one : g 19 = addrOf oneLabel
  spill : g 20 = addrOf spillLabel

/-- What `malloc` did, the buffer `buf`, and memory since its return at `d`. -/
def Mal [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m0 : MachineData) (buf : BitVec 64)
    (d : MachineData) : Prop :=
  0 < nOf m0 ∧ nOf m0 < 384307168202282326 ∧
    ∃ (m1 m2 : MachineData) (σ' : RtState),
      reg m1 .rdi = BitVec.ofNat 64 (24 * nOf m0) ∧
      rspOf m1 = rspOf m0 - BitVec.ofNat 64 powersFrame ∧ SameOutside m0.dmem m1.dmem (Frame m0) ∧
      Kept m0.dmem m1.dmem ∧
      Allocated rt S σ σ' m1 m2 buf (24 * nOf m0) (MallocAligned (24 * nOf m0)) ∧
      Kept m2.dmem d.dmem ∧ SameOutside m2.dmem d.dmem
        (fun a ↦ Frame m0 a ∨ InRange (reg m0 .rdi) 24 a ∨ InRange buf (24 * nOf m0) a) ∧
      d.df = false

/-- The first `c` elements at `buf` are `x^j`. -/
def Elems (x : F192) (d : DataMem) (buf : BitVec 64) (c : Nat) : Prop :=
  ∀ j < c, ∃ e : F192, F192At d (buf + BitVec.ofNat 64 (24 * j)) e ∧ e.toE = x.toE ^ j

/-- The loop's ghosts at index `c`, `e` elements written. -/
structure Iter (x : F192) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) (e : Nat) :
    Prop where
  lt : (g 28).toNat < nOf m0
  off : g 29 = BitVec.ofNat 64 (24 * (g 28).toNat)
  base : g 30 = g 21 + g 29
  xs : f192Of g 22 23 24 = x
  acc : (f192Of g 25 26 27).toE = x.toE ^ (g 28).toNat
  elems : Elems x d.dmem (g 21) ((g 28).toNat + e)

end

public section

/-- Ranges that share no byte and do not wrap are apart. -/
theorem apart_of_ne {a b : BitVec 64} {n n' : Nat} (hn : 0 < n) (hn' : 0 < n') (ha : NoWrap a n)
    (h : ∀ i < n, ∀ j < n', a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) : Apart a n b n' := by
  unfold NoWrap at ha
  unfold Apart
  have := b.isLt
  by_contra hc
  rcases Nat.lt_or_ge a.toNat b.toNat with hab | hab
  · apply h (b.toNat - a.toNat) (by omega) 0 (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  · apply h 0 (by omega) (a.toNat - b.toNat) (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega

/-- **A byte mapped at `malloc`'s call and not the runtime's is no byte of the block.** -/
theorem handed_ne [Kraken.Labels] {S : Nat} {σ σ' : RtState} {m1 m2 : MachineData}
    {buf : BitVec 64} {n : Nat} (hh : Handed S σ σ' (fun _ ↦ False) m1 m2 buf n) {q : BitVec 64}
    (hmap : (m1.dmem.get? q).isSome) (hown : ¬ σ.own q) {i : Nat} (hi : i < n) :
    buf + BitVec.ofNat 64 i ≠ q := by
  rintro rfl
  rcases (hh.2.2 i hi).1 with h | h | h
  · exact hown h
  · rw [Option.isNone_iff_eq_none] at h
    rw [h] at hmap
    exact absurd hmap (by decide)
  · exact h

/-- The entry's stack: the `S + 160` bytes below RSP and the return address. -/
abbrev stackBase (S : Nat) (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 (S + powersFrame)

/-- What a range the precondition gives is: mapped at the entry, not the runtime's. -/
@[expose] def Solid [Kraken.Labels] (σ : RtState) (m0 : MachineData) (a : BitVec 64) (n : Nat) : Prop :=
  0 < n ∧ NoWrap a n ∧ ∀ i < n, (m0.dmem.get? (a + BitVec.ofNat 64 i)).isSome ∧
    ¬ σ.own (a + BitVec.ofNat 64 i)

theorem Area.solid [Kraken.Labels] {S : Nat} {σ : RtState} {m : MachineData} {a : BitVec 64} {n : Nat}
    (h : Area S σ m a n) (hn : 0 < n) : Solid σ m a n :=
  ⟨hn, h.2.1, fun i hi ↦ ⟨h.1 i hi, h.2.2.2 i hi⟩⟩

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {x : F192} {m0 : MachineData}

/-- The entry's stack is solid. -/
theorem stack_solid (hpre : PowersPre rt S σ x m0) :
    Solid σ m0 (stackBase S m0) (S + powersFrame + 8) := by
  obtain ⟨⟨hS, hr8, hmap⟩, -, -, hsc, -, -⟩ := hpre.rt
  refine ⟨by omega, ?_, fun i hi ↦ ⟨hmap i hi, hsc _ ?_⟩⟩
  · unfold NoWrap
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (rspOf m0).isLt
    omega
  · unfold scratchRet InRange
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    have := (rspOf m0).isLt
    unfold powersFrame at *
    omega

/-- The GOT slot of `malloc` is solid. -/
theorem got_solid (hpre : PowersPre rt S σ x m0) : Solid σ m0 (gotAddr "malloc") 8 := by
  obtain ⟨-, -, -, -, ⟨hg, -⟩, -⟩ := hpre.rt
  obtain ⟨hw, hnw, hown⟩ := hg "malloc" (by simp [runtimeSyms])
  exact ⟨by decide, hnw, fun i hi ↦ ⟨hw.1 i hi, hown i hi⟩⟩

/-- **The block `malloc` handed out is apart from every solid range.** -/
theorem buf_apart {buf : BitVec 64} {d : MachineData} (hmal : Mal rt S σ m0 buf d) (hne : buf ≠ 0)
    {a : BitVec 64} {n : Nat} (hs : Solid σ m0 a n) : Apart buf (24 * nOf m0) a n := by
  obtain ⟨hn, -, m1, m2, σ', -, -, -, hk01, ⟨-, hc⟩, -, -⟩ := hmal
  rcases hc with ⟨h0, -⟩ | ⟨-, hh, -, -⟩
  · exact absurd h0 hne
  refine apart_of_ne (by omega) hs.1 hh.2.1 fun i hi j hj ↦
    handed_ne hh (hk01 _ (hs.2.2 j hj).1) (hs.2.2 j hj).2 hi

/-- The block does not wrap and is data memory at `d`. -/
theorem buf_mapped {buf : BitVec 64} {d : MachineData} (hmal : Mal rt S σ m0 buf d) (hne : buf ≠ 0) :
    NoWrap buf (24 * nOf m0) ∧ Mapped d.dmem buf (24 * nOf m0) := by
  obtain ⟨-, -, m1, m2, σ', -, -, -, -, ⟨-, hc⟩, hk2, -⟩ := hmal
  rcases hc with ⟨h0, -⟩ | ⟨-, hh, -, -⟩
  · exact absurd h0 hne
  exact ⟨hh.2.1, hh.1.of_kept hk2⟩

/-- The block's bytes were the runtime's or not data memory at the entry. -/
theorem buf_born {buf : BitVec 64} {d : MachineData} (hmal : Mal rt S σ m0 buf d) (hne : buf ≠ 0)
    {i : Nat} (hi : i < 24 * nOf m0) :
    σ.own (buf + BitVec.ofNat 64 i) ∨ m0.dmem.get? (buf + BitVec.ofNat 64 i) = none := by
  obtain ⟨-, -, m1, m2, σ', -, -, -, hk01, ⟨-, hc⟩, -, -⟩ := hmal
  rcases hc with ⟨h0, -⟩ | ⟨-, hh, -, -⟩
  · exact absurd h0 hne
  rcases (hh.2.2 i hi).1 with h | h | h
  · exact .inl h
  · refine .inr ?_
    cases hq : m0.dmem.get? (buf + BitVec.ofNat 64 i) with
    | none => rfl
    | some _ =>
      have := hk01 _ (by rw [hq]; rfl)
      rw [Option.isNone_iff_eq_none] at h
      rw [h] at this
      exact absurd this (by decide)
  · exact h.elim

end

end ProverX64V3Clmul.Field.Powers
