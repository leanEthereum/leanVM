/-
  Rv64mcFaithful.ProofF.Layout.CloneLemmas

  **What a `Vec`, a term and a `Form` read, and how they are built**, for the proofs that copy and clone forms
  (`spec_extend`, `concat`). A value at `a` reads its header words and the words inside the blocks it owns
  (`VecAtH.move`): it is kept by a memory that agrees there, and it moves with its header (a `Vec`'s buffer copied by
  a grow carries its elements' headers). A vector is built from its header, its buffer and its elements (`ArrH`,
  `VecAtH.of_arr`), an array grows one element at a time (`ArrH.snoc`).

  ## Main definitions

  * `InBlocks`, `ArrH`

  ## Main results

  * `VecAtH.move`, `usizeVecAtH_move`, `termAtH_congr`, `formAtH_move`, `formAtH_congr`
  * `ArrH.snoc`, `ArrH.congr`, `VecAtH.arr`, `VecAtH.of_arr`, `formSliceAtH_arr`
-/

import Rv64mcFaithful.ProofF.Layout.Defs

namespace Rv64mc.ProofF.Layout

open RiscvZkvm.Rv64 Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Shared

/-- A word inside one of the blocks `bs`. -/
def InBlocks (bs : List Hole) (x : Word) : Prop := ∃ b ∈ bs, b.Mem x.toNat

/-- **An array of `xs` from `p`**, element `k` at `p + sz k` given by `El` with the blocks `ebs[k]`. -/
def ArrH {α : Type} (sz : Nat) (El : MachineState → Word → α → List Hole → Prop) (M : MachineState) (p : Word)
    (xs : List α) (ebs : List (List Hole)) : Prop :=
  ebs.length = xs.length ∧ ∀ k (h : k < xs.length) (h' : k < ebs.length), El M (p + BitVec.ofNat 64 (sz * k)) xs[k] ebs[k]

theorem addN (p : Word) (a b : Nat) : p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]

theorem le_alignSize' (n : Nat) : n ≤ alignSize n := by
  unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))

theorem inBlocks_flatten {ebs : List (List Hole)} {k : Nat} (h : k < ebs.length) {x : Word}
    (hx : InBlocks ebs[k] x) : InBlocks ebs.flatten x := by
  obtain ⟨b, hb, hm⟩ := hx
  exact ⟨b, List.mem_flatten.2 ⟨_, List.getElem_mem h, hb⟩, hm⟩

/-- **A vector moves with its header**: from `VecAtH` at `a` in `M`, the same at `a'` in `M'` where the header's three
words are `a`'s and every word inside its blocks is kept, given that each element is kept by its own words and
blocks. -/
theorem VecAtH.move {α : Type} {sz : Nat} {El : MachineState → Word → α → List Hole → Prop}
    (hEl : ∀ M M' p x eb, El M p x eb → p.toNat + sz < 2 ^ 64 →
      (∀ y : Word, p.toNat ≤ y.toNat → y.toNat < p.toNat + sz → M'.getMem y = M.getMem y) →
      (∀ y, InBlocks eb y → M'.getMem y = M.getMem y) → El M' p x eb) (hsz : 0 < sz)
    {M M' : MachineState} {a a' : Word} {xs : List α} {bs : List Hole} (h : VecAtH sz El M a xs bs)
    (h0 : M'.getMem (a' + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap))
    (h8 : M'.getMem (a' + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr))
    (h16 : M'.getMem (a' + BitVec.ofNat 64 GenF.Layouts.Vec.len) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len))
    (hk : ∀ y, InBlocks bs y → M'.getMem y = M.getMem y) : VecAtH sz El M' a' xs bs := by
  obtain ⟨cap, ptr, buf, ebs, hc, hp, hl, hle, hlt, hov, hbuf, hlen, hel, rfl⟩ := h
  refine ⟨cap, ptr, buf, ebs, h0.trans hc, h8.trans hp, h16.trans hl, hle, hlt, hov, hbuf, hlen,
    fun k hk1 hk2 => hEl M M' _ _ _ (hel k hk1 hk2) ?_ ?_ ?_, rfl⟩
  · have : sz * k + sz ≤ sz * cap := by
      have := Nat.mul_le_mul_left sz (show k + 1 ≤ cap by omega); rw [Nat.mul_succ] at this; exact this
    rw [toNat_add_ofNat (by omega)]; omega
  · intro y hy1 hy2
    have hkc : k + 1 ≤ cap := by omega
    have : sz * k + sz ≤ sz * cap := by
      have := Nat.mul_le_mul_left sz hkc; rw [Nat.mul_succ] at this; exact this
    rw [toNat_add_ofNat (by omega)] at hy1 hy2
    rcases hbuf with ⟨h0', -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · have := Nat.mul_le_mul_left sz hkc; omega
    · refine hk y ⟨b, List.mem_append_left _ (List.mem_singleton_self _), ?_⟩
      have := le_alignSize' (sz * cap)
      simp only [Hole.Mem, Hole.stop, hba, hbs]; omega
  · intro y hy
    exact hk y (by
      obtain ⟨b, hb, hm⟩ := inBlocks_flatten hk2 hy
      exact ⟨b, List.mem_append_right _ hb, hm⟩)

/-- **A `usize` element** is kept by its word. -/
theorem usizeEl_move {M M' : MachineState} {p : Word} {n : Nat} {eb : List Hole}
    (h : (n < 2 ^ 64 ∧ M.getMem p = BitVec.ofNat 64 n) ∧ eb = []) (_hp : p.toNat + 8 < 2 ^ 64)
    (hk : ∀ y : Word, p.toNat ≤ y.toNat → y.toNat < p.toNat + 8 → M'.getMem y = M.getMem y) :
    (n < 2 ^ 64 ∧ M'.getMem p = BitVec.ofNat 64 n) ∧ eb = [] :=
  ⟨⟨h.1.1, (hk p (le_refl _) (by omega)).trans h.1.2⟩, h.2⟩

/-- **A `Vec<usize>` moves with its header.** -/
theorem usizeVecAtH_move {M M' : MachineState} {a a' : Word} {ns : List Nat} {bs : List Hole}
    (h : UsizeVecAtH M a ns bs)
    (h0 : M'.getMem (a' + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap))
    (h8 : M'.getMem (a' + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr))
    (h16 : M'.getMem (a' + BitVec.ofNat 64 GenF.Layouts.Vec.len) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len))
    (hk : ∀ y, InBlocks bs y → M'.getMem y = M.getMem y) : UsizeVecAtH M' a' ns bs := by
  unfold UsizeVecAtH PVecAtH at h ⊢
  exact VecAtH.move (sz := 8) (El := fun M a n eb => (n < 2 ^ 64 ∧ M.getMem a = BitVec.ofNat 64 n) ∧ eb = [])
    (fun _ _ _ _ _ he hp hk' _ => usizeEl_move he hp hk') (by decide) h h0 h8 h16 hk

/-- **A term is kept** by its 40 bytes and its monomial's buffer. -/
theorem termAtH_congr {M M' : MachineState} {p : Word} {t : List Nat × LeanVM.Parameters.E} {eb : List Hole}
    (h : TermAtH M p t eb) (hp : p.toNat + 40 < 2 ^ 64)
    (hk : ∀ y : Word, p.toNat ≤ y.toNat → y.toNat < p.toNat + 40 → M'.getMem y = M.getMem y)
    (hb : ∀ y, InBlocks eb y → M'.getMem y = M.getMem y) : TermAtH M' p t eb := by
  have e : ∀ o, o < 40 → (p + BitVec.ofNat 64 o).toNat = p.toNat + o := fun o ho => toNat_add_ofNat (by omega)
  have kw : ∀ o, o + 8 ≤ 40 → M'.getMem (p + BitVec.ofNat 64 o) = M.getMem (p + BitVec.ofNat 64 o) :=
    fun o ho => hk _ (by rw [e o (by omega)]; omega) (by rw [e o (by omega)]; omega)
  obtain ⟨h1, h2, h3⟩ := h
  simp only [TermAtH, EAtH, GenF.Layouts.VecUsizeE.f0, GenF.Layouts.VecUsizeE.f1, GenF.Layouts.E.c0,
    GenF.Layouts.E.c1, addN] at h1 h2 h3 ⊢
  refine ⟨usizeVecAtH_move h1 ?_ ?_ ?_ hb, ?_, ?_⟩
  · simp only [GenF.Layouts.Vec.cap, addN]; exact kw 0 (by omega)
  · simp only [GenF.Layouts.Vec.ptr, addN]; exact kw 8 (by omega)
  · simp only [GenF.Layouts.Vec.len, addN]; exact kw 16 (by omega)
  · rw [← h2]; exact kw 24 (by omega)
  · rw [← h3]; exact kw 32 (by omega)

/-- **A `Form` moves with its header** (`terms` at offset `0`). -/
theorem formAtH_move {M M' : MachineState} {a a' : Word} {f : Form} {bs : List Hole} (h : FormAtH M a f bs)
    (h0 : M'.getMem a' = M.getMem a) (h8 : M'.getMem (a' + 8#64) = M.getMem (a + 8#64))
    (h16 : M'.getMem (a' + 16#64) = M.getMem (a + 16#64))
    (hk : ∀ y, InBlocks bs y → M'.getMem y = M.getMem y) : FormAtH M' a' f bs := by
  unfold FormAtH at h ⊢
  have z : ∀ x : Word, x + BitVec.ofNat 64 GenF.Layouts.Form.terms = x := fun x => BitVec.add_zero x
  rw [z] at h ⊢
  refine VecAtH.move (sz := 40) (El := TermAtH) (fun _ _ _ _ _ he hp hk' hb => termAtH_congr he hp hk' hb)
    (by decide) h ?_ ?_ ?_ hk
  · rw [show BitVec.ofNat 64 GenF.Layouts.Vec.cap = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]; exact h0
  · exact h8
  · exact h16

/-- **A `Form` is kept** by its header and its blocks. -/
theorem formAtH_congr {M M' : MachineState} {a : Word} {f : Form} {bs : List Hole} (h : FormAtH M a f bs)
    (hh : ∀ o, o = 0 ∨ o = 8 ∨ o = 16 → M'.getMem (a + BitVec.ofNat 64 o) = M.getMem (a + BitVec.ofNat 64 o))
    (hk : ∀ y, InBlocks bs y → M'.getMem y = M.getMem y) : FormAtH M' a f bs :=
  formAtH_move h (by have := hh 0 (.inl rfl); rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this)
    (hh 8 (.inr (.inl rfl))) (hh 16 (.inr (.inr rfl))) hk

/-! ## Arrays -/

theorem ArrH.nil {α : Type} {sz : Nat} {El : MachineState → Word → α → List Hole → Prop} {M : MachineState}
    {p : Word} : ArrH sz El M p [] [] :=
  ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- **An array grows by one element** at its end. -/
theorem ArrH.snoc {α : Type} {sz : Nat} {El : MachineState → Word → α → List Hole → Prop} {M : MachineState}
    {p : Word} {xs : List α} {ebs : List (List Hole)} {x : α} {eb : List Hole} (h : ArrH sz El M p xs ebs)
    (hx : El M (p + BitVec.ofNat 64 (sz * xs.length)) x eb) : ArrH sz El M p (xs ++ [x]) (ebs ++ [eb]) := by
  obtain ⟨hl, he⟩ := h
  refine ⟨by simp [hl], fun k hk hk' => ?_⟩
  simp only [List.length_append, List.length_singleton] at hk
  rcases Nat.lt_or_ge k xs.length with hlt | hge
  · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega)]
    exact he k hlt (by omega)
  · have e : k = xs.length := by omega
    subst e
    rw [List.getElem_append_right (le_refl _), List.getElem_append_right (by omega)]
    simpa [hl] using hx

/-- **An array is kept** where each element is. -/
theorem ArrH.congr {α : Type} {sz : Nat} {El El' : MachineState → Word → α → List Hole → Prop}
    {M M' : MachineState} {p : Word} {xs : List α} {ebs : List (List Hole)} (h : ArrH sz El M p xs ebs)
    (hk : ∀ k (h : k < xs.length) (h' : k < ebs.length), El M (p + BitVec.ofNat 64 (sz * k)) xs[k] ebs[k] →
      El' M' (p + BitVec.ofNat 64 (sz * k)) xs[k] ebs[k]) : ArrH sz El' M' p xs ebs :=
  ⟨h.1, fun k h1 h2 => hk k h1 h2 (h.2 k h1 h2)⟩

/-- **A vector's elements** as an array from its pointer, with its header and buffer. -/
theorem VecAtH.arr {α : Type} {sz : Nat} {El : MachineState → Word → α → List Hole → Prop} {M : MachineState}
    {a : Word} {xs : List α} {bs : List Hole} (h : VecAtH sz El M a xs bs) :
    ∃ cap buf ebs, M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 cap ∧
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = BitVec.ofNat 64 xs.length ∧
      xs.length ≤ cap ∧ cap < 2 ^ 64 ∧
      (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)).toNat + sz * cap < 2 ^ 64 ∧
      BufH (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)) (sz * cap) buf ∧
      ArrH sz El M (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)) xs ebs ∧ bs = buf ++ ebs.flatten := by
  obtain ⟨cap, ptr, buf, ebs, hc, hp, hl, hle, hlt, hov, hbuf, hlen, hel, rfl⟩ := h
  subst hp
  exact ⟨cap, buf, ebs, hc, hl, hle, hlt, hov, hbuf, ⟨hlen, hel⟩, rfl⟩

/-- **A vector from its header, buffer and elements.** -/
theorem VecAtH.of_arr {α : Type} {sz : Nat} {El : MachineState → Word → α → List Hole → Prop} {M : MachineState}
    {a ptr : Word} {xs : List α} {cap : Nat} {buf : List Hole} {ebs : List (List Hole)}
    (hc : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 cap)
    (hp : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = ptr)
    (hl : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = BitVec.ofNat 64 xs.length)
    (hle : xs.length ≤ cap) (hlt : cap < 2 ^ 64) (hov : ptr.toNat + sz * cap < 2 ^ 64) (hbuf : BufH ptr (sz * cap) buf)
    (harr : ArrH sz El M ptr xs ebs) : VecAtH sz El M a xs (buf ++ ebs.flatten) :=
  ⟨cap, ptr, buf, ebs, hc, hp, hl, hle, hlt, hov, hbuf, harr.1, harr.2, rfl⟩

/-- **A slice of `Form`s** as an array. -/
theorem formSliceAtH_arr {M : MachineState} {p : Word} {fs : List Form} {bs : List Hole}
    (h : FormSliceAtH M p fs bs) :
    ∃ ebs, p.toNat + 24 * fs.length < 2 ^ 64 ∧ ArrH 24 FormAtH M p fs ebs ∧ bs = ebs.flatten := by
  obtain ⟨ebs, h1, h2, h3, h4⟩ := h
  exact ⟨ebs, h1, ⟨h2, h3⟩, h4⟩

/-- **An array is kept** by a memory that agrees on its slots `[p, p + sz |xs|)` and inside its elements' blocks,
given that each element is kept by its own slot and blocks. -/
theorem ArrH.keep {α : Type} {sz : Nat} {El : MachineState → Word → α → List Hole → Prop}
    (hEl : ∀ M M' p x eb, El M p x eb → p.toNat + sz < 2 ^ 64 →
      (∀ y : Word, p.toNat ≤ y.toNat → y.toNat < p.toNat + sz → M'.getMem y = M.getMem y) →
      (∀ y, InBlocks eb y → M'.getMem y = M.getMem y) → El M' p x eb)
    {M M' : MachineState} {p : Word} {xs : List α} {ebs : List (List Hole)} (h : ArrH sz El M p xs ebs)
    (hp : p.toNat + sz * xs.length < 2 ^ 64)
    (hk : ∀ y : Word, (p.toNat ≤ y.toNat ∧ y.toNat < p.toNat + sz * xs.length) ∨ InBlocks ebs.flatten y →
      M'.getMem y = M.getMem y) : ArrH sz El M' p xs ebs := by
  refine h.congr fun k h1 h2 he => hEl _ _ _ _ _ he ?_ (fun y hy1 hy2 => hk y (.inl ?_)) fun y hy =>
    hk y (.inr (inBlocks_flatten h2 hy))
  · have : sz * k + sz ≤ sz * xs.length := by
      have := Nat.mul_le_mul_left sz (show k + 1 ≤ xs.length by omega); rw [Nat.mul_succ] at this; exact this
    rw [toNat_add_ofNat (by omega)]; omega
  · have : sz * k + sz ≤ sz * xs.length := by
      have := Nat.mul_le_mul_left sz (show k + 1 ≤ xs.length by omega); rw [Nat.mul_succ] at this; exact this
    rw [toNat_add_ofNat (by omega)] at hy1 hy2
    omega

/-- **`Form`s kept** (`ArrH.keep` for `FormAtH`). -/
theorem ArrH.keepF {M M' : MachineState} {p : Word} {xs : List Form} {ebs : List (List Hole)}
    (h : ArrH 24 FormAtH M p xs ebs) (hp : p.toNat + 24 * xs.length < 2 ^ 64)
    (hk : ∀ y : Word, (p.toNat ≤ y.toNat ∧ y.toNat < p.toNat + 24 * xs.length) ∨ InBlocks ebs.flatten y →
      M'.getMem y = M.getMem y) : ArrH 24 FormAtH M' p xs ebs :=
  ArrH.keep (sz := 24) (El := FormAtH) (fun M M' a x eb he hp' hk' hb => by
    have e : ∀ o, o < 24 → (a + BitVec.ofNat 64 o).toNat = a.toNat + o := fun o ho => toNat_add_ofNat (by omega)
    refine formAtH_congr he (fun o ho => hk' _ ?_ ?_) hb
    · rcases ho with rfl | rfl | rfl <;> rw [e _ (by omega)] <;> omega
    · rcases ho with rfl | rfl | rfl <;> rw [e _ (by omega)] <;> omega) h hp hk

/-- **Terms kept** (`ArrH.keep` for `TermAtH`). -/
theorem ArrH.keepT {M M' : MachineState} {p : Word} {ts : List (List Nat × LeanVM.Parameters.E)}
    {ebs : List (List Hole)} (h : ArrH 40 TermAtH M p ts ebs) (hp : p.toNat + 40 * ts.length < 2 ^ 64)
    (hk : ∀ y : Word, (p.toNat ≤ y.toNat ∧ y.toNat < p.toNat + 40 * ts.length) ∨ InBlocks ebs.flatten y →
      M'.getMem y = M.getMem y) : ArrH 40 TermAtH M' p ts ebs :=
  ArrH.keep (sz := 40) (El := TermAtH) (fun _ _ _ _ _ he hp' hk' hb => termAtH_congr he hp' hk' hb) h hp hk

end Rv64mc.ProofF.Layout
