/-
  Rv64mcFaithful.ProofF.Shared.Lemmas.Layout

  **Bridge lemmas for `Shared/Repr/Layout.lean`'s representations**, for every track that holds a `Form`, a `Vec<Form>`
  or a `Layout`. A value at `a` reads its header words and the words inside the blocks it owns: it is kept by a frame
  that misses them (`VecAtH.keep`, `FormAtH.keep`, `FormsAtH.keep`), and it moves with its header (`VecAtH.move`,
  `formAtH_move`). Memory determines the blocks a `Form` owns (`FormAtH.unique`), and blocks a post names in its
  duplicate-free live set are distinct (`nodup_of_live`, `nodup_of_post`); blocks in use are apart (`Layout.live_disj`).
  An empty `Form` or `Vec<Form>` is its header's zero capacity and length (`FormAtH.nil`, `FormsAtH.nil`). A
  `Vec<Form>`'s elements, or a stack array of `Form`s, are a slice (`FormsAtH.slice`, `FormSliceAtH.cons`,
  `FormSliceAtH.of_arr`). A `Layout`'s fields are its projections, `keccak` as `KeccakShape::segments` reads it and a
  `Some` placement with track F's `PlacementAtH` shape.

  The array lemmas (`ArrH` to `ArrH.keepT`) keep the names they had in `Layout/CloneLemmas.lean`, namespace
  `Rv64mc.ProofF.Layout`, so that its importers are unchanged; that module now only re-exports this one.

  ## Main definitions

  * `Layout.InBlocks`, `Layout.ArrH`

  ## Main results

  * `VecAtH.keep`, `FormAtH.keep`, `FormsAtH.keep`; `Layout.VecAtH.move`, `Layout.formAtH_move`,
    `Layout.formAtH_congr`
  * `BufH.unique`, `VecAtH.unique`, `FormAtH.unique`, `nodup_of_live`, `nodup_of_post`, `Layout.live_disj`
  * `FormAtH.nil`, `FormsAtH.nil`
  * `FormsAtH.slice`, `FormSliceAtH.nil`, `FormSliceAtH.cons`, `FormSliceAtH.of_arr`, `Layout.formSliceAtH_arr`
  * `LayoutAtH.logMemory`, `logBytecode`, `bytecode`, `stackLog`, `keccak`, `tables`, `push`, `pull`, `count`,
    `placements`, `tableLogHeights`, `placement`; `OptPlacementAtH.placement`
-/

import Rv64mcFaithful.ProofF.Shared.Repr.Layout
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mcFaithful.ProofF.Shared.Repr.KeccakShape

namespace Rv64mc.ProofF.Layout

open RiscvZkvm.Rv64 Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Shared

/-- A word inside one of the blocks `bs`. -/
def InBlocks (bs : List Hole) (x : Word) : Prop := ∃ b ∈ bs, b.Mem x.toNat

/-- **An array of `xs` from `p`**, element `k` at `p + sz k` given by `El` with the blocks `ebs[k]`. -/
def ArrH {α : Type} (sz : Nat) (El : MachineState → Word → α → List Hole → Prop) (M : MachineState) (p : Word)
    (xs : List α) (ebs : List (List Hole)) : Prop :=
  ebs.length = xs.length ∧
    ∀ k (h : k < xs.length) (h' : k < ebs.length), El M (p + BitVec.ofNat 64 (sz * k)) xs[k] ebs[k]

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

/-! ### Arrays -/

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

/-- **Two blocks in use are apart.** -/
theorem live_disj {ae : AllocEnv} {m : MachineState} {g : LHeap} {lv : List Hole} (hA : AllocAt ae m g lv)
    {a b : Hole} (ha : a ∈ lv) (hb : b ∈ lv) (hne : a ≠ b) : Disj a b := by
  have : Std.Symm Disj := ⟨fun _ _ h => h.symm⟩
  exact (List.pairwise_append.1 hA.1.2.2.1.disj).2.1.forall ha hb hne

end Rv64mc.ProofF.Layout

/-! ## Frames, uniqueness, empty values, slices -/

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Layout (ArrH addN formAtH_congr)

section Frame

variable {α : Type} {sz : Nat} {El : MachineState → Word → α → List Hole → Prop} {W : Word → Prop}
  {M M' : MachineState} {a : Word} {xs : List α} {bs : List Hole}

/-- **A `Vec` whose elements own blocks, kept under a frame** that misses its header's three words and every block
it owns, given that each element is kept where the frame misses its `sz` bytes and its own blocks. -/
theorem VecAtH.keep (h : VecAtH sz El M a xs bs) (hf : FrameW W M M')
    (hhdr : ¬ W (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) ∧ ¬ W (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) ∧
      ¬ W (a + BitVec.ofNat 64 GenF.Layouts.Vec.len))
    (hbs : ∀ b ∈ bs, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x)
    (hel : ∀ (p : Word) (x : α) (eb : List Hole), p.toNat + sz < 2 ^ 64 →
      (∀ o, o < sz → ¬ W (p + BitVec.ofNat 64 o)) →
      (∀ b ∈ eb, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x) → El M p x eb → El M' p x eb) :
    VecAtH sz El M' a xs bs := by
  obtain ⟨cap, ptr, buf, ebs, hc, hp, hl, hle, hlt, hw, hb, hlen, he, rfl⟩ := h
  refine ⟨cap, ptr, buf, ebs, (hf _ hhdr.1).trans hc, (hf _ hhdr.2.1).trans hp, (hf _ hhdr.2.2).trans hl, hle, hlt,
    hw, hb, hlen, fun k hk hk' => ?_, rfl⟩
  have hkc : sz * k + sz ≤ sz * cap := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  have hpk : (ptr + BitVec.ofNat 64 (sz * k)).toNat = ptr.toNat + sz * k := toNat_add_ofNat (by omega)
  refine hel _ _ _ (by omega) (fun o ho => ?_)
    (fun b hb => hbs b (List.mem_append_right _ (List.mem_flatten.2 ⟨_, List.getElem_mem hk', hb⟩))) (he k hk hk')
  rcases hb with ⟨h0, -⟩ | ⟨-, bl, rfl, ha, hs⟩
  · exact absurd h0 (by have := Nat.mul_le_mul_left sz (show k + 1 ≤ cap by omega); rw [Nat.mul_succ] at this; omega)
  · have hx : (ptr + BitVec.ofNat 64 (sz * k) + BitVec.ofNat 64 o).toNat = ptr.toNat + sz * k + o := by
      rw [toNat_add_ofNat (by omega), hpk]
    have := le_alignSize (sz * cap)
    exact hbs bl (by simp) _ (by omega) (by omega)

end Frame

section Form

variable {W : Word → Prop} {M M' : MachineState} {a : Word} {f : Form} {fs : List Form} {bs : List Hole}

/-- **A `Form` kept under a frame** that misses its header's three words and every block it owns. -/
theorem FormAtH.keep (h : FormAtH M a f bs) (hf : FrameW W M M')
    (hhdr : ∀ o, o = 0 ∨ o = 8 ∨ o = 16 → ¬ W (a + BitVec.ofNat 64 o))
    (hbs : ∀ b ∈ bs, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x) : FormAtH M' a f bs :=
  formAtH_congr h (fun o ho => hf _ (hhdr o ho)) fun y ⟨b, hb, hm⟩ => hf _ (hbs b hb y hm.1 hm.2)

/-- **A `Vec<Form>` kept under a frame** that misses its header's three words and every block it owns. -/
theorem FormsAtH.keep (h : FormsAtH M a fs bs) (hf : FrameW W M M')
    (hhdr : ¬ W (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) ∧ ¬ W (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) ∧
      ¬ W (a + BitVec.ofNat 64 GenF.Layouts.Vec.len))
    (hbs : ∀ b ∈ bs, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x) : FormsAtH M' a fs bs :=
  VecAtH.keep h hf hhdr hbs fun _ _ _ _ ho hb he =>
    he.keep hf (fun o h' => ho o (by rcases h' with rfl | rfl | rfl <;> decide)) hb

/-- **An empty `Form`** (`Form::default()`): capacity and length zero, whatever its dangling pointer. -/
theorem FormAtH.nil (hc : M.getMem a = 0#64) (hl : M.getMem (a + 16#64) = 0#64) : FormAtH M a ⟨[]⟩ [] :=
  VecAtH.nil (by simpa using hc) (by simpa using hl)

/-- **An empty `Vec<Form>`** (`Vec::new()`): capacity and length zero, whatever its dangling pointer. -/
theorem FormsAtH.nil (hc : M.getMem a = 0#64) (hl : M.getMem (a + 16#64) = 0#64) : FormsAtH M a [] [] :=
  VecAtH.nil (by simpa using hc) (by simpa using hl)

end Form

/-! ### Memory determines the blocks -/

theorem BufH.unique {ptr : Word} {n : Nat} {b b' : List Hole} (h : BufH ptr n b) (h' : BufH ptr n b') : b = b' := by
  rcases h with ⟨h0, rfl⟩ | ⟨hp, c, rfl, ha, hs⟩ <;> rcases h' with ⟨h0', rfl⟩ | ⟨hp', c', rfl, ha', hs'⟩
  · rfl
  · omega
  · omega
  · cases c; cases c'; simp_all

/-- **Memory determines the blocks a `Vec` owns**, if it determines each element's. -/
theorem VecAtH.unique {α : Type} {sz : Nat} {El : MachineState → Word → α → List Hole → Prop} {M : MachineState}
    {a : Word} {xs : List α} {bs bs' : List Hole} (hEl : ∀ a x b b', El M a x b → El M a x b' → b = b')
    (h : VecAtH sz El M a xs bs) (h' : VecAtH sz El M a xs bs') : bs = bs' := by
  obtain ⟨cap, ptr, buf, ebs, hc, hp, -, -, hlt, -, hb, hlen, he, rfl⟩ := h
  obtain ⟨cap', ptr', buf', ebs', hc', hp', -, -, hlt', -, hb', hlen', he', rfl⟩ := h'
  have hcap : cap = cap' := by
    have := congrArg BitVec.toNat (hc.symm.trans hc')
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt'] at this
    exact this
  subst hcap
  have hpp : ptr = ptr' := hp.symm.trans hp'
  subst hpp
  have hbuf := BufH.unique hb hb'
  have hebs : ebs = ebs' := by
    apply List.ext_getElem (by rw [hlen, hlen'])
    intro k h1 h2
    exact hEl _ _ _ _ (he k (hlen ▸ h1) h1) (he' k (hlen ▸ h1) h2)
  rw [hbuf, hebs]

/-- **Memory determines the blocks a `Form` owns.** -/
theorem FormAtH.unique {M : MachineState} {a : Word} {f : Form} {bs bs' : List Hole} (h : FormAtH M a f bs)
    (h' : FormAtH M a f bs') : bs = bs' :=
  VecAtH.unique (sz := GenF.Layouts.VecUsizeE.byteSize) (El := TermAtH) (fun _ _ _ _ h h' => by
    obtain ⟨h, -⟩ := h
    obtain ⟨h', -⟩ := h'
    unfold UsizeVecAtH PVecAtH at h h'
    exact VecAtH.unique (fun _ _ _ _ g g' => g.2.trans g'.2.symm) h h') h h'

/-- **Blocks in a duplicate-free live set** (up to order) are distinct. -/
theorem nodup_of_live {live bs rest : List Hole} (hn : live.Nodup) (hp : live.Perm (bs ++ rest)) : bs.Nodup :=
  (hp.nodup_iff.1 hn).of_append_left

/-- **The blocks a post names in its live set are distinct**: the live set of an `AllocAt` is duplicate-free
(`Canon`). -/
theorem nodup_of_post {ae : AllocEnv} {m' : MachineState} {h' : LHeap} {live' bufs rest : List Hole}
    (hat : AllocAt ae m' h' live') (hp : live'.Perm (bufs ++ rest)) : bufs.Nodup :=
  nodup_of_live (Rv64mc.ProofF.Heap.canon_nodup hat.1.2.2.1) hp

/-! ### Slices -/

section Slice

variable {M : MachineState} {p a : Word} {f : Form} {fs : List Form} {b bs : List Hole}

/-- **An array of `Form`s is a slice.** -/
theorem FormSliceAtH.of_arr {ebs : List (List Hole)} (hp : p.toNat + 24 * fs.length < 2 ^ 64)
    (h : ArrH 24 FormAtH M p fs ebs) : FormSliceAtH M p fs ebs.flatten :=
  ⟨ebs, hp, h.1, h.2, rfl⟩

/-- **The empty slice.** -/
theorem FormSliceAtH.nil : FormSliceAtH M p [] [] :=
  ⟨[], by simpa using p.isLt, rfl, fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩

/-- **A slice grows by one `Form` in front** (a stack array of `Form`s, one element at a time). -/
theorem FormSliceAtH.cons (hf : FormAtH M p f b) (hs : FormSliceAtH M (p + 24#64) fs bs)
    (hp : p.toNat + 24 * (fs.length + 1) < 2 ^ 64) : FormSliceAtH M p (f :: fs) (b ++ bs) := by
  obtain ⟨ebs, -, hl, he, rfl⟩ := hs
  refine ⟨b :: ebs, by simpa using hp, by simp [hl], fun k hk hk' => ?_, rfl⟩
  cases k with
  | zero => simpa using hf
  | succ k =>
    have := he k (by simpa using hk) (by simpa using hk')
    rw [addN, show 24 + GenF.Layouts.Form.byteSize * k = GenF.Layouts.Form.byteSize * (k + 1) by
      simp only [GenF.Layouts.Form.byteSize]; omega] at this
    simpa using this

/-- **A `Vec<Form>`'s elements are a slice** from its pointer, owning its blocks but the buffer. -/
theorem FormsAtH.slice (h : FormsAtH M a fs bs) : ∃ buf rest,
    BufH (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr))
      (24 * (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap)).toNat) buf ∧
    FormSliceAtH M (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)) fs rest ∧ bs = buf ++ rest := by
  obtain ⟨cap, ptr, buf, ebs, hc, hp, -, hle, hlt, hov, hb, hlen, he, rfl⟩ := h
  refine ⟨buf, ebs.flatten, ?_, ⟨ebs, ?_, hlen, ?_, rfl⟩, rfl⟩
  · rw [hc, hp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hb
  · rw [hp]; have := Nat.mul_le_mul_left 24 hle; simp only [GenF.Layouts.Form.byteSize] at hov ⊢; omega
  · rw [hp]; exact he

end Slice

/-! ### `Layout`'s fields -/

section LayoutFields

variable {M : MachineState} {a bc : Word} {l : Model.LayoutRust} {bs : List Hole}

theorem LayoutAtH.logMemory (h : LayoutAtH M a l bc bs) : l.logMemory < 2 ^ 64 ∧
    M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Layout.log_memory) = BitVec.ofNat 64 l.logMemory :=
  ⟨h.1, h.2.2.2.2.2.1⟩

theorem LayoutAtH.logBytecode (h : LayoutAtH M a l bc bs) : l.logBytecode < 2 ^ 64 ∧
    M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Layout.log_bytecode) = BitVec.ofNat 64 l.logBytecode :=
  ⟨h.2.1, h.2.2.2.2.2.2.1⟩

theorem LayoutAtH.bytecode (h : LayoutAtH M a l bc bs) :
    M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Layout.bytecode) = bc :=
  h.2.2.2.2.2.2.2.1

theorem LayoutAtH.stackLog (h : LayoutAtH M a l bc bs) : l.stackLog < 2 ^ 64 ∧
    M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Layout.stack_log) = BitVec.ofNat 64 l.stackLog :=
  ⟨h.2.2.1, h.2.2.2.2.2.2.2.2.1⟩

/-- **The `keccak` field**, as `KeccakShape::segments` reads it (`Keccak.Segments.shapeAt`). -/
theorem LayoutAtH.keccak (h : LayoutAtH M a l bc bs) :
    Keccak.Segments.shapeAt M (a + BitVec.ofNat 64 GenF.Layouts.Layout.keccak) = l.keccak := by
  obtain ⟨-, -, -, h4, h5, -, -, -, -, g5, g6, -⟩ := h
  unfold Keccak.Segments.shapeAt
  rw [addN, addN, g5, g6, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h4, Nat.mod_eq_of_lt h5]

theorem LayoutAtH.tables (h : LayoutAtH M a l bc bs) : ∃ b,
    VecAtH GenF.Layouts.Table.byteSize TableAtH M (a + BitVec.ofNat 64 GenF.Layouts.Layout.tables) l.tables b ∧
      b <:+: bs := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, bt, bp, bl, bc', bpl, bh, v, -, -, -, -, -, rfl⟩ := h
  exact ⟨bt, v, [], bp ++ bl ++ bc' ++ bpl ++ bh, by simp only [List.append_assoc, List.nil_append]⟩

theorem LayoutAtH.push (h : LayoutAtH M a l bc bs) : ∃ b,
    VecAtH GenF.Layouts.BusBlock.byteSize BusBlockAtH M (a + BitVec.ofNat 64 GenF.Layouts.Layout.push) l.push b ∧
      b <:+: bs := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, bt, bp, bl, bc', bpl, bh, -, v, -, -, -, -, rfl⟩ := h
  exact ⟨bp, v, bt, bl ++ bc' ++ bpl ++ bh, by simp only [List.append_assoc]⟩

theorem LayoutAtH.pull (h : LayoutAtH M a l bc bs) : ∃ b,
    VecAtH GenF.Layouts.BusBlock.byteSize BusBlockAtH M (a + BitVec.ofNat 64 GenF.Layouts.Layout.pull) l.pull b ∧
      b <:+: bs := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, bt, bp, bl, bc', bpl, bh, -, -, v, -, -, -, rfl⟩ := h
  exact ⟨bl, v, bt ++ bp, bc' ++ bpl ++ bh, by simp only [List.append_assoc]⟩

theorem LayoutAtH.count (h : LayoutAtH M a l bc bs) : ∃ b,
    VecAtH GenF.Layouts.BusBlock.byteSize BusBlockAtH M (a + BitVec.ofNat 64 GenF.Layouts.Layout.count) l.count b ∧
      b <:+: bs := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, bt, bp, bl, bc', bpl, bh, -, -, -, v, -, -, rfl⟩ := h
  exact ⟨bc', v, bt ++ bp ++ bl, bpl ++ bh, by simp only [List.append_assoc]⟩

theorem LayoutAtH.placements (h : LayoutAtH M a l bc bs) : ∃ b,
    PVecAtH GenF.Layouts.OptionPlacement.byteSize OptPlacementAtH M
      (a + BitVec.ofNat 64 GenF.Layouts.Layout.placements) l.placements b ∧ b <:+: bs := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, bt, bp, bl, bc', bpl, bh, -, -, -, -, v, -, rfl⟩ := h
  exact ⟨bpl, v, bt ++ bp ++ bl ++ bc', bh, by simp only [List.append_assoc]⟩

theorem LayoutAtH.tableLogHeights (h : LayoutAtH M a l bc bs) : ∃ b,
    UsizeVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.Layout.table_log_heights) l.tableLogHeights b ∧ b <:+: bs := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, bt, bp, bl, bc', bpl, bh, -, -, -, -, -, v, rfl⟩ := h
  exact ⟨bh, v, bt ++ bp ++ bl ++ bc' ++ bpl, [], by simp only [List.append_nil]⟩

/-- **A `Some` placement** has track F's `PlacementAtH` shape at the payload: `variables` below `2^64` and its
word, `index`. -/
theorem OptPlacementAtH.placement {q : Word} {pl : Model.PlacementRust} (h : OptPlacementAtH M q (some pl)) :
    pl.variableCount < 2 ^ 64 ∧
      M.getMem (q + BitVec.ofNat 64 GenF.Layouts.OptionPlacement.Some.f0 +
        BitVec.ofNat 64 GenF.Layouts.Placement.variables) = BitVec.ofNat 64 pl.variableCount ∧
      M.getMem (q + BitVec.ofNat 64 GenF.Layouts.OptionPlacement.Some.f0 +
        BitVec.ofNat 64 GenF.Layouts.Placement.index) = pl.index := by
  obtain ⟨-, hb, hv, hi⟩ := h
  rw [addN, addN]
  exact ⟨hb, hv, hi⟩

/-- **`layout.placements[k]` when it is `Some`**: `OptPlacementAtH.placement` at the `k`th slot of the buffer. -/
theorem LayoutAtH.placement (h : LayoutAtH M a l bc bs) {k : Nat} (hk : k < l.placements.length)
    {pl : Model.PlacementRust} (he : l.placements[k] = some pl) :
    let q := M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Layout.placements + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) +
      BitVec.ofNat 64 (GenF.Layouts.OptionPlacement.byteSize * k) +
      BitVec.ofNat 64 GenF.Layouts.OptionPlacement.Some.f0
    pl.variableCount < 2 ^ 64 ∧
      M.getMem (q + BitVec.ofNat 64 GenF.Layouts.Placement.variables) = BitVec.ofNat 64 pl.variableCount ∧
      M.getMem (q + BitVec.ofNat 64 GenF.Layouts.Placement.index) = pl.index := by
  obtain ⟨b, hv, -⟩ := h.placements
  have := hv.elem hk
  rw [he] at this
  exact this.placement

end LayoutFields

end Rv64mc.ProofF.Shared

/--
info: 'Rv64mc.ProofF.Shared.VecAtH.keep' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Shared.VecAtH.keep

/--
info: 'Rv64mc.ProofF.Shared.FormAtH.keep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Shared.FormAtH.keep

/--
info: 'Rv64mc.ProofF.Shared.FormsAtH.keep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Shared.FormsAtH.keep

/--
info: 'Rv64mc.ProofF.Shared.FormAtH.nil' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Shared.FormAtH.nil

/--
info: 'Rv64mc.ProofF.Shared.FormsAtH.nil' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Shared.FormsAtH.nil

/--
info: 'Rv64mc.ProofF.Shared.FormAtH.unique' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Shared.FormAtH.unique

/--
info: 'Rv64mc.ProofF.Shared.nodup_of_live' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Shared.nodup_of_live

/--
info: 'Rv64mc.ProofF.Shared.nodup_of_post' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Shared.nodup_of_post

/--
info: 'Rv64mc.ProofF.Shared.FormSliceAtH.of_arr' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Shared.FormSliceAtH.of_arr

/--
info: 'Rv64mc.ProofF.Shared.FormSliceAtH.cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Shared.FormSliceAtH.cons

/--
info: 'Rv64mc.ProofF.Shared.FormsAtH.slice' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Shared.FormsAtH.slice

/--
info: 'Rv64mc.ProofF.Shared.LayoutAtH.keccak' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Shared.LayoutAtH.keccak

/--
info: 'Rv64mc.ProofF.Shared.LayoutAtH.placements' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Shared.LayoutAtH.placements

/--
info: 'Rv64mc.ProofF.Shared.LayoutAtH.placement' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Shared.LayoutAtH.placement
