/-
  Rv64mcFaithful.ProofF.Shared.Repr.Vec

  **`Vec<T>` in the faithful image's memory, with the heap blocks it owns** (`waves.md` section 2.2, owned by track
  T). A `Vec` header is `(cap, ptr, len)` at `GenF.Layouts.Vec`'s offsets; its buffer holds `cap` elements of `sz`
  bytes from `ptr`, the first `len` the represented list. It owns its buffer's block (`alignSize (sz * cap)` bytes at
  `ptr`, what `RawVec` asks the allocator for) when `cap ≠ 0`, and nothing when `cap = 0` (the pointer dangles); an
  element may own blocks of its own (`Vec<Vec<E>>`), listed after the buffer's. The blocks owned are a list, so that
  a caller can name them in a live set (`live' ~ bufs ++ live.diff own`), hand them to a callee or free them.

  Elements are given by a predicate on the element's address (`ElemAt`). The plain element types (`E`, `K`, `u64`,
  `usize`, `Option<E>`) own nothing (`PVecAtH`); their predicates read `GenF.Layouts`' offsets, never a literal.

  ## Main definitions

  * `BufH`: the buffer's block, or none when the capacity is zero
  * `VecAtH`, `PVecAtH`: a `Vec` of elements owning blocks, of plain elements
  * `EAtH`, `OptEAtH`: an `E` (two `K` limbs) and an `Option<E>` at an address
  * `EVecAtH`, `KVecAtH`, `U64VecAtH`, `UsizeVecAtH`, `OptEVecAtH`

  ## Main results

  * `BufH.nil`, `VecAtH.nil`: an empty `Vec` with capacity zero owns nothing
  * `VecAtH.cap_zero`: capacity zero owns no buffer
  * `VecAtH.len_eq`, `VecAtH.header`, `PVecAtH.elem`, `PVecAtH.blocks`: the header and an element
  * `PVecAtH.nodup`: a plain `Vec`'s blocks are distinct (a nested `Vec`'s need not be: a consuming contract asks
    `bs.Nodup` in its `Pre`)
  * `BufH.eq_oldBlocks`: the buffer is the allocator's `oldBlocks`
  * `PVecAtH.keep`, `EVecAtH.keep`, `KVecAtH.keep`: kept under a frame missing the header and the blocks
-/

import Rv64mc.GenF.Layouts
import Rv64mc.Heap.Llff
import Rv64mc.CoreH.Holds
import Rv64mcFaithful.ProofF.Alloc.Hyps
import Rv64mc.Core.Repr

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Rv64mc.Heap.Llff

/-- **A buffer of `n` bytes at `ptr` owning `buf`**: no block when `n = 0`, else exactly the one block at `ptr` of
`alignSize n` bytes. -/
def BufH (ptr : Word) (n : Nat) (buf : List Hole) : Prop :=
  (n = 0 ∧ buf = []) ∨ (0 < n ∧ ∃ b : Hole, buf = [b] ∧ b.addr = ptr.toNat ∧ b.size = alignSize n)

/-- **A `Vec` header at `a` holding `xs`, owning exactly `bs`**: capacity `cap ≥ xs.length`, the buffer of
`sz * cap` bytes at `ptr` (`BufH`, its block first in `bs`), element `k` at `ptr + sz k` given by `ElemAt` with the
blocks `ebs[k]` it owns, listed after the buffer's in order. -/
def VecAtH {α : Type} (sz : Nat) (ElemAt : MachineState → Word → α → List Hole → Prop) (M : MachineState)
    (a : Word) (xs : List α) (bs : List Hole) : Prop :=
  ∃ (cap : Nat) (ptr : Word) (buf : List Hole) (ebs : List (List Hole)),
    M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 cap ∧
    M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = ptr ∧
    M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = BitVec.ofNat 64 xs.length ∧
    xs.length ≤ cap ∧ cap < 2 ^ 64 ∧ ptr.toNat + sz * cap < 2 ^ 64 ∧ BufH ptr (sz * cap) buf ∧
    ebs.length = xs.length ∧
    (∀ k (h : k < xs.length) (h' : k < ebs.length), ElemAt M (ptr + BitVec.ofNat 64 (sz * k)) xs[k] ebs[k]) ∧
    bs = buf ++ ebs.flatten

/-- **A `Vec` of plain elements**: each element owns nothing. -/
def PVecAtH {α : Type} (sz : Nat) (ElemAt : MachineState → Word → α → Prop) (M : MachineState) (a : Word)
    (xs : List α) (bs : List Hole) : Prop :=
  VecAtH sz (fun M a x eb => ElemAt M a x ∧ eb = []) M a xs bs

/-- **An `E` at `a`**: its limbs `c0`, `c1` at `GenF.Layouts.E`'s offsets. -/
def EAtH (M : MachineState) (a : Word) (e : Word × Word) : Prop :=
  M.getMem (a + BitVec.ofNat 64 GenF.Layouts.E.c0) = e.1 ∧ M.getMem (a + BitVec.ofNat 64 GenF.Layouts.E.c1) = e.2

/-- **An `Option<E>` at `a`**: the tag word (`None`'s or `Some`'s), and for `Some e` the `E` at its field. -/
def OptEAtH (M : MachineState) (a : Word) : Option (Word × Word) → Prop
  | none => M.getMem (a + BitVec.ofNat 64 GenF.Layouts.OptionE.tagOffset) =
      BitVec.ofNat 64 GenF.Layouts.OptionE.None.tag
  | some e => M.getMem (a + BitVec.ofNat 64 GenF.Layouts.OptionE.tagOffset) =
      BitVec.ofNat 64 GenF.Layouts.OptionE.Some.tag ∧ EAtH M (a + BitVec.ofNat 64 GenF.Layouts.OptionE.Some.f0) e

/-- **A `Vec<E>`**. -/
def EVecAtH (M : MachineState) (a : Word) (es : List (Word × Word)) (bs : List Hole) : Prop :=
  PVecAtH GenF.Layouts.E.byteSize EAtH M a es bs

/-- **A `Vec<K>`**: each `K` one word. -/
def KVecAtH (M : MachineState) (a : Word) (ks : List Word) (bs : List Hole) : Prop :=
  PVecAtH GenF.Layouts.K.byteSize (fun M a k => M.getMem a = k) M a ks bs

/-- A `usize`'s size: the `Vec` header's first field, the capacity, is one, so the pointer's offset
(`-Zprint-type-sizes` prints no layout of a primitive). -/
abbrev usizeBytes : Nat := GenF.Layouts.RawVecInner.ptr

/-- **A `Vec<u64>`**: each element one word (`K`'s layout: `K` is a `u64`). -/
def U64VecAtH (M : MachineState) (a : Word) (ws : List Word) (bs : List Hole) : Prop :=
  PVecAtH GenF.Layouts.K.byteSize (fun M a w => M.getMem a = w) M a ws bs

/-- **A `Vec<usize>`**, its elements as numbers below `2^64`. -/
def UsizeVecAtH (M : MachineState) (a : Word) (ns : List Nat) (bs : List Hole) : Prop :=
  PVecAtH usizeBytes (fun M a n => n < 2 ^ 64 ∧ M.getMem a = BitVec.ofNat 64 n) M a ns bs

/-- **A `Vec<Option<E>>`**. -/
def OptEVecAtH (M : MachineState) (a : Word) (os : List (Option (Word × Word))) (bs : List Hole) : Prop :=
  PVecAtH GenF.Layouts.OptionE.byteSize OptEAtH M a os bs

theorem BufH.nil (ptr : Word) : BufH ptr 0 [] := .inl ⟨rfl, rfl⟩

/-- **Capacity zero owns no buffer.** -/
theorem BufH.zero {ptr : Word} {buf : List Hole} (h : BufH ptr 0 buf) : buf = [] := by
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · omega

/-- **An empty `Vec` with capacity zero** (any dangling pointer below `2^64`) holds `[]` and owns nothing. -/
theorem VecAtH.nil {α : Type} {sz : Nat} {ElemAt : MachineState → Word → α → List Hole → Prop}
    {M : MachineState} {a : Word} (hc : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = 0#64)
    (hl : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = 0#64) : VecAtH sz ElemAt M a ([] : List α) [] :=
  ⟨0, _, [], [], hc, rfl, hl, le_refl _, by decide, by simp; exact BitVec.isLt _, by simpa using BufH.nil _, rfl,
    fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩

/-- **A `Vec` of capacity zero owns only what its elements own**: none, since it holds no element. -/
theorem VecAtH.cap_zero {α : Type} {sz : Nat} {ElemAt : MachineState → Word → α → List Hole → Prop}
    {M : MachineState} {a : Word} {xs : List α} {bs : List Hole} (h : VecAtH sz ElemAt M a xs bs)
    (hc : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = 0#64) : xs = [] ∧ bs = [] := by
  obtain ⟨cap, ptr, buf, ebs, hcap, -, -, hle, hlt, -, hbuf, hlen, -, rfl⟩ := h
  have h0 : cap = 0 := by
    rw [hc] at hcap
    have := congrArg BitVec.toNat hcap
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt hlt] at this
    exact this.symm
  subst h0
  have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
  have he : ebs = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, hx]; rfl)
  subst hx he
  have hb : buf = [] := BufH.zero (by simpa using hbuf)
  subst hb
  exact ⟨rfl, rfl⟩

/-! ## Accessors -/

section Access

variable {α : Type} {sz : Nat} {ElemAt : MachineState → Word → α → List Hole → Prop} {M : MachineState} {a : Word}
  {xs : List α} {bs : List Hole}

/-- The header's length word. -/
theorem VecAtH.len_eq (h : VecAtH sz ElemAt M a xs bs) :
    M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = BitVec.ofNat 64 xs.length := by
  obtain ⟨-, -, -, -, -, -, hl, -⟩ := h
  exact hl

/-- The header's capacity, pointer and buffer: capacity at least the length, the buffer `BufH`, without wrapping. -/
theorem VecAtH.header (h : VecAtH sz ElemAt M a xs bs) : ∃ (cap : Nat) (buf : List Hole),
    M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 cap ∧ xs.length ≤ cap ∧ cap < 2 ^ 64 ∧
      (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)).toNat + sz * cap < 2 ^ 64 ∧
      BufH (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)) (sz * cap) buf ∧ buf <+: bs := by
  obtain ⟨cap, ptr, buf, ebs, hc, hp, -, hle, hlt, hw, hb, -, -, rfl⟩ := h
  exact ⟨cap, buf, hc, hle, hlt, hp ▸ hw, hp ▸ hb, List.prefix_append _ _⟩

/-- **Element `k` of a `Vec` of plain elements**, at the header's pointer plus `sz k`. -/
theorem PVecAtH.elem {El : MachineState → Word → α → Prop} (h : PVecAtH sz El M a xs bs) {k : Nat}
    (hk : k < xs.length) :
    El M (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) + BitVec.ofNat 64 (sz * k)) xs[k] := by
  obtain ⟨cap, ptr, buf, ebs, -, hp, -, -, -, -, -, hlen, he, -⟩ := h
  exact hp ▸ (he k hk (hlen ▸ hk)).1

/-- **A plain `Vec` owns at most its buffer**: no block when the capacity is zero, else its buffer's alone. -/
theorem PVecAtH.blocks {El : MachineState → Word → α → Prop} (h : PVecAtH sz El M a xs bs) :
    ∃ buf, BufH (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)) (sz * (M.getMem (a +
      BitVec.ofNat 64 GenF.Layouts.Vec.cap)).toNat) buf ∧ bs = buf := by
  obtain ⟨cap, ptr, buf, ebs, hc, hp, -, -, hlt, -, hb, hlen, he, rfl⟩ := h
  have hebs : ebs.flatten = [] := by
    rw [List.flatten_eq_nil_iff]
    intro l hl
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
    exact (he k (hlen ▸ hk) hk).2
  refine ⟨buf, ?_, by rw [hebs, List.append_nil]⟩
  rw [hc, hp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact hb

/-- **A plain `Vec`'s blocks are distinct**: at most one. (A `Vec` whose elements own blocks need not have
distinct blocks: two inner vectors may share a buffer. A contract that frees or consumes them asks `bs.Nodup` in its
`Pre`, as `DropGlueVecVecFormDefs` does.) -/
theorem PVecAtH.nodup {El : MachineState → Word → α → Prop} (h : PVecAtH sz El M a xs bs) : bs.Nodup := by
  obtain ⟨buf, hb, rfl⟩ := h.blocks
  rcases hb with ⟨-, rfl⟩ | ⟨-, b, rfl, -, -⟩
  · exact List.nodup_nil
  · exact List.nodup_singleton b

/-- **`BufH` is the allocator's `oldBlocks`** (`Alloc/Hyps.lean`) for a positive element size: what growth, realloc
and drop free. -/
theorem BufH.eq_oldBlocks {ptr : Word} {cap sz : Nat} {buf : List Hole} (hsz : 0 < sz) (h : BufH ptr (sz * cap) buf) :
    buf = Alloc.Hyps.oldBlocks cap ptr.toNat sz := by
  unfold Alloc.Hyps.oldBlocks
  rcases h with ⟨h0, rfl⟩ | ⟨hpos, b, rfl, ha, hs⟩
  · have : cap = 0 := by rcases Nat.mul_eq_zero.1 h0 with h | h <;> omega
    simp [this]
  · have : cap ≠ 0 := by rintro rfl; simp at hpos
    cases b; simp_all

end Access

/-! ## Frames -/

section Frame

variable {α : Type} {sz : Nat} {M M' : MachineState} {a : Word} {xs : List α} {bs : List Hole}
  {W : Word → Prop}

theorem le_alignSize (n : Nat) : n ≤ alignSize n := by unfold alignSize alignUp minSize; omega

/-- **A `Vec` of plain elements kept under a frame** that misses its header's three words and its blocks' bytes,
given that each element is kept where the frame misses its `sz` bytes. -/
theorem PVecAtH.keep {El : MachineState → Word → α → Prop} (h : PVecAtH sz El M a xs bs) (hf : FrameW W M M')
    (hhdr : ¬ W (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) ∧ ¬ W (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) ∧
      ¬ W (a + BitVec.ofNat 64 GenF.Layouts.Vec.len))
    (hbs : ∀ b ∈ bs, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x)
    (hel : ∀ (p : Word) (x : α), p.toNat + sz < 2 ^ 64 → (∀ o, o < sz → ¬ W (p + BitVec.ofNat 64 o)) →
      El M p x → El M' p x) :
    PVecAtH sz El M' a xs bs := by
  obtain ⟨cap, ptr, buf, ebs, hc, hp, hl, hle, hlt, hw, hb, hlen, he, rfl⟩ := h
  refine ⟨cap, ptr, buf, ebs, (hf _ hhdr.1).trans hc, (hf _ hhdr.2.1).trans hp, (hf _ hhdr.2.2).trans hl, hle, hlt,
    hw, hb, hlen, fun k hk hk' => ⟨?_, (he k hk hk').2⟩, rfl⟩
  have hkc : sz * k + sz ≤ sz * cap := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  have hpk : (ptr + BitVec.ofNat 64 (sz * k)).toNat = ptr.toNat + sz * k := toNat_add_ofNat (by omega)
  refine hel _ _ (by omega) (fun o ho => ?_) (he k hk hk').1
  rcases hb with ⟨h0, -⟩ | ⟨-, bl, rfl, ha, hs⟩
  · exact absurd h0 (by have := Nat.mul_le_mul_left sz (show k + 1 ≤ cap by omega); rw [Nat.mul_succ] at this; omega)
  · have hx : (ptr + BitVec.ofNat 64 (sz * k) + BitVec.ofNat 64 o).toNat = ptr.toNat + sz * k + o := by
      rw [toNat_add_ofNat (by omega), hpk]
    have := le_alignSize (sz * cap)
    exact hbs bl (by simp) _ (by omega) (by omega)

/-- **A `Vec` whose elements own blocks, kept under a frame** that misses its header's three words and every block
it owns, given that each element is kept where the frame misses its `sz` bytes and its own blocks. -/
theorem VecAtH.keep {El : MachineState → Word → α → List Hole → Prop} (h : VecAtH sz El M a xs bs) (hf : FrameW W M M')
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

/-- **A `Vec<E>` kept under a frame** that misses its header and its buffer. -/
theorem EVecAtH.keep {es : List (Word × Word)} (h : EVecAtH M a es bs) (hf : FrameW W M M')
    (hhdr : ¬ W (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) ∧ ¬ W (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) ∧
      ¬ W (a + BitVec.ofNat 64 GenF.Layouts.Vec.len))
    (hbs : ∀ b ∈ bs, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x) : EVecAtH M' a es bs :=
  PVecAtH.keep h hf hhdr hbs fun _ _ _ ho he =>
    ⟨(hf _ (ho 0 (by decide))).trans he.1, (hf _ (ho 8 (by decide))).trans he.2⟩

/-- **A `Vec<K>` kept under a frame** that misses its header and its buffer. -/
theorem KVecAtH.keep {ks : List Word} (h : KVecAtH M a ks bs) (hf : FrameW W M M')
    (hhdr : ¬ W (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) ∧ ¬ W (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) ∧
      ¬ W (a + BitVec.ofNat 64 GenF.Layouts.Vec.len))
    (hbs : ∀ b ∈ bs, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x) : KVecAtH M' a ks bs :=
  PVecAtH.keep h hf hhdr hbs fun p _ _ ho he => by
    have := hf _ (ho 0 (by decide)); rw [BitVec.add_zero] at this; exact this.trans he

end Frame

end Rv64mc.ProofF.Shared

/-- info: 'Rv64mc.ProofF.Shared.VecAtH.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.VecAtH.keep
