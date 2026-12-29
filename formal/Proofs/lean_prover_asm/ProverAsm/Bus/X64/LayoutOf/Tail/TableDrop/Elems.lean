module

public import ProverAsm.Bus.X64.LayoutOf.Tail.Callees
public import ProverAsm.Bus.X64.LayoutTables.Heap
import ProverAsm.Heavy

/-!
# A `Table` as nested `Vec`s with their heap blocks

- `FormE`, `StrE`: a form and a name; `RowE`, `RowsE`: a `Vec<Form>` and a `Vec<Vec<Form>>`;
- `TabAt`: what the drop of a `Table` reads: its names, its padding's header, its pushes and its pulls;
- `tabAt_of`: it holds for a `TableAt`, with the same heap blocks in another order;
- `rows_full`: no tuple of `tablesRs` is empty. The buffer of an empty `Vec<Form>` may be any address, and the contract
  of `drop_glue::<[Form]>` asks that the slice is apart from the stack;
- `Loc`: a fact of the memory that depends only on some blocks.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Bus.X64.LayoutTables (Buf Node VecHdrAt StringAt FormAt FormsAt FormssAt FormsShape FormssShape TableAt
  TableShape formBlocks)
open ProverAsm.Bus.X64.LayoutOf.Body (Blk inRegions_append inRegions_nil off_off)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Contract.Prove.EntryImage (inRange_base)
open ProverAsm.Model.Layout.Verifier (FormRs TableRs tablesRs)

@[expose] public section

/-- A form. -/
def FormE : Elem FormRs := fun d a f hb ↦ ∃ n, FormAt d a f n ∧ hb = formBlocks n

/-- A name. -/
def StrE : Elem String := fun d a s hb ↦ ∃ b, StringAt d a b s ∧ hb = b.block 1

/-- A `Vec<Form>`. -/
abbrev RowE : Elem (List FormRs) := VecE FormE 24

/-- A `Vec<Vec<Form>>`. -/
abbrev RowsE : Elem (List (List FormRs)) := VecE RowE 24

/-- **What the drop of a `Table` reads** at `a`: the names, the capacity and the pointer of the padding, the pushes and
the pulls. -/
def TabAt (d : DataMem) (a : BitVec 64) (t : TableRs) (hb : List Blk) : Prop :=
  ∃ cp pp hc h1 h2, hb = hc ++ (bufB pp 24 cp ++ (h1 ++ h2)) ∧ VecE StrE 24 d a t.columns hc ∧ UsizeAt d (off a 24) cp ∧
    UsizeAt d (off a 32) pp.toNat ∧ RowsE d (off a 48) t.flushes.push h1 ∧ RowsE d (off a 72) t.flushes.pull h2

/-- **A fact that holds in each memory with the same bytes in the blocks `bs`**, those of the ranges `op` apart. -/
def Loc (bs op : List Blk) (Q : DataMem → Prop) : Prop :=
  ∀ d d' : DataMem, (∀ a, InRegions bs a → ¬ InRegions op a → d'.get? a = d.get? a) → Q d → Q d'

end

public section

variable {d d' : DataMem} {a p : BitVec 64} {hb : List Blk}

theorem formE_movable : Movable FormE 24 := fun _ _ _ _ _ _ ⟨n, h, e⟩ hs hx ↦ by
  subst e
  exact ⟨n, h.move hs hx, rfl⟩

theorem strE_movable : Movable StrE 24 := fun _ _ _ _ _ _ ⟨b, h, e⟩ hs hx ↦ by
  subst e
  exact ⟨b, h.move hs hx, rfl⟩

theorem rowE_movable : Movable RowE 24 := vecE_movable formE_movable

theorem rowsE_movable : Movable RowsE 24 := vecE_movable rowE_movable

/-! ## From the shapes of `LayoutTables` -/

/-- Elements one after the other, from a fact for each index. -/
theorem arrAt_of {α β : Type} {E : Elem α} {F : BitVec 64 → α → β → Prop} {bk : β → List Blk} {s : Nat}
    (h : ∀ a x y, F a x y → ∃ hb, E d a x hb ∧ hb.Perm (bk y)) : ∀ (xs : List α) (ys : List β) (a : BitVec 64),
      ys.length = xs.length → (∀ i (h : i < xs.length) (h' : i < ys.length), F (off a (s * i)) xs[i] ys[i]) →
      ∃ hb, ArrAt E s d a xs hb ∧ hb.Perm (ys.flatMap bk)
  | [], [], _, _, _ => ⟨[], rfl, .rfl⟩
  | x :: xs, y :: ys, a, hl, hf => by
    have h0 := hf 0 (Nat.succ_pos _) (Nat.succ_pos _)
    rw [Nat.mul_zero, show off a 0 = a from BitVec.add_zero a] at h0
    obtain ⟨h1, e1, p1⟩ := h _ _ _ h0
    obtain ⟨h2, e2, p2⟩ := arrAt_of h xs ys (off a s) (Nat.succ.inj hl) fun i hi hi' ↦ by
      have := hf (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hi')
      rw [off_off, show s + s * i = s * (i + 1) by rw [Nat.mul_succ, Nat.add_comm]]
      exact this
    exact ⟨h1 ++ h2, ⟨h1, h2, rfl, e1, e2⟩, by rw [List.flatMap_cons]; exact p1.append p2⟩

theorem hdr_of {b : Buf} {n : Nat} (h : VecHdrAt d a b n) : HdrAt d a b.cap b.ptr n ∧ HdrOk b.cap b.ptr n :=
  ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩

/-- A `Vec`'s heap blocks: the shapes have the buffer first. -/
theorem vecE_of {α : Type} {E : Elem α} {s : Nat} {b : Buf} {xs : List α} {h : List Blk} {ys : List Blk}
    (hv : VecHdrAt d a b xs.length) (h1 : ArrAt E s d b.ptr xs h) (h2 : h.Perm ys) :
    ∃ hb, VecE E s d a xs hb ∧ hb.Perm (b.block s ++ ys) := by
  obtain ⟨g1, g2⟩ := hdr_of hv
  exact ⟨h ++ bufB b.ptr s b.cap, ⟨b.cap, b.ptr, g1, g2, h, rfl, h1⟩,
    List.perm_append_comm.trans (h2.append_left _)⟩

theorem rowE_of {fs : List FormRs} {s : FormsShape} (h : FormsAt d a fs s) :
    ∃ hb, RowE d a fs hb ∧ hb.Perm s.blocks := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h4, h5, h6⟩ := arrAt_of (E := FormE) (F := fun a f n ↦ FormAt d a f n) (bk := formBlocks) (s := 24)
    (fun _ _ n h ↦ ⟨_, ⟨n, h, rfl⟩, .rfl⟩) fs s.forms s.buf.ptr h2 h3
  exact vecE_of h1 h5 h6

theorem rowsE_of {fss : List (List FormRs)} {s : FormssShape} (h : FormssAt d a fss s) :
    ∃ hb, RowsE d a fss hb ∧ hb.Perm s.blocks := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h4, h5, h6⟩ := arrAt_of (E := RowE) (F := fun a f n ↦ FormsAt d a f n) (bk := FormsShape.blocks) (s := 24)
    (fun _ _ _ h ↦ rowE_of h) fss s.rows s.buf.ptr h2 h3
  exact vecE_of h1 h5 h6

/-- **A table as its drop reads it.** -/
theorem tabAt_of {t : TableRs} {s : TableShape} (h : TableAt d a t s) : ∃ hb, TabAt d a t hb ∧ hb.Perm s.blocks := by
  obtain ⟨⟨h1, h2, h3⟩, h4, -, ⟨h5, h6⟩, -⟩ := h
  obtain ⟨g1, g2, g3⟩ := arrAt_of (E := StrE) (F := fun a f n ↦ StringAt d a n f) (bk := (·.block 1)) (s := 24)
    (fun _ _ b h ↦ ⟨_, ⟨b, h, rfl⟩, .rfl⟩) t.columns s.names s.columns.ptr h2 h3
  obtain ⟨hc, g4, g5⟩ := vecE_of h1 g2 g3
  obtain ⟨k1, g6, g7⟩ := rowsE_of h5
  obtain ⟨k2, g8, g9⟩ := rowsE_of h6
  rw [off_off] at g8
  have h7 := h4.2.1
  rw [off_off] at h7
  refine ⟨_, ⟨_, _, hc, k1, k2, rfl, g4, h4.1, h7, g6, g8⟩, ?_⟩
  show (hc ++ (s.padding.block 24 ++ (k1 ++ k2))).Perm _
  unfold TableShape.blocks LayoutTables.FlushesShape.blocks
  rw [List.append_assoc (_ ++ _)]
  exact g5.append (List.Perm.append_left _ (g7.append g9))

/-- **No tuple of `tables()` is empty.** -/
theorem rows_full : ∀ t ∈ tablesRs, ∀ r ∈ t.flushes.push ++ t.flushes.pull, r.length ≠ 0 := by decide +kernel

/-- The trees of forms one after the other. -/
theorem forms_of_arr : ∀ {fs : List FormRs} {a : BitVec 64} {hb : List Blk}, ArrAt FormE 24 d a fs hb →
    ∃ ns : List (Option Node), hb = ns.flatMap formBlocks ∧ ns.length = fs.length ∧
      ∀ i (h : i < fs.length) (h' : i < ns.length), FormAt d (off a (24 * i)) fs[i] ns[i]
  | [], _, _, h => ⟨[], h, rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | f :: fs, a, _, ⟨h1, h2, e1, ⟨n, h3, e2⟩, h4⟩ => by
    subst e1 e2
    obtain ⟨ns, rfl, e, h5⟩ := forms_of_arr h4
    refine ⟨n :: ns, by rw [List.flatMap_cons], congrArg Nat.succ e, fun i hi hi' ↦ ?_⟩
    match i with
    | 0 =>
      rw [Nat.mul_zero, show off a 0 = a from BitVec.add_zero a]
      exact h3
    | i + 1 =>
      have := h5 i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')
      rw [off_off, show 24 + 24 * i = 24 * (i + 1) by omega] at this
      exact this

/-! ## Facts of some blocks -/

theorem Loc.closed {bs op : List Blk} {Q : DataMem → Prop} (h : Loc bs op Q) : Loc bs [] Q :=
  fun d d' hd ↦ h d d' fun a ha _ ↦ hd a ha inRegions_nil

theorem Loc.sub {bs bs' op : List Blk} {Q : DataMem → Prop} (h : Loc bs op Q)
    (hs : ∀ a, InRegions bs a → InRegions bs' a) : Loc bs' op Q :=
  fun d d' hd ↦ h d d' fun a ha hn ↦ hd a (hs a ha) hn

/-- Under open ranges that are apart from the blocks. -/
theorem Loc.under {bs op : List Blk} {Q : DataMem → Prop} (h : Loc bs [] Q)
    (hd : ∀ a, InRegions bs a → ¬ InRegions op a) : Loc bs op Q :=
  fun d d' he ↦ h d d' fun a ha _ ↦ he a ha (hd a ha)

theorem Loc.and {bs bs' op : List Blk} {Q Q' : DataMem → Prop} (h : Loc bs op Q) (h' : Loc bs' op Q') :
    Loc (bs ++ bs') op fun d ↦ Q d ∧ Q' d :=
  fun d d' hd ⟨q, q'⟩ ↦ ⟨h d d' (fun a ha ↦ hd a (inRegions_append.mpr (.inl ha))) q,
    h' d d' (fun a ha ↦ hd a (inRegions_append.mpr (.inr ha))) q'⟩

theorem loc_true {bs op : List Blk} : Loc bs op fun _ ↦ True := fun _ _ _ _ ↦ trivial

theorem loc_buf {α : Type} {E : Elem α} {s cap : Nat} {xs : List α} (hE : Movable E s) :
    Loc hb [] fun d ↦ BufAt E s d cap p xs hb :=
  fun _ _ hd h ↦ h.move hE fun y hy ↦ hd y hy inRegions_nil

/-- **The elements from the place `i` of a buffer**, one before them open or none. -/
theorem loc_arr {α : Type} {E : Elem α} {s cap i : Nat} {xs : List α} {h op : List Blk} (hE : Movable E s)
    (hi : i + xs.length ≤ cap) (h1 : ∀ a, InRegions h a → ¬ InRegions op a)
    (h2 : ∀ j < s * xs.length, ¬ InRegions op (off p (s * i) + BitVec.ofNat 64 j)) :
    Loc (h ++ bufB p s cap) op fun d ↦ ArrAt E s d (off p (s * i)) xs h := fun d d' hd ha ↦ by
  refine ha.move hE (fun j hj ↦ hd _ (inRegions_append.mpr (.inr ?_)) (h2 j hj)) fun y hy ↦
    hd y (inRegions_append.mpr (.inl hy)) (h1 y hy)
  have hle : s * i + s * xs.length ≤ s * cap := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ hi
  have hn : 0 < cap := Nat.pos_of_ne_zero fun h ↦ by
    subst h
    omega
  refine ⟨_, mem_bufB hn, ?_⟩
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_base (by omega)

/-- One element of a buffer. -/
theorem loc_el {α : Type} {E : Elem α} {s cap i : Nat} {x : α} {h : List Blk} (hE : Movable E s) (hi : i < cap) :
    Loc (h ++ bufB p s cap) [] fun d ↦ E d (off p (s * i)) x h := fun d d' hd ha ↦ by
  refine hE _ _ _ _ _ _ ha (fun j hj ↦ hd _ (inRegions_append.mpr (.inr ?_)) inRegions_nil) fun y hy ↦
    hd y (inRegions_append.mpr (.inl hy)) inRegions_nil
  have hle : s * i + s ≤ s * cap := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hi
  refine ⟨_, mem_bufB (Nat.lt_of_le_of_lt (Nat.zero_le _) hi), ?_⟩
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_base (by omega)

theorem off_zero : off p (24 * 0) = p := BitVec.add_zero p

/-- All elements of a buffer. -/
theorem loc_arr0 {α : Type} {E : Elem α} {s cap : Nat} {xs : List α} {h : List Blk} (hE : Movable E s)
    (hi : xs.length ≤ cap) : Loc (h ++ bufB p s cap) [] fun d ↦ ArrAt E s d p xs h := by
  have := loc_arr (cap := cap) (xs := xs) (p := p) (i := 0) (h := h) (op := []) hE (by omega) (fun _ _ ↦ inRegions_nil)
    fun _ _ ↦ inRegions_nil
  rw [Nat.mul_zero, show off p 0 = p from BitVec.add_zero p] at this
  exact this

end

#guard_axioms tabAt_of
#guard_axioms rows_full
#guard_axioms forms_of_arr
#guard_axioms loc_arr

end ProverAsm.Bus.X64.LayoutOf.Tail
