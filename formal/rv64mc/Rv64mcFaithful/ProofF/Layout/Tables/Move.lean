/-
  Rv64mcFaithful.ProofF.Layout.Tables.Move

  **Values moved into the result's buffer**: a `Flushes` moves with its two headers (`flushesAtH_move`), and a
  padding buffer becomes a `Vec<E>` once its header is written (`eVecAtH_of_ebuf`); the paddings' lengths.

  ## Main results

  * `formsAtH_move`, `formVecsAtH_move`, `flushesAtH_move`, `eVecAtH_of_ebuf`, `keccakPadding_length`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.Lemmas

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout (InBlocks VecAtH.move formAtH_move)

/-- The three header words of an element of `sz ≥ 24` bytes, kept with its bytes. -/
theorem hdr3 {M M' : MachineState} {p : Word} {sz : Nat} (h24 : 24 ≤ sz) (hp : p.toNat + sz < 2 ^ 64)
    (hk : ∀ y : Word, p.toNat ≤ y.toNat → y.toNat < p.toNat + sz → M'.getMem y = M.getMem y) (o : Nat)
    (ho : o + 8 ≤ 24) : M'.getMem (p + BitVec.ofNat 64 o) = M.getMem (p + BitVec.ofNat 64 o) := by
  have e : (p + BitVec.ofNat 64 o).toNat = p.toNat + o := toNat_add_ofNat (by omega)
  exact hk _ (by omega) (by omega)

theorem formsAtH_move {M M' : MachineState} {a a' : Word} {fs : List Form} {bs : List Hole}
    (h : FormsAtH M a fs bs)
    (h0 : M'.getMem (a' + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap))
    (h8 : M'.getMem (a' + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr))
    (h16 : M'.getMem (a' + BitVec.ofNat 64 GenF.Layouts.Vec.len) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len))
    (hk : ∀ y, InBlocks bs y → M'.getMem y = M.getMem y) : FormsAtH M' a' fs bs :=
  VecAtH.move (sz := 24) (El := FormAtH) (fun M M' p _ _ he hp hw hb =>
    formAtH_congr he (fun o ho => hdr3 (le_refl _) hp hw o
    (by rcases ho with rfl | rfl | rfl <;> decide)) hb) (by decide) h h0 h8 h16 hk

theorem formVecsAtH_move {M M' : MachineState} {a a' : Word} {fss : List (List Form)} {bs : List Hole}
    (h : FormVecsAtH M a fss bs)
    (h0 : M'.getMem (a' + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap))
    (h8 : M'.getMem (a' + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr))
    (h16 : M'.getMem (a' + BitVec.ofNat 64 GenF.Layouts.Vec.len) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len))
    (hk : ∀ y, InBlocks bs y → M'.getMem y = M.getMem y) : FormVecsAtH M' a' fss bs :=
  VecAtH.move (sz := 24) (El := FormsAtH) (fun M M' p _ _ he hp hw hb =>
    formsAtH_move he (hdr3 (le_refl _) hp hw 0 (by decide))
    (hdr3 (le_refl _) hp hw 8 (by decide)) (hdr3 (le_refl _) hp hw 16 (by decide)) hb) (by decide) h h0 h8 h16 hk

/-- **A `Flushes` moves with its six header words** and its blocks. -/
theorem flushesAtH_move {M M' : MachineState} {a a' : Word} {f : Flushes} {bs : List Hole}
    (h : FlushesAtH M a f bs)
    (hw : ∀ o, o < 48 → o % 8 = 0 → M'.getMem (a' + BitVec.ofNat 64 o) = M.getMem (a + BitVec.ofNat 64 o))
    (hk : ∀ y, InBlocks bs y → M'.getMem y = M.getMem y) : FlushesAtH M' a' f bs := by
  obtain ⟨b1, b2, h1, h2, rfl⟩ := h
  have e : ∀ x : Word, ∀ o k : Nat, x + BitVec.ofNat 64 o + BitVec.ofNat 64 k = x + BitVec.ofNat 64 (o + k) :=
    fun x o k => addN x o k
  refine ⟨b1, b2, formVecsAtH_move h1 ?_ ?_ ?_ fun y hy => hk y ?_, formVecsAtH_move h2 ?_ ?_ ?_ fun y hy => hk y ?_,
    rfl⟩
  all_goals first
    | (simp only [GenF.Layouts.Flushes.push, GenF.Layouts.Flushes.pull, GenF.Layouts.Vec.cap,
        GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, e]; exact hw _ (by decide) (by decide))
    | (obtain ⟨c, hc, hm⟩ := hy; exact ⟨c, by simp [hc], hm⟩)

/-- **A padding buffer is a `Vec<E>`** once its header (capacity and length its length) is written. -/
theorem eVecAtH_of_ebuf {M M' : MachineState} {p a : Word} {es : List (Word × Word)} {bs : List Hole}
    (h : EBufH M p es bs) (hn : es.length < 2 ^ 64)
    (hc : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 es.length)
    (hp : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = p)
    (hl : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = BitVec.ofNat 64 es.length)
    (hk : ∀ y, InBlocks bs y → M'.getMem y = M.getMem y) : EVecAtH M' a es bs := by
  obtain ⟨hov, hbuf, hel⟩ := h
  refine ⟨es.length, p, bs, List.replicate es.length [], hc, hp, hl, le_refl _, hn, hov, hbuf, by simp,
    fun k hk1 _ => ⟨?_, by simp⟩, by simp⟩
  obtain ⟨e0, e1⟩ := hel k hk1
  rcases hbuf with ⟨h0, -⟩ | ⟨-, c, rfl, hca, hcs⟩
  · simp only [GenF.Layouts.E.byteSize] at h0; omega
  have hal := le_alignSize' (GenF.Layouts.E.byteSize * es.length)
  simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1] at *
  have hpk : (p + BitVec.ofNat 64 (16 * k)).toNat = p.toNat + 16 * k := toNat_add_ofNat (by omega)
  have kw : ∀ o, o < 16 → M'.getMem (p + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 o) =
      M.getMem (p + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 o) := fun o ho => by
    have e : (p + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 o).toNat = p.toNat + 16 * k + o := by
      rw [toNat_add_ofNat (by omega), hpk]
    exact hk _ ⟨c, List.mem_singleton_self _, by simp only [Hole.Mem, Hole.stop, hca, hcs]; omega⟩
  exact ⟨(kw 0 (by decide)).trans e0, (kw 8 (by decide)).trans e1⟩

theorem foldl_set_length {α : Type} (xs : List Nat) (i : Nat → Nat) (v : Nat → α) (l : List α) :
    (xs.foldl (fun pad lane => pad.set (i lane) (v lane)) l).length = l.length := by
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, ih, List.length_set]

theorem keccakPadding_length : keccakPaddingRust.length = 92 := by
  unfold keccakPaddingRust
  rw [foldl_set_length]; rfl

end Rv64mc.ProofF.Layout.Tables
