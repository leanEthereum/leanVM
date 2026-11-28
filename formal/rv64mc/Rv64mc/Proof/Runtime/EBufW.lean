/-
  Rv64mc.Proof.Runtime.EBufW

  A buffer of `E`s that a function changes in place (`EListAt m a es`, element `k`'s limbs at `a + 16 k` and
  `a + 16 k + 8`), carried through what the function does to it: a store of one element's two limbs gives the list
  with that element replaced (`store`), a store just past the end appends (`push`); a callee's frame keeps it when
  the buffer is the caller's (`Env.Owned`: allocated before, or in a frame at or above the callee's stack pointer)
  and outside the callee's `out` (`frame`);
  reads of its elements (`get0`, `get1`) and of a prefix (`take`); a copy byte by byte, as `memcpy`'s
  postcondition states it, of an aligned buffer to an aligned destination (`of_copy`). The addresses are
  hypotheses on `toNat`, the form the executor's address terms reduce to.

  ## Main results

  * `get0`, `get1`, `store`, `push`, `nil`, `take`, `frame`, `of_copy`
-/

import Rv64mc.Core.Repr
import Rv64mc.Proof.Transcript.Bytes

namespace Rv64mc.Proof.Runtime.EBufW

open RiscvZkvm.Rv64

variable {m M : MachineState} {a : Word} {es : List (Word × Word)}

theorem addr_c0 (h : EListAt m a es) {k : Nat} (hk : k < es.length) :
    (a + BitVec.ofNat 64 (Layouts.E.byteSize * k) + BitVec.ofNat 64 Layouts.E.c0).toNat = a.toNat + 16 * k := by
  have := h.1
  simp only [Layouts.E.byteSize, Layouts.E.c0, BitVec.add_zero] at *
  rw [toNat_add_ofNat (by omega)]

theorem addr_c1 (h : EListAt m a es) {k : Nat} (hk : k < es.length) :
    (a + BitVec.ofNat 64 (Layouts.E.byteSize * k) + BitVec.ofNat 64 Layouts.E.c1).toNat = a.toNat + 16 * k + 8 := by
  have := h.1
  simp only [Layouts.E.byteSize, Layouts.E.c1] at *
  rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]

/-- Element `k`'s first limb, at any address `a + 16 k`. -/
theorem get0 (h : EListAt m a es) {k : Nat} (hk : k < es.length) {b : Word} (hb : b.toNat = a.toNat + 16 * k) :
    m.getMem b = es[k].1 := by
  have e : b = a + BitVec.ofNat 64 (Layouts.E.byteSize * k) + BitVec.ofNat 64 Layouts.E.c0 :=
    BitVec.eq_of_toNat_eq (by rw [addr_c0 h hk, hb])
  rw [e]; exact (h.2 k hk).1

/-- Element `k`'s second limb, at any address `a + 16 k + 8`. -/
theorem get1 (h : EListAt m a es) {k : Nat} (hk : k < es.length) {b : Word}
    (hb : b.toNat = a.toNat + 16 * k + 8) : m.getMem b = es[k].2 := by
  have e : b = a + BitVec.ofNat 64 (Layouts.E.byteSize * k) + BitVec.ofNat 64 Layouts.E.c1 :=
    BitVec.eq_of_toNat_eq (by rw [addr_c1 h hk, hb])
  rw [e]; exact (h.2 k hk).2

/-- **A store of element `i`'s two limbs** replaces it. -/
theorem store (h : EListAt m a es) {i : Nat} (hi : i < es.length) (v : Word × Word) {b0 b1 : Word}
    (h0 : b0.toNat = a.toNat + 16 * i) (h1 : b1.toNat = a.toNat + 16 * i + 8) :
    EListAt ((m.setMem b0 v.1).setMem b1 v.2) a (es.set i v) := by
  refine ⟨by rw [List.length_set]; exact h.1, fun k hk => ?_⟩
  rw [List.length_set] at hk
  have c0 := addr_c0 h hk
  have c1 := addr_c1 h hk
  by_cases hki : k = i
  · subst hki
    rw [List.getElem_set_self]
    refine ⟨?_, ?_⟩
    · rw [MachineState.getMem_setMem_ne (fun e => by rw [e] at c0; omega)]
      rw [show a + BitVec.ofNat 64 (Layouts.E.byteSize * k) + BitVec.ofNat 64 Layouts.E.c0 = b0 from
        BitVec.eq_of_toNat_eq (by rw [c0, h0])]
      exact MachineState.getMem_setMem_eq
    · rw [show a + BitVec.ofNat 64 (Layouts.E.byteSize * k) + BitVec.ofNat 64 Layouts.E.c1 = b1 from
        BitVec.eq_of_toNat_eq (by rw [c1, h1])]
      exact MachineState.getMem_setMem_eq
  · rw [List.getElem_set_ne (Ne.symm hki)]
    have hlt := h.1
    simp only [Layouts.E.byteSize] at hlt
    have hne : ∀ n, n < 16 → a.toNat + 16 * k + n ≠ a.toNat + 16 * i ∧ a.toNat + 16 * k + n ≠ a.toNat + 16 * i + 8 :=
      fun n hn => by
        rcases Nat.lt_or_gt_of_ne hki with hl | hl <;> constructor <;> omega
    refine ⟨?_, ?_⟩
    · rw [MachineState.getMem_setMem_ne (fun e => by rw [e] at c0; exact (hne 0 (by decide)).2 (by omega)),
        MachineState.getMem_setMem_ne (fun e => by rw [e] at c0; exact (hne 0 (by decide)).1 (by omega))]
      exact (h.2 k hk).1
    · rw [MachineState.getMem_setMem_ne (fun e => by rw [e] at c1; exact (hne 8 (by decide)).2 (by omega)),
        MachineState.getMem_setMem_ne (fun e => by rw [e] at c1; exact (hne 8 (by decide)).1 (by omega))]
      exact (h.2 k hk).2

/-- **A store of two limbs just past the end** appends the element. -/
theorem push (h : EListAt m a es) (v : Word × Word) {b0 b1 : Word} (h0 : b0.toNat = a.toNat + 16 * es.length)
    (h1 : b1.toNat = a.toNat + 16 * es.length + 8) (hn : a.toNat + 16 * (es.length + 1) < 2 ^ 64) :
    EListAt ((m.setMem b0 v.1).setMem b1 v.2) a (es ++ [v]) := by
  refine ⟨by simp only [List.length_append, List.length_singleton, Layouts.E.byteSize]; omega, fun k hk => ?_⟩
  simp only [List.length_append, List.length_singleton] at hk
  have c0 : (a + BitVec.ofNat 64 (Layouts.E.byteSize * k) + BitVec.ofNat 64 Layouts.E.c0).toNat = a.toNat + 16 * k := by
    simp only [Layouts.E.byteSize, Layouts.E.c0, BitVec.add_zero]; rw [toNat_add_ofNat (by omega)]
  have c1 : (a + BitVec.ofNat 64 (Layouts.E.byteSize * k) + BitVec.ofNat 64 Layouts.E.c1).toNat =
      a.toNat + 16 * k + 8 := by
    simp only [Layouts.E.byteSize, Layouts.E.c1]
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  by_cases hkl : k = es.length
  · subst hkl
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    refine ⟨?_, ?_⟩
    · rw [MachineState.getMem_setMem_ne (fun e => by rw [e] at c0; omega),
        show a + BitVec.ofNat 64 (Layouts.E.byteSize * es.length) + BitVec.ofNat 64 Layouts.E.c0 = b0 from
          BitVec.eq_of_toNat_eq (by rw [c0, h0])]
      exact MachineState.getMem_setMem_eq
    · rw [show a + BitVec.ofNat 64 (Layouts.E.byteSize * es.length) + BitVec.ofNat 64 Layouts.E.c1 = b1 from
        BitVec.eq_of_toNat_eq (by rw [c1, h1])]
      exact MachineState.getMem_setMem_eq
  · have hk' : k < es.length := by omega
    rw [List.getElem_append_left hk']
    refine ⟨?_, ?_⟩
    · rw [MachineState.getMem_setMem_ne (fun e => by rw [e] at c0; omega),
        MachineState.getMem_setMem_ne (fun e => by rw [e] at c0; omega)]
      exact (h.2 k hk').1
    · rw [MachineState.getMem_setMem_ne (fun e => by rw [e] at c1; omega),
        MachineState.getMem_setMem_ne (fun e => by rw [e] at c1; omega)]
      exact (h.2 k hk').2

/-- An empty buffer, anywhere. -/
theorem nil (h : a.toNat < 2 ^ 64) : EListAt m a [] :=
  ⟨by simpa using h, fun _ hk => absurd hk (by simp)⟩

/-- A prefix of the buffer. -/
theorem take (h : EListAt m a es) (n : Nat) : EListAt m a (es.take n) := by
  refine ⟨by have := h.1; simp only [List.length_take, Layouts.E.byteSize] at *; omega, fun k hk => ?_⟩
  rw [List.getElem_take]
  exact h.2 k (by simp only [List.length_take] at hk; omega)

/-- **A callee's frame keeps the caller's buffer**: allocated before or at or above the callee's stack pointer
    (`Env.Owned`), outside the callee's `out`. -/
theorem frame {env : Env} {top : Word} {out : Word → Prop} (h : EListAt m a es) (hf : env.Frame top out m M)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (ho : env.Owned m top a (Layouts.E.byteSize * es.length))
    (hout : ∀ b, InRange a (Layouts.E.byteSize * es.length) b → ¬ out b) : EListAt M a es := by
  refine h.keep ?_
  rcases ho.1 with hl | hl
  · exact hf.keeps_live hnx hl hout
  · exact hf.keeps_above hlim hl hout

/-- **A buffer copied byte by byte** (`memcpy`'s postcondition) to an aligned destination, from an aligned source. -/
theorem of_copy {dst : Word} (h : EListAt m a es) (hd : dst.toNat % 8 = 0) (hs : a.toNat % 8 = 0)
    (hdn : dst.toNat + 16 * es.length < 2 ^ 64)
    (hc : ∀ k, k < 16 * es.length → M.getByte (dst + BitVec.ofNat 64 k) = m.getByte (a + BitVec.ofNat 64 k)) :
    EListAt M dst es := by
  have hsn := h.1
  simp only [Layouts.E.byteSize] at hsn
  refine ⟨by simp only [Layouts.E.byteSize]; omega, fun j hj => ?_⟩
  have e : ∀ (b : Word), b.toNat + 16 * es.length < 2 ^ 64 → ∀ o k, o + k < 16 →
      b + BitVec.ofNat 64 (Layouts.E.byteSize * j) + BitVec.ofNat 64 o + BitVec.ofNat 64 k =
        b + BitVec.ofNat 64 (16 * j + o + k) := fun b _ o k _ => by
    simp only [Layouts.E.byteSize]
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc]
  have hal : ∀ (b : Word), b.toNat % 8 = 0 → b.toNat + 16 * es.length < 2 ^ 64 → ∀ o, o = 0 ∨ o = 8 →
      (b + BitVec.ofNat 64 (Layouts.E.byteSize * j) + BitVec.ofNat 64 o).toNat % 8 = 0 := fun b hb hbn o ho => by
    simp only [Layouts.E.byteSize]
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
    omega
  obtain ⟨h0, h8⟩ := h.2 j hj
  refine ⟨?_, ?_⟩
  · rw [← h0]
    refine Transcript.getMem_of_bytes (hal dst hd hdn _ (.inl rfl)) (hal a hs hsn _ (.inl rfl)) fun k hk => ?_
    rw [e dst hdn _ _ (by simp only [Layouts.E.c0]; omega), e a hsn _ _ (by simp only [Layouts.E.c0]; omega)]
    exact hc _ (by simp only [Layouts.E.c0]; omega)
  · rw [← h8]
    refine Transcript.getMem_of_bytes (hal dst hd hdn _ (.inr rfl)) (hal a hs hsn _ (.inr rfl)) fun k hk => ?_
    rw [e dst hdn _ _ (by simp only [Layouts.E.c1]; omega), e a hsn _ _ (by simp only [Layouts.E.c1]; omega)]
    exact hc _ (by simp only [Layouts.E.c1]; omega)

end Rv64mc.Proof.Runtime.EBufW
