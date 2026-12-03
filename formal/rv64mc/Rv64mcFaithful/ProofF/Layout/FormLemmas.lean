/-
  Rv64mcFaithful.ProofF.Layout.FormLemmas

  **Building `Shared/Repr/Layout.lean`'s predicates from words in memory**, for the functions that write a `Form`.

  * `usizeVecAtH_of`: a `Vec<usize>` of capacity its length, from its header's three words and its elements';
  * `formAtH_single`: a one-term `Form` (`Form::term`'s shape, `col`'s and `prod`'s result) whose terms' buffer holds
    exactly the one term and whose monomial's buffer holds exactly the monomial, owning the two buffers.

  And what a fresh block's bytes are apart from (`fresh_not_mem`, `hdr_apart`), and that a block in use meets no hole
  (`live_not_hole`); `setMem_comm`, two stores to different words commuting.

  ## Main results

  * `usizeVecAtH_of`, `formAtH_single`
  * `setMem_comm`, `fresh_not_mem`, `fresh_apart`, `live_not_hole`, `hdr_apart`
-/

import Rv64mcFaithful.ProofF.Shared.Repr.Layout
import Rv64mc.Heap.Bound

namespace Rv64mc.ProofF.Layout

open RiscvZkvm.Rv64 Rv64mc.Heap.Llff LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Shared

theorem word_add_zero (a : Word) : a + BitVec.ofNat 64 0 = a := by simp

/-- **A `Vec<usize>` of capacity its nonzero length `n`**, its buffer at `q` of `alignSize (8 n)` bytes. -/
theorem usizeVecAtH_of {M : MachineState} {a q : Word} {ms : List Nat} (hn : ms.length ≠ 0)
    (hq : q.toNat + 8 * ms.length < 2 ^ 64)
    (hc : M.getMem a = BitVec.ofNat 64 ms.length) (hp : M.getMem (a + 8#64) = q)
    (hl : M.getMem (a + 16#64) = BitVec.ofNat 64 ms.length)
    (he : ∀ k (h : k < ms.length),
      ms[k] < 2 ^ 64 ∧ M.getMem (q + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 ms[k]) :
    UsizeVecAtH M a ms [⟨q.toNat, alignSize (8 * ms.length)⟩] := by
  refine ⟨ms.length, q, [⟨q.toNat, alignSize (8 * ms.length)⟩], List.replicate ms.length [], ?_, hp, hl,
    le_refl _,
    by omega, hq, .inr ⟨by show 0 < 8 * _; omega, _, rfl, rfl, rfl⟩, by simp, fun k h _ => ⟨he k h, by simp⟩, by simp⟩
  show M.getMem (a + BitVec.ofNat 64 0) = _
  rw [word_add_zero]; exact hc

/-- **A one-term `Form` `(ms, c)` at `a`**, owning its terms' buffer at `q2` (one 40-byte term) and its monomial's
buffer at `q1` (`ms`, nonempty): from the `Form`'s header, the term's header and coefficient, and the monomial's
words. -/
theorem formAtH_single {M : MachineState} {a q2 q1 : Word} {ms : List Nat} {c : LeanVM.Parameters.E}
    {n2 n1 s1 : Nat} (hn2 : q2.toNat = n2) (hn1 : q1.toNat = n1) (hs1 : alignSize (8 * ms.length) = s1)
    (hn : ms.length ≠ 0) (hq1 : q1.toNat + 8 * ms.length < 2 ^ 64) (hq2 : q2.toNat + 40 < 2 ^ 64)
    (h0 : M.getMem a = 1#64) (h8 : M.getMem (a + 8#64) = q2) (h16 : M.getMem (a + 16#64) = 1#64)
    (t0 : M.getMem q2 = BitVec.ofNat 64 ms.length) (t8 : M.getMem (q2 + 8#64) = q1)
    (t16 : M.getMem (q2 + 16#64) = BitVec.ofNat 64 ms.length)
    (t24 : M.getMem (q2 + 24#64) = (Model.limbs c).1) (t32 : M.getMem (q2 + 32#64) = (Model.limbs c).2)
    (he : ∀ k (h : k < ms.length),
      ms[k] < 2 ^ 64 ∧ M.getMem (q1 + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 ms[k]) :
    FormAtH M a ⟨[(ms, c)]⟩ [⟨n2, 40⟩, ⟨n1, s1⟩] := by
  subst hn2 hn1 hs1
  rw [show (40 : Nat) = alignSize 40 by decide]
  have hu := usizeVecAtH_of hn hq1 t0 t8 t16 he
  refine ⟨1, q2, [⟨q2.toNat, alignSize 40⟩], [[⟨q1.toNat, alignSize (8 * ms.length)⟩]], ?_, ?_, ?_, le_refl _,
    by decide, by simpa using hq2, .inr ⟨by decide, _, rfl, rfl, rfl⟩, rfl, fun k h _ => ?_, rfl⟩
  · simpa [GenF.Layouts.Form.terms] using h0
  · simpa [GenF.Layouts.Form.terms] using h8
  · simpa [GenF.Layouts.Form.terms] using h16
  · have hk : k = 0 := by simpa using h
    subst hk
    refine ⟨?_, ?_⟩
    · simpa [GenF.Layouts.Form.terms, GenF.Layouts.VecUsizeE.f0] using hu
    · simp only [EAtH, GenF.Layouts.VecUsizeE.f1, GenF.Layouts.E.c0, GenF.Layouts.E.c1]
      simp only [List.getElem_cons_zero]
      refine ⟨?_, ?_⟩
      · simpa using t24
      · simpa [BitVec.add_assoc] using t32

/-! ## Fresh blocks and stores -/

/-- **Two stores to different words commute.** -/
theorem setMem_comm {s : MachineState} {a b v w : Word} (h : a ≠ b) :
    (s.setMem a v).setMem b w = (s.setMem b w).setMem a v := by
  unfold MachineState.setMem
  congr 1
  funext x
  by_cases hb : x = b <;> by_cases ha : x = a <;> simp_all

open Rv64mc.Heap in
/-- **A byte of a block new in `b :: lv`** is in no block of `lv`. -/
theorem fresh_not_mem {ae : AllocEnv} {g : LHeap} {b : Hole} {lv : List Hole} (hg : GhostOk ae g (b :: lv))
    (hb : b ∉ lv) {x : Nat} (hx : b.Mem x) : ∀ c ∈ lv, ¬ c.Mem x := fun c hc hcx => by
  have e := hg.2.2.1.eq_of_mem (List.mem_append_right _ (List.mem_cons_self ..))
    (List.mem_append_right _ (List.mem_cons_of_mem _ hc)) hx hcx
  rw [e] at hb
  exact hb hc

open Rv64mc.Heap in
/-- **A block new in `b :: lv` is apart from every block of `lv`.** -/
theorem fresh_apart {ae : AllocEnv} {g : LHeap} {b c : Hole} {lv : List Hole} (hg : GhostOk ae g (b :: lv))
    (hc : c ∈ lv) : b.stop ≤ c.addr ∨ c.stop ≤ b.addr :=
  (List.pairwise_cons.1 (List.pairwise_append.1 hg.2.2.1.disj).2.1).1 c hc

open Rv64mc.Heap in
/-- **A block in use meets no hole.** -/
theorem live_not_hole {ae : AllocEnv} {g : LHeap} {lv : List Hole} (hg : GhostOk ae g lv) {c : Hole} (hc : c ∈ lv)
    {x : Nat} (hx : c.Mem x) : ∀ g0 ∈ g.list.holes, ¬ g0.Mem x :=
  fun _ hg0 hm => (hg.2.2.1.hole_live hg0 hc).not_mem hm hx

open Rv64mc.Heap in
/-- **A header where `HdrH` says (owning nothing) is apart from a block new in `b :: lv`**, `lv` holding the entry's
blocks: on the stack it is above the heap, in a block in use it is in a block other than `b`. -/
theorem hdr_apart {ae : AllocEnv} {g : LHeap} {b : Hole} {lv live : List Hole} (hg : GhostOk ae g (b :: lv))
    (hb : b ∉ lv) (hl : ∀ c ∈ live, c ∈ lv) {sp : Word} {a n : Nat} (hn : 0 < n) (hs : ae.top ≤ sp.toNat)
    (hh : (sp.toNat ≤ a ∧ a + n ≤ 0xc0000000) ∨
      ∃ c ∈ live, c ∉ ([] : List Hole) ∧ c.addr ≤ a ∧ a + n ≤ c.stop) :
    a + n ≤ b.addr ∨ b.stop ≤ a := by
  have hk := hg.2.2.1.block b (List.mem_cons_self ..)
  rw [hg.2.1] at hk
  rcases hh with ⟨h1, -⟩ | ⟨c, hc, -, h1, h2⟩
  · exact .inr (by omega)
  · by_contra hne
    simp only [Hole.stop, minSize] at hne h2 hk
    have hx : b.Mem (max a b.addr) := by simp only [Hole.Mem, Hole.stop]; omega
    exact fresh_not_mem hg hb hx c (hl c hc) (by simp only [Hole.Mem, Hole.stop]; omega)

end Rv64mc.ProofF.Layout
