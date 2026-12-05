/-
  Rv64mcFaithful.ProofF.Walk.PE437S

  **The stages of `E437`'s path** (labels 437 to 476): the bus result's fields freed one by one. `PeS` is a stage:
  `Eo`'s facts, `table_rows`' buffer in `s8`, a predicate `F` of memory (the fields still to free) and the heap at
  the cut holding `Eo`'s blocks, `table_rows`' and the fields' `bs`. A free or a drop of a field moves from one
  stage to the next (`peS_free`, `peS_drop`).

  ## Main definitions

  * `PeS`

  ## Main results

  * `peS_free`, `peS_drop`, `peS_regs`, `peS_e477`
-/

import Rv64mcFaithful.ProofF.Walk.PECommon

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK)

variable {V : Ent} {L : Link} {need : Nat}

/-- **A stage of `E437`'s path**: `Eo`'s facts, `table_rows`' buffer in `s8`, the fields still to free (`F`), the
heap at the cut holding `Eo`'s blocks, `table_rows`' and the fields' `bs`. -/
structure PeS (V : Ent) (bA bR bL bH bO bs : List Hole) (F : MachineState → Prop) (lv : List Hole)
    (r : Reg → Word) (M : MachineState) : Prop where
  e : Cut.Eo V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M bA bL bH bO
  rows : BufH (r .x24) 48 bR
  f : F M
  heap : ∃ j oc, Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (bA ++ bR ++ bL ++ bH ++ bO ++ bs) j oc

/-- **A stage after a `deallocate` of a field's block `b`** (and the `used` update): the next stage, its fields
`F'` holding where the frame and the blocks still held are kept. -/
theorem peS_free (hO : Ok V L need) {bA bR bL bH bO bs bs' lv : List Hole} {F F' : MachineState → Prop}
    {b : Hole} {r regs r1 r' : Reg → Word} {M m1 : MachineState} {j oc τ : Nat} {g : LHeap}
    (h : PeS V bA bR bL bH bO bs' F lv r M)
    (hh : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (bA ++ bR ++ bL ++ bH ++ bO ++ bs') j oc)
    (hbs : bs'.Perm (bs ++ [b])) (hA : AllocAt V.env.alloc M g lv) (hτ : g.list.hi ≤ τ)
    (hbu : τ + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf j + oc)
    (h2 : regs .x2 = V.sp) (h10 : regs .x10 = 0xa0002010#64) (h11 : (regs .x11).toNat = b.addr)
    (h13 : alignSize (regs .x13).toNat = b.size)
    (hf : FrameW (Alloc.Hyps.DeallocW V.env g.list regs M) M m1)
    (hpost : Alloc.Hyps.DeallocPost g.list regs M r1 m1) (hS : V.env.Static m1) (hc : m1.code = M.code)
    (hF : ∀ M' : MachineState, (∀ y : Word, V.sp.toNat ≤ y.toNat → M'.getMem y = M.getMem y) → BK M M' bs →
      F' M')
    (r2 : r' .x2 = V.sp) (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) (e21 : r' .x21 = r .x21)
    (e8 : r' .x8 = r .x8) (e25 : r' .x25 = r .x25) (e20 : r' .x20 = r .x20) (e24 : r' .x24 = r .x24) :
    ∃ lv', PeS V bA bR bL bH bO bs F' lv' r' (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) := by
  have hp : (bA ++ bR ++ bL ++ bH ++ bO ++ bs').Perm ((bA ++ bR ++ bL ++ bH ++ bO ++ bs) ++ [b]) :=
    pe_perm fun a => by have := hbs.count_eq a; simp only [List.count_append] at this ⊢; omega
  obtain ⟨f1, ⟨lv', hh'⟩, hk, hb⟩ := pe_free hO h.e.fin hh hp hA hτ hbu h2 h10 h11 h13 hf hpost hS hc
  exact ⟨lv', pe_eo hO h.e (f1 r' r2) hk hb.left.left.left.right e26 e27 e21 e8 e25 e20, by rw [e24]; exact h.rows,
    hF _ hk hb.right, j, oc, hh'⟩

/-- **A stage after a drop of a field whose blocks `B` are a permutation of `bv`**: the next stage, `table_rows`'
buffer in the new `s8`. -/
theorem peS_drop (hO : Ok V L need) {bA bR bL bH bO bs bs' bv B lv live' : List Hole} {F F' : MachineState → Prop}
    {r rr r' : Reg → Word} {M m1 : MachineState} {j oc τ : Nat} {g g' : LHeap}
    (h : PeS V bA bR bL bH bO bs' F lv r M)
    (hh : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (bA ++ bR ++ bL ++ bH ++ bO ++ bs') j oc)
    (hbs : bs'.Perm (bs ++ bv)) (hB : B.Perm bv) (hA : AllocAt V.env.alloc M g lv) (hτ : g.list.hi ≤ τ)
    (hbu : τ + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf j + oc) (hrr : rr .x2 = V.sp)
    (hf : ∀ a, ¬ HeapW V.env lv B (fun _ _ _ => False) rr M a → m1.getMem a = M.getMem a)
    (hA1 : AllocAt V.env.alloc m1 g' live') (hrel : PostRel lv B τ 0 live')
    (hD : Drop.VecVecForm.DropPost lv B live') (hS : V.env.Static m1) (hc : m1.code = M.code)
    (hF : ∀ M' : MachineState, (∀ y : Word, V.sp.toNat ≤ y.toNat → M'.getMem y = M.getMem y) → BK M M' bs →
      F' M')
    (r2 : r' .x2 = V.sp) (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) (e21 : r' .x21 = r .x21)
    (e8 : r' .x8 = r .x8) (e25 : r' .x25 = r .x25) (e20 : r' .x20 = r .x20) (hrows : BufH (r' .x24) 48 bR) :
    ∃ lv', PeS V bA bR bL bH bO bs F' lv' r' m1 := by
  have hp : (bA ++ bR ++ bL ++ bH ++ bO ++ bs').Perm ((bA ++ bR ++ bL ++ bH ++ bO ++ bs) ++ bv) :=
    pe_perm fun a => by have := hbs.count_eq a; simp only [List.count_append] at this ⊢; omega
  obtain ⟨f1, ⟨lv', hh'⟩, hk, hb⟩ := pe_drop hO h.e.fin hh hp hB hA hτ hbu hrr hf hA1 hrel hD hS hc
  exact ⟨lv', pe_eo hO h.e (f1 r' r2) hk hb.left.left.left.right e26 e27 e21 e8 e25 e20, hrows, hF _ hk hb.right, j,
    oc, hh'⟩

/-- **A stage at another register file** with `walk`'s `sp` and the registers `Eo` and `s8` name. -/
theorem peS_regs (hO : Ok V L need) {bA bR bL bH bO bs lv : List Hole} {F : MachineState → Prop}
    {r r' : Reg → Word} {M : MachineState} (h : PeS V bA bR bL bH bO bs F lv r M)
    (r2 : r' .x2 = V.sp) (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) (e21 : r' .x21 = r .x21)
    (e8 : r' .x8 = r .x8) (e25 : r' .x25 = r .x25) (e20 : r' .x20 = r .x20) (e24 : r' .x24 = r .x24) :
    PeS V bA bR bL bH bO bs F lv r' M :=
  ⟨pe_eo hO h.e (pe_fin hO h.e.fin r2) (fun _ _ => rfl) (fun _ _ => rfl) e26 e27 e21 e8 e25 e20,
    by rw [e24]; exact h.rows, h.f, h.heap⟩

/-- **The last stage is `E477`.** -/
theorem peS_e477 {bA bR bL bH bO lv : List Hole} {F : MachineState → Prop} {r : Reg → Word} {M : MachineState}
    (h : PeS V bA bR bL bH bO [] F lv r M) :
    Cut.E477 V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ lv r M bA bR bL bH bO :=
  ⟨h.e, h.rows, by simpa using h.heap⟩

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.peS_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms peS_free

/-- info: 'Rv64mc.ProofF.Walk.peS_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms peS_drop

/-- info: 'Rv64mc.ProofF.Walk.peS_regs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms peS_regs

/-- info: 'Rv64mc.ProofF.Walk.peS_e477' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms peS_e477

end Rv64mc.ProofF.Walk
