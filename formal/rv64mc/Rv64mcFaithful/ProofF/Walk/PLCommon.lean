/-
  Rv64mcFaithful.ProofF.Walk.PLCommon

  **What the late `Err` ladder's parts share** (labels 1053 to 1137): `Late`, the late ladder's registers and the OOD
  point kept by a step that keeps the frame and the blocks they name (`pl_late`, `pl_regs`, `pl_ood`), and the stages
  of `E1079`'s path. `PlS` is a stage: `ErrFin`, `LateRegs`, the frame words and buffers that outlive the path (the
  announced buffer, `table_rows`', the halves', the layout, the OOD point, the pointers' copies), a predicate `F` of
  memory (the values still to drop) and the heap at the cut holding those buffers' blocks and the values' `bs`. A free
  or a drop moves from one stage to the next (`plS_free`, `plS_drop`).

  ## Main definitions

  * `PlS`

  ## Main results

  * `pl_bk`, `pl_late`, `pl_regs`, `pl_ood`
  * `plS_move`, `plS_regs`, `plS_mono`, `plS_free`, `plS_drop`
-/

import Rv64mcFaithful.ProofF.Walk.PECommon
import Rv64mcFaithful.ProofF.Walk.P8Common

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK layout_move evec_move formVecs_move)

variable {V : Ent} {L : Link} {need : Nat}

/-- `BK` of fewer blocks. -/
theorem pl_bk {M M' : MachineState} {bs bs' : List Hole} (h : BK M M' bs) (hs : ∀ b ∈ bs', b ∈ bs) :
    BK M M' bs' :=
  fun y ⟨b, hb, hm⟩ => h y ⟨b, hs b hb, hm⟩

/-- **`Late` after a step** keeping every word at or above `sp` and inside the blocks it names, with `ErrFin` at the
new state. -/
theorem pl_late (hO : Ok V L need) {k : Cut.Bk} {r r' : Reg → Word} {M M' : MachineState}
    (h : Cut.Late V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M k)
    (hfin : Cut.ErrFin V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r' M')
    (hk : ∀ y : Word, V.sp.toNat ≤ y.toNat → M'.getMem y = M.getMem y) (hb : BK M M' (k.toM ++ k.bC)) :
    Cut.Late V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r' M' k := by
  obtain ⟨-, hal, hpt, hann, hrows, hhv, ⟨l, hlay⟩, ⟨bus, b2, b3, b4, b5, h2, h3, h4, h5, he⟩, ⟨xs, hxi⟩,
    ⟨evs, hevs⟩, ⟨cs, hcl⟩⟩ := h
  have ks : ∀ o, o < 0x620 → M'.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o) := fun o ho => pe_sl hO hk ho
  have wk : ∀ o n, o + n < 0x620 → WK M M' (Cut.sl V.R0 o) (Cut.sl V.R0 o) n := fun o n h => pe_wk hO hk h
  have bsub : ∀ bs : List Hole, (∀ b ∈ bs, b ∈ k.toM ++ k.bC) → BK M M' bs := fun bs hs => pl_bk hb hs
  refine ⟨hfin, ⟨(ks 0xe8 (by decide)).trans hal.1, (ks 0xf0 (by decide)).trans hal.2⟩, ?_,
    by rw [ks 0x50 (by decide), ks 0x48 (by decide)]; exact hann, by rw [ks 0x88 (by decide)]; exact hrows,
    by rw [ks 0x58 (by decide), ks 0xa8 (by decide)]; exact hhv,
    ⟨l, layout_move hlay (wk _ _ (by decide)) (bsub _ fun b hb => by simp [hb])⟩,
    ⟨bus, b2, b3, b4, b5, evec_move h2 (wk _ _ (by decide)) (bsub _ fun b hb => by simp [he, hb]),
      evec_move h3 (wk _ _ (by decide)) (bsub _ fun b hb => by simp [he, hb]),
      formVecs_move h4 (wk _ _ (by decide)) (bsub _ fun b hb => by simp [he, hb]),
      evec_move h5 (wk _ _ (by decide)) (bsub _ fun b hb => by simp [he, hb]), he⟩,
    ⟨xs, evec_move hxi (wk _ _ (by decide)) (bsub _ fun b hb => by simp [hb])⟩,
    ⟨evs, rows_move6 hevs (wk _ _ (by decide)) (bsub _ fun b hb => by simp [hb])⟩,
    ⟨cs, claims_keep8 hcl (ks 0x328 (by decide)) ?_ ?_ (bsub _ fun b hb => by simp [hb])⟩⟩
  · rw [ks 0x40 (by decide), ks 0x2e8 (by decide), ks 0x60 (by decide), ks 0x2b8 (by decide),
      ks 0x68 (by decide), ks 0x300 (by decide)]
    exact hpt
  · rw [Cut.sl, BitVec.add_assoc]; exact ks 0x330 (by decide)
  · rw [Cut.sl, BitVec.add_assoc]; exact ks 0x338 (by decide)

/-- **The late ladder's registers after a step** keeping every word at or above `sp` and the registers they name. -/
theorem pl_regs (hO : Ok V L need) {r r' : Reg → Word} {M M' : MachineState}
    (h : Cut.LateRegs V.env V.R0 r M) (hk : ∀ y : Word, V.sp.toNat ≤ y.toNat → M'.getMem y = M.getMem y)
    (e20 : r' .x20 = r .x20) (e25 : r' .x25 = r .x25) (e21 : r' .x21 = r .x21) (e24 : r' .x24 = r .x24)
    (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) (e8 : r' .x8 = r .x8) :
    Cut.LateRegs V.env V.R0 r' M' := by
  obtain ⟨h20, h25, h21, h24, h26, h27, h8⟩ := h
  refine ⟨e20.trans h20, e25.trans h25, ?_, ?_, ?_, ?_, e8.trans h8⟩
  · rw [e21, h21, pe_sl hO hk (by decide)]
  · rw [e24, h24, pe_sl hO hk (by decide)]
  · rw [e26, h26, pe_sl hO hk (by decide)]
  · rw [e27, h27, pe_sl hO hk (by decide)]

/-- **The OOD point's disjunction after a step** keeping every word at or above `sp` and `s2`. -/
theorem pl_ood (hO : Ok V L need) {bO : List Hole} {r r' : Reg → Word} {M M' : MachineState}
    (h : (r .x18 = 1#64 ∧ ∃ c, M.getMem (Cut.sl V.R0 0xa0) = BitVec.ofNat 64 c ∧ c < 2 ^ 60 ∧
      BufH (M.getMem (Cut.sl V.R0 0x98)) (16 * c) bO) ∨ (r .x18 = 0#64 ∧ bO = []))
    (hk : ∀ y : Word, V.sp.toNat ≤ y.toNat → M'.getMem y = M.getMem y) (e18 : r' .x18 = r .x18) :
    (r' .x18 = 1#64 ∧ ∃ c, M'.getMem (Cut.sl V.R0 0xa0) = BitVec.ofNat 64 c ∧ c < 2 ^ 60 ∧
      BufH (M'.getMem (Cut.sl V.R0 0x98)) (16 * c) bO) ∨ (r' .x18 = 0#64 ∧ bO = []) := by
  rw [e18, pe_sl hO hk (by decide), pe_sl hO hk (by decide)]
  exact h

/-- **A stage of `E1079`'s path**: `ErrFin`, `LateRegs`, the buffers that outlive the path and the pointers' copies,
the values still to drop (`F`), the heap at the cut holding the buffers' blocks and the values' `bs`. -/
structure PlS (V : Ent) (k : Cut.Bk) (bs : List Hole) (F : MachineState → Prop) (lv : List Hole)
    (r : Reg → Word) (M : MachineState) : Prop where
  fin : Cut.ErrFin V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M
  rg : Cut.LateRegs V.env V.R0 r M
  ptrs : M.getMem (Cut.sl V.R0 0x40) = M.getMem (Cut.sl V.R0 0x2e8) ∧
    M.getMem (Cut.sl V.R0 0x60) = M.getMem (Cut.sl V.R0 0x2b8) ∧
    M.getMem (Cut.sl V.R0 0x68) = M.getMem (Cut.sl V.R0 0x300)
  ann : Cut.AnnBuf (M.getMem (Cut.sl V.R0 0x50)) (M.getMem (Cut.sl V.R0 0x48)) k.bA
  rows : BufH (M.getMem (Cut.sl V.R0 0x88)) 48 k.bR
  halves : Cut.HalvesBuf (M.getMem (Cut.sl V.R0 0x58)) (M.getMem (Cut.sl V.R0 0xa8)) k.bH
  layout : ∃ l, Cut.LayAt V.R0 M l k.bL
  ood : (r .x18 = 1#64 ∧ ∃ c, M.getMem (Cut.sl V.R0 0xa0) = BitVec.ofNat 64 c ∧ c < 2 ^ 60 ∧
    BufH (M.getMem (Cut.sl V.R0 0x98)) (16 * c) k.bO) ∨ (r .x18 = 0#64 ∧ k.bO = [])
  f : F M
  heap : ∃ j oc, Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bO ++ bs) j oc

/-- **A stage after a step** keeping every word at or above `sp`, the layout's blocks and the registers `PlS`
names, with `ErrFin` and the heap at the new state. -/
theorem plS_move (hO : Ok V L need) {k : Cut.Bk} {bs bs' lv lv' : List Hole} {F F' : MachineState → Prop}
    {r r' : Reg → Word} {M M' : MachineState} (h : PlS V k bs' F lv r M)
    (hfin : Cut.ErrFin V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r' M')
    (hk : ∀ y : Word, V.sp.toNat ≤ y.toNat → M'.getMem y = M.getMem y) (hbL : BK M M' k.bL)
    (hh : ∃ j oc,
      Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv' M' (k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bO ++ bs) j oc)
    (hF : F' M') (e18 : r' .x18 = r .x18) (e20 : r' .x20 = r .x20) (e25 : r' .x25 = r .x25)
    (e21 : r' .x21 = r .x21) (e24 : r' .x24 = r .x24) (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27)
    (e8 : r' .x8 = r .x8) :
    PlS V k bs F' lv' r' M' := by
  obtain ⟨-, hrg, hpt, hann, hrows, hhv, ⟨l, hlay⟩, hood, -, -⟩ := h
  have ks : ∀ o, o < 0x620 → M'.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o) := fun o ho => pe_sl hO hk ho
  refine ⟨hfin, pl_regs hO hrg hk e20 e25 e21 e24 e26 e27 e8, ?_,
    by rw [ks 0x50 (by decide), ks 0x48 (by decide)]; exact hann, by rw [ks 0x88 (by decide)]; exact hrows,
    by rw [ks 0x58 (by decide), ks 0xa8 (by decide)]; exact hhv,
    ⟨l, layout_move hlay (pe_wk hO hk (by decide)) hbL⟩, pl_ood hO hood hk e18, hF, hh⟩
  rw [ks 0x40 (by decide), ks 0x2e8 (by decide), ks 0x60 (by decide), ks 0x2b8 (by decide),
    ks 0x68 (by decide), ks 0x300 (by decide)]
  exact hpt

/-- **A stage at another register file** with `walk`'s `sp` and the registers `PlS` names. -/
theorem plS_regs (hO : Ok V L need) {k : Cut.Bk} {bs lv : List Hole} {F : MachineState → Prop}
    {r r' : Reg → Word} {M : MachineState} (h : PlS V k bs F lv r M) (r2 : r' .x2 = V.sp)
    (e18 : r' .x18 = r .x18) (e20 : r' .x20 = r .x20) (e25 : r' .x25 = r .x25)
    (e21 : r' .x21 = r .x21) (e24 : r' .x24 = r .x24) (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27)
    (e8 : r' .x8 = r .x8) :
    PlS V k bs F lv r' M :=
  plS_move hO h (pe_fin hO h.fin r2) (fun _ _ => rfl) (fun _ _ => rfl) h.heap h.f e18 e20 e25 e21 e24 e26 e27 e8

/-- **A stage with fewer blocks or weaker values.** -/
theorem plS_mono {k : Cut.Bk} {bs bs' lv : List Hole} {F F' : MachineState → Prop} {r : Reg → Word}
    {M : MachineState} (h : PlS V k bs F lv r M) (hb : bs.Perm bs') (hF : F M → F' M) :
    PlS V k bs' F' lv r M :=
  ⟨h.fin, h.rg, h.ptrs, h.ann, h.rows, h.halves, h.layout, h.ood, hF h.f, by
    obtain ⟨j, oc, hh⟩ := h.heap
    exact ⟨j, oc, heapAt_perm6 hh (hb.append_left _)⟩⟩

/-- **A stage after a `deallocate` of a value's block `b`** (and the `used` update): the next stage, its values `F'`
holding where the frame and the blocks still held are kept. -/
theorem plS_free (hO : Ok V L need) {k : Cut.Bk} {bs bs' lv : List Hole} {F F' : MachineState → Prop}
    {b : Hole} {r regs r1 r' : Reg → Word} {M m1 : MachineState} {j oc τ : Nat} {g : LHeap}
    (h : PlS V k bs' F lv r M)
    (hh : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bO ++ bs') j oc)
    (hbs : bs'.Perm (bs ++ [b])) (hA : AllocAt V.env.alloc M g lv) (hτ : g.list.hi ≤ τ)
    (hbu : τ + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf j + oc)
    (h2 : regs .x2 = V.sp) (h10 : regs .x10 = 0xa0002010#64) (h11 : (regs .x11).toNat = b.addr)
    (h13 : alignSize (regs .x13).toNat = b.size)
    (hf : FrameW (Alloc.Hyps.DeallocW V.env g.list regs M) M m1)
    (hpost : Alloc.Hyps.DeallocPost g.list regs M r1 m1) (hS : V.env.Static m1) (hc : m1.code = M.code)
    (hF : ∀ M' : MachineState, (∀ y : Word, V.sp.toNat ≤ y.toNat → M'.getMem y = M.getMem y) → BK M M' bs →
      F' M')
    (r2 : r' .x2 = V.sp) (e18 : r' .x18 = r .x18) (e20 : r' .x20 = r .x20) (e25 : r' .x25 = r .x25)
    (e21 : r' .x21 = r .x21) (e24 : r' .x24 = r .x24) (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27)
    (e8 : r' .x8 = r .x8) :
    ∃ lv', PlS V k bs F' lv' r' (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) := by
  have hp : (k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bO ++ bs').Perm
      ((k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bO ++ bs) ++ [b]) :=
    pe_perm fun a => by have := hbs.count_eq a; simp only [List.count_append] at this ⊢; omega
  obtain ⟨f1, ⟨lv', hh'⟩, hk, hb⟩ := pe_free hO h.fin hh hp hA hτ hbu h2 h10 h11 h13 hf hpost hS hc
  exact ⟨lv', plS_move hO h (f1 r' r2) hk hb.left.left.left.right ⟨j, oc, hh'⟩ (hF _ hk hb.right) e18 e20 e25 e21
    e24 e26 e27 e8⟩

/-- **A stage after a drop of a value whose blocks `B` are a permutation of `bv`**: the next stage. -/
theorem plS_drop (hO : Ok V L need) {k : Cut.Bk} {bs bs' bv B lv live' : List Hole} {F F' : MachineState → Prop}
    {r rr r' : Reg → Word} {M m1 : MachineState} {j oc τ : Nat} {g g' : LHeap}
    (h : PlS V k bs' F lv r M)
    (hh : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bO ++ bs') j oc)
    (hbs : bs'.Perm (bs ++ bv)) (hB : B.Perm bv) (hA : AllocAt V.env.alloc M g lv) (hτ : g.list.hi ≤ τ)
    (hbu : τ + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf j + oc) (hrr : rr .x2 = V.sp)
    (hf : ∀ a, ¬ HeapW V.env lv B (fun _ _ _ => False) rr M a → m1.getMem a = M.getMem a)
    (hA1 : AllocAt V.env.alloc m1 g' live') (hrel : PostRel lv B τ 0 live')
    (hD : Drop.VecVecForm.DropPost lv B live') (hS : V.env.Static m1) (hc : m1.code = M.code)
    (hF : ∀ M' : MachineState, (∀ y : Word, V.sp.toNat ≤ y.toNat → M'.getMem y = M.getMem y) → BK M M' bs →
      F' M')
    (r2 : r' .x2 = V.sp) (e18 : r' .x18 = r .x18) (e20 : r' .x20 = r .x20) (e25 : r' .x25 = r .x25)
    (e21 : r' .x21 = r .x21) (e24 : r' .x24 = r .x24) (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27)
    (e8 : r' .x8 = r .x8) :
    ∃ lv', PlS V k bs F' lv' r' m1 := by
  have hp : (k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bO ++ bs').Perm
      ((k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bO ++ bs) ++ bv) :=
    pe_perm fun a => by have := hbs.count_eq a; simp only [List.count_append] at this ⊢; omega
  obtain ⟨f1, ⟨lv', hh'⟩, hk, hb⟩ := pe_drop hO h.fin hh hp hB hA hτ hbu hrr hf hA1 hrel hD hS hc
  exact ⟨lv', plS_move hO h (f1 r' r2) hk hb.left.left.left.right ⟨j, oc, hh'⟩ (hF _ hk hb.right) e18 e20 e25 e21
    e24 e26 e27 e8⟩

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.pl_bk' does not depend on any axioms -/
#guard_msgs in #print axioms pl_bk

/-- info: 'Rv64mc.ProofF.Walk.pl_late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pl_late

/-- info: 'Rv64mc.ProofF.Walk.pl_regs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pl_regs

/-- info: 'Rv64mc.ProofF.Walk.pl_ood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pl_ood

/-- info: 'Rv64mc.ProofF.Walk.plS_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms plS_move

/-- info: 'Rv64mc.ProofF.Walk.plS_regs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms plS_regs

/-- info: 'Rv64mc.ProofF.Walk.plS_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms plS_mono

/-- info: 'Rv64mc.ProofF.Walk.plS_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms plS_free

/-- info: 'Rv64mc.ProofF.Walk.plS_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms plS_drop

end Rv64mc.ProofF.Walk
