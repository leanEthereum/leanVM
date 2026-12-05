/-
  Rv64mcFaithful.ProofF.Walk.P2Err

  **What P2's `Err` exits need** (labels 308 to 322): the Model's `none` at step 1 (`announcedRust`) from
  `next_scalars`' `none`, a nonzero high limb or the rate out of `1 ..= 4`, and from it `ErrFin`'s Model half
  (`verifyExecutionRust`'s `none`, no `walkFail` disjunct); a store into the result's slot keeping the frame and the
  heap.

  ## Main definitions

  * `Pc`: `C1`'s `Ok` arm

  ## Main results

  * `ann_none_ns`, `ann_none_hi`, `ann_none_rate`, `errFin_model`
  * `all_hi_true`, `all_hi_false`: the high limbs' loop's verdict
  * `Ok.out_toNat`, `Ok.fr_out`, `Ok.heapAt_out`, `Ok.err2`, `Ok.err3`
  * `Pc.frAt`, `Pc.data`, `Pc.blk`: what the segments read of `Pc`
-/

import Rv64mcFaithful.ProofF.Walk.PCommon

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.GenF.Verifier.Walk (Link tmpl)

variable {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof}

theorem ann_none_ns (h : (Model.TM.nextScalars 8).run (walkT0 bc pi pf) = none) :
    (Model.announcedRust bc).run (walkT0 bc pi pf) = none := by
  simp only [Model.announcedRust, StateT.run_bind, h]; rfl

theorem ann_none_hi {ann : List E} {t1 : Model.TState}
    (h : (Model.TM.nextScalars 8).run (walkT0 bc pi pf) = some (ann, t1))
    (hf : (ann.all fun v => (Model.limbs v).2 = 0#64) = false) :
    (Model.announcedRust bc).run (walkT0 bc pi pf) = none := by
  simp only [Model.announcedRust, StateT.run_bind, h]
  simp only [StateT.run, Model.TM.require, bind, Option.bind, hf, Bool.false_eq_true, ite_false]

theorem ann_none_rate {ann : List E} {t1 : Model.TState}
    (h : (Model.TM.nextScalars 8).run (walkT0 bc pi pf) = some (ann, t1))
    (ha : (ann.all fun v => (Model.limbs v).2 = 0#64) = true)
    (hr : ¬ (1#64 ≤ Cut.rateOf ann ∧ Cut.rateOf ann ≤ 4#64)) :
    (Model.announcedRust bc).run (walkT0 bc pi pf) = none := by
  simp only [Cut.rateOf] at hr
  simp only [Model.announcedRust, StateT.run_bind, h]
  simp only [StateT.run, Model.TM.require, bind, Option.bind, ha, Nat.reduceAdd, hr, ite_true, ite_false]

theorem errFin_model (h : (Model.announcedRust bc).run (walkT0 bc pi pf) = none)
    (hn : ¬ nextScalarsFail 8 (walkT0 bc pi pf)) :
    Model.verifyExecutionRust bc pi pf = none ∧ ¬ walkFail bc pi pf := by
  refine ⟨?_, ?_⟩
  · rw [verifyExecutionRust_eq]
    simp only [Model.walkRust, Model.walkBodyRust, StateT.run_bind, h]; rfl
  · rintro (h1 | ⟨_, _, ha, -⟩)
    · exact hn h1
    · rw [h] at ha; cases ha

/-- Every high limb zero, from the eight read one by one. -/
theorem all_hi_true {ann : List E} (hl : ann.length = 8) (h : ∀ j < 8, (Model.limbs (ann.getD j 0)).2 = 0#64) :
    (ann.all fun v => (Model.limbs v).2 = 0#64) = true := by
  rw [List.all_eq_true]
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  have := h j (by omega)
  rw [List.getD_eq_getElem _ _ hj] at this
  simpa using this

/-- Not every high limb zero, from one read nonzero. -/
theorem all_hi_false {ann : List E} {j : Nat} (hj : j < ann.length) (h : (Model.limbs (ann.getD j 0)).2 ≠ 0#64) :
    (ann.all fun v => (Model.limbs v).2 = 0#64) = false := by
  rw [List.all_eq_false]
  rw [List.getD_eq_getElem _ _ hj] at h
  exact ⟨_, List.getElem_mem hj, by simpa using h⟩

/-! ## The result's slot on an `Err` exit -/

variable {V : Ent} {L : Link} {need : Nat}

/-- **A word of the result's slot**: in the caller's stack, at or above the entry's top. -/
theorem Ok.out_toNat (hO : Ok V L need) {o : Nat} (ho : o < 80) :
    (V.R0 .x10 + BitVec.ofNat 64 o).toNat = (V.R0 .x10).toNat + o ∧ V.top.toNat ≤ (V.R0 .x10).toNat ∧
      (V.R0 .x10).toNat + 80 ≤ 0xc0000000 := by
  have h10 := hO.fx.pre.2.2.1
  rw [hO.fx.r0sp] at h10
  unfold OnCallerStack at h10
  simp only [GenF.Layouts.ResultSummary.byteSize] at h10
  exact ⟨toNat_add_ofNat (by omega), h10.1, h10.2.1⟩

/-- **A store into the result's slot keeps the frame**: the slot is `WalkOut`, above the saves and apart from the
bytecode. -/
theorem Ok.fr_out (hO : Ok V L need) {regs regs' : Reg → Word} {M : MachineState}
    (h : Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ regs M) (h2 : regs' .x2 = regs .x2)
    {o : Nat} (ho : o < 80) (v : Word) :
    Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ regs'
      (M.setMem (V.R0 .x10 + BitVec.ofNat 64 o) v) := by
  obtain ⟨e, ht, hb⟩ := hO.out_toNat ho
  have hfr := hO.frn
  have hf : FrameW (HeapW V.env V.live [] WalkOut V.R0 V.m0) V.m0 (M.setMem (V.R0 .x10 + BitVec.ofNat 64 o) v) :=
    FrameW.setMem h.frame (.inr (.inl ⟨by rw [e]; omega,
      by rw [e]; simp only [GenF.Layouts.ResultSummary.byteSize]; omega⟩))
  refine ⟨h.pre, h2.trans h.sp, hf, V.env.static_setMem_stack h.static (by rw [e]; omega),
    by rw [MachineState.code_setMem]; exact h.code, ?_, hO.bytecode_of hf⟩
  exact hO.fx.ctx.km M _ (fun o' ho' _ => MachineState.getMem_setMem_ne fun he => by
    have ho2 : o' < 0x620 := ho'
    have := congrArg BitVec.toNat he
    rw [Layout.Tables.sl, hO.sl_toNat ho2, e] at this; omega) h.saved

/-- **A store into the result's slot keeps the heap**: the slot is outside the heap and the allocator's static. -/
theorem Ok.heapAt_out (hO : Ok V L need) {M : MachineState} {lv own : List Hole} {j oc : Nat}
    (h : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) {o : Nat} (ho : o < 80) (v : Word) :
    Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv (M.setMem (V.R0 .x10 + BitVec.ofNat 64 o) v) own j oc := by
  obtain ⟨e, ht, hb⟩ := hO.out_toNat ho
  have hfr := hO.frn
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  have hst := V.env.stat_le_stack
  obtain ⟨hp, hf, hn, ⟨τ, ⟨g, hA, hown, hτ⟩, hbu⟩, hc⟩ := h
  refine ⟨hp, hf, hn, ⟨τ, ⟨g, allocAt_keep hA (FrameW.setMem (FrameW.refl _ _) rfl) fun a ha => ?_, hown, hτ⟩,
    hbu⟩, hc⟩
  subst ha
  unfold AllocEnv.Ok at hao
  rw [e]; omega

/-- **The slot's first two words stored** (`Err`'s tag, then its discriminant): the frame and the heap kept, the tag
read back. -/
theorem Ok.err2 (hO : Ok V L need) {regs r' : Reg → Word} {M : MachineState} {lv own : List Hole} {j oc : Nat}
    (hfr : Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ regs M)
    (hh : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) (h2 : r' .x2 = regs .x2) (v0 v8 : Word) :
    Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r'
        ((M.setMem (V.R0 .x10) v0).setMem (V.R0 .x10 + 8#64) v8) ∧
      Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv ((M.setMem (V.R0 .x10) v0).setMem (V.R0 .x10 + 8#64) v8)
        own j oc ∧
      ((M.setMem (V.R0 .x10) v0).setMem (V.R0 .x10 + 8#64) v8).getMem (V.R0 .x10) = v0 := by
  have f0 := hO.fr_out hfr h2 (o := 0) (by decide) v0
  have h0 := hO.heapAt_out hh (o := 0) (by decide) v0
  rw [BitVec.add_zero] at f0 h0
  refine ⟨hO.fr_out f0 rfl (o := 8) (by decide) v8, hO.heapAt_out h0 (o := 8) (by decide) v8, ?_⟩
  obtain ⟨e8, -, hb⟩ := hO.out_toNat (o := 8) (by decide)
  rw [MachineState.getMem_setMem_ne fun he => by
    have := congrArg BitVec.toNat he; rw [e8] at this; omega, MachineState.getMem_setMem_eq]

/-- **The slot's three words stored** (`Err` forwarded from a callee's result). -/
theorem Ok.err3 (hO : Ok V L need) {regs r' : Reg → Word} {M : MachineState} {lv own : List Hole} {j oc : Nat}
    (hfr : Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ regs M)
    (hh : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) (h2 : r' .x2 = regs .x2) (v0 v8 v16 : Word) :
    Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r'
        (((M.setMem (V.R0 .x10) v0).setMem (V.R0 .x10 + 8#64) v8).setMem (V.R0 .x10 + 16#64) v16) ∧
      Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv
        (((M.setMem (V.R0 .x10) v0).setMem (V.R0 .x10 + 8#64) v8).setMem (V.R0 .x10 + 16#64) v16) own j oc ∧
      (((M.setMem (V.R0 .x10) v0).setMem (V.R0 .x10 + 8#64) v8).setMem (V.R0 .x10 + 16#64) v16).getMem
        (V.R0 .x10) = v0 := by
  obtain ⟨f, h, t⟩ := hO.err2 hfr hh h2 v0 v8
  refine ⟨hO.fr_out f rfl (o := 16) (by decide) v16, hO.heapAt_out h (o := 16) (by decide) v16, ?_⟩
  obtain ⟨e16, -, hb⟩ := hO.out_toNat (o := 16) (by decide)
  rw [MachineState.getMem_setMem_ne fun he => by
    have := congrArg BitVec.toNat he; rw [e16] at this; omega, t]

/-! ## `C1` after `next_scalars`' `Ok` -/

/-- **`C1`'s facts in the `Ok` case** at the live set `lv` and memory `M`: the frame (with some register file),
the Model's run to the announced scalars `ann` and the transcript `t1`, their `Vec` at `sp + 0x418` owning `bA`,
the transcript at `t1`, the heap past entry 1 of `walkCosts`. -/
structure Pc (V : Ent) (lv : List Hole) (M : MachineState) (ann : List E) (t1 : Model.TState) (bA : List Hole) :
    Prop where
  fr : ∃ r0 : Reg → Word, Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r0 M
  ns : (Model.TM.nextScalars 8).run (walkT0 V.bc V.pi V.pf) = some (ann, t1)
  noFail : ¬ nextScalarsFail 8 (walkT0 V.bc V.pi V.pf)
  vec : EVecAtH M (V.sp + 1048#64) (ann.map Model.limbs) bA
  cap : M.getMem (V.sp + 1048#64) = 8#64
  tr : Cut.Tr V.env V.pbs V.R0 M t1
  heap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M bA 2 0

/-- The frame of `Pc` at any register file with `walk`'s `sp`. -/
theorem Pc.frAt {lv : List Hole} {M : MachineState} {ann : List E} {t1 : Model.TState} {bA : List Hole}
    (hO : Ok V L need) (h : Pc V lv M ann t1 bA) {r : Reg → Word} (h2 : r .x2 = V.sp) :
    Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M := by
  obtain ⟨r0, hf⟩ := h.fr
  exact { hf with sp := h2.trans hO.sp_eq.symm }

/-- **The announced scalars' buffer**: eight of them, the length word `8`, the pointer `ptr` (the one block `b` of
`128` bytes, the capacity's), each scalar's limbs at `ptr + 16 k` and `ptr + 16 k + 8`. -/
theorem Pc.data {lv : List Hole} {M : MachineState} {ann : List E} {t1 : Model.TState} {bA : List Hole}
    (h : Pc V lv M ann t1 bA) :
    ann.length = 8 ∧ M.getMem (V.sp + 1064#64) = 8#64 ∧ BufH (M.getMem (V.sp + 1056#64)) (16 * 8) bA ∧
      (M.getMem (V.sp + 1056#64)).toNat + 128 < 2 ^ 64 ∧
      ∀ k < 8, M.getMem (M.getMem (V.sp + 1056#64) + BitVec.ofNat 64 (16 * k)) = (Model.limbs (ann.getD k 0)).1 ∧
        M.getMem (M.getMem (V.sp + 1056#64) + BitVec.ofNat 64 (16 * k) + 8#64) = (Model.limbs (ann.getD k 0)).2 := by
  have hl : ann.length = 8 := Model.Returns.nextScalars 8 _ _ _ h.ns
  obtain ⟨cap, ptr, buf, ebs, hc, hp, hlen, hle, hc64, hp64, hbuf, hebs, hel, hbs⟩ := h.vec
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_zero, BitVec.add_assoc,
    BitVec.reduceAdd, List.length_map, hl] at hc hp hlen hp64 hbuf
  rw [h.cap] at hc
  have hc8 : cap = 8 := by
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide), Nat.mod_eq_of_lt hc64] at this
    exact this.symm
  subst hc8
  have hbA : bA = buf := by
    rw [hbs]
    have : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl' => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl'
      exact (hel k (by simp [hl]; omega) hk).2
    rw [this, List.append_nil]
  subst hbA
  refine ⟨hl, hlen, hp ▸ hbuf, hp ▸ hp64, fun k hk => ?_⟩
  have he := (hel k (by simp [hl]; omega) (by rw [hebs]; simp [hl]; omega)).1
  unfold EAtH at he
  simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize, BitVec.add_zero, List.getElem_map] at he
  rw [List.getD_eq_getElem _ _ (by omega), hp]
  exact he

/-- **The announced buffer's block**: the one block of `bA`, at the pointer, in use, not the entry's, in the heap. -/
theorem Pc.blk {lv : List Hole} {M : MachineState} {ann : List E} {t1 : Model.TState} {bA : List Hole}
    (h : Pc V lv M ann t1 bA) : ∃ b : Hole, bA = [b] ∧ b.addr = (M.getMem (V.sp + 1056#64)).toNat ∧
      b.size = alignSize 128 ∧ b ∈ lv ∧ b ∉ V.live ∧ InHeapB V.env b := by
  obtain ⟨-, -, hbuf, -⟩ := h.data
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, ha, hs⟩
  · exact absurd h0 (by decide)
  obtain ⟨hf1, hf2⟩ := h.heap.fresh b (List.mem_singleton_self b)
  exact ⟨b, rfl, ha, hs, h.heap.perm.symm.subset (by simp), hf1, hf2⟩

/-- info: 'Rv64mc.ProofF.Walk.ann_none_ns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ann_none_ns

/-- info: 'Rv64mc.ProofF.Walk.ann_none_hi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ann_none_hi

/-- info: 'Rv64mc.ProofF.Walk.ann_none_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ann_none_rate

/-- info: 'Rv64mc.ProofF.Walk.errFin_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms errFin_model

/-- info: 'Rv64mc.ProofF.Walk.Ok.out_toNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.out_toNat

/-- info: 'Rv64mc.ProofF.Walk.Ok.fr_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.fr_out

/-- info: 'Rv64mc.ProofF.Walk.Ok.heapAt_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.heapAt_out

/-- info: 'Rv64mc.ProofF.Walk.all_hi_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms all_hi_true

/-- info: 'Rv64mc.ProofF.Walk.all_hi_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms all_hi_false

/-- info: 'Rv64mc.ProofF.Walk.Ok.err2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.err2

/-- info: 'Rv64mc.ProofF.Walk.Ok.err3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.err3

/-- info: 'Rv64mc.ProofF.Walk.Pc.frAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pc.frAt

/-- info: 'Rv64mc.ProofF.Walk.Pc.data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pc.data

/-- info: 'Rv64mc.ProofF.Walk.Pc.blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pc.blk

end Rv64mc.ProofF.Walk
