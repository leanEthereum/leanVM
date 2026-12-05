/-
  Rv64mcFaithful.ProofF.Walk.P5B

  **P5's second segment** (labels 550 to 562): from `S550`, the powers' length against `n_constraints` (the
  `split_at` panic at 551 dead: the length is `n_constraints + 3`), then `dot(xi_powers[n_constraints..], totals)`
  (562), to `S563`.

  ## Main definitions

  * `S563`

  ## Main results

  * `seg5D`
  * `xiPowers_length5`
-/

import Rv64mcFaithful.ProofF.Walk.P5A
import Rv64mcFaithful.ProofF.Shared.Lemmas.Slice

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.GenF.Verifier.Walk (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

/-- **Label 563**: `dot` returned the target; `Hd`, the run past the target, its limbs in `a0`, `a1`, `xi`'s powers
at `sp + 0x2f8` (their pointer in `s3`, the form powers' pointer in `s8` and count in `s9`), the totals' pointer in
`s2`, `ALLOC` at `0xe8`, the transcript past `xi`, the heap past `powers`. -/
structure S563 (V : Ent) (v : Cut.V) (k : Cut.Bk) (lv : List Hole) (r : Reg → Word) (M : MachineState) : Prop where
  hd : Cut.Hd V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M v k
  model : Cut.RunG V.bc V.pi V.pf v
  target : r .x10 = (Model.limbs v.target).1 ∧ r .x11 = (Model.limbs v.target).2
  nC : r .x22 = BitVec.ofNat 64 (nConstraintsOf v.l) ∧ nConstraintsOf v.l = 2
  alloc : M.getMem (V.sp + 232#64) = Cut.allocW V.env
  halves : Cut.HalvesBuf (r .x21) (r .x8) k.bH
  x9 : r .x9 = V.sp + 248#64
  xi : EVecAtH M (V.sp + 760#64) ((Cut.xiPowers v.l v.xi).map Model.limbs) k.bX ∧ r .x19 = M.getMem (V.sp + 768#64)
  fp : r .x24 = r .x19 + 32#64 ∧ r .x25 = 3#64
  totP : r .x18 = M.getMem (V.sp + 744#64)
  transcript : Cut.Tr V.env V.pbs V.R0 M v.tx
  heap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toB ++ k.bX) 7 (alignSize 48)

/-- `xi`'s powers number `n_constraints + 3`. -/
theorem xiPowers_length5 (l : Model.LayoutRust) (xi : E) : (Cut.xiPowers l xi).length = nConstraintsOf l + 3 := by
  simp only [Cut.xiPowers, List.length_map]
  exact Layout.powersM_length _ _

set_option maxHeartbeats 400000 in -- one executor run over `dot`'s call, the powers' and totals' slices in context
set_option rv_sym.heap true in
/-- **Labels 550 to 562**: the length check, `dot`, to `S563`. -/
theorem seg5D (hO : Ok V L need)
    (hK : ∀ v k lv r M, S563 V v k lv r M → At V 1126 r M) (v : Cut.V) (k : Cut.Bk) (lv : List Hole)
    (r : Reg → Word) (M : MachineState) (hS : S550 V v k lv r M) : At V 1100 r M := by
  obtain ⟨hd, hrun, hg, hgF, hsm, ⟨h22, hn2⟩, ⟨h25, h232⟩, hhv, h9, hxi, htr, hheap⟩ := hS
  have hfr := hd.fr
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  obtain ⟨nD, hdc, hnD⟩ := hO.callees.dot
  have h2 : r .x2 = V.sp := hfr.sp.trans hO.sp_eq
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  have hWsp : WindowsH V.env V.sp M := hWs.callee (by omega)
  have hst : V.env.Static M := hfr.static
  have hwf := hWs.winFacts
  unfold WinFacts at hwf
  have hly := V.env.layout
  have hlen := xiPowers_length5 v.l v.xi
  rw [hn2] at hlen
  -- `xi`'s powers past the constraints' and the totals, as slices
  have hxs := ESliceH.of_eVecAtH (top := V.sp) hxi
    (fun b hb => (hheap.fresh b (List.mem_append_right _ hb)).2) ⟨hwf.2.2.2.2.1, hwf.2.2.2.2.2.2.1⟩
  simp only [GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, addK_addK, Nat.reduceAdd] at hxs
  have h776 : M.getMem (V.sp + 776#64) = 5#64 := by rw [hxs.1, hlen]
  have hfs := hxs.sub (k := 2) (by omega)
  rw [hlen, show 16 * 2 = 32 from rfl, show 5 - 2 = 3 from rfl] at hfs
  rw [← hn2] at hfs
  obtain ⟨b1, b2, b3, b4, b5, -, -, -, -, ht, hbs⟩ := hd.bus.1
  rw [hO.sl_eq] at ht
  have hts := ESliceH.of_eVecAtH (top := V.sp) ht (fun b hb => (hheap.fresh b (List.mem_append_left _
    (by simp [Cut.Bk.toB, hbs, hb]))).2) ⟨hwf.2.2.2.2.1, hwf.2.2.2.2.2.2.1⟩
  simp only [GenF.Layouts.BusResult.totals, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, addK_addK,
    Nat.reduceAdd] at hts
  rw [hn2] at h22
  unfold At Layout.Frame.At
  have hR := And.intro h2 (And.intro h22 h9)
  rv_introT hR
  rv_symTH hp stop [1126] with [hL, hnD, h776] using [hdc ((Cut.xiPowers v.l v.xi).drop (nConstraintsOf v.l))
    v.bus.totals]
  all_goals try (rw [h776] at hc; exact absurd hc (by decide))
  all_goals try (first | exact hfs.2.2 | exact hts.2.2)
  all_goals try (simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, Tactic.rf_get_x12]
                 first | exact hfs.2.1.2 | exact hts.2.1.2)
  -- Budget note: `dot`'s stop is the Model's failure at the run's values, `walkFail`'s disjunct past `xi`.
  all_goals try (intro fr st r' m' hs hacc
                 exact hO.hstop fr st r' m' ⟨hs.1, .inr (Cut.walkFail_of_dot hrun hg hsm hs.2)⟩ hacc)
  obtain ⟨tv, hdot, h10, h11⟩ := hret2_16
  have nW : ∀ a : Word, V.sp.toNat ≤ a.toNat → ¬ StackW V.env V.sp (fun _ => False) a := fun a h1 h => by
    simp only [StackW, or_false] at h; omega
  have hW : ∀ a, StackW V.env V.sp (fun _ => False) a → V.env.stackLimit.toNat ≤ a.toNat ∧
      (a.toNat < V.sp.toNat + 0xf8 ∨ V.sp.toNat + 0x260 ≤ a.toNat) ∧ a.toNat < V.top.toNat := fun a ha => by
    simp only [StackW, or_false] at ha; omega
  have kw : ∀ o, o + 8 ≤ 0x620 → m2.getMem (V.sp + BitVec.ofNat 64 o) = M.getMem (V.sp + BitVec.ofNat 64 o) :=
    fun o ho => hret2_14 _ (nW _ (by rw [hO.sl_toNat (o := o) (by omega)]; omega))
  refine hK { v with target := tv } k lv _ m2 ⟨hO.hd_ws5 { hd with } hheap (fun b hb => List.mem_append_left _ hb)
    (ws5_stk (FrameW.refl _ M) hret2_14 (le_refl _) (fun a ha => ha.elim)) (Tactic.rf_get_x2 ..) hret2_15 hret2_17
    ⟨Tactic.rf_get_x23 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩,
    ⟨{ hrun with a := { hrun.a with } }, hg, hsm, hdot, hgF⟩, ⟨(Tactic.rf_get_x10 ..).trans h10,
    (Tactic.rf_get_x11 ..).trans h11⟩, ⟨(Tactic.rf_get_x22 ..).trans (by rw [hn2]), hn2⟩,
    (kw 232 (by decide)).trans h232, by rw [Tactic.rf_get_x21, Tactic.rf_get_x8]; exact hhv, Tactic.rf_get_x9 ..,
    ⟨hxi.keep hret2_14 ⟨?_, ?_, ?_⟩ fun b hb x h1 h2 hw => ?_, (Tactic.rf_get_x19 ..).trans (kw 768 (by decide)).symm⟩,
    ⟨by simp only [Tactic.rf_get_x24, Tactic.rf_get_x19], (Tactic.rf_get_x25 ..).trans (by rw [h776]; rfl)⟩,
    (Tactic.rf_get_x18 ..).trans (kw 744 (by decide)).symm, hO.tr_keep htr hret2_14 hW,
    heapAt_stk hheap hret2_14 fun a ha => (hW a ha).1⟩
  all_goals try (apply nW; simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, addK_addK,
    Nat.reduceAdd]; rw [hO.sl_toNat (by decide)]; omega)
  have := (hheap.fresh b (List.mem_append_right _ hb)).2
  unfold InHeapB at this
  simp only [StackW, or_false] at hw
  omega

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.xiPowers_length5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms xiPowers_length5

/-- info: 'Rv64mc.ProofF.Walk.seg5D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg5D

end Rv64mc.ProofF.Walk
