/-
  Rv64mcFaithful.ProofF.Bus.Selectors

  **`from_iter` with `verify_bus_balance`'s closure 3 meets `SelectorsC`** (wave B2), over any program holding its
  template, on the image's allocator, given F's `EqAboveC` for its callee; and at the faithful image (`total_image`).

  The run: eight saves; the placements' byte length `e - s` checked against `isize::MAX` (`capacity_overflow`,
  unreachable under `Pre`); for no placement the header `(0, 8, 0)` at once; else the inlined `GlobalAlloc::alloc`
  (`allocate_first_fit` into `sp + 8`, `halt` on `Err`, `used` raised: `alloc_site`), then the loop (head at label
  40, `Inv`): `eq_above` on the next placement (`step`), its value stored (`after`), and at the end the header
  (`exitT`).

  ## Main results

  * `run`: the contract over a fixed ghost allocator; `total`, `total_image`
-/

import Rv64mcFaithful.ProofF.Bus.Selectors.Step

namespace Rv64mc.ProofF.Bus.Selectors

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending Rv64mc.ProofF.Shared.Contracts
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffW AffPost)
open Rv64mc.GenF.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH0a73a2e7.FromIter (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat}

/-- **The allocation's stop**: `Err` only without `Room` for the result's block, below the call's peak. -/
theorem stop_alloc {ae : AllocEnv} {g : LHeap} {live : List Hole} {τ n D : Nat} (hg : GhostOk ae g live)
    (hτ : g.list.hi ≤ τ) (hn : galloc g (16 * n) (8#64).toNat = none) : ¬ Room ae τ (alignSize (16 * n) + D) :=
  fun hr => galloc_none_not_room hg hτ ⟨1, rfl⟩ hn (by unfold Room at hr ⊢; omega)

set_option maxHeartbeats 420000 in -- one executor run: the prologue, both paths and the allocation, to the loop head
set_option rv_sym.heap true in
/-- **The run over a fixed ghost allocator `g`**: `SelectorsC`'s contract with `AllocAt g live` in place of
`HeapPre`. -/
theorem run (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (hae : env.alloc = AllocEnv.image) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hC : AbortsH env p L.capacityOverflow.idx 0) (hH : HaltH env p L.halt.idx) {nE : Nat}
    (hEA : EqAboveC env p L.eqAbove.idx nE) (hn : 96 + nE ≤ need) (g : LHeap) (live : List Hole) (τ : Nat)
    (pls : List Model.PlacementRust) (pt : List E) :
    HoldsTH env p i need
      (fun regs m => SelectorsPre env pls pt live [] τ regs m ∧ AllocAt env.alloc m g live ∧ g.list.hi ≤ τ)
      (fun regs m r' m' => HeapPost env.alloc live [] τ (selectorsD regs m)
        (SelectorsPost pls pt live [] τ regs m r' m') m')
      (HeapW env live [] SelectorsOut)
      (fun regs m r' m' => HeapStop env.alloc τ (selectorsP pt.length regs m) regs m r' m') := by
  have hO := offs_of_image hae
  have hF' := hF g.list.holes
  have hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans hD
  obtain ⟨i1, i2, i3, i4, -, i6, -, -, -, -, i11, i12⟩ := imgFacts hae
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have eA8 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = env.alloc.heap + 8 := by rw [hA8, i1]; rfl
  rv_autoTH hp stop [80] with [hL] using [hF', hC, hH]
  all_goals obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hpre_36.winFacts
  all_goals
    have hgk : AllocAt env.alloc m g live := ⟨⟨hpre_24, hpre_25, hpre_26, hpre_27⟩, hpre_28, hpre_29,
      hpre_30, hpre_31, hpre_32, hpre_33⟩
  all_goals
    have hM0 : AllocAt env.alloc (mem0 m top ret regs) g live :=
      allocAt_keep hgk (mem0_frame (env := env) (by omega)) fun a ha => ⟨by omega, by omega⟩
  all_goals have hx2 : top.toNat ≤ (regs .x10).toNat := by rw [← hpre_2]; exact hpre_6
  all_goals have hx2' : top.toNat ≤ (regs .x11).toNat := by rw [← hpre_2]; exact hpre_9
  all_goals simp only [GenF.Layouts.Placement.byteSize] at hpre_13 hpre_14 hpre_15
  all_goals
    have hn28 : pls.length < 2 ^ 28 := by
      rcases hpre_14 with h | ⟨h8, h | ⟨hw, -⟩, -⟩
      · simp [h]
      · simp at h; simp [h]
      · rw [inWindow_iff] at hw
        simp only [BitVec.toNat_ofNat] at hw
        rw [Nat.mod_eq_of_lt (by omega)] at hw
        omega
  all_goals
    have hB : (m.getMem (regs .x11 + 8#64) - m.getMem (regs .x11)).toNat = 16 * pls.length := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]; omega
  all_goals have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
  -- no placement: the frame, then the post
  · intro a ha
    change (vecHdr (mem0 m top ret regs) (regs .x10) 0#64 8#64).getMem a = _
    rw [vecHdr_keep (by omega) fun h => ha (HeapW.out h)]
    exact mem0_frame (env := env) (by omega) a fun h => ha (HeapW.stack (by omega) (by rw [hpre_2]; exact h.2))
  · have h0 : pls.length = 0 := by
      have : 16 * pls.length = 0 := by rw [← hB, hc]; simp
      omega
    have hpls : pls = [] := List.eq_nil_of_length_eq_zero h0
    subst hpls
    change ∃ h' live', AllocAt env.alloc (vecHdr (mem0 m top ret regs) (regs .x10) 0#64 8#64) h' live' ∧ _
    refine ⟨g, live, allocAt_keep hM0 (fun a ha => vecHdr_keep (by omega) ha) fun a ha => ⟨by omega, by omega⟩,
      ⟨fun b hb _ => hb, fun b hb hn => absurd hb hn⟩, [], rfl, [], rfl, by simp, ?_, ?_⟩
    · exact vecAt_vecHdr (es := []) (q := 8#64) (by omega) (by simp) (by simp) (BufH.nil _) (.inl rfl)
        (fun k h => absurd h (by simp))
    · show (vecHdr (mem0 m top ret regs) (regs .x10) 0#64 8#64).getMem (regs .x10 + 0#64) = _
      rw [BitVec.add_zero]; unfold vecHdr
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_lt (by omega)]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_lt (by omega)]; omega)),
        MachineState.getMem_setMem_eq]
      rfl
  -- `allocate_first_fit`'s precondition
  · have := hM0.2.2.2.2.2.2
    rw [i3, i4, i6] at this
    rw [eA8, show env.alloc.heap + 8 + 8 = env.alloc.heap + 16 by omega]; exact this
  · intro h hh
    have := (holesOk_of_canon hpre_26).1 h hh
    rw [hpre_24, hpre_25] at this; exact this
  · exact (holesOk_of_canon hpre_26).2
  · exact ⟨1, rfl⟩
  -- `capacity_overflow`: unreachable
  on_goal 3 =>
    exfalso
    rw [BitVec.lt_def, hB] at hc
    simp at hc; omega
  all_goals
    have hpost : AffPost g.list.holes (affR L top (m.getMem (regs .x11 + 8#64) - m.getMem (regs .x11)))
        (mem0 m top ret regs) r1 m1 := by
      unfold AffPost affR; exact hret1_16
  all_goals
    have hfr : FrameW (AffW g.list.holes (affR L top (m.getMem (regs .x11 + 8#64) - m.getMem (regs .x11)))
      (mem0 m top ret regs)) (mem0 m top ret regs) m1 := hret1_14
  all_goals have e64 : (top + 18446744073709551552#64).toNat = top.toNat - 64 := toNat_neg rfl (by omega)
  all_goals have e72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 := toNat_neg rfl (by omega)
  all_goals have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := toNat_neg rfl (by omega)
  all_goals have e88 : (top + 18446744073709551528#64).toNat = top.toNat - 88 := toNat_neg rfl (by omega)
  all_goals have e96 : (top + 18446744073709551520#64).toNat = top.toNat - 96 := toNat_neg rfl (by omega)
  all_goals
    have hs8 : (top + 18446744073709551536#64).toNat = (top + 18446744073709551528#64).toNat + 8 := by
      rw [e80, e88]; omega
  all_goals have hx0 : pls.length ≠ 0 := fun h => hc_2 (BitVec.eq_of_toNat_eq (by omega))
  all_goals
    have hD : selectorsD regs m = alignSize (16 * pls.length) := by
      unfold selectorsD iterBytes allocP; rw [← hpre_13]; simp only [Nat.add_sub_cancel_left]; simp [hx0]
  all_goals
    have hP : selectorsP pt.length regs m = alignSize (16 * pls.length) + eqAboveP pt.length := by
      unfold selectorsP iterBytes allocP; rw [← hpre_13]; simp only [Nat.add_sub_cancel_left]; simp [hx0]
  -- `Err`: no room
  · have hn := alloc_site_err (regs := affR L top (m.getMem (regs .x11 + 8#64) - m.getMem (regs .x11)))
      (s8 := top + 18446744073709551536#64) ⟨1, rfl⟩ hpost hs8 hc
    simp only [affR, hB] at hn
    rw [hP]; exact stop_alloc hgk.1 hpre_34 hn
  -- `Ok`: the block, the allocator after `used +=`, then the loop
  obtain ⟨q, g', hg, hq, hAt, hfresh, hhi, ⟨hqb, hqt, hq8⟩, hst⟩ := alloc_site (r' := r1)
    (sp := top + 18446744073709551552#64) (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
    (s := top + 18446744073709551544#64) (regs := affR L top (m.getMem (regs .x11 + 8#64) - m.getMem (regs .x11)))
    hO hM0 hpre_34 eA8
    (by show _ ≤ (top + 18446744073709551528#64).toNat; rw [e88]; omega)
    (by show (top + 18446744073709551528#64).toNat + 24 ≤ (top + 18446744073709551552#64).toNat; rw [e88, e64]; omega)
    ⟨1, rfl⟩ hfr hpost hs8 hc eA
    (by show (top + 18446744073709551544#64).toNat = (top + 18446744073709551528#64).toNat + 16; rw [e72, e88]; omega)
    rfl
  simp only [affR, hB] at hg hq hAt hfresh hhi hqb hqt
  have hrel := (ghost_alloc_fresh (own := []) hgk.1 hpre_34 ⟨1, rfl⟩ hg).2.1
  have hal := le_alignSize (16 * pls.length)
  have hsl := env.alloc_ok.2.2.2.2
  -- the iterator's words, kept by the allocation
  have hit : ∀ o : Nat, o < 24 →
      m1.getMem (regs .x11 + BitVec.ofNat 64 o) = m.getMem (regs .x11 + BitVec.ofNat 64 o) :=
    fun o ho => by
      have hy : (regs .x11 + BitVec.ofNat 64 o).toNat = (regs .x11).toNat + o := toNat_add_lt (by omega)
      rw [hfr _ ?_]
      · exact mem0_frame (env := env) (by omega) _ fun h => by omega
      rintro (h | h | h | h | ⟨g0, hg0, hgm⟩)
      · simp only [affR] at h; have := congrArg BitVec.toNat h; rw [hy, e88] at this; omega
      · simp only [affR] at h; have := congrArg BitVec.toNat h
        rw [hy, BitVec.toNat_add, e88] at this; simp at this; omega
      · simp only [affR] at h; have := congrArg BitVec.toNat h
        rw [hy, BitVec.toNat_add, e88] at this; simp at this; omega
      · simp only [affR] at h; have := congrArg BitVec.toNat h
        rw [hy, BitVec.toNat_add, eA8] at this; simp at this; omega
      · have := hole_free hgk.1 hg0 hgm; omega
  have hBp : m1.getMem (regs .x11 + 16#64) = m.getMem (regs .x11 + 16#64) := hit 16 (by omega)
  have hx8 : (m.getMem (regs .x11 + 8#64) - m.getMem (regs .x11)) >>> 4 = BitVec.ofNat 64 pls.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, hB, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; omega
  rw [hBp]
  generalize hE22 : m.getMem (regs .x11) + (m.getMem (regs .x11 + 8#64) - m.getMem (regs .x11)) >>> 4 <<< 4 = E22
  have he22 : E22.toNat = (m.getMem (regs .x11)).toNat + 16 * pls.length := by
    rw [← hE22, hx8, BitVec.toNat_add, Shared.shl4 (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
  have F : Fx env p i L need Q ret top rest regs m live τ pls pt (m1.getMem (top + 18446744073709551528#64)) E22 q :=
    { hp, hL, hEA := ⟨nE, hEA, hn⟩, hk, hstop, x2 := hpre_2, stk := hpre_3, al := hpre_35, win := hpre_36,
      pre := ⟨hpre_5, hpre_6, hpre_7, hpre_8, hpre_9, hpre_10, hpre_11, hpre_12, hpre_13, hpre_14, hpre_15,
        ⟨⟨hpre_16, hpre_17⟩, ⟨hpre_18, ⟨hpre_19, hpre_20⟩, hpre_21⟩, hpre_22⟩, hpre_23⟩,
      hn := fun h => hx0 (by simp [h]), n28 := hn28, hq, qb := hqb, qt := hqt, q8 := hq8, fresh := hfresh,
      rel := hrel, hD, hP, e22 := he22 }
  refine Total.loop (I := rvIsa)
    (Inv env live ⟨q, alignSize (16 * pls.length)⟩ (τ + alignSize (16 * pls.length)) top ret regs m pls pt
      (m1.getMem (top + 18446744073709551528#64)) (m.getMem (regs .x11)) E22)
    (fun k R M hI ih => step F hI fun v R' M' hM => after F hM ih) (pls.length - 1) _ _ ?_
  -- the entry
  have e0 : pls.length - 1 - (pls.length - 1) = 0 := by omega
  refine ⟨⟨rfl, by rw [Tactic.rf_get_x8, e0]; simp, hx8, rfl, rfl, rfl, by rw [Tactic.rf_get_x21, e0], rfl, rfl,
    rfl, rfl, rfl, rfl⟩,
    by omega, ⟨g', hAt, hhi⟩, fun y hy => ?_, fun y h1 h2 => ?_, ?_, ?_, by simp [hret1_17],
    [], by simp, fun t h => absurd h (by simp)⟩
  · rw [hst y fun h => hy (StepW.heapW h (fun b hb _ => hb) (by rw [hpre_2, e64]; omega))]
    exact mem0_frame (env := env) (by omega) y fun h => hy (HeapW.stack (by omega) (by rw [hpre_2]; exact h.2))
  · refine hst y fun h => ?_
    rcases h with ⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h, -⟩
    · rw [e64] at h; omega
    · exact h
    · omega
    · omega
  · refine EnvH.static_setMem hret1_15 ?_
    rw [eA]; rcases hsl with h | h
    · left; omega
    · right; omega
  · exact hpre_36.after (by simp [hret1_17])

/-- **`from_iter` with closure 3 meets `SelectorsC`**, with its 96 bytes of frame above `eq_above`'s `nE`. -/
theorem total (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (hae : env.alloc = AllocEnv.image) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hC : AbortsH env p L.capacityOverflow.idx 0) (hH : HaltH env p L.halt.idx) {nE : Nat}
    (hEA : EqAboveC env p L.eqAbove.idx nE) (hn : 96 + nE ≤ need) : SelectorsC env p i need := by
  intro pls pt live own τ
  refine HoldsTH.of_forall (fun x => run hp hL hD hae hF hC hH hEA hn x live τ pls pt)
    fun _ _ _ _ ⟨hpre, g, hat, hown, hτ⟩ => ?_
  obtain ⟨rfl, -⟩ := id hpre
  exact ⟨g, ⟨hpre, hat, hτ⟩, fun _ _ h => h, fun _ h => h, fun _ _ h => h⟩

open MachineChecked.RiscV.Lift in
/-- **`from_iter` with closure 3 of the faithful image meets `SelectorsC`**, on the image's allocator, for every
`need` at least its own, given `eq_above`'s contract at its `GenF.Needs` value. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH0a73a2e7.FromIter ≤ need)
    (hEA : EqAboveC env (liftProg GenF.fns) GenF.Idx.Verifier.Multilinear.Placement.EqAbove
      GenF.Needs.Verifier.Multilinear.Placement.EqAbove) :
    SelectorsC env (liftProg GenF.fns)
      GenF.Idx.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH0a73a2e7.FromIter need :=
  total GenF.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH0a73a2e7.FromIter.tmpl_eq
    GenF.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH0a73a2e7.FromIter.wf rfl
    hae (Alloc.AllocateFirstFit.total_image env) (Alloc.Halt.capacity_overflow_image env 0)
    (Alloc.Halt.halt_image env) hEA
    (by unfold GenF.Needs.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH0a73a2e7.FromIter at hn
        unfold GenF.Needs.Verifier.Multilinear.Placement.EqAbove; omega)

end Rv64mc.ProofF.Bus.Selectors

/-- info: 'Rv64mc.ProofF.Bus.Selectors.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.Selectors.total

/-- info: 'Rv64mc.ProofF.Bus.Selectors.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.Selectors.total_image
