/-
  Rv64mcFaithful.ProofF.Bus.Framework

  **`verify_bus_balance`'s closure 2 meets `FrameworkC`** (wave B2), over any program holding its template, on the
  image's allocator, given F's `DotC` for its callee; and at the faithful image (`total_image`).

  The run: twelve saves; the result's 48 bytes (`allocate_first_fit` into `sp + 0x30`, `halt` on `Err`, `used` raised:
  `alloc_site`); `weights[..3]`'s bound (`slice_index_fail` below three elements, where the Model's first `dot`
  fails); then `first`, `second`, `third` (the three `dot`s) and `exitT` (the stores, the header, the return).

  ## Main results

  * `run`: the contract over a fixed ghost allocator; `total`, `total_image`
-/

import Rv64mcFaithful.ProofF.Bus.Framework.First
import Rv64mcFaithful.ProofF.Keccak.Data
import Rv64mcFaithful.ProofF.Multilinear.Dot
import Rv64mcFaithful.ProofF.Runtime.Panics
import Rv64mc.GenF.Link.Verifier.Bus
import Rv64mc.GenF.Needs

namespace Rv64mc.ProofF.Bus.Framework

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending Rv64mc.ProofF.Shared.Contracts
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffW AffPost)
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance.Closure2 (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat}

/-- **The allocation's stop**: `Err` only without `Room` for the result's block. -/
theorem stop_alloc {ae : AllocEnv} {g : LHeap} {live : List Hole} {τ : Nat} (hg : GhostOk ae g live)
    (hτ : g.list.hi ≤ τ) (hn : galloc g (48#64).toNat (8#64).toNat = none) : ¬ Room ae τ (alignSize 48) :=
  galloc_none_not_room hg hτ ⟨1, rfl⟩ hn

set_option maxHeartbeats 500000 in -- one executor run: the prologue, the allocation and the bound
set_option rv_sym.heap true in
/-- **The run over a fixed ghost allocator `g`**: `FrameworkC`'s contract with `AllocAt g live` in place of
`HeapPre`. -/
theorem run (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (hae : env.alloc = AllocEnv.image) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hSI : AbortsH env p L.sliceIndexFail.idx 0) (hPB : AbortsH env p L.panicBoundsCheck.idx 0)
    (hH : HaltH env p L.halt.idx) {nD : Nat} (hDot : DotC env p L.dot.idx nD) (hn : 272 + nD ≤ need) (g : LHeap)
    (live : List Hole) (τ : Nat) (ws mem : List E) (bw bm : List Hole) (mi bi bs pc mc bcnt : E) :
    HoldsTH env p i need
      (fun regs m => FrameworkPre ws mem bw bm mi bi bs pc mc bcnt live [] τ regs m ∧ AllocAt env.alloc m g live ∧
        g.list.hi ≤ τ)
      (fun regs m r' m' => HeapPost env.alloc live [] τ (frameworkP regs m)
        (FrameworkPost ws mem mi bi bs pc mc bcnt live [] τ regs m r' m') m')
      (HeapW env live [] FrameworkOut)
      (fun regs m r' _ => r' .x10 = 2 ∧ (¬ Room env.alloc τ (frameworkP regs m) ∨
        FrameworkFail ws mem mi bi bs pc mc bcnt live [] τ regs m)) := by
  have hO := offs_of_image hae
  have hF' := hF g.list.holes
  have hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans hD
  obtain ⟨i1, i2, i3, i4, -, i6, -, -, -, -, i11, i12⟩ := imgFacts hae
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have eA8 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = env.alloc.heap + 8 := by rw [hA8, i1]; rfl
  rv_autoTH hp stop [80] with [hL] using [hF', hSI, hH]
  all_goals obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hpre_49.winFacts
  all_goals
    have hgk : AllocAt env.alloc m g live := ⟨⟨hpre_37, hpre_38, hpre_39, hpre_40⟩, hpre_41, hpre_42,
      hpre_43, hpre_44, hpre_45, hpre_46⟩
  all_goals have hlim : env.stackLimit.toNat + 272 ≤ top.toNat := by omega
  all_goals
    have hM0 : AllocAt env.alloc (mem0 m top ret regs) g live :=
      allocAt_keep hgk (mem0_frame (env := env) (by omega)) fun a ha => ⟨by omega, by omega⟩
  -- `allocate_first_fit`'s precondition
  · have := hM0.2.2.2.2.2.2
    rw [i3, i4, i6] at this
    rw [eA8, show env.alloc.heap + 8 + 8 = env.alloc.heap + 16 by omega]; exact this
  · intro h hh
    have := (holesOk_of_canon hpre_39).1 h hh
    rw [hpre_37, hpre_38] at this; exact this
  · exact (holesOk_of_canon hpre_39).2
  · exact ⟨1, rfl⟩
  all_goals
    have hpost : AffPost g.list.holes (affR L top) (mem0 m top ret regs) r1 m1 := by
      unfold AffPost affR; exact hret1_16
  all_goals
    have hfr : FrameW (AffW g.list.holes (affR L top) (mem0 m top ret regs)) (mem0 m top ret regs) m1 := hret1_14
  all_goals have e200 : (top + 18446744073709551416#64).toNat = top.toNat - 200 := toNat_neg rfl (by omega)
  all_goals have e208 : (top + 18446744073709551408#64).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  all_goals have e216 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := toNat_neg rfl (by omega)
  all_goals have e224 : (top + 18446744073709551392#64).toNat = top.toNat - 224 := toNat_neg rfl (by omega)
  all_goals have e96 : (top + 18446744073709551520#64).toNat = top.toNat - 96 := toNat_neg rfl (by omega)
  all_goals
    have hs8 : (top + 18446744073709551400#64).toNat = (top + 18446744073709551392#64).toNat + 8 := by
      rw [e216, e224]; omega
  -- `Err`: no room
  · have hn := alloc_site_err (regs := affR L top) (s8 := top + 18446744073709551400#64) ⟨1, rfl⟩ hpost hs8 hc
    exact .inl (stop_alloc hgk.1 hpre_47 hn)
  -- `Ok`: the block, the allocator after `used +=`
  all_goals
    obtain ⟨q, g', hg, hq, hAt, hfresh, hhi, ⟨hqb, hqt, hq8⟩, hst⟩ := alloc_site (r' := r1)
      (sp := top + 18446744073709551416#64) (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
      (s := top + 18446744073709551408#64) (regs := affR L top) hO hM0 hpre_47 eA8
      (by show _ ≤ (top + 18446744073709551392#64).toNat; rw [e224]; omega)
      (by show (top + 18446744073709551392#64).toNat + 24 ≤ (top + 18446744073709551416#64).toNat
          rw [e224, e200]; omega)
      ⟨1, rfl⟩ hfr hpost hs8 (by first | exact hc | exact hc_1) eA
      (by show (top + 18446744073709551408#64).toNat = (top + 18446744073709551392#64).toNat + 16
          rw [e208, e224]; omega)
      rfl
  all_goals simp only [affR] at hg hq hAt hfresh hhi hqb hqt
  all_goals have hsl := env.alloc_ok.2.2.2.2
  all_goals
    have hS : St env live q top ret regs m (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
        (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) + m1.getMem (top + 18446744073709551408#64))) := by
      refine ⟨⟨g', hAt⟩, fun y hy => ?_, fun y h1 h2 => ?_, ?_, hpre_49.after (by simp [hret1_17]),
        by simp [hret1_17]⟩
      · rw [hst y fun h => hy (StepW.heapW h (fun b hb _ => hb) (by rw [hpre_2, e200]; omega))]
        exact mem0_frame (env := env) (by omega) y fun h => hy (HeapW.stack (by omega) (by rw [hpre_2]; exact h.2))
      · refine hst y fun h => ?_
        rcases h with ⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h, -⟩
        · rw [e200] at h; omega
        · exact h
        · omega
        · omega
      · refine EnvH.static_setMem hret1_15 ?_
        rw [eA]; rcases hsl with h | h
        · left; omega
        · right; omega
  all_goals
    have hm1 : ∀ y : Word, (y.toNat < env.alloc.heap ∨ env.alloc.heap + 48 ≤ y.toNat) →
        m1.getMem y = (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
          (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) + m1.getMem (top + 18446744073709551408#64))).getMem y :=
      fun y hy => (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA]; omega))).symm
  all_goals have hsp : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [hpre_2]; omega
  all_goals have hx2' : top.toNat ≤ (regs .x11).toNat := by rw [← hpre_2]; exact hpre_9
  all_goals
    have hc0 : m1.getMem (regs .x11) = cap regs m 0 := by
      rw [hm1 _ (by omega)]
      have := cap_keep hS hpre_2 (by omega) hx2' hpre_10 (o := 0#64) (by decide)
      simpa [cap] using this
  all_goals
    have hWs : EVecRd live (regs .x2) (cap regs m 0) ws bw m := ⟨⟨hpre_13, hpre_14⟩, hpre_15, hpre_16⟩
  all_goals obtain ⟨-, hW16, hWsl⟩ := vec_slice (sp := top) hS hsp hWs
  all_goals
    have hWw : ∀ o : Nat, o ≤ 16 → inWindow (cap regs m 0 + BitVec.ofNat 64 o) 8 = true ∧
        ((cap regs m 0 + BitVec.ofNat 64 o).toNat < env.alloc.heap ∨
          env.alloc.heap + 48 ≤ (cap regs m 0 + BitVec.ofNat 64 o).toNat) ∧
        (cap regs m 0 + BitVec.ofNat 64 o).toNat = (cap regs m 0).toNat + o := fun o ho => by
      have hR := hWs.1
      simp only [GenF.Layouts.Vec.byteSize] at hR
      rcases hR.2 with h | ⟨b, hb, h1, h2⟩
      · rw [inWindow_iff, toNat_add_lt (by omega)]; rw [hpre_2] at h
        exact ⟨by right; constructor <;> omega, by omega, rfl⟩
      · have hk := hgk.1.2.2.1.block b hb
        rw [hgk.1.1, hgk.1.2.1] at hk
        simp only [Hole.stop] at hk
        rw [inWindow_iff, toNat_add_lt (by omega)]; exact ⟨by left; constructor <;> omega, by omega, rfl⟩
  all_goals have hWl := hWsl.1
  all_goals
    have hwl : ws.length < 2 ^ 60 := by
      have := hWsl.2.1.1; simp only [List.length_map, GenF.Layouts.E.byteSize] at this; omega
  all_goals
    have hL16 : m1.getMem (m1.getMem (regs .x11) + 16#64) = BitVec.ofNat 64 ws.length := by
      rw [hc0, hm1 _ (hWw 16 (by omega)).2.1]; exact hW16.trans hWl
  all_goals try simp only [hc0]
  · exact (hWw 16 (by omega)).1
  · rw [(hWw 16 (by omega)).2.2]; omega
  -- `weights[..3]` out of bounds: the Model's first `dot` fails
  · rw [hL16, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show ws.length < 2 ^ 64 by omega)] at hc
    exact .inr (fail_dot1 (dot_short (by omega) rfl))
  -- the three `dot`s
  · rw [hL16, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show ws.length < 2 ^ 64 by omega)] at hc
    have F : Fx env p i L need Q ret top rest regs m live τ ws mem bw bm mi bi bs pc mc bcnt
        (m1.getMem (top + 18446744073709551392#64)) q :=
      { hp, hL, hDot := ⟨nD, hDot, hn⟩, hSI, hPB, hk, hstop, x2 := hpre_2, stk := hpre_3, al := hpre_48,
        win := hpre_49,
        pre := ⟨hpre_5, hpre_6, hpre_7, hpre_8, hpre_9, hpre_10, hpre_11, hpre_12, hWs,
          ⟨⟨hpre_17, hpre_18⟩, hpre_19, hpre_20⟩, ⟨⟨hpre_21, hpre_22⟩, hpre_23, hpre_24⟩, hpre_25,
          ⟨⟨hpre_26, hpre_27⟩, hpre_28, hpre_29⟩, ⟨⟨hpre_30, hpre_31⟩, hpre_32, hpre_33⟩, hpre_34,
          hpre_35,
          hpre_36⟩,
        hq, qb := hqb, qt := hqt, q8 := hq8, fresh := hfresh,
        rel := (ghost_alloc_fresh (own := []) hgk.1 hpre_47 ⟨1, rfl⟩ hg).2.1 }
    exact first F hc _ _ ⟨Tactic.rf_get_x2 .., Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 ..,
      Tactic.rf_get_x19 .., Tactic.rf_get_x20 .., Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., Tactic.rf_get_x23 ..,
      Tactic.rf_get_x24 .., Tactic.rf_get_x25 .., Tactic.rf_get_x27 ..⟩ hS

/-- **Closure 2 meets `FrameworkC`**, with its 272 bytes of frame above `dot`'s `nD`. -/
theorem total (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (hae : env.alloc = AllocEnv.image) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hSI : AbortsH env p L.sliceIndexFail.idx 0) (hPB : AbortsH env p L.panicBoundsCheck.idx 0)
    (hH : HaltH env p L.halt.idx) {nD : Nat} (hDot : DotC env p L.dot.idx nD) (hn : 272 + nD ≤ need) :
    FrameworkC env p i need := by
  intro ws mem bw bm mi bi bs pc mc bcnt live own τ
  refine HoldsTH.of_forall
    (fun x => run hp hL hD hae hF hSI hPB hH hDot hn x live τ ws mem bw bm mi bi bs pc mc bcnt)
    fun _ _ _ _ ⟨hpre, g, hat, hown, hτ⟩ => ?_
  obtain ⟨rfl, -⟩ := id hpre
  exact ⟨g, ⟨hpre, hat, hτ⟩, fun _ _ h => h, fun _ h => h, fun _ _ h => h⟩

open MachineChecked.RiscV.Lift in
/-- **Closure 2 of the faithful image meets `FrameworkC`**, on the image's allocator, for every `need` at least its
own, from `clmul`'s class mask in the static data (`dot`'s `Multilinear.Dot.total_image`). -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) (hcm : Keccak.ClassMaskData env) {need : Nat}
    (hn : GenF.Needs.Verifier.Bus.VerifyBusBalance.Closure2 ≤ need) :
    FrameworkC env (liftProg GenF.fns) GenF.Idx.Verifier.Bus.VerifyBusBalance.Closure2 need :=
  total GenF.Verifier.Bus.VerifyBusBalance.Closure2.tmpl_eq GenF.Verifier.Bus.VerifyBusBalance.Closure2.wf rfl hae
    (Alloc.AllocateFirstFit.total_image env) (Runtime.Panics.sliceIndexFail_image env 0)
    (Runtime.Panics.panicBoundsCheck_image env 0) (Alloc.Halt.halt_image env)
    (Multilinear.Dot.total_image env hcm le_rfl)
    (by unfold GenF.Needs.Verifier.Bus.VerifyBusBalance.Closure2 at hn; omega)

end Rv64mc.ProofF.Bus.Framework

/-- info: 'Rv64mc.ProofF.Bus.Framework.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.Framework.total

/-- info: 'Rv64mc.ProofF.Bus.Framework.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.Framework.total_image
