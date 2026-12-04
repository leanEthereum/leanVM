/-
  Rv64mcFaithful.ProofF.RingSwitch2.O

  **Part O of `ring_switch`** (`Defs.lean`'s map, labels 2420 to 2478): from `TgtDone`, the images freed (where `s`
  is not empty, `deallocate` at 2429), `Ok` written into the result's slot (the target's limbs, the point's `Vec`
  header and the coefficients' `Vec` as the `RingWeight`), the challenges freed (`deallocate` at 2460), the epilogue
  (`b_epi`) and the return with `RingSwitchC`'s post at `some`.

  ## Main results

  * `O.ringSwitch_some`, `O.tgtAcc_eight`: the Model's value from the cuts' partial values
  * `O.o_free`: the challenges' free (labels 2459 to 2463), then the epilogue
  * `O.o_mid`: the result's stores as two frames (the frame's copy, then the slot), then `o_free`
  * `O.o_tail`: the result written (labels 2433 to 2458)
  * `partO`: `TgtDone` to the contract's return
-/

import Rv64mcFaithful.ProofF.RingSwitch2.M
import Rv64mcFaithful.ProofF.Shared.Lemmas.Move

namespace Rv64mc.ProofF.RingSwitch2

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared.Contracts
open Rv64mc.ProofF.Auto (AllocAtS)
open Rv64mc.GenF.Verifier.RingSwitch.RingSwitch (Link tmpl)

set_option hygiene false in
/-- Register reads through `Tactic.rf`. -/
local macro "rfs" : tactic => `(tactic| simp only [Tactic.rf_get_x0, Tactic.rf_get_x1, Tactic.rf_get_x2,
  Tactic.rf_get_x3, Tactic.rf_get_x4, Tactic.rf_get_x5, Tactic.rf_get_x6, Tactic.rf_get_x7, Tactic.rf_get_x8,
  Tactic.rf_get_x9, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, Tactic.rf_get_x13, Tactic.rf_get_x14,
  Tactic.rf_get_x15, Tactic.rf_get_x16, Tactic.rf_get_x17, Tactic.rf_get_x18, Tactic.rf_get_x19, Tactic.rf_get_x20,
  Tactic.rf_get_x21, Tactic.rf_get_x22, Tactic.rf_get_x23, Tactic.rf_get_x24, Tactic.rf_get_x25, Tactic.rf_get_x26,
  Tactic.rf_get_x27, Tactic.rf_get_x28, Tactic.rf_get_x29, Tactic.rf_get_x30, Tactic.rf_get_x31])

namespace O

open Late

variable {X : Ctx} {need : Nat}

/-- **The Model's value** where `grind_check` and the sixteen samples succeeded. -/
theorem ringSwitch_some {chs : List LeanVM.Parameters.E} {t' : Model.TState} (h : pre X 16 = some (chs, t')) :
    (Model.ringSwitchRust X.point X.s).run X.t = some ((Model.ringTargetRust X.s (chs.take 8) (chs.drop 8),
      ⟨X.point, Model.ringCoefficientsRust (chs.take 8) (chs.drop 8)⟩), t') := by
  unfold pre at h
  unfold Model.ringSwitchRust
  rcases hg : (Model.TM.grindCheck 13).run X.t with _ | ⟨⟨⟩, t1⟩
  · simp [hg] at h
  · simp only [StateT.run_bind, hg, Option.bind_eq_bind, Option.bind_some] at h ⊢
    rcases hs : (Model.TM.samples 16).run t1 with _ | ⟨c, t2⟩
    · simp [hs] at h
    · simp only [hs, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl⟩ := h
      rfl

/-- **The target after the eight steps** is `ring_target`'s. -/
theorem tgtAcc_eight (g f : List LeanVM.Parameters.E) :
    (tgtAcc (X.images g) f 8).1 = Model.ringTargetRust X.s f g := by
  simp only [tgtAcc, Model.ringTargetRust, Ctx.images,
    List.take_of_length_le (by simp : (List.range 8).reverse.length ≤ 8)]
  rfl

/-- The result's slot as numbers: 8-aligned, its 64 bytes on the stack at or above the top or in the heap, off the
free heap. -/
theorem slot_num (hX : X.Ok need) (hP : RingSwitchPre X.env X.t X.bs X.point X.s X.bp X.live X.bp X.τ X.regs X.m)
    (hsp : X.regs .x2 = X.top) :
    (X.regs .x10).toNat % 8 = 0 ∧
      (0x20000000 ≤ (X.regs .x10).toNat ∧ (X.regs .x10).toNat + 64 ≤ 0x78000000 ∨
        X.top.toNat ≤ (X.regs .x10).toNat ∧ (X.regs .x10).toNat + 64 ≤ 0xc0000000) ∧
      OffFree X.env X.live (X.regs .x10) 64 := by
  obtain ⟨-, -, -, ⟨-, -, -, -, hds, hs8, hos, -⟩, -⟩ := hP
  have hab : X.env.alloc.bottom = 0x20000000 := by rw [hX.alloc]; rfl
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  rw [hsp] at hds
  simp only [GenF.Layouts.ResultERingWeight.byteSize] at hds hos
  unfold DstOk at hds
  rw [hab, hat] at hds
  exact ⟨hs8, by omega, hos⟩

/-- **No low write meets the result's slot.** -/
theorem slot_notLow (hX : X.Ok need) {r : Reg → Word} {M : MachineState} (hF : Fr X r M) {a : Word}
    (h1 : (X.regs .x10).toNat ≤ a.toNat)
    (h2 : a.toNat < (X.regs .x10).toNat + 64) : ¬ LowW X a := by
  obtain ⟨-, hw, hos⟩ := slot_num hX hF.1 hF.2.1
  have hT := hF.1.2.2.2.1.2.2.2.2.2.2.2.1
  unfold Apart at hT
  simp only [GenF.Layouts.ResultERingWeight.byteSize, GenF.Layouts.Transcript.byteSize] at hT
  have hfa := hX.facts
  unfold WinFacts at hfa
  have hl := X.env.layout
  have hs := X.env.stat_le_stack
  have ho := X.env.alloc_ok.2.2.1
  have e228 := at_toNat hX (o := 0x228) (by omega)
  have hr := hX.room
  rintro (h | ⟨h3, h4⟩)
  · rcases h with ⟨w1, w2⟩ | hf | ⟨w1, w2⟩ | ⟨w1, w2, w3⟩
    · omega
    · exact hf
    · omega
    · rcases hos with h0 | h0 | ⟨b, hb, hb1, hb2⟩
      · omega
      · omega
      · exact w3 ⟨b, hb, List.not_mem_nil, by simp only [Hole.Mem, Hole.stop]; omega⟩
  · simp only [GenF.Layouts.Transcript.byteSize] at h4
    omega

set_option rv_sym.heap true in
/-- **The challenges' free** (labels 2459 to 2463, from the call's set-up), then the epilogue and the return. -/
theorem o_free {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hX : X.Ok need)
    (hD : Alloc.Deallocate.DeallocSpecTC X.env p L.deallocate.idx
      GenF.Needs.LinkedListAllocator.Hole.HoleList.Deallocate)
    (hRet : Ret X p Q rest) {r R : Reg → Word} {M : MachineState} (hF : Fr X r M)
    (hV : EVecAtH M (X.regs .x11) (X.point.map Model.limbs) X.bp)
    {chs : List LeanVM.Parameters.E} {t' : Model.TState} {cb kb : Hole} (hCh : Ch X M 16 chs t' cb)
    (hkF : Fresh X kb 1024) (hcbk : cb ≠ kb) (hkbt : kb.addr + kb.size ≤ X.τ + ringSwitchD)
    (hEk : EListAtH M (BitVec.ofNat 64 kb.addr) ((Model.ringCoefficientsRust (chs.take 8) (chs.drop 8)).map
      Model.limbs))
    {g : LHeap} (hA : AllocAt X.env.alloc M g (kb :: cb :: X.live))
    (hS : M.getMem (X.regs .x10) = (Model.limbs (tgtAcc (X.images (chs.drop 8)) (chs.take 8) 8).1).1 ∧
      M.getMem (X.regs .x10 + 8#64) = (Model.limbs (tgtAcc (X.images (chs.drop 8)) (chs.take 8) 8).1).2 ∧
      M.getMem (X.regs .x10 + 16#64) = M.getMem (X.regs .x11) ∧
      M.getMem (X.regs .x10 + 24#64) = M.getMem (X.regs .x11 + 8#64) ∧
      M.getMem (X.regs .x10 + 32#64) = M.getMem (X.regs .x11 + 16#64) ∧
      M.getMem (X.regs .x10 + 40#64) = 64#64 ∧ M.getMem (X.regs .x10 + 48#64) = BitVec.ofNat 64 kb.addr ∧
      M.getMem (X.regs .x10 + 56#64) = 64#64)
    (hR : R .x2 = X.sp ∧ R .x9 = 0xa0002008#64 ∧ R .x10 = 0xa0002010#64 ∧ R .x11 = BitVec.ofNat 64 cb.addr ∧
      R .x12 = 8#64 ∧ R .x13 = 0x100#64) :
    At X p i Q rest 4918 R M := by
  have hn := hX.need_ge
  have hroom := hX.room
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hW := hX.win
  have hcM : M.code = X.m.code := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env X.top M := hW.after hcM
  have hae := hX.alloc
  have hheap : X.env.alloc.heap = 0xa0002008 := by rw [hae]; rfl
  have hAd : (0xa0002008#64 : Word).toNat = X.env.alloc.heap := by rw [hheap]; rfl
  have hcb2 : (kb :: cb :: X.live).erase cb = kb :: X.live := by
    rw [List.erase_cons_tail (by simpa using Ne.symm hcbk), List.erase_cons_head]
  have mc : cb ∈ kb :: cb :: X.live := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 mc
  have hgD := hD.site hae (lv := kb :: cb :: X.live) (b := cb) mc hcb2 hd' hAd
  have hcs : cb.size = 256 := hCh.2.2.1.2.1.trans (alignSize_eq ⟨32, rfl⟩ (by decide))
  have hcbn : (BitVec.ofNat 64 cb.addr).toNat = cb.addr := by
    have := hCh.2.2.1.2.2.2.2.1; rw [hae] at this; simp only [AllocEnv.image] at this
    rw [BitVec.toNat_ofNat]; omega
  have hal := hX.align
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hFM, hstM, -⟩ := id hF
  have hAS := AllocAtS.intro hA
  have eA : (0xa0002008#64 : Word).toNat = 0xa0002008 := rfl
  unfold At
  rv_introT hR
  rv_symTH hp stop [4928] with [hL, hn] using [hgD]
  · -- the epilogue (label 2464)
    have hin := live_in hA fun b hb => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)
    have e228 := at_toNat hX (o := 0x228) (by omega)
    have hle : (X.at_ 0x228).toNat ≤ X.top.toNat := by rw [e228]; omega
    have hsle : X.sp.toNat ≤ (X.at_ 0x228).toNat := by rw [e228]; omega
    have hAst : X.env.alloc.heap ≤ (0xa0002008#64 : Word).toNat ∧
        (0xa0002008#64 : Word).toNat < X.env.alloc.heap + X.env.alloc.statSize := by rw [hae]; decide
    have hW0 : ∀ a, (StepW X.env (kb :: X.live) X.sp a ∨ a = 0xa0002008#64) →
        StepW X.env X.live (X.at_ 0x228) a := by
      rintro a (h | rfl)
      · exact h.mono (fun b hb => List.mem_cons_of_mem _ hb) hsle
      · exact .inr (.inr (.inl hAst))
    obtain ⟨hs8, hsw, hos⟩ := slot_num hX hF.1 hF.2.1
    have hk : ∀ o, 0x228 ≤ o → o < 0x290 →
        (m1.setMem 0xa0002008#64 (m1.getMem 0xa0002008#64 - r1 .x11)).getMem (X.sp + BitVec.ofNat 64 o) =
          M.getMem (X.sp + BitVec.ofNat 64 o) := fun o h1 h2 => keep_slot hX (FrameW.refl _ M) hsw hret1_14 eA h1 h2
    have hf0 : FrameW (fun a => StepW X.env (kb :: X.live) X.sp a ∨ a = 0xa0002008#64) M
        (m1.setMem 0xa0002008#64 (m1.getMem 0xa0002008#64 - r1 .x11)) := fun a ha => by
      rw [MachineState.getMem_setMem_ne fun h => ha (.inr h)]; exact hret1_14 a fun h => ha (.inl h)
    have hsS : X.env.Static (m1.setMem 0xa0002008#64 (m1.getMem 0xa0002008#64 - r1 .x11)) := by
      refine EnvH.static_setMem hret1_15 ?_
      obtain ⟨-, -, -, -, ho⟩ := X.env.alloc_ok
      rw [eA]; omega
    have hcd : (m1.setMem 0xa0002008#64 (m1.getMem 0xa0002008#64 - r1 .x11)).code = X.m.code := by
      simp only [MachineState.code_setMem]; rw [hret1_19]; exact hcM
    have hAg := hret1_18.get
    generalize m1.setMem 0xa0002008#64 (m1.getMem 0xa0002008#64 - r1 .x11) = m' at hk hf0 hsS hcd hAg ⊢
    have hfw : FrameW X.Wr X.m m' := hFM.trans hf0 fun a ha => by
      rcases ha with h | rfl
      · exact h.heapW (fun c hc _ => List.mem_cons_of_mem _ hc) (by rw [hF.2.1]; omega)
      · exact .inr (.inr (.inl hAst))
    have hkeep : ∀ a, ¬ LowW X a → m'.getMem a = M.getMem a := fun a ha => hf0 a fun h => ha (.inl (hW0 a h))
    have hsl : ∀ o, o < 64 → m'.getMem (X.regs .x10 + BitVec.ofNat 64 o) =
        M.getMem (X.regs .x10 + BitVec.ofNat 64 o) := fun o ho =>
      hkeep _ (slot_notLow hX hF (by rw [toNat_add_ofNat (by omega)]; omega)
        (by rw [toNat_add_ofNat (by omega)]; omega))
    have hbW : ∀ b ∈ kb :: X.live, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size →
        ¬ (StepW X.env (kb :: X.live) X.sp x ∨ x = 0xa0002008#64) := fun b hb x h1 h2 => by
      have hb' : b ∈ kb :: cb :: X.live := by
        rcases List.mem_cons.1 hb with rfl | h
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
      rintro (h | rfl)
      · exact blk_notW' hA hb' hb h1 h2 h
      · have hc := hA.1.2.2.1.block b hb'
        rw [hA.1.1, hA.1.2.1] at hc
        simp only [Hole.stop] at hc
        have hat : X.env.alloc.top = 0x78000000 := by rw [hae]; rfl
        omega
    have ad : ∀ a b : Nat,
        X.regs .x10 + BitVec.ofNat 64 a + BitVec.ofNat 64 b = X.regs .x10 + BitVec.ofNat 64 (a + b) :=
      fun a b => by rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    have hT := Tr.keep hX hF.1 hF.2.1 hin hCh.2.1 hf0 fun a h => (hW0 a h).mono (fun b hb => hb) hle
    refine b_epi hp hX hRet (fr_of_slots hF hk rfl hfw hsS hcd) fun r' => ?_
    refine ⟨_, _, hAg, ⟨fun c hc _ => List.mem_cons_of_mem _ hc, fun c hc hcl => ?_⟩, ?_⟩
    · rcases List.mem_cons.1 hc with rfl | h
      · simpa only [Hole.stop] using hkbt
      · exact absurd h hcl
    unfold RingSwitchPost
    rw [ringSwitch_some hCh.1]
    refine ⟨?_, ?_, ⟨[kb], by simp, by simpa using hkF.1, ⟨?_, ?_⟩, ?_⟩, hT.1, hT.2⟩
    · obtain ⟨cap, hcap, -, hcl, -⟩ := evec_buf hV
      simp only [GenF.Layouts.ResultERingWeight.tagOffset, GenF.Layouts.ResultERingWeight.Err.tag]
      rw [hsl _ (by decide), hS.2.2.1, hcap]
      intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.reducePow] at this hcl
      omega
    · rw [← tgtAcc_eight]
      simp only [EAtH, GenF.Layouts.ResultERingWeight.Ok.f0, GenF.Layouts.ERingWeight.f0, GenF.Layouts.E.c0,
        GenF.Layouts.E.c1, ad, Nat.reduceAdd]
      rw [hsl _ (by decide), hsl _ (by decide), BitVec.add_zero]
      exact ⟨hS.1, hS.2.1⟩
    · refine (EVecAtH.move hV (M' := M)
        (a' := X.regs .x10 + BitVec.ofNat 64 rwOff + BitVec.ofNat 64 GenF.Layouts.RingWeight.point) ?_
        fun _ _ _ _ _ => rfl).keep hf0 ⟨?_, ?_, ?_⟩ fun b hb => hbW b (List.mem_cons_of_mem _ (hF.1.2.2.1 b hb))
      · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, rwOff,
          GenF.Layouts.ResultERingWeight.Ok.f0, GenF.Layouts.ERingWeight.f1, GenF.Layouts.RingWeight.point,
          GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, ad, Nat.reduceAdd, BitVec.add_zero]
        exact ⟨hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1⟩
      all_goals
        refine fun h => slot_notLow hX hF ?_ ?_ (.inl (hW0 _ h)) <;>
          simp only [rwOff, GenF.Layouts.ResultERingWeight.Ok.f0, GenF.Layouts.ERingWeight.f1,
            GenF.Layouts.RingWeight.point, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, ad,
            Nat.reduceAdd] <;>
          rw [toNat_add_ofNat (by omega)] <;> omega
    · have hkbn : (BitVec.ofNat 64 kb.addr).toNat = kb.addr := by
        have := hkF.2.2.2.2.1; rw [hae] at this; rw [BitVec.toNat_ofNat]; simp [AllocEnv.image] at this; omega
      have hl := rc_len (pre_length hCh.1)
      have hEk' := elistAtH_keep hEk hf0 fun a h1 h2 => hbW kb (List.mem_cons_self ..) a (by rwa [hkbn] at h1)
        (by
          rw [hkbn] at h2; simp only [List.length_map, hl] at h2
          rw [hkF.2.1, alignSize_eq ⟨128, rfl⟩ (by decide)]; omega)
      simp only [rwOff, GenF.Layouts.ResultERingWeight.Ok.f0, GenF.Layouts.ERingWeight.f1,
        GenF.Layouts.RingWeight.coefficients, ad, Nat.reduceAdd]
      refine ⟨64, BitVec.ofNat 64 kb.addr, [kb], List.replicate 64 [], ?_, ?_, ?_, by simp [hl], by decide, ?_,
        .inr ⟨by decide, kb, rfl, hkbn.symm, ?_⟩, by simp [hl], fun k h _ => ⟨hEk'.2 k h, List.getElem_replicate ..⟩,
        by rw [List.flatten_eq_nil_iff.2 fun l hl => List.eq_of_mem_replicate hl, List.append_nil]⟩
      · simp only [GenF.Layouts.Vec.cap, ad, Nat.reduceAdd]; rw [hsl _ (by decide)]; exact hS.2.2.2.2.2.1
      · simp only [GenF.Layouts.Vec.ptr, ad, Nat.reduceAdd]; rw [hsl _ (by decide)]; exact hS.2.2.2.2.2.2.1
      · simp only [GenF.Layouts.Vec.len, ad, Nat.reduceAdd, List.length_map, hl]; rw [hsl _ (by decide)]
        exact hS.2.2.2.2.2.2.2
      · have := hkF.2.2.2.2.1; rw [hae] at this; simp [AllocEnv.image] at this
        rw [hkbn]; simp only [GenF.Layouts.E.byteSize]; omega
      · rw [hkF.2.1]; rfl
    · simp only [rwOff, GenF.Layouts.ResultERingWeight.Ok.f0, GenF.Layouts.ERingWeight.f1,
        GenF.Layouts.RingWeight.coefficients, GenF.Layouts.Vec.cap, Nat.reduceAdd]
      rw [hsl _ (by decide)]; exact hS.2.2.2.2.2.1

/-- The frame words the result's copy stores (labels 2440 to 2445). -/
def StoW (X : Ctx) (a : Word) : Prop := (X.at_ 0x1c8).toNat ≤ a.toNat ∧ a.toNat < (X.at_ 0x1f8).toNat

/-- The result's slot. -/
def SlotW (X : Ctx) (a : Word) : Prop := (X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + 64

/-- **The stores of the result**, as two frames: the frame's copy, then the slot; `o_free` after. -/
theorem o_mid {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hX : X.Ok need)
    (hD : Alloc.Deallocate.DeallocSpecTC X.env p L.deallocate.idx
      GenF.Needs.LinkedListAllocator.Hole.HoleList.Deallocate)
    (hRet : Ret X p Q rest) {r : Reg → Word} {M : MachineState} (hF : Fr X r M) (hI : Inp X M)
    {chs : List LeanVM.Parameters.E} {t' : Model.TState} {cb kb : Hole} (hCh : Ch X M 16 chs t' cb)
    (hkF : Fresh X kb 1024) (hcbk : cb ≠ kb) (hkbt : kb.addr + kb.size ≤ X.τ + ringSwitchD)
    (hEk : EListAtH M (BitVec.ofNat 64 kb.addr) ((Model.ringCoefficientsRust (chs.take 8) (chs.drop 8)).map
      Model.limbs))
    {δ : Nat} (hH : Hp X M (kb :: cb :: X.live) δ) {Ms M' : MachineState} (hf1 : FrameW (StoW X) M Ms)
    (hc1 : Ms.code = M.code) (hf2 : FrameW (SlotW X) Ms M') (hc2 : M'.code = Ms.code)
    (hS : M'.getMem (X.regs .x10) = (Model.limbs (tgtAcc (X.images (chs.drop 8)) (chs.take 8) 8).1).1 ∧
      M'.getMem (X.regs .x10 + 8#64) = (Model.limbs (tgtAcc (X.images (chs.drop 8)) (chs.take 8) 8).1).2 ∧
      M'.getMem (X.regs .x10 + 16#64) = M.getMem (X.regs .x11) ∧
      M'.getMem (X.regs .x10 + 24#64) = M.getMem (X.regs .x11 + 8#64) ∧
      M'.getMem (X.regs .x10 + 32#64) = M.getMem (X.regs .x11 + 16#64) ∧
      M'.getMem (X.regs .x10 + 40#64) = 64#64 ∧ M'.getMem (X.regs .x10 + 48#64) = BitVec.ofNat 64 kb.addr ∧
      M'.getMem (X.regs .x10 + 56#64) = 64#64)
    {R : Reg → Word} (hR : R .x2 = X.sp ∧ R .x9 = 0xa0002008#64 ∧ R .x10 = 0xa0002010#64 ∧
      R .x11 = BitVec.ofNat 64 cb.addr ∧ R .x12 = 8#64 ∧ R .x13 = 0x100#64) :
    At X p i Q rest 4918 R M' := by
  have hn := hX.need_ge
  have hroom := hX.room
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hcM : M.code = X.m.code := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨g, hA, -⟩ := id hH
  have hin := live_in hA fun b hb => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)
  have e228 := at_toNat hX (o := 0x228) (by omega)
  have e1c8 := at_toNat hX (o := 0x1c8) (by omega)
  have e1f8 := at_toNat hX (o := 0x1f8) (by omega)
  have hsto : ∀ a, StoW X a → X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat := fun a h => by
    unfold StoW at h; omega
  have hfL : FrameW (LowW X) M Ms := hf1.mono fun a h => .inl (StepW.stack (hsto a h).1 (by
    have := h.2; omega))
  have hFs : Fr X R Ms := Fr.keepL hX hF hR.1 hfL hc1
  have hIs : Inp X Ms := Inp.keepL hX hF hI hin hfL
  have hTs : Tr X t' Ms := Tr.keep hX hF.1 hF.2.1 hin hCh.2.1 hf1 fun a h => StepW.stack (hsto a h).1 (hsto a h).2
  have hcb : (BitVec.ofNat 64 cb.addr).toNat = cb.addr := by
    have := hCh.2.2.1.2.2.2.2.1; rw [hX.alloc] at this; rw [BitVec.toNat_ofNat]; simp [AllocEnv.image] at this
    omega
  have hkb : (BitVec.ofNat 64 kb.addr).toNat = kb.addr := by
    have := hkF.2.2.2.2.1; rw [hX.alloc] at this; rw [BitVec.toNat_ofNat]; simp [AllocEnv.image] at this; omega
  have h256 : alignSize 256 = 256 := alignSize_eq ⟨32, rfl⟩ (by decide)
  have h1024 : alignSize 1024 = 1024 := alignSize_eq ⟨128, rfl⟩ (by decide)
  have hl := rc_len (pre_length hCh.1)
  have hEcs : EListAtH Ms (BitVec.ofNat 64 cb.addr) (chs.map Model.limbs) :=
    elistAtH_keep hCh.2.2.2 hf1 fun a h1 h2 hw => by
      have hsz := hCh.2.2.1.2.1
      rw [h256] at hsz
      rw [hcb] at h1 h2
      simp only [List.length_map, pre_length hCh.1] at h2
      exact blk_notW' hA (b := cb) (lv' := kb :: cb :: X.live) (by simp) (by simp) (sp := X.top) h1 (by omega)
        (StepW.stack (hsto a hw).1 (hsto a hw).2)
  have hEks : EListAtH Ms (BitVec.ofNat 64 kb.addr)
      ((Model.ringCoefficientsRust (chs.take 8) (chs.drop 8)).map Model.limbs) :=
    elistAtH_keep hEk hf1 fun a h1 h2 hw => by
      have hsz := hkF.2.1
      rw [h1024] at hsz
      rw [hkb] at h1 h2
      simp only [List.length_map, hl] at h2
      exact blk_notW' hA (b := kb) (lv' := kb :: cb :: X.live) (by simp) (by simp) (sp := X.top) h1 (by omega)
        (StepW.stack (hsto a hw).1 (hsto a hw).2)
  obtain ⟨hs8, hsw, hos⟩ := slot_num hX hF.1 hF.2.1
  have hHs : Hp X Ms (kb :: cb :: X.live) δ :=
    Hp.keep hX hH (fun b hb => by simp [hb]) hos hf1 fun a h => .inl (hsto a h)
  -- the slot's stores
  have hlay := X.env.layout
  have hfa := hX.facts
  unfold WinFacts at hfa
  have hss := X.env.stat_le_stack
  have hok := X.env.alloc_ok.2.2.1
  have hab : X.env.alloc.bottom = 0x20000000 := by rw [hX.alloc]; rfl
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  obtain ⟨hPs, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hFMs, hstMs, -⟩ := id hFs
  obtain ⟨-, -, hbpl, ⟨hbsl, -, -, -, -, -, -, aST, aSQ, aSB⟩, -, h8, hrh, hoh, aHS, -, hbp, -⟩ := id hF.1
  have aH := away_read hF.2.1 (by decide) hrh hoh h8
  simp only [GenF.Layouts.Vec.byteSize, GenF.Layouts.ResultERingWeight.byteSize, GenF.Layouts.Transcript.byteSize,
    GenF.Layouts.Proof.byteSize] at aH aHS aST aSQ aSB
  unfold Apart at aHS aST aSQ aSB
  have hk : ∀ o, 0x228 ≤ o → o < 0x290 → M'.getMem (X.sp + BitVec.ofNat 64 o) = Ms.getMem (X.sp + BitVec.ofNat 64 o) :=
    fun o h1 h2 => hf2 _ fun h => by
      have := eo hX (o := o) (by omega)
      unfold SlotW at h; rw [this] at h
      have := at_toNat hX (o := 0) (by omega); simp only [Ctx.at_, BitVec.add_zero] at this
      omega
  have hFr : Fr X R M' := fr_of_slots hFs (fun o h1 h2 => (hk o h1 h2).trans (rfl)) hR.1
    (hFMs.trans hf2 fun a h => .inr (.inl (.inl (by simp only [GenF.Layouts.ResultERingWeight.byteSize]; exact h))))
    (X.env.static_frameW hstMs hf2 fun a h => by unfold SlotW at h; omega) (hc2.trans (hc1.trans hcM))
  have hhS : ∀ o, o < 24 → ¬ SlotW X (X.regs .x11 + BitVec.ofNat 64 o) := fun o ho h => by
    unfold SlotW at h; rw [toNat_add_ofNat (by have := aH.2.1; omega)] at h; omega
  have hhd : ∀ o, o < 24 → M'.getMem (X.regs .x11 + BitVec.ofNat 64 o) = M.getMem (X.regs .x11 + BitVec.ofNat 64 o) :=
    fun o ho => (hf2 _ (hhS o ho)).trans (hf1 _ fun h => by
      unfold StoW at h; rw [toNat_add_ofNat (by have := aH.2.1; omega)] at h; have := aH.1; omega)
  have hV' : EVecAtH M' (X.regs .x11) (X.point.map Model.limbs) X.bp :=
    hIs.1.keep hf2 ⟨hhS _ (by decide), hhS _ (by decide), hhS _ (by decide)⟩ fun b hb x h1 h2 hw => by
      have := (hbp b hb).2.1
      unfold Apart at this
      simp only [GenF.Layouts.ResultERingWeight.byteSize] at this
      have hib := hin b (hbpl b hb)
      unfold InHeapB at hib
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      unfold SlotW at hw
      omega
  obtain ⟨hT1, hq⟩ := hTs
  have hn' := hT1.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn'
  have e : (X.regs .x14 + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat = (X.regs .x14).toNat + 328 := by
    rw [toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)]
  have hq' : proofAddr M' (X.regs .x14) = proofAddr Ms (X.regs .x14) := hf2 _ fun hw => by
    unfold SlotW at hw; rw [e] at hw; omega
  have hT' : Tr X t' M' := ⟨hT1.keep hf2 (fun x h1 h2 hw => by
      simp only [GenF.Layouts.Transcript.byteSize] at h2; unfold SlotW at hw; omega)
    (fun x h1 h2 hw => by
      rw [hq] at h1 h2; simp only [GenF.Layouts.Proof.byteSize] at h2; unfold SlotW at hw; omega)
    (fun b hb x h1 h2 hw => by
      have := aSB b hb
      have hib := hin b (hbsl b hb)
      unfold InHeapB at hib
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      unfold SlotW at hw
      omega), hq'.trans hq⟩
  have hEc' : EListAtH M' (BitVec.ofNat 64 cb.addr) (chs.map Model.limbs) :=
    elistAtH_keep hEcs hf2 fun a h1 h2 hw => by
      have := hCh.2.2.1.2.2.2.2.2.1
      unfold Apart at this
      simp only [GenF.Layouts.ResultERingWeight.byteSize] at this
      have hsz := hCh.2.2.1.2.1
      rw [h256] at hsz
      rw [hcb] at this h1 h2
      simp only [List.length_map, pre_length hCh.1] at h2
      unfold SlotW at hw
      omega
  have hEk' : EListAtH M' (BitVec.ofNat 64 kb.addr)
      ((Model.ringCoefficientsRust (chs.take 8) (chs.drop 8)).map Model.limbs) :=
    elistAtH_keep hEks hf2 fun a h1 h2 hw => by
      have := hkF.2.2.2.2.2.1
      unfold Apart at this
      simp only [GenF.Layouts.ResultERingWeight.byteSize] at this
      have hsz := hkF.2.1
      rw [h1024] at hsz
      rw [hkb] at this h1 h2
      simp only [List.length_map, hl] at h2
      unfold SlotW at hw
      omega
  obtain ⟨g', hA', -⟩ := Hp.keep hX hHs (fun b hb => by simp [hb]) hos hf2 fun a h => .inr h
  have h0 := hhd 0 (by decide)
  rw [BitVec.add_zero] at h0
  exact o_free hp hL hX hD hRet hFr hV' ⟨hCh.1, hT', hCh.2.2.1, hEc'⟩ hkF hcbk hkbt hEk' hA'
    ⟨hS.1, hS.2.1, hS.2.2.1.trans h0.symm, hS.2.2.2.1.trans (hhd 8 (by decide)).symm,
      hS.2.2.2.2.1.trans (hhd 16 (by decide)).symm, hS.2.2.2.2.2⟩
    hR

-- One executor run over the fourteen stores and the loads before them.
set_option maxHeartbeats 1000000 in
set_option rv_sym.heap true in
/-- **The result written** (labels 2433 to 2458): the point's header and the coefficients' `Vec` copied to the
frame, then the slot's eight words; `o_mid` after. -/
theorem o_tail {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hX : X.Ok need)
    (hD : Alloc.Deallocate.DeallocSpecTC X.env p L.deallocate.idx
      GenF.Needs.LinkedListAllocator.Hole.HoleList.Deallocate)
    (hRet : Ret X p Q rest) {r : Reg → Word} {M : MachineState} (hF : Fr X r M) (hI : Inp X M)
    {chs : List LeanVM.Parameters.E} {t' : Model.TState} {cb kb : Hole} (hCh : Ch X M 16 chs t' cb)
    (hFx : Fx X M cb) (hkF : Fresh X kb 1024) (hcbk : cb ≠ kb) (hkbt : kb.addr + kb.size ≤ X.τ + ringSwitchD)
    (hk0 : M.getMem (X.at_ 0x1b0) = 64#64 ∧ M.getMem (X.at_ 0x1b8) = BitVec.ofNat 64 kb.addr ∧
      M.getMem (X.at_ 0x1c0) = 64#64)
    (hEk : EListAtH M (BitVec.ofNat 64 kb.addr) ((Model.ringCoefficientsRust (chs.take 8) (chs.drop 8)).map
      Model.limbs))
    {δ : Nat} (hH : Hp X M (kb :: cb :: X.live) δ)
    (hR : r .x8 = 0xa0002010#64 ∧ r .x9 = 0xa0002008#64 ∧
      r .x18 = (Model.limbs (tgtAcc (X.images (chs.drop 8)) (chs.take 8) 8).1).1 ∧
      r .x19 = (Model.limbs (tgtAcc (X.images (chs.drop 8)) (chs.take 8) 8).1).2) :
    At X p i Q rest 4866 r M := by
  have hn := hX.need_ge
  have hroom := hX.room
  have hal := hX.align
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hW := hX.win
  have hcM : M.code = X.m.code := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env X.top M := hW.after hcM
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  have h2 : r .x2 = X.sp := hF.2.2.1
  obtain ⟨hR8, hR9, hR18, hR19⟩ := hR
  have hx0 : M.getMem X.sp = X.regs .x11 := by
    have := hFx.1; simpa only [Ctx.at_, BitVec.add_zero] using this
  have hx8 : M.getMem (X.sp + 8#64) = X.regs .x10 := hFx.2.1
  obtain ⟨hs8, hsw, -⟩ := slot_num hX hF.1 hF.2.1
  obtain ⟨-, -, -, -, -, h8, hrh, -⟩ := id hF.1
  rw [hF.2.1] at hrh
  simp only [GenF.Layouts.Vec.byteSize] at hrh
  have hhw : 0x10000000 ≤ (X.regs .x11).toNat ∧ (X.regs .x11).toNat + 24 ≤ 0x78000000 ∨
      0xa0000000 ≤ (X.regs .x11).toNat ∧ (X.regs .x11).toNat + 24 ≤ 0xc0000000 := by
    rcases hrh with h | ⟨h, -⟩
    · omega
    · rw [inWindow_iff, BitVec.toNat_ofNat] at h; omega
  have hfa := hX.facts
  unfold WinFacts at hfa
  have wS : ∀ o, o + 8 ≤ 64 → inWindow (X.regs .x10 + BitVec.ofNat 64 o) 8 = true := fun o ho => by
    rw [inWindow_iff, toNat_add_ofNat (by omega)]; omega
  have aS : ∀ o, o % 8 = 0 → o < 64 → (X.regs .x10 + BitVec.ofNat 64 o).toNat % 8 = 0 := fun o h1 h2 => by
    rw [toNat_add_ofNat (by omega)]; omega
  have wS0 : inWindow (X.regs .x10) 8 = true := by rw [inWindow_iff]; omega
  have wH : ∀ o, o + 8 ≤ 24 → inWindow (X.regs .x11 + BitVec.ofNat 64 o) 8 = true := fun o ho => by
    rw [inWindow_iff, toNat_add_ofNat (by omega)]; omega
  have aH : ∀ o, o % 8 = 0 → o < 24 → (X.regs .x11 + BitVec.ofNat 64 o).toNat % 8 = 0 := fun o h1 h2 => by
    rw [toNat_add_ofNat (by omega)]; omega
  have wH0 : inWindow (X.regs .x11) 8 = true := by rw [inWindow_iff]; omega
  have nc : ∀ {M' : MachineState} {x : Word}, M'.code = M.code → inWindow x 8 = true → noCodeAt M' x 8 = true :=
    fun hc hx => WindowsH.noCodeAt_of_code hWM hc hx (by decide)
  unfold At
  rv_introT h2
  rv_symTH hp stop [4918] with [hL, hn]
  rw [hx8, hx0]
  have k1 : M.getMem (X.sp + 432#64) = 64#64 := hk0.1
  have k2 : M.getMem (X.sp + 440#64) = BitVec.ofNat 64 kb.addr := hk0.2.1
  have k3 : M.getMem (X.sp + 448#64) = 64#64 := hk0.2.2
  have t8 : (X.regs .x10 + 8#64).toNat = (X.regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have t16 : (X.regs .x10 + 16#64).toNat = (X.regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have t24 : (X.regs .x10 + 24#64).toNat = (X.regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
  have t32 : (X.regs .x10 + 32#64).toNat = (X.regs .x10).toNat + 32 := toNat_add_ofNat (by omega)
  have t40 : (X.regs .x10 + 40#64).toNat = (X.regs .x10).toNat + 40 := toNat_add_ofNat (by omega)
  have t48 : (X.regs .x10 + 48#64).toNat = (X.regs .x10).toNat + 48 := toNat_add_ofNat (by omega)
  have t56 : (X.regs .x10 + 56#64).toNat = (X.regs .x10).toNat + 56 := toNat_add_ofNat (by omega)
  have e1c8 := at_toNat hX (o := 0x1c8) (by omega)
  have e1f8 := at_toNat hX (o := 0x1f8) (by omega)
  refine o_mid hp hL hX hD hRet hF hI hCh hkF hcbk hkbt hEk hH (Ms := ?Ms) ?hf1 ?hc1 ?hf2 ?hc2 ?hS ?hR
  case hf2 =>
    iterate 8 refine FrameW.setMem ?_ ?_
    · exact FrameW.refl _ _
    all_goals
      unfold SlotW
      omega
  case hc2 => simp only [MachineState.code_setMem]
  case hf1 =>
    iterate 6 refine FrameW.setMem ?_ ?_
    · exact FrameW.refl _ _
    all_goals
      unfold StoW
      rw [e1c8, e1f8, eo hX (by omega)]; omega
  case hc1 => simp only [MachineState.code_setMem]
  case hS =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := (simp only [t8, t16, t24, t32, t40, t48, t56]; omega)) only [gne,
        MachineState.getMem_setMem_eq, k1, k2, k3, hR18, hR19]
  case hR =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfs
    exacts [hR9, hR8, hFx.2.2.2.2.2.2]

end O

open Late O in
-- One executor run over both arms of `|s| = 0`, one of them through `deallocate`.
set_option maxHeartbeats 340000 in
set_option rv_sym.heap true in
/-- **Part O** (labels 2420 to 2432, then `o_tail`): `TgtDone` to the contract's return; where `s` is not empty, the
images' block freed first. -/
theorem partO {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hX : X.Ok need)
    (hD : Alloc.Deallocate.DeallocSpecTC X.env p L.deallocate.idx
      GenF.Needs.LinkedListAllocator.Hole.HoleList.Deallocate)
    (hRet : Ret X p Q rest) {r : Reg → Word} {M : MachineState} (hT : TgtDone X r M) :
    At X p i Q rest 4840 r M := by
  obtain ⟨hF, hI, chs, t', cb, kb, ibs, hIm, hTg, h18, h19⟩ := hT
  obtain ⟨hCh, hFx, hkF, hcbk, hkbt, k1, k2, k3, hEk, hd0, hib, hH⟩ := hIm
  have hx13 : X.regs .x13 = BitVec.ofNat 64 X.s.length := hF.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hsl := s_len hF
  have hn := hX.need_ge
  have hroom := hX.room
  have hal := hX.align
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hW := hX.win
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  have hcM : M.code = X.m.code := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env X.top M := hW.after hcM
  have hstM : X.env.Static M := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hae := hX.alloc
  have hheap : X.env.alloc.heap = 0xa0002008 := by rw [hae]; rfl
  have hAd : (0xa0002008#64 : Word).toNat = X.env.alloc.heap := by rw [hheap]; rfl
  have hab : X.env.alloc.bottom = 0x20000000 := by rw [hae]; rfl
  have hat : X.env.alloc.top = 0x78000000 := by rw [hae]; rfl
  have h2 : r .x2 = X.sp := hF.2.2.1
  have f10 : M.getMem (X.sp + 16#64) = 0xa0002008#64 := hFx.2.2.1
  have f18 : M.getMem (X.sp + 24#64) = 0xa0002010#64 := hFx.2.2.2.1
  have f48 : M.getMem (X.sp + 72#64) = BitVec.ofNat 64 X.s.length := hFx.2.2.2.2.2.1.trans hx13
  have fd0 : M.getMem (X.sp + 208#64) = BitVec.ofNat 64 (16 * X.s.length) := hd0
  rcases hib with ⟨hs0, rfl⟩ | ⟨ib, rfl, hibF, hibc, hibk, hf0⟩
  · simp only [List.nil_append] at hH
    rw [hs0] at f48
    unfold At
    rv_introT h2
    rv_symTH hp stop [4866, 4850] with [hL, hn]
    · refine o_tail hp hL hX hD hRet ⟨hF.1, hF.2.1, by rfs, hF.2.2.2⟩ hI hCh hFx hkF hcbk hkbt ⟨k1, k2, k3⟩ hEk hH ?_
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rfs
      exacts [f18, f10, h18, h19]
    · exact absurd (f48.trans (by simp)) hc
  · simp only [List.singleton_append] at hH
    have hibn : (BitVec.ofNat 64 ib.addr).toNat = ib.addr := by
      have := hibF.2.2.2.2.1; rw [hat] at this; rw [BitVec.toNat_ofNat]; omega
    have hs0 : X.s ≠ [] := fun h => by
      have h8 := hTg.2 h
      unfold ibAddr at h8
      rw [hf0] at h8
      have := congrArg BitVec.toNat h8
      have := hibF.2.2.2.1
      rw [hibn] at *
      simp only [BitVec.toNat_ofNat] at *
      omega
    have hsp : 0 < X.s.length := List.length_pos_iff.2 hs0
    obtain ⟨g, hA, hhi⟩ := id hH
    have hAS : AllocAtS X.env M g (ib :: kb :: cb :: X.live) := ⟨hA⟩
    obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 (List.mem_cons_self ..)
    have hgD := hD.site hae (lv := ib :: kb :: cb :: X.live) (rest := kb :: cb :: X.live) (b := ib)
      (List.mem_cons_self ..) (List.erase_cons_head _ _) hd' hAd
    have ff0 : M.getMem (X.sp + 240#64) = BitVec.ofNat 64 ib.addr := hf0
    unfold At
    rv_introT h2
    rv_symTH hp stop [4866] with [hL, hn] using [hgD]
    · have := congrArg BitVec.toNat (f48.symm.trans hc)
      simp only [BitVec.toNat_ofNat] at this
      omega
    · simp only [Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]; rfs
      rw [fd0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hibF.2.1.symm
    · rw [f10]
      have hin := live_in hA fun b hb => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
      have e228 := at_toNat hX (o := 0x228) (by omega)
      have hle : (X.at_ 0x228).toNat ≤ X.top.toNat := by rw [e228]; omega
      have hsle : X.sp.toNat ≤ (X.at_ 0x228).toNat := by rw [e228]; omega
      have hAst : X.env.alloc.heap ≤ (0xa0002008#64 : Word).toNat ∧
          (0xa0002008#64 : Word).toNat < X.env.alloc.heap + X.env.alloc.statSize := by rw [hae]; decide
      have hW0 : ∀ a, (StepW X.env (kb :: cb :: X.live) X.sp a ∨ a = 0xa0002008#64) →
          StepW X.env X.live (X.at_ 0x228) a := by
        rintro a (h | rfl)
        · exact h.mono (fun b hb => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) hsle
        · exact .inr (.inr (.inl hAst))
      have hf0 : FrameW (fun a => StepW X.env (kb :: cb :: X.live) X.sp a ∨ a = 0xa0002008#64) M
          (m1.setMem 0xa0002008#64 (m1.getMem 0xa0002008#64 - r1 .x11)) := fun a ha => by
        rw [MachineState.getMem_setMem_ne fun h => ha (.inr h)]; exact hret1_14 a fun h => ha (.inl h)
      have hcd : (m1.setMem 0xa0002008#64 (m1.getMem 0xa0002008#64 - r1 .x11)).code = M.code := by
        simp only [MachineState.code_setMem]; exact hret1_19
      have hAg := hret1_18.get
      generalize m1.setMem 0xa0002008#64 (m1.getMem 0xa0002008#64 - r1 .x11) = m' at hf0 hcd hAg ⊢
      have hfL : FrameW (LowW X) M m' := hf0.mono fun a h => .inl (hW0 a h)
      have hlay := X.env.layout
      have hss := X.env.stat_le_stack
      have hok := X.env.alloc_ok.2.2.1
      have hkS : ∀ o, o < 0x290 → m'.getMem (X.sp + BitVec.ofNat 64 o) = M.getMem (X.sp + BitVec.ofNat 64 o) :=
        fun o ho => hf0 _ fun h => by
          have e := eo hX ho
          rcases h with h | h
          · exact not_stepW_hi (by omega) (by omega) h
          · have := congrArg BitVec.toNat h; rw [e] at this; omega
      have hbW : ∀ b ∈ kb :: cb :: X.live, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size →
          ¬ (StepW X.env (kb :: cb :: X.live) X.sp x ∨ x = 0xa0002008#64) := fun b hb x h1 h2 => by
        rintro (h | rfl)
        · exact blk_notW' hA (List.mem_cons_of_mem _ hb) hb h1 h2 h
        · have hc := hA.1.2.2.1.block b (List.mem_cons_of_mem _ hb)
          rw [hA.1.1, hA.1.2.1] at hc
          simp only [Hole.stop] at hc
          omega
      have hcb : (BitVec.ofNat 64 cb.addr).toNat = cb.addr := by
        have := hCh.2.2.1.2.2.2.2.1; rw [hat] at this; rw [BitVec.toNat_ofNat]; omega
      have hkb : (BitVec.ofNat 64 kb.addr).toNat = kb.addr := by
        have := hkF.2.2.2.2.1; rw [hat] at this; rw [BitVec.toNat_ofNat]; omega
      have hl := rc_len (pre_length hCh.1)
      refine o_tail hp hL hX hD hRet (Fr.keepL hX hF (by rfs) hfL hcd) (Inp.keepL hX hF hI hin hfL)
        ⟨hCh.1, Tr.keep hX hF.1 hF.2.1 hin hCh.2.1 hf0 fun a h => (hW0 a h).mono (fun b hb => hb) hle,
          hCh.2.2.1, elistAtH_keep hCh.2.2.2 hf0 fun a h1 h2 => hbW cb (by simp) a (by rwa [hcb] at h1) (by
            rw [hcb] at h2; simp only [List.length_map, pre_length hCh.1] at h2
            rw [hCh.2.2.1.2.1, alignSize_eq ⟨32, rfl⟩ (by decide)]; omega)⟩
        ⟨(hkS 0 (by decide)).trans hFx.1, (hkS 8 (by decide)).trans hFx.2.1, (hkS 16 (by decide)).trans hFx.2.2.1,
          (hkS 24 (by decide)).trans hFx.2.2.2.1, (hkS 32 (by decide)).trans hFx.2.2.2.2.1,
          (hkS 72 (by decide)).trans hFx.2.2.2.2.2.1, (hkS 64 (by decide)).trans hFx.2.2.2.2.2.2⟩
        hkF hcbk hkbt
        ⟨(hkS 432 (by decide)).trans k1, (hkS 440 (by decide)).trans k2, (hkS 448 (by decide)).trans k3⟩
        (elistAtH_keep hEk hf0 fun a h1 h2 => hbW kb (by simp) a (by rwa [hkb] at h1) (by
          rw [hkb] at h2; simp only [List.length_map, hl] at h2
          rw [hkF.2.1, alignSize_eq ⟨128, rfl⟩ (by decide)]; omega))
        ⟨_, hAg, Nat.le_add_left _ _⟩ ?_
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rfs
      exacts [f18, h18, h19]

/-- info: 'Rv64mc.ProofF.RingSwitch2.partO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms partO

end Rv64mc.ProofF.RingSwitch2
