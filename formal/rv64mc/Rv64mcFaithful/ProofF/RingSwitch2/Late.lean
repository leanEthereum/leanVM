/-
  Rv64mcFaithful.ProofF.RingSwitch2.Late

  **Helpers for parts K, M, N and O of `ring_switch`** (`Defs.lean`'s map).

  ## Main results

  * `psiHead`: the images' loop head (labels 1405 to 1415), `PsiHd k` to `PsiAt k 0`, shared by parts K and M
  * `k_keep`: what part K keeps of the coefficients' phase through the free and the allocation
  * `im_keepS`: `Im` kept by stores to the stack below the saved registers
-/

import Rv64mcFaithful.ProofF.RingSwitch2.B
import Rv64mcFaithful.ProofF.RingSwitch2.D

namespace Rv64mc.ProofF.RingSwitch2

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared.Contracts
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr AllocNew allocFacts)
open Rv64mc.GenF.Verifier.RingSwitch.RingSwitch (Link tmpl)
open LeanVM.Protocol.Verifier (gen)

namespace Late

variable {X : Ctx} {need : Nat}

/-- A frame slot below the saved registers, as a number. -/
theorem eo (hX : X.Ok need) {o : Nat} (ho : o < 0x290) : (X.sp + BitVec.ofNat 64 o).toNat = X.sp.toNat + o := by
  have h := at_toNat hX (o := o) (by omega)
  have h0 := at_toNat hX (o := 0) (by omega)
  simp only [Ctx.at_, BitVec.add_zero] at h h0
  omega

/-- A store's word read past other stores. -/
theorem gne {M : MachineState} {a b v : Word} (h : a.toNat ≠ b.toNat) : (M.setMem b v).getMem a = M.getMem a :=
  MachineState.getMem_setMem_ne (Tactic.ne_of_toNat h)

/-- **A frame slot through a free** (`deallocate`'s write set: the stack below `sp`, the static, the holes). -/
theorem rd_free (hX : X.Ok need) {lv : List Hole} {m1 Mc : MachineState}
    (h14 : ∀ a, ¬ StepW X.env lv X.sp a → m1.getMem a = Mc.getMem a) {o : Nat} (ho : o < 0x290) :
    m1.getMem (X.sp + BitVec.ofNat 64 o) = Mc.getMem (X.sp + BitVec.ofNat 64 o) := by
  have e := eo hX ho
  have hr := hX.room
  have hn := hX.need_ge
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hs := at_toNat hX (o := 0) (by omega)
  simp only [Ctx.at_, BitVec.add_zero] at hs
  exact h14 _ (not_stepW_hi (by omega) (by omega))

/-- **A frame slot through an allocation** (`allocate_first_fit`'s write set: a free's and its slot at `0x210`). -/
theorem rd_aff (hX : X.Ok need) {lv : List Hole} {m2 Mc : MachineState}
    (h14 : ∀ a, ¬(StepW X.env lv X.sp a ∨ a = X.sp + 528#64 ∨ a = X.sp + 528#64 + 8 ∨
      a = X.sp + 528#64 + 16) →
      m2.getMem a = Mc.getMem a) {o : Nat} (ho : o < 0x290) (h5 : o ≠ 528 ∧ o ≠ 536 ∧ o ≠ 544) :
    m2.getMem (X.sp + BitVec.ofNat 64 o) = Mc.getMem (X.sp + BitVec.ofNat 64 o) := by
  have e := eo hX ho
  have e5 := eo hX (o := 528) (by omega)
  have hr := hX.room
  have hn := hX.need_ge
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hs := at_toNat hX (o := 0) (by omega)
  simp only [Ctx.at_, BitVec.add_zero] at hs
  refine h14 _ fun h => ?_
  rcases h with h | h | h | h
  · exact not_stepW_hi (by omega) (by omega) h
  · have := congrArg BitVec.toNat h; rw [e] at this; omega
  · have := congrArg BitVec.toNat h; rw [e, BitVec.toNat_add, e5] at this; simp at this; omega
  · have := congrArg BitVec.toNat h; rw [e, BitVec.toNat_add, e5] at this; simp at this; omega

/-- The allocator kept by a store to a frame slot. -/
theorem allocAtS_stk (hX : X.Ok need) {M : MachineState} {g : LHeap} {lv : List Hole} {o : Nat} {w : Word}
    (h : AllocAtS X.env M g lv) (ho : o < 0x290) : AllocAtS X.env (M.setMem (X.sp + BitVec.ofNat 64 o) w) g lv := by
  have e := eo hX ho
  have hr := hX.room
  have hn := hX.need_ge
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hwf := hX.facts
  unfold WinFacts at hwf
  have hs := at_toNat hX (o := 0) (by omega)
  simp only [Ctx.at_, BitVec.add_zero] at hs
  exact h.keep (fun b h1 h2 => gne (by omega)) (fun b h1 h2 => gne (by omega))

/-- **A word of a block in use is in no step's write set** of a live set holding it. -/
theorem blk_notW {M : MachineState} {g : LHeap} {lv : List Hole} (hA : AllocAt X.env.alloc M g lv) {b : Hole}
    (hb : b ∈ lv) {sp a : Word} (h1 : b.addr ≤ a.toNat) (h2 : a.toNat < b.addr + b.size) :
    ¬ StepW X.env lv sp a := fun h => by
  have hc := (hA.1.2.2.1.block b hb)
  rw [hA.1.1, hA.1.2.1] at hc
  simp only [Hole.stop] at hc
  have hl := X.env.layout
  have hs := X.env.stat_le_stack
  have ho := X.env.alloc_ok.2.2.1
  rcases h with h | h | h | ⟨-, -, hp⟩
  · omega
  · exact h
  · omega
  · exact hp ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- The allocator's `used` word lies in a window, 8-aligned. -/
theorem A_win : inWindow (0xa0002008#64) 8 = true := by rw [inWindow_iff, BitVec.toNat_ofNat]; omega

theorem A_al : (0xa0002008#64 : Word).toNat % 8 = 0 := by rw [BitVec.toNat_ofNat]

/-- `n` shifted by four, `16 n` while it fits. -/
theorem shl4 {n : Nat} (h : 16 * n ≤ 0xc0000000) : ((BitVec.ofNat 64 n) <<< 4).toNat = 16 * n := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (a := n) (by omega)]; omega

/-- `s`'s bytes lie below the windows' top. -/
theorem s_len {r : Reg → Word} {M : MachineState} (hF : Fr X r M) : 16 * X.s.length ≤ 0xc0000000 := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨hrs, -⟩, hsa, -⟩, hsp, -⟩ := hF
  rcases hsa with h | h
  · simp [h]
  · unfold ReadOk at hrs
    simp only [GenF.Layouts.E.byteSize] at hrs
    rcases hrs with h0 | ⟨hw, -⟩
    · omega
    · rw [inWindow_iff, BitVec.toNat_ofNat] at hw
      have := (X.regs .x12).isLt
      omega

/-- The coefficients after the eight rows are `ring_coefficients`' (`f` of length eight). -/
theorem coefAcc_eight (chs : List LeanVM.Parameters.E) :
    (coefAcc (chs.take 8) (chs.drop 8) 8).1 = Model.ringCoefficientsRust (chs.take 8) (chs.drop 8) := by
  simp only [coefAcc, List.take_take, Nat.min_self]
  rfl



end Late

/-- `PMasks` but for `x5`, which the images' loop head (label 1405) holds as `i`. -/
def PM0 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (X.at_ 0x60) = 0xaaaaaaaaaaaaaaaa#64 ∧ M.getMem (X.at_ 0x128) = 0x5555555555555555#64 ∧
    M.getMem (X.at_ 0x168) = 0xff000000#64 ∧ M.getMem (X.at_ 0x170) = 0x3333333333333333#64 ∧
    M.getMem (X.at_ 0x178) = 0x5555555555555555#64 ∧ M.getMem (X.at_ 0x180) = 0x0f0f0f0f0f0f0f0f#64 ∧
    M.getMem (X.at_ 0x188) = 0xff00#64 ∧ M.getMem (X.at_ 0x190) = 0x2222222222222222#64 ∧
    M.getMem (X.at_ 0x198) = 0x1111111111111111#64 ∧ M.getMem (X.at_ 0x1a0) = 0x4444444444444444#64 ∧
    M.getMem (X.at_ 0x1a8) = 0x8888888888888888#64 ∧
    r .x1 = 0x3333333333333333#64 ∧ r .x18 = 0x3333333333333333#64 ∧
    r .x19 = 0x0f0f0f0f0f0f0f0f#64 ∧ r .x20 = 0x00ff00ff00ff00ff#64 ∧ r .x22 = 0x2222222222222222#64 ∧
    r .x23 = 0x1111111111111111#64 ∧ r .x24 = 0x0000ffff0000ffff#64 ∧ r .x25 = 0x00000000ffffffff#64 ∧
    r .x27 = 0x4444444444444444#64 ∧ r .x30 = 0x0f0f0f0f0f0f0f0f#64

/-- **The images' loop head** (label 1405, `i < |s|`): what `PsiAt i 0` keeps, before `s[i]` is loaded; `x5 = i`. -/
def PsiHd (X : Ctx) (i : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Inp X M ∧ PM0 X r M ∧ r .x5 = BitVec.ofNat 64 i ∧
    ∃ chs t' cb kb ibs, Im X M chs t' cb kb ibs ∧ i < X.s.length ∧
      M.getMem (X.at_ 0xd8) = BitVec.ofNat 64 (cb.addr + 0x88) ∧
      M.getMem (X.at_ 0xf8) = BitVec.ofNat 64 (cb.addr + 0x108) ∧
      EListAtH M (ibAddr M X) (((X.images (chs.drop 8)).take i).map Model.limbs)

namespace Late

variable {X : Ctx} {need : Nat}

/-- **A word of a block in use is in no step's write set** of any live set holding it. -/
theorem blk_notW' {M : MachineState} {g : LHeap} {lv lv' : List Hole} (hA : AllocAt X.env.alloc M g lv) {b : Hole}
    (hb : b ∈ lv) (hb' : b ∈ lv') {sp a : Word} (h1 : b.addr ≤ a.toNat) (h2 : a.toNat < b.addr + b.size) :
    ¬ StepW X.env lv' sp a := fun h => by
  have hc := (hA.1.2.2.1.block b hb)
  rw [hA.1.1, hA.1.2.1] at hc
  simp only [Hole.stop] at hc
  have hl := X.env.layout
  have hs := X.env.stat_le_stack
  have ho := X.env.alloc_ok.2.2.1
  rcases h with h | h | h | ⟨-, -, hp⟩
  · omega
  · exact h
  · omega
  · exact hp ⟨b, hb', by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- The lengths through `coefStep`'s fold. -/
theorem coef_len (l : List LeanVM.Parameters.E) (acc : List LeanVM.Parameters.E × List LeanVM.Parameters.E) :
    (l.foldl coefStep acc).1.length = acc.1.length + l.length * acc.2.length ∧
      (l.foldl coefStep acc).2.length = acc.2.length := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := ih (coefStep acc x)
    simp only [List.foldl_cons, coefStep, List.length_append, List.length_map] at h1 h2 ⊢
    refine ⟨by simp only [h1, List.length_cons]; ring, h2⟩

/-- The coefficients' length, `64` from sixteen challenges. -/
theorem rc_len {chs : List LeanVM.Parameters.E} (h : chs.length = 16) :
    (Model.ringCoefficientsRust (chs.take 8) (chs.drop 8)).length = 64 := by
  rw [← coefAcc_eight]; simp [coefAcc, (coef_len _ _).1, h]

/-- **What part K keeps** of the coefficients' phase through writes in the step's write set of the blocks still in
use, the frame's fixed words untouched: the frame, the inputs, the challenges and the transcript, `Fx`, the
coefficients. -/
theorem k_keep (hX : X.Ok need) {r R : Reg → Word} {M M' : MachineState} (hF : Fr X r M) (hI : Inp X M)
    {chs : List LeanVM.Parameters.E} {t' : Model.TState} {cb kb pw : Hole} (hCo : Co X M chs t' cb kb pw)
    (hEk : EListAtH M (BitVec.ofNat 64 kb.addr) ((coefAcc (chs.take 8) (chs.drop 8) 8).1.map Model.limbs))
    {g : LHeap} (hAg : AllocAt X.env.alloc M g (pw :: kb :: cb :: X.live))
    (hf : FrameW (StepW X.env (kb :: cb :: X.live) (X.at_ 0x228)) M M') (hc : M'.code = M.code) (h2 : R .x2 = X.sp)
    (hfx : ∀ o ∈ [0x0, 0x8, 0x10, 0x18, 0x20, 0x48, 0x40], M'.getMem (X.at_ o) = M.getMem (X.at_ o)) :
    Fr X R M' ∧ Inp X M' ∧ Ch X M' 16 chs t' cb ∧ Fx X M' cb ∧
      EListAtH M' (BitVec.ofNat 64 kb.addr)
        ((Model.ringCoefficientsRust (chs.take 8) (chs.drop 8)).map Model.limbs) := by
  obtain ⟨⟨hpre, hT, hFr, hE⟩, hFx, hkF, -, -, -, -, -⟩ := hCo
  have hin := live_in hAg fun b hb => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
  have e228 := at_toNat hX (o := 0x228) (by omega)
  have hfL : FrameW (LowW X) M M' := hf.mono fun a h =>
    .inl (h.mono (fun b hb => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) (le_refl _))
  have hcb : (BitVec.ofNat 64 cb.addr).toNat = cb.addr := by
    have := hFr.2.2.2.2.1; rw [hX.alloc] at this; rw [BitVec.toNat_ofNat]; simp [AllocEnv.image] at this; omega
  have hkb : (BitVec.ofNat 64 kb.addr).toNat = kb.addr := by
    have := hkF.2.2.2.2.1; rw [hX.alloc] at this; rw [BitVec.toNat_ofNat]; simp [AllocEnv.image] at this; omega
  have h256 : alignSize 256 = 256 := alignSize_eq ⟨32, rfl⟩ (by decide)
  have h1024 : alignSize 1024 = 1024 := alignSize_eq ⟨128, rfl⟩ (by decide)
  have hfa := hX.facts
  unfold WinFacts at hfa
  have hle : (X.at_ 0x228).toNat ≤ X.top.toNat := by
    have := hX.room; have := hX.need_ge; simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at *; rw [e228]; omega
  refine ⟨Fr.keepL hX hF h2 hfL hc, Inp.keepL hX hF hI hin hfL, show Ch X M' 16 chs t' cb from ⟨hpre,
    Tr.keep hX hF.1 hF.2.1 hin hT hf fun a h =>
      h.mono (fun b hb => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) hle,
    hFr, elistAtH_keep hE hf fun a h1 h2 => ?_⟩, ?_,
    elistAtH_keep (by rw [← coefAcc_eight]; exact hEk) hf fun a h1 h2 => ?_⟩
  · have hsz := hFr.2.1
    rw [h256] at hsz
    rw [hcb] at h1
    simp only [List.length_map, pre_length hpre] at h2
    rw [hcb] at h2
    exact blk_notW' hAg (by simp) (by simp) h1 (by omega)
  · obtain ⟨f0, f8, f10, f18, f20, f48, f40⟩ := hFx
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hfx
    obtain ⟨g0, g8, g10, g18, g20, g48, g40⟩ := hfx
    exact ⟨g0.trans f0, g8.trans f8, g10.trans f10, g18.trans f18, g20.trans f20, g48.trans f48, g40.trans f40⟩
  · have hsz := hkF.2.1
    rw [h1024] at hsz
    rw [hkb] at h1 h2
    have hl := rc_len (pre_length hpre)
    simp only [List.length_map, hl] at h2
    exact blk_notW' hAg (by simp) (by simp) h1 (by omega)

/-- **The stack below the saved registers**, where the images' loop stores. -/
def StkW (X : Ctx) (a : Word) : Prop := X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.at_ 0x228).toNat

theorem stkW (hX : X.Ok need) {o : Nat} (ho : o < 0x228) : StkW X (X.sp + BitVec.ofNat 64 o) := by
  have hr := hX.room
  have hn := hX.need_ge
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have e228 := at_toNat hX (o := 0x228) (by omega)
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  refine ⟨?_, ?_⟩ <;> rw [eo hX (by omega)] <;> omega

theorem stk_lowW {a : Word} (h : StkW X a) : LowW X a := .inl (StepW.stack h.1 h.2)

/-- **The target's phase kept** by stores to the stack below the saved registers that miss its frame words. -/
theorem im_keepS (hX : X.Ok need) {r : Reg → Word} {M M' : MachineState} (hF : Fr X r M)
    {chs : List LeanVM.Parameters.E} {t' : Model.TState} {cb kb : Hole} {ibs : List Hole}
    (hIm : Im X M chs t' cb kb ibs)
    (hf : FrameW (StkW X) M M')
    (hs : ∀ o ∈ [0x0, 0x8, 0x10, 0x18, 0x20, 0x48, 0x40, 0x1b0, 0x1b8, 0x1c0, 0xd0, 0xf0],
      M'.getMem (X.at_ o) = M.getMem (X.at_ o)) :
    Im X M' chs t' cb kb ibs := by
  obtain ⟨⟨hpre, hT, hFr, hE⟩, hFx, hkF, hcbk, hkbt, s1b0, s1b8, s1c0, hEk, sd0, hib, hH⟩ := hIm
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hs
  obtain ⟨g0, g8, g10, g18, g20, g48, g40, g1b0, g1b8, g1c0, gd0, gf0⟩ := hs
  obtain ⟨g, hA, -⟩ := id hH
  have hin := live_in hA fun b hb => List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
  have hr := hX.room
  have hn := hX.need_ge
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have e228 := at_toNat hX (o := 0x228) (by omega)
  have hle : (X.at_ 0x228).toNat ≤ X.top.toNat := by rw [e228]; omega
  have hst : X.env.alloc.top ≤ X.env.stackLimit.toNat := by have := X.env.layout; have := X.env.stat_le_stack; omega
  have hcb : (BitVec.ofNat 64 cb.addr).toNat = cb.addr := by
    have := hFr.2.2.2.2.1; have := X.env.stackLimit.isLt; rw [BitVec.toNat_ofNat]; omega
  have hkb : (BitVec.ofNat 64 kb.addr).toNat = kb.addr := by
    have := hkF.2.2.2.2.1; have := X.env.stackLimit.isLt; rw [BitVec.toNat_ofNat]; omega
  obtain ⟨f0, f8, f10, f18, f20, f48, f40⟩ := hFx
  refine ⟨⟨hpre, Tr.keep hX hF.1 hF.2.1 hin hT hf fun a h => StepW.stack h.1 (by have := h.2; omega), hFr,
    elistAtH_keep hE hf fun a h1 h2 hw => ?_⟩, ⟨g0.trans f0, g8.trans f8, g10.trans f10, g18.trans f18,
    g20.trans f20, g48.trans f48, g40.trans f40⟩, hkF, hcbk, hkbt, g1b0.trans s1b0, g1b8.trans s1b8,
    g1c0.trans s1c0, elistAtH_keep hEk hf fun a h1 h2 hw => ?_, gd0.trans sd0, ?_,
    Hp.keepL hF hH (fun b hb => List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))) hf
      fun a h => .inl ⟨h.1, by have := h.2; omega⟩⟩
  · have := hFr.2.2.2.2.1
    have hl : (chs.map Model.limbs).length = 16 := by rw [List.length_map, pre_length hpre]
    rw [hcb, hl] at h2; rw [hcb] at h1
    obtain ⟨hw1, -⟩ := hw; omega
  · have := hkF.2.2.2.2.1
    rw [List.length_map, rc_len (pre_length hpre)] at h2
    rw [hkb] at h1 h2
    obtain ⟨hw1, -⟩ := hw; omega
  · rcases hib with h | ⟨ib, rfl, hF', h1, h2, hf0⟩
    · exact .inl h
    · exact .inr ⟨ib, rfl, hF', h1, h2, gf0.trans hf0⟩

/-- **`s[k]`'s address**, as a number: inside `s`'s window, 8-aligned. -/
theorem s_addr {r : Reg → Word} {M : MachineState} (hF : Fr X r M) {k : Nat} (hk : k < X.s.length) :
    (X.regs .x12 + (BitVec.ofNat 64 k <<< 4)).toNat = (X.regs .x12).toNat + 16 * k ∧
      (X.regs .x12).toNat % 8 = 0 ∧
      ((0x10000000 ≤ (X.regs .x12).toNat ∧ (X.regs .x12).toNat + 16 * X.s.length ≤ 0x78000000) ∨
        (0xa0000000 ≤ (X.regs .x12).toNat ∧ (X.regs .x12).toNat + 16 * X.s.length ≤ 0xc0000000)) := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨hrs, -⟩, hsa, -⟩, hsp, -⟩ := hF
  have hne : X.s ≠ [] := fun h => by simp [h] at hk
  have h8 := hsa.resolve_left hne
  unfold ReadOk at hrs
  simp only [GenF.Layouts.E.byteSize] at hrs
  rcases hrs with h0 | ⟨hw, -⟩
  · omega
  · rw [inWindow_iff, BitVec.toNat_ofNat] at hw
    have := (X.regs .x12).isLt
    have hw' : (0x10000000 ≤ (X.regs .x12).toNat ∧ (X.regs .x12).toNat + 16 * X.s.length ≤ 0x78000000) ∨
        (0xa0000000 ≤ (X.regs .x12).toNat ∧ (X.regs .x12).toNat + 16 * X.s.length ≤ 0xc0000000) := by omega
    refine ⟨?_, h8, hw'⟩
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (a := k) (by omega)]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- `16 k` as the code computes it, `k <<< 4`. -/
theorem shl4' (k : Nat) : BitVec.ofNat 64 k <<< 4 = BitVec.ofNat 64 (16 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]
  omega

/-- **`s[k]`'s limbs** where the code loads them. -/
theorem s_get {M : MachineState} (hI : Inp X M) {k : Nat} (hk : k < X.s.length) :
    M.getMem (X.regs .x12 + BitVec.ofNat 64 k <<< 4) = (Model.limbs (X.s.getD k 0)).1 ∧
      M.getMem (X.regs .x12 + BitVec.ofNat 64 k <<< 4 + 8#64) = (Model.limbs (X.s.getD k 0)).2 := by
  obtain ⟨e0, e1⟩ := hI.2.2 k (by simpa using hk)
  simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize, List.getElem_map] at e0 e1
  rw [shl4', List.getD_eq_getElem _ _ hk]
  exact ⟨by simpa using e0, e1⟩

end Late

open Late in
set_option rv_sym.heap true in
/-- **The images' loop head** (labels 1405 to 1415): `i` and `16 i` into the frame, `s[i]` loaded, to `PsiAt i 0`. -/
theorem psiHead {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hX : X.Ok need) {k : Nat}
    (hk : ∀ r M, PsiAt X k 0 r M → At X p i Q rest 2832 r M) {r : Reg → Word} {M : MachineState}
    (hH : PsiHd X k r M) : At X p i Q rest 2810 r M := by
  obtain ⟨hF, hI, hPM, h5, chs, t', cb, kb, ibs, hIm, hks, hd8, hf8, hEi⟩ := hH
  obtain ⟨m60, m128, m168, m170, m178, m180, m188, m190, m198, m1a0, m1a8, h1, h18, h19, h20, h22, h23, h24, h25,
    h27, h30⟩ := hPM
  have hR := And.intro hF.2.2.1 (And.intro h5 (And.intro h1 (And.intro h18 (And.intro h19 (And.intro h20
    (And.intro h22 (And.intro h23 (And.intro h24 (And.intro h25 (And.intro h27 h30))))))))))
  have hn := hX.need_ge
  have hroom := hX.room
  have hal := hX.align
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hW := hX.win
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  have hcM : M.code = X.m.code := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env X.top M := hW.after hcM
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  unfold At
  rv_introT hR
  rv_symTH hp stop [2832]
  all_goals have hx12 : M.getMem (X.sp + 32#64) = X.regs .x12 := by simpa only [Ctx.at_] using hIm.2.1.2.2.2.2.1
  all_goals obtain ⟨ha, ha8, hw⟩ := s_addr hF hks
  all_goals have hsl := s_len hF
  · rw [hx12, inWindow_iff, ha]; omega
  · rw [hx12, ha]; omega
  · rw [hx12, inWindow_iff, BitVec.toNat_add, ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [hx12, BitVec.toNat_add, ha]; simp only [BitVec.toNat_ofNat]; omega
  · obtain ⟨g, hA, -⟩ := id hIm.2.2.2.2.2.2.2.2.2.2.2
    have hin := live_in hA fun b hb => List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
    set M' := (M.setMem (X.sp + 232#64) (BitVec.ofNat 64 k)).setMem (X.sp + 224#64) (BitVec.ofNat 64 k <<< 4)
      with hM'
    have hfw : FrameW (StkW X) M M' :=
      ((FrameW.refl _ M).setMem (stkW hX (o := 232) (by omega))).setMem (stkW hX (o := 224) (by omega))
    have hfl := hfw.mono fun a h => stk_lowW h
    have hc : M'.code = M.code := by simp only [hM', MachineState.code_setMem]
    have rd : ∀ o : Nat, o < 0x290 → o ≠ 224 → o ≠ 232 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) :=
      fun o ho h1 h2 => by
        simp only [Ctx.at_, hM']
        rw [gne (by rw [eo hX ho, eo hX (by omega)]; omega), gne (by rw [eo hX ho, eo hX (by omega)]; omega)]
    have hI' := Inp.keepL hX hF hI hin hfl
    have hl0 : Model.limbs (0 : LeanVM.Parameters.E) = (0#64, 0#64) := by decide
    have hP0 : Model.limbs (psiAcc (chs.drop 8) (X.s.getD k 0) 0).1 = (0#64, 0#64) := hl0
    obtain ⟨hs1, hs2⟩ := s_get hI' hks
    refine hk _ _ ⟨Fr.keepL hX hF rfl hfl hc, hI', ?_, by omega, chs, t', cb, kb, ibs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨(rd _ (by omega) (by omega) (by omega)).trans m60, (rd _ (by omega) (by omega) (by omega)).trans m128,
        (rd _ (by omega) (by omega) (by omega)).trans m168, (rd _ (by omega) (by omega) (by omega)).trans m170,
        (rd _ (by omega) (by omega) (by omega)).trans m178, (rd _ (by omega) (by omega) (by omega)).trans m180,
        (rd _ (by omega) (by omega) (by omega)).trans m188, (rd _ (by omega) (by omega) (by omega)).trans m190,
        (rd _ (by omega) (by omega) (by omega)).trans m198, (rd _ (by omega) (by omega) (by omega)).trans m1a0,
        (rd _ (by omega) (by omega) (by omega)).trans m1a8, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      show M.getMem (X.sp + 376#64) = _
      simpa only [Ctx.at_] using m178
    · refine im_keepS hX hF hIm hfw ?_
      intro o ho; simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact rd _ (by omega) (by omega) (by omega)
    · obtain ⟨-, -, hkF, -, -, -, -, -, -, -, hib, -⟩ := hIm
      have hne : X.s ≠ [] := fun h => by simp [h] at hks
      obtain ⟨ib, rfl, hibF, -, -, hf0⟩ := hib.resolve_left fun h => hne h.1
      have hst : X.env.alloc.top ≤ X.env.stackLimit.toNat := by
        have := X.env.layout; have := X.env.stat_le_stack; omega
      have hibn : (BitVec.ofNat 64 ib.addr).toNat = ib.addr := by
        have := hibF.2.2.2.2.1; have := X.env.stackLimit.isLt; rw [BitVec.toNat_ofNat]; omega
      refine ⟨hks, (rd _ (by omega) (by omega) (by omega)).trans hd8, ?_, ?_,
        (rd _ (by omega) (by omega) (by omega)).trans hf8, ?_⟩
      · simp only [Ctx.at_, hM', MachineState.getMem_setMem_eq, shl4']
      · simp only [Ctx.at_, hM']
        rw [gne (by rw [eo hX (by omega), eo hX (by omega)]; omega), MachineState.getMem_setMem_eq]
      · have e0 : ibAddr M' X = ibAddr M X := rd _ (by omega) (by omega) (by omega)
        rw [e0]
        refine elistAtH_keep hEi hfw fun a h1 h2 hw => ?_
        have := hibF.2.2.2.2.1
        rw [ibAddr, hf0, hibn] at h1 h2
        simp only [List.length_map] at h2
        have := List.length_take_le k (X.images (chs.drop 8))
        obtain ⟨hw1, -⟩ := hw; omega
    · show M.getMem (X.sp + 216#64) = _
      simpa only [Ctx.at_] using hd8
    · rw [hP0]; rfl
    · rw [hP0]; rfl
    · show (M'.getMem (M.getMem (X.sp + 32#64) + BitVec.ofNat 64 k <<< 4)) = _
      rw [hx12, hs1]; rfl
    · show (M'.getMem (M.getMem (X.sp + 32#64) + BitVec.ofNat 64 k <<< 4 + 8#64)) = _
      rw [hx12, hs2]; rfl



end Rv64mc.ProofF.RingSwitch2
