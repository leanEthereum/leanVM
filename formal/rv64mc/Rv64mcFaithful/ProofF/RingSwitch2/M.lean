/-
  Rv64mcFaithful.ProofF.RingSwitch2.M

  **Part M of `ring_switch`** (`Defs.lean`'s map, labels 2321 to 2338): the end of a `ring_psi` step. Before the
  eighth `g_b`, on to the next step (`PsiAt i (b + 1)`); after it, the image `ring_psi(s[i], g)` stored into the
  images' block, then on to the next image's loop head (`PsiHd (i + 1)`, which `psiHead` takes to `PsiAt (i + 1) 0`)
  or, after the last, the target's loop (`TgtAt 0`).

  ## Main results

  * `M.psiAcc_eight`: `ring_psi` as the step's fold after the eight `g_b`
  * `M.ib_keep`: what a cut keeps through writes inside the images' block
  * `M.m_hd`, `M.m_tgt`: the image stored, to `PsiHd (i + 1)` and to `TgtAt 0`
  * `partM`: `PsiEnd i b` to `PsiAt i (b + 1)`, `PsiAt (i + 1) 0` or `TgtAt 0`
-/

import Rv64mcFaithful.ProofF.RingSwitch2.Late

namespace Rv64mc.ProofF.RingSwitch2

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.RingSwitch.RingSwitch (Link tmpl)
open LeanVM.Protocol.Verifier (gen)

namespace M

open Late

variable {X : Ctx} {need : Nat}

/-- Two blocks in use, different, are apart. -/
theorem blk_disj {M : MachineState} {g : LHeap} {lv : List Hole} (hA : AllocAt X.env.alloc M g lv) {b c : Hole}
    (hb : b ∈ lv) (hc : c ∈ lv) (hne : b ≠ c) : b.addr + b.size ≤ c.addr ∨ c.addr + c.size ≤ b.addr := by
  have hb' := hA.1.2.2.1.block b hb
  have hc' := hA.1.2.2.1.block c hc
  have hm : minSize = 16 := rfl
  by_contra h
  refine hne (hA.1.2.2.1.eq_of_mem (List.mem_append_right _ hb) (List.mem_append_right _ hc)
    (x := max b.addr c.addr) ?_ ?_) <;> simp only [Hole.Mem, Hole.stop] at * <;> omega

/-- **`ring_psi` after the eight `g_b`**: the step's fold over all of `g`. -/
theorem psiAcc_eight {g : List LeanVM.Parameters.E} (h : g.length = 8) (v : LeanVM.Parameters.E) :
    (psiAcc g v 8).1 = Model.ringPsiRust v g := by
  simp only [psiAcc, List.take_of_length_le (le_of_eq h)]
  rfl

/-- The images before `k + 1`: those before `k`, then `ring_psi(s[k], g)`. -/
theorem images_take_succ (g : List LeanVM.Parameters.E) {k : Nat} (hk : k < X.s.length) :
    (X.images g).take (k + 1) = (X.images g).take k ++ [Model.ringPsiRust (X.s.getD k 0) g] := by
  have hk' : k < (X.images g).length := by simpa [Ctx.images] using hk
  rw [List.take_add_one, List.getElem?_eq_getElem hk']
  simp [Ctx.images, List.getElem?_eq_getElem hk]

/-- **What a cut keeps through writes inside the images' block** `ib`: the frame, the inputs, the target's phase,
every frame slot. -/
theorem ib_keep (hX : X.Ok need) {r R : Reg → Word} {M M' : MachineState} (hF : Fr X r M) (hI : Inp X M)
    {chs : List LeanVM.Parameters.E} {t' : Model.TState} {cb kb ib : Hole} (hIm : Im X M chs t' cb kb [ib])
    (hf : FrameW (fun a => ib.addr ≤ a.toNat ∧ a.toNat < ib.addr + ib.size) M M') (hc : M'.code = M.code)
    (h2 : R .x2 = X.sp) :
    Fr X R M' ∧ Inp X M' ∧ Im X M' chs t' cb kb [ib] ∧
      ∀ o, o < 0x290 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := by
  obtain ⟨⟨hpre, hT, hcbF, hE⟩, hFx, hkF, hcbk, hkbt, s1b0, s1b8, s1c0, hEk, sd0, hib, hH⟩ := hIm
  obtain ⟨ib', hib', hibF, hibc, hibk, hf0⟩ := hib.resolve_left fun h => by simp at h
  obtain rfl : ib' = ib := (List.singleton_inj.1 hib').symm
  obtain ⟨g, hA, -⟩ := id hH
  have mi : ib' ∈ [ib'] ++ kb :: cb :: X.live := by simp
  have mk : kb ∈ [ib'] ++ kb :: cb :: X.live := by simp
  have mc : cb ∈ [ib'] ++ kb :: cb :: X.live := by simp
  have ml : ∀ b ∈ X.live, b ∈ [ib'] ++ kb :: cb :: X.live := fun b hb => by simp [hb]
  have hin := live_in hA ml
  have hii := InHeapB.of_canon hA mi
  unfold InHeapB at hii
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok.2.2.1
  have hheap : ∀ a : Word, ib'.addr ≤ a.toNat → a.toNat < ib'.addr + ib'.size → ∀ sp : Word,
      StepW X.env X.live sp a := fun a h1 h2 sp =>
    .inr (.inr (.inr ⟨by omega, by omega, fun ⟨b, hb, _, hm⟩ => by
      simp only [Hole.Mem, Hole.stop] at hm
      rcases blk_disj hA mi (ml b hb) (fun e => hibF.1 (e ▸ hb)) with h | h <;> omega⟩))
  have hfL : FrameW (LowW X) M M' := hf.mono fun a h => .inl (hheap a h.1 h.2 _)
  have hr := hX.room
  have hn := hX.need_ge
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hs0 := at_toNat hX (o := 0) (by omega)
  simp only [Ctx.at_, BitVec.add_zero] at hs0
  have rd : ∀ o, o < 0x290 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho =>
    hf _ fun h => by have := h.2; simp only [Ctx.at_] at this; rw [eo hX ho] at this; omega
  have hcb : (BitVec.ofNat 64 cb.addr).toNat = cb.addr := by
    have := hcbF.2.2.2.2.1; have := X.env.stackLimit.isLt; rw [BitVec.toNat_ofNat]; omega
  have hkb : (BitVec.ofNat 64 kb.addr).toNat = kb.addr := by
    have := hkF.2.2.2.2.1; have := X.env.stackLimit.isLt; rw [BitVec.toNat_ofNat]; omega
  have hcs : cb.size = 256 := hcbF.2.1.trans (alignSize_eq ⟨32, rfl⟩ (by decide))
  have hks : kb.size = 1024 := hkF.2.1.trans (alignSize_eq ⟨128, rfl⟩ (by decide))
  obtain ⟨f0, f8, f10, f18, f20, f48, f40⟩ := hFx
  refine ⟨Fr.keepL hX hF h2 hfL hc, Inp.keepL hX hF hI hin hfL, ⟨⟨hpre, Tr.keep hX hF.1 hF.2.1 hin hT hf
    fun a h => hheap a h.1 h.2 _, hcbF, elistAtH_keep hE hf fun a h1 h2 hw => ?_⟩,
    ⟨(rd _ (by omega)).trans f0, (rd _ (by omega)).trans f8, (rd _ (by omega)).trans f10,
      (rd _ (by omega)).trans f18, (rd _ (by omega)).trans f20, (rd _ (by omega)).trans f48,
      (rd _ (by omega)).trans f40⟩, hkF, hcbk, hkbt, (rd _ (by omega)).trans s1b0, (rd _ (by omega)).trans s1b8,
    (rd _ (by omega)).trans s1c0, elistAtH_keep hEk hf fun a h1 h2 hw => ?_, (rd _ (by omega)).trans sd0,
    .inr ⟨ib', rfl, hibF, hibc, hibk, (rd _ (by omega)).trans hf0⟩,
    Hp.keepL hF hH ml hf fun a h => .inr (.inr ⟨ib', mi, h.1, h.2⟩)⟩, rd⟩
  · rw [hcb] at h1 h2
    simp only [List.length_map, pre_length hpre] at h2
    rcases blk_disj hA mi mc hibc with h | h <;> obtain ⟨hw1, hw2⟩ := hw <;> omega
  · rw [hkb] at h1 h2
    simp only [List.length_map, rc_len (pre_length hpre)] at h2
    rcases blk_disj hA mi mk hibk with h | h <;> obtain ⟨hw1, hw2⟩ := hw <;> omega

/-- The address of image `k`'s slot in the images' block, as the code computes it: inside the heap, 8-aligned. -/
theorem m_addr (hX : X.Ok need) {M : MachineState} {chs : List LeanVM.Parameters.E} {t' : Model.TState}
    {cb kb : Hole} {ibs : List Hole} {k : Nat} (hIm : Im X M chs t' cb kb ibs) (hImg : Img X M chs cb k) :
    ∃ ib, ibs = [ib] ∧ M.getMem (X.sp + 240#64) = BitVec.ofNat 64 ib.addr ∧
      (M.getMem (X.sp + 240#64) + M.getMem (X.sp + 224#64)).toNat = ib.addr + 16 * k ∧
      ib.addr % 8 = 0 ∧ 0x20000000 ≤ ib.addr ∧ ib.addr + 16 * k + 16 ≤ ib.addr + ib.size ∧
      ib.addr + ib.size ≤ 0x78000000 := by
  obtain ⟨hk, -, h224, -, -, -⟩ := hImg
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hib, ⟨g, hA, -⟩⟩ := hIm
  obtain ⟨ib, rfl, hibF, -, -, hf0⟩ := hib.resolve_left fun h => by simp [h.1] at hk
  have hii := InHeapB.of_canon hA (b := ib) (by simp)
  unfold InHeapB at hii
  have hb : X.env.alloc.bottom = 0x20000000 := by rw [hX.alloc]; rfl
  have ht : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  have hsz : 16 * X.s.length ≤ ib.size := hibF.2.1 ▸ le_alignSize _
  have e240 : M.getMem (X.sp + 240#64) = BitVec.ofNat 64 ib.addr := by simpa only [Ctx.at_] using hf0
  have e224 : M.getMem (X.sp + 224#64) = BitVec.ofNat 64 (16 * k) := by simpa only [Ctx.at_] using h224
  refine ⟨ib, rfl, e240, ?_, hii.2.2, by omega, by omega, by omega⟩
  rw [e240, e224, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- **The image stored** (labels 2322 to 2328): `ring_psi(s[k], g)` into the images' block, at its slot `k`; the
frame, the inputs and the target's phase kept, the images before `k + 1` in the block, and the loop's test. -/
theorem m_store (hX : X.Ok need) {r R : Reg → Word} {M : MachineState} {k : Nat} (hF : Fr X r M) (hI : Inp X M)
    {chs : List LeanVM.Parameters.E} {t' : Model.TState} {cb kb : Hole} {ibs : List Hole}
    (hIm : Im X M chs t' cb kb ibs) (hImg : Img X M chs cb k) (h2 : R .x2 = X.sp) :
    let A := M.getMem (X.sp + 240#64) + M.getMem (X.sp + 224#64)
    let M2 := (M.setMem A (Model.limbs (psiAcc (chs.drop 8) (X.s.getD k 0) 8).1).1).setMem (A + 8#64)
      (Model.limbs (psiAcc (chs.drop 8) (X.s.getD k 0) 8).1).2
    ∃ ib, ibs = [ib] ∧ Fr X R M2 ∧ Inp X M2 ∧ Im X M2 chs t' cb kb [ib] ∧
      (∀ o, o < 0x290 → M2.getMem (X.at_ o) = M.getMem (X.at_ o)) ∧
      EListAtH M2 (ibAddr M X) (((X.images (chs.drop 8)).take (k + 1)).map Model.limbs) ∧
      (M.getMem (X.sp + 232#64) + 1#64 = M2.getMem (X.sp + 72#64) ↔ k + 1 = X.s.length) := by
  intro A M2
  obtain ⟨ib, rfl, e240, hA0, h8, hlo, hin, hhi⟩ := m_addr hX hIm hImg
  have hA : A.toNat = ib.addr + 16 * k := hA0
  have hA8 : (A + 8#64).toNat = ib.addr + 16 * k + 8 := by
    rw [BitVec.toNat_add, hA, BitVec.toNat_ofNat]; omega
  have hf : FrameW (fun a => ib.addr ≤ a.toNat ∧ a.toNat < ib.addr + ib.size) M M2 :=
    ((FrameW.refl _ M).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩
  obtain ⟨hF', hI', hIm', rd⟩ := ib_keep hX hF hI hIm hf (by simp only [M2, MachineState.code_setMem]) h2
  have hpre := hIm.1.1
  have hg : (chs.drop 8).length = 8 := by simp [pre_length hpre]
  obtain ⟨hk, -, -, h232, -, hE⟩ := hImg
  have hib : ibAddr M X = BitVec.ofNat 64 ib.addr := by simpa only [ibAddr, Ctx.at_] using e240
  have hibn : (BitVec.ofNat 64 ib.addr).toNat = ib.addr := by rw [BitVec.toNat_ofNat]; omega
  have hlk : ((X.images (chs.drop 8)).take k).length = k := by simp [Ctx.images]; omega
  refine ⟨ib, rfl, hF', hI', hIm', rd, ?_, ?_⟩
  · rw [images_take_succ _ hk, List.map_append, List.map_singleton, ← psiAcc_eight hg]
    rw [hib] at hE ⊢
    refine elist_snoc hE ?_ ?_ ?_
    · simp only [List.length_map, hlk, hibn]; omega
    · simp only [List.length_map, hlk, hibn]; exact hA
    · simp only [List.length_map, hlk, hibn]; exact hA8
  · have e72 : M2.getMem (X.sp + 72#64) = BitVec.ofNat 64 X.s.length := by
      have := rd 0x48 (by omega)
      simp only [Ctx.at_] at this
      rw [this]
      exact (show M.getMem (X.at_ 0x48) = X.regs .x13 from hIm.2.1.2.2.2.2.2.1).trans hF.1.2.2.2.2.2.2.2.2.2.2.2.1
    have e232 : M.getMem (X.sp + 232#64) = BitVec.ofNat 64 k := by simpa only [Ctx.at_] using h232
    have hsl := s_len hF
    rw [e72, e232]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega

/-- **The next image's loop head** (labels 2329, 2330 to 1405, `k + 1 < |s|`). -/
theorem m_hd (hX : X.Ok need) {r R : Reg → Word} {M : MachineState} {k : Nat} (hF : Fr X r M) (hI : Inp X M)
    (hPM : PMasks X r M) {chs : List LeanVM.Parameters.E} {t' : Model.TState} {cb kb : Hole} {ibs : List Hole}
    (hIm : Im X M chs t' cb kb ibs) (hImg : Img X M chs cb k) (hk : k + 1 < X.s.length)
    (hR : R .x2 = X.sp ∧ R .x5 = M.getMem (X.sp + 232#64) + 1#64 ∧ R .x1 = r .x1 ∧ R .x18 = r .x18 ∧
      R .x19 = r .x19 ∧ R .x20 = r .x20 ∧ R .x22 = r .x22 ∧ R .x23 = r .x23 ∧ R .x24 = r .x24 ∧
      R .x25 = r .x25 ∧ R .x27 = r .x27 ∧ R .x30 = r .x30) :
    PsiHd X (k + 1) R
      ((M.setMem (M.getMem (X.sp + 240#64) + M.getMem (X.sp + 224#64))
          (Model.limbs (psiAcc (chs.drop 8) (X.s.getD k 0) 8).1).1).setMem
        (M.getMem (X.sp + 240#64) + M.getMem (X.sp + 224#64) + 8#64)
          (Model.limbs (psiAcc (chs.drop 8) (X.s.getD k 0) 8).1).2) := by
  obtain ⟨ib, rfl, hF', hI', hIm', rd, hE, -⟩ := m_store hX hF hI hIm hImg hR.1
  obtain ⟨h2, h5, h1, h18, h19, h20, h22, h23, h24, h25, h27, h30⟩ := hR
  obtain ⟨m60, m128, m168, m170, m178, m180, m188, m190, m198, m1a0, m1a8, g1, -, g18, g19, g20, g22, g23, g24, g25,
    g27, g30⟩ := hPM
  obtain ⟨-, hd8, -, h232, hf8, -⟩ := hImg
  have e232 : M.getMem (X.sp + 232#64) = BitVec.ofNat 64 k := by simpa only [Ctx.at_] using h232
  have hsl := s_len hF
  refine ⟨hF', hI', ⟨(rd _ (by omega)).trans m60, (rd _ (by omega)).trans m128, (rd _ (by omega)).trans m168,
    (rd _ (by omega)).trans m170, (rd _ (by omega)).trans m178, (rd _ (by omega)).trans m180,
    (rd _ (by omega)).trans m188, (rd _ (by omega)).trans m190, (rd _ (by omega)).trans m198,
    (rd _ (by omega)).trans m1a0, (rd _ (by omega)).trans m1a8, h1.trans g1, h18.trans g18, h19.trans g19,
    h20.trans g20, h22.trans g22, h23.trans g23, h24.trans g24, h25.trans g25, h27.trans g27, h30.trans g30⟩, ?_,
    chs, t', cb, kb, [ib], hIm', hk, (rd _ (by omega)).trans hd8, (rd _ (by omega)).trans hf8, ?_⟩
  · rw [h5, e232]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · rw [show ibAddr _ X = ibAddr M X from rd _ (by omega)]
    exact hE

/-- **The target's loop entered** (labels 2331 to 2338, after the last image, `k + 1 = |s|`). -/
theorem m_tgt (hX : X.Ok need) {r R : Reg → Word} {M : MachineState} {k : Nat} (hF : Fr X r M) (hI : Inp X M)
    {chs : List LeanVM.Parameters.E} {t' : Model.TState} {cb kb : Hole} {ibs : List Hole}
    (hIm : Im X M chs t' cb kb ibs) (hImg : Img X M chs cb k) (hk : k + 1 = X.s.length)
    (hR : R .x2 = X.sp ∧ R .x21 = 7#64 ∧
      R .x23 = ((M.setMem (M.getMem (X.sp + 240#64) + M.getMem (X.sp + 224#64))
          (Model.limbs (psiAcc (chs.drop 8) (X.s.getD k 0) 8).1).1).setMem
        (M.getMem (X.sp + 240#64) + M.getMem (X.sp + 224#64) + 8#64)
          (Model.limbs (psiAcc (chs.drop 8) (X.s.getD k 0) 8).1).2).getMem (X.sp + 64#64) + 120#64 ∧
      R .x18 = 0#64 ∧ R .x19 = 0#64 ∧ R .x24 = 2#64 ∧ R .x25 = 0#64) :
    TgtAt X 0 R
      (((M.setMem (M.getMem (X.sp + 240#64) + M.getMem (X.sp + 224#64))
          (Model.limbs (psiAcc (chs.drop 8) (X.s.getD k 0) 8).1).1).setMem
        (M.getMem (X.sp + 240#64) + M.getMem (X.sp + 224#64) + 8#64)
          (Model.limbs (psiAcc (chs.drop 8) (X.s.getD k 0) 8).1).2).setMem (X.sp + 240#64)
        (M.getMem (X.sp + 240#64))) := by
  obtain ⟨ib, rfl, hF', hI', hIm', rd, hE, -⟩ := m_store hX hF hI hIm hImg hR.1
  obtain ⟨h2, h21, h23, h18, h19, h24, h25⟩ := hR
  generalize hM2 : ((M.setMem (M.getMem (X.sp + 240#64) + M.getMem (X.sp + 224#64))
          (Model.limbs (psiAcc (chs.drop 8) (X.s.getD k 0) 8).1).1).setMem
        (M.getMem (X.sp + 240#64) + M.getMem (X.sp + 224#64) + 8#64)
          (Model.limbs (psiAcc (chs.drop 8) (X.s.getD k 0) 8).1).2) = M2 at hF' hI' hIm' rd hE h23 ⊢
  have hr := hX.room
  have hn := hX.need_ge
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have e240 : M2.getMem (X.sp + 240#64) = M.getMem (X.sp + 240#64) := by simpa only [Ctx.at_] using rd 0xf0 (by omega)
  have hfw : FrameW (StkW X) M2 (M2.setMem (X.sp + 240#64) (M.getMem (X.sp + 240#64))) :=
    (FrameW.refl _ M2).setMem (stkW hX (o := 240) (by omega))
  have hfl := hfw.mono fun a h => stk_lowW h
  have rd3 : ∀ o, o < 0x290 → (M2.setMem (X.sp + 240#64) (M.getMem (X.sp + 240#64))).getMem (X.at_ o) =
      M2.getMem (X.at_ o) := fun o ho => by
    by_cases h : o = 240
    · subst h; simp only [Ctx.at_, MachineState.getMem_setMem_eq]; exact e240.symm
    · simp only [Ctx.at_]; exact gne (by rw [eo hX ho, eo hX (by omega)]; omega)
  have hIm3 := im_keepS hX hF' hIm' hfw fun o ho => rd3 o (by simp at ho; omega)
  obtain ⟨g, hA, -⟩ := id hIm'.2.2.2.2.2.2.2.2.2.2.2
  have hin := live_in hA fun b hb => by simp [hb]
  have hsl := s_len hF
  have hcb : M2.getMem (X.sp + 64#64) = BitVec.ofNat 64 cb.addr := by simpa only [Ctx.at_] using hIm'.2.1.2.2.2.2.2.2
  have hcbn : cb.addr < 2 ^ 32 := by
    have := hIm'.1.2.2.1.2.2.2.2.1; rw [hX.alloc] at this; simp only [AllocEnv.image] at this; omega
  have ht0 : tgtAcc (X.images (chs.drop 8)) (chs.take 8) 0 = (0, gen) := by simp [tgtAcc]
  have hl0 : Model.limbs (0 : LeanVM.Parameters.E) = (0#64, 0#64) := by decide
  have hlg : Model.limbs gen = (2#64, 0#64) := by decide
  have hT0 : Model.limbs (tgtAcc (X.images (chs.drop 8)) (chs.take 8) 0).1 = (0#64, 0#64) := by rw [ht0]; exact hl0
  have hT1 : Model.limbs (tgtAcc (X.images (chs.drop 8)) (chs.take 8) 0).2 = (2#64, 0#64) := by
    rw [ht0]; exact hlg
  have hall : (X.images (chs.drop 8)).take (k + 1) = X.images (chs.drop 8) :=
    List.take_of_length_le (by simp [Ctx.images, hk])
  have hs0 : X.s ≠ [] := fun h => by simp [h] at hk
  refine ⟨Fr.keepL hX hF' h2 hfl (by simp only [MachineState.code_setMem]), Inp.keepL hX hF' hI' hin hfl,
    by omega, chs, t', cb, kb, [ib], hIm3, ⟨?_, fun h => absurd h hs0⟩, h21, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show ibAddr _ X = ibAddr M X from (rd3 0xf0 (by omega)).trans (rd 0xf0 (by omega)), ← hall]
    refine elistAtH_keep hE hfw fun a h1 h2 hw => ?_
    obtain ⟨ib', hib', hibF, -, -, hf0⟩ := hIm'.2.2.2.2.2.2.2.2.2.2.1.resolve_left fun h => by simp at h
    obtain rfl := (List.singleton_inj.1 hib')
    have hii := InHeapB.of_canon hA (by simp : ib ∈ [ib] ++ kb :: cb :: X.live)
    unfold InHeapB at hii
    rw [ibAddr, ← rd 0xf0 (by omega), hf0, BitVec.toNat_ofNat] at h1 h2
    have hst : X.env.alloc.top ≤ X.env.stackLimit.toNat := by
      have := X.env.layout; have := X.env.stat_le_stack; omega
    have := hibF.2.1 ▸ le_alignSize (16 * X.s.length)
    simp only [List.length_map, List.length_take, Ctx.images, List.length_map] at h2
    obtain ⟨hw1, -⟩ := hw
    omega
  · rw [h23, hcb]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · rw [hT0]; exact h18
  · rw [hT0]; exact h19
  · rw [hT1]; exact h24
  · rw [hT1]; exact h25

end M

set_option hygiene false in
/-- A register of `rv_sym`'s register file, read. -/
local macro "rfs" : tactic => `(tactic| simp only [Tactic.rf_get_x0, Tactic.rf_get_x1, Tactic.rf_get_x2,
  Tactic.rf_get_x3, Tactic.rf_get_x4, Tactic.rf_get_x5, Tactic.rf_get_x6, Tactic.rf_get_x7, Tactic.rf_get_x8,
  Tactic.rf_get_x9, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, Tactic.rf_get_x13, Tactic.rf_get_x14,
  Tactic.rf_get_x15, Tactic.rf_get_x16, Tactic.rf_get_x17, Tactic.rf_get_x18, Tactic.rf_get_x19, Tactic.rf_get_x20,
  Tactic.rf_get_x21, Tactic.rf_get_x22, Tactic.rf_get_x23, Tactic.rf_get_x24, Tactic.rf_get_x25, Tactic.rf_get_x26,
  Tactic.rf_get_x27, Tactic.rf_get_x28, Tactic.rf_get_x29, Tactic.rf_get_x30, Tactic.rf_get_x31])

open Late M in
set_option rv_sym.heap true in
/-- **Part M** (labels 2321 to 2338): `PsiEnd k b` to `PsiAt k (b + 1)` for `b + 1 < 8`; else the image stored, to
the next image's loop head (label 1405, through `psiHead` to `PsiAt (k + 1) 0`) or, after the last, `TgtAt 0`. -/
theorem partM {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hX : X.Ok need) {k b : Nat}
    (hkA : ∀ r M, PsiAt X k (b + 1) r M → At X p i Q rest 2832 r M)
    (hkB : ∀ r M, PsiAt X (k + 1) 0 r M → At X p i Q rest 2832 r M)
    (hkT : ∀ r M, TgtAt X 0 r M → At X p i Q rest 4678 r M)
    {r : Reg → Word} {M : MachineState} (hE : PsiEnd X k b r M) : At X p i Q rest 4642 r M := by
  obtain ⟨hF, hI, hPM, hb8, chs, t', cb, kb, ibs, hIm, hImg, h10, h6, h21, h17, h11, h12⟩ := hE
  have hkA' : b + 1 < 8 → ∀ R : Reg → Word, (∀ x, R x = r x) → At X p i Q rest 2832 R M := fun hb R h => by
    obtain rfl : R = r := funext h
    exact hkA R M ⟨hF, hI, hPM, hb, chs, t', cb, kb, ibs, hIm, hImg, h10, h21, h17, h11, h12⟩
  have hR := And.intro hF.2.2.1 (And.intro h10 (And.intro h6 (And.intro h21 h17)))
  have hn := hX.need_ge
  have hroom := hX.room
  have hal := hX.align
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hW := hX.win
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  have hcM : M.code = X.m.code := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env X.top M := hW.after hcM
  obtain ⟨ib, -, -, hA, h8, hlo, hin, hhi⟩ := m_addr hX hIm hImg
  have hcbn : cb.addr < 2 ^ 32 := by
    have := hIm.1.2.2.1.2.2.2.2.1; rw [hX.alloc] at this; simp only [AllocEnv.image] at this; omega
  unfold At
  rv_introT hR
  rv_symTH hp stop [2832, 2810, 4678]
  · have hb1 : b + 1 < 8 := by
      by_contra hb
      apply hc
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    refine hkA' hb1 _ fun x => ?_
    cases x <;> rfs
    exacts [hF.2.2.1.symm, hR_3.symm, hR_2.symm, hR_5.symm, hR_4.symm]
  · rw [inWindow_iff, hA]; omega
  · rw [hA]; omega
  · exact hWM.noCodeAt (by rw [inWindow_iff, hA]; omega) (by decide)
  · rw [inWindow_iff, BitVec.toNat_add, hA, BitVec.toNat_ofNat]; omega
  · rw [BitVec.toNat_add, hA, BitVec.toNat_ofNat]; omega
  · exact (hW.after (by simp only [MachineState.code_setMem]; exact hcM)).noCodeAt
      (by rw [inWindow_iff, BitVec.toNat_add, hA, BitVec.toNat_ofNat]; omega) (by decide)
  all_goals
    have hb7 : b = 7 := by
      have := congrArg BitVec.toNat hc_1
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    subst hb7
    obtain ⟨-, -, -, -, -, -, -, hcnt⟩ := m_store hX hF hI hIm hImg (R := r) hF.2.2.1
  · refine psiHead hp hX hkB (m_hd hX hF hI hPM hIm hImg ?_ ?_)
    · have := hImg.1; have := mt hcnt.2 hc; omega
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfs
  · refine hkT _ _ (m_tgt hX hF hI hIm hImg (hcnt.1 hc) ?_)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfs

/-- info: 'Rv64mc.ProofF.RingSwitch2.partM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms partM

end Rv64mc.ProofF.RingSwitch2
