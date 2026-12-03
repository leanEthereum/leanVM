/-
  Rv64mcFaithful.ProofF.Layout.SpecExtend.Store

  **A cloned form stored** (labels 37 to 49): the `Form` `(len, q, len)` written at `Pd + 24 (len0 + k)`, the length
  and the index raised, to the outer loop's head (`Ou (k + 1)`) or the exit (`k + 1 = n`). `store_mem` is the memory
  and heap part: the vector's elements grown by the new one, everything else kept.

  ## Main results

  * `wf_keep_blocks`, `inBlocks_buf`, `ouMem_frame`
  * `store_mem`, `store_ok`
-/

import Rv64mcFaithful.ProofF.Layout.SpecExtend.Keep

namespace Rv64mc.ProofF.Layout.SpecExtend

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.GenF.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend (Link tmpl)

/-- **The words inside blocks of `lv` are kept** by a form's clone. -/
theorem wf_keep_blocks {env : EnvH} {top : Word} {lv : List Hole} {Mk M : MachineState} {g : LHeap}
    (hsl : env.stackLimit.toNat + 176 ≤ top.toNat) (hfr : FrameW (Wf env top lv) Mk M)
    (hA : AllocAt env.alloc Mk g lv) {Bs : List Hole} (hB : ∀ b ∈ Bs, b ∈ lv) :
    ∀ y, InBlocks Bs y → M.getMem y = Mk.getMem y := by
  rintro y ⟨b, hb, hm⟩
  have hk := hA.1.2.2.1.block b (hB b hb)
  have e1 := hA.1.1
  have e2 := hA.1.2.1
  exact hfr y (not_wf_block hsl (hB b hb) (by omega) (by simp only [Hole.stop] at hk ⊢; omega) hm)

/-- **A slot of a buffer** lies in its block. -/
theorem inBlocks_buf {Pd y : Word} {sz Cp n : Nat} {bufB : List Hole} (hbuf : BufH Pd (sz * Cp) bufB)
    (hn : n ≤ Cp) (hy : Pd.toNat ≤ y.toNat ∧ y.toNat < Pd.toNat + sz * n) : InBlocks bufB y := by
  have := Nat.mul_le_mul_left sz hn
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · omega
  · refine ⟨b, List.mem_singleton_self _, ?_⟩
    have := le_alignSize' (sz * Cp)
    simp only [Hole.Mem, Hole.stop, hba, hbs]; omega

/-- **The stored form's memory and heap**: from the outer state at the form's start (`Mk`, blocks `lv`), the clone's
memory `M` (kept outside `Wf top lv`) with its blocks added, and the three stores of `(len, q, len)` at `A`, the
outer state with `k + 1` forms cloned. -/
theorem store_mem {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM needR : Nat} {top ret : Word}
    {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ res : Nat} {fs src : List Form}
    {ebsL : List (List Hole)} {sbs : List Hole}
    (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs) {k Cp : Nat} {Pd : Word}
    {bufB : List Hole} {C : List (List Hole)} {g : LHeap} {lv : List Hole} {Mk : MachineState}
    (hO : OuMem env top ret m0 R0 live own τ res fs src ebsL sbs k Cp Pd bufB C g lv Mk) {f : Form}
    (hf : src[k]? = some f) {M : MachineState} (hfr : FrameW (Wf env top lv) Mk M) (hS : env.Static M)
    (hcode : M.code = m0.code) {q : Word} {qB : List Hole} {T : List (List Hole)} {g' : LHeap} {lv' : List Hole}
    (hq : BufH q (40 * f.terms.length) qB) (hqn : q.toNat + 40 * f.terms.length < 2 ^ 64)
    (hT : T.length = f.terms.length) (harrT : ArrH 40 TermAtH M q f.terms T) (hA' : AllocAt env.alloc M g' lv')
    (hperm' : lv'.Perm (qB ++ T.flatten ++ lv)) (hhi' : g'.list.hi ≤ τ + spent res src (k + 1))
    (hnew : NewB live own lv (R0 .x10) τ (spent res src (k + 1)) (qB ++ T.flatten)) {A : Word}
    (hAn : A.toNat = Pd.toNat + 24 * (fs.length + k)) :
    OuMem env top ret m0 R0 live own τ res fs src ebsL sbs (k + 1) Cp Pd bufB (C ++ [qB ++ T.flatten]) g' lv'
      (((M.setMem A (BitVec.ofNat 64 f.terms.length)).setMem (A + 8#64) q).setMem (A + 16#64)
        (BitVec.ofNat 64 f.terms.length)) := by
  obtain ⟨s8, s16, s24, s32, hsv, hc, hpt, hln, hle, hCp, hPd, hbuf, hkn, hCl, harr, hsl, hA, hperm, hhi, hfresh,
    happ, hF, hS0, hcode0, hcap⟩ := hO
  have hstk := F.stk
  have hsl' : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hnd := F.nodup
  have hw := F.win
  have htp := hw.top_le
  have hlay := env.layout
  have hss := env.stat_le_stack
  have hok := env.alloc_ok.2.2.1
  obtain ⟨hk, hfk⟩ := List.getElem?_eq_some_iff.1 hf
  have hlen : fs.length + k < Cp := by omega
  obtain ⟨b0, rfl, hb0a, hb0s⟩ : ∃ b0, bufB = [b0] ∧ b0.addr = Pd.toNat ∧ b0.size = alignSize (24 * Cp) := by
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, h1, h2, h3⟩
    · omega
    · exact ⟨b, h1, h2, h3⟩
  have hb0lv : b0 ∈ lv := hperm.mem_iff.2 (by simp)
  have hcan := hA.1.2.2.1
  have hcan' := hA'.1.2.2.1
  have hgb := hA.1.1
  have hgt := hA.1.2.1
  have hb0k := hcan.block b0 hb0lv
  have halg := le_alignSize' (24 * Cp)
  simp only [Hole.stop] at hb0k
  have hlvE : ∀ b ∈ ebsL.flatten, b ∈ lv := fun b hb =>
    hperm.mem_iff.2 (List.mem_append_right _ ((hnd.mem_sdiff_iff).2 ⟨(F.hebs b hb).1, (F.hebs b hb).2.1⟩))
  have hlvC : ∀ b ∈ C.flatten, b ∈ lv := fun b hb => hperm.mem_iff.2 (by simp [hb])
  have hlvS : ∀ b ∈ sbs, b ∈ lv := fun b hb =>
    hperm.mem_iff.2 (List.mem_append_right _ ((hnd.mem_sdiff_iff).2 ⟨(F.hsbs b hb).1, (F.hsbs b hb).2.1⟩))
  have hkb := wf_keep_blocks hsl' hfr hA (Bs := lv) fun b hb => hb
  have eA8 : (A + 8#64).toNat = A.toNat + 8 := toNat_add_ofNat (by omega)
  have eA16 : (A + 16#64).toNat = A.toNat + 16 := toNat_add_ofNat (by omega)
  -- the stores keep every word outside `[A, A + 24)`
  have hst : ∀ y : Word, (y.toNat < A.toNat ∨ A.toNat + 24 ≤ y.toNat) →
      (((M.setMem A (BitVec.ofNat 64 f.terms.length)).setMem (A + 8#64) q).setMem (A + 16#64)
        (BitVec.ofNat 64 f.terms.length)).getMem y = M.getMem y := fun y hy => by
    rw [getMem_setMem_nat (by rw [eA16]; omega), getMem_setMem_nat (by rw [eA8]; omega),
      getMem_setMem_nat (by omega)]
  -- a word of a block of `lv` other than `b0` is outside `[A, A + 24)`
  have hob : ∀ b ∈ lv, b ≠ b0 → ∀ y : Word, b.Mem y.toNat → y.toNat < A.toNat ∨ A.toNat + 24 ≤ y.toNat := by
    intro b hb hne y hy
    by_contra hc'
    exact hne (hcan.eq_of_mem (List.mem_append_right _ hb) (List.mem_append_right _ hb0lv) hy
      ⟨by omega, by simp only [Hole.stop]; omega⟩)
  -- a word kept by the clone and the stores
  have hkk : ∀ b ∈ lv, b ≠ b0 → ∀ y : Word, b.Mem y.toNat →
      (((M.setMem A (BitVec.ofNat 64 f.terms.length)).setMem (A + 8#64) q).setMem (A + 16#64)
        (BitVec.ofNat 64 f.terms.length)).getMem y = Mk.getMem y := fun b hb hne y hy =>
    (hst y (hob b hb hne y hy)).trans (hkb y ⟨b, hb, hy⟩)
  have hlvnd : lv.Nodup := canon_nodup hcan
  have hnd3 := hperm.nodup_iff.1 hlvnd
  have hb0ne : ∀ b, b ∈ live → b ∉ own → b ≠ b0 := fun b hb hbo he => by
    subst he
    rcases (hfresh b (by simp)).1 with h | h
    · exact h hb
    · exact hbo h
  have hCne : ∀ b ∈ C.flatten, b ≠ b0 := fun b hb he => by
    subst he
    have := List.nodup_append.1 (List.nodup_append.1 hnd3).1
    exact this.2.2 b hb b (by simp) rfl
  have hb0lv' : b0 ∈ lv' := hperm'.mem_iff.2 (List.mem_append_right _ hb0lv)
  have hob' : ∀ b ∈ lv', b ≠ b0 → ∀ y : Word, b.Mem y.toNat → y.toNat < A.toNat ∨ A.toNat + 24 ≤ y.toNat := by
    intro b hb hne y hy
    by_contra hc'
    exact hne (hcan'.eq_of_mem (List.mem_append_right _ hb) (List.mem_append_right _ hb0lv') hy
      ⟨by omega, by simp only [Hole.stop]; omega⟩)
  have hnew0 : ∀ b ∈ qB ++ T.flatten, b ∈ lv' ∧ b ≠ b0 := fun b hb =>
    ⟨hperm'.mem_iff.2 (List.mem_append_left _ hb), fun he => (hnew b hb).1 (he ▸ hb0lv)⟩
  -- the frame's slots
  have hslotk : ∀ c : Word, ∀ k', (top + c).toNat = top.toNat - k' →
      ((8 ≤ k' ∧ k' ≤ 104) ∨ (144 ≤ k' ∧ k' ≤ 168)) →
      (((M.setMem A (BitVec.ofNat 64 f.terms.length)).setMem (A + 8#64) q).setMem (A + 16#64)
        (BitVec.ofNat 64 f.terms.length)).getMem (top + c) = Mk.getMem (top + c) := fun c k' hc hk' =>
    (hst _ (by rw [hc]; omega)).trans (hfr _ (not_wf_slot hsl' hc hk'))
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13⟩ := hsv
  -- the header's words
  obtain ⟨hs8', hsw⟩ := F.self_where
  have hhdr : ∀ y : Word, (R0 .x10).toNat ≤ y.toNat → y.toNat < (R0 .x10).toNat + 24 →
      (((M.setMem A (BitVec.ofNat 64 f.terms.length)).setMem (A + 8#64) q).setMem (A + 16#64)
        (BitVec.ofNat 64 f.terms.length)).getMem y = Mk.getMem y := by
    intro y hy1 hy2
    rcases hsw with ⟨h1, h2⟩ | ⟨h1, h2, bh, hbh, hbho, hb1, hb2⟩
    · exact (hst y (.inr (by omega))).trans (hfr y (not_wf_above (by omega) (by omega)))
    · refine hkk bh (hperm.mem_iff.2 (List.mem_append_right _ ((hnd.mem_sdiff_iff).2 ⟨hbh, hbho⟩)))
        (hb0ne bh hbh hbho) y ⟨by omega, by simp only [Hole.stop] at hb2 ⊢; omega⟩
  have e8 : (R0 .x10 + 8#64).toNat = (R0 .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (R0 .x10 + 16#64).toNat = (R0 .x10).toNat + 16 := toNat_add_ofNat (by omega)
  -- the elements
  have htake : src.take (k + 1) = src.take k ++ [f] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk, hfk]; rfl
  have hlk : (fs ++ src.take k).length = fs.length + k := by
    simp only [List.length_append, List.length_take]; omega
  have harr1 : ArrH 24 FormAtH (((M.setMem A (BitVec.ofNat 64 f.terms.length)).setMem (A + 8#64) q).setMem
      (A + 16#64) (BitVec.ofNat 64 f.terms.length)) Pd (fs ++ src.take k) (ebsL ++ C) := by
    refine harr.keepF (by rw [hlk]; omega) fun y hy => ?_
    rcases hy with hy | ⟨b, hb, hm⟩
    · rw [hlk] at hy
      obtain ⟨b, hb, hm⟩ := inBlocks_buf (bufB := [b0]) (.inr ⟨by omega, b0, rfl, hb0a, hb0s⟩)
        (show fs.length + k ≤ Cp by omega) hy
      rw [List.mem_singleton] at hb
      subst hb
      exact (hst y (.inl (by omega))).trans (hkb y ⟨_, hb0lv, hm⟩)
    · rw [List.flatten_append] at hb
      rcases List.mem_append.1 hb with hb | hb
      · exact hkk b (hlvE b hb) (hb0ne b (F.hebs b hb).1 (F.hebs b hb).2.1) y hm
      · exact hkk b (hlvC b hb) (hCne b hb) y hm
  have hform : FormAtH (((M.setMem A (BitVec.ofNat 64 f.terms.length)).setMem (A + 8#64) q).setMem
      (A + 16#64) (BitVec.ofNat 64 f.terms.length)) A f (qB ++ T.flatten) := by
    unfold FormAtH
    rw [show A + BitVec.ofNat 64 GenF.Layouts.Form.terms = A from BitVec.add_zero A]
    refine VecAtH.of_arr (ptr := q) (cap := f.terms.length) ?_ ?_ ?_ (le_refl _) (by omega) hqn hq ?_
    · rw [show A + BitVec.ofNat 64 GenF.Layouts.Vec.cap = A from BitVec.add_zero A,
        getMem_setMem_nat (by rw [eA16]; omega), getMem_setMem_nat (by rw [eA8]; omega),
        MachineState.getMem_setMem_eq]
    · rw [show A + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = A + 8#64 from rfl,
        getMem_setMem_nat (by rw [eA16, eA8]; omega), MachineState.getMem_setMem_eq]
    · rw [show A + BitVec.ofNat 64 GenF.Layouts.Vec.len = A + 16#64 from rfl, MachineState.getMem_setMem_eq]
    · refine harrT.keepT (by omega) fun y hy => hst y ?_
      rcases hy with hy | ⟨b, hb, hm⟩
      · obtain ⟨b, hb, hm⟩ := inBlocks_buf hq (le_refl _) hy
        exact hob' b (hnew0 b (List.mem_append_left _ hb)).1 (hnew0 b (List.mem_append_left _ hb)).2 y hm
      · exact hob' b (hnew0 b (List.mem_append_right _ hb)).1 (hnew0 b (List.mem_append_right _ hb)).2 y hm
  -- the source slice
  obtain ⟨ebsS, hsn, harrS, hsbsE⟩ := formSliceAtH_arr hsl
  have hslice : FormSliceAtH (((M.setMem A (BitVec.ofNat 64 f.terms.length)).setMem (A + 8#64) q).setMem
      (A + 16#64) (BitVec.ofNat 64 f.terms.length)) (R0 .x11) src sbs := by
    refine ⟨ebsS, hsn, harrS.1, (harrS.keepF hsn fun y hy => ?_).2, hsbsE⟩
    rcases hy with hy | ⟨b, hb, hm⟩
    · rcases F.hsrc with h0 | ⟨-, h1 | ⟨bs, hbs, hbso, hb1, hb2⟩⟩
      · omega
      · exact (hst y (.inr (by omega))).trans (hfr y (not_wf_above (by omega) (by omega)))
      · exact hkk bs (hperm.mem_iff.2 (List.mem_append_right _ ((hnd.mem_sdiff_iff).2 ⟨hbs, hbso⟩)))
          (hb0ne bs hbs hbso) y ⟨by omega, by simp only [Hole.stop] at hb2 ⊢; omega⟩
    · rw [← hsbsE] at hb
      exact hkk b (hlvS b hb) (hb0ne b (F.hsbs b hb).1 (F.hsbs b hb).2.1) y hm
  -- the frame of the three stores
  have hinA : ∀ y : Word, (A.toNat ≤ y.toNat ∧ y.toNat < A.toNat + 24) → b0.Mem y.toNat := fun y hy =>
    ⟨by omega, by simp only [Hole.stop]; omega⟩
  have hfr3 : FrameW (fun y : Word => A.toNat ≤ y.toNat ∧ y.toNat < A.toNat + 24) M
      (((M.setMem A (BitVec.ofNat 64 f.terms.length)).setMem (A + 8#64) q).setMem (A + 16#64)
        (BitVec.ofNat 64 f.terms.length)) :=
    (((FrameW.refl _ M).setMem ⟨le_refl _, by omega⟩).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩
  have hgb' := hA'.1.1
  have hgt' := hA'.1.2.1
  refine ⟨(hslotk _ 168 (toNat_neg rfl (by omega)) (by omega)).trans s8,
    (hslotk _ 160 (toNat_neg rfl (by omega)) (by omega)).trans s16,
    (hslotk _ 152 (toNat_neg rfl (by omega)) (by omega)).trans s24,
    (hslotk _ 144 (toNat_neg rfl (by omega)) (by omega)).trans s32,
    ⟨(hslotk _ 8 (toNat_neg rfl (by omega)) (by omega)).trans v1,
      (hslotk _ 16 (toNat_neg rfl (by omega)) (by omega)).trans v2,
      (hslotk _ 24 (toNat_neg rfl (by omega)) (by omega)).trans v3,
      (hslotk _ 32 (toNat_neg rfl (by omega)) (by omega)).trans v4,
      (hslotk _ 40 (toNat_neg rfl (by omega)) (by omega)).trans v5,
      (hslotk _ 48 (toNat_neg rfl (by omega)) (by omega)).trans v6,
      (hslotk _ 56 (toNat_neg rfl (by omega)) (by omega)).trans v7,
      (hslotk _ 64 (toNat_neg rfl (by omega)) (by omega)).trans v8,
      (hslotk _ 72 (toNat_neg rfl (by omega)) (by omega)).trans v9,
      (hslotk _ 80 (toNat_neg rfl (by omega)) (by omega)).trans v10,
      (hslotk _ 88 (toNat_neg rfl (by omega)) (by omega)).trans v11,
      (hslotk _ 96 (toNat_neg rfl (by omega)) (by omega)).trans v12,
      (hslotk _ 104 (toNat_neg rfl (by omega)) (by omega)).trans v13⟩,
    (hhdr _ (le_refl _) (by omega)).trans hc, (hhdr _ (by omega) (by omega)).trans hpt,
    (hhdr _ (by omega) (by omega)).trans hln, hle, hCp, hPd, .inr ⟨by omega, b0, rfl, hb0a, hb0s⟩,
    by omega, by simp [hCl], ?_, hslice, ?_, ?_, hhi', ?_, ?_, ?_, ?_, ?_, hcap⟩
  · rw [htake, ← List.append_assoc, ← List.append_assoc]
    refine harr1.snoc ?_
    rw [hlk, show Pd + BitVec.ofNat 64 (24 * (fs.length + k)) = A from
      BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), hAn])]
    exact hform
  · refine allocAt_keep' hA' hfr3 fun y hy => ⟨?_, fun gh hgh hm => ?_⟩
    · have := hinA y hy; simp only [Hole.Mem, Hole.stop] at this; omega
    · exact (hcan'.hole_live hgh hb0lv').not_mem hm (hinA y hy)
  · exact List.perm_iff_count.2 fun a => by
      have h1 := hperm'.count_eq a
      have h2 := hperm.count_eq a
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.count_append]
        at h1 h2 ⊢
      omega
  · have hmono : spent res src k ≤ spent res src (k + 1) := by
      simp only [spent, htake, List.map_append, List.sum_append]; omega
    intro b hb
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at hb
    rcases hb with (hb | hb) | hb
    · obtain ⟨h1, h2⟩ := hfresh b (by simp [hb])
      exact ⟨h1, fun h => (h2 h).trans (by omega)⟩
    · obtain ⟨-, h1, h2, -⟩ := hnew b (List.mem_append.2 hb)
      exact ⟨h1, h2⟩
    · obtain ⟨h1, h2⟩ := hfresh b (by simp [hb])
      exact ⟨h1, fun h => (h2 h).trans (by omega)⟩
  · intro b hb
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at hb
    rcases hb with (hb | hb) | hb
    · exact happ b (by simp [hb])
    · exact (hnew b (List.mem_append.2 hb)).2.2.2
    · exact happ b (by simp [hb])
  · refine hF.trans (FrameW.trans (hfr.mono fun y hy => wf_heapW F.hsp hsl' (fun b hb hbo =>
      hperm.mem_iff.2 (List.mem_append_right _ ((hnd.mem_sdiff_iff).2 ⟨hb, hbo⟩))) hy) hfr3 fun y hy => ?_)
      fun _ h => h
    have := hinA y hy
    simp only [Hole.Mem, Hole.stop] at this
    refine HeapW.owned (by omega) (by omega) fun b hb hm => ?_
    by_contra hbo
    have := hob b (hperm.mem_iff.2 (List.mem_append_right _ ((hnd.mem_sdiff_iff).2 ⟨hb, hbo⟩)))
      (hb0ne b hb hbo) y hm
    omega
  · refine EnvH.static_setMem (EnvH.static_setMem (EnvH.static_setMem hS ?_) ?_) ?_ <;>
      first | (rw [eA16]; omega) | (rw [eA8]; omega) | omega
  · simp only [MachineState.code_setMem, hcode]

/-- `8 w + 16 w`, the slot offset of element `w`. -/
theorem sh43' {w : Word} (h : 24 * w.toNat < 2 ^ 64) : (w <<< 4 + w <<< 3).toNat = 24 * w.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

theorem toNat_ofNat_lt' {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem ofNat_add_one (a : Nat) : BitVec.ofNat 64 a + 1#64 = BitVec.ofNat 64 (a + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]

set_option rv_sym.heap true in
/-- **A cloned form stored** (labels 38 to 49), to the outer loop's head with `k + 1` forms or to the exit. -/
theorem store_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM needR : Nat} {top ret : Word}
    {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ res : Nat} {fs src : List Form}
    {ebsL : List (List Hole)} {sbs : List Hole}
    (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs) {Q : State rvIsa → Prop}
    {rest : List Frame} {k : Nat}
    (hexit : ∀ R M, Ou env top ret m0 R0 live own τ res fs src ebsL sbs src.length R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 254, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ R M, Ou env top ret m0 R0 live own τ res fs src ebsL sbs (k + 1) R M →
      R .x25 = BitVec.ofNat 64 (k + 1) → k + 1 < src.length →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 100, ret, top⟩ :: rest, R, M⟩)
    (R : Reg → Word) (M : MachineState) (hSf : Sf env top ret m0 R0 live own τ res fs src ebsL sbs k R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 76, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨Cp, Pd, bufB, C, g, lv, Mk, f, q, qB, T, g', lv', hO, hf, hfr, hS, hcode, h2, h19, h25, h27, h20, h12,
    hq, hqn, hT, harrT, hA', hperm', hhi', hnew⟩ := hSf
  have hp := F.hp
  have hL := F.hL
  have hw := F.win
  have hstk := F.stk
  have hsl' : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hO' := hO
  obtain ⟨-, s16, -, -, -, -, -, -, hle, hCp, hPd, hbuf, hkn, -, -, -, hA, hperm, -⟩ := hO'
  obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.1 hf
  have hpd : M.getMem (top + 18446744073709551456#64) = Pd :=
    (hfr _ (not_wf_slot (c := 160) hsl' (toNat_neg (k := 160) rfl (by omega)) (by omega))).trans s16
  obtain ⟨b0, rfl, hb0a, hb0s⟩ : ∃ b0, bufB = [b0] ∧ b0.addr = Pd.toNat ∧ b0.size = alignSize (24 * Cp) := by
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, h1, h2, h3⟩
    · omega
    · exact ⟨b, h1, h2, h3⟩
  have hb0k := hA.1.2.2.1.block b0 (hperm.mem_iff.2 (by simp))
  have hgb := hA.1.1
  have hgt := hA.1.2.1
  have halg := le_alignSize' (24 * Cp)
  simp only [Hole.stop] at hb0k
  have hPd8 : Pd.toNat % 8 = 0 := by rw [← hb0a]; exact Nat.mod_eq_zero_of_dvd hb0k.2.1
  have eL : (BitVec.ofNat 64 (fs.length + k)).toNat = fs.length + k := toNat_ofNat_lt' (by omega)
  have hAn : (Pd + (BitVec.ofNat 64 (fs.length + k) <<< 4 + BitVec.ofNat 64 (fs.length + k) <<< 3)).toNat =
      Pd.toNat + 24 * (fs.length + k) := by
    rw [BitVec.toNat_add, sh43' (by rw [eL]; omega), eL]; omega
  have hcd : ∀ v1 v2 a1 a2 a3 : Word,
      (((M.setMem a1 v1).setMem a2 q).setMem a3 v2).code = m0.code := fun _ _ _ _ _ => by
    simp only [MachineState.code_setMem, hcode]
  have hR := And.intro h2 (And.intro h19 (And.intro h25 (And.intro h27 (And.intro h20 h12))))
  rv_introT hR
  rv_symTH hp stop [100, 254] with [hL]
  all_goals simp only [hpd] at *
  all_goals generalize hAd : Pd + (BitVec.ofNat 64 (fs.length + k) <<< 4 + BitVec.ofNat 64 (fs.length + k) <<< 3) = A
    at *
  all_goals have eA8 : (A + 8#64).toNat = A.toNat + 8 := toNat_add_ofNat (by omega)
  all_goals have eA16 : (A + 16#64).toNat = A.toNat + 16 := toNat_add_ofNat (by omega)
  all_goals try first
    | omega
    | exact hw.heap (by omega) (by omega)
    | (refine (hw.after ?_).noCodeAt (hw.heap ?_ ?_) (by decide) <;>
        first | (simp only [MachineState.code_setMem, hcode]) | omega)
  all_goals have hM := store_mem F hO hf hfr hS hcode hq hqn hT harrT hA' hperm' hhi' hnew hAn
  all_goals have hn := hM.2.2.1
  all_goals rw [ofNat_add_one, ofNat_add_one, Nat.add_assoc] at *
  · -- `k + 1 = n`: the exit
    rw [hn] at hc
    have hkn' : k + 1 = src.length := by
      have := congrArg BitVec.toNat hc
      rwa [toNat_ofNat_lt' (by omega), toNat_ofNat_lt' (by omega)] at this
    refine hexit _ _ ⟨Cp, Pd, [b0], C ++ [qB ++ T.flatten], g', lv', rfl, ?_, rfl, ?_⟩
    · show BitVec.ofNat 64 (fs.length + (k + 1)) = _; rw [hkn']
    · rw [← hkn']; exact hM
  · rw [hn] at hc
    have hkn' : k + 1 < src.length := by
      have : k + 1 ≠ src.length := fun e => hc (by rw [e])
      omega
    exact hnext _ _ ⟨Cp, Pd, [b0], C ++ [qB ++ T.flatten], g', lv', rfl, rfl, rfl, hM⟩ rfl hkn'

end Rv64mc.ProofF.Layout.SpecExtend

/--
info: 'Rv64mc.ProofF.Layout.SpecExtend.store_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.SpecExtend.store_ok
