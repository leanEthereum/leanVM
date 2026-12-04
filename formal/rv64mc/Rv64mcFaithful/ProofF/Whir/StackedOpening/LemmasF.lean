/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.LemmasF

  **Shared lemmas of `verify_stacked_opening`'s final level, exits and entry** (queue F of wave W2): what the parts
  A15 to A19, A21, A22 and A1 share beyond `Lemmas.lean`.

  ## Main results

  * `eslice_take_of_body`: a prefix of an `E` buffer in a block in use is a callee's slice, kept, below the stack.
-/

import Rv64mcFaithful.ProofF.Whir.StackedOpening.Lemmas
import Rv64mcFaithful.ProofF.Shared.Lemmas.MultilinearArgs
import Rv64mcFaithful.ProofF.Shared.Lemmas.Block
import Rv64mc.Heap.BlockMembers.Run

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Shared.Contracts (EListAtH ESliceH)

/-- **A prefix of an `E` buffer in a block in use is a slice** for any callee at `sp`: `xs.take k` at `ptr` with
length `k`, its bytes kept (`KeptH`), and below the heap's top where nonempty. -/
theorem eslice_take_of_body {env : EnvH} {M M' : MachineState} {g : LHeap} {lv bs : List Hole} {sp ptr : Word}
    {cap k : Nat} {xs : List E} (hb : BodyAtH GenF.Layouts.E.byteSize EEl M cap ptr xs bs)
    (hat : AllocAt env.alloc M' g lv) (hsub : ∀ b ∈ bs, b ∈ lv)
    (hwin : 0x10000000 ≤ env.alloc.bottom ∧ env.alloc.top ≤ 0x78000000) (hk : k ≤ xs.length) :
    ESliceH env sp ptr (BitVec.ofNat 64 k) (xs.take k) M ∧
      KeptH env lv [] sp ptr (GenF.Layouts.E.byteSize * (xs.take k).length) ∧
      (xs.take k = [] ∨ ptr.toNat + GenF.Layouts.E.byteSize * (xs.take k).length ≤ env.alloc.top) := by
  obtain ⟨hle, hlt, hend, hbuf, hel⟩ := hb
  have hlen : (xs.take k).length = k := by simp [hk]
  simp only [GenF.Layouts.E.byteSize] at hend hbuf hel ⊢
  have hel' : EListAtH M ptr ((xs.take k).map Model.limbs) := by
    refine ⟨by simp only [List.length_map, hlen, GenF.Layouts.E.byteSize]; nlinarith, fun j hj => ?_⟩
    simp only [List.length_map, hlen] at hj
    simpa [EEl, GenF.Layouts.E.byteSize, List.getElem_take] using hel j (by omega)
  rw [hlen]
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    exact ⟨⟨by simp, by simpa using hel', .inl (by simp)⟩, by simpa using KeptH.zero, .inl (by simp)⟩
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · omega
  obtain ⟨hb1, hb2, hb3⟩ := allocAt_block hat (hsub b (by simp))
  have hsz := le_alignSize (16 * cap)
  rw [← hbs] at hsz
  have hkc : 16 * k ≤ 16 * cap := by omega
  refine ⟨⟨by rw [hlen], hel', .inr ⟨by rw [← hba]; exact hb3, inWindow_iff.2 (.inl ⟨by omega, by
    simp only [GenF.Layouts.E.byteSize, hlen]; omega⟩), .inl (by
    simp only [GenF.Layouts.E.byteSize, hlen]; have := env.layout; have := env.alloc_ok; unfold AllocEnv.Ok at *
    omega)⟩⟩, KeptH.of_block (b := b) (hsub b (by simp)) List.not_mem_nil (by omega) (by simp only [Hole.stop]; omega)
    hb1 (by simp only [Hole.stop]; omega), .inr (by omega)⟩

/-! ## The drops: the caller's blocks among the blocks to free

The pilot's drop parts (`ProofF/StackedOpening/Chain.lean`) keep, through their `ContK` continuations, the words of
the blocks still to free. Listing the caller's blocks `X.live` after them, with nothing left in use (`fin = []`),
keeps the caller's blocks too (`heapSt_aug`); `heapSt_deaug` returns to the cuts' form. -/

theorem diff_self_nil (l : List Hole) : l.diff l = [] := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem append_diff_left (rem fin : List Hole) : (rem ++ fin).diff rem = fin := by
  induction rem with
  | nil => rfl
  | cons a t ih => simp [ih]

open _root_.Rv64mc.ProofF.StackedOpening (HeapSt) in
/-- **The blocks still to free and the caller's**, nothing left in use. -/
theorem heapSt_aug {env : EnvH} {M : MachineState} {rem fin : List Hole} (h : HeapSt env M rem fin) :
    HeapSt env M (rem ++ fin) [] := by
  obtain ⟨lv, ⟨g, hat⟩, hnd, hin, rfl⟩ := h
  have hlv := canon_nodup hat.1.2.2.1
  refine ⟨lv, ⟨g, hat⟩, List.nodup_append.2 ⟨hnd, hlv.diff, fun a ha b hb e => ?_⟩, fun b hb => ?_, ?_⟩
  · subst e; exact ((hlv.mem_sdiff_iff).1 hb).2 ha
  · rcases List.mem_append.1 hb with hb | hb
    · exact hin b hb
    · exact List.diff_subset _ _ hb
  · rw [List.diff_append, diff_self_nil]

open _root_.Rv64mc.ProofF.StackedOpening (HeapSt) in
/-- **Back to the cuts' form**: the caller's blocks, last among the blocks to free, are the blocks left in use. -/
theorem heapSt_deaug {env : EnvH} {M : MachineState} {rem fin : List Hole} (h : HeapSt env M (rem ++ fin) []) :
    HeapSt env M rem fin := by
  obtain ⟨lv, ⟨g, hat⟩, hnd, hin, hdf⟩ := h
  have hlv := canon_nodup hat.1.2.2.1
  have hp : lv.Perm (rem ++ fin) := (List.perm_ext_iff_of_nodup hlv hnd).2 fun x => ⟨fun hx => by
    by_contra hn
    have : x ∈ lv.diff (rem ++ fin) := (hlv.mem_sdiff_iff).2 ⟨hx, hn⟩
    rw [hdf] at this; exact absurd this List.not_mem_nil, hin x⟩
  obtain ⟨⟨hb, ht, hc, hu⟩, hr⟩ := hat
  refine ⟨rem ++ fin, ⟨g, ⟨hb, ht, hc.perm hp, by rw [hu]; exact (hp.map Hole.size).sum_eq⟩, hr⟩,
    (List.nodup_append.1 hnd).1, fun b hb => List.mem_append_left _ hb, append_diff_left rem fin⟩

open _root_.Rv64mc.ProofF.StackedOpening (Wr Keep) in
/-- **What a drop keeps of the caller's memory**: the pilot's frame (the stack below the frame's base, the allocator's
static, the heap) and the caller's blocks kept give every word a step at the entry's stack top does not write. -/
theorem keepX_of {X : Ctx} {M0 M : MachineState} (hf : FrameW (Wr X.env X.sp) M0 M) (hK : Keep X.live M M0)
    (hsp : X.sp.toNat ≤ (X.regs .x2).toNat) : FrameW (StepW X.env X.live (X.regs .x2)) M0 M := by
  intro a ha
  unfold StepW MayWriteH at ha
  by_cases hh : X.env.alloc.bottom ≤ a.toNat ∧ a.toNat < X.env.alloc.top
  · have hp : Prot X.live [] a.toNat := by
      by_contra hp; exact ha (.inr (.inr (.inr ⟨hh.1, hh.2, hp⟩)))
    obtain ⟨b, hb, -, hm⟩ := hp
    exact hK b hb a hm.1 hm.2
  · refine hf a ?_
    rintro (h | h | h)
    · exact ha (.inl ⟨h.1, by omega⟩)
    · exact ha (.inr (.inr (.inl h)))
    · exact hh h

/-- **The transcript kept** where no step at the entry's stack top wrote (the entry's `VsoPre`; the entry's
allocator for the caller's blocks). -/
theorem tr_keep {X : Ctx} {M M' m : MachineState} {t' : Model.TState} {g : LHeap}
    (hlo : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hAt : AllocAt X.env.alloc m g X.live)
    (hk : FrameW (StepW X.env X.live (X.regs .x2)) M M') (hT : Tr X M t') : Tr X M' t' := by
  obtain ⟨hTP, hbsl, hOT, hOP, -⟩ := hP
  obtain ⟨hT1, hq⟩ := hT
  have hlv : ∀ b ∈ X.live, b ∈ X.live := fun b hb => hb
  have hTa := hT1.aligned
  have hTn := hT1.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hTn
  have hTnW : ∀ x : Word, (X.regs .x10).toNat ≤ x.toNat →
      x.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize → ¬ StepW X.env X.live (X.regs .x2) x :=
    fun x h1 h2 => region_nW hAt hlo hlv (by decide) hTa hTP.2.1 hOT h1 h2
  have hpq : proofAddr M' (X.regs .x10) = proofAddr M (X.regs .x10) := by
    unfold proofAddr
    refine hk _ (hTnW _ ?_ ?_) <;> rw [toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)] <;>
      simp only [GenF.Layouts.Transcript.proof, GenF.Layouts.Transcript.byteSize] <;> omega
  refine ⟨TranscriptAtH.keep hT1 hk hTnW (fun x h1 h2 => ?_) (fun b hb x h1 h2 => ?_), hpq.trans hq⟩
  · rw [hq] at h1 h2
    exact proof_nW hAt hlo hlv hae (by decide) hTP.2.2.1 hOP h1 h2
  · have hbl := hbsl b hb
    have h8 := (hAt.1.2.2.1.block b hbl).2.1
    exact nW_of hAt hlo (.inr (.inl ⟨b, hbl, by simp only [Hole.Mem, Hole.stop]; omega⟩))

open _root_.Rv64mc.ProofF.StackedOpening (HeapSt St Wr Mid Keep blocks blkA blkB blkS blkG elems slot_eq block_in
  elems_congr shl_80 vecBlocks) in
/-- **`M` from a drop's state**: the pilot's chain from a drop cut (memory `M0`) to label 1326, with the caller's
blocks listed last among the blocks to free (`heapSt_aug`), gives `MAt`: the frame, the arguments and the transcript
kept (`keepX_of`, `tr_keep`), the blocks `Chain.blocks` read alike from the slots and the claims' words kept. -/
theorem m_of {X : Ctx} {need : Nat} {ret top : Word} {M0 M : MachineState} {r0 r : Reg → Word}
    {v8 v9' w vA v9 : Word} (hE : Entry X need ret top) (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) (hae : X.env.alloc = AllocEnv.image)
    (hFr : Fr X r0 M0) (hRes : Res X w M0) (hGl : GlOk X M0) (h9 : M0.getMem (X.at_ 0x280) = v9)
    (hM : Mid X.env X.sp M0 [] v8 v9' w (blocks M0 X.sp vA v9 ++ X.live) r M)
    (hK : Keep (blocks M0 X.sp vA v9 ++ X.live) M M0) (h21 : r .x21 = vA) : MAt X r M := by
  obtain ⟨⟨h2, h23, hf, hS, hcode⟩, h8, h9', h22, hH⟩ := hM
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨g0, hA0, -⟩ := hE.1.2.2.2.1.2
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hfr : X.sp.toNat + 0x380 ≤ 0xc0000000 := by omega
  have hst : X.env.stackLimit.toNat ≤ X.sp.toNat := by omega
  have es : ∀ o, o + 8 ≤ 0x380 → M.getMem (X.sp + BitVec.ofNat 64 o) = M0.getMem (X.sp + BitVec.ofNat 64 o) :=
    fun o ho => slot_eq hf hfr hst ho
  have sl : ∀ o, o + 8 ≤ 0x380 → M.getMem (X.at_ o) = M0.getMem (X.at_ o) := es
  have hkX := keepX_of hf (hK.mono fun b hb => List.mem_append_right _ hb) (by omega)
  -- the blocks, read from kept slots and the claims' kept words
  have hel : elems M v9 (M0.getMem (X.sp + 0x288#64)).toNat = elems M0 v9 (M0.getMem (X.sp + 0x288#64)).toNat := by
    obtain ⟨hlen, hcap⟩ := hGl
    by_cases hz : (M0.getMem (X.sp + 0x288#64)).toNat = 0
    · rw [hz]; rfl
    set c := M0.getMem (X.sp + 0x278#64)
    have hlen' : (M0.getMem (X.sp + 0x288#64)).toNat ≤ c.toNat := hlen
    have hc0 : c ≠ 0#64 := fun e => hz (by have := congrArg BitVec.toNat e; simp at this; omega)
    set bB : Hole := ⟨v9.toNat, alignSize ((c <<< 6) + (c <<< 4)).toNat⟩
    have hBl : bB ∈ blocks M0 X.sp vA v9 := by
      simp only [blocks, List.mem_append]; right; right; left; simp [blkB, vecBlocks, hc0, bB, c]
    obtain ⟨lv, ⟨hh, hat⟩, -, hin, -⟩ := hH
    obtain ⟨-, hBt, -⟩ := block_in hat (hin bB (List.mem_append_left _ hBl))
    have hsz : ((c <<< 6) + (c <<< 4)).toNat = 80 * c.toNat := by
      rw [shl_80, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hcap
    have hsize : 80 * c.toNat ≤ bB.size := by
      show 80 * c.toNat ≤ alignSize ((c <<< 6) + (c <<< 4)).toNat
      rw [hsz]; exact le_alignSize _
    have hstop : bB.stop = v9.toNat + bB.size := rfl
    exact elems_congr hBt (fun a h1 h2 => hK bB (List.mem_append_left _ hBl) a h1 h2) _ v9 (le_refl _)
      (by omega)
  have hbl : blocks M X.sp vA (M.getMem (X.at_ 0x280)) = blocks M0 X.sp vA v9 := by
    rw [sl 0x280 (by decide), h9]
    simp only [blocks, blkA, blkB, blkS, blkG]
    simp (disch := decide) only [es]
    rw [hel]
  have hFW : FrameW X.Wr X.m M := by
    refine hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hkX fun a ha => ?_
    unfold StepW MayWriteH at ha
    unfold Ctx.Wr HeapW MayWriteH
    rcases ha with h | h | h | ⟨h1, h2, h3⟩
    · exact .inl h
    · exact h.elim
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨h1, h2, h3⟩))
  obtain ⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, -, -, hC⟩ := hFr
  unfold MAt Dr
  rw [h21, hbl, h22]
  refine ⟨v8, v9', ⟨⟨h2, (sl _ (by decide)).trans f1, (sl _ (by decide)).trans f2, (sl _ (by decide)).trans f3,
    (sl _ (by decide)).trans f4, (sl _ (by decide)).trans f5, (sl _ (by decide)).trans f6,
    (sl _ (by decide)).trans f7, (sl _ (by decide)).trans f8, (sl _ (by decide)).trans f9,
    (sl _ (by decide)).trans f10, (sl _ (by decide)).trans f11, (sl _ (by decide)).trans f12,
    (sl _ (by decide)).trans f13, hFW, hS, hcode.trans hC⟩,
    ⟨⟨h2, h23, FrameW.refl _ _, hS, rfl⟩, h8, h9', h22, heapSt_deaug hH⟩, ?_, hRes.2.1, hRes.2.2⟩, ?_⟩
  · intro hw
    obtain ⟨t', h1, h2⟩ := hRes.1 hw
    exact ⟨t', h1, tr_keep (by omega) hae hP hA0 hkX h2⟩
  · unfold GlOk; rw [sl _ (by decide), sl _ (by decide)]; exact hGl

end Rv64mc.ProofF.Whir.StackedOpening
