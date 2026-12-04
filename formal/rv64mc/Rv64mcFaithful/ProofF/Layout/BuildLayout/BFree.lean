/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.BFree

  **`Post0` and `Post1` under a change of their extra blocks** (the frees of `build_layout`'s `FR` part): `Post0`
  carried to new extra blocks `Bt'` where the base is (`post0_gen`), and `Post1` after a `deallocate` of one of its
  extra blocks and the `used` update (`post1_free`).

  ## Main results

  * `post0_gen`, `post1_free`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.BKeep
import Rv64mcFaithful.ProofF.Layout.Frame.Free

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl)

/-- **`Post0` carried to new extra blocks `Bt'`**: the base carried from the blocks before `Bt` with `Bt` to them
with `Bt'`, `Post0`'s slots kept, the words of every block in use outside `Bt` kept. -/
theorem post0_gen {env : EnvH} {sp : Word} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {τ : Nat}
    {rows : List Word} {D D' : Nat} {Bt Bt' : List Hole} {r r' : Reg → Word} {M M' : MachineState} {g : LHeap}
    {lv lv' : List Hole} (hP : Post0 env sp R0 m0 live τ rows D Bt r M g lv)
    (hB : ∀ X, (∀ c ∈ X, c ∉ Bt) → Frame.BaseG lay env sp R0 m0 live τ D (X ++ Bt) r M g lv →
      ∃ g', Frame.BaseG lay env sp R0 m0 live τ D' (X ++ Bt') r' M' g' lv')
    (hs : ∀ o ∈ p0slots, M'.getMem (sl sp o) = M.getMem (sl sp o))
    (hk : ∀ c ∈ lv, c ∉ Bt → ∀ y : Word, c.Mem y.toNat → M'.getMem y = M.getMem y) :
    ∃ g', Post0 env sp R0 m0 live τ rows D' Bt' r' M' g' lv' := by
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB0, hFix, hHts⟩, hTl, hV, s1, s2, s3, s4⟩ := hP
  have hd := base_disj hB0
  have eX : bh ++ (bT ++ bu ++ bl ++ bc ++ Bt) = (bh ++ bT ++ bu ++ bl ++ bc) ++ Bt := by simp
  rw [eX] at hd hB0
  have hin : ∀ c ∈ bh ++ bT ++ bu ++ bl ++ bc, c ∈ lv := fun c hc =>
    hB0.heap.2.1.symm.subset (List.mem_append_left _ (List.mem_append_left _ hc))
  have hpos : ∀ c ∈ bh ++ bT ++ bu ++ bl ++ bc, 0 < c.size := fun c hc => by
    have := hB0.heap.1.1.2.2.1.block c (hin c hc); simp only [minSize] at this; omega
  have hK : ∀ X, (∀ c ∈ X, c ∈ bh ++ bT ++ bu ++ bl ++ bc) → Multilinear.ExtendClaims.BK M M' X :=
    fun X hX y ⟨c, hc, hm⟩ => hk c (hin c (hX c hc)) (not_mem_of_disj hd hpos (hX c hc)) y hm
  obtain ⟨g', hB1⟩ := hB _ (fun c hc => not_mem_of_disj hd hpos hc) hB0
  simp only [p0slots, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
  obtain ⟨e20, e30, e38, e48, e70, e68, e100, e108, e110, e28, e40, e50, e60, ef8, e118, e58, e88, e120, e130, e138,
    e148, e150, e128, e140, e158, ef0⟩ := hs
  obtain ⟨hG, hl6, f20, f30, f38, f48, f70⟩ := hFix
  refine ⟨g', bh, bT, bu, bl, bc, ⟨by simpa using hB1, ⟨hG, hl6, e20.trans f20, e30.trans f30, e38.trans f38,
    e48.trans f48, e70.trans f70⟩, ?_⟩, tl_keep hTl ?_ (hK _ fun c hc => by simp [hc]), vecs_keep hV ?_
    (hK _ fun c hc => ?_), e128.trans s1, e140.trans s2, e158.trans s3, ef0.trans s4⟩
  · unfold Hts; rw [e68]; exact bufW_keep uEl_keep hHts (hK _ fun c hc => by simp [hc])
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨e100, e108, e110, e28, e40, e50, e60, ef8⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨e118, e58, e88, e120, e130, e138, e148, e150⟩
  · simp only [List.mem_append] at hc ⊢; tauto

/-- **A free site of one of `Post1`'s extra blocks**: after `deallocate` and the `used` update, `Post1` without the
block, at registers keeping `sp` and the kappas', and the frame slots and the words of the blocks still in use
kept. -/
theorem post1_free {V : Ent} {need : Nat} {fd : Lfundef (Op Reg) Reg} (hC : Frame.Ctx lay V.toEnt need fd) {D : Nat}
    {Bt : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} {b : Hole}
    (hP : Post1 V.env V.sp V.R0 V.m0 V.live V.τ V.rows D Bt r M g lv) (hb : b ∈ Bt) {regs r1 : Reg → Word}
    {m1 : MachineState} (h2 : regs .x2 = V.sp) (h10 : (regs .x10).toNat = V.env.alloc.heap + 8)
    (h11 : (regs .x11).toNat = b.addr) (h13 : alignSize (regs .x13).toNat = b.size)
    (hf : FrameW (Alloc.Hyps.DeallocW V.env g.list regs M) M m1) (hpost : Alloc.Hyps.DeallocPost g.list regs M r1 m1)
    (hS : V.env.Static m1) (hc : m1.code = M.code) (r' : Reg → Word) (e2 : r' .x2 = V.sp) (e20 : r' .x20 = r .x20)
    (e21 : r' .x21 = r .x21) (e22 : r' .x22 = r .x22) :
    ∃ g', Post1 V.env V.sp V.R0 V.m0 V.live V.τ V.rows D (Bt.erase b) r'
        (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) g' (lv.erase b) ∧
      Frame.Kp lay V.toEnt (lv.erase b) M (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) := by
  obtain ⟨bK, hP0, hK, f22, f20⟩ := hP
  obtain ⟨hdj, hin⟩ := post0_blocks hP0
  have hbK : b ∉ bK := fun h => not_mem_of_disj hdj (fun c hc => (hin c (List.mem_append_left _ hc)).2) h hb
  have hbl : b ∈ lv := (hin b (List.mem_append_right _ hb)).1
  obtain ⟨_, _, _, _, _, ⟨hB0, -⟩, -⟩ := id hP0
  obtain ⟨-, -, hKp⟩ := Frame.free_post hC hB0 (b := b) (by simp [hb]) (Frame.Kp.refl lv M) h2 h10 h11 h13 hf hpost
    hS hc
  have hKe : Frame.Kp lay V.toEnt (lv.erase b) M (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) :=
    hKp
  obtain ⟨g', hP1⟩ := post0_gen (Bt' := bK ++ Bt.erase b) (r' := r') hP0 (fun X hX hB => by
      have hbX : b ∉ X := fun h => hX b h (List.mem_append_right _ hb)
      obtain ⟨g', hB', -⟩ := Frame.free_post hC hB (b := b) (by simp [hb]) (Frame.Kp.refl lv M) h2 h10 h11 h13 hf
        hpost hS hc
      refine ⟨g', ?_⟩
      have := hB' r' e2 trivial
      rwa [List.erase_append_right _ hbX, List.erase_append_right _ hbK] at this)
    (fun o ho => hKe.1 o (by
      simp only [p0slots, List.mem_cons, List.not_mem_nil, or_false] at ho; show o < 0x240; omega))
    (fun c hc hn y hy => hKe.2 c ((List.mem_erase_of_ne fun e => hn (by rw [e]; simp [hb])).2 hc) y hy)
  refine ⟨g', ⟨bK, hP1, ?_, e22.trans f22, e20.trans f20⟩, hKe⟩
  rw [e21]
  refine bufW_keep uEl_keep hK fun y ⟨c, hc, hm⟩ => hKe.2 c ?_ y hm
  have hcl := (hin c (List.mem_append_left _ hc)).1
  exact (List.mem_erase_of_ne fun e => hbK (by rw [← e]; exact hc)).2 hcl

/-- **The offsets done are `stack`'s**: every stacked block placed. -/
theorem ofs_full {K : List Nat} (hK : K.length = 158) : ofs K nbk = (stackRust K).1 := by
  unfold ofs stackRust
  rw [List.take_of_length_le (by rw [List.length_zip, stackOffsetsRust_length, bks_length hK, hK]; omega)]
  rfl

/-- **Column `0`'s placement** where all exist: its offset, the first placement. -/
theorem col0 {K : List Nat} (hK : K.length = 158) (hp : ∃ ps, pls K 158 = some ps) :
    ∃ v : BitVec 64, (stackRust K).1[0]? = some (some v) ∧ pls K 1 = some [some ⟨K.getD 0 0, v⟩] := by
  obtain ⟨ps, hps⟩ := hp
  obtain ⟨k0, K', rfl⟩ : ∃ k0 K', K = k0 :: K' := by
    cases K with
    | nil => simp at hK
    | cons k0 K' => exact ⟨k0, K', rfl⟩
  unfold pls at hps ⊢
  rw [List.zipIdx_cons, List.take_of_length_le (by simp at hK ⊢; omega), List.mapM_cons] at hps
  rw [List.zipIdx_cons, List.take_succ_cons, List.take_zero, List.mapM_cons, List.mapM_nil]
  have hq : qkeccakSlotRust 0 = none := by decide +kernel
  have ho : isOutputLaneRust 0 = false := by decide +kernel
  simp only [placementRust, hq, ho, Bool.false_eq_true, ↓reduceIte] at hps ⊢
  rcases hv : ((stackRust (k0 :: K')).1.getD 0 none) with _ | v
  · rw [hv] at hps; simp at hps
  refine ⟨v, ?_, rfl⟩
  rw [List.getD_eq_getElem?_getD] at hv
  rcases h0 : (stackRust (k0 :: K')).1[0]? with _ | o
  · rw [h0] at hv; simp at hv
  · rw [h0] at hv; simp at hv; rw [hv]

/-- **A buffer of plain elements with room owns exactly its one block.** -/
theorem bufW_one {α : Type} {sz : Nat} {El : MachineState → Word → α → List Hole → Prop}
    (hE : ∀ M a x eb, El M a x eb → eb = []) {M : MachineState} {ptr : Word} {c : Nat} {xs : List α}
    {bs : List Hole} (h : BufW sz El M ptr c xs bs) (hc : 0 < sz * c) :
    bs = [⟨ptr.toNat, alignSize (sz * c)⟩] := by
  obtain ⟨buf, ebs, -, -, -, hbuf, hl, hel, rfl⟩ := h
  have hf : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl' => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl'
    exact hE _ _ _ _ (hel i (by omega) hi)
  rcases hbuf with ⟨h0, -⟩ | ⟨-, ⟨ba, bsz⟩, rfl, hba, hbs⟩
  · omega
  · simp only at hba hbs; subst hba hbs; rw [hf, List.append_nil]

/-- `stack_offsets`' log is at most `64`. -/
theorem so_log_le (s : List Nat) : (stackOffsetsRust s).2 ≤ 64 := Nat.sub_le _ _

/-- `stack`'s log is `stack_offsets`' at least `16`. -/
theorem stk2 (K : List Nat) : (stackRust K).2 = max 16 (stackOffsetsRust (bks K)).2 := rfl

/-- A count shifted to its bytes. -/
theorem shl3N {c : Nat} (h : 8 * c < 2 ^ 64) : (BitVec.ofNat 64 c <<< 3).toNat = 8 * c := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]
  omega

end Rv64mc.ProofF.Layout.BuildLayout

namespace Rv64mc.ProofF.Layout.Frame

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl)

open Rv64mc.ProofF.Layout.Tables (flushes_keepG frameW_ne)
open Rv64mc.ProofF.Auto (allocAt_frame keepA_out)

variable {Λ : Lay} {V : Ent} {need : Nat} {fd : Lfundef (Op Reg) Reg}

/-- **A `__rust_alloc` site, then stores into the block and the slots `[w0, w1)`**: `BaseG` with the block at
`D + alignSize s`, and the slots outside the window and the words of the blocks in use kept (`allocG` without the
result's slot). -/
theorem allocR (hC : Ctx Λ V need fd) {D s w0 w1 : Nat} {B : List Hole} {r r' : Reg → Word}
    {M m1 M' : MachineState} {g g' : LHeap} {lv : List Hole} {q : Nat}
    (hw1 : Λ.lo ≤ w0) (hw2 : w1 ≤ Λ.hi) (hw : w0 ≤ w1)
    (hB : BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv)
    (hf1 : FrameW (StepW V.env lv V.sp) M m1) (hD : Auto.AllocNew V.env g lv (V.τ + D) s 8 q g' m1)
    (hf2 : FrameW (fun a => (q ≤ a.toNat ∧ a.toNat < q + alignSize s) ∨ FW V w0 w1 a ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat)) m1 M')
    (hst : V.env.Static M') (hc : M'.code = M.code) (h2 : r' .x2 = V.sp) (hkr : Λ.Kr V.R0 r') :
    BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize s) (B ++ [⟨q, alignSize s⟩]) r' M' g'
      (⟨q, alignSize s⟩ :: lv) ∧
      KpG Λ V lv (fun o' => w0 ≤ o' ∧ o' < w1) M M' := by
  have hfr := hC.fr
  have hh := hC.hifs
  have hae := hC.hae
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  have hss := V.env.stat_le_stack
  have hlo' := hD.lo
  have hhi' := hD.hi
  have hblk : ∀ a : Word, q ≤ a.toNat → a.toNat < q + alignSize s → (⟨q, alignSize s⟩ : Hole).Mem a.toNat :=
    fun a h1 h3 => by simp only [Hole.Mem, Hole.stop]; omega
  have hA' : AllocAt V.env.alloc M' g' (⟨q, alignSize s⟩ :: lv) := allocAt_frame hD.mem hf2 fun a ha => by
    rcases ha with ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact hD.keepA (hblk a h1 h3)
    · exact keepA_out hD.mem.1 (by omega)
    · exact keepA_out hD.mem.1 (by omega)
  have hx2 := hB.hsp
  have hFr : FrameW (HeapW V.env lv [] (fun _ _ a => FW V w0 w1 a) r M) M M' := by
    refine FrameW.trans (hf1.mono fun a ha => ?_) hf2 fun a ha => ?_
    · exact ha.heapW (fun b hb _ => hb) (by rw [hx2])
    · rcases ha with ⟨h1, h3⟩ | h | ⟨h1, h3⟩
      · exact (hD.stepW (sp := V.sp) (hblk a h1 h3)).heapW (fun b hb _ => hb) (by rw [hx2])
      · exact .inr (.inl h)
      · exact .inl ⟨h1, by rw [hx2]; exact h3⟩
  rw [hae] at hss; simp only [AllocEnv.image] at hss
  refine ⟨(base_call hC hB (regs := r) (bufs := [⟨q, alignSize s⟩]) (o := w0) (n := w1 - w0) hx2
    (fun a ha => by unfold FW at ha; omega) hw1 (by omega) hA' (hD.postRel [])
    (by simp) (by simpa using hD.fresh) hFr hst hc h2 hkr).1, fun o' ho' hP => hFr _ fun h => ?_,
    fun c hc a ha => hFr _ fun h => ?_⟩
  · have e := sl_toNat hC ho'
    rcases h with h | h | h | ⟨-, h, -⟩
    · rw [hx2] at h; omega
    · unfold FW at h; exact hP ⟨by omega, by omega⟩
    · rw [hae] at h; simp only [AllocEnv.image] at h; omega
    · rw [hae] at h; simp only [AllocEnv.image] at h; omega
  · have hb := blk_heap hC hB.heap.1 hc
    have ha' := ha
    simp only [Hole.Mem, Hole.stop] at ha'
    rcases h with h | h | h | ⟨-, -, hp⟩
    · omega
    · unfold FW at h; omega
    · rw [hae] at h; simp only [AllocEnv.image] at h; omega
    · exact hp ⟨c, hc, by simp, ha⟩

end Rv64mc.ProofF.Layout.Frame

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.post1_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.post1_free
