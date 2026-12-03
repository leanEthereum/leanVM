/-
  Rv64mcFaithful.ProofF.Layout.AddScaled.InsCore

  **The insert path's step of the loop's memory invariant** (`Core` after `k` terms of `other`, the search's
  `SMem` and the insert's `InsPost`, to `Core` after `k + 1`, the terms' buffer's pointer the grow's): the live
  set after the clone and the grow, the insert's stores, the clone's exit summed up.

  ## Main results

  * `ins_perm`: the live set after the clone and the grow, up to order
  * `insMem_ne`: a word apart from the new term and `self`'s length is kept by the insert's stores
  * `CloneOut.sum`: the clone's exit, its two cases summed up by the clone's blocks `eb`
  * `ins_core`: the insert path keeps `Core`, `self` the Model's `pre (k + 1)` at the grow's pointer
-/

import Rv64mcFaithful.ProofF.Layout.AddScaled.Step

namespace Rv64mc.ProofF.Layout.AddScaled

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Alloc.Hyps
open LeanVM.Protocol.Verifier

/-- **The live set after the clone `eb` and the grow to `nb`**: no grow (the buffer `nb` kept), a first buffer, or
the old buffer `bb` replaced. -/
theorem ins_perm {lv X F eb buf lv' : List Hole} {nb : Hole} (hp : lv.Perm (buf ++ F ++ X))
    (h : (buf = [nb] ∧ lv' = eb ++ lv) ∨ (buf = [] ∧ lv' = nb :: (eb ++ lv)) ∨
      (∃ bb, buf = [bb] ∧ bb ≠ nb ∧ bb ∉ eb ∧ lv' = (nb :: (eb ++ lv)).erase bb)) :
    lv'.Perm (nb :: (eb ++ F ++ X)) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨bb, rfl, hne, hnot, rfl⟩
  · refine (List.Perm.append_left eb hp).trans ?_
    simp only [List.singleton_append, List.append_assoc]
    exact List.perm_middle
  · simp only [List.nil_append] at hp
    simp only [List.append_assoc]
    exact (List.Perm.append_left eb hp).cons nb
  · rw [List.erase_cons_tail (by simpa using Ne.symm hne), List.erase_append_right _ hnot]
    simp only [List.append_assoc]
    refine ((List.Perm.append_left eb (hp.erase bb)).trans ?_).cons nb
    simp

/-- **The insert's stores keep a word** apart from the new term at `t` and from `self`'s length. -/
theorem insMem_ne {M : MachineState} {t self n q l a : Word} {e : Word × Word} (ht : t.toNat + 40 < 2 ^ 64)
    (hat : a.toNat < t.toNat ∨ t.toNat + 40 ≤ a.toNat) (hs : a ≠ self + 16#64) :
    (insMem M t self n q e l).getMem a = M.getMem a := by
  have e : ∀ o, o < 40 → (t + BitVec.ofNat 64 o).toNat = t.toNat + o := fun o ho => toNat_add_ofNat (by omega)
  have h0 : a ≠ t := Tactic.ne_of_toNat (by omega)
  have h8 : a ≠ t + 8#64 := Tactic.ne_of_toNat (by rw [e 8 (by omega)]; omega)
  have h16 : a ≠ t + 16#64 := Tactic.ne_of_toNat (by rw [e 16 (by omega)]; omega)
  have h24 : a ≠ t + 24#64 := Tactic.ne_of_toNat (by rw [e 24 (by omega)]; omega)
  have h32 : a ≠ t + 32#64 := Tactic.ne_of_toNat (by rw [e 32 (by omega)]; omega)
  simp only [insMem, MachineState.getMem_setMem_ne hs, MachineState.getMem_setMem_ne h32,
    MachineState.getMem_setMem_ne h24, MachineState.getMem_setMem_ne h16, MachineState.getMem_setMem_ne h8,
    MachineState.getMem_setMem_ne h0]

variable {env : EnvH} {E : En}

/-- **The clone's exit, summed up**: its blocks `eb` (none for an empty monomial, else the fresh block at `q`
holding `b`) put in front of the live set, the top raised by at most `bufCost 8 |b|`. -/
theorem CloneOut.sum {sp v30 : Word} {lv : List Hole} {g : LHeap} {τ : Nat} {b : List Nat} {M M' : MachineState}
    {g' : LHeap} {lv' : List Hole} (h : CloneOut env sp v30 lv g τ b M M' g' lv') (hτ : g.list.hi ≤ τ) :
    ∃ q eb, M'.getMem (sp + 0x28#64) = BitVec.ofNat 64 q ∧ FrameW (CloneW env lv sp) M M' ∧
      AllocAt env.alloc M' g' lv' ∧ env.Static M' ∧ M'.code = M.code ∧ lv' = eb ++ lv ∧ (∀ c ∈ eb, c ∉ lv) ∧
      g'.list.hi ≤ τ + bufCost 8 b.length ∧
      ((b = [] ∧ q = 8 ∧ eb = []) ∨ (b ≠ [] ∧ eb = [⟨q, alignSize (8 * b.length)⟩] ∧ env.alloc.bottom ≤ q ∧
        q + alignSize (8 * b.length) ≤ env.alloc.top ∧ UsizesAt M' q b)) := by
  obtain ⟨q, h28, -, hf, hA, hst, hcd, hc⟩ := h
  rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨h0, -, rfl, hn, hhi, hb, ht, hu⟩
  · exact ⟨8, [], h28, hf, hA, hst, hcd, rfl, by simp, by simp [bufCost]; omega, .inl ⟨rfl, rfl, rfl⟩⟩
  · refine ⟨q, _, h28, hf, hA, hst, hcd, rfl, by simpa using hn, ?_, .inr ⟨?_, rfl, hb, ht, hu⟩⟩
    · simp only [bufCost, show b.length ≠ 0 by omega, ↓reduceIte]; omega
    · rintro rfl; simp at h0

-- the insert path's whole step, one proof over the four memories
set_option maxHeartbeats 750000 in
/-- **The insert path keeps the loop's memory invariant**: after the search (`SMem`) and the insert (`InsPost`) of
`other`'s `k`-th term at the partition point, where no term has its monomial, `self` is the Model's `pre (k + 1)`. -/
theorem ins_core (hae : env.alloc = AllocEnv.image) (hh : HdrE E)
    (hx2 : env.stackLimit.toNat + 0xc0 ≤ (E.regs .x2).toNat) {k : Nat} (hk : k < E.g.terms.length)
    {M Ms M' : MachineState} (hC : Core env E k M) {gh : LHeap} {lv bs : List Hole}
    (hA : AllocAt env.alloc M gh lv)
    (hhi : gh.list.hi ≤ E.τ + growsP 40 E.cap0 (E.pre k).length + monoCost ⟨E.g.terms.take k⟩)
    (hp : lv.Perm (bs ++ E.lv.diff E.own)) (hbs : ∀ b ∈ bs, b ∉ E.lv ∨ b ∈ E.own)
    (hF : FormAtH M E.self ⟨E.pre k⟩ bs)
    (hcap : M.getMem E.self = BitVec.ofNat 64 (capTo E.cap0 (E.pre k).length))
    (hcl : capTo E.cap0 (E.pre k).length < 2 ^ 64)
    (hS : SMem env E.sp (E.pre k).length M Ms) {v30 : Word} {g' : LHeap} {lv' : List Hole}
    {ptr' cap' idx : Nat} {e : Word × Word}
    (hI : InsPost env E.sp E.self v30 lv gh gh.list.hi E.g.terms[k].1 (capTo E.cap0 (E.pre k).length)
      (M.getMem (E.self + 8#64)).toNat (E.pre k).length idx e Ms M' g' lv' ptr' cap')
    (hidx : idx = Model.partitionPointRust (E.pre k) (fun t => decide (t.1 < E.g.terms[k].1)))
    (hnot : ∀ h : idx < (E.pre k).length, ((E.pre k)[idx]).1 ≠ E.g.terms[k].1)
    (he : e = Model.limbs (E.w * E.g.terms[k].2)) (hil : idx ≤ (E.pre k).length) :
    Core env E (k + 1) M' ∧ M'.getMem (E.self + 8#64) = BitVec.ofNat 64 ptr' := by
  obtain ⟨M1, g1, lv1, M2, M3, hCl, hMid, hSh, hNo, rfl⟩ := hI
  obtain ⟨q, eb, hq28, hfC, hA1, hst1, hcd1, rfl, heb, hhi1, hcb⟩ := hCl.sum (le_refl _)
  obtain ⟨-, sk, -, scd⟩ := hS
  have hly := env.layout
  have hss := env.stat_le_stack
  have hsl := env.stackLimit.isLt
  obtain ⟨Ih, Is, -, -, -, -, -, -, -, -, Ib, It⟩ := imgFacts hae
  have hsp : E.sp.toNat = (E.regs .x2).toNat - 192 := toNat_neg rfl (by omega)
  have ts : ∀ o, o < 0xc0 → (E.sp + BitVec.ofNat 64 o).toNat = E.sp.toNat + o := fun o ho =>
    toNat_add_ofNat (by omega)
  have hhb := hdr_bs hh hA hp hbs (by omega)
  have hblk : ∀ {g0 : LHeap} {l : List Hole} {M0 : MachineState}, AllocAt env.alloc M0 g0 l → ∀ c ∈ l,
      env.alloc.bottom ≤ c.addr ∧ c.addr + c.size ≤ env.alloc.top ∧ c.addr % 8 = 0 := fun hA0 c hc => by
    have hk1 := hA0.1.2.2.1.block c hc
    rw [hA0.1.1, hA0.1.2.1] at hk1
    simp only [Hole.stop] at hk1
    obtain ⟨-, ⟨d, hd⟩, -, h1, h2⟩ := hk1
    exact ⟨h1, h2, by omega⟩
  have hbl : ∀ c ∈ bs, c ∈ lv := fun c hc => hp.mem_iff.2 (List.mem_append_left _ hc)
  -- `self`'s header: on the stack above the frame, or inside a block in use not in `bs`
  have hhs : ((E.regs .x2).toNat ≤ E.self.toNat ∧ E.self.toNat + 24 ≤ 0xc0000000) ∨
      E.self.toNat + 24 ≤ env.alloc.top := by
    rcases hh with ⟨-, ⟨h1, h2⟩ | ⟨c, hc, hco, -, h2⟩⟩
    · exact .inl ⟨h1, by simpa [GenF.Layouts.Form.byteSize] using h2⟩
    · have hcl' : c ∈ lv := hp.mem_iff.2 (List.mem_append_right _ (List.mem_diff_of_mem hc hco))
      have := hblk hA c hcl'
      simp only [Hole.stop, GenF.Layouts.Form.byteSize] at h2
      exact .inr (by omega)
  -- the terms' buffer
  generalize hP : M.getMem (E.self + 8#64) = P at hMid
  generalize hcd : capTo E.cap0 (E.pre k).length = cap at hMid hcap hcl
  have hF0 := hF
  unfold FormAtH at hF0
  rw [show ∀ x : Word, x + BitVec.ofNat 64 GenF.Layouts.Form.terms = x from fun x => BitVec.add_zero x] at hF0
  obtain ⟨capv, buf, ebs, hcv, -, hle, hcvl, hov, hbuf, harr, rfl⟩ := VecAtH.arr hF0
  have e8 : BitVec.ofNat 64 GenF.Layouts.Vec.ptr = 8#64 := rfl
  rw [e8, hP] at hov hbuf harr
  simp only [GenF.Layouts.VecUsizeE.byteSize] at hbuf hov hle harr
  rw [show BitVec.ofNat 64 GenF.Layouts.Vec.cap = 0#64 from rfl, BitVec.add_zero, hcap] at hcv
  obtain rfl : cap = capv := (ofNat_inj hcl hcvl).1 hcv
  have hold : oldBlocks cap P.toNat 40 = buf := by
    unfold oldBlocks
    rcases hbuf with ⟨h0, rfl⟩ | ⟨h0, bb, rfl, h1, h2⟩
    · simp only [show cap = 0 by omega, ↓reduceIte]
    · simp only [show cap ≠ 0 by omega, ↓reduceIte, ← h1, ← h2]
  have hlc : (E.pre k).length ≤ cap := hle
  have hold1 : ∀ b ∈ oldBlocks cap P.toNat 40, b ∈ eb ++ lv := fun b hb =>
    List.mem_append_right _ (hbl b (by rw [hold] at hb; exact List.mem_append_left _ hb))
  obtain ⟨hp8, hpb, hpt, hnb, hlc'⟩ := buf_room hold1 hlc hMid
  have hsh : ∀ a : Word, (a.toNat < env.stackLimit.toNat ∨ E.sp.toNat ≤ a.toNat) →
      ¬ (⟨ptr', alignSize (40 * cap')⟩ : Hole).Mem a.toNat → M3.getMem a = M2.getMem a := fun a h1 h2 => by
    have := Rv64mc.ProofF.Layout.le_alignSize' (40 * cap')
    simp only [Hole.Mem, Hole.stop] at h2
    by_cases hi : idx < (E.pre k).length
    · exact (hSh hi).2.1 a (by omega) h1
    · rw [hNo (by omega)]
  -- what the clone and the grow keep: outside the frame's slots `0x28` to `0x58` and the stack below `sp`, the
  -- header, the allocator's static, and the heap but the blocks in use other than the old buffer
  have hfar : ∀ (l : List Hole) (a : Word), ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < E.sp.toNat) →
      ¬ (E.sp.toNat + 0x28 ≤ a.toNat ∧ a.toNat < E.sp.toNat + 0x58) →
      ¬ (E.self.toNat ≤ a.toNat ∧ a.toNat < E.self.toNat + 24) →
      (¬ (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top) ∨ ∃ c ∈ l, c ∉ buf ∧ c.Mem a.toNat) →
      ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) →
      (∀ c ∈ l, c ∈ lv) → M2.getMem a = M.getMem a := fun l a h1 h2 h3 h4 hst hl => by
    have e1 : M1.getMem a = Ms.getMem a := hfC a fun hw => by
      rcases hw with (⟨w1, w2⟩ | hw | ⟨w1, w2⟩ | ⟨w1, w2, w3⟩) | ⟨w1, w2, -⟩
      · exact h1 ⟨w1, w2⟩
      · exact hw
      · exact hst ⟨w1, w2⟩
      · rcases h4 with h4 | ⟨c, hc, -, hm⟩
        · exact h4 ⟨w1, w2⟩
        · exact w3 ⟨c, hl c hc, by simp, hm⟩
      · exact h2 ⟨w1, w2⟩
    have e2 : M2.getMem a = M1.getMem a := hMid.2.2.1 a fun hw => by
      rcases hw with ⟨w1, w2⟩ | hw | ⟨w1, w2⟩ | ⟨w1, w2, w3⟩
      · exact h1 ⟨w1, w2⟩
      · rcases hw with rfl | rfl
        · exact h3 ⟨le_refl _, by omega⟩
        · have : (E.self + 8#64).toNat = E.self.toNat + 8 := toNat_add_ofNat (by
            rcases hhs with h | h <;> omega)
          exact h3 ⟨by omega, by omega⟩
      · exact hst ⟨w1, w2⟩
      · rcases h4 with h4 | ⟨c, hc, hcb, hm⟩
        · exact h4 ⟨w1, w2⟩
        · exact w3 ⟨c, List.mem_append_right _ (hl c hc), by rw [hold]; exact hcb, hm⟩
    rw [e2, e1, sk a (Tactic.ne_of_toNat (by rw [ts _ (by omega)]; omega)) h1]
  have hC0 := hC
  obtain ⟨-, -, -, -, -, -, hst0, hcd0, hfw0, -⟩ := hC0
  have hMid' := hMid
  obtain ⟨hm0, hm8, hmW, hA2, hst2, hcd2, hcase⟩ := hMid'
  have hal := Rv64mc.ProofF.Layout.le_alignSize' (40 * cap')
  obtain ⟨-, hnbt, -⟩ := hblk hA2 _ hnb
  simp only at hnbt
  have hkeepL : ∀ c ∈ lv, c ∉ buf → c ∈ lv' ∧ c ≠ ⟨ptr', alignSize (40 * cap')⟩ := fun c hc hcb =>
    mid_keep hlc hMid (List.mem_append_right _ hc) (by rw [hold]; exact hcb)
  -- `self`'s header apart from the new buffer
  have hhn : (E.regs .x2).toNat ≤ E.self.toNat ∨ E.self.toNat + 24 ≤ ptr' ∨
      ptr' + alignSize (40 * cap') ≤ E.self.toNat := by
    rcases hh with ⟨-, ⟨h1, -⟩ | ⟨c, hc, hco, h1, h2⟩⟩
    · exact .inl h1
    · have hcl' : c ∈ lv := hp.mem_iff.2 (List.mem_append_right _ (List.mem_diff_of_mem hc hco))
      have hcb : c ∉ buf := fun h => by
        rcases hbs c (List.mem_append_left _ h) with h' | h'
        · exact h' hc
        · exact hco h'
      obtain ⟨h3, h4⟩ := hkeepL c hcl' hcb
      have := live_disj hA2 h3 hnb h4
      simp only [Disj, Hole.stop, GenF.Layouts.Form.byteSize] at this h2
      omega
  have hs64 : E.self.toNat + 24 < 2 ^ 64 := by rcases hhs with h | h <;> omega
  have ht : (BitVec.ofNat 64 (ptr' + 40 * idx)).toNat = ptr' + 40 * idx := by
    rw [BitVec.toNat_ofNat]; omega
  have hs16 : (E.self + 16#64).toNat = E.self.toNat + 16 := toNat_add_ofNat (by omega)
  -- what the insert keeps of the grow's memory
  have hM2 : ∀ a : Word, ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < E.sp.toNat) →
      ¬ (ptr' ≤ a.toNat ∧ a.toNat < ptr' + alignSize (40 * cap')) → a.toNat ≠ E.self.toNat + 16 →
      (insMem M3 (BitVec.ofNat 64 (ptr' + 40 * idx)) E.self (BitVec.ofNat 64 E.g.terms[k].1.length)
        (M3.getMem (E.sp + 40#64)) e (BitVec.ofNat 64 (E.pre k).length + 1#64)).getMem a = M2.getMem a :=
    fun a h1 h2 h3 => by
      rw [insMem_ne (by omega) (by rw [ht]; omega) (Tactic.ne_of_toNat (by rw [hs16]; exact h3))]
      exact hsh a (by omega) (by simp only [Hole.Mem, Hole.stop]; omega)
  have hst3 : env.Static M3 := by
    by_cases hi : idx < (E.pre k).length
    · exact (hSh hi).2.2.1
    · rw [hNo (by omega)]; exact hst2
  have hcd3 : M3.code = M2.code := by
    by_cases hi : idx < (E.pre k).length
    · exact (hSh hi).2.2.2
    · rw [hNo (by omega)]
  have et : ∀ o, o < 40 → (BitVec.ofNat 64 (ptr' + 40 * idx) + BitVec.ofNat 64 o).toNat = ptr' + 40 * idx + o :=
    fun o ho => by rw [toNat_add_ofNat (by rw [ht]; omega), ht]
  have hpre : E.pre (k + 1) = (E.pre k).insertIdx idx (E.g.terms[k].1, E.w * E.g.terms[k].2) := by
    subst hidx
    rw [En.pre, pre_succ hk, step, addTermRust_ins hnot]
  have hlen1 : (E.pre (k + 1)).length = (E.pre k).length + 1 := by
    rw [hpre, List.length_insertIdx_of_le_length hil]
  have hcap' : cap' = capTo E.cap0 ((E.pre k).length + 1) := cap_step hcd (by
    rcases hcase with ⟨hne, -, -, -, hc', -⟩ | ⟨heq, hc', -⟩
    · exact .inl ⟨hne, hc'⟩
    · exact .inr ⟨heq, hc'⟩)
  have hpe : ((ebs.insertIdx idx eb).flatten).Perm (eb ++ ebs.flatten) := by
    simpa using (List.perm_insertIdx eb ebs (by rw [harr.1]; omega)).flatten
  have hhdr : ∀ a : Word, E.self.toNat ≤ a.toNat → a.toNat < E.self.toNat + 24 →
      ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∧
        ∀ g ∈ g'.list.holes, ¬ g.Mem a.toNat := fun a h1 h2 => by
    rcases hh with ⟨-, ⟨h3, -⟩ | ⟨c, hc, hco, h3, h4⟩⟩
    · refine ⟨by omega, fun g0 hg0 hm => ?_⟩
      have hk0 := hA2.1.2.2.1.hole g0 hg0
      have := hA2.1.1; have := hA2.1.2.1
      simp only [Hole.Mem, Hole.stop, minSize] at hk0 hm
      omega
    · have hcl' : c ∈ lv := hp.mem_iff.2 (List.mem_append_right _ (List.mem_diff_of_mem hc hco))
      have hcb : c ∉ buf := fun h => by
        rcases hbs c (List.mem_append_left _ h) with h' | h'
        · exact h' hc
        · exact hco h'
      have h5 := (hkeepL c hcl' hcb).1
      obtain ⟨-, h6, -⟩ := hblk hA2 c h5
      simp only [Hole.stop, GenF.Layouts.Form.byteSize] at h4
      exact ⟨by omega, Rv64mc.ProofF.Layout.live_not_hole hA2.1 h5 (by simp only [Hole.Mem, Hole.stop]; omega)⟩
  refine ⟨?_, ?x8⟩
  case x8 =>
    have h8 : (E.self + 8#64).toNat = E.self.toNat + 8 := toNat_add_ofNat (by omega)
    rw [hM2 _ (by rcases hhs with h | h <;> omega) (by omega) (by omega), hm8]
  refine core_of hC (fun o ho => ?_) ?_ ?_ (fun a ha => ?_) ⟨g', lv', ⟨ptr', alignSize (40 * cap')⟩ ::
    (ebs.insertIdx idx eb).flatten, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the frame's slots
    have h1 := ts o (by omega)
    rw [hM2 _ (by omega) (by omega) (by rcases hhs with h | h <;> omega)]
    exact hfar [] _ (by omega) (by omega) (by rcases hhs with h | h <;> omega) (.inl (by omega)) (by omega)
      (by simp)
  · -- the static data
    unfold insMem
    refine EnvH.static_setMem (EnvH.static_setMem (EnvH.static_setMem (EnvH.static_setMem (EnvH.static_setMem
      (EnvH.static_setMem hst3
      (.inl (by rw [ht]; omega))) (.inl (by rw [et 8 (by omega)]; omega))) (.inl (by rw [et 16 (by omega)]; omega)))
      (.inl (by rw [et 24 (by omega)]; omega))) (.inl (by rw [et 32 (by omega)]; omega))) ?_
    rw [hs16]; rcases hhs with h | h
    · exact .inr (by omega)
    · exact .inl (by omega)
  · simp only [insMem, MachineState.code_setMem]
    rw [hcd3, hcd2, hcd1, scd, hcd0]
  · -- the contract's frame
    have n1 : ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (E.regs .x2).toNat) := fun h => ha (.inl h)
    have n2 : ¬ (E.self.toNat ≤ a.toNat ∧ a.toNat < E.self.toNat + 24) := fun h => ha (.inr (.inl h))
    have n3 : ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) := fun h =>
      ha (.inr (.inr (.inl h)))
    rw [← hfw0 a ha]
    by_cases hin : env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top
    · obtain ⟨c, hc, hco, hm⟩ : ∃ c ∈ E.lv, c ∉ E.own ∧ c.Mem a.toNat := by
        by_contra hc; exact ha (.inr (.inr (.inr ⟨hin.1, hin.2, hc⟩)))
      have hcl' : c ∈ lv := hp.mem_iff.2 (List.mem_append_right _ (List.mem_diff_of_mem hc hco))
      have hcb : c ∉ buf := fun h => by
        rcases hbs c (List.mem_append_left _ h) with h' | h'
        · exact h' hc
        · exact hco h'
      obtain ⟨h3, h4⟩ := hkeepL c hcl' hcb
      have := live_disj hA2 h3 hnb h4
      simp only [Disj, Hole.stop, Hole.Mem] at this hm
      rw [hM2 _ (by omega) (by omega) (by omega)]
      exact hfar [c] _ (by omega) (by omega) n2 (.inr ⟨c, by simp, hcb, hm⟩) n3 (by simpa using hcl')
    · rw [hM2 _ (by omega) (by omega) (by omega)]
      exact hfar [] _ (by omega) (by omega) n2 (.inl hin) n3 (by simp)
  · -- the allocator
    refine allocAt_keep' hA2 (W := fun a => (ptr' ≤ a.toNat ∧ a.toNat < ptr' + alignSize (40 * cap')) ∨
      (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < E.sp.toNat) ∨ a.toNat = E.self.toNat + 16)
      (fun a ha => hM2 a (fun h => ha (.inr (.inl h))) (fun h => ha (.inl h)) (fun h => ha (.inr (.inr h))))
      fun a ha => ?_
    rcases ha with h | h | h
    · exact ⟨by omega, Rv64mc.ProofF.Layout.live_not_hole hA2.1 hnb (by simp only [Hole.Mem, Hole.stop]; omega)⟩
    · refine ⟨by omega, fun g0 hg0 hm => ?_⟩
      have hk0 := hA2.1.2.2.1.hole g0 hg0
      have := hA2.1.1; have := hA2.1.2.1
      simp only [Hole.Mem, Hole.stop, minSize] at hk0 hm
      omega
    · exact hhdr a (by omega) (by omega)
  · -- the top's bound
    rw [monoCost_take_succ _ hk, hlen1]
    have hb0 := Canon.bottom_le_hi hA.1.2.2.1 (by rw [hA.1.1, hA.1.2.1]; omega)
    rw [hA.1.1] at hb0
    rcases hcase with ⟨hne, rfl, -, -, -, -⟩ | ⟨heq, hc', -, -, hpost, -, -⟩
    · exact hi_step hhi hhi1 (.inl ⟨by rw [hcd]; exact hne, rfl⟩)
    · refine hi_step hhi (le_refl _) (.inr ⟨by rw [hcd]; exact heq, ?_⟩)
      rw [hcd, ← hc']
      by_cases hr : gh.list.hi + bufCost 8 E.g.terms[k].1.length + alignSize (40 * cap') ≤ env.alloc.top
      · exact PostRel.hi_le hA1.1 hhi1 hA2.1 hpost hr (by omega)
      · have := Canon.hi_le_top hA2.1.2.2.1
        rw [hA2.1.2.1] at this
        omega
  · -- the live set
    refine (ins_perm (F := ebs.flatten) (X := E.lv.diff E.own) (eb := eb) hp ?_).trans
      (List.Perm.cons _ (by simpa only [List.append_assoc, List.append_eq] using List.Perm.append_right _ hpe.symm))
    rcases hcase with ⟨hne, -, hl, hp', hc', -⟩ | ⟨-, -, -, hl, -, hfr, -⟩
    · refine .inl ⟨?_, hl⟩
      rw [← hold]; simp [oldBlocks, show cap ≠ 0 by omega, hp', hc']
    · by_cases hc0 : cap = 0
      · exact .inr (.inl ⟨by rw [← hold]; simp [oldBlocks, hc0], by rw [hl]; simp [growLive, hc0]⟩)
      · refine .inr (.inr ⟨⟨P.toNat, alignSize (40 * cap)⟩, by rw [← hold]; simp [oldBlocks, hc0], fun h => hfr ?_,
          fun h => heb _ h (hbl _ (List.mem_append_left _ (by rw [← hold]; simp [oldBlocks, hc0]))),
          by rw [hl]; simp [growLive, hc0]⟩)
        rw [← h]; exact hold1 _ (by simp [oldBlocks, hc0])
  · -- the blocks owned
    intro b hb
    have hfresh : ∀ c, c ∉ lv → c ∉ E.lv ∨ c ∈ E.own := fun c hc => by
      by_cases ho : c ∈ E.own
      · exact .inr ho
      · exact .inl fun hl => hc (hp.mem_iff.2 (List.mem_append_right _ (List.mem_diff_of_mem hl ho)))
    rcases List.mem_cons.1 hb with rfl | hb
    · rcases hcase with ⟨hne, -, -, hp', hc', -⟩ | ⟨-, -, -, -, -, hfr, -⟩
      · exact hbs _ (List.mem_append_left _ (by rw [← hold]; simp [oldBlocks, show cap ≠ 0 by omega, hp', hc']))
      · exact hfresh _ fun h => hfr (List.mem_append_right _ h)
    · rcases List.mem_append.1 (hpe.mem_iff.1 hb) with hb | hb
      · exact hfresh _ (heb _ hb)
      · exact hbs _ (List.mem_append_right _ hb)
  · -- `self`, the Model's `pre (k + 1)`
    have hadd : ∀ x y : Nat, BitVec.ofNat 64 x + BitVec.ofNat 64 y = BitVec.ofNat 64 (x + y) := fun x y => by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    have hP64 := P.isLt
    -- the old terms' words, at the new buffer in the grow's memory
    have hfarC : ∀ a : Word, ∀ c ∈ lv, c.Mem a.toNat → M1.getMem a = M.getMem a := fun a c hc hm => by
      obtain ⟨-, hct, -⟩ := hblk hA c hc
      simp only [Hole.Mem, Hole.stop] at hm hct
      rw [hfC a fun hw => ?_, sk a (Tactic.ne_of_toNat (by rw [ts _ (by omega)]; omega)) (by omega)]
      rcases hw with (⟨w1, w2⟩ | hw | ⟨w1, w2⟩ | ⟨w1, w2, w3⟩) | ⟨w1, w2, -⟩
      · omega
      · exact hw
      · omega
      · exact w3 ⟨c, hc, by simp, hm.1, hm.2⟩
      · omega
    have hmove : ∀ x, x % 8 = 0 → x + 8 ≤ 40 * (E.pre k).length →
        M2.getMem (BitVec.ofNat 64 (ptr' + x)) = M.getMem (BitVec.ofNat 64 (P.toNat + x)) := fun x hx8 hx => by
      have hc0 : cap ≠ 0 := by omega
      have hbb : (⟨P.toNat, alignSize (40 * cap)⟩ : Hole) ∈ lv :=
        hbl _ (List.mem_append_left _ (by rw [← hold]; simp [oldBlocks, hc0]))
      obtain ⟨hb1, hb2, hb3⟩ := hblk hA _ hbb
      have hal0 := Rv64mc.ProofF.Layout.le_alignSize' (40 * cap)
      simp only at hb2 hb3
      have hx' : (BitVec.ofNat 64 (P.toNat + x)).toNat = P.toNat + x := by rw [BitVec.toNat_ofNat]; omega
      rw [← hfarC _ _ hbb (by simp only [Hole.Mem, Hole.stop]; omega)]
      rcases hcase with ⟨-, -, -, rfl, -, hk2⟩ | ⟨heq, -, -, -, -, -, Mc, hMc, hcp⟩
      · exact hk2 _ (by rw [hx']; omega)
      · rw [word_of_bytes_nat hp8 hb3 (by omega) (by omega) hx8 (by omega) hcp]
        exact hMc _ (by rw [hx']; omega)
    have hflat : ∀ y : Word, InBlocks ebs.flatten y → M2.getMem y = M.getMem y ∧
        ¬ (ptr' ≤ y.toNat ∧ y.toNat < ptr' + alignSize (40 * cap')) ∧ y.toNat ≠ E.self.toNat + 16 ∧
        ¬ (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < E.sp.toNat) := by
      rintro y ⟨c, hc, hm⟩
      have hcl' : c ∈ lv := hbl c (List.mem_append_right _ hc)
      obtain ⟨-, hct, -⟩ := hblk hA c hcl'
      have hcb : c ∉ buf := fun h => by
        have := (List.pairwise_append.1 (bs_pairwise hA hp)).2.2 c h c hc
        simp only [Disj, Hole.Mem, Hole.stop] at this hm; omega
      obtain ⟨h3, h4⟩ := hkeepL c hcl' hcb
      have hd := live_disj hA2 h3 hnb h4
      have hd2 := hhb c (List.mem_append_right _ hc)
      simp only [Disj, Hole.Mem, Hole.stop] at hd hd2 hm hct
      exact ⟨hfar [c] y (by omega) (by omega) (by omega) (.inr ⟨c, by simp, hcb, hm⟩) (by omega)
        (by simpa using hcl'), by omega, by omega, by omega⟩
    unfold FormAtH
    rw [show ∀ x : Word, x + BitVec.ofNat 64 GenF.Layouts.Form.terms = x from fun x => BitVec.add_zero x]
    refine VecAtH.of_arr (cap := cap') (ptr := BitVec.ofNat 64 ptr') (buf := [⟨ptr', alignSize (40 * cap')⟩])
      ?_ ?_ ?_ ?_ (by omega) ?_ ?_ ?_
    · rw [show BitVec.ofNat 64 GenF.Layouts.Vec.cap = 0#64 from rfl, BitVec.add_zero,
        hM2 _ (by rcases hhs with h | h <;> omega) (by omega) (by omega), hm0]
    · have h8 : (E.self + 8#64).toNat = E.self.toNat + 8 := toNat_add_ofNat (by omega)
      rw [show BitVec.ofNat 64 GenF.Layouts.Vec.ptr = 8#64 from rfl,
        hM2 _ (by rcases hhs with h | h <;> omega) (by omega) (by omega), hm8]
    · rw [show BitVec.ofNat 64 GenF.Layouts.Vec.len = 16#64 from rfl]
      simp only [insMem, MachineState.getMem_setMem_eq, hlen1]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · show (E.pre (k + 1)).length ≤ cap'
      omega
    · show (BitVec.ofNat 64 ptr').toNat + 40 * cap' < 2 ^ 64
      rw [BitVec.toNat_ofNat]; omega
    · exact .inr ⟨by show 0 < 40 * cap'; omega, _, rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], rfl⟩
    rw [hpre]
    refine arr_insert ⟨harr.1, fun j hj hj' => termAtH_move (harr.2 j hj hj') (fun o ho => ?_)
      fun y hy => (hflat y (Rv64mc.ProofF.Layout.inBlocks_flatten hj' hy)).1⟩ hil (fun j o hj ho => ?_)
      (fun j o hj hjl ho => ?_) (fun y hy => ?_) ?_
    · rw [hadd ptr', hadd (ptr' + 40 * j), Nat.add_assoc, show P + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 (8 * o) =
        BitVec.ofNat 64 (P.toNat + (40 * j + 8 * o)) from BitVec.eq_of_toNat_eq (by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
      exact hmove _ (by omega) (by omega)
    · rw [hadd ptr']
      have hA' : (BitVec.ofNat 64 (ptr' + (40 * j + 8 * o))).toNat = ptr' + 40 * j + 8 * o := by
        rw [BitVec.toNat_ofNat]; omega
      rw [insMem_ne (by omega) (by rw [hA', ht]; omega) (Tactic.ne_of_toNat (by rw [hA', hs16]; omega))]
      by_cases hi : idx < (E.pre k).length
      · exact (hSh hi).2.1 _ (by rw [hA']; omega) (.inl (by rw [hA']; omega))
      · rw [hNo (by omega)]
    · rw [hadd ptr', hadd ptr']
      have hA' : (BitVec.ofNat 64 (ptr' + (40 * (j + 1) + 8 * o))).toNat = ptr' + 40 * (j + 1) + 8 * o := by
        rw [BitVec.toNat_ofNat]; omega
      rw [insMem_ne (by omega) (by rw [hA', ht]; omega) (Tactic.ne_of_toNat (by rw [hA', hs16]; omega)),
        ← Nat.add_assoc, ← Nat.add_assoc]
      exact (hSh (by omega)).1 j o hj hjl ho
    · obtain ⟨-, h1, h2, h3⟩ := hflat y hy
      exact hM2 y h3 h1 h2
    · -- the new term
      rw [hadd ptr']
      have h0 : BitVec.ofNat 64 (ptr' + 40 * idx) ≠ E.self + 16#64 := Tactic.ne_of_toNat (by rw [ht, hs16]; omega)
      have hn16 : ∀ o, o < 40 → BitVec.ofNat 64 (ptr' + 40 * idx) + BitVec.ofNat 64 o ≠ E.self + 16#64 :=
        fun o ho => Tactic.ne_of_toNat (by rw [et o ho, hs16]; omega)
      have hz : ∀ o, 0 < o → o < 40 → BitVec.ofNat 64 (ptr' + 40 * idx) ≠
          BitVec.ofNat 64 (ptr' + 40 * idx) + BitVec.ofNat 64 o := fun o h1 h2 =>
        Tactic.ne_of_toNat (by rw [ht, et o h2]; omega)
      have hno : ∀ o o', o < 40 → o' < 40 → o ≠ o' → BitVec.ofNat 64 (ptr' + 40 * idx) + BitVec.ofNat 64 o ≠
          BitVec.ofNat 64 (ptr' + 40 * idx) + BitVec.ofNat 64 o' := fun o o' h1 h2 h3 =>
        Tactic.ne_of_toNat (by rw [et o h1, et o' h2]; omega)
      have hc0 : (insMem M3 (BitVec.ofNat 64 (ptr' + 40 * idx)) E.self (BitVec.ofNat 64 E.g.terms[k].1.length)
          (M3.getMem (E.sp + 40#64)) e (BitVec.ofNat 64 (E.pre k).length + 1#64)).getMem
          (BitVec.ofNat 64 (ptr' + 40 * idx)) = BitVec.ofNat 64 E.g.terms[k].1.length := by
        simp only [insMem, MachineState.getMem_setMem_ne h0,
          MachineState.getMem_setMem_ne (hz 32 (by omega) (by omega)),
          MachineState.getMem_setMem_ne (hz 24 (by omega) (by omega)),
          MachineState.getMem_setMem_ne (hz 16 (by omega) (by omega)),
          MachineState.getMem_setMem_ne (hz 8 (by omega) (by omega)), MachineState.getMem_setMem_eq]
      have hc16 : (insMem M3 (BitVec.ofNat 64 (ptr' + 40 * idx)) E.self (BitVec.ofNat 64 E.g.terms[k].1.length)
          (M3.getMem (E.sp + 40#64)) e (BitVec.ofNat 64 (E.pre k).length + 1#64)).getMem
          (BitVec.ofNat 64 (ptr' + 40 * idx) + 16#64) = BitVec.ofNat 64 E.g.terms[k].1.length := by
        simp only [insMem, MachineState.getMem_setMem_ne (hn16 16 (by omega)),
          MachineState.getMem_setMem_ne (hno 16 32 (by omega) (by omega) (by omega)),
          MachineState.getMem_setMem_ne (hno 16 24 (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq]
      generalize hM' : insMem M3 (BitVec.ofNat 64 (ptr' + 40 * idx)) E.self (BitVec.ofNat 64 E.g.terms[k].1.length)
          (M3.getMem (E.sp + 40#64)) e (BitVec.ofNat 64 (E.pre k).length + 1#64) = M'' at hc0 hc16 ⊢
      simp only [TermAtH, EAtH, GenF.Layouts.VecUsizeE.f0, GenF.Layouts.VecUsizeE.f1, GenF.Layouts.E.c0,
        GenF.Layouts.E.c1, addN, BitVec.add_zero]
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · rw [← hM', insMem, MachineState.getMem_setMem_ne (hn16 24 (by omega)),
          MachineState.getMem_setMem_ne (hno 24 32 (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq, he]
      · rw [← hM', insMem, MachineState.getMem_setMem_ne (hn16 32 (by omega)), MachineState.getMem_setMem_eq, he]
      rcases hcb with ⟨hb0, -, rfl⟩ | ⟨hb0, rfl, hqb, hqt, hu⟩
      · rw [hb0] at hc0 hc16 ⊢
        unfold UsizeVecAtH PVecAtH
        refine VecAtH.nil ?_ ?_
        · rw [show BitVec.ofNat 64 GenF.Layouts.Vec.cap = 0#64 from rfl, BitVec.add_zero, hc0]; rfl
        · rw [show BitVec.ofNat 64 GenF.Layouts.Vec.len = 16#64 from rfl, hc16]; rfl
      · have hn : E.g.terms[k].1.length ≠ 0 := fun h => hb0 (List.eq_nil_of_length_eq_zero h)
        obtain ⟨-, -, hq2, hqw⟩ := hu
        have hqn : (BitVec.ofNat 64 q).toNat = q := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hal8 := Rv64mc.ProofF.Layout.le_alignSize' (8 * E.g.terms[k].1.length)
        have hcbL : (⟨q, alignSize (8 * E.g.terms[k].1.length)⟩ : Hole) ∈
            [⟨q, alignSize (8 * E.g.terms[k].1.length)⟩] ++ lv := by simp
        have hcbO : (⟨q, alignSize (8 * E.g.terms[k].1.length)⟩ : Hole) ∉ oldBlocks cap P.toNat 40 := fun h =>
          heb _ (List.mem_singleton_self _) (hbl _ (List.mem_append_left _ (by rw [← hold]; exact h)))
        obtain ⟨hk1, hk2⟩ := mid_keep hlc hMid hcbL hcbO
        have hd := live_disj hA2 hk1 hnb hk2
        simp only [Disj, Hole.stop] at hd
        have hdh : (E.regs .x2).toNat ≤ E.self.toNat ∨ E.self.toNat + 24 ≤ q ∨
            q + alignSize (8 * E.g.terms[k].1.length) ≤ E.self.toNat := by
          rcases hh with ⟨-, ⟨h1, -⟩ | ⟨c, hc, hco, h1, h2⟩⟩
          · exact .inl h1
          · have hcl' : c ∈ lv := hp.mem_iff.2 (List.mem_append_right _ (List.mem_diff_of_mem hc hco))
            have hne : c ≠ ⟨q, alignSize (8 * E.g.terms[k].1.length)⟩ := fun h =>
              heb _ (List.mem_singleton_self _) (h ▸ hcl')
            have := live_disj hA1 (List.mem_append_right _ hcl') hcbL hne
            simp only [Disj, Hole.stop, GenF.Layouts.Form.byteSize] at this h2
            omega
        have hcl : ∀ y : Word, q ≤ y.toNat → y.toNat < q + 8 * E.g.terms[k].1.length →
            M''.getMem y = M1.getMem y := fun y h1 h2 => by
          rw [← hM', hM2 y (by omega) (by omega) (by omega)]
          refine hmW y fun hw => ?_
          rcases hw with ⟨w1, w2⟩ | (hw | hw) | ⟨w1, w2⟩ | ⟨w1, w2, w3⟩
          · omega
          · subst hw; omega
          · subst hw; rw [toNat_add_ofNat (by omega)] at h1 h2; omega
          · omega
          · exact w3 ⟨_, hcbL, hcbO, by simp only [Hole.Mem, Hole.stop]; omega⟩
        have := usizeVecAtH_of (M := M'') (a := BitVec.ofNat 64 (ptr' + 40 * idx)) (q := BitVec.ofNat 64 q) hn
          (by rw [hqn]; omega) hc0 ?_ hc16 fun j hj => ?_
        · rwa [hqn] at this
        · rw [← hM', insMem, MachineState.getMem_setMem_ne (hn16 8 (by omega)),
            MachineState.getMem_setMem_ne (hno 8 32 (by omega) (by omega) (by omega)),
            MachineState.getMem_setMem_ne (hno 8 24 (by omega) (by omega) (by omega)),
            MachineState.getMem_setMem_ne (hno 8 16 (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq,
            hsh _ (.inr (by rw [ts 40 (by omega)]; omega))
              (by simp only [Hole.Mem, Hole.stop]; rw [ts 40 (by omega)]; omega),
            hmW _ (notMidW (top := E.regs .x2) (by rcases hhs with h | h <;> omega) (by omega) (by omega)
              (by rw [ts 40 (by omega)]; omega) (by rw [ts 40 (by omega)]; omega))]
          exact hq28
        · obtain ⟨h1, h2⟩ := hqw j hj
          refine ⟨h1, ?_⟩
          rw [hadd q, hcl _ (by rw [BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_ofNat]; omega)]
          exact h2
  · rw [hM2 _ (by rcases hhs with h | h <;> omega) (by omega) (by omega), hm0, hcap', hlen1]
  · rw [hlen1, ← hcap']; omega

end Rv64mc.ProofF.Layout.AddScaled
