/-
  Rv64mcFaithful.ProofF.Layout.AddScaled.Step

  **One term of `other`, in memory**: the loop's `Core` after `k` terms, through the update path's or the insert
  path's memory relations, to `Core` after `k + 1`.

  ## Main definitions

  * `HdrE`: `self`'s header where `AddScaledPre` puts it

  ## Main results

  * `hdr_bs`: `self`'s header apart from every block of `bs`
  * `upd_core`: the update path (`SMem`, then `UMem` at the term of the partition point)
-/

import Rv64mcFaithful.ProofF.Layout.AddScaled.Inv
import Rv64mcFaithful.ProofF.Layout.FormLemmas

namespace Rv64mc.ProofF.Layout.AddScaled

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open LeanVM.Protocol.Verifier

/-- **`self`'s header at entry**, where `AddScaledPre` puts it. -/
abbrev HdrE (E : En) : Prop := HdrH E.lv E.own (E.regs .x2) E.self.toNat GenF.Layouts.Form.byteSize

variable {env : EnvH} {E : En}

/-- **`self`'s header is apart from every block of `bs`**: on the stack it lies above the heap; in a block in use
that the call does not own, that block is not in `bs`. -/
theorem hdr_bs (hh : HdrE E) {gh : LHeap} {lv bs : List Hole} {M : MachineState}
    (hA : AllocAt env.alloc M gh lv) (hp : lv.Perm (bs ++ E.lv.diff E.own)) (hbs : ∀ b ∈ bs, b ∉ E.lv ∨ b ∈ E.own)
    (hx2 : env.stackLimit.toNat ≤ (E.regs .x2).toNat) :
    ∀ b ∈ bs, b.stop ≤ E.self.toNat ∨ E.self.toNat + 24 ≤ b.addr := by
  intro b hb
  have hbl : b ∈ lv := hp.mem_iff.2 (List.mem_append_left _ hb)
  have hk := hA.1.2.2.1.block b hbl
  rw [hA.1.1, hA.1.2.1] at hk
  have hly := env.layout
  simp only [Hole.stop] at hk ⊢
  rcases hh with ⟨-, ⟨h1, -⟩ | ⟨c, hc, hco, h1, h2⟩⟩
  · left; omega
  · have hcl : c ∈ lv := hp.mem_iff.2 (List.mem_append_right _ (List.mem_diff_of_mem hc hco))
    have hne : b ≠ c := by
      rintro rfl
      rcases hbs b hb with h | h
      · exact h hc
      · exact hco h
    have := live_disj hA hbl hcl hne
    simp only [Disj, Hole.stop, GenF.Layouts.Form.byteSize] at this h2
    omega

/-- **The saved registers kept** where the frame's words from `sp + 0x58` are. -/
theorem SavedA.keep {sp : Word} {regs : Reg → Word} {M M' : MachineState} (h : SavedA sp regs M)
    (hk : ∀ o, 0x58 ≤ o → o < 0xc0 → M'.getMem (sp + BitVec.ofNat 64 o) = M.getMem (sp + BitVec.ofNat 64 o)) :
    SavedA sp regs M' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact ⟨(hk 0xb8 (by omega) (by omega)).trans h1, (hk 0xb0 (by omega) (by omega)).trans h2,
    (hk 0xa8 (by omega) (by omega)).trans h3, (hk 0xa0 (by omega) (by omega)).trans h4,
    (hk 0x98 (by omega) (by omega)).trans h5, (hk 0x90 (by omega) (by omega)).trans h6,
    (hk 0x88 (by omega) (by omega)).trans h7, (hk 0x80 (by omega) (by omega)).trans h8,
    (hk 0x78 (by omega) (by omega)).trans h9, (hk 0x70 (by omega) (by omega)).trans h10,
    (hk 0x68 (by omega) (by omega)).trans h11, (hk 0x60 (by omega) (by omega)).trans h12,
    (hk 0x58 (by omega) (by omega)).trans h13⟩

/-- **`Core` from its parts**: the frame's slots below `sp + 0x28` and from `sp + 0x58` kept, the static data, the
code, the contract's frame and the heap. -/
theorem core_of {k k' : Nat} {M M' : MachineState} (hC : Core env E k M)
    (hsl : ∀ o, o < 0x28 ∨ (0x58 ≤ o ∧ o < 0xc0) →
      M'.getMem (E.sp + BitVec.ofNat 64 o) = M.getMem (E.sp + BitVec.ofNat 64 o))
    (hst : env.Static M') (hcd : M'.code = E.m.code) (hfw : FrameW (E.W env) E.m M') (hH : HeapK env E k' M') :
    Core env E k' M' := by
  obtain ⟨s0, s8, s16, s24, s32, hsv, -, -, -, -⟩ := hC
  have h0 := hsl 0 (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  exact ⟨h0.trans s0, (hsl 8 (by omega)).trans s8, (hsl 16 (by omega)).trans s16, (hsl 24 (by omega)).trans s24,
    (hsl 32 (by omega)).trans s32, hsv.keep fun o h1 h2 => hsl o (.inr ⟨h1, h2⟩), hst, hcd, hfw, hH⟩

/-- **The update path keeps the loop's memory invariant**: after the search (`SMem`) and the update (`UMem`) of the
term at the partition point, whose monomial is `other`'s `k`-th, `self` is the Model's `pre (k + 1)`, its terms'
buffer's pointer kept. -/
theorem upd_core (hae : env.alloc = AllocEnv.image) (hh : HdrE E)
    (hx2 : env.stackLimit.toNat + 0xc0 ≤ (E.regs .x2).toNat) {k : Nat} (hk : k < E.g.terms.length)
    {M M1 M2 : MachineState} (hC : Core env E k M) {idx len : Nat} {n : Word × Word}
    (hS : SMem env E.sp len M M1)
    (hU : UMem env E.sp (BitVec.ofNat 64 ((M.getMem (E.self + 8#64)).toNat + 40 * idx)) n M1 M2)
    (hlt : idx < (E.pre k).length)
    (hidx : idx = Model.partitionPointRust (E.pre k) (fun t => decide (t.1 < E.g.terms[k].1)))
    (heq : ((E.pre k)[idx]).1 = E.g.terms[k].1)
    (hn : n = Model.limbs ((E.pre k)[idx].2 + E.w * E.g.terms[k].2)) :
    Core env E (k + 1) M2 ∧ M2.getMem (E.self + 8#64) = M.getMem (E.self + 8#64) := by
  have hC' := hC
  obtain ⟨-, -, -, -, -, -, hst0, hcd0, hfw, gh, lv, bs, hA, hhi, hp, hbs, hF, hcap, hcl⟩ := hC'
  obtain ⟨-, sk, -, scd⟩ := hS
  obtain ⟨u24, u32, uk, ust, ucd⟩ := hU
  have hly := env.layout
  obtain ⟨-, -, -, -, -, -, -, -, -, -, Ib, It⟩ := imgFacts hae
  obtain ⟨Ih, -⟩ := imgFacts hae
  have hsp : E.sp.toNat = (E.regs .x2).toNat - 192 := toNat_neg rfl (by omega)
  generalize hP : M.getMem (E.self + 8#64) = P at u24 u32 uk
  -- the terms' buffer
  have hF0 := hF
  unfold FormAtH at hF0
  rw [show ∀ x : Word, x + BitVec.ofNat 64 GenF.Layouts.Form.terms = x from fun x => BitVec.add_zero x] at hF0
  obtain ⟨cap, buf, ebs, -, hl, hle, -, hov, hbuf, -, rfl⟩ := VecAtH.arr hF0
  have e8 : BitVec.ofNat 64 GenF.Layouts.Vec.ptr = 8#64 := rfl
  rw [e8, hP] at hov hbuf
  simp only [GenF.Layouts.VecUsizeE.byteSize] at hbuf hov hle
  obtain ⟨bb, rfl, hba, hbs'⟩ :
      ∃ bb : Hole, buf = [bb] ∧ bb.addr = P.toNat ∧ bb.size = alignSize (40 * cap) := by
    rcases hbuf with ⟨h0, -⟩ | ⟨-, hb⟩
    · omega
    · exact hb
  have hal := Rv64mc.ProofF.Layout.le_alignSize' (40 * cap)
  have hbbs : bb ∈ bb :: ebs.flatten := List.mem_cons_self ..
  have hbbl : bb ∈ lv := hp.mem_iff.2 (List.mem_append_left _ hbbs)
  have hbk := hA.1.2.2.1.block bb hbbl
  rw [hA.1.1, hA.1.2.1] at hbk
  simp only [Hole.stop] at hbk
  have t24 : (BitVec.ofNat 64 (P.toNat + 40 * idx) + 24#64).toNat = P.toNat + 40 * idx + 24 := by
    rw [toNat_add_ofNat (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
  have t32 : (BitVec.ofNat 64 (P.toNat + 40 * idx) + 32#64).toNat = P.toNat + 40 * idx + 32 := by
    rw [toNat_add_ofNat (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
  have ts : ∀ o, o < 0xc0 → (E.sp + BitVec.ofNat 64 o).toNat = E.sp.toNat + o := fun o ho =>
    toNat_add_ofNat (by omega)
  -- what the two paths change
  have hkeep : ∀ a : Word, a.toNat ≠ E.sp.toNat + 0x38 → a.toNat ≠ P.toNat + 40 * idx + 24 →
      a.toNat ≠ P.toNat + 40 * idx + 32 → ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < E.sp.toNat) →
      M2.getMem a = M.getMem a := fun a h1 h2 h3 h4 => by
    rw [uk a (Tactic.ne_of_toNat (by rw [t24]; exact h2)) (Tactic.ne_of_toNat (by rw [t32]; exact h3)) h4,
      sk a (Tactic.ne_of_toNat (by rw [ts _ (by omega)]; exact h1)) h4]
  have hstk : ∀ a : Word, E.sp.toNat ≤ a.toNat → a.toNat ≠ E.sp.toNat + 0x38 → M2.getMem a = M.getMem a :=
    fun a h1 h2 => hkeep a h2 (by omega) (by omega) (by omega)
  have hW24 : ∀ o, 24 ≤ o → o < 40 → E.W env (BitVec.ofNat 64 (P.toNat + 40 * idx + o)) := fun o h1 h2 =>
    E.W_of_mem hA hp hbs hbbs (by simp only [Hole.Mem, Hole.stop, BitVec.toNat_ofNat]; omega)
  have hpre : E.pre (k + 1) = (E.pre k).set idx ((E.pre k)[idx].1, (E.pre k)[idx].2 + E.w * E.g.terms[k].2) := by
    subst hidx
    rw [En.pre, pre_succ hk, step, addTermRust_upd heq, heq]
  have hhb := hdr_bs hh hA hp hbs (by omega)
  have hs64 : E.self.toNat + 24 < 2 ^ 64 := by
    rcases hh with ⟨-, ⟨-, h2⟩ | ⟨c, hc, hco, -, h2⟩⟩
    · simp only [GenF.Layouts.Form.byteSize] at h2; omega
    · have hcl : c ∈ lv := hp.mem_iff.2 (List.mem_append_right _ (List.mem_diff_of_mem hc hco))
      have hk1 := hA.1.2.2.1.block c hcl
      rw [hA.1.1, hA.1.2.1] at hk1
      simp only [Hole.stop, GenF.Layouts.Form.byteSize] at hk1 h2
      have := env.stackLimit.isLt
      omega
  have hhd : ∀ y : Word, E.self.toNat ≤ y.toNat → y.toNat < E.self.toNat + 24 → M2.getMem y = M.getMem y := by
    intro y hy1 hy2
    have hb1 := hhb bb hbbs
    simp only [Hole.stop] at hb1
    refine hkeep y ?_ (by omega) (by omega) ?_ <;>
    rcases hh with ⟨-, ⟨h1, -⟩ | ⟨c, hc, hco, h1, h2⟩⟩
    all_goals first
      | omega
      | (have hcl : c ∈ lv := hp.mem_iff.2 (List.mem_append_right _ (List.mem_diff_of_mem hc hco))
         have hk1 := hA.1.2.2.1.block c hcl
         rw [hA.1.1, hA.1.2.1] at hk1
         simp only [Hole.stop, GenF.Layouts.Form.byteSize] at hk1 h2
         omega)
  have e8 : (E.self + 8#64).toNat = E.self.toNat + 8 := toNat_add_ofNat (by omega)
  refine ⟨?_, (hhd (E.self + 8#64) (by omega) (by omega)).trans hP⟩
  refine core_of hC (fun o ho => hstk _ (by rw [ts _ (by omega)]; omega) (by rw [ts _ (by omega)]; omega))
    ust (ucd.trans (scd.trans hcd0)) (fun a ha => ?_) ⟨gh, lv, bb :: ebs.flatten, ?_, ?_, hp, hbs, ?_, ?_, ?_⟩
  · -- the contract's frame
    have hns : ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (E.regs .x2).toNat) := fun h => ha (.inl h)
    rw [hkeep a (by omega) (fun h => ha (by have := hW24 24 (by omega) (by omega); rwa [show a =
        BitVec.ofNat 64 (P.toNat + 40 * idx + 24) from BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_ofNat, ← h]; omega)])) (fun h => ha (by have := hW24 32 (by omega) (by omega); rwa
        [show a = BitVec.ofNat 64 (P.toNat + 40 * idx + 32) from BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_ofNat, ← h]; omega)])) (by omega)]
    exact hfw a ha
  · -- the allocator
    refine allocAt_keep' hA (W := fun a => a.toNat = E.sp.toNat + 0x38 ∨ a.toNat = P.toNat + 40 * idx + 24 ∨
      a.toNat = P.toNat + 40 * idx + 32 ∨ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < E.sp.toNat))
      (fun a ha => (hkeep a (fun h => ha (.inl h)) (fun h => ha (.inr (.inl h))) (fun h => ha (.inr (.inr (.inl h))))
        fun h => ha (.inr (.inr (.inr h)))).symm ▸ rfl) fun a ha => ?_
    have hst := env.stat_le_stack
    rcases ha with h | h | h | h
    · refine ⟨by omega, fun g0 hg0 hm => ?_⟩
      have hk0 := hA.1.2.2.1.hole g0 hg0
      have := hA.1.1; have := hA.1.2.1
      simp only [Hole.Mem, Hole.stop, minSize] at hk0 hm
      omega
    · exact ⟨by omega, Rv64mc.ProofF.Layout.live_not_hole hA.1 hbbl (by simp only [Hole.Mem, Hole.stop]; omega)⟩
    · exact ⟨by omega, Rv64mc.ProofF.Layout.live_not_hole hA.1 hbbl (by simp only [Hole.Mem, Hole.stop]; omega)⟩
    · refine ⟨by omega, fun g0 hg0 hm => ?_⟩
      have hk0 := hA.1.2.2.1.hole g0 hg0
      have := hA.1.1; have := hA.1.2.1
      simp only [Hole.Mem, Hole.stop, minSize] at hk0 hm
      omega
  · -- the top's bound
    rw [monoCost_take_succ _ hk, hpre, List.length_set]
    omega
  · rw [hpre]
    refine formAtH_setCoef hF (bs_pairwise hA hp) hlt hhb hs64 (fun y h1 h2 hy => ?_) ?_ ?_
    · rcases hy with ⟨b, hb, hm⟩ | ⟨hy1, hy2⟩
      · have hbl : b ∈ lv := hp.mem_iff.2 (List.mem_append_left _ hb)
        have hk1 := hA.1.2.2.1.block b hbl
        rw [hA.1.1, hA.1.2.1] at hk1
        simp only [Hole.Mem, Hole.stop] at hk1 hm
        rw [hP] at h1 h2
        exact hkeep y (by omega) (fun h => h1 (BitVec.eq_of_toNat_eq (by
          rw [h, toNat_add_ofNat (by omega)]; omega))) (fun h => h2 (BitVec.eq_of_toNat_eq (by
          rw [h, toNat_add_ofNat (by omega)]; omega))) (by omega)
      · exact hhd y hy1 hy2
    · rw [hP, show P + BitVec.ofNat 64 (40 * idx + 24) = BitVec.ofNat 64 (P.toNat + 40 * idx) + 24#64 from
        BitVec.eq_of_toNat_eq (by rw [t24, toNat_add_ofNat (by omega)]; omega), u24, hn]
    · rw [hP, show P + BitVec.ofNat 64 (40 * idx + 32) = BitVec.ofNat 64 (P.toNat + 40 * idx) + 32#64 from
        BitVec.eq_of_toNat_eq (by rw [t32, toNat_add_ofNat (by omega)]; omega), u32, hn]
  · rw [hhd E.self (le_refl _) (by omega), hcap, hpre, List.length_set]
  · rw [hpre, List.length_set]; exact hcl

end Rv64mc.ProofF.Layout.AddScaled
