/-
  Rv64mcFaithful.ProofF.Bus.Claim

  **`verify_bus_balance::{closure#0}` meets `ClaimC`** (wave B1), over any program holding its template, on the
  image's allocator; and at the faithful image (`total_image`), from `memcpy`'s frozen `MemcpyGH` and `halt`.

  The run: ten saves, then for an empty point the claim's stores at once (the dangling pointer `8`); else the
  inlined `GlobalAlloc::alloc` (`allocate_first_fit` into `sp + 8`, `halt` on `Err`, `used` raised: `alloc_site`),
  `memcpy` of `16 n` bytes from the point into the new block, and the claim's six stores. The point lies inside a
  block in use (`SliceAt`), so it is apart from the new block and kept by the allocation; its doublewords reach the
  copy by `getMem_copy`.

  ## Main results

  * `run`: the exact contract over a fixed ghost allocator; `total`, `total_image`
-/

import Rv64mcFaithful.ProofF.Mem.Closure
import Rv64mcFaithful.ProofF.Shared.Contracts.Mem
import Rv64mcFaithful.ProofF.Bus.Claim.Defs
import Rv64mcFaithful.ProofF.Shared.Lemmas.Store
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mcFaithful.ProofF.BytecodeNew.Cut
import Rv64mc.GenF.Tmpl.Verifier.Bus.VerifyBusBalance.Closure0
import Rv64mc.TacticH.SymTH
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.Alloc.Halt
import Rv64mc.GenF.Link.Verifier.Bus
import Rv64mc.GenF.Needs

namespace Rv64mc.ProofF.Bus.Claim

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffW AffPost)
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance.Closure0 (Link tmpl)

/-- The memory at the allocation: the ten saves. -/
def mem0 (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  (((((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
    (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64)
    (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64)
    (regs .x20)).setMem (top + 18446744073709551560#64) (regs .x21)).setMem (top + 18446744073709551552#64)
    (regs .x22)).setMem (top + 18446744073709551544#64) (regs .x23)).setMem (top + 18446744073709551536#64)
    (regs .x24)

/-- **The saves write the stack's last 80 bytes below `top`.** -/
theorem mem0_frame {env : EnvH} {m : MachineState} {top ret : Word} {regs : Reg → Word}
    (h : env.stackLimit.toNat + 80 ≤ top.toNat) :
    FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) m (mem0 m top ret regs) := by
  have e : ∀ k, 8 ≤ k → k ≤ 80 → ∀ c : Word, c.toNat + k = 2 ^ 64 →
      env.stackLimit.toNat ≤ (top + c).toNat ∧ (top + c).toNat < top.toNat := fun k h1 h2 c hc => by
    rw [toNat_neg hc (by omega)]; omega
  unfold mem0
  exact (((((((((((FrameW.refl _ m).setMem (e 8 (by omega) (by omega) _ rfl)).setMem
    (e 16 (by omega) (by omega) _ rfl)).setMem (e 24 (by omega) (by omega) _ rfl)).setMem
    (e 32 (by omega) (by omega) _ rfl)).setMem (e 40 (by omega) (by omega) _ rfl)).setMem
    (e 48 (by omega) (by omega) _ rfl)).setMem (e 56 (by omega) (by omega) _ rfl)).setMem
    (e 64 (by omega) (by omega) _ rfl)).setMem (e 72 (by omega) (by omega) _ rfl)).setMem
    (e 80 (by omega) (by omega) _ rfl))

/-- `allocate_first_fit`'s arguments at the call. -/
def affR (L : Link) (top : Word) (regs : Reg → Word) : Reg → Word
  | .x10 => top + 18446744073709551512#64
  | .x11 => L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64
  | .x12 => 8#64
  | .x13 => regs .x13 <<< 4
  | _ => 0

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat}

set_option maxHeartbeats 1100000 in -- one executor run: 61 instructions, 3 calls, then the heap post
set_option rv_sym.heap true in
/-- **The run over a fixed ghost allocator `g`**: `ClaimC`'s contract with `AllocAt g live` in place of `HeapPre`.
-/
theorem run (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    {needM : Nat} (hn : 112 + needM ≤ need) (hae : env.alloc = AllocEnv.image)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hM : MemcpyGH env p L.memcpy.idx needM)
    (hH : HaltH env p L.halt.idx) (g : LHeap) (live : List Hole) (τ : Nat) (pt : List E) (v : E) :
    HoldsTH env p i need
      (fun regs m => ClaimPre pt v live [] τ regs m ∧ AllocAt env.alloc m g live ∧ g.list.hi ≤ τ)
      (fun regs m r' m' => HeapPost env.alloc live [] τ (claimP regs m) (ClaimPost pt v live [] τ regs m r' m') m')
      (HeapW env live [] ClaimOut) (fun regs m r' m' => HeapStop env.alloc τ (claimP regs m) regs m r' m') := by
  have hO := offs_of_image hae
  have hF' := hF g.list.holes
  have hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans hD
  obtain ⟨i1, -, i3, i4, -, i6, -, -, -, -, i11, i12⟩ := imgFacts hae
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have eA8 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = env.alloc.heap + 8 := by rw [hA8, i1]; rfl
  rv_autoTH hp stop [] with [hL] using [hF', hM, hH]
  all_goals obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hpre_25.winFacts
  all_goals
    have hgk : AllocAt env.alloc m g live := ⟨⟨hpre_13, hpre_14, hpre_15, hpre_16⟩, hpre_17, hpre_18,
      hpre_19, hpre_20, hpre_21, hpre_22⟩
  all_goals
    have hM0 : AllocAt env.alloc (mem0 m top ret regs) g live :=
      allocAt_keep hgk (mem0_frame (env := env) (by omega)) fun a ha => ⟨by omega, by omega⟩
  all_goals clear hpre_16 hpre_17 hpre_18 hpre_19 hpre_20 hpre_21 hpre_22
  all_goals have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := toNat_neg rfl (by omega)
  all_goals have e88 : (top + 18446744073709551528#64).toNat = top.toNat - 88 := toNat_neg rfl (by omega)
  all_goals have e96 : (top + 18446744073709551520#64).toNat = top.toNat - 96 := toNat_neg rfl (by omega)
  all_goals have e104 : (top + 18446744073709551512#64).toNat = top.toNat - 104 := toNat_neg rfl (by omega)
  all_goals have e112 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := toNat_neg rfl (by omega)
  all_goals
    have hs8 : (top + 18446744073709551520#64).toNat = (top + 18446744073709551512#64).toNat + 8 := by
      rw [e96, e104]; omega
  all_goals have hx2 : top.toNat ≤ (regs .x10).toNat := by rw [← hpre_2]; exact hpre_6
  all_goals
    have hn60 : (regs .x13).toNat < 2 ^ 27 := by
      rcases hpre_10 with h | ⟨-, b, hb, -, h2⟩
      · omega
      · have := (hpre_15.block b hb).2.2.2.2
        rw [hpre_14] at this; simp only [Hole.stop] at this; omega
  -- the empty point: the frame, then the post
  · intro a ha
    change (claimStores (mem0 m top ret regs) (regs .x10) (regs .x13) 8#64 (regs .x11) (regs .x14) (regs .x15)).getMem a = _
    rw [claimStores_keep (by omega) fun h => ha (HeapW.out h)]
    exact mem0_frame (env := env) (by omega) a fun h => ha (HeapW.stack h.1 (by rw [hpre_2]; exact h.2))
  · have h0 : (regs .x13).toNat = 0 := by rw [hc]; rfl
    have hpt : pt = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hpt
    have hx : regs .x13 = BitVec.ofNat 64 ([] : List E).length := hc
    change ∃ h' live', AllocAt env.alloc (claimStores (mem0 m top ret regs) (regs .x10) (regs .x13) 8#64 (regs .x11)
      (regs .x14) (regs .x15)) h' live' ∧ _
    refine ⟨g, live, allocAt_keep hM0 (claimStores_frame (by omega)) fun a ha => ⟨by omega, by omega⟩,
      ⟨fun b hb _ => hb, fun b hb hn => absurd hb hn⟩, [], rfl, by simp, ?_⟩
    rw [hx]
    exact claimAt_claimStores (by omega) (by simp) (by simp) (BufH.nil _) (.inl rfl) (fun k h => absurd h (by simp))
      hpre_12
  -- `allocate_first_fit`'s precondition
  · have := hM0.2.2.2.2.2.2
    rw [i3, i4, i6] at this
    rw [eA8, show env.alloc.heap + 8 + 8 = env.alloc.heap + 16 by omega]; exact this
  · intro h hh
    have := (holesOk_of_canon hpre_15).1 h hh
    rw [hpre_13, hpre_14] at this; exact this
  · exact (holesOk_of_canon hpre_15).2
  · exact ⟨1, rfl⟩
  · rw [shl4 (by omega)]; simp only [BitVec.toNat_ofNat]; omega
  all_goals
    have hpost : AffPost g.list.holes (affR L top regs) (mem0 m top ret regs) r1 m1 := by
      unfold AffPost affR; exact hret1_16
  all_goals
    have hfr : FrameW (AffW g.list.holes (affR L top regs) (mem0 m top ret regs)) (mem0 m top ret regs)
      m1 := hret1_14
  all_goals have hsh := shl4 (n := regs .x13) (by omega)
  all_goals have hx0 : (regs .x13).toNat ≠ 0 := fun h => hc_1 (BitVec.eq_of_toNat_eq (h.trans rfl))
  -- `Err`: no room
  · have hn := alloc_site_err (regs := affR L top regs) (s8 := top + 18446744073709551520#64) ⟨1, rfl⟩ hpost hs8 hc
    have := galloc_none_not_room hgk.1 hpre_23 ⟨1, rfl⟩ hn
    simp only [affR] at this
    simpa [claimP, hx0, hsh] using this
  -- `Ok`: the block, the allocator after `used +=`
  all_goals
    obtain ⟨q, g', hg, hq, hAt, hfresh, hhi, ⟨hqb, hqt, hq8⟩, hst⟩ := alloc_site (r' := r1)
      (sp := top + 18446744073709551536#64) (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
      (s := top + 18446744073709551528#64) (regs := affR L top regs) hO hM0 hpre_23 eA8
      (by show _ ≤ (top + 18446744073709551512#64).toNat; rw [e104]; omega)
      (by show (top + 18446744073709551512#64).toNat + 24 ≤ (top + 18446744073709551536#64).toNat
          rw [e104, e80]; omega)
      ⟨1, rfl⟩ hfr hpost hs8 hc eA
      (by show (top + 18446744073709551528#64).toNat = (top + 18446744073709551512#64).toNat + 16
          rw [e88, e104]; omega) rfl
  all_goals simp only [affR, hsh] at hg hq hAt hfresh hhi hqb hqt
  all_goals obtain ⟨h8, b, hb, hb1, hb2⟩ := hpre_10.resolve_left hx0
  all_goals clear hpre_10
  all_goals
    have hbt : b.addr + b.size ≤ env.alloc.top := by
      have := (hpre_15.block b hb).2.2.2.2; rw [hpre_14] at this; simpa only [Hole.stop] using this
  all_goals
    have hbb : env.alloc.bottom ≤ b.addr := by
      have := (hpre_15.block b hb).2.2.2.1; rw [hpre_13] at this; exact this
  all_goals have hal := le_alignSize (16 * (regs .x13).toNat)
  all_goals have hdj : Disj ⟨q, alignSize (16 * (regs .x13).toNat)⟩ b := disj_head hAt.1.2.2.1 hb
  all_goals simp only [Disj, Hole.stop] at hdj
  -- `memcpy`'s precondition
  · rw [hsh]; right
    have e1 : (BitVec.ofNat 64 ((regs .x12).toNat / 8 * 8)).toNat = (regs .x12).toNat := by
      rw [BitVec.toNat_ofNat]; omega
    exact ⟨inWindow_iff.2 (.inl ⟨by rw [e1]; omega, by rw [e1]; omega⟩), .inl (by omega)⟩
  · rw [hsh, hq]; right; right; exact ⟨by omega, by omega⟩
  · rw [hsh, hq]; omega
  -- the saves, restored
  all_goals
    have hsave : ∀ a : Word, top.toNat - 80 ≤ a.toNat → a.toNat < top.toNat →
        m3.getMem a = (mem0 m top ret regs).getMem a := by
      intro a h1 h2
      rw [hret3_14 a (by
        rintro (h | h)
        · rw [e112] at h; omega
        · rw [hq] at h; omega), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA]; omega))]
      refine hfr a ?_
      rintro (h | h | h | h | ⟨g0, hg0, hgm⟩)
      · simp only [affR] at h; have := congrArg BitVec.toNat h; rw [e104] at this; omega
      · simp only [affR] at h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, e104] at this; simp at this; omega
      · simp only [affR] at h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, e104] at this; simp at this; omega
      · simp only [affR] at h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, eA8] at this; simp at this; omega
      · have := hole_free hgk.1 hg0 hgm; omega
  all_goals try (rw [hsave _ (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
    (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)]; simp [mem0]; done)
  all_goals
    have hW3 : ∀ a : Word, StackW env (top + 18446744073709551504#64) (fun a =>
        (m1.getMem (top + 18446744073709551512#64)).toNat / 8 * 8 ≤ a.toNat ∧
          a.toNat < (m1.getMem (top + 18446744073709551512#64)).toNat + (regs .x13 <<< 4).toNat) a →
        (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) ∨
          (q ≤ a.toNat ∧ a.toNat < q + alignSize (16 * (regs .x13).toNat)) := by
      rintro a (h | h)
      · rw [e112] at h; exact .inl ⟨h.1, by omega⟩
      · rw [hq, hsh] at h; exact .inr ⟨by omega, by omega⟩
  -- the frame
  · intro a ha
    change (claimStores m3 (regs .x10) (regs .x13) (m1.getMem (top + 18446744073709551512#64)) (regs .x11) (regs .x14)
      (regs .x15)).getMem a = _
    have hns : ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) := fun h =>
      ha (HeapW.stack h.1 (by rw [hpre_2]; exact h.2))
    have h3 : ¬ StackW env (top + 18446744073709551504#64) (fun a =>
        (m1.getMem (top + 18446744073709551512#64)).toNat / 8 * 8 ≤ a.toNat ∧
          a.toNat < (m1.getMem (top + 18446744073709551512#64)).toNat + (regs .x13 <<< 4).toNat) a := fun h => by
      rcases hW3 a h with h | h
      · exact hns h
      · refine ha (HeapW.free (by omega) (by omega) fun b' hb' hm => ?_)
        have := disj_head hAt.1.2.2.1 hb'
        simp only [Disj, Hole.stop, Hole.Mem] at this hm; omega
    have h2 : ¬ StepW env live (top + 18446744073709551536#64) a := fun h =>
      ha (StepW.heapW h (fun b hb _ => hb) (by rw [hpre_2, e80]; omega))
    exact (claimStores_keep (by omega) fun h => ha (HeapW.out h)).trans ((hret3_14 a h3).trans
      ((hst a h2).trans (mem0_frame (env := env) (by omega) a hns)))
  -- the post
  · change ∃ h' live', AllocAt env.alloc (claimStores m3 (regs .x10) (regs .x13) (m1.getMem (top + 18446744073709551512#64))
      (regs .x11) (regs .x14) (regs .x15)) h' live' ∧ _
    have hA3 : AllocAt env.alloc m3 g' (⟨q, alignSize (16 * (regs .x13).toNat)⟩ :: live) :=
      allocAt_keep' hAt hret3_14 fun a hw => by
        rcases hW3 a hw with h | h
        · exact ⟨by omega, fun g0 hg0 hm => by have := hole_free hAt.1 hg0 hm; omega⟩
        · refine ⟨by omega, fun g0 hg0 hm => ?_⟩
          have := (hole_free hAt.1 hg0 hm).2.2 _ (List.mem_cons_self ..)
          exact this ⟨h.1, h.2⟩
    have hA4 := allocAt_keep hA3 (claimStores_frame (M := m3) (a := regs .x10) (n := regs .x13)
      (q := m1.getMem (top + 18446744073709551512#64)) (c := regs .x11) (v0 := regs .x14) (v1 := regs .x15)
      (by omega)) fun a ha => ⟨by omega, by omega⟩
    have hpr := (ghost_alloc_fresh (own := []) hgk.1 hpre_23 ⟨1, rfl⟩ hg).2.1
    refine ⟨g', _, hA4, by simpa [claimP, hx0] using hpr, [_], rfl, by simpa using hfresh, ?_⟩
    have hx : regs .x13 = BitVec.ofNat 64 pt.length := by rw [hpre_9]; simp
    have hQ : (m1.getMem (top + 18446744073709551512#64)).toNat = q := hq
    -- the point's words, kept from entry to the copy's source memory
    have hkeep : ∀ y : Word, b.addr ≤ y.toNat → y.toNat < b.addr + b.size →
        (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
          m1.getMem (top + 18446744073709551528#64))).getMem y = m.getMem y := by
      intro y h1 h2
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA]; omega))]
      rw [hfr y ?_]
      · exact mem0_frame (env := env) (by omega) y fun h => by omega
      rintro (h | h | h | h | ⟨g0, hg0, hgm⟩)
      · simp only [affR] at h; have := congrArg BitVec.toNat h; rw [e104] at this; omega
      · simp only [affR] at h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, e104] at this; simp at this; omega
      · simp only [affR] at h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, e104] at this; simp at this; omega
      · simp only [affR] at h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, eA8] at this; simp at this; omega
      · exact (hole_free hgk.1 hg0 hgm).2.2 b hb ⟨h1, h2⟩
    have hsrc : ∀ k (h : k < pt.length), EAtH (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
        (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) + m1.getMem (top + 18446744073709551528#64)))
        (regs .x12 + BitVec.ofNat 64 (16 * k)) (Model.limbs pt[k]) := fun k h => by
      have hk : (regs .x12 + BitVec.ofNat 64 (16 * k)).toNat = (regs .x12).toNat + 16 * k :=
        toNat_add_lt (by omega)
      exact EAtH.keep (fun y h1 h2 => hkeep y (by omega) (by omega)) (hpre_11 k h) (by omega)
    have hcp := copy_elems (pt := pt) (by rw [hQ]; omega) h8 (by rw [hQ]; omega) (by omega)
      (fun j hj => hret3_16 j (by rw [hsh]; omega)) hsrc
    rw [hx]
    exact claimAt_claimStores (by omega) (by omega) (by rw [hQ]; omega)
      (.inr ⟨by omega, _, rfl, hQ.symm, by
        show alignSize _ = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]⟩)
      (.inr (.inl (by rw [hQ]; omega))) hcp hpre_12

/-- **`verify_bus_balance::{closure#0}` meets `ClaimC`**, with 112 bytes of frame above `memcpy`'s. -/
theorem total (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    {needM : Nat} (hn : 112 + needM ≤ need) (hae : env.alloc = AllocEnv.image)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hM : MemcpyGH env p L.memcpy.idx needM)
    (hH : HaltH env p L.halt.idx) : ClaimC env p i need := by
  intro pt v live own τ
  refine HoldsTH.of_forall (fun x => run hp hL hD hn hae hF hM hH x live τ pt v)
    fun _ _ _ _ ⟨hpre, g, hat, hown, hτ⟩ => ?_
  obtain ⟨rfl, -⟩ := id hpre
  exact ⟨g, ⟨hpre, hat, hτ⟩, fun _ _ h => h, fun _ h => h, fun _ _ h => h⟩

open MachineChecked.RiscV.Lift in
/-- **`verify_bus_balance::{closure#0}` of the faithful image meets `ClaimC`**, from `memcpy`'s frozen `MemcpyGH`
(track T), for every `need` at least its 128 bytes. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Verifier.Bus.VerifyBusBalance.Closure0 ≤ need)
 :
    ClaimC env (liftProg GenF.fns) GenF.Idx.Verifier.Bus.VerifyBusBalance.Closure0 need :=
  total GenF.Verifier.Bus.VerifyBusBalance.Closure0.tmpl_eq GenF.Verifier.Bus.VerifyBusBalance.Closure0.wf rfl
    (needM := GenF.Needs.Memcpy)
    (by unfold GenF.Needs.Verifier.Bus.VerifyBusBalance.Closure0 at hn; unfold GenF.Needs.Memcpy; omega) hae
    (Alloc.AllocateFirstFit.total_image env) (Mem.Closure.memcpy_image env (by unfold GenF.Needs.Memcpy; omega))
    (Alloc.Halt.halt_image env)

end Rv64mc.ProofF.Bus.Claim

/-- info: 'Rv64mc.ProofF.Bus.Claim.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.Claim.total

/-- info: 'Rv64mc.ProofF.Bus.Claim.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.Claim.total_image
