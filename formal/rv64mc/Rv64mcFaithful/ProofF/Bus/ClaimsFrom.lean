/-
  Rv64mcFaithful.ProofF.Bus.ClaimsFrom

  **`<Vec<ColumnClaim> as From<[ColumnClaim; 2]>>::from` meets `ClaimsFromC`** (wave B1), over any program holding
  its template, on the image's allocator; and at the faithful image (`total_image`), from `memcpy`'s frozen
  `MemcpyGH`.

  The run: five saves, the inlined `GlobalAlloc::alloc` of 96 bytes (`allocate_first_fit` into `sp`, `halt` on
  `Err`, `used` raised: `alloc_site`), `memcpy` of the array's 96 bytes into the new block, and the header's three
  stores. The array lies on the caller's stack and the claims' points in blocks in use, so both are kept by the
  allocation; the claims reach the buffer by `getMem_copy` and `ColumnClaimAtH.move`.

  ## Main results

  * `run`: the exact contract over a fixed ghost allocator; `total`, `total_image`
-/

import Rv64mcFaithful.ProofF.Mem.Closure
import Rv64mcFaithful.ProofF.Shared.Contracts.Mem
import Rv64mcFaithful.ProofF.Bus.ClaimsFrom.Defs
import Rv64mcFaithful.ProofF.Bus.Claim
import Rv64mcFaithful.ProofF.Shared.Lemmas.ColumnClaim
import Rv64mc.GenF.Tmpl.Alloc.Vec.VecColumnClaim.AsFromArrColumnClaimN2.From
import Rv64mc.GenF.Link.Alloc.Vec
import Rv64mc.GenF.Needs

namespace Rv64mc.ProofF.Bus.ClaimsFrom

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffW AffPost)
open Rv64mc.GenF.Alloc.Vec.VecColumnClaim.AsFromArrColumnClaimN2.From (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat}

/-- The memory at the allocation: the five saves. -/
def mem0 (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  ((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) (regs .x8)).setMem
    (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64) (regs .x18)).setMem
    (top + 18446744073709551576#64) (regs .x19)

/-- **The saves write the stack's last 40 bytes below `top`.** -/
theorem mem0_frame {env : EnvH} {m : MachineState} {top ret : Word} {regs : Reg → Word}
    (h : env.stackLimit.toNat + 40 ≤ top.toNat) :
    FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) m (mem0 m top ret regs) := by
  have e : ∀ k, 8 ≤ k → k ≤ 40 → ∀ c : Word, c.toNat + k = 2 ^ 64 →
      env.stackLimit.toNat ≤ (top + c).toNat ∧ (top + c).toNat < top.toNat := fun k h1 h2 c hc => by
    rw [toNat_neg hc (by omega)]; omega
  unfold mem0
  exact ((((((FrameW.refl _ m).setMem (e 8 (by omega) (by omega) _ rfl)).setMem
    (e 16 (by omega) (by omega) _ rfl)).setMem (e 24 (by omega) (by omega) _ rfl)).setMem
    (e 32 (by omega) (by omega) _ rfl)).setMem (e 40 (by omega) (by omega) _ rfl))

/-- `allocate_first_fit`'s arguments at the call. -/
def affR (L : Link) (top : Word) : Reg → Word
  | .x10 => top + 18446744073709551552#64
  | .x11 => L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64
  | .x12 => 8#64
  | .x13 => 96#64
  | _ => 0

/-- **The header's three stores** at `a`: the pointer, then the capacity and the length `2`. -/
def fin (M : MachineState) (a q : Word) : MachineState :=
  ((M.setMem (a + 8#64) q).setMem a 2#64).setMem (a + 16#64) 2#64

theorem fin_keep {M : MachineState} {a q y : Word} (ha : a.toNat + 24 ≤ 2 ^ 64)
    (hy : ¬ (a.toNat ≤ y.toNat ∧ y.toNat < a.toNat + 24)) : (fin M a q).getMem y = M.getMem y := by
  have e : ∀ k : Nat, k < 24 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk => toNat_add_lt (by omega)
  have ne : ∀ k : Nat, k < 24 → y ≠ a + BitVec.ofNat 64 k := fun k hk h => by
    have := congrArg BitVec.toNat h; rw [e k hk] at this; omega
  unfold fin
  rw [MachineState.getMem_setMem_ne (ne 16 (by omega)), MachineState.getMem_setMem_ne (by simpa using ne 0 (by omega)),
    MachineState.getMem_setMem_ne (ne 8 (by omega))]

theorem fin_frame {M : MachineState} {a q : Word} (ha : a.toNat + 24 ≤ 2 ^ 64) :
    FrameW (fun y => a.toNat ≤ y.toNat ∧ y.toNat < a.toNat + 24) M (fin M a q) := fun _ hy => fin_keep ha hy

/-- **The header makes the `Vec`**: two claims at `q` and `q + 48` after the stores, the buffer `bf`. -/
theorem claimsAt_fin {M : MachineState} {a q : Word} {c0 c1 : ColumnClaim} {b0 b1 : List Hole} {bf : Hole}
    (ha : a.toNat + 24 ≤ 2 ^ 64) (hq : q.toNat + 96 < 2 ^ 64) (hbf : bf.addr = q.toNat ∧ bf.size = alignSize 96)
    (h0 : ColumnClaimAtH (fin M a q) q c0 b0) (h1 : ColumnClaimAtH (fin M a q) (q + 48#64) c1 b1) :
    ColumnClaimsAtH (fin M a q) a [c0, c1] (bf :: (b0 ++ b1)) := by
  have e : ∀ k : Nat, k < 24 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk => toNat_add_lt (by omega)
  have ne : ∀ j k : Nat, j < 24 → k < 24 → j ≠ k → a + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 k :=
    fun j k hj hk hjk h => by have := congrArg BitVec.toNat h; rw [e j hj, e k hk] at this; omega
  refine ⟨2, q, [bf], [b0, b1], ?_, ?_, ?_, by simp, by decide, by omega, .inr ⟨by decide, bf, rfl, hbf.1, hbf.2⟩,
    by simp, fun k hk _ => ?_, by simp⟩
  · show (fin M a q).getMem (a + BitVec.ofNat 64 0) = BitVec.ofNat 64 2
    rw [show a + BitVec.ofNat 64 0 = a by simp]; unfold fin
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e 16 (by omega)]; omega)),
      MachineState.getMem_setMem_eq]
  · show (fin M a q).getMem (a + BitVec.ofNat 64 8) = q
    unfold fin
    rw [MachineState.getMem_setMem_ne (ne 8 16 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e 8 (by omega)]; omega)),
      MachineState.getMem_setMem_eq]
  · show (fin M a q).getMem (a + BitVec.ofNat 64 16) = BitVec.ofNat 64 [c0, c1].length
    unfold fin; rw [MachineState.getMem_setMem_eq]; rfl
  · simp only [List.length_cons, List.length_nil] at hk
    match k, hk with
    | 0, _ => simpa using h0
    | 1, _ => simpa using h1

/-- `x + j + k` without wrapping. -/
theorem add2 (x : Word) (j k : Nat) (h : x.toNat + j + k < 2 ^ 64) :
    x + BitVec.ofNat 64 j + BitVec.ofNat 64 k = x + BitVec.ofNat 64 (j + k) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_lt (by rw [toNat_add_lt (by omega)]; omega), toNat_add_lt (by omega), toNat_add_lt (by omega)]
  omega

set_option maxHeartbeats 520000 in -- one executor run: 41 instructions, 3 calls, then the two claims moved
set_option rv_sym.heap true in
/-- **The run over a fixed ghost allocator `g`**: `ClaimsFromC`'s contract with `AllocAt g live` in place of
`HeapPre`. -/
theorem run (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    {needM : Nat} (hn : 64 + needM ≤ need) (hae : env.alloc = AllocEnv.image)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hM : MemcpyGH env p L.memcpy.idx needM)
    (hH : HaltH env p L.halt.idx) (g : LHeap) (live : List Hole) (τ : Nat) (c0 c1 : ColumnClaim)
    (b0 b1 : List Hole) :
    HoldsTH env p i need
      (fun regs m => ClaimsFromPre c0 c1 b0 b1 live [] τ regs m ∧ AllocAt env.alloc m g live ∧ g.list.hi ≤ τ)
      (fun regs m r' m' => HeapPost env.alloc live [] τ (alignSize 96)
        (ClaimsFromPost c0 c1 b0 b1 live [] τ regs m r' m') m')
      (HeapW env live [] ClaimsFromOut) (fun regs m r' m' => HeapStop env.alloc τ (alignSize 96) regs m r' m') := by
  have hO := offs_of_image hae
  have hF' := hF g.list.holes
  have hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans hD
  obtain ⟨i1, -, i3, i4, -, i6, -, -, -, -, i11, i12⟩ := imgFacts hae
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have eA8 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = env.alloc.heap + 8 := by rw [hA8, i1]; rfl
  have a96 : alignSize 96 = 96 := by decide
  rv_autoTH hp stop [] with [hL] using [hF', hM, hH]
  all_goals obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hpre_36.winFacts
  all_goals
    have hgk : AllocAt env.alloc m g live := ⟨⟨hpre_24, hpre_25, hpre_26, hpre_27⟩, hpre_28, hpre_29,
      hpre_30, hpre_31, hpre_32, hpre_33⟩
  all_goals
    have hM0 : AllocAt env.alloc (mem0 m top ret regs) g live :=
      allocAt_keep hgk (mem0_frame (env := env) (by omega)) fun a ha => ⟨by omega, by omega⟩
  all_goals have hc0 : ColumnClaimAtH m (regs .x11) c0 b0 := ⟨hpre_13, hpre_14, hpre_15, hpre_16, hpre_17⟩
  all_goals have hc1 : ColumnClaimAtH m (regs .x11 + 48#64) c1 b1 := ⟨hpre_18, hpre_19, hpre_20, hpre_21, hpre_22⟩
  all_goals clear hpre_13 hpre_14 hpre_15 hpre_16 hpre_17 hpre_18 hpre_19 hpre_20 hpre_21 hpre_22
  all_goals clear hpre_27 hpre_28 hpre_29 hpre_30 hpre_31 hpre_32
  all_goals have e40 : (top + 18446744073709551576#64).toNat = top.toNat - 40 := toNat_neg rfl (by omega)
  all_goals have e48 : (top + 18446744073709551568#64).toNat = top.toNat - 48 := toNat_neg rfl (by omega)
  all_goals have e56 : (top + 18446744073709551560#64).toNat = top.toNat - 56 := toNat_neg rfl (by omega)
  all_goals have e64 : (top + 18446744073709551552#64).toNat = top.toNat - 64 := toNat_neg rfl (by omega)
  all_goals have hx2 : top.toNat ≤ (regs .x10).toNat := by rw [← hpre_2]; exact hpre_6
  all_goals have hx2' : top.toNat ≤ (regs .x11).toNat := by rw [← hpre_2]; exact hpre_9
  -- `allocate_first_fit`'s precondition
  · have := hM0.2.2.2.2.2.2
    rw [i3, i4, i6] at this
    rw [eA8, show env.alloc.heap + 8 + 8 = env.alloc.heap + 16 by omega]; exact this
  · intro h hh
    have := (holesOk_of_canon hpre_26).1 h hh
    rw [hpre_24, hpre_25] at this; exact this
  · exact (holesOk_of_canon hpre_26).2
  · exact ⟨1, rfl⟩
  all_goals
    have hpost : AffPost g.list.holes (affR L top) (mem0 m top ret regs) r1 m1 := by
      unfold AffPost affR; exact hret1_16
  all_goals
    have hfr : FrameW (AffW g.list.holes (affR L top) (mem0 m top ret regs)) (mem0 m top ret regs) m1 := hret1_14
  all_goals
    have hs8 : (top + 18446744073709551560#64).toNat = (top + 18446744073709551552#64).toNat + 8 := by
      rw [e56, e64]; omega
  -- `Err`: no room
  · have hn := alloc_site_err (regs := affR L top) (s8 := top + 18446744073709551560#64) ⟨1, rfl⟩ hpost hs8 hc
    exact galloc_none_not_room hgk.1 hpre_34 ⟨1, rfl⟩ hn
  -- `Ok`
  all_goals
    obtain ⟨q, g', hg, hq, hAt, hfresh, hhi, ⟨hqb, hqt, hq8⟩, hst⟩ := alloc_site (r' := r1)
      (sp := top + 18446744073709551576#64) (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
      (s := top + 18446744073709551568#64) (regs := affR L top) hO hM0 hpre_34 eA8
      (by show _ ≤ (top + 18446744073709551552#64).toNat; rw [e64]; omega)
      (by show (top + 18446744073709551552#64).toNat + 24 ≤ (top + 18446744073709551576#64).toNat
          rw [e64, e40]; omega)
      ⟨1, rfl⟩ hfr hpost hs8 hc eA
      (by show (top + 18446744073709551568#64).toNat = (top + 18446744073709551552#64).toNat + 16
          rw [e48, e64]; omega) rfl
  all_goals simp only [affR, BitVec.toNat_ofNat, a96] at hg hq hAt hfresh hhi hqb hqt
  all_goals
    have hlive : ∀ b ∈ b0 ++ b1, ∀ y : Nat, b.Mem y → env.alloc.bottom ≤ y ∧ y < env.alloc.top ∧
        (y < q ∨ q + 96 ≤ y) := fun b hb y hy => by
      have hbl := hpre_23 b hb
      have hk := hpre_26.block b hbl
      have hdj := disj_head hAt.1.2.2.1 hbl
      rw [hpre_24, hpre_25] at hk
      simp only [Disj, Hole.stop, Hole.Mem] at hdj hk hy; omega
  -- `memcpy`'s precondition
  · right
    have e1 : (BitVec.ofNat 64 ((regs .x11).toNat / 8 * 8)).toNat = (regs .x11).toNat := by
      rw [BitVec.toNat_ofNat]; omega
    refine ⟨inWindow_iff.2 (.inr ⟨by rw [e1]; omega, by rw [e1]; simp only [BitVec.toNat_ofNat]; omega⟩),
      .inr (by rw [e64]; omega)⟩
  · rw [hq]; right; right; simp only [BitVec.toNat_ofNat]; exact ⟨by omega, by omega⟩
  · rw [hq]; simp only [BitVec.toNat_ofNat]; omega
  -- the saves, restored
  all_goals
    have hsave : ∀ a : Word, top.toNat - 40 ≤ a.toNat → a.toNat < top.toNat →
        m3.getMem a = (mem0 m top ret regs).getMem a := by
      intro a h1 h2
      rw [hret3_14 a (by
        rintro (h | h)
        · rw [e64] at h; omega
        · rw [hq] at h; simp only [BitVec.toNat_ofNat] at h; omega),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA]; omega))]
      refine hfr a ?_
      rintro (h | h | h | h | ⟨g0, hg0, hgm⟩)
      · simp only [affR] at h; have := congrArg BitVec.toNat h; rw [e64] at this; omega
      · simp only [affR] at h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, e64] at this; simp at this; omega
      · simp only [affR] at h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, e64] at this; simp at this; omega
      · simp only [affR] at h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, eA8] at this; simp at this; omega
      · have := hole_free hgk.1 hg0 hgm; omega
  all_goals try (rw [hsave _ (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
    (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)]; simp [mem0]; done)
  all_goals
    have hW3 : ∀ a : Word, StackW env (top + 18446744073709551552#64) (fun a =>
        (m1.getMem (top + 18446744073709551552#64)).toNat / 8 * 8 ≤ a.toNat ∧
          a.toNat < (m1.getMem (top + 18446744073709551552#64)).toNat + (96#64).toNat) a →
        (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) ∨ (q ≤ a.toNat ∧ a.toNat < q + 96) := by
      rintro a (h | h)
      · rw [e64] at h; exact .inl ⟨h.1, by omega⟩
      · rw [hq] at h; simp only [BitVec.toNat_ofNat] at h; exact .inr ⟨by omega, by omega⟩
  -- the words above `top` and in the blocks in use, kept to the copy's source memory and to the end
  all_goals
    have hkeep : ∀ y : Word, (top.toNat ≤ y.toNat ∨ ∃ b ∈ b0 ++ b1, b.Mem y.toNat) →
        (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
          m1.getMem (top + 18446744073709551568#64))).getMem y = m.getMem y := by
      intro y hy
      have hy' : (top.toNat ≤ y.toNat) ∨ (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top ∧
          ∃ b ∈ live, b.Mem y.toNat) := by
        rcases hy with h | ⟨b, hb, hm⟩
        · exact .inl h
        · have := hlive b hb _ hm; exact .inr ⟨this.1, this.2.1, b, hpre_23 b hb, hm⟩
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA]; omega))]
      rw [hfr y ?_]
      · exact mem0_frame (env := env) (by omega) y fun h => by omega
      rintro (h | h | h | h | ⟨g0, hg0, hgm⟩)
      · simp only [affR] at h; have := congrArg BitVec.toNat h; rw [e64] at this; omega
      · simp only [affR] at h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, e64] at this; simp at this; omega
      · simp only [affR] at h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, e64] at this; simp at this; omega
      · simp only [affR] at h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, eA8] at this; simp at this; omega
      · have hf := hole_free hgk.1 hg0 hgm
        rcases hy' with h | ⟨-, -, b, hb, hm⟩
        · omega
        · exact hf.2.2 b hb hm
  -- the frame
  · intro a ha
    change (fin m3 (regs .x10) (m1.getMem (top + 18446744073709551552#64))).getMem a = _
    have hns : ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) := fun h =>
      ha (HeapW.stack h.1 (by rw [hpre_2]; exact h.2))
    have h3 : ¬ StackW env (top + 18446744073709551552#64) (fun a =>
        (m1.getMem (top + 18446744073709551552#64)).toNat / 8 * 8 ≤ a.toNat ∧
          a.toNat < (m1.getMem (top + 18446744073709551552#64)).toNat + (96#64).toNat) a := fun h => by
      rcases hW3 a h with h | h
      · exact hns h
      · refine ha (HeapW.free (by omega) (by omega) fun b' hb' hm => ?_)
        have := disj_head hAt.1.2.2.1 hb'
        simp only [Disj, Hole.stop, Hole.Mem] at this hm; omega
    have h2 : ¬ StepW env live (top + 18446744073709551576#64) a := fun h =>
      ha (StepW.heapW h (fun b hb _ => hb) (by rw [hpre_2, e40]; omega))
    exact (fin_keep (by omega) fun h => ha (HeapW.out h)).trans ((hret3_14 a h3).trans
      ((hst a h2).trans (mem0_frame (env := env) (by omega) a hns)))
  -- the post
  · change ∃ h' live', AllocAt env.alloc (fin m3 (regs .x10) (m1.getMem (top + 18446744073709551552#64)))
      h' live' ∧ _
    have hQ : (m1.getMem (top + 18446744073709551552#64)).toNat = q := hq
    have hA3 : AllocAt env.alloc m3 g' (⟨q, 96⟩ :: live) :=
      allocAt_keep' hAt hret3_14 fun a hw => by
        rcases hW3 a hw with h | h
        · exact ⟨by omega, fun g0 hg0 hm => by have := hole_free hAt.1 hg0 hm; omega⟩
        · refine ⟨by omega, fun g0 hg0 hm => ?_⟩
          have := (hole_free hAt.1 hg0 hm).2.2 _ (List.mem_cons_self ..)
          exact this ⟨h.1, h.2⟩
    have hA4 := allocAt_keep hA3 (fin_frame (M := m3) (a := regs .x10)
      (q := m1.getMem (top + 18446744073709551552#64)) (by omega)) fun a ha => ⟨by omega, by omega⟩
    have hpr := (ghost_alloc_fresh (own := []) hgk.1 hpre_34 ⟨1, rfl⟩ hg).2.1
    refine ⟨g', _, hA4, hpr, ⟨q, 96⟩, rfl, by simpa [a96] using hfresh, ?_, ?_⟩
    · change (fin m3 (regs .x10) (m1.getMem (top + 18446744073709551552#64))).getMem
        (regs .x10 + BitVec.ofNat 64 0) = 2#64
      rw [show regs .x10 + BitVec.ofNat 64 0 = regs .x10 by simp]; unfold fin
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_lt (by omega)]; omega)),
        MachineState.getMem_setMem_eq]
    -- every word the claims read, from the end back to entry
    have hm3 : ∀ y : Word, ¬ ((regs .x10).toNat ≤ y.toNat ∧ y.toNat < (regs .x10).toNat + 24) →
        (fin m3 (regs .x10) (m1.getMem (top + 18446744073709551552#64))).getMem y = m3.getMem y :=
      fun y hy => fin_keep (by omega) hy
    have hcp : ∀ j, j < 12 → m3.getMem (m1.getMem (top + 18446744073709551552#64) + BitVec.ofNat 64 (8 * j)) =
        m.getMem (regs .x11 + BitVec.ofNat 64 (8 * j)) := fun j hj => by
      rw [getMem_copy (n := 96) (by rw [hQ]; omega) hpre_11 (by rw [hQ]; omega) (by omega) (by omega)
        (fun k hk => hret3_16 k (by simpa using hk))]
      exact hkeep _ (.inl (by rw [toNat_add_lt (by omega)]; omega))
    have hblk : ∀ b ∈ b0 ++ b1, ∀ y : Word, b.addr ≤ y.toNat → y.toNat < b.stop →
        (fin m3 (regs .x10) (m1.getMem (top + 18446744073709551552#64))).getMem y = m.getMem y := by
      intro b hb y h1 h2
      have hl := hlive b hb y.toNat ⟨h1, h2⟩
      rw [hm3 y (by omega), hret3_14 y (by
        rintro (h | h)
        · rw [e64] at h; omega
        · rw [hQ] at h; simp only [BitVec.toNat_ofNat] at h; omega)]
      exact hkeep y (.inr ⟨b, hb, h1, h2⟩)
    refine claimsAt_fin (by omega) (by rw [hQ]; omega) ⟨hQ.symm, a96.symm⟩ ?_ ?_
    · refine ColumnClaimAtH.move hc0 (by omega) (by rw [hQ]; omega) (fun j hj => ?_)
        fun b hb => hblk b (by simp [hb])
      rw [hm3 _ (by rw [toNat_add_lt (by rw [hQ]; omega), hQ]; omega)]
      exact hcp j (by omega)
    · refine ColumnClaimAtH.move hc1 (by rw [toNat_add_lt (by omega)]; omega)
        (by rw [toNat_add_lt (by rw [hQ]; omega), hQ]; omega) (fun j hj => ?_)
        fun b hb => hblk b (by simp [hb])
      have e1 := add2 (m1.getMem (top + 18446744073709551552#64)) 48 (8 * j) (by rw [hQ]; omega)
      have e2 := add2 (regs .x11) 48 (8 * j) (by omega)
      rw [show (48#64 : Word) = BitVec.ofNat 64 48 from rfl, e1, e2, show 48 + 8 * j = 8 * (6 + j) by omega,
        hm3 _ (by rw [toNat_add_lt (by rw [hQ]; omega), hQ]; omega)]
      exact hcp (6 + j) (by omega)

/-- **`Vec<ColumnClaim>::from([_; 2])` meets `ClaimsFromC`**, with 64 bytes of frame above `memcpy`'s. -/
theorem total (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    {needM : Nat} (hn : 64 + needM ≤ need) (hae : env.alloc = AllocEnv.image)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hM : MemcpyGH env p L.memcpy.idx needM)
    (hH : HaltH env p L.halt.idx) : ClaimsFromC env p i need := by
  intro c0 c1 b0 b1 live own τ
  refine HoldsTH.of_forall (fun x => run hp hL hD hn hae hF hM hH x live τ c0 c1 b0 b1)
    fun _ _ _ _ ⟨hpre, g, hat, hown, hτ⟩ => ?_
  obtain ⟨rfl, -⟩ := id hpre
  exact ⟨g, ⟨hpre, hat, hτ⟩, fun _ _ h => h, fun _ h => h, fun _ _ h => h⟩

open MachineChecked.RiscV.Lift in
/-- **`Vec<ColumnClaim>::from([_; 2])` of the faithful image meets `ClaimsFromC`**, from `memcpy`'s frozen
`MemcpyGH` (track T), for every `need` at least its 80 bytes. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Alloc.Vec.VecColumnClaim.AsFromArrColumnClaimN2.From ≤ need)
 :
    ClaimsFromC env (liftProg GenF.fns) GenF.Idx.Alloc.Vec.VecColumnClaim.AsFromArrColumnClaimN2.From need :=
  total GenF.Alloc.Vec.VecColumnClaim.AsFromArrColumnClaimN2.From.tmpl_eq
    GenF.Alloc.Vec.VecColumnClaim.AsFromArrColumnClaimN2.From.wf rfl (needM := GenF.Needs.Memcpy)
    (by unfold GenF.Needs.Alloc.Vec.VecColumnClaim.AsFromArrColumnClaimN2.From at hn; unfold GenF.Needs.Memcpy; omega)
    hae (Alloc.AllocateFirstFit.total_image env) (Mem.Closure.memcpy_image env (by unfold GenF.Needs.Memcpy; omega))
    (Alloc.Halt.halt_image env)

end Rv64mc.ProofF.Bus.ClaimsFrom

/-- info: 'Rv64mc.ProofF.Bus.ClaimsFrom.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.ClaimsFrom.total

/-- info: 'Rv64mc.ProofF.Bus.ClaimsFrom.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.ClaimsFrom.total_image
