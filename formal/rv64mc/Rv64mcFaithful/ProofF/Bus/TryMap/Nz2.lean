/-
  Rv64mcFaithful.ProofF.Bus.TryMap.Nz2

  **`try_map` with closure 1, from label 51 (pc 102) to the return** (wave B1b): the second column's bounds check
  (its panic is `TryMapFail`), its value, the second copy (`allocate_first_fit` on the allocator after the first, `halt`
  on `Err`, `memcpy`), the two claims' twelve stores and the return.
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Mem
import Rv64mcFaithful.ProofF.Bus.TryMap.Nz3
import Rv64mc.TacticH.SymTH
import Rv64mcFaithful.ProofF.Shared.Lemmas.ColumnClaim

namespace Rv64mc.ProofF.Bus.TryMap

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffW AffPost)
open Rv64mc.GenF.Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3 (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat}

set_option maxHeartbeats 700000 in -- one executor run to label 76, the second allocation's sites
set_option rv_sym.heap true in
/-- **From label 51 to label 76, then `nz3`.** -/
theorem nz2 (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    {needM needB : Nat} (hn : 144 + needM ≤ need) (hnB : 144 + needB ≤ need) (hae : env.alloc = AllocEnv.image)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hM : MemcpyGH env p L.memcpy.idx needM)
    (hH : HaltH env p L.halt.idx) (hB : AbortsH env p L.panicBoundsCheck.idx needB)
    {live : List Hole} {τ : Nat} {low mem : List E} {bm : List Hole} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧
      (¬ Room env.alloc τ (tryMapP regs m) ∨ TryMapFail mem live [] τ regs m) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsTH.post env
      (fun regs m r' m' => HeapPost env.alloc live [] τ (tryMapP regs m)
        (TryMapPost low mem bm live [] τ regs m r' m') m')
      (HeapW env live [] TryMapOut) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (_h1 : regs .x1 = ret) (h2 : regs .x2 = top) (h3 : env.stackLimit.toNat + need ≤ top.toNat)
    (h33 : top.toNat % 16 = 0) (hP : TryMapPre low mem bm live [] τ regs m)
    (hc1 : regs .x11 < m.getMem (mref regs m + 16#64)) (hN0 : lowLen regs m ≠ 0)
    {g' : LHeap} {q : Nat} {r : Reg → Word} {M : MachineState}
    (hpr : PostRel live [] τ (alignSize (16 * lowLen regs m)) (⟨q, alignSize (16 * lowLen regs m)⟩ :: live))
    (hAt : AllocAt env.alloc M g' (⟨q, alignSize (16 * lowLen regs m)⟩ :: live))
    (hhi : g'.list.hi ≤ τ + alignSize (16 * lowLen regs m))
    (hfresh : (⟨q, alignSize (16 * lowLen regs m)⟩ : Hole) ∉ live)
    (hqb : env.alloc.bottom ≤ q) (hqt : q + alignSize (16 * lowLen regs m) ≤ env.alloc.top) (hq8 : q % 8 = 0)
    (hsave : ∀ y : Word, top.toNat - 104 ≤ y.toNat → y.toNat < top.toNat →
      M.getMem y = (mem1 m top ret regs).getMem y)
    (hv0 : M.getMem (top + 18446744073709551480#64) = m.getMem (mptr regs m + regs .x11 <<< 4))
    (hcopy : ∀ k (h : k < low.length), EAtH M (BitVec.ofNat 64 q + BitVec.ofNat 64 (16 * k)) (Model.limbs low[k]))
    (hfr : FrameW (HeapW env live [] TryMapOut regs m) m M) (hst : env.Static M) (hw : WindowsH env top M)
    (hcode : M.code = m.code) :
    rvIsa.Total p stmtCtx (WinOk p) Q
      ⟨⟨i, 102, ret, top⟩ :: rest, R2 L r regs m top (BitVec.ofNat 64 q), M⟩ := by
  have hO := offs_of_image hae
  have hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans hD
  obtain ⟨i1, i2, i3, i4, -, i6, -, -, -, -, i11, i12⟩ := imgFacts hae
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have eA8 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = env.alloc.heap + 8 := by rw [hA8, i1]; rfl
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hw.winFacts
  -- the entry's facts, destructured
  obtain ⟨-, hx2a0, ha0top, ha08, h13lo, h13hi, h13al, h13ap, hSl, hmlo, hmhi, hmal, hmap, hEV, hbm⟩ := hP
  obtain ⟨hlowlen, hsl, hlowel⟩ := hSl
  replace hmlo : (regs .x2).toNat ≤ (mref regs m).toNat := hmlo
  replace hmhi : (mref regs m).toNat + 24 ≤ 0xc0000000 := hmhi
  replace hmal : (mref regs m).toNat % 8 = 0 := hmal
  replace hmap : (regs .x10).toNat + 96 ≤ (mref regs m).toNat ∨ (mref regs m).toNat + 24 ≤ (regs .x10).toNat :=
    hmap
  replace hEV : EVecAtH m (mref regs m) (mem.map Model.limbs) bm := hEV
  obtain ⟨hlp8, bL, hbL, hbL1, hbL2⟩ := hsl.resolve_left hN0
  clear hsl
  obtain ⟨hmlen, hmpb, hmbuf, hmel⟩ := evec_facts hEV
  clear hEV
  have hcan := hAt.1.2.2.1
  have hbLl : bL ∈ ⟨q, alignSize (16 * lowLen regs m)⟩ :: live := List.mem_cons_of_mem _ hbL
  have hbLk := hcan.block bL hbLl
  rw [hAt.1.1, hAt.1.2.1] at hbLk
  simp only [Hole.stop] at hbLk
  have hlenN : (m.getMem (regs .x13 + 16#64)).toNat = lowLen regs m := rfl
  have hN : lowLen regs m < 2 ^ 27 := by omega
  have hsh : (m.getMem (regs .x13 + 16#64) <<< 4).toNat = 16 * lowLen regs m := shl4 (by omega)
  have hsp : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [h2]; omega
  have h2n : (regs .x2).toNat = top.toNat := by rw [h2]
  -- `memory`'s header and buffer, kept to `M`
  have hkA : ∀ y : Word, top.toNat ≤ y.toNat → ¬ TryMapOut regs m y → M.getMem y = m.getMem y :=
    fun y h1 h2' =>
    hfr y (notHeapW_above hsp (by rw [h2]; exact h1) h2')
  have hm8 : M.getMem (mref regs m + 8#64) = m.getMem (mref regs m + 8#64) :=
    hkA _ (by rw [toNat_add_lt (by omega)]; omega) (by unfold TryMapOut; rw [toNat_add_lt (by omega)]; omega)
  have hm16 : M.getMem (mref regs m + 16#64) = m.getMem (mref regs m + 16#64) :=
    hkA _ (by rw [toNat_add_lt (by omega)]; omega) (by unfold TryMapOut; rw [toNat_add_lt (by omega)]; omega)
  simp only [List.length_map] at hmlen hmpb hmbuf hmel
  have hc0 : (regs .x11).toNat < mem.length := by
    rw [← hmlen]; exact (BitVec.lt_def.1 hc1)
  obtain ⟨bM, hbM, hbMa, hbMs⟩ := hmbuf.resolve_left (by omega)
  clear hmbuf
  have hbMl : bM ∈ ⟨q, alignSize (16 * lowLen regs m)⟩ :: live := List.mem_cons_of_mem _ (hbm bM hbM)
  have hbMk := hcan.block bM hbMl
  rw [hAt.1.1, hAt.1.2.1] at hbMk
  simp only [Hole.stop] at hbMk
  have hmemN : mem.length < 2 ^ 27 := by omega
  -- the elements of `memory` in `M`
  have hkB : ∀ b ∈ live, ∀ y : Word, b.Mem y.toNat → M.getMem y = m.getMem y := fun b hb y hy => by
    have hk := hcan.block b (List.mem_cons_of_mem _ hb)
    rw [hAt.1.1, hAt.1.2.1] at hk
    simp only [Hole.stop] at hk
    refine hfr y (notHeapW_live hb hy (by omega) (fun h => ?_) (by omega))
    unfold TryMapOut at h; simp only [Hole.Mem, Hole.stop] at hy; omega
  have e104 : (top + 18446744073709551512#64).toNat = top.toNat - 104 := toNat_neg rfl (by omega)
  have e112 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := toNat_neg rfl (by omega)
  have e120 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := toNat_neg rfl (by omega)
  have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have e136 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := toNat_neg rfl (by omega)
  have e144 : (top + 18446744073709551472#64).toNat = top.toNat - 144 := toNat_neg rfl (by omega)
  have hmr8 : (mref regs m + 8#64).toNat = (mref regs m).toNat + 8 := toNat_add_lt (by omega)
  have hmr16 : (mref regs m + 16#64).toNat = (mref regs m).toNat + 16 := toNat_add_lt (by omega)
  have hmp8 : (m.getMem (mref regs m + 8#64)).toNat % 8 = 0 := by
    rw [← hbMa]; have := hbMk.2.1; omega
  -- an element of `memory` at a column `c` in range: its two words' addresses
  have hel : ∀ c : Word, c.toNat < mem.length →
      (m.getMem (mref regs m + 8#64) + c <<< 4).toNat = (m.getMem (mref regs m + 8#64)).toNat + 16 * c.toNat ∧
      (m.getMem (mref regs m + 8#64) + c <<< 4 + 8#64).toNat =
        (m.getMem (mref regs m + 8#64)).toNat + 16 * c.toNat + 8 := fun c hc => by
    have hs := shl4 (n := c) (by omega)
    have e1 : (m.getMem (mref regs m + 8#64) + c <<< 4).toNat = (m.getMem (mref regs m + 8#64)).toNat + 16 * c.toNat :=
      by rw [BitVec.toNat_add, hs]; omega
    exact ⟨e1, by rw [toNat_add_lt (by rw [e1]; omega), e1]⟩
  unfold R2
  rv_symTH hp stop [152] with [hL] using [hF g'.list.holes, hM, hH, hB]
  all_goals
    have hc1' : (regs .x12).toNat < mem.length := by
      rw [← hmlen]; first | exact BitVec.lt_def.1 hc_1 | exact BitVec.lt_def.1 hc
  all_goals obtain ⟨he1, he2⟩ := hel (regs .x12) hc1'
  -- the second column's element
  · exact hw.heap (by rw [he1]; omega) (by rw [he1]; omega)
  · rw [he1]; omega
  · exact hw.heap (by rw [he2]; omega) (by rw [he2]; omega)
  · rw [he2]; omega
  -- `allocate_first_fit`'s precondition, on the allocator after the first copy
  · have := hAt.2.2.2.2.2.2
    rw [i3, i4, i6] at this
    rw [eA8, show env.alloc.heap + 8 + 8 = env.alloc.heap + 16 by omega]; exact this
  · intro h hh
    have := (holesOk_of_canon hcan).1 h hh
    rw [hAt.1.1, hAt.1.2.1] at this; exact this
  · exact (holesOk_of_canon hcan).2
  · exact ⟨1, rfl⟩
  · rw [hsh]; simp only [BitVec.toNat_ofNat]; omega
  all_goals
    have hpost : AffPost g'.list.holes (affR1 L top (m.getMem (regs .x13 + 16#64))) M r2 m2 := by
      unfold AffPost affR1; exact hret2_16
  all_goals
    have hfr2 : FrameW (AffW g'.list.holes (affR1 L top (m.getMem (regs .x13 + 16#64))) M) M m2 := hret2_14
  all_goals
    have hs8 : (top + 18446744073709551496#64).toNat = (top + 18446744073709551488#64).toNat + 8 := by
      rw [e120, e128]; omega
  -- `Err`: no room for the second copy
  · have hn := alloc_site_err (regs := affR1 L top (m.getMem (regs .x13 + 16#64)))
      (s8 := top + 18446744073709551496#64) ⟨1, rfl⟩ hpost hs8 hc
    have := galloc_none_not_room hAt.1 hhi ⟨1, rfl⟩ hn
    simp only [affR1, hsh] at this
    refine .inl fun hr => this ?_
    simp only [tryMapP, hN0, ite_false] at hr
    unfold Room at hr ⊢; omega
  -- `Ok`: the second copy's block
  all_goals
    obtain ⟨q2, g'', hg2, hq2, hAt2, hfresh2, hhi2, ⟨hq2b, hq2t, hq28⟩, hst2⟩ := alloc_site (r' := r2)
      (sp := top + 18446744073709551512#64) (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
      (s := top + 18446744073709551504#64) (regs := affR1 L top (m.getMem (regs .x13 + 16#64))) hO hAt hhi eA8
      (by show _ ≤ (top + 18446744073709551488#64).toNat; rw [e128]; omega)
      (by show (top + 18446744073709551488#64).toNat + 24 ≤ (top + 18446744073709551512#64).toNat
          rw [e128, e104]; omega)
      ⟨1, rfl⟩ hfr2 hpost hs8 hc eA
      (by show (top + 18446744073709551504#64).toNat = (top + 18446744073709551488#64).toNat + 16
          rw [e112, e128]; omega) rfl
  all_goals simp only [affR1, hsh] at hg2 hq2 hAt2 hfresh2 hhi2 hq2b hq2t
  all_goals have hal := le_alignSize (16 * lowLen regs m)
  all_goals have hcan2 := hAt2.1.2.2.1
  all_goals
    have hdL : Disj ⟨q2, alignSize (16 * lowLen regs m)⟩ bL := disj_head hcan2 hbLl
  all_goals
    have hd0 : Disj ⟨q2, alignSize (16 * lowLen regs m)⟩ ⟨q, alignSize (16 * lowLen regs m)⟩ :=
      disj_head hcan2 (List.mem_cons_self ..)
  all_goals simp only [Disj, Hole.stop] at hdL hd0
  -- the second `memcpy`'s precondition
  · rw [hsh]; right
    have e1 : (BitVec.ofNat 64 ((m.getMem (regs .x13 + 8#64)).toNat / 8 * 8)).toNat =
        (m.getMem (regs .x13 + 8#64)).toNat := by
      rw [BitVec.toNat_ofNat]; omega
    exact ⟨inWindow_iff.2 (.inl ⟨by rw [e1]; omega, by rw [e1]; omega⟩), .inl (by omega)⟩
  · rw [hsh, hq2]; right; right; exact ⟨by omega, by omega⟩
  · rw [hsh, hq2]; omega
  -- the memory after the second allocation, and its keeps
  have hQ2 : (m2.getMem (top + 18446744073709551488#64)).toNat = q2 := hq2
  have hbMlive := hbm bM hbM
  have f8 : (top + 18446744073709551488#64 + (8 : Word)).toNat = top.toNat - 120 := by
    rw [BitVec.toNat_add, e128, show (8 : Word).toNat = 8 from rfl]; omega
  have f16 : (top + 18446744073709551488#64 + (16 : Word)).toNat = top.toNat - 112 := by
    rw [BitVec.toNat_add, e128, show (16 : Word).toNat = 16 from rfl]; omega
  have fA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64 + (8 : Word)).toNat = env.alloc.heap + 16 := by
    rw [BitVec.toNat_add, eA8, show (8 : Word).toNat = 8 from rfl, i1]
  have hsave4 : ∀ y : Word, top.toNat - 104 ≤ y.toNat → y.toNat < top.toNat →
      m4.getMem y = (mem1 m top ret regs).getMem y := by
    intro y hy1 hy2
    rw [hret4_14 _ (by
      rintro (h | h)
      · rw [e144] at h; omega
      · rw [hQ2, hsh] at h; omega)]
    rw [hst2 _ (by
      rintro (h | h | h | ⟨h1, h2', -⟩)
      · rw [e104] at h; omega
      · exact h
      · omega
      · omega)]
    exact hsave _ hy1 hy2
  -- the slot `sp + 8`: column 0's low word
  have hv0' : m4.getMem (top + 18446744073709551480#64) = m.getMem (mptr regs m + regs .x11 <<< 4) := by
    rw [hret4_14 _ (by
      rintro (h | h)
      · rw [e136, e144] at h; omega
      · rw [hQ2, hsh] at h; omega),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e136, eA]; omega)),
      hfr2 _ (by
        rintro (h | h | h | h | ⟨g0, hg0, hgm⟩)
        · simp only [affR1] at h; have := congrArg BitVec.toNat h; rw [e136, e128] at this; omega
        · simp only [affR1] at h; have := congrArg BitVec.toNat h
          rw [f8, e136] at this; omega
        · simp only [affR1] at h; have := congrArg BitVec.toNat h
          rw [f16, e136] at this; omega
        · simp only [affR1] at h; have := congrArg BitVec.toNat h
          rw [fA, e136] at this; omega
        · have := hole_free hAt.1 hg0 hgm; rw [e136] at this; omega)]
    exact hv0
  -- the state after the second copy, for `nz3`
  have hW3 : ∀ a : Word, StackW env (top + 18446744073709551472#64) (fun a =>
      (m2.getMem (top + 18446744073709551488#64)).toNat / 8 * 8 ≤ a.toNat ∧
        a.toNat < (m2.getMem (top + 18446744073709551488#64)).toNat +
          (m.getMem (regs .x13 + 16#64) <<< 4).toNat) a →
      (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 144) ∨
        (q2 ≤ a.toNat ∧ a.toNat < q2 + alignSize (16 * lowLen regs m)) := by
    rintro a (h | h)
    · rw [e144] at h; exact .inl h
    · rw [hQ2, hsh] at h; exact .inr ⟨by omega, by omega⟩
  have hA4 : AllocAt env.alloc m4 g''
      (⟨q2, alignSize (16 * lowLen regs m)⟩ :: ⟨q, alignSize (16 * lowLen regs m)⟩ :: live) :=
    allocAt_keep' hAt2 hret4_14 fun a hw => by
      rcases hW3 a hw with h | h
      · exact ⟨by omega, fun g0 hg0 hm => by have := hole_free hAt2.1 hg0 hm; omega⟩
      · refine ⟨by omega, fun g0 hg0 hm => ?_⟩
        exact (hole_free hAt2.1 hg0 hm).2.2 _ (List.mem_cons_self ..) ⟨h.1, h.2⟩
  have hpr2 := (ghost_alloc_fresh (own := []) hAt.1 hhi ⟨1, rfl⟩ hg2).2.1
  have hprT := PostRel.trans hpr hpr2 (fun b hb => by simp at hb)
  have hval : ∀ c : Word, c.toNat < mem.length → Model.limbs (mem.getD c.toNat 0) =
      (m.getMem (m.getMem (mref regs m + 8#64) + c <<< 4),
        m.getMem (m.getMem (mref regs m + 8#64) + c <<< 4 + 8#64)) := fun c hc => by
    obtain ⟨h0, h1⟩ := hmel c.toNat hc
    rw [shl4_ofNat (by omega)]
    simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1, List.getElem_map, BitVec.add_zero] at h0 h1
    rw [List.getD_eq_getElem _ _ hc]
    exact Prod.ext h0.symm h1.symm
  have hk0 : ∀ y : Word, q ≤ y.toNat → y.toNat < q + alignSize (16 * lowLen regs m) →
      m4.getMem y = M.getMem y :=
    fun y h1' h2' => by
      rw [hret4_14 y fun h => by
        rcases hW3 y h with h | h
        · omega
        · omega]
      refine hst2 y ?_
      rintro (h | h | h | ⟨-, -, h⟩)
      · omega
      · exact h
      · omega
      · exact h ⟨_, List.mem_cons_self .., by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩
  have hq64 : (BitVec.ofNat 64 q).toNat = q := by rw [BitVec.toNat_ofNat]; omega
  have hsrc : ∀ k (h : k < low.length), EAtH (m2.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
      (m2.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) + m2.getMem (top + 18446744073709551504#64)))
      (m.getMem (regs .x13 + 8#64) + BitVec.ofNat 64 (16 * k)) (Model.limbs low[k]) := fun k hk => by
    have hx : (m.getMem (regs .x13 + 8#64) + BitVec.ofNat 64 (16 * k)).toNat =
        (m.getMem (regs .x13 + 8#64)).toNat + 16 * k := toNat_add_lt (by omega)
    refine EAtH.keep (fun y h1' h2' => ?_) (hlowel k hk) (by omega)
    rw [hst2 y ?_]
    · exact hkB bL hbL y (by simp only [Hole.Mem, Hole.stop]; omega)
    rintro (h | h | h | ⟨-, -, h⟩)
    · omega
    · exact h
    · omega
    · exact h ⟨bL, hbLl, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩
  have hcp := copy_elems (mS := m2.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
      (m2.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) + m2.getMem (top + 18446744073709551504#64))) (mD := m4)
    (pt := low) (by rw [hQ2]; omega) hlp8 (by rw [hQ2]; omega) (by omega)
    (fun j hj => hret4_16 j (by rw [hsh]; omega)) hsrc
  have hM1 : ∀ c : Word, c.toNat < mem.length →
      M.getMem (m.getMem (mref regs m + 8#64) + c <<< 4) = m.getMem (m.getMem (mref regs m + 8#64) + c <<< 4) ∧
      M.getMem (m.getMem (mref regs m + 8#64) + c <<< 4 + 8#64) =
        m.getMem (m.getMem (mref regs m + 8#64) + c <<< 4 + 8#64) := fun c hc => by
    obtain ⟨e1, e2⟩ := hel c hc
    exact ⟨hkB bM hbMlive _ (by simp only [Hole.Mem, Hole.stop]; rw [e1]; omega),
      hkB bM hbMlive _ (by simp only [Hole.Mem, Hole.stop]; rw [e2]; omega)⟩
  have hfr4 : FrameW (HeapW env live [] TryMapOut regs m) m m4 := fun a ha => by
    have hns : ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) := fun h =>
      ha (HeapW.stack h.1 (by rw [h2]; exact h.2))
    have h3' : ¬ StackW env (top + 18446744073709551472#64) (fun a =>
        (m2.getMem (top + 18446744073709551488#64)).toNat / 8 * 8 ≤ a.toNat ∧
          a.toNat < (m2.getMem (top + 18446744073709551488#64)).toNat +
            (m.getMem (regs .x13 + 16#64) <<< 4).toNat) a := fun h => by
      rcases hW3 a h with h | h
      · exact hns ⟨h.1, by omega⟩
      · refine ha (HeapW.free (by omega) (by omega) fun b' hb' hm => ?_)
        have := disj_head hcan2 (List.mem_cons_of_mem _ hb')
        simp only [Disj, Hole.stop, Hole.Mem] at this hm; omega
    have h2' : ¬ StepW env (⟨q, alignSize (16 * lowLen regs m)⟩ :: live) (top + 18446744073709551512#64) a :=
      fun h => ha (StepW.heapW h (fun b hb _ => List.mem_cons_of_mem _ hb) (by rw [h2, e104]; omega))
    exact (hret4_14 a h3').trans ((hst2 a h2').trans (hfr a ha))
  have hcode4 : m4.code = m.code := by
    rw [hret4_18, MachineState.code_setMem, hret2_17, hcode]
  have hq64 : (BitVec.ofNat 64 q).toNat = q := by rw [BitVec.toNat_ofNat]; omega
  exact nz3 hp hL hD hae hk h2 (by omega) h33 (by omega) ha0top ha08 hlowlen hN0 hN hc0 hc1' hQ2 hA4
    (PostRel.trans hpr hpr2 (fun b hb => by simp at hb)) hfresh (fun h => hfresh2 (List.mem_cons_of_mem _ h))
    hqt hq2t hsave4
    (fun k hk => by
      have hx : (BitVec.ofNat 64 q + BitVec.ofNat 64 (16 * k)).toNat = q + 16 * k := by
        rw [toNat_add_lt (by rw [hq64]; omega), hq64]
      exact EAtH.keep (fun y h1' h2' => hk0 y (by omega) (by omega)) (hcopy k hk) (by omega))
    hcp (by rw [hv0']; exact hval _ hc0)
    (by rw [(hM1 _ hc1').1, (hM1 _ hc1').2]; exact hval _ hc1') hfr4 hret4_15 (hw.after (hcode4.trans hcode.symm))
    hcode4


/-- **`nz2` at any register file holding label 51's values.** -/
theorem nz2_of (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    {needM needB : Nat} (hn : 144 + needM ≤ need) (hnB : 144 + needB ≤ need) (hae : env.alloc = AllocEnv.image)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hM : MemcpyGH env p L.memcpy.idx needM)
    (hH : HaltH env p L.halt.idx) (hB : AbortsH env p L.panicBoundsCheck.idx needB)
    {live : List Hole} {τ : Nat} {low mem : List E} {bm : List Hole} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧
      (¬ Room env.alloc τ (tryMapP regs m) ∨ TryMapFail mem live [] τ regs m) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsTH.post env
      (fun regs m r' m' => HeapPost env.alloc live [] τ (tryMapP regs m)
        (TryMapPost low mem bm live [] τ regs m r' m') m')
      (HeapW env live [] TryMapOut) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (_h1 : regs .x1 = ret) (h2 : regs .x2 = top) (h3 : env.stackLimit.toNat + need ≤ top.toNat)
    (h33 : top.toNat % 16 = 0) (hP : TryMapPre low mem bm live [] τ regs m)
    (hc1 : regs .x11 < m.getMem (mref regs m + 16#64)) (hN0 : lowLen regs m ≠ 0)
    {g' : LHeap} {q : Nat} {R : Reg → Word} {M : MachineState}
    (hpr : PostRel live [] τ (alignSize (16 * lowLen regs m)) (⟨q, alignSize (16 * lowLen regs m)⟩ :: live))
    (hAt : AllocAt env.alloc M g' (⟨q, alignSize (16 * lowLen regs m)⟩ :: live))
    (hhi : g'.list.hi ≤ τ + alignSize (16 * lowLen regs m))
    (hfresh : (⟨q, alignSize (16 * lowLen regs m)⟩ : Hole) ∉ live)
    (hqb : env.alloc.bottom ≤ q) (hqt : q + alignSize (16 * lowLen regs m) ≤ env.alloc.top) (hq8 : q % 8 = 0)
    (hsave : ∀ y : Word, top.toNat - 104 ≤ y.toNat → y.toNat < top.toNat →
      M.getMem y = (mem1 m top ret regs).getMem y)
    (hv0 : M.getMem (top + 18446744073709551480#64) = m.getMem (mptr regs m + regs .x11 <<< 4))
    (hcopy : ∀ k (h : k < low.length), EAtH M (BitVec.ofNat 64 q + BitVec.ofNat 64 (16 * k)) (Model.limbs low[k]))
    (hfr : FrameW (HeapW env live [] TryMapOut regs m) m M) (hst : env.Static M) (hw : WindowsH env top M)
    (hcode : M.code = m.code) 
    (hR2 : R .x2 = top + 18446744073709551472#64) (hR8 : R .x8 = regs .x11) (hR9 : R .x9 = regs .x12)
    (hR18 : R .x18 = regs .x10) (hR19 : R .x19 = m.getMem (regs .x13 + 8#64))
    (hR20 : R .x20 = m.getMem (regs .x13 + 16#64) <<< 4) (hR21 : R .x21 = BitVec.ofNat 64 q)
    (hR22 : R .x22 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64) (hR23 : R .x23 = m.getMem (regs .x13 + 16#64))
    (hR24 : R .x24 = mref regs m) (hR25 : R .x25 = m.getMem (mptr regs m + regs .x11 <<< 4 + 8#64))
    (hR27 : R .x27 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩ := by
  have e : R = R2 L R regs m top (BitVec.ofNat 64 q) := by
    unfold R2
    rw [← hR25, ← hR20, ← hR22, ← hR2, ← hR8, ← hR9, ← hR18, ← hR19, ← hR21, ← hR23, ← hR24,
      ← hR27]
    exact Tactic.rf_eta R
  rw [e]
  exact nz2 hp hL hD hn hnB hae hF hM hH hB hstop hk _h1 h2 h3 h33 hP hc1 hN0 hpr hAt hhi hfresh hqb hqt hq8 hsave hv0
    hcopy hfr hst hw hcode

end Rv64mc.ProofF.Bus.TryMap
