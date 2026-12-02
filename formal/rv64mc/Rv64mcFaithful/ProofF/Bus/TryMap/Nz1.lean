/-
  Rv64mcFaithful.ProofF.Bus.TryMap.Nz1

  **`try_map` with closure 1, from label 27 (pc 54) to label 51 (pc 102)** (wave B1b): a nonempty `memory_low`; column
  0's low limb saved at `sp + 8`, the first copy (`allocate_first_fit`, `halt` on `Err`, `used` raised, `memcpy`),
  then `nz2_of`.
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Mem
import Rv64mcFaithful.ProofF.Bus.TryMap.Nz2

namespace Rv64mc.ProofF.Bus.TryMap

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffW AffPost)
open Rv64mc.ProofF.Bus.Claim (SliceAt)
open Rv64mc.GenF.Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3 (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat}

set_option maxHeartbeats 540000 in -- one executor run to label 51, the first allocation's sites
set_option rv_sym.heap true in
theorem nz1 (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    {needM needB : Nat} (hn : 144 + needM ≤ need) (hnB : 144 + needB ≤ need) (hae : env.alloc = AllocEnv.image)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hM : MemcpyGH env p L.memcpy.idx needM)
    (hH : HaltH env p L.halt.idx) (hB : AbortsH env p L.panicBoundsCheck.idx needB)
    {g : LHeap} {live : List Hole} {τ : Nat} {low mem : List E} {bm : List Hole} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧
      (¬ Room env.alloc τ (tryMapP regs m) ∨ TryMapFail mem live [] τ regs m) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsTH.post env
      (fun regs m r' m' => HeapPost env.alloc live [] τ (tryMapP regs m)
        (TryMapPost low mem bm live [] τ regs m r' m') m')
      (HeapW env live [] TryMapOut) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (h1 : regs .x1 = ret) (h2 : regs .x2 = top) (h3 : env.stackLimit.toNat + need ≤ top.toNat)
    (h4 : env.Static m) (h33 : top.toNat % 16 = 0) (hw : WindowsH env top m)
    (hP : TryMapPre low mem bm live [] τ regs m) (hA : AllocAt env.alloc m g live) (hτ : g.list.hi ≤ τ)
    (hc1 : regs .x11 < m.getMem (mref regs m + 16#64)) (hn0w : ¬ m.getMem (regs .x13 + 16#64) = 0#64) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 54, ret, top⟩ :: rest, R1 regs m top ret, mem1 m top ret regs⟩ := by
  have hO := offs_of_image hae
  have hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans hD
  obtain ⟨i1, i2, i3, i4, -, i6, -, -, -, -, i11, i12⟩ := imgFacts hae
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have eA8 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = env.alloc.heap + 8 := by rw [hA8, i1]; rfl
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hw.winFacts
  have hP0 := hP
  obtain ⟨-, hx2a0, ha0top, ha08, h13lo, h13hi, h13al, h13ap, hSl, hmlo, hmhi, hmal, hmap, hEV, hbm⟩ := hP
  obtain ⟨hlowlen, hsl, hlowel⟩ := hSl
  have hN0 : lowLen regs m ≠ 0 := fun h => hn0w (BitVec.eq_of_toNat_eq (by simpa [lowLen] using h))
  obtain ⟨hlp8, bL, hbL, hbL1, hbL2⟩ := hsl.resolve_left hN0
  clear hsl
  have hbLt : bL.addr + bL.size ≤ env.alloc.top := by
    have := (hA.1.2.2.1.block bL hbL).2.2.2.2; rw [hA.1.2.1] at this; simpa only [Hole.stop] using this
  have hbLb : env.alloc.bottom ≤ bL.addr := by
    have := (hA.1.2.2.1.block bL hbL).2.2.2.1; rw [hA.1.1] at this; exact this
  have hN : (m.getMem (regs .x13 + 16#64)).toNat < 2 ^ 27 := by unfold lowLen at hbL2; omega
  have hsh : (m.getMem (regs .x13 + 16#64) <<< 4).toNat = 16 * lowLen regs m := shl4 (by omega)
  have e104 : (top + 18446744073709551512#64).toNat = top.toNat - 104 := toNat_neg rfl (by omega)
  have e112 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := toNat_neg rfl (by omega)
  have e120 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := toNat_neg rfl (by omega)
  have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have e136 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := toNat_neg rfl (by omega)
  have e144 : (top + 18446744073709551472#64).toNat = top.toNat - 144 := toNat_neg rfl (by omega)
  have hMA : AllocAt env.alloc ((mem1 m top ret regs).setMem (top + 18446744073709551480#64)
      ((mem1 m top ret regs).getMem (mptr regs m + regs .x11 <<< 4))) g live :=
    allocAt_keep hA ((mem1_frame (env := env) (by omega)).setMem (a := top + 18446744073709551480#64)
      ⟨by omega, by omega⟩) fun a ha => ⟨by omega, by omega⟩
  unfold R1 mem1
  rv_symTH hp stop [102] with [hL] using [hF g.list.holes, hM, hH, hB]
  -- `allocate_first_fit`'s precondition
  · have := hMA.2.2.2.2.2.2
    rw [i3, i4, i6] at this
    rw [eA8, show env.alloc.heap + 8 + 8 = env.alloc.heap + 16 by omega]; exact this
  · intro h hh
    have := (holesOk_of_canon hA.1.2.2.1).1 h hh
    rw [hA.1.1, hA.1.2.1] at this; exact this
  · exact (holesOk_of_canon hA.1.2.2.1).2
  · exact ⟨1, rfl⟩
  · rw [hsh]; simp only [BitVec.toNat_ofNat]; omega
  all_goals
    have hpost : AffPost g.list.holes (affR1 L top (m.getMem (regs .x13 + 16#64)))
        ((mem1 m top ret regs).setMem (top + 18446744073709551480#64)
          ((mem1 m top ret regs).getMem (mptr regs m + regs .x11 <<< 4))) r1 m1 := by
      unfold AffPost affR1; exact hret1_16
  all_goals
    have hfr : FrameW (AffW g.list.holes (affR1 L top (m.getMem (regs .x13 + 16#64)))
        ((mem1 m top ret regs).setMem (top + 18446744073709551480#64)
          ((mem1 m top ret regs).getMem (mptr regs m + regs .x11 <<< 4))))
        ((mem1 m top ret regs).setMem (top + 18446744073709551480#64)
          ((mem1 m top ret regs).getMem (mptr regs m + regs .x11 <<< 4))) m1 := hret1_14
  all_goals
    have hs8 : (top + 18446744073709551496#64).toNat = (top + 18446744073709551488#64).toNat + 8 := by
      rw [e120, e128]; omega
  -- `Err`: no room for the first copy
  · have hn := alloc_site_err (regs := affR1 L top (m.getMem (regs .x13 + 16#64)))
      (s8 := top + 18446744073709551496#64) ⟨1, rfl⟩ hpost hs8 hc
    have := galloc_none_not_room hA.1 hτ ⟨1, rfl⟩ hn
    simp only [affR1, hsh] at this
    refine .inl (not_room_mono this ?_)
    simp only [tryMapP, hN0, ite_false]; omega
  -- `Ok`: the first copy's block, the allocator after `used +=`
  all_goals
    obtain ⟨q, g', hg, hq, hAt, hfresh, hhi, ⟨hqb, hqt, hq8⟩, hst⟩ := alloc_site (r' := r1)
      (sp := top + 18446744073709551512#64) (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
      (s := top + 18446744073709551504#64) (regs := affR1 L top (m.getMem (regs .x13 + 16#64))) hO hMA hτ eA8
      (by show _ ≤ (top + 18446744073709551488#64).toNat; rw [e128]; omega)
      (by show (top + 18446744073709551488#64).toNat + 24 ≤ (top + 18446744073709551512#64).toNat
          rw [e128, e104]; omega)
      ⟨1, rfl⟩ hfr hpost hs8 hc eA
      (by show (top + 18446744073709551504#64).toNat = (top + 18446744073709551488#64).toNat + 16
          rw [e112, e128]; omega) rfl
  all_goals simp only [affR1, hsh] at hg hq hAt hfresh hhi hqb hqt
  all_goals have hal := le_alignSize (16 * lowLen regs m)
  all_goals have hdj : Disj ⟨q, alignSize (16 * lowLen regs m)⟩ bL := disj_head hAt.1.2.2.1 hbL
  all_goals simp only [Disj, Hole.stop] at hdj
  -- the first `memcpy`'s precondition
  · rw [hsh]; right
    have e1 : (BitVec.ofNat 64 ((m.getMem (regs .x13 + 8#64)).toNat / 8 * 8)).toNat =
        (m.getMem (regs .x13 + 8#64)).toNat := by
      rw [BitVec.toNat_ofNat]; omega
    exact ⟨inWindow_iff.2 (.inl ⟨by rw [e1]; omega, by rw [e1]; omega⟩), .inl (by omega)⟩
  · rw [hsh, hq]; right; right; exact ⟨by omega, by omega⟩
  · rw [hsh, hq]; omega
  -- the state at label 51, for `nz2_of`
  have hQ0 : m1.getMem (top + 18446744073709551488#64) = BitVec.ofNat 64 q :=
    BitVec.eq_of_toNat_eq (by rw [hq, BitVec.toNat_ofNat]; omega)
  have h2n : (regs .x2).toNat = top.toNat := by rw [h2]
  have hmA : ∀ y : Word, env.alloc.bottom ≤ y.toNat → y.toNat < env.alloc.top →
      (mem1 m top ret regs).getMem y = m.getMem y := fun y h1' h2' =>
    mem1_frame (env := env) (by omega) y fun h => by omega
  replace hEV : EVecAtH m (mref regs m) (mem.map Model.limbs) bm := hEV
  obtain ⟨hmlen, hmpb, hmbuf, hmel⟩ := evec_facts hEV
  simp only [List.length_map] at hmlen hmpb hmbuf hmel
  have hc0 : (regs .x11).toNat < mem.length := by rw [← hmlen]; exact BitVec.lt_def.1 hc1
  obtain ⟨bM, hbM, hbMa, hbMs⟩ := hmbuf.resolve_left (by omega)
  clear hmbuf
  have hbMk := hA.1.2.2.1.block bM (hbm bM hbM)
  rw [hA.1.1, hA.1.2.1] at hbMk
  simp only [Hole.stop] at hbMk
  have hx0 : (m.getMem (mref regs m + 8#64) + regs .x11 <<< 4).toNat =
      (m.getMem (mref regs m + 8#64)).toNat + 16 * (regs .x11).toNat := by
    rw [BitVec.toNat_add, shl4 (by omega)]; omega
  have hbMa' : bM.addr = (m.getMem (mref regs m + 8#64)).toNat := hbMa
  have f8 : (top + 18446744073709551488#64 + (8 : Word)).toNat = top.toNat - 120 := by
    rw [BitVec.toNat_add, e128, show (8 : Word).toNat = 8 from rfl]; omega
  have f16 : (top + 18446744073709551488#64 + (16 : Word)).toNat = top.toNat - 112 := by
    rw [BitVec.toNat_add, e128, show (16 : Word).toNat = 16 from rfl]; omega
  have fA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64 + (8 : Word)).toNat = env.alloc.heap + 16 := by
    rw [BitVec.toNat_add, eA8, show (8 : Word).toNat = 8 from rfl, i1]
  have hW3 : ∀ a : Word, StackW env (top + 18446744073709551472#64) (fun a =>
      (m1.getMem (top + 18446744073709551488#64)).toNat / 8 * 8 ≤ a.toNat ∧
        a.toNat < (m1.getMem (top + 18446744073709551488#64)).toNat +
          (m.getMem (regs .x13 + 16#64) <<< 4).toNat) a →
      (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 144) ∨
        (q ≤ a.toNat ∧ a.toNat < q + alignSize (16 * lowLen regs m)) := by
    rintro a (h | h)
    · rw [e144] at h; exact .inl h
    · rw [hq, hsh] at h; exact .inr ⟨by omega, by omega⟩
  have hsave3 : ∀ y : Word, top.toNat - 104 ≤ y.toNat → y.toNat < top.toNat →
      m3.getMem y = (mem1 m top ret regs).getMem y := by
    intro y hy1 hy2
    rw [hret3_14 y fun h => by rcases hW3 y h with h | h <;> omega]
    rw [hst y (by
      rintro (h | h | h | ⟨h1', h2', -⟩)
      · rw [e104] at h; omega
      · exact h
      · omega
      · omega)]
    exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e136]; omega))
  have hv03 : m3.getMem (top + 18446744073709551480#64) = m.getMem (mptr regs m + regs .x11 <<< 4) := by
    rw [hret3_14 _ fun h => by rcases hW3 _ h with h | h <;> rw [e136] at h <;> omega,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e136, eA]; omega)),
      hfr _ (by
        rintro (h | h | h | h | ⟨g0, hg0, hgm⟩)
        · simp only [affR1] at h; have := congrArg BitVec.toNat h; rw [e136, e128] at this; omega
        · simp only [affR1] at h; have := congrArg BitVec.toNat h
          rw [f8, e136] at this; omega
        · simp only [affR1] at h; have := congrArg BitVec.toNat h
          rw [f16, e136] at this; omega
        · simp only [affR1] at h; have := congrArg BitVec.toNat h
          rw [fA, e136] at this; omega
        · have := hole_free hA.1 hg0 hgm; rw [e136] at this; omega),
      MachineState.getMem_setMem_eq]
    exact hmA _ (by rw [hx0]; omega) (by rw [hx0]; omega)
  have hsrc : ∀ k (h : k < low.length), EAtH (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
      (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) + m1.getMem (top + 18446744073709551504#64)))
      (m.getMem (regs .x13 + 8#64) + BitVec.ofNat 64 (16 * k)) (Model.limbs low[k]) := fun k hk => by
    have hx : (m.getMem (regs .x13 + 8#64) + BitVec.ofNat 64 (16 * k)).toNat =
        (m.getMem (regs .x13 + 8#64)).toNat + 16 * k := toNat_add_lt (by omega)
    refine EAtH.keep (fun y h1' h2' => ?_) (hlowel k hk) (by omega)
    rw [hst y ?_]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e136]; omega))]
      exact hmA y (by omega) (by omega)
    rintro (h | h | h | ⟨-, -, h⟩)
    · omega
    · exact h
    · omega
    · exact h ⟨bL, hbL, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩
  have hcp := copy_elems (mS := m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
      (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) + m1.getMem (top + 18446744073709551504#64))) (mD := m3)
    (pt := low) (by rw [hq]; omega) hlp8 (by rw [hq]; omega) (by omega)
    (fun j hj => hret3_16 j (by rw [hsh]; omega)) hsrc
  rw [hQ0] at hcp
  have hfr3 : FrameW (HeapW env live [] TryMapOut regs m) m m3 := fun a ha => by
    have hns : ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) := fun h =>
      ha (HeapW.stack h.1 (by rw [h2]; exact h.2))
    have h3' : ¬ StackW env (top + 18446744073709551472#64) (fun a =>
        (m1.getMem (top + 18446744073709551488#64)).toNat / 8 * 8 ≤ a.toNat ∧
          a.toNat < (m1.getMem (top + 18446744073709551488#64)).toNat +
            (m.getMem (regs .x13 + 16#64) <<< 4).toNat) a := fun h => by
      rcases hW3 a h with h | h
      · exact hns ⟨h.1, by omega⟩
      · refine ha (HeapW.free (by omega) (by omega) fun b' hb' hm => ?_)
        have := disj_head hAt.1.2.2.1 hb'
        simp only [Disj, Hole.stop, Hole.Mem] at this hm; omega
    have h2' : ¬ StepW env live (top + 18446744073709551512#64) a :=
      fun h => ha (StepW.heapW h (fun b hb _ => hb) (by rw [h2, e104]; omega))
    rw [hret3_14 a h3', hst a h2', MachineState.getMem_setMem_ne (fun h => hns (by
      subst h; rw [e136]; omega))]
    exact mem1_frame (env := env) (by omega) a hns
  have hAt3 : AllocAt env.alloc m3 g' (⟨q, alignSize (16 * lowLen regs m)⟩ :: live) :=
    allocAt_keep' hAt hret3_14 fun a hw' => by
      rcases hW3 a hw' with h | h
      · exact ⟨by omega, fun g0 hg0 hm => by have := hole_free hAt.1 hg0 hm; omega⟩
      · refine ⟨by omega, fun g0 hg0 hm => ?_⟩
        exact (hole_free hAt.1 hg0 hm).2.2 _ (List.mem_cons_self ..) ⟨h.1, h.2⟩
  have hcode3 : m3.code = m.code := by
    rw [hret3_18, MachineState.code_setMem, hret1_17]; simp only [MachineState.code_setMem]
  exact nz2_of hp hL hD hn hnB hae hF hM hH hB hstop hk h1 h2 h3 h33 hP0 hc1 hN0
    (ghost_alloc_fresh (own := []) hA.1 hτ ⟨1, rfl⟩ hg).2.1 hAt3 hhi hfresh hqb hqt hq8 hsave3 hv03 hcp hfr3
    hret3_15 (hw.after hcode3) hcode3 rfl rfl rfl rfl
    rfl rfl hQ0 rfl rfl rfl
    (hmA _ (by rw [toNat_add_lt (by rw [hx0]; omega), hx0]; omega)
      (by rw [toNat_add_lt (by rw [hx0]; omega), hx0]; omega)) rfl

end Rv64mc.ProofF.Bus.TryMap
