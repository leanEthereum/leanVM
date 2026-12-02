/-
  Rv64mcFaithful.ProofF.Whir.SubspaceRoots.Grow

  `subspace_roots`' `roots.push`'s capacity check (index 984, `MovedI i`): where the roots' buffer is full,
  `RawVec<K>::grow_one` on the header at `sp + 0x138` (`GrowOneSpecT`, its model step exact), the roots copied to the
  new buffer; to the push (index 280, `PushI i`). It stops only where the grow fails, and then there is no `Room`
  for the function's peak.

  ## Main results

  * `grow`
-/

import Rv64mcFaithful.ProofF.Whir.SubspaceRoots.Tail

namespace Rv64mc.ProofF.Whir.SubspaceRoots

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.GenF.Verifier.Whir.SubspaceRoots (Link tmpl)
open Rv64mc.ProofF.Whir.SubspaceAt (total_upd ofNat_inj live_in_heap le_alignSize subK)

theorem alignSize_le (s : Nat) : alignSize s ≤ s + 24 := by
  unfold alignSize alignUp minSize; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
set_option rv_sym.heap true in
theorem grow {env : EnvH} (hae : env.alloc = AllocEnv.image) {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}
    (hp : p[i]? = some (tmpl L)) (hL : GenF.Verifier.Whir.SubspaceRoots.Link.WF p L) {needG : Nat}
    (hG : Rv64mc.ProofF.Alloc.Hyps.GrowOneSpecT env 8 8 p L.growOne.idx needG)
    {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hW : WindowsH env (regs .x2) m)
    (hlim : env.stackLimit.toNat + 0x1d0 + needG ≤ (regs .x2).toNat) (hal : (regs .x2).toNat % 16 = 0) {k : Nat}
    (hstop : ∀ fr st r' m', r' .x10 = 2 → ¬ Room env.alloc τ (Rv64mc.ProofF.Whir.rootsP regs m) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hpush : ∀ R M, PushI env L live τ regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 280, ret, regs .x2⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hI : MovedI env L live τ regs m k R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 984, ret, regs .x2⟩ :: rest, R, M⟩ := by
  obtain ⟨rcap, rp, lp, g, X, w0, w1, w2, w3, w4, w5, hk, hF, hS, hcode, hRW, hLW, hr1, hr2, hH, hn28, hrp8, hlp8,
    h2, h9, h22, h23, h19, h21, h18, h27, h26, h8, hmem⟩ := hI
  have hmem0 := hmem
  simp only [spR, itC, itcList, outC, outList, stores, tmpL] at h2 hmem
  obtain ⟨hA, hrf, hlf, hhi⟩ := hH
  have htop := hW.heapEnd_le
  have hbot := hW.heap_ge
  have hsl := hW.stackLimit_ge
  have hl := env.layout
  have hlim' : env.stackLimit.toNat + 0x1d0 ≤ (regs .x2).toNat := by omega
  have hd := hG hae g (⟨rp.toNat, alignSize (8 * rcap)⟩ :: ⟨lp.toNat, alignSize (8 * (regs .x11).toNat)⟩ :: live)
  have hR := And.intro h2 (And.intro h9 (And.intro h22 (And.intro h23 (And.intro h19 (And.intro h21 (And.intro h18
    (And.intro h27 (And.intro h26 h8))))))))
  rv_introT hR
  rv_symTH hp stop [280] with [hL, hlim'] using [hd]
  all_goals
    have hrc : rcap < 2 ^ 30 := by omega
    have hsp : (regs .x2 + 0xfffffffffffffe30#64).toNat = (regs .x2).toNat - 0x1d0 := subK rfl (by omega)
    have t68 : (regs .x2 + 0xffffffffffffff68#64).toNat = (regs .x2).toNat - 0x98 := subK rfl (by omega)
    have t70 : (regs .x2 + 0xffffffffffffff70#64).toNat = (regs .x2).toNat - 0x90 := subK rfl (by omega)
    have hcv : M.getMem (regs .x2 + 0xffffffffffffff68#64) = BitVec.ofNat 64 rcap := by
      rw [hmem0 _ (spR_le (by omega) (by decide))]
      simp [stores_getO, itC, outC, outList, itcList, tmpL, lookupO]
    have hpv : M.getMem (regs .x2 + 0xffffffffffffff70#64) = rp := by
      rw [hmem0 _ (spR_le (by omega) (by decide))]
      simp [stores_getO, itC, outC, outList, itcList, tmpL, lookupO]
    have hcapv : memNat M (regs .x2 + 0xffffffffffffff68#64).toNat = rcap := by
      rw [memNat_word rfl, hcv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hptrv : memNat M ((regs .x2 + 0xffffffffffffff68#64).toNat + 8) = rp.toNat := by
      rw [memNat_word (a := regs .x2 + 0xffffffffffffff70#64) (by omega), hpv]
  · -- room in the buffer: no growth
    have hne : k + 1 ≠ rcap := fun e => hc (by rw [e])
    refine hpush _ _ ⟨rcap, rp, lp, g, X, BitVec.ofNat 64 rcap, rp, w0, w1, w2, w3, w4, w5, hk, hF, hS, hcode, hRW,
      hLW, by omega, by omega, ⟨hA, hrf, hlf, hhi⟩, hn28, hrp8, hlp8, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, fun a ha => (hmem0 a ha).trans (stores_self _ (fun q hq => ?_) a).symm⟩
    simp only [hdrL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp [stores_getO, itC, outC, outList, itcList, tmpL, lookupO]
  · exact hA.1.2.2.1
  · exact hA.2.2.2.2.2.2
  · exact ⟨1, rfl⟩
  · have := hW.top_le
    left
    rw [hsp, t68]
    omega
  · simp only [Alloc.Hyps.hdrCap, Alloc.Hyps.hdrPtr, updReg_apply, Tactic.rf_get_x10, reduceCtorEq, ite_false,
      hcapv, hptrv]
    intro b hb
    simp only [Alloc.Hyps.oldBlocks, show rcap ≠ 0 by omega, ite_false, List.mem_singleton] at hb
    subst hb
    exact List.mem_cons_self ..
  · intro fr st r' m' hS' hacc
    obtain ⟨h2', hov⟩ := hS'
    simp only [Alloc.Hyps.hdrCap, Alloc.Hyps.hdrPtr, updReg_apply, Tactic.rf_get_x10, reduceCtorEq, ite_false,
      hcapv, hptrv] at hov
    refine hstop fr st r' m' h2' (fun hroom => ?_) hacc
    have hn1 : k + 1 = rcap := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact this
    rcases hov with hov | hov
    · unfold Alloc.Hyps.GrowOvf at hov; omega
    · have h1 := alignSize_le (8 * (regs .x11).toNat)
      have h2 := alignSize_le (8 * max (2 * rcap) 4)
      obtain ⟨r, hr⟩ := Alloc.Hyps.growStep_some (own := ⟨rp.toNat, alignSize (8 * rcap)⟩ ::
        ⟨lp.toNat, alignSize (8 * (regs .x11).toNat)⟩ :: live) (newCap := max (2 * rcap) 4) (cap := rcap)
        (ptr := rp.toNat) (al := 8) (sz := 8) hA.1 hhi ⟨1, rfl⟩
        (fun b hb => hb) (fun b hb => by
          simp only [Alloc.Hyps.oldBlocks, show rcap ≠ 0 by omega, ite_false, List.mem_singleton] at hb
          subst hb; exact List.mem_cons_self ..)
        (by unfold Room at hroom ⊢; unfold Rv64mc.ProofF.Whir.rootsP at hroom; omega)
      rw [hr] at hov
      exact absurd hov (by simp)
  -- the roots' buffer full: grown
  have hn1 : k + 1 = rcap := by
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact this
  simp only [Alloc.Hyps.GrowW, HeapW, Alloc.Hyps.hdrCap, Alloc.Hyps.hdrPtr, updReg_apply, Tactic.rf_get_x2,
    Tactic.rf_get_x10, reduceCtorEq, ite_false, hcapv, hptrv] at hret1_14 hret1_17
  have hr0 : rcap ≠ 0 := by omega
  have hold : ∀ b ∈ Alloc.Hyps.oldBlocks rcap rp.toNat 8, b ∈ (⟨rp.toNat, alignSize (8 * rcap)⟩ ::
      ⟨lp.toNat, alignSize (8 * (regs .x11).toNat)⟩ :: live : List Hole) := fun b hb => by
    simp only [Alloc.Hyps.oldBlocks, hr0, ite_false, List.mem_singleton] at hb
    rw [hb]; exact List.mem_cons_self ..
  have hob : Alloc.Hyps.oldBlocks rcap rp.toNat 8 = [⟨rp.toNat, alignSize (8 * rcap)⟩] := by
    simp [Alloc.Hyps.oldBlocks, hr0]
  rw [hob] at hret1_14
  rcases hgs : Alloc.Hyps.growStep g rcap rp.toNat (max (2 * rcap) 4) 8 8 with _ | ⟨q, h'⟩
  · simp only [hgs] at hret1_17
  simp only [hgs] at hret1_17
  obtain ⟨hnc, hq, hAM, hcp⟩ := hret1_17
  obtain ⟨hgo, -, hnot⟩ := Alloc.Hyps.growStep_post (own := ⟨rp.toNat, alignSize (8 * rcap)⟩ ::
    ⟨lp.toNat, alignSize (8 * (regs .x11).toNat)⟩ :: live) (τ := g.list.hi) hA.1 le_rfl ⟨1, rfl⟩ (fun _ hb => hb)
    hold hgs
  have hhi' := growStep_hi hA.1 ⟨1, rfl⟩ hold hgs
  have hnew : (⟨q, alignSize (8 * max (2 * rcap) 4)⟩ : Hole) ≠ ⟨rp.toNat, alignSize (8 * rcap)⟩ :=
    fun e => hnot (e ▸ List.mem_cons_self ..)
  have hlv : Alloc.Hyps.growLive (⟨rp.toNat, alignSize (8 * rcap)⟩ ::
      ⟨lp.toNat, alignSize (8 * (regs .x11).toNat)⟩ :: live) rcap rp.toNat 8 q (max (2 * rcap) 4) =
      ⟨q, alignSize (8 * max (2 * rcap) 4)⟩ :: ⟨lp.toNat, alignSize (8 * (regs .x11).toNat)⟩ :: live := by
    simp only [Alloc.Hyps.growLive, hr0, ite_false]
    rw [List.erase_cons_tail (by simpa using hnew), List.erase_cons_head]
  rw [hlv] at hgo
  have A2 : AllocAt env.alloc m1 h' (⟨q, alignSize (8 * max (2 * rcap) 4)⟩ ::
      ⟨lp.toNat, alignSize (8 * (regs .x11).toNat)⟩ :: live) := ⟨hgo, hAM⟩
  have hqb := A2.1.2.2.1.block _ (List.mem_cons_self ..)
  rw [A2.1.2.1] at hqb
  simp only [Hole.stop] at hqb
  have hq8 : q % 8 = 0 := Nat.mod_eq_zero_of_dvd hqb.2.1
  have hqv : (BitVec.ofNat 64 q).toNat = q := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrh := live_in_heap hA (List.mem_cons_self ..)
  have hlh := live_in_heap hA (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [Hole.stop] at hrh hlh
  have hrb := le_alignSize (8 * rcap)
  have hlb := le_alignSize (8 * (regs .x11).toNat)
  have hd := (List.pairwise_append.1 hA.1.2.2.1.disj).2.1
  have hrl : Disj ⟨rp.toNat, alignSize (8 * rcap)⟩ ⟨lp.toNat, alignSize (8 * (regs .x11).toNat)⟩ :=
    (List.pairwise_cons.1 hd).1 _ (List.mem_cons_self ..)
  simp only [Disj, Hole.stop] at hrl
  have t8 : (regs .x2 + 0xffffffffffffff68#64 + 8#64).toNat = (regs .x2 + 0xffffffffffffff68#64).toNat + 8 := by
    rw [BitVec.toNat_add, t68]; simp only [BitVec.toNat_ofNat]; omega
  have hW' : ∀ a, MayWriteH env.stackLimit env.alloc (⟨rp.toNat, alignSize (8 * rcap)⟩ ::
      ⟨lp.toNat, alignSize (8 * (regs .x11).toNat)⟩ :: live) [⟨rp.toNat, alignSize (8 * rcap)⟩]
      (regs .x2 + 0xfffffffffffffe30#64)
      (fun a => a = regs .x2 + 0xffffffffffffff68#64 ∨ a = regs .x2 + 0xffffffffffffff68#64 + 8) a →
      HeapW env live [] (SretOut GenF.Layouts.Vec.byteSize) regs m a := fun a h =>
    grow_heapW hrf (by omega) (by omega) (by omega) t8 h
  have hkeepL : ∀ a : Word, lp.toNat ≤ a.toNat → a.toNat < lp.toNat + alignSize (8 * (regs .x11).toNat) →
      m1.getMem a = M.getMem a := fun a h1 h2 => hret1_14 a fun h => by
    have := hW.alloc_ge
    have t8' : (regs .x2 + 0xffffffffffffff68#64 + 8).toNat = (regs .x2 + 0xffffffffffffff68#64).toNat + 8 := t8
    rcases h with ⟨h3, h4⟩ | (rfl | rfl) | h | ⟨-, -, h3⟩
    · omega
    · omega
    · omega
    · omega
    · refine h3 ⟨⟨lp.toNat, alignSize (8 * (regs .x11).toNat)⟩, List.mem_cons_of_mem _ (List.mem_cons_self ..),
        fun hb => ?_, by simp only [Hole.Mem, Hole.stop]; omega⟩
      simp only [List.mem_singleton, Hole.mk.injEq] at hb
      omega
  have hmc : max (2 * rcap) 4 ≤ max 4 (2 * (k + 1)) := by omega
  have hRH : RootsH env live τ (regs .x11).toNat (max (2 * rcap) 4) (BitVec.ofNat 64 q) lp h' m1 := by
    refine ⟨?_, ?_, hlf, ?_⟩
    · rw [hqv]; exact A2
    · rw [hqv]; exact fun h => hnot (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    · have := alignSize_eight (x := max (2 * rcap) 4) (by omega)
      omega
  refine hpush _ _ ⟨max (2 * rcap) 4, BitVec.ofNat 64 q, lp, h', X, BitVec.ofNat 64 rcap, rp, w0, w1, w2, w3, w4, w5,
    hk, hF.trans (fun a h => hret1_14 a fun h' => h (hW' a h')) fun a h => h, hret1_15, hret1_18.trans hcode,
    fun j hj => ?_, fun j hj => ?_, by omega, hmc, hRH, hn28, by rw [hqv]; exact hq8, hlp8, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩
  · have hl1 := (st_len (regs .x11).toNat k).1
    rw [copied_word hcp hq8 hrp8 (by omega) (by omega) (by omega)]
    exact hRW j hj
  · have hl2 := (st_len (regs .x11).toNat (k + 1)).2
    obtain ⟨el, -⟩ := heap_word hA (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (j := j) (by omega)
    rw [hkeepL _ (by omega) (by omega)]
    exact hLW j hj
  rotate_right
  · have e70 : regs .x2 + 0xffffffffffffff68#64 + 8 = regs .x2 + 0xffffffffffffff70#64 := by
      rw [BitVec.add_assoc]; rfl
    by_cases h68 : a = regs .x2 + 0xffffffffffffff68#64
    · subst h68
      have : (m1.getMem (regs .x2 + 0xffffffffffffff68#64)).toNat = max (2 * rcap) 4 := by
        rw [← memNat_word rfl]; exact hnc
      rw [show m1.getMem (regs .x2 + 0xffffffffffffff68#64) = BitVec.ofNat 64 (max (2 * rcap) 4) by
        apply BitVec.eq_of_toNat_eq; rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]]
      simp [stores_getO, hdrL, lookupO]
    by_cases h70 : a = regs .x2 + 0xffffffffffffff70#64
    · subst h70
      have : (m1.getMem (regs .x2 + 0xffffffffffffff70#64)).toNat = q := by
        rw [← memNat_word (a := regs .x2 + 0xffffffffffffff70#64)
          (x := (regs .x2 + 0xffffffffffffff68#64).toNat + 8) (by rw [t70, t68]; omega)]; exact hq
      rw [show m1.getMem (regs .x2 + 0xffffffffffffff70#64) = BitVec.ofNat 64 q by
        apply BitVec.eq_of_toNat_eq; rw [this, hqv]]
      simp [stores_getO, hdrL, lookupO]
    have hsa : (regs .x2).toNat - 0x1d0 ≤ a.toNat := by rw [← hsp]; exact ha
    rw [stores_get, lookupS_none (fun pp hp => by
      simp only [hdrL, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact h68
      · exact h70), Option.getD_none, ← hmem0 a ha]
    refine hret1_14 a fun h => ?_
    have := hW.alloc_ge
    have hss := env.stat_le_stack
    have hsh := env.alloc_ok.2.2.1
    rcases h with ⟨h3, h4⟩ | (h3 | h3) | h3 | ⟨h3, h4, -⟩
    · omega
    · exact h68 h3
    · exact h70 (h3.trans e70)
    · omega
    · omega
  all_goals simp only [Tactic.rf_get_x2, Tactic.rf_get_x8, Tactic.rf_get_x9, Tactic.rf_get_x18, Tactic.rf_get_x19,
    Tactic.rf_get_x21, Tactic.rf_get_x22, Tactic.rf_get_x23, Tactic.rf_get_x25, Tactic.rf_get_x26, Tactic.rf_get_x27]

end Rv64mc.ProofF.Whir.SubspaceRoots
