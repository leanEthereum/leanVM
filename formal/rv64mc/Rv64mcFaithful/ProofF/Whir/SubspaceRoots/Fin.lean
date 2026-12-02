/-
  Rv64mcFaithful.ProofF.Whir.SubspaceRoots.Fin

  `subspace_roots`' exit (index 998, `ExitI`): the roots' header `(cap, ptr, len)` copied into the result's slot;
  where the layer has a buffer, `HoleList::deallocate` of it (`DeallocSpecTC`) and the inlined `used -= size`
  (`free_step`); to the return (index 1036, `RetI`).

  ## Main results

  * `fin`
-/

import Rv64mcFaithful.ProofF.Whir.SubspaceRoots.Ret
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecForm.Free

namespace Rv64mc.ProofF.Whir.SubspaceRoots

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.GenF.Verifier.Whir.SubspaceRoots (Link tmpl)
open Rv64mc.ProofF.Whir.SubspaceAt (total_upd ofNat_inj live_in_heap le_alignSize subK)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
set_option rv_sym.heap true in
theorem fin {env : EnvH} (hae : env.alloc = AllocEnv.image) {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}
    (hp : p[i]? = some (tmpl L)) (hL : GenF.Verifier.Whir.SubspaceRoots.Link.WF p L)
    (hD : L.d_ALLOCATOR.addr = 0xa0002008#64) {needD : Nat}
    (hDe : Rv64mc.ProofF.Alloc.Deallocate.DeallocSpecTC env p L.deallocate.idx needD)
    {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hW : WindowsH env (regs .x2) m)
    (hlim : env.stackLimit.toNat + 0x1d0 + needD ≤ (regs .x2).toNat) (hal : (regs .x2).toNat % 16 = 0)
    (hslot : SlotH (regs .x2) (regs .x10) GenF.Layouts.Vec.byteSize)
    (hret : ∀ R M, RetI env L live τ regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1036, ret, regs .x2⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hI : ExitI env L live τ regs m R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 998, ret, regs .x2⟩ :: rest, R, M⟩ := by
  obtain ⟨rcap, lc, rp, lp, lbs, g, X, hlc, hF, hS, hcode, hRW, hr1, hr2, hA, hrf, hlf, hhi, hn28, hrp8, h2, h7,
    hmem⟩ := hI
  have hmem0 := hmem
  simp only [spR, outC, outList, stores] at h2 hmem
  obtain ⟨hs8, hs1, hs2⟩ := hslot
  simp only [GenF.Layouts.Vec.byteSize] at hs2
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have hlim' : env.stackLimit.toNat + 0x1d0 ≤ (regs .x2).toNat := by omega
  have hR := And.intro h2 h7
  rv_introT hR
  rv_symTH hp stop [1026, 1036] with [hL, hlim']
  all_goals
    have hl := env.layout
    have hss := env.stat_le_stack
    have hsh := env.alloc_ok.2.2.1
    have htop := hW.heapEnd_le
    have hrbm : (⟨rp.toNat, alignSize (8 * rcap)⟩ : Hole) ∈ (⟨rp.toNat, alignSize (8 * rcap)⟩ :: lbs ++ live) :=
      List.mem_cons_self ..
    have hrh := live_in_heap hA hrbm
    have hrb := le_alignSize (8 * rcap)
    simp only [Hole.stop] at hrh
    have hl1 := (st_len (regs .x11).toNat (regs .x11).toNat).1
    have hrst := hA.1.2.2.1.stop_le_hi hrbm
    have hFs : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < 0xc0000000) M
        (((M.setMem (regs .x10) (BitVec.ofNat 64 rcap)).setMem (regs .x10 + 8#64) rp).setMem (regs .x10 + 16#64)
          (BitVec.ofNat 64 ((regs .x11).toNat + 1))) :=
      (((FrameW.refl _ _).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩
    have hv : KVecAtH (((M.setMem (regs .x10) (BitVec.ofNat 64 rcap)).setMem (regs .x10 + 8#64) rp).setMem
        (regs .x10 + 16#64) (BitVec.ofNat 64 ((regs .x11).toNat + 1))) (regs .x10)
        ((st (regs .x11).toNat (regs .x11).toNat).1.map BF64.toBitVec) [⟨rp.toNat, alignSize (8 * rcap)⟩] := by
      have ne8 : regs .x10 ≠ regs .x10 + 8#64 := fun h => by have := congrArg BitVec.toNat h; omega
      have ne16 : regs .x10 ≠ regs .x10 + 16#64 := fun h => by have := congrArg BitVec.toNat h; omega
      have ne816 : regs .x10 + 8#64 ≠ regs .x10 + 16#64 := fun h => by have := congrArg BitVec.toNat h; omega
      refine kvec_of ?_ ?_ ?_ (fun j hj => ?_) (by simp; omega) (by omega) (by omega) (by omega)
      · rw [MachineState.getMem_setMem_ne ne16, MachineState.getMem_setMem_ne ne8]; simp
      · rw [MachineState.getMem_setMem_ne ne816]; simp
      · simp [hl1]
      · simp only [List.length_map] at hj
        obtain ⟨er, -⟩ := heap_word hA hrbm (j := j) (by omega)
        rw [hFs _ fun h => by have := h.1; rw [er] at this; omega, List.getElem_map]
        exact hRW j hj
  · -- no layer buffer (`n = 0`)
    have hn0 : (regs .x11).toNat = 0 ∧ lc = 0 ∧ lbs = [] := by
      rcases hlc with ⟨h0, rfl, rfl⟩ | h
      · exact absurd hc fun e => by
          have := congrArg BitVec.toNat e
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          simp at this; omega
      · exact h
    obtain ⟨hn0, rfl, rfl⟩ := hn0
    refine hret _ _ ⟨⟨rp.toNat, alignSize (8 * rcap)⟩, g, X, _, lp, _, rp, _, _, _, _, hv,
      allocAt_keep hA hFs fun a ha => ⟨by omega, by omega⟩, hrf, ?_,
      ((hF.setMem (HeapW.out ⟨le_refl _, by simp only [GenF.Layouts.Vec.byteSize]; omega⟩)).setMem
        (HeapW.out ⟨by omega, by simp only [GenF.Layouts.Vec.byteSize]; omega⟩)).setMem
        (HeapW.out ⟨by omega, by simp only [GenF.Layouts.Vec.byteSize]; omega⟩),
      EnvH.static_setMem_stack (EnvH.static_setMem_stack (EnvH.static_setMem_stack hS (by omega)) (by omega))
        (by omega), by simp [hcode], rfl, setMem3_congr hmem0⟩
    have := alignSize_le (8 * 0)
    unfold Rv64mc.ProofF.Whir.rootsP
    simp only [Hole.stop] at hrst ⊢
    omega
  -- the layer's buffer freed
  have hn : 0 < (regs .x11).toNat ∧ lc = (regs .x11).toNat ∧
      lbs = [⟨lp.toNat, alignSize (8 * (regs .x11).toNat)⟩] := by
    rcases hlc with h | ⟨h0, rfl, -⟩
    · exact h
    · exact absurd rfl hc
  obtain ⟨hn0, rfl, rfl⟩ := hn
  have hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans hD
  have hheap : env.alloc.heap = 0xa0002008 := by rw [hae]; rfl
  have hlbm : (⟨lp.toNat, alignSize (8 * (regs .x11).toNat)⟩ : Hole) ∈
      (⟨rp.toNat, alignSize (8 * rcap)⟩ :: [⟨lp.toNat, alignSize (8 * (regs .x11).toNat)⟩] ++ live) := by simp
  have hA1 := allocAt_keep hA hFs fun a ha => ⟨by omega, by omega⟩
  have hpre : Rv64mc.ProofF.Alloc.Deallocate.DeallocPreC env g.list
      (fun r => match r with
        | .x10 => L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64
        | .x11 => lp
        | .x12 => 8#64
        | .x13 => BitVec.ofNat 64 (regs .x11).toNat <<< 3
        | _ => 0)
      (((M.setMem (regs .x10) (BitVec.ofNat 64 rcap)).setMem (regs .x10 + 8#64) rp).setMem (regs .x10 + 16#64)
        (BitVec.ofNat 64 ((regs .x11).toNat + 1))) :=
    Rv64mc.ProofF.Alloc.Deallocate.deallocPreC_of_allocAt hae hA1 hlbm (by rw [hA8, hheap]; rfl) rfl
      (by show alignSize (BitVec.ofNat 64 (regs .x11).toNat <<< 3).toNat = _
          rw [Rv64mc.ProofF.Whir.SubspaceAt.ofNat_shl3 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      ⟨1, rfl⟩
  have hd := hDe g.list
  rv_symTH hp stop [1028] with [hL, hlim'] using [hd]
  all_goals try first
    | exact hpre.2
    | exact hpre.1.1
    | exact hpre.1.2.1
    | exact hpre.1.2.2.1
    | exact hpre.1.2.2.2.2.2.1.1
    | exact hpre.1.2.2.2.2.2.1.2
    | exact hpre.1.2.2.2.2.2.2.2.2.2.1
    | exact hpre.1.2.2.2.2.2.2.2.2.2.2.1
    | exact hpre.1.2.2.2.2.2.2.2.2.2.2.2.1
    | exact hpre.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    | exact hpre.1.2.2.2.2.2.2.2.2.2.2.2.2.2
  · intro fr st r' m' hs' _
    exfalso
    obtain ⟨l₃, hd3, -, -⟩ := Rv64mc.ProofF.Alloc.Hyps.dealloc_allocAt (m' := M) (τ := 0) hA.1 hlbm (fun c h => h)
      (s₀ := 8 * (regs .x11).toNat) rfl
    have h4 : g.list.deallocate lp.toNat (alignSize (BitVec.ofNat 64 (regs .x11).toNat <<< 3).toNat) = none := hs'.2
    rw [Rv64mc.ProofF.Whir.SubspaceAt.ofNat_shl3 (by omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 8 * (regs .x11).toNat < 2 ^ 64 by omega)] at h4
    have : g.list.deallocate lp.toNat (alignSize (8 * (regs .x11).toNat)) = some l₃ := by rw [← hd3]
    rw [this] at h4
    exact absurd h4 (by simp)
  -- after `deallocate`: the frame kept, then `used -= size`
  have hx10 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64 = 0xa0002010#64 := by rw [hA8]; rfl
  obtain ⟨⟨h', hA2⟩, hw⟩ := Rv64mc.ProofF.Drop.VecVecForm.free_step hae hA1 hlbm hx10 rfl
    (by show alignSize (BitVec.ofNat 64 (regs .x11).toNat <<< 3).toNat = _
        rw [Rv64mc.ProofF.Whir.SubspaceAt.ofNat_shl3 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    hret1_14 hret1_16
  have hsp : (regs .x2 + 0xfffffffffffffe30#64).toNat = (regs .x2).toNat - 0x1d0 := subK rfl (by omega)
  have hAlo : (0xa0002008#64 : Word).toNat = 0xa0002008 := rfl
  have hk1 : ∀ a, regs .x2 + 0xfffffffffffffe30#64 ≤ a → m1.getMem a =
      (((M.setMem (regs .x10) (BitVec.ofNat 64 rcap)).setMem (regs .x10 + 8#64) rp).setMem (regs .x10 + 16#64)
        (BitVec.ofNat 64 ((regs .x11).toNat + 1))).getMem a := fun a ha => by
    rw [BitVec.le_def, hsp] at ha
    have hne : a ≠ 0xa0002008#64 := fun e => by rw [e, hAlo] at ha; omega
    by_contra hc'
    have := hw a (by rwa [MachineState.getMem_setMem_ne hne])
    rw [hheap] at this
    have hss := env.stat_le_stack
    rcases this with h | h | h
    · simp only [updReg_apply, Tactic.rf_get_x2, reduceCtorEq, ite_false] at h
      omega
    · omega
    · omega
  rv_symTH hp stop [1036] with [hL, hlim']
  rw [hA8]
  have hrlb : (⟨rp.toNat, alignSize (8 * rcap)⟩ : Hole) ≠ ⟨lp.toNat, alignSize (8 * (regs .x11).toNat)⟩ :=
    fun e => by
      have hd := (List.pairwise_append.1 hA.1.2.2.1.disj).2.1
      have := (List.pairwise_cons.1 hd).1 ⟨lp.toNat, alignSize (8 * (regs .x11).toNat)⟩ (by simp)
      rw [e] at this; simp only [Disj, Hole.stop] at this; have := le_alignSize (8 * (regs .x11).toNat); omega
  have hle : ((⟨rp.toNat, alignSize (8 * rcap)⟩ :: [⟨lp.toNat, alignSize (8 * (regs .x11).toNat)⟩] ++ live :
      List Hole)).erase
      ⟨lp.toNat, alignSize (8 * (regs .x11).toNat)⟩ = ⟨rp.toNat, alignSize (8 * rcap)⟩ :: live := by
    simp only [List.cons_append, List.nil_append]
    rw [List.erase_cons_tail (by simpa using hrlb), List.erase_cons_head]
  rw [hle] at hA2 hw
  have hkM : ∀ a : Word, ((regs .x2).toNat ≤ a.toNat ∨ (rp.toNat ≤ a.toNat ∧ a.toNat < rp.toNat + alignSize (8 * rcap)))
      → (m1.setMem 0xa0002008#64 (m1.getMem 0xa0002008#64 - r1 .x11)).getMem a =
        (((M.setMem (regs .x10) (BitVec.ofNat 64 rcap)).setMem (regs .x10 + 8#64) rp).setMem (regs .x10 + 16#64)
          (BitVec.ofNat 64 ((regs .x11).toNat + 1))).getMem a := fun a ha => by
    by_contra hc'
    have hss := env.stat_le_stack
    rcases hw a hc' with h | h | ⟨h1, h2, h3⟩
    · simp only [updReg_apply, Tactic.rf_get_x2, reduceCtorEq, ite_false] at h
      omega
    · rw [hheap] at h; omega
    · exact h3 _ (List.mem_cons_self ..) (by simp only [Hole.Mem, Hole.stop]; omega)
  refine hret _ _ ⟨⟨rp.toNat, alignSize (8 * rcap)⟩, h', X, BitVec.ofNat 64 (regs .x11).toNat, lp,
    BitVec.ofNat 64 rcap, rp, BitVec.ofNat 64 ((regs .x11).toNat + 1), BitVec.ofNat 64 rcap, rp,
    BitVec.ofNat 64 ((regs .x11).toNat + 1), ?_, hA2, hrf, ?_, ?_, ?_, ?_, rfl, fun a ha => ?_⟩
  · have ne8 : regs .x10 ≠ regs .x10 + 8#64 := fun h => by have := congrArg BitVec.toNat h; omega
    have ne16 : regs .x10 ≠ regs .x10 + 16#64 := fun h => by have := congrArg BitVec.toNat h; omega
    have ne816 : regs .x10 + 8#64 ≠ regs .x10 + 16#64 := fun h => by have := congrArg BitVec.toNat h; omega
    refine kvec_of ?_ ?_ ?_ (fun j hj => ?_) (by simp; omega) (by omega) (by omega) (by omega)
    · rw [hkM _ (.inl (by omega)), MachineState.getMem_setMem_ne ne16, MachineState.getMem_setMem_ne ne8]; simp
    · rw [hkM _ (.inl (by omega)), MachineState.getMem_setMem_ne ne816]; simp
    · rw [hkM _ (.inl (by omega))]; simp [hl1]
    · simp only [List.length_map] at hj
      obtain ⟨er, -⟩ := heap_word hA hrbm (j := j) (by omega)
      rw [hkM _ (.inr (by rw [er]; omega)), hFs _ fun h => by have := h.1; rw [er] at this; omega, List.getElem_map]
      exact hRW j hj
  · have := alignSize_le (8 * (regs .x11).toNat)
    unfold Rv64mc.ProofF.Whir.rootsP
    simp only [Hole.stop] at hrst ⊢
    omega
  · have hF' : FrameW (HeapW env live [] (SretOut GenF.Layouts.Vec.byteSize) regs m) m
        (((M.setMem (regs .x10) (BitVec.ofNat 64 rcap)).setMem (regs .x10 + 8#64) rp).setMem (regs .x10 + 16#64)
          (BitVec.ofNat 64 ((regs .x11).toNat + 1))) :=
      ((hF.setMem (HeapW.out ⟨le_refl _, by simp only [GenF.Layouts.Vec.byteSize]; omega⟩)).setMem
      (HeapW.out ⟨by omega, by simp only [GenF.Layouts.Vec.byteSize]; omega⟩)).setMem
      (HeapW.out ⟨by omega, by simp only [GenF.Layouts.Vec.byteSize]; omega⟩)
    intro a ha
    by_cases he : (m1.setMem 0xa0002008#64 (m1.getMem 0xa0002008#64 - r1 .x11)).getMem a =
        (((M.setMem (regs .x10) (BitVec.ofNat 64 rcap)).setMem (regs .x10 + 8#64) rp).setMem (regs .x10 + 16#64)
          (BitVec.ofNat 64 ((regs .x11).toNat + 1))).getMem a
    · rw [he]; exact hF' a ha
    · exfalso
      apply ha
      rcases hw a he with h | h | ⟨h1, h2, h3⟩
      · simp only [updReg_apply, Tactic.rf_get_x2, reduceCtorEq, ite_false] at h
        exact HeapW.stack h.1 (by omega)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, _, hm⟩ => h3 b (List.mem_cons_of_mem _ hb) hm⟩))
  · have := env.alloc_ok.2.2.2.2
    have h48 : env.alloc.statSize = 48 := by rw [hae]; rfl
    rw [hheap, h48] at this
    exact EnvH.static_setMem hret1_15 (by rw [hAlo]; omega)
  · simp only [MachineState.code_setMem]
    rw [hret1_17]
    simp [hcode]
  · have hne : a ≠ 0xa0002008#64 := fun e => by
      rw [BitVec.le_def, hsp, e, hAlo] at ha
      omega
    rw [MachineState.getMem_setMem_ne hne, hk1 a ha]
    exact setMem3_congr hmem0 a ha

end Rv64mc.ProofF.Whir.SubspaceRoots
