/-
  Rv64mcFaithful.ProofF.Walk.P9OkP

  **The Keccak output claim's push** (labels 886 to 901): from `S886`, the output claim `⟨4, pw.1, pw.2⟩` stored at
  the claims' slot `len9` (its point's header copied from the slots at `sp + 0x3f0`, `sp + 0x3f8` and `s4`, the
  column `4`, the value's limbs), the count stored at `sp + 0x338`; to `S902` with the claims' blocks `bQ ++ bo`.

  ## Main results

  * `perm9p`, `perm9p'`, `S886.push9p`, `seg9P`
-/

import Rv64mcFaithful.ProofF.Walk.P9OkCommon
import Rv64mcFaithful.ProofF.Walk.P8CB

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (BK)
open Rv64mc.ProofF.Layout (InBlocks)

variable {V : Ent} {L : Link} {need : Nat}

/-- The blocks at label 886 with the claims' first. -/
theorem perm9p (T Q P K p o : List Hole) : (T ++ Q ++ P ++ K ++ p ++ o).Perm (Q ++ (T ++ P ++ K ++ p ++ o)) :=
  List.perm_iff_count.2 fun x => by simp only [List.count_append]; omega

/-- The blocks after the push: the output's point's block with the claims'. -/
theorem perm9p' (T Q P K p o : List Hole) : (T ++ Q ++ P ++ K ++ p ++ o).Perm (T ++ (Q ++ o) ++ P ++ K ++ p) :=
  List.perm_iff_count.2 fun x => by simp only [List.count_append]; omega

/-- **The output claim pushed** (labels 886 to 901): its six stores at slot `len9` of the claims' buffer, inside the
buffer's block, the count stored at `sp + 0x338`; to `S902` with the output's point's block now the claims'. -/
theorem S886.push9p (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {bp : List Hole} {pw : List E × E}
    {bo bQ lv : List Hole} {r : Reg → Word} {M : MachineState} (hS : S886 V v k bp pw bo bQ lv r M) {a : Word}
    (ha : a = M.getMem (V.sp + 816#64) + (BitVec.ofNat 64 (len9 v) <<< 5 + BitVec.ofNat 64 (len9 v) <<< 4))
    {r' : Reg → Word} (h2 : r' .x2 = V.sp) (h13 : r' .x13 = r .x13) (h19 : r' .x19 = r .x19)
    (h22 : r' .x22 = r .x22) (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24) (h25 : r' .x25 = r .x25)
    (h26 : r' .x26 = r .x26) (h27 : r' .x27 = r .x27) :
    (V.env.alloc.bottom ≤ a.toNat ∧ a.toNat + 48 ≤ V.env.alloc.top ∧ a.toNat % 8 = 0) ∧
    S902 V v { k with bC := bQ ++ bo } bp lv r'
      ((ms8c M a (r .x20) (M.getMem (V.sp + 1008#64)) (M.getMem (V.sp + 1016#64)) 4#64 (r .x9) (r .x18)).setMem
        (V.sp + 824#64) (BitVec.ofNat 64 (len9 v) + 1#64)) := by
  have hfrn := hO.frn
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  have esl : ∀ o, o < 0x620 → (V.sp + BitVec.ofNat 64 o).toNat = V.sp.toNat + o := fun o ho => hO.sl_toNat ho
  have hm := hS.model
  have hlen := hm.p.cs9_length
  obtain ⟨hcv, hcw, hlt⟩ := hS.claims
  have hb60 := cap9 hm.p hcv (m := len9 v + 1) le_rfl
  obtain ⟨c, hc64, hc0, -, hB⟩ := Cut.ClaimBuf.of_vec8 hcv
  have ec : c = capTo (Cut.capT v.bus v.evs) (len9 v + 1) := by
    have h := congrArg BitVec.toNat (hc0.symm.trans hcw)
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64, Nat.mod_eq_of_lt (by omega)] at h
  subst ec
  have e8 : Cut.sl V.R0 0x328 + 8#64 = V.sp + 816#64 := by rw [hO.sl_eq, BitVec.add_assoc]; rfl
  have e16 : Cut.sl V.R0 0x328 + 16#64 = V.sp + 824#64 := by rw [hO.sl_eq, BitVec.add_assoc]; rfl
  rw [e8] at hB
  obtain ⟨P, hP⟩ : ∃ P, M.getMem (V.sp + 816#64) = P := ⟨_, rfl⟩
  rw [hP] at hB ha
  rw [e48_8c] at ha
  have hB' := hB
  obtain ⟨buf, ebs, hle, -, hpl, hbf, -, -, hbs⟩ := hB'
  rw [hlen] at hle
  simp only [GenF.Layouts.ColumnClaim.byteSize] at hpl hbf
  rcases hbf with ⟨h0, -⟩ | ⟨-, bb, rfl, hba, hbsz⟩
  · omega
  have hal := le_alignSize (48 * capTo (Cut.capT v.bus v.evs) (len9 v + 1))
  have hat : a.toNat = P.toNat + 48 * len9 v := by rw [ha]; exact toNat_add_ofNat (by omega)
  -- the blocks held: the claims' first, the rest apart from them
  have hperm : (k.toM ++ bQ ++ k.bP ++ k.bK ++ bp ++ bo).Perm (bQ ++ (k.toM ++ k.bP ++ k.bK ++ bp ++ bo)) := by
    exact perm9p _ _ _ _ _ _
  have hnd := hperm.nodup_iff.1 hS.heap.nodup
  have hQo : ∀ x ∈ bQ, x ∈ k.toM ++ bQ ++ k.bP ++ k.bK ++ bp ++ bo := fun x hx =>
    hperm.symm.subset (List.mem_append_left _ hx)
  have hRo : ∀ x ∈ k.toM ++ k.bP ++ k.bK ++ bp ++ bo, x ∈ k.toM ++ bQ ++ k.bP ++ k.bK ++ bp ++ bo := fun x hx =>
    hperm.symm.subset (List.mem_append_right _ hx)
  have hbbQ : bb ∈ bQ := by rw [hbs]; simp
  obtain ⟨hbl, hbI⟩ := hS.heap.fresh bb (hQo bb hbbQ)
  unfold InHeapB at hbI
  refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
  set M1 := ms8c M a (r .x20) (M.getMem (V.sp + 1008#64)) (M.getMem (V.sp + 1016#64)) 4#64 (r .x9) (r .x18)
    with hM1
  have ha48 : a.toNat + 48 ≤ 2 ^ 64 := by omega
  have e824 := esl 824 (by decide)
  have hfr0 : FrameW (fun y => a.toNat ≤ y.toNat ∧ y.toNat < a.toNat + 48) M M1 := fun y hy => ms8c_keep ha48 hy
  have hfr1 : FrameW (fun y => y = V.sp + 824#64) M1 (M1.setMem (V.sp + 824#64) (BitVec.ofNat 64 (len9 v) + 1#64)) :=
    fun y hy => MachineState.getMem_setMem_ne hy
  have hfr2 : FrameW (fun y => (a.toNat ≤ y.toNat ∧ y.toNat < a.toNat + 48) ∨ y = V.sp + 824#64) M
      (M1.setMem (V.sp + 824#64) (BitVec.ofNat 64 (len9 v) + 1#64)) := fun y hy =>
    (hfr1 y fun h => hy (.inr h)).trans (hfr0 y fun h => hy (.inl h))
  have hD := heapAt_disj8 hS.heap
  have hlvown : ∀ x ∈ k.toM ++ bQ ++ k.bP ++ k.bK ++ bp ++ bo, x ∈ lv := fun x hx => heapAt_mem8 hS.heap hx
  have hbbl := hlvown bb (hQo bb hbbQ)
  have hslot : ∀ y : Word, a.toNat ≤ y.toNat ∧ y.toNat < a.toNat + 48 → bb.Mem y.toNat := fun y hy => by
    simp only [Hole.Mem, Hole.stop]; omega
  have hne : ∀ x ∈ k.toM ++ k.bP ++ k.bK ++ bp ++ bo, x ≠ bb := fun x hx =>
    ((List.nodup_append.1 hnd).2.2 bb hbbQ x hx).symm
  have hnb : ∀ x ∈ k.toM ++ k.bP ++ k.bK ++ bp ++ bo, ∀ y : Word, x.addr ≤ y.toNat → y.toNat < x.stop →
      ¬ ((a.toNat ≤ y.toNat ∧ y.toNat < a.toNat + 48) ∨ y = V.sp + 824#64) := fun x hx y h1 h3 => by
    have hi := (hS.heap.fresh x (hRo x hx)).2
    unfold InHeapB at hi
    rintro (hs | rfl)
    · exact hne x hx (hD x (hlvown x (hRo x hx)) bb hbbl y.toNat ⟨h1, h3⟩ (hslot y hs))
    · simp only [Hole.stop] at h3; rw [e824] at h1 h3; omega
  have mT : ∀ x ∈ k.toM, x ∈ k.toM ++ k.bP ++ k.bK ++ bp ++ bo := fun x hx =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
  have mP : ∀ x ∈ k.bP, x ∈ k.toM ++ k.bP ++ k.bK ++ bp ++ bo := fun x hx =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))
  have mK : ∀ x ∈ k.bK, x ∈ k.toM ++ k.bP ++ k.bK ++ bp ++ bo := fun x hx =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))
  have mp : ∀ x ∈ bp, x ∈ k.toM ++ k.bP ++ k.bK ++ bp ++ bo := fun x hx =>
    List.mem_append_left _ (List.mem_append_right _ hx)
  have mo : ∀ x ∈ bo, x ∈ k.toM ++ k.bP ++ k.bK ++ bp ++ bo := fun x hx => List.mem_append_right _ hx
  -- the new claim at the slot
  have hg : ∀ j, j < 6 → M1.getMem (a + BitVec.ofNat 64 (8 * j)) =
      [r .x20, M.getMem (V.sp + 1008#64), M.getMem (V.sp + 1016#64), 4#64, r .x9, r .x18][j]! :=
    fun j hj => ms8c_get ha48 j hj
  have ea2 : ∀ i j : Nat, a + BitVec.ofNat 64 i + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (i + j) := fun i j => by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  obtain ⟨hsome, hvec, ⟨c20, c08, c16⟩, hval⟩ := hS.out
  have hcl : ColumnClaimAtH M1 a ⟨4, pw.1, pw.2⟩ bo := by
    refine ⟨?_, show 4 < 2 ^ 64 by decide, ?_, ?_, ?_⟩
    · refine EVecAtH.move hvec (fun o ho => ?_) fun x hx y h1 h3 => hfr0 y fun hs => ?_
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
        rw [ea2, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
        rcases ho with rfl | rfl | rfl
        · exact (hg 0 (by decide)).trans c20
        · exact (hg 1 (by decide)).trans c08
        · exact (hg 2 (by decide)).trans c16
      · exact hne x (mo x hx) (hD x (hlvown x (hRo x (mo x hx))) bb hbbl y.toNat ⟨h1, h3⟩ (hslot y hs))
    · exact hg 3 (by decide)
    · rw [ea2]; exact (hg 4 (by decide)).trans (congrArg Prod.fst hval)
    · rw [ea2]; exact (hg 5 (by decide)).trans (congrArg Prod.snd hval)
  -- the claims one longer
  have hDQ : ∀ x ∈ bQ, ∀ x' ∈ bQ, ∀ y : Nat, x.Mem y → x'.Mem y → x = x' := fun x hx x' hx' =>
    hD x (hlvown x (hQo x hx)) x' (hlvown x' (hQo x' hx'))
  have hndQ : bQ.Nodup := (List.nodup_append.1 hnd).1
  have hcl' : ColumnClaimAtH M1 (P + BitVec.ofNat 64 (48 * (cs9 v).length)) ⟨4, pw.1, pw.2⟩ bo := by
    rw [hlen, ← ha]; exact hcl
  have hpush := hB.push8 (by rw [hlen]; omega) (fun y hy => hfr0 y (by rw [hat, ← hlen]; exact hy)) hDQ hndQ hcl'
  have hk1 : Cut.kClaims v.ko = [⟨4, pw.1, pw.2⟩] := by simp [Cut.kClaims, hsome]
  have ecs : v.claims = cs9 v ++ [⟨4, pw.1, pw.2⟩] := by rw [claims_eq9, hk1]
  rw [← ecs] at hpush
  have hBK : BK M1 (M1.setMem (V.sp + 824#64) (BitVec.ofNat 64 (len9 v) + 1#64)) (bQ ++ bo) :=
    fun y ⟨x, hx, hmx⟩ => hfr1 y fun h => by
      have hi := (hS.heap.fresh x (by
        rcases List.mem_append.1 hx with hx | hx
        · exact hQo x hx
        · exact hRo x (mo x hx))).2
      unfold InHeapB at hi
      simp only [Hole.Mem, Hole.stop] at hmx
      rw [h, e824] at hmx
      omega
  set M2 := M1.setMem (V.sp + 824#64) (BitVec.ofNat 64 (len9 v) + 1#64) with hM2
  -- the frame's words
  have nW : ∀ o, o + 8 ≤ 0x620 → o ≠ 824 →
      ¬ ((a.toNat ≤ (V.sp + BitVec.ofNat 64 o).toNat ∧ (V.sp + BitVec.ofNat 64 o).toNat < a.toNat + 48) ∨
        V.sp + BitVec.ofNat 64 o = V.sp + 824#64) := fun o h1 h3 => by
    rintro (h | h)
    · rw [esl o (by omega)] at h; omega
    · exact hO.sl_ne (by omega) (by decide) h3 h
  have kw : ∀ o, o + 8 ≤ 0x620 → o ≠ 824 →
      M2.getMem (V.sp + BitVec.ofNat 64 o) = M.getMem (V.sp + BitVec.ofNat 64 o) := fun o h1 h3 =>
    hfr2 _ (nW o h1 h3)
  -- the heap
  have hH1 := heapAt_blk8 hS.heap hfr0 fun y hy => ⟨bb, hQo bb hbbQ, hslot y hy⟩
  have hH2 := heapAt_stk hH1 hfr1 fun y hy => by rw [hy, e824]; omega
  have hH3 : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M2 (k.toM ++ (bQ ++ bo) ++ k.bP ++ k.bK ++ bp) 9
      (Cut.ocPub v.bus v.evs v.m0p.variableCount 2 (2 + (Cut.kClaims v.ko).length)) := by
    rw [hk1]
    exact heapAt_perm6 hH2 (perm9p' _ _ _ _ _ _)
  -- `Fix8`
  have hfw : FrameW (WS V (k.toM ++ V.live) (fun y => V.sp.toNat + 824 ≤ y.toNat ∧ y.toNat < V.sp.toNat + 832))
      M M2 := fun y hy => hfr2 y fun hs => by
    rcases hs with hs | rfl
    · refine hy (.inr (.inr (.inr ⟨by omega, by omega, ?_⟩)))
      rintro ⟨x, hx, -, hmx⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact hne x (mT x hx) (hD x (hlvown x (hRo x (mT x hx))) bb hbbl _ hmx (hslot y hs))
      · exact hbl ((hD x (heapAt_sub hS.heap x hx) bb hbbl _ hmx (hslot y hs)) ▸ hx)
    · exact hy (.inr (.inl ⟨by rw [e824], by rw [e824]; omega⟩))
  have hst : V.env.Static M2 := V.env.static_setMem_stack
    (V.env.static_frameW hS.fix.md.fr.static hfr0 fun y hy => .inl (by omega)) (by rw [e824]; omega)
  have hcd : M2.code = M.code := by simp only [hM2, hM1, ms8c, MachineState.code_setMem]
  have hF := hO.fix8_keep hS.fix hS.heap (fun x hx => hRo x (mT x hx)) hfw (fun y hy => by unfold O8; omega)
    (fun x hx => hx) h2 hst hcd
  obtain ⟨hpt, hpc, hpc0⟩ := hS.point
  obtain ⟨c', e19, hcl2, hc60, hel, hbuf, hal8, e13⟩ := hS.slices
  obtain ⟨-, g25, g26, g27⟩ := hS.rg
  refine ⟨⟨hF.bk8 (bQ ++ bo) k.bP, hm, ⟨?_, ?_, ?_⟩, ?_, ⟨c', h19.trans e19, hcl2, hc60, ?_, h22 ▸ hbuf, hal8,
    h13.trans e13⟩, ⟨h23.trans hS.pos.1, h24.trans hS.pos.2⟩, ⟨h2, h25.trans g25, ?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩, hH3⟩
  -- the point
  · refine EVecAtH.keep hpt hfr2 ⟨?_, ?_, ?_⟩ fun x hx y h1 h3 => hnb x (mP x hx) y h1 h3
    all_goals rw [hO.sl_eq, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact nW _ (by decide) (by decide)
  · rw [hO.sl_eq, kw 832 (by decide) (by decide), ← hO.sl_eq]; exact hpc
  · rw [hO.sl_eq, hO.sl_eq, kw 192 (by decide) (by decide), kw 840 (by decide) (by decide), ← hO.sl_eq,
      ← hO.sl_eq]; exact hpc0
  -- the openings' point
  · refine EVecAtH.keep hS.inputs1 hfr2 ⟨?_, ?_, ?_⟩ fun x hx y h1 h3 => hnb x (mp x hx) y h1 h3
    all_goals rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact nW _ (by decide) (by decide)
  -- the slices
  · rw [h22]
    have h0 := hel.1
    simp only [GenF.Layouts.E.byteSize, List.length_map] at h0
    refine ⟨hel.1, fun j hj => EAtH.keep (fun y h1 h3 => hfr2 y ?_) (hel.2 j hj) ?_⟩
    · simp only [List.length_map] at hj
      have e : (r .x22 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j)).toNat = (r .x22).toNat + 16 * j :=
        toNat_add_ofNat (by simp only [GenF.Layouts.E.byteSize]; omega)
      rw [e] at h1 h3
      obtain ⟨x, hx, hmx⟩ := Cut.buf_in hbuf (by omega) (y := y) (by omega) (by omega)
      exact hnb x (mK x hx) y hmx.1 hmx.2
    · simp only [List.length_map] at hj
      rw [toNat_add_ofNat (by simp only [GenF.Layouts.E.byteSize]; omega)]
      simp only [GenF.Layouts.E.byteSize]; omega
  · rw [h26, g26, hO.sl_eq, kw 0x50 (by decide) (by decide)]
  · rw [h27, g27, hO.sl_eq, kw 0x48 (by decide) (by decide)]
  -- the transcript
  · exact hO.tr_ws (fun y hy => by omega)
      (fun y hy => by simp only [GenF.Layouts.Transcript.byteSize]; omega) hS.transcript hfw
      (fun x hx => List.mem_append_right _ hx)
  -- the claims
  · refine Cut.ClaimBuf.to_vec8 (hpush.keep8 hBK) ?_ ?_ ?_
    · rw [hO.sl_eq, kw 808 (by decide) (by decide), ← hO.sl_eq]; exact hc0
    · rw [e8, kw 816 (by decide) (by decide)]; exact hP
    · rw [e16, hM2, MachineState.getMem_setMem_eq, ecs, List.length_append, hlen, List.length_singleton]
      exact (BitVec.ofNat_add _ 1).symm
  · rw [hO.sl_eq, kw 808 (by decide) (by decide), ← hO.sl_eq, hk1]; exact hc0

set_option rv_sym.heap true in
/-- **Labels 886 to 901**: from `S886`, the output claim's six words and the count stored; to `S902` at label 902
with the claims' blocks `bQ ++ bo`. -/
theorem seg9P (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {bp : List Hole} {pw : List E × E} {bo bQ lv : List Hole}
    {r : Reg → Word} {M : MachineState} (hS : S886 V v k bp pw bo bQ lv r M)
    (k902 : ∀ lv' r' M', S902 V v { k with bC := bQ ++ bo } bp lv' r' M' → At V 1804 r' M') : At V 1772 r M := by
  have hfr := hS.fix.md.fr
  have hp := hO.fx.ctx.hp
  have hfrn := hO.frn
  have hly := V.env.layout
  have h2 : r .x2 = V.sp := hS.rg.1
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  obtain ⟨⟨hlo, hhi, hal8⟩, -⟩ := hS.push9p hO rfl (r' := r) h2 rfl rfl rfl rfl rfl rfl rfl rfl
  have hkey : ∀ x : Word, (x = M.getMem (V.sp + 816#64) + (BitVec.ofNat 64 (len9 v) <<< 5 +
      BitVec.ofNat 64 (len9 v) <<< 4) ∨ ∃ o, o + 8 ≤ 48 ∧ o % 8 = 0 ∧ x = M.getMem (V.sp + 816#64) +
        (BitVec.ofNat 64 (len9 v) <<< 5 + BitVec.ofNat 64 (len9 v) <<< 4) + BitVec.ofNat 64 o) →
      inWindow x 8 = true ∧ x.toNat % 8 = 0 ∧ ∀ m' : MachineState, m'.code = M.code → noCodeAt m' x 8 = true := by
    intro x hx
    have e : x.toNat + 8 ≤ (M.getMem (V.sp + 816#64) + (BitVec.ofNat 64 (len9 v) <<< 5 +
        BitVec.ofNat 64 (len9 v) <<< 4)).toNat + 48 ∧ (M.getMem (V.sp + 816#64) +
        (BitVec.ofNat 64 (len9 v) <<< 5 + BitVec.ofNat 64 (len9 v) <<< 4)).toNat ≤ x.toNat ∧
        x.toNat % 8 = 0 := by
      rcases hx with rfl | ⟨o, h1, h3, rfl⟩
      · omega
      · rw [toNat_add_ofNat (by omega)]; omega
    have hw : inWindow x 8 = true := hWs.heap (by omega) (by omega)
    exact ⟨hw, e.2.2, fun m' hc => (hWs.after hc).noCodeAt hw (by decide)⟩
  unfold At Layout.Frame.At
  have hR := And.intro h2 hS.count
  rv_introT hR
  rv_symTH hp stop [1804]
  exact k902 _ _ _ (hS.push9p hO rfl (Tactic.rf_get_x2 ..) (Tactic.rf_get_x13 ..) (Tactic.rf_get_x19 ..)
    (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..)
    (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)).2

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.S886.push9p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms S886.push9p

/-- info: 'Rv64mc.ProofF.Walk.perm9p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms perm9p

/-- info: 'Rv64mc.ProofF.Walk.perm9p'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms perm9p'

/-- info: 'Rv64mc.ProofF.Walk.seg9P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg9P

end Rv64mc.ProofF.Walk
