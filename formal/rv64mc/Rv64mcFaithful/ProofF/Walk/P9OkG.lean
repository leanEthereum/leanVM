/-
  Rv64mcFaithful.ProofF.Walk.P9OkG

  **The Keccak output claim's grow** (labels 1265 to 1270): from `S1265`, the claims full, `grow_one` (1268) on the
  claims' header at `sp + 0x328` to `max (2 len9) 4`, their buffer moved by the byte copy (the claims' points kept in
  their blocks), `a3` restored from `s5`; back to label 886 with room (`S886`). The grow's stop halts only without
  `Room`, bounded by `Cut.budget_own` at the budget's entry `9`.

  ## Main results

  * `heapAt_grow9g`, `nodup_out9g`, `S1265.grow9g`, `seg9G`
-/

import Rv64mcFaithful.ProofF.Walk.P9OkCommon
import Rv64mcFaithful.ProofF.Walk.P8CG

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (BK)
open Rv64mc.ProofF.Layout (InBlocks)
open Rv64mc.ProofF.Auto (AllocAtS GrowNew GrowHdrW)

variable {V : Ent} {L : Link} {need : Nat}

/-- **The heap at cut `j` after a grow** of a buffer it holds: the new block for the old, the grow charged. -/
theorem heapAt_grow9g {M m1 : MachineState} {lv O E : List Hole} {cap ptr nc q j : Nat} {g g' : LHeap}
    {τc oc oc' : Nat}
    (hH : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (O ++ (oldBlocks cap ptr 48 ++ E)) j oc)
    (hbud : τc + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf j + oc)
    (hN : GrowNew V.env g lv τc cap ptr nc 8 48 q g' m1) (hoc : oc + alignSize (48 * nc) ≤ oc')
    (hw : oc' ≤ walkOwnP V.bc V.pi V.pf) :
    Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ (growLive lv cap ptr 48 q nc) m1
      (O ++ (⟨q, alignSize (48 * nc)⟩ :: E)) j oc' := by
  obtain ⟨hp, hf, hn, -, -⟩ := hH
  have hlv : ∀ b ∈ O ++ E, b ∈ lv := fun b hb => hp.symm.subset (by
    rcases List.mem_append.1 hb with hb | hb
    · exact List.mem_append_left _ (List.mem_append_left _ hb)
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hb)))
  have hnb := hN.fresh
  have hlL : ∀ b ∈ V.live, b ∈ lv := fun b hb => hp.symm.subset (List.mem_append_right _ hb)
  refine ⟨?_, fun b hb => ?_, ?_, ⟨τc + alignSize (48 * nc), ⟨g', hN.mem, by simp, hN.top⟩, by omega⟩, hw⟩
  · have hm : (O ++ (⟨q, alignSize (48 * nc)⟩ :: E)) ++ V.live =
        O ++ ⟨q, alignSize (48 * nc)⟩ :: (E ++ V.live) := by
      simp
    rw [hm]
    refine List.Perm.trans ?_ List.perm_middle.symm
    unfold growLive
    by_cases hc : cap = 0
    · simp only [hc, ↓reduceIte, oldBlocks, List.nil_append] at hp ⊢
      exact hp.cons _ |>.trans (by simp)
    · simp only [hc, ↓reduceIte, oldBlocks] at hp ⊢
      have hob : (⟨ptr, alignSize (48 * cap)⟩ : Hole) ∈ lv := hp.symm.subset (by simp)
      have hne : (⟨q, alignSize (48 * nc)⟩ : Hole) ≠ ⟨ptr, alignSize (48 * cap)⟩ := fun e => hnb (e ▸ hob)
      rw [List.erase_cons_tail (by simpa using hne)]
      refine List.Perm.cons _ ?_
      have h1 := hp.erase ⟨ptr, alignSize (48 * cap)⟩
      have e : (O ++ ([⟨ptr, alignSize (48 * cap)⟩] ++ E) ++ V.live) =
          O ++ ⟨ptr, alignSize (48 * cap)⟩ :: (E ++ V.live) := by simp
      rw [e] at h1
      refine h1.trans ?_
      refine (List.perm_middle.erase _).trans ?_
      simp
  · rcases List.mem_append.1 hb with hb | hb
    · exact hf b (List.mem_append_left _ hb)
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨fun h => hnb (hlL _ h), hN.lo, hN.hi, hN.al8⟩
      · exact hf b (List.mem_append_right _ (List.mem_append_right _ hb))
  · refine List.nodup_middle.2 (List.Nodup.cons (fun h => hnb (hlv _ h)) ?_)
    exact hn.sublist (List.Sublist.append_left (List.sublist_append_right _ _) _)

/-- **A block held outside the freed ones** is not among them, in a list without repeats. -/
theorem nodup_out9g {O D E : List Hole} (hn : (O ++ (D ++ E)).Nodup) {x : Hole} (hx : x ∈ O ++ E) : x ∉ D :=
  fun hd => by
    have h1 := List.nodup_append.1 hn
    have h2 := List.nodup_append.1 h1.2.1
    rcases List.mem_append.1 hx with hx | hx
    · exact h1.2.2 x hx x (List.mem_append_left _ hd) rfl
    · exact h2.2.2 x hd x hx rfl

/-- **`S886` after the grow** (labels 1268 to 1270): the grow's new block for the old claims' buffer, the claims
moved to it at `max (2 len9) 4`, the push charged; the registers `B9`, `Out9` and `S886` read kept by the callee or
restored (`a3` from `s5`). -/
theorem S1265.grow9g (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {bp : List Hole} {pw : List E × E}
    {bo bQ lv : List Hole} {r : Reg → Word} {M : MachineState} (hS : S1265 V v k bp pw bo bQ lv r M)
    {g : LHeap} {τc : Nat}
    (hbud : τc + walkOwnP V.bc V.pi V.pf ≤
      V.τ + Cut.spentTo V.bc V.pi V.pf 9 + Cut.ocPub v.bus v.evs v.m0p.variableCount 2 2)
    {Rg : Reg → Word} (hRg : Rg .x2 = V.sp) {m1 : MachineState}
    (hk : ∀ a, ¬ GrowHdrW V.env lv (oldBlocks (len9 v) (M.getMem (Cut.sl V.R0 0x330)).toNat 48)
      (V.sp + 808#64) Rg M a → m1.getMem a = M.getMem a)
    (hst : V.env.Static m1) (hcd : m1.code = M.code) {q : Nat} {g' : LHeap}
    (hN : GrowNew V.env g lv τc (len9 v) (M.getMem (Cut.sl V.R0 0x330)).toNat (max (2 * len9 v) 4) 8 48 q g' m1)
    (hc1 : memNat m1 (V.sp + 808#64).toNat = max (2 * len9 v) 4)
    (hq1 : memNat m1 ((V.sp + 808#64).toNat + 8) = q)
    (hcp : Copied M m1 (M.getMem (Cut.sl V.R0 0x330)).toNat q (48 * len9 v))
    {r' : Reg → Word} (h2 : r' .x2 = V.sp) (h8 : r' .x8 = r .x8) (h9 : r' .x9 = r .x9) (h13 : r' .x13 = r .x13)
    (h18 : r' .x18 = r .x18) (h19 : r' .x19 = r .x19) (h20 : r' .x20 = r .x20) (h22 : r' .x22 = r .x22)
    (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24) (h25 : r' .x25 = r .x25) (h26 : r' .x26 = r .x26)
    (h27 : r' .x27 = r .x27) :
    ∃ bQ' lv', S886 V v k bp pw bo bQ' lv' r' m1 := by
  have hfrn := hO.frn
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  have hm := hS.model
  have hlen := hm.p.cs9_length
  obtain ⟨hcv, hcw, hfull⟩ := hS.claims
  have hb60 := cap9 hm.p hcv (m := len9 v + 1) (le_refl _)
  obtain ⟨ecap, -⟩ := capTo_full GenF.Layouts.ColumnClaim.byteSize hfull
  rw [ecap] at hb60
  obtain ⟨c, hc64, hc0, hl0, hB⟩ := Cut.ClaimBuf.of_vec8 hcv
  have ec : c = len9 v := by
    have h := congrArg BitVec.toNat (hc0.symm.trans hcw)
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64, Nat.mod_eq_of_lt (by omega)] at h
  subst ec
  have e8 : Cut.sl V.R0 0x328 + 8#64 = Cut.sl V.R0 0x330 := by rw [Cut.sl, Cut.sl, BitVec.add_assoc]; rfl
  have e16 : Cut.sl V.R0 0x328 + 16#64 = Cut.sl V.R0 0x338 := by rw [Cut.sl, Cut.sl, BitVec.add_assoc]; rfl
  rw [e8] at hB
  rw [e16] at hl0
  obtain ⟨buf, ebs, hle, -, hpl, hbuf, hel, hE, hbs⟩ := hB
  have hold := Rv64mc.ProofF.Layout.BuildLayout.FReserve.bufH_old hbuf (by decide)
  generalize hnc : max (2 * len9 v) 4 = nc at hN hc1 ecap
  have hnc4 : 4 ≤ nc := by omega
  have hncl : len9 v < nc := by omega
  -- the heap, the freed buffer apart
  generalize hEd : ebs.flatten ++ (k.bP ++ (k.bK ++ (bp ++ bo))) = Ed
  have hH : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M
      (k.toM ++ (oldBlocks (len9 v) (M.getMem (Cut.sl V.R0 0x330)).toNat 48 ++ Ed)) 9
      (Cut.ocPub v.bus v.evs v.m0p.variableCount 2 2) := by
    have := hS.heap
    rw [hbs, hold] at this
    rw [← hEd]
    simpa only [List.append_assoc] using this
  have hHp := hH
  obtain ⟨hp, hfrs, hnd, -, -⟩ := hHp
  -- the blocks the grow keeps
  have hlvp : ∀ x ∈ k.toM ++ Ed ++ V.live, x ∈ lv ∧
      x ∉ oldBlocks (len9 v) (M.getMem (Cut.sl V.R0 0x330)).toNat 48 := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · refine ⟨heapAt_mem8 hH ?_, nodup_out9g hnd hx⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ (List.mem_append_right _ hx)
    · exact ⟨heapAt_sub hH x hx, fun ho => (hfrs x (List.mem_append_right _ (List.mem_append_left _ ho))).1 hx⟩
  have hf := growW_ws8c hO hRg hk hlvp
  have hsp : ∀ o, o < 0x620 → o ≠ 808 → o ≠ 816 →
      m1.getMem (V.sp + BitVec.ofNat 64 o) = M.getMem (V.sp + BitVec.ofNat 64 o) :=
    fun o ho h1 h3 => hk _ (hO.notGrow7 hRg ho h1 h3)
  have hsl : ∀ o, o < 0x620 → o ≠ 808 → o ≠ 816 → m1.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o) :=
    fun o ho h1 h3 => by rw [hO.sl_eq]; exact hsp o ho h1 h3
  have hown : ∀ x ∈ k.toM ++ Ed,
      x ∈ k.toM ++ (oldBlocks (len9 v) (M.getMem (Cut.sl V.R0 0x330)).toNat 48 ++ Ed) :=
    fun x hx => (List.mem_append.1 hx).elim (List.mem_append_left _) fun h =>
      List.mem_append_right _ (List.mem_append_right _ h)
  have hBK : BK M m1 (k.toM ++ Ed) := bk8c hO hH hf hown fun x hx => List.mem_append_left _ hx
  have hBK' : ∀ bs : List Hole, (∀ x ∈ bs, x ∈ Ed) → BK M m1 bs := fun bs hs y ⟨x, hx, hm⟩ =>
    hBK y ⟨x, List.mem_append_right _ (hs x hx), hm⟩
  have hF := hO.fix8_keep hS.fix hH (fun x hx => List.mem_append_left _ hx) hf
    (fun y hy => by unfold O8; omega)
    (fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ (List.mem_append_left _ hx)
      · exact List.mem_append_right _ hx) h2 hst hcd
  -- the header's new words
  have e816 : (V.sp + 816#64).toNat = (V.sp + 808#64).toNat + 8 := by
    rw [hO.sl_toNat (by decide), hO.sl_toNat (by decide)]
  have hQ : (m1.getMem (Cut.sl V.R0 0x330)).toNat = q := by
    rw [hO.sl_eq, ← hq1, memNat_word e816]
  have hhi := hN.hi
  have hal := le_alignSize (48 * nc)
  have hcap : m1.getMem (Cut.sl V.R0 0x328) = BitVec.ofNat 64 nc := by
    apply BitVec.eq_of_toNat_eq
    rw [hO.sl_eq, ← memNat_word rfl, hc1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hp8 : len9 v ≠ 0 → (M.getMem (Cut.sl V.R0 0x330)).toNat % 8 = 0 := fun h0 => by
    have ho : oldBlocks (len9 v) (M.getMem (Cut.sl V.R0 0x330)).toNat 48 =
        [⟨(M.getMem (Cut.sl V.R0 0x330)).toNat, alignSize (48 * len9 v)⟩] := by
      rw [oldBlocks, ite_eq_right_of_eq_false _ _ (eq_false h0)]
    exact (hfrs ⟨(M.getMem (Cut.sl V.R0 0x330)).toNat, alignSize (48 * len9 v)⟩
      (List.mem_append_right _ (List.mem_append_left _ (by rw [ho]; exact List.mem_singleton_self _)))).2.2.2
  have hCB := ClaimBuf.grow7 (m1 := m1) (Q := m1.getMem (Cut.sl V.R0 0x330)) (nc := nc) hle hpl hel hE hp8
    (by rw [hQ]; exact hN.al8) (by omega) (by omega) (by rw [hQ]; omega) (by omega) (by omega) (by rw [hQ]; exact hcp)
    fun x hx y h1 h3 =>
      hBK' ebs.flatten (fun z hz => by rw [← hEd]; exact List.mem_append_left _ hz) y ⟨x, hx, h1, h3⟩
  -- the heap
  obtain ⟨hch, hchw⟩ := charge9_full hm.p hfull
  rw [hnc] at hch
  have hH' := heapAt_grow9g (O := k.toM) hH hbud hN (by omega) hchw
  -- the kept words and blocks
  have hfE : FrameW (fun y => m1.getMem y ≠ M.getMem y) M m1 := fun y h => not_not.1 h
  obtain ⟨hpt, hpc, hpc0⟩ := hS.point
  obtain ⟨cs, h19c, hsl2, hc60, hes, hbK, hal8, h13c⟩ := hS.slices
  obtain ⟨g23, g24⟩ := hS.pos
  obtain ⟨g2, g25, g26, g27⟩ := hS.rg
  obtain ⟨osome, ovec, ⟨o20, o3f0, o3f8⟩, oval⟩ := hS.out
  have hEP : ∀ x ∈ k.bP, x ∈ Ed := fun x hx => by rw [← hEd]; simp [hx]
  have hEK : ∀ x ∈ k.bK, x ∈ Ed := fun x hx => by rw [← hEd]; simp [hx]
  have hEp : ∀ x ∈ bp, x ∈ Ed := fun x hx => by rw [← hEd]; simp [hx]
  have hEo : ∀ x ∈ bo, x ∈ Ed := fun x hx => by rw [← hEd]; simp [hx]
  refine ⟨⟨q, alignSize (48 * nc)⟩ :: ebs.flatten,
    growLive lv (len9 v) (M.getMem (Cut.sl V.R0 0x330)).toNat 48 q nc,
    ⟨⟨hF, hm, ⟨?_, ?_, ?_⟩, ?_, ⟨cs, h19.trans h19c, hsl2, hc60, ?_, h22 ▸ hbK, hal8, h13.trans h13c⟩,
      ⟨h23.trans g23, h24.trans g24⟩, ⟨h2, h25.trans g25, ?_, ?_⟩, ?_⟩,
      ⟨osome, ?_, ⟨?_, ?_, ?_⟩, by rw [h9, h18]; exact oval⟩, ⟨?_, ?_, ?_⟩, h8.trans hS.count, ?_⟩⟩
  -- the point
  · refine EVecAtH.keep hpt hfE ⟨?_, ?_, ?_⟩ fun x hx y h1 h3 => not_not.2 (hBK' _ hEP y ⟨x, hx, h1, h3⟩)
    all_goals exact not_not.2 (by
      rw [Cut.sl, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact hsl _ (by decide) (by decide) (by decide))
  · rw [hsl 0x340 (by decide) (by decide) (by decide)]; exact hpc
  · rw [hsl 0xc0 (by decide) (by decide) (by decide), hsl 0x348 (by decide) (by decide) (by decide)]; exact hpc0
  -- the openings' point
  · refine EVecAtH.keep hS.inputs1 hfE ⟨?_, ?_, ?_⟩ fun x hx y h1 h3 =>
      not_not.2 (hBK' _ hEp y ⟨x, hx, h1, h3⟩)
    all_goals exact not_not.2 (by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact hsp _ (by decide) (by decide) (by decide))
  -- the slices
  · rw [h22]
    have h1 := hes.1
    simp only [GenF.Layouts.E.byteSize, List.length_map] at h1
    refine ⟨hes.1, fun i hi => ?_⟩
    have hi' := hi
    simp only [List.length_map] at hi'
    have hrd : ∀ y : Word, (r .x22).toNat ≤ y.toNat → y.toNat < (r .x22).toNat + 16 * cs →
        m1.getMem y = M.getMem y := fun y hy1 hy2 => by
      have := Cut.buf_in hbK (by omega) hy1 hy2
      exact hBK' _ hEK y this
    obtain ⟨e0, e1⟩ := hes.2 i hi
    simp only [EAtH, GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1] at e0 e1 ⊢
    refine ⟨(hrd _ ?_ ?_).trans e0, (hrd _ ?_ ?_).trans e1⟩ <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] <;>
      omega
  -- the registers
  · rw [h26, g26, hsl 0x50 (by decide) (by decide) (by decide)]
  · rw [h27, g27, hsl 0x48 (by decide) (by decide) (by decide)]
  -- the transcript
  · exact hO.tr_ws (fun y hy => by omega)
      (fun y hy => by simp only [GenF.Layouts.Transcript.byteSize]; omega) hS.transcript hf
      (fun x hx => List.mem_append_right _ hx)
  -- the output
  · refine EVecAtH.keep ovec hfE ⟨?_, ?_, ?_⟩ fun x hx y h1 h3 => not_not.2 (hBK' _ hEo y ⟨x, hx, h1, h3⟩)
    all_goals exact not_not.2 (by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact hsp _ (by decide) (by decide) (by decide))
  · rw [h20, o20, hsp 1096 (by decide) (by decide) (by decide)]
  · rw [hsp 1008 (by decide) (by decide) (by decide), hsp 1104 (by decide) (by decide) (by decide)]; exact o3f0
  · rw [hsp 1016 (by decide) (by decide) (by decide), hsp 1112 (by decide) (by decide) (by decide)]; exact o3f8
  -- the claims
  · rw [hQ] at hCB
    refine Cut.ClaimBuf.to_vec8 hCB hcap ?_ ?_
    · rw [e8]
    · rw [e16, hsl 0x338 (by decide) (by decide) (by decide), hl0]
  · rw [hcap, ecap]
  · rw [ecap]; exact hncl
  -- the heap
  · rw [← hEd] at hH'
    simpa only [List.append_assoc, List.cons_append] using hH'

set_option rv_sym.heap true in
/-- **Labels 1265 to 1270**: from `S1265`, the grow to label 886 with room, at the new claims' blocks. -/
theorem seg9G (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {bp : List Hole} {pw : List E × E} {bo bQ lv : List Hole}
    {r : Reg → Word} {M : MachineState} (hS : S1265 V v k bp pw bo bQ lv r M)
    (k886 : ∀ bQ' lv' r' M', S886 V v k bp pw bo bQ' lv' r' M' → At V 1772 r' M') : At V 2530 r M := by
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hfr := hS.fix.md.fr
  have h2 : r .x2 = V.sp := hfr.sp.trans hO.sp_eq
  have hae := hCx.hae
  have hWsp : WindowsH V.env V.sp M := (hCx.win.after hfr.code).callee (by omega)
  have hm := hS.model
  obtain ⟨τc, ⟨g, hA, -, hτ⟩, hbud⟩ := hS.heap.budget
  obtain ⟨nG, hgr, hnG⟩ := hO.callees.growCC
  obtain ⟨hcv, hcw, hfull⟩ := hS.claims
  have hb60 := cap9 hm.p hcv (m := len9 v) (by omega)
  rw [hfull] at hb60
  obtain ⟨c, hc64, hc0, -, hB⟩ := Cut.ClaimBuf.of_vec8 hcv
  have ec : c = len9 v := by
    have h := congrArg BitVec.toNat (hc0.symm.trans hcw)
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64, Nat.mod_eq_of_lt (by omega)] at h
  subst ec
  have e8 : Cut.sl V.R0 0x328 + 8#64 = Cut.sl V.R0 0x330 := by rw [Cut.sl, Cut.sl, BitVec.add_assoc]; rfl
  rw [e8] at hB
  obtain ⟨buf, ebs, -, -, -, hbuf, -, -, hbs⟩ := hB
  have hold := Rv64mc.ProofF.Layout.BuildLayout.FReserve.bufH_old hbuf (by decide)
  have hg := hgr.siteHdr hae (g := g) (lv := lv) hτ (a := V.sp + 808#64) (cap := len9 v)
    (ptr := (M.getMem (Cut.sl V.R0 0x330)).toNat) (s := 48) (n := max (2 * len9 v) 4) hold.symm
  have e808 : (V.sp + 808#64).toNat = V.sp.toNat + 808 := hO.sl_toNat (by decide)
  have e816 : (V.sp + 816#64).toNat = (V.sp + 808#64).toNat + 8 := by
    rw [hO.sl_toNat (by decide), e808]
  obtain ⟨hch, hchw⟩ := charge9_full hm.p hfull
  have hbl : ∀ x ∈ buf, x ∈ lv := fun x hx => heapAt_mem8 hS.heap (by simp [hbs, hx])
  unfold At Layout.Frame.At
  have hR' := h2
  rv_introT hR'
  rv_symTH hp stop [1772] with [hL, hnG] using [hg]
  all_goals try exact hfr.static
  all_goals try exact AllocAtS.intro hA
  all_goals try exact .inl ⟨by rw [e808]; omega, by rw [e808]; omega⟩
  · refine ⟨rfl, ?_, ?_, rfl, ?_⟩
    · show memNat M (V.sp + 808#64).toNat = _
      rw [memNat_word rfl, ← hO.sl_eq, hcw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · show memNat M ((V.sp + 808#64).toNat + 8) = _
      rw [memNat_word e816, ← hO.sl_eq]
    · show max (2 * memNat M (V.sp + 808#64).toNat) 4 = _
      rw [memNat_word rfl, ← hO.sl_eq, hcw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · -- the grow's stop: `halt`, only without room
    rintro fr st r' m' ⟨h10, hnr⟩ hacc
    refine hO.hstop fr st r' m' ⟨h10, .inl fun hRm => ?_⟩ hacc
    -- Budget note: `grow_one` stops only without `Room` for the new buffer's `alignSize (48 max (2 len9) 4)`
    -- above `τc`, which `Cut.budget_own` at `j = 9` (own `ocPub 2 2`) bounds by `walkP` above the entry's `τ`:
    -- the grow is the push charged in `ocPub 2 3` (`charge9_full`, at the count `capTo`), within `walkOwnP`.
    have hb := Cut.budget_own (own := Cut.ocPub v.bus v.evs v.m0p.variableCount 2 2) hbud
      (by rw [hch]; exact hchw)
    exact hnr (by unfold Room at hRm ⊢; omega)
  · -- the grow done: room for the push
    obtain ⟨q, g', hN, hc1, hq1, hcp⟩ := hret1_16
    rw [hold] at hret1_14
    obtain ⟨bQ', lv', hS'⟩ := S1265.grow9g hO hS hbud (Rg := _) rfl hret1_14 hret1_15 hret1_17 hN hc1 hq1 hcp
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x13 ..) (Tactic.rf_get_x18 ..)
      (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
    exact k886 _ _ _ _ hS'

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.heapAt_grow9g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms heapAt_grow9g

/-- info: 'Rv64mc.ProofF.Walk.nodup_out9g' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nodup_out9g

/-- info: 'Rv64mc.ProofF.Walk.S1265.grow9g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms S1265.grow9g

/-- info: 'Rv64mc.ProofF.Walk.seg9G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg9G

end Rv64mc.ProofF.Walk
