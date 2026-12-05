/-
  Rv64mcFaithful.ProofF.Walk.P6Err

  **P6's `Err` path** (labels 586 to 590, 823 to 839): `table_sumcheck`'s `Err` read from the slot at `sp + 0x418`
  and forwarded into the result's slot, `xi`'s powers' buffer freed where its capacity is not zero, to `E437`.

  ## Main results

  * `heapAt_free6`, `e437_of6`, `seg6E`
-/

import Rv64mcFaithful.ProofF.Walk.P6Common
import Rv64mcFaithful.ProofF.Walk.P2Err
import Rv64mcFaithful.ProofF.Shared.Lemmas.Free

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK layout_move)
open Rv64mc.ProofF.Layout (addN InBlocks)

variable {V : Ent} {L : Link} {need : Nat}

/-- **The heap at a cut after freeing a block it holds**: the block leaves the live set and the cut's blocks, the
ghost allocator's top does not rise. -/
theorem heapAt_free6 {M M' : MachineState} {lv own : List Hole} {j oc τ : Nat} {b : Hole} {g : LHeap}
    {l' : HoleList} (h : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (own ++ [b]) j oc)
    (hA : AllocAt V.env.alloc M g lv) (hτ : g.list.hi ≤ τ)
    (hbu : τ + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf j + oc)
    (hd : g.list.deallocate b.addr b.size = some l')
    (hA' : AllocAt V.env.alloc M' ⟨l', g.used - b.size⟩ (lv.erase b)) :
    Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ (lv.erase b) M' own j oc := by
  have hbl : b ∈ lv := h.perm.symm.subset (by simp)
  have hno : b ∉ own := fun hb => by
    have := h.nodup
    rw [List.nodup_append] at this
    exact this.2.2 b hb b (List.mem_singleton_self b) rfl
  have hhi := Canon.dealloc_hi hA.1.2.2.1 hbl hd
  refine ⟨(h.perm.erase b).trans ?_, fun c hc => h.fresh c (List.mem_append_left _ hc),
    h.nodup.sublist (List.sublist_append_left _ _), ⟨l'.hi, ⟨⟨l', g.used - b.size⟩, hA', by simp, le_refl _⟩,
      by omega⟩, h.charged⟩
  rw [List.erase_append_left _ (by simp), List.erase_append_right _ hno]
  simp

/-- **`E437` from `table_sumcheck`'s `Err`**: a frame with the `Err` niche in the result's slot, the blocks held but
`xi`'s powers', the frame words and those blocks kept, the registers `Eo` names. -/
theorem e437_of6 (hO : Ok V L need) (hE : KE437 V) {v : Cut.V} {k : Cut.Bk} {r : Reg → Word} {M : MachineState}
    (hd : Cut.Hd V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M v k) (hrun : Cut.RunG V.bc V.pi V.pf v)
    (hts : (Model.tableSumcheckRust v.l.tables v.l.tableLogHeights v.bus.forms
      ((Cut.xiPowers v.l v.xi).take (nConstraintsOf v.l)) ((Cut.xiPowers v.l v.xi).drop
        (nConstraintsOf v.l)) v.bus.point v.target).run v.tx = none)
    (htsF : ¬ Bus.TableSumcheck.TableSumcheckFail v.l.tables v.l.tableLogHeights v.bus.forms
      ((Cut.xiPowers v.l v.xi).drop (nConstraintsOf v.l)) v.target v.tx)
    (hhv : Cut.HalvesBuf (r .x21) (r .x8) k.bH) {lv' : List Hole} {r' : Reg → Word} {M' : MachineState} {j oc : Nat}
    (hfr' : Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r' M')
    (hh' : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv' M' k.toB j oc)
    (htag : M'.getMem (V.R0 .x10) = 18446744073709551615#64)
    (kk : ∀ y : Word, V.sp.toNat ≤ y.toNat → y.toNat < V.top.toNat → M'.getMem y = M.getMem y)
    (hB : BK M M' k.toB) (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) (e21 : r' .x21 = r .x21)
    (e8 : r' .x8 = r .x8) (e25 : r' .x25 = Cut.allocW V.env) (e20 : r' .x20 = Cut.allocW V.env + 8#64) :
    At V 874 r' M' := by
  obtain ⟨-, -, -, hann, hrb, -, -, -, hood, ⟨hbus, -⟩, hlay, -⟩ := hd
  have hfrn := hO.frn
  have ks : ∀ o, o < 0x620 → M'.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o) := fun o ho => by
    rw [hO.sl_eq]; exact kk _ (by rw [hO.sl_toNat ho]; omega) (by rw [hO.sl_toNat ho]; omega)
  have wk : ∀ o n, o + n < 0x620 → WK M M' (Cut.sl V.R0 o) (Cut.sl V.R0 o) n := fun o n h o' h1 _ => by
    rw [addN]; exact ks _ (by omega)
  have bsub : ∀ bs : List Hole, (∀ b ∈ bs, b ∈ k.toB) → BK M M' bs :=
    fun bs hs y ⟨b, hb, hm⟩ => hB y ⟨b, hs b hb, hm⟩
  obtain ⟨o1, o2, o3, o4, o5, -, -⟩ := hood
  refine hE k.bA k.bR k.bL k.bH k.bO k.bB lv' r' M' ⟨⟨⟨hfr', htag, Cut.errFin_ts6 hrun hts htsF⟩,
      by rw [e26, e27]; exact hann, ⟨v.l, layout_move hlay (wk _ _ (by decide)) (bsub _ fun b hb => by simp [hb])⟩,
      by rw [e21, e8]; exact hhv, ⟨e25, e20⟩,
      ⟨v.ood.1.length, (ks 0xa0 (by decide)).trans o1, by omega, by rw [ks 0x98 (by decide)]; exact o5⟩⟩,
    by rw [ks 0x88 (by decide)]; exact hrb.2.1,
    ⟨v.bus, Cut.busResult_move hbus (wk _ _ (by decide)) (bsub _ fun b hb => by simp [hb])⟩, j, oc, hh'⟩

-- The symbolic run of both `Err` paths, with `deallocate`'s call, and `E437`'s two assemblies.
set_option maxHeartbeats 270000 in
set_option rv_sym.heap true in
/-- **Labels 586 to 590, 823 to 839**: from `C5` at `table_sumcheck`'s `Err`, to `E437`. -/
theorem seg6E (hO : Ok V L need) (hE : KE437 V) {v : Cut.V} {k : Cut.Bk} {lv : List Hole}
    {r : Reg → Word} {M : MachineState} (hC : V.on Cut.C5 lv r M v k)
    (hts : (Model.tableSumcheckRust v.l.tables v.l.tableLogHeights v.bus.forms
      ((Cut.xiPowers v.l v.xi).take (nConstraintsOf v.l)) ((Cut.xiPowers v.l v.xi).drop
        (nConstraintsOf v.l)) v.bus.point v.target).run v.tx = none) :
    At V 1172 r M := by
  obtain ⟨hd, hrun, htsF, hal, hhv, -, ⟨hxi, -, h68⟩, hres⟩ := hC
  rw [hts] at hres
  obtain ⟨htag, hheap⟩ := hres
  obtain ⟨cap, ptr, hc0, hc8, hclt, hpw, hbuf⟩ := pvec_buf hxi
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hae := hO.fx.ctx.hae
  have h2 : r .x2 = V.sp := hd.fr.sp.trans hO.sp_eq
  have hslot := hd.slot
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hd.fr.code
  have hfrn := hO.frn
  have h232 : M.getMem (V.sp + 232#64) = 0xa0002008#64 := by
    rw [← hO.sl_eq, hal, Cut.allocW, hae]; rfl
  have h240 : M.getMem (V.sp + 240#64) = 0xa0002010#64 := by
    rw [← hO.sl_eq, hd.alloc8, Cut.allocW, hae]; rfl
  -- the result's slot stored (labels 823 to 826)
  have H := fun (r' : Reg → Word) (h2' : r' .x2 = r .x2) => hO.err3 hd.fr hheap h2' 18446744073709551615#64
    (M.getMem (V.sp + 1056#64)) (M.getMem (V.sp + 1064#64))
  have e760 : M.getMem (V.sp + 760#64) = BitVec.ofNat 64 cap := by
    rw [← hc0, ← hO.sl_eq]; simp [GenF.Layouts.Vec.cap]
  have e104 : M.getMem (V.sp + 104#64) = ptr := by
    rw [← hO.sl_eq, h68, ← hc8, addN]; rfl
  simp only [GenF.Layouts.E.byteSize] at hbuf hpw
  have hkeep : ∀ y : Word, y.toNat < V.top.toNat → (((M.setMem (V.R0 .x10) 18446744073709551615#64).setMem
      (V.R0 .x10 + 8#64) (M.getMem (V.sp + 1056#64))).setMem (V.R0 .x10 + 16#64)
      (M.getMem (V.sp + 1064#64))).getMem y = M.getMem y := fun y hy => hO.out_keep3 _ _ _ hy
  have hB0 : ∀ y, InBlocks k.toB y → y.toNat < V.top.toNat :=
    heapAt_lt_top hO hheap fun b hb => List.mem_append_left _ hb
  have hsh : alignSize (BitVec.ofNat 64 cap <<< 4).toNat = alignSize (16 * cap) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; congr 1; omega
  have hpos : cap ≠ 0 → k.bX = [⟨ptr.toNat, alignSize (16 * cap)⟩] ∧ (⟨ptr.toNat, alignSize (16 * cap)⟩ : Hole) ∈ lv :=
    fun hcap => by
      have hbX := buf_blk (sz := 16) hbuf (by decide) hcap
      exact ⟨hbX, hheap.perm.symm.subset (by simp [hbX])⟩
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := (H r rfl).2.1.budget
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hae hD g lv ⟨ptr.toNat, alignSize (16 * cap)⟩
  unfold At Layout.Frame.At
  rv_introT h2
  rv_symTH hp stop [874, 1278] with [hL, hnD, h232, h240, e760, e104] using [hFree]
  -- `xi`'s powers' capacity zero: nothing freed
  · obtain rfl : cap = 0 := by
      have := congrArg BitVec.toNat (e760.symm.trans hc); rw [BitVec.toNat_ofNat] at this; simp at this; omega
    have hbX : k.bX = [] := BufH.zero (by simpa using hbuf)
    rw [hslot]
    refine e437_of6 hO hE hd hrun hts htsF hhv (H _ ?_).1 (by simpa [hbX] using (H r rfl).2.1) (H r rfl).2.2
      (fun y _ hy => hkeep y hy) (fun y hy => hkeep y (hB0 y hy)) rfl rfl rfl rfl
      (by rw [h232]; simp only [Cut.allocW, hae]; rfl) (by rw [h240]; simp only [Cut.allocW, hae]; rfl)
    exact (hd.fr.sp.trans hO.sp_eq).symm
  · rw [hslot]; exact (H r rfl).1.static
  -- Budget note: the run's only stop site is `deallocate`'s, freeing `xi`'s powers, impossible: the block freed is
  -- in use (`free_contract`, from `FreePre`).
  · obtain ⟨-, hbl⟩ := hpos fun e => hc (by rw [e760, e])
    rw [hslot]
    refine freePre_intro hA hbl ?_ ?_ ?_ ?_ <;> simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · rw [h240]
    · rw [e104]
    · rw [e760, hsh]
  · obtain ⟨hbX, hbl⟩ := hpos fun e => hc (by rw [e760, e])
    rw [hslot] at hret1_14 hret1_17 ⊢
    rw [h232, h240]
    obtain ⟨l', hdl, -, -, hA4, hF4⟩ := dealloc_site (offs_of_image hae) hA hbl
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h240, hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [e104])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [e760, hsh])
      hret1_14 hret1_16 (a := 2684362760#64) (by rw [hae]; rfl) rfl
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hF4
    have hst : V.env.Static (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) := by
      have hlay := V.env.layout
      have hok := V.env.alloc_ok
      unfold AllocEnv.Ok at hok
      rw [hae] at hlay hok
      simp only [AllocEnv.image] at hlay hok
      refine V.env.static_setMem hret1_15 ?_
      show 2684362760 < _ ∨ _ ≤ 2684362760
      omega
    have hE1 := (H r rfl).2.1
    rw [hbX] at hE1
    have hh1 := heapAt_free6 hE1 hA hτ hbu hdl hA4
    have hW : ∀ y : Word, V.sp.toNat ≤ y.toNat → _ := fun y h1 =>
      hF4 y (hO.mw_frame (lv := lv.erase _) (own := []) (out := fun _ => False) h1 id)
    refine e437_of6 hO hE hd hrun hts htsF hhv
      (hO.fr_ws (out := fun _ => False) (fun a ha => ha.elim) (H r rfl).1 hF4 (heapAt_sub hh1) ?_ hst
        (by rw [MachineState.code_setMem, hret1_17])) hh1
      ((hW _ (by have := (hO.out_toNat (o := 0) (by decide)).2.1; omega)).trans (H r rfl).2.2)
      (fun y h1 h2 => (hW y h1).trans (hkeep y h2))
      (fun y hy => (hF4 y (hO.mw_blk hh1 (fun a ha => ha.elim) hy)).trans (hkeep y (hB0 y hy))) rfl rfl rfl rfl
      (by simp only [Cut.allocW, hae]; rfl) (by simp only [Cut.allocW, hae]; rfl)
    rfl
  · exact absurd (by rw [← hO.sl_eq, htag]) hc

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.heapAt_free6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms heapAt_free6

/-- info: 'Rv64mc.ProofF.Walk.e437_of6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms e437_of6

/-- info: 'Rv64mc.ProofF.Walk.seg6E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg6E

end Rv64mc.ProofF.Walk
