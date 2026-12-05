/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideTot

  **Part B37's second run, its first step** (wave B2), labels 3320 to 3339: from `Sum`, the `Chain` of the two
  selectors' `IntoIter`s written at `sp + 0x520` (3329 to 3336) and `E::sum` over it (`ESumChainC`, 3339), which frees
  both selector buffers; to `Tl` at 3340 with the selectors' sum in `x10`, `x11` and the blocks still to free the
  shifted fingerprints' and record `k`'s.

  ## Main definitions

  * `shB`, `rcB`: the shifted fingerprints' buffer and record `k`'s, through their frame words

  ## Main results

  * `iterE_mk`: an `IntoIter<E>` header copied from a buffer in use
  * `heapAt_diff`: `HeapAt` after a call that freed exactly some owned blocks
  * `Vx.tl_keep2`: `Tl` across a run whose writes miss the kept blocks but the totals'
  * `tl_of_sum`: `Tl` from `Sum`, before the call
  * `Vx.b37_sum`: the run
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideNext
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.OkTail

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Blk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance
open Rv64mc.ProofF.Shared.Contracts (ESumChainC IntoIterEAtH OptIntoIterEAtH ChainHdr ESumChainPre)

/-- The shifted fingerprints' buffer, at `sp + 0xd0` of capacity `sp + 0x508`. -/
abbrev shB (R0 : Reg → Word) (M : MachineState) : List Hole :=
  eBuf (M.getMem (spOf R0 + 0xd0#64)) (M.getMem (spOf R0 + 0x508#64)).toNat

/-- Record `k`'s buffer, at `sp + 0xd8` of capacity `sp + 0xe0`. -/
abbrev rcB (R0 : Reg → Word) (M : MachineState) : List Hole :=
  eBuf (M.getMem (spOf R0 + 0xd8#64)) (M.getMem (spOf R0 + 0xe0#64)).toNat

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **An `IntoIter<E>` header copied from a buffer**: `buf = ptr` the buffer's pointer, `cap` its capacity word, `end`
the pointer past `es`, the buffer in use (8-aligned, in the heap) and `es` in it. -/
theorem iterE_mk {M M2 : MachineState} {g : Rv64mc.Heap.Llff.LHeap} {lv : List Hole}
    (hA : AllocAt env.alloc M2 g lv) {a ptr cw : Word} {es : List E} (hin : ∀ b ∈ eBuf ptr cw.toNat, b ∈ lv)
    (hc : es.length ≤ cw.toNat) (he : es = [] ∨ EsAt M ptr es) (h0 : M.getMem a = ptr)
    (h8 : M.getMem (a + 8#64) = ptr) (h16 : M.getMem (a + 16#64) = cw)
    (h24 : M.getMem (a + 24#64) = ptr + BitVec.ofNat 64 es.length <<< 4) :
    IntoIterEAtH M a (es.map Model.limbs) (eBuf ptr cw.toNat) := by
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hpos := env.bottom_pos
  have hal := le_alignSize (16 * cw.toNat)
  have hblk : cw.toNat ≠ 0 → ptr.toNat + alignSize (16 * cw.toNat) ≤ env.alloc.top ∧
      env.alloc.bottom ≤ ptr.toNat ∧
      ptr.toNat % 8 = 0 := fun hc0 => by
    have eB : eBuf ptr cw.toNat = [⟨ptr.toNat, alignSize (16 * cw.toNat)⟩] := by simp [eBuf, vBuf, hc0]
    obtain ⟨c1, c2, c3⟩ := allocAt_block hA (hin _ (by rw [eB]; exact List.mem_singleton_self _))
    exact ⟨c2, c1, c3⟩
  have hsh : BitVec.ofNat 64 es.length <<< 4 = BitVec.ofNat 64 (16 * es.length) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_mul_mod, Nat.mul_comm]
  refine ⟨ptr.toNat, cw.toNat, ptr, by rw [h0, BitVec.ofNat_toNat, BitVec.setWidth_eq], h8,
    by rw [h16, BitVec.ofNat_toNat, BitVec.setWidth_eq], by rw [h24, hsh, List.length_map], ?_, le_refl _,
    by rw [List.length_map]; omega, ?_, ?_, fun j hj => ?_⟩
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    by_cases hc0 : cw.toNat = 0
    · exact .inl ⟨by omega, by simp [eBuf, vBuf, hc0]⟩
    · exact .inr ⟨by omega, ⟨ptr.toNat, alignSize (16 * cw.toNat)⟩, by simp [eBuf, vBuf, hc0], rfl, rfl⟩
  · by_cases hc0 : cw.toNat = 0
    · rw [hc0]; exact ptr.isLt
    · have := hblk hc0; omega
  · by_cases hne : es = []
    · exact .inl (by rw [hne]; rfl)
    · have hc0 : cw.toNat ≠ 0 := by have := List.length_pos_of_ne_nil hne; omega
      have := hblk hc0
      exact .inr ⟨by omega, this.2.2⟩
  · rw [List.length_map] at hj
    rcases he with rfl | he
    · simp at hj
    · rw [List.getElem_map]; exact he j hj

/-- **`HeapAt` after a call that freed exactly its owned blocks `A`** (live set the entry's without `A`, drift `0`). -/
theorem heapAt_diff {own A X : List Hole} {spent τ : Nat} {M M' : MachineState} {g' : Rv64mc.Heap.Llff.LHeap}
    {live' : List Hole} (h : HeapAt env live0 τ0 live M (own ++ (A ++ X)) spent)
    (hpre : HeapPre env.alloc live A τ M) (hτ : τ ≤ τ0 + spent) (hA' : AllocAt env.alloc M' g' live')
    (hr : PostRel live A τ 0 live') (hl : live' = live.diff A) : HeapAt env live0 τ0 live' M' (own ++ X) spent := by
  obtain ⟨g, hA, -, hhi⟩ := hpre
  have hg : g'.list.hi ≤ τ := by
    have hb0 := GhostOk.bottom_le_hi hA.1 env.alloc_ok.2.1
    have e1 := hA.1.1
    have e2 := hA'.1.1
    have e3 := hA'.1.2.1
    by_cases ht : τ ≤ env.alloc.top
    · refine hA'.1.2.2.1.hi_le (by omega) (by omega) fun b hb => ?_
      by_cases hbl : b ∈ live
      · have := hA.1.2.2.1.stop_le_hi hbl; omega
      · have := hr.2 b hb hbl; omega
    · have := hA'.1.2.2.1.hi_le_top; omega
  have hp : live'.Perm (own ++ X ++ live0) := by
    have h1 : live.Perm (A ++ (own ++ X ++ live0)) :=
      h.perm.trans (List.perm_iff_count.2 fun a => by simp only [List.count_append]; omega)
    subst hl
    have := h1.diff_right A
    rwa [okDiff_app] at this
  exact ⟨hp, ⟨τ, g', hA', by simp, hg⟩, ⟨τ, ⟨g', hA', by simp, hg⟩, hτ⟩⟩

/-- **`Tl` across a run** whose writes are a step's over `lv` (holding the kept blocks but the totals', and the
entry's) and frame words of `wr ⊆ Wk`, given the new totals and heap: `Vx.tl_keep` without the totals' buffer among
`lv`, so that the run may write it. -/
theorem Vx.tl_keep2 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fn : List (List Form)} {ts' : List E} {bt' own : List Hole} {spent : Nat}
    {S : SideVals} {pr : E} {tsN : List E}
    (h : Tl env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm B tb fp0 fp1 k fn ts' bt' own spent S
      pr tsN)
    {lv : List Hole} (hlv : ∀ x ∈ sideOwn bL wb bp bm bk bb bfs bfm [] R0 m, x ∈ lv)
    (h0 : ∀ x ∈ live0, x ∈ lv)
    (hsub : ∀ x ∈ lv, x ∈ live) {wr : Nat → Prop} (hw : ∀ c, wr c → Wk c)
    {M' : MachineState} (hf : FrameW (fun x => StepW env lv (spOf R0) x ∨ FSb R0 wr x) m M')
    {live' : List Hole} (hlv' : ∀ x ∈ lv, x ∈ live') {regs' : Reg → Word} {ts'' : List E}
    {bt'' own' : List Hole}
    {spent' : Nat} (hT : TotalsAt R0 M' ts'' bt'')
    (hH : HeapAt env live0 τ0 live' M' (sideOwn bL wb bp bm bk bb bfs bfm bt'' R0 M' ++ own') spent')
    (r2 : regs' .x2 = spOf R0) (r24 : regs' .x24 = regs .x24) (r26 : regs' .x26 = regs .x26)
    (r27 : regs' .x27 = regs .x27) (h108 : ¬ wr 0x108) (h100 : ¬ wr 0x100) :
    Tl env l t bs live0 R0 m0 τ0 live' regs' M' bc bL wb bp bm bk bb bfs bfm B tb fp0 fp1 k fn ts'' bt'' own' spent' S
      pr tsN := by
  have hs := V.sp_toNat
  have hwt := V.win.top_le
  have hlim := V.lim
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  have ag : Agr R0 lv wr m M' := Vx.blk_agr V hA hsub (Nat.le_refl _) hf
  have w : ∀ c, c < 0x5d0 → ¬ Wk c → M'.getMem (spOf R0 + BitVec.ofNat 64 c) =
      m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c h1 h2 => agr_wk ag hw h1 h2
  have hP := sideOwn_parts (bL := bL) (wb := wb) (bp := bp) (bm := bm) (bk := bk) (bb := bb) (bfs := bfs) (bfm := bfm)
    (bt := []) (R0 := R0) (m := m)
  have hmod := h.model.1
  have hk3 := h.model.2.1
  have hW : ∀ x, (StepW env lv (spOf R0) x ∨ FSb R0 wr x) → StepW env lv (spOf R0) x ∨
      ((spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568) := fun x hx => by
    rcases hx with hx | ⟨c, -, hc, he⟩
    · exact .inl hx
    · exact .inr ⟨by omega, by omega⟩
  have fr' := V.fr_keep h.fr hf (fun x hx => (hW x hx).imp_right .inl) h0 (Nat.le_refl _) r2
  have hst := V.static fr'.frame
  have hR := h.rest.keep hA (by rw [(chkd_lens hmod.1).1]) (by rw [(chkd_lens hmod.1).2.1]) ag
    (fun c hc hwc => by have := hw c hwc; unfold Wk at this; simp [restOffs] at hc; omega)
    (fun b hb => hlv b (hP.1 b hb))
  have hsh := shp_caps (shp_sidesTo hmod.2.2.2).1 (shp_fcAt l (k + 1)).2
  have r8 : M'.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k) + 8#64) =
      m.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k) + 8#64) := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ofNat_add2]; exact w _ (by omega) (by unfold Wk; omega)
  have hF := forms_keep2 h.forms ag hw (fun x hx => hlv x (hP.2.2.2.1 x hx)) hsh.1 hsh.2
  refine ⟨fr', sd_keep h.sd ag hw r26 r27, r24.trans h.side, ?_, (w 0x170 (by decide) (by decide)).trans h.k16,
    ⟨?_, ?_⟩,
    recs_keep3 h.records ag hw (fun x hx => hlv x (hP.2.2.1 x hx)) (rest_mono hR.1 hlv') hst,
    Vx.layouts_keep2 V h.layouts ag hw (fun x hx => hlv x (hP.2.1 x hx)), rest_mono hR.1 hlv',
    ⟨⟨hF.forms.1, fun x hx => hlv' x (hF.forms.2.1 x hx), hF.forms.2.2⟩, hF.caps⟩, hT, hH,
    Vx.tr_keep' V h.transcript h.fr.proof hA hf (fun x hx => (hW x hx).imp_left fun hs' =>
      stepW_sub h0 hs') (fun x hx => hsub x (h0 x hx)) (Nat.le_refl _), h.model, h.early, h.sides_ok⟩
  · rw [ag.word (by decide) h108, ag.word (by decide) h100]; exact h.acc
  · rw [w 0xd8 (by decide) (by decide), r8]; exact h.fp.1
  · rw [w 0xe0 (by decide) (by decide), w _ (by omega) (by unfold Wk; omega)]; exact h.fp.2


/-- The selectors' buffers, at `sp + 0xf8`, `sp + 0x178` of capacities `sp + 0x4d8`, `sp + 0x4f0`. -/
abbrev selB (R0 : Reg → Word) (M : MachineState) : List Hole :=
  eBuf (M.getMem (spOf R0 + 0xf8#64)) (M.getMem (spOf R0 + 0x4d8#64)).toNat ++
    eBuf (M.getMem (spOf R0 + 0x178#64)) (M.getMem (spOf R0 + 0x4f0#64)).toNat

/-- **`Tl` from `Sum`**, before the selectors' sum: side `k` done in the Model (`side_next`), the blocks still to free
the selectors', the shifted fingerprints' and record `k`'s. -/
theorem tl_of_sum {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv}
    {tb : Model.TState} {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {S : SideVals}
    {fn : List (List Form)} {pr : E}
    (h : Sum env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts S fn pr) :
    Tl env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm B tb fp0 fp1 k fn ts bt
      (selB R0 m ++ (shB R0 m ++ rcB R0 m)) (spentTo l bc (18 + k) - alignSize (4 * GenF.Layouts.E.byteSize)) S pr
      ts := by
  have hk3 := h.model.2.1
  have hl := chkd_lens h.model.1.1
  obtain ⟨hsm, hsok⟩ := side_next h.model h.sides_ok h.blocks_ok (by omega)
  refine ⟨h.fr, h.sd, h.side, h.acc, h.k16, h.fp, h.records, h.layouts, h.rest, h.forms, h.totals, ?_, h.transcript,
    ⟨hsm, hk3, (shp_sidesTo h.model.1.2.2.2).2⟩, h.early, hsok⟩
  refine h.heap.perm_own ?_
  simp only [loopOwn, selB, shB, rcB, h.fp.1, h.fp.2]
  exact List.perm_iff_count.2 fun a => by simp only [List.count_append]; omega


/-- The frame words labels 3329 to 3336 write: the `Chain`'s 64 bytes at `sp + 0x520`. -/
def Wc (c : Nat) : Prop := 0x520 ≤ c ∧ c < 0x560

instance : DecidablePred Wc := fun _ => by unfold Wc; infer_instance

/-- **The `Chain`'s stores** (labels 3329 to 3336) write only `Wc`. -/
theorem Vx.chain_frame (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) (M : MachineState)
    (v0 v1 v2 v3 v4 v5 v6 v7 : Word) :
    FrameW (FSb R0 Wc) M ((((((((M.setMem (spOf R0 + 1312#64) v0).setMem (spOf R0 + 1320#64) v1).setMem
      (spOf R0 + 1328#64) v2).setMem (spOf R0 + 1336#64) v3).setMem (spOf R0 + 1344#64) v4).setMem
      (spOf R0 + 1352#64) v5).setMem (spOf R0 + 1360#64) v6).setMem (spOf R0 + 1368#64) v7) := by
  iterate 8 refine FrameW.setMem ?_ (Vx.blk_fsw V (by decide) (by decide))
  exact FrameW.refl _ _

/-- **A callee's frame and the stores before it** as a step's writes over `lv` (blocks in use the callee does not
own) and the stores' frame words. -/
theorem call_frameW {lv live own : List Hole} {wr : Nat → Prop} {sp : Word} {M Ms M1 : MachineState}
    (hs : FrameW (FSb R0 wr) M Ms)
    (hc : ∀ a, ¬ MayWriteH env.stackLimit env.alloc live own sp (fun _ => False) a → M1.getMem a = Ms.getMem a)
    (hlv : ∀ b ∈ lv, b ∈ live ∧ b ∉ own) : FrameW (fun x => StepW env lv sp x ∨ FSb R0 wr x) M M1 := by
  intro a ha
  rw [hc a fun hw => ha (.inl ?_), hs a fun hw => ha (.inr hw)]
  rcases hw with h | h | h | ⟨h1, h2, h3⟩
  · exact .inl h
  · exact h.elim
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, _, hm⟩ => h3 ⟨b, (hlv b hb).1, (hlv b hb).2, hm⟩⟩))

set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **Labels 3320 to 3339**: from `Sum`, the selectors' `Chain` and `E::sum` over it; to `Tl` at 3340. -/
theorem Vx.b37_sum (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nS : Nat}
    (hSC : ESumChainC env p L.sumChainIntoIterEIntoIterE.idx nS) (hnS : 0x5d0 + nS ≤ need)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv}
    {tb : Model.TState} {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {S : SideVals}
    {fn : List (List Form)} {pr : E}
    (h : Sum env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts S fn pr)
    (hk : ∀ live' regs' m', Tl env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm B tb fp0 fp1 k
      fn ts bt (shB R0 m' ++ rcB R0 m') (spentTo l bc (18 + k) - alignSize (4 * GenF.Layouts.E.byteSize)) S pr ts →
      (regs' .x10, regs' .x11) = Model.limbs ((S.fsel ++ S.tsel).foldl (· + ·) 0) →
      Run p i Q ret top rest m0 6680 regs' m') :
    Run p i Q ret top rest m0 6640 regs m := by
  intro hcd
  have hw : WindowsH env top m := V.win.after hcd
  have hp := V.hp
  have hL := V.hL
  have hs := V.sp_toNat
  have hlim := V.lim
  have h16 := V.al
  have hwt := V.win.top_le
  have T := tl_of_sum h
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
  have hR : regs .x2 = top + 18446744073709550128#64 := h.fr.sp.trans V.sp_eq
  have hfs := Vx.chain_frame V m
  have agS := fun {v0 v1 v2 v3 v4 v5 v6 v7 : Word} =>
    Vx.blk_agr V hA (lv := live) (fun _ h => h) (Nat.le_refl _) ((hfs v0 v1 v2 v3 v4 v5 v6 v7).mono fun x hx => .inr hx)
  have hnd := T.heap.perm.nodup_iff.1 (canon_nodup hA.1.2.2.1)
  have hin : ∀ b ∈ selB R0 m, b ∈ live := fun b hb =>
    T.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hb)))
  have hinF : ∀ b ∈ eBuf (m.getMem (spOf R0 + 0xf8#64)) (m.getMem (spOf R0 + 0x4d8#64)).toNat, b ∈ live :=
    fun b hb => hin b (List.mem_append_left _ hb)
  have hinT : ∀ b ∈ eBuf (m.getMem (spOf R0 + 0x178#64)) (m.getMem (spOf R0 + 0x4f0#64)).toNat, b ∈ live :=
    fun b hb => hin b (List.mem_append_right _ hb)
  have h0 : ∀ b ∈ live0, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_right _ hb)
  have hfW : ∀ x, FSb R0 Wc x → (spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568 :=
    fun x hx => by obtain ⟨c, -, hc, he⟩ := hx; exact ⟨by omega, by omega⟩
  have t520 : (spOf R0 + 1312#64).toNat = (spOf R0).toNat + 0x520 := V.frame_toNat (c := 0x520) (by decide)
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [6680] with [hL, hnS] using [hSC (some (S.fsel.map Model.limbs)) (some (S.tsel.map Model.limbs))
    (eBuf (m.getMem (spOf R0 + 0xf8#64)) (m.getMem (spOf R0 + 0x4d8#64)).toNat)
    (eBuf (m.getMem (spOf R0 + 0x178#64)) (m.getMem (spOf R0 + 0x4f0#64)).toNat) live (selB R0 m) τ]
  all_goals subst hP
  all_goals simp (disch := decide) only [Vx.blk_top V, Nat.reducePow, Nat.reduceSub, BitVec.add_zero] at *
  · have := V.stk; omega
  · exact V.static (V.fr_keep h.fr (hfs _ _ _ _ _ _ _ _) (fun x hx => .inr (.inl (hfW x hx))) h0 (Nat.le_refl _)
      h.fr.sp (lv := live)).frame
  · exact .inl ⟨by omega, by omega⟩
  · refine iterE_mk hA hinF h.fsel_cap
      (h.fsel.2.imp_right fun he => esAt_blk hA hinF h.fsel_cap he (agS.blk hinF)) ?_ ?_ ?_ ?_ <;>
    simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, blk_gs_ne, MachineState.getMem_setMem_eq,
      h.fsel.1]
  · refine iterE_mk hA hinT h.tsel_cap
      (h.tsel.imp_right fun he => esAt_blk hA hinT h.tsel_cap he (agS.blk hinT)) ?_ ?_ ?_ ?_ <;>
    simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, blk_gs_ne, MachineState.getMem_setMem_eq,
      h.ntsel]
  · exact hnd.sublist (List.IsInfix.sublist ⟨sideOwn bL wb bp bm bk bb bfs bfm bt R0 m,
      shB R0 m ++ rcB R0 m ++ live0, by simp only [selB, List.append_assoc]⟩)
  · exact fun b hb => hb
  · exact ⟨g, allocAt_frameW (sp := spOf R0) hA (hfs _ _ _ _ _ _ _ _) fun x hx =>
      notStep_frame (by omega) (Nat.le_refl _) (hfW x hx).1, hin, hτg⟩
  obtain ⟨g1, lv1, hA1, hPR1, rfl, hfree⟩ := hret1_18
  have hsub : ∀ b ∈ live.diff (selB R0 m), b ∈ live := fun b hb => List.diff_subset _ _ hb
  have hf := call_frameW (hfs _ _ _ _ _ _ _ _) (lv := live.diff (selB R0 m)) (fun a ha => hret1_14 a (by
      simp only [HeapW, updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2]; exact ha))
    fun b hb => ⟨hsub b hb, fun hb' => hfree b hb' hb⟩
  have H1 := heapAt_diff (A := selB R0 m) T.heap ⟨g, hA, hin, hτg⟩ hτ hA1 hPR1 rfl
  have ag : Agr R0 (live.diff (selB R0 m)) Wc m m1 := Vx.blk_agr V hA hsub (Nat.le_refl _) hf
  have w : ∀ c, c < 0x5d0 → ¬ Wc c → m1.getMem (spOf R0 + BitVec.ofNat 64 c) =
      m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c h1 h2 => ag.word h1 h2
  have eS : sideOwn bL wb bp bm bk bb bfs bfm bt R0 m1 = sideOwn bL wb bp bm bk bb bfs bfm bt R0 m :=
    sideOwn_congr fun c hc => w c (by simp at hc; omega) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; unfold Wc; omega)
  have eO : shB R0 m1 ++ rcB R0 m1 = shB R0 m ++ rcB R0 m := by
    simp only [shB, rcB, w 0xd0 (by decide) (by decide), w 0x508 (by decide) (by decide),
      w 0xd8 (by decide) (by decide), w 0xe0 (by decide) (by decide)]
  have hP := sideOwn_parts (bL := bL) (wb := wb) (bp := bp) (bm := bm) (bk := bk) (bb := bb) (bfs := bfs)
    (bfm := bfm) (bt := bt) (R0 := R0) (m := m)
  refine hk _ _ _ (Vx.tl_keep2 V T (lv := live.diff (selB R0 m))
    (fun x hx => H1.perm.symm.subset (List.mem_append_left _ (List.mem_append_left _ (by
      simp only [sideOwn, List.append_nil] at hx ⊢; exact List.mem_append_left _ hx))))
    (fun x hx => H1.perm.symm.subset (List.mem_append_right _ hx)) hsub (wr := Wc) (fun c hc => .inr (.inl hc.1))
    hf (fun _ h => h)
    (TotalsAt.keep T.totals ag (by unfold Wc; omega) fun x hx =>
      H1.perm.symm.subset (List.mem_append_left _ (List.mem_append_left _ (hP.2.2.2.2 x hx))))
    (own' := shB R0 m1 ++ rcB R0 m1) (by rw [eS, eO]; exact H1) (Tactic.rf_get_x2 ..) (Tactic.rf_get_x24 ..)
    (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (by unfold Wc; omega) (by unfold Wc; omega))
    (by rw [Tactic.rf_get_x10, Tactic.rf_get_x11, Prod.mk.eta, Option.getD_some, Option.getD_some,
    ← List.map_append, eSum_limbs]) (by rw [hret1_19]; simpa only [MachineState.code_setMem] using hcd)

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Blk.Vx.b37_sum' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Vx.b37_sum

end Rv64mc.ProofF.Bus.VerifyBusBalance.Blk
