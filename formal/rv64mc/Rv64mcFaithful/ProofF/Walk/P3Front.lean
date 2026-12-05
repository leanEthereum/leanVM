/-
  Rv64mcFaithful.ProofF.Walk.P3Front

  **P3's front** (labels 215 to 231, 323 to 331): from `C2`, `build_layout`'s `Err` forwarded into the slot (to
  `E501`); else the layout moved from `sp + 0x418` to `sp + 0x4f0` (`memcpy` 224 and the stores 228 to 230), the
  stack's log checked within `16 ..= 30` (its `Err` code `0x1c` to `E498`), to `S232`.

  ## Main definitions

  * `S232`

  ## Main results

  * `wk_layout`, `segLay`
  * `front_post`, `front_stack`
-/

import Rv64mcFaithful.ProofF.Walk.P3Model
import Rv64mcFaithful.ProofF.Walk.P3Common
import Rv64mcFaithful.ProofF.Walk.P2Err
import Rv64mcFaithful.ProofF.Shared.Lemmas.Bytes

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Walk.Cut (C2 E501 E498 Bk)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK layout_move)
open Rv64mc.ProofF.Layout.Tables (getMem_sl_ne)

variable {V : Ent} {L : Link} {need : Nat}

/-- **Label 232**: the layout at `sp + 0x4f0`, its stack's log within `16 ..= 30` (`RunA` at `v`); `C2`'s registers
and buffers but the layout's result slot. -/
structure S232 (V : Ent) (v : Cut.V) (k : Bk) (lv : List Hole) (r : Reg → Word) (M : MachineState) : Prop where
  fr : Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M
  run : Cut.RunA V.bc V.pi V.pf v
  slot : r .x23 = V.R0 .x10
  rate : r .x19 = Cut.rateOf v.ann
  alloc : r .x25 = Cut.allocW V.env ∧ r .x20 = Cut.allocW V.env + 8#64
  ann : Cut.AnnBuf (r .x26) (r .x27) k.bA
  rows : Cut.RowsBuf M (r .x24) (Cut.rowsOf v.ann) k.bR
  words : Cut.PubWords V.pi V.R0 M
  transcript : Cut.Tr V.env V.pbs V.R0 M v.t1
  layout : Cut.LayAt V.R0 M v.l k.bL
  heap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.bA ++ k.bR ++ k.bL) 3 (alignSize 48)

/-- **The layout's 192 bytes moved** by three stored words and a `memcpy` of the rest. -/
theorem wk_layout (hO : Ok V L need) {M m1 : MachineState}
    (hb : ∀ k, k < (168#64).toNat → m1.getByte (V.sp + 1288#64 + BitVec.ofNat 64 k) =
      M.getByte (V.sp + 1072#64 + BitVec.ofNat 64 k)) :
    WK M (((m1.setMem (V.sp + 1264#64) (M.getMem (V.sp + 1048#64))).setMem (V.sp + 1272#64)
      (M.getMem (V.sp + 1056#64))).setMem (V.sp + 1280#64) (M.getMem (V.sp + 1064#64)))
      (V.sp + 1048#64) (V.sp + 1264#64) 192 := by
  have hfr := hO.frn
  have hal : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  intro o ho h8
  rw [addK_addK, addK_addK]
  by_cases h24 : o < 24
  · have : o = 0 ∨ o = 8 ∨ o = 16 := by omega
    rcases this with rfl | rfl | rfl
    · rw [getMem_sl_ne (by decide), getMem_sl_ne (by decide), MachineState.getMem_setMem_eq]
    · rw [getMem_sl_ne (by decide), MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_eq]
  · rw [getMem_sl_ne (ofNat_ne (by omega) (by omega) (by omega)),
      getMem_sl_ne (ofNat_ne (by omega) (by omega) (by omega)),
      getMem_sl_ne (ofNat_ne (by omega) (by omega) (by omega)),
      show 1264 + o = 1288 + (o - 24) by omega, show 1048 + o = 1072 + (o - 24) by omega, ← addK_addK,
      ← addK_addK V.sp 1072]
    exact word_of_bytes (n := 168) (by rw [hO.sl_toNat (by decide)]; omega) (by rw [hO.sl_toNat (by decide)]; omega)
      (by rw [hO.sl_toNat (by decide)]; omega) (by rw [hO.sl_toNat (by decide)]; omega) (by omega) (by omega) hb

/-- **After the layout's move** (labels 224 to 230): `memcpy`'s post and the three stores keep the frame, the heap,
the rows, the public input's words and the transcript, and put the layout at `sp + 0x4f0`. -/
theorem front_post (hO : Ok V L need) {v : Cut.V} {k : Bk} {lv : List Hole} {r : Reg → Word}
    {M m1 : MachineState} {l : Model.LayoutRust} {p : Word}
    (hfr : Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M)
    (hheap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.bA ++ k.bR ++ k.bL) 3 (alignSize 48))
    (hlay : LayoutAtH M (V.sp + 1048#64) l (V.R0 .x11) k.bL) (hrows : Cut.RowsBuf M p (Cut.rowsOf v.ann) k.bR)
    (hwords : Cut.PubWords V.pi V.R0 M) (htr : Cut.Tr V.env V.pbs V.R0 M v.t1)
    (h14 : FrameW (StackW V.env V.sp (fun a => (V.sp + 1288#64).toNat / 8 * 8 ≤ a.toNat ∧
      a.toNat < (V.sp + 1288#64).toNat + (168#64).toNat)) M m1)
    (h16 : ∀ k, k < (168#64).toNat → m1.getByte (V.sp + 1288#64 + BitVec.ofNat 64 k) =
      M.getByte (V.sp + 1072#64 + BitVec.ofNat 64 k))
    (h18 : m1.code = M.code) :
    (∀ regs : Reg → Word, regs .x2 = V.sp → Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ regs
        (((m1.setMem (V.sp + 1264#64) (M.getMem (V.sp + 1048#64))).setMem (V.sp + 1272#64)
          (M.getMem (V.sp + 1056#64))).setMem (V.sp + 1280#64) (M.getMem (V.sp + 1064#64)))) ∧
      Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv
        (((m1.setMem (V.sp + 1264#64) (M.getMem (V.sp + 1048#64))).setMem (V.sp + 1272#64)
          (M.getMem (V.sp + 1056#64))).setMem (V.sp + 1280#64) (M.getMem (V.sp + 1064#64)))
        (k.bA ++ k.bR ++ k.bL) 3 (alignSize 48) ∧
      Cut.LayAt V.R0 (((m1.setMem (V.sp + 1264#64) (M.getMem (V.sp + 1048#64))).setMem (V.sp + 1272#64)
          (M.getMem (V.sp + 1056#64))).setMem (V.sp + 1280#64) (M.getMem (V.sp + 1064#64))) l k.bL ∧
      Cut.RowsBuf (((m1.setMem (V.sp + 1264#64) (M.getMem (V.sp + 1048#64))).setMem (V.sp + 1272#64)
          (M.getMem (V.sp + 1056#64))).setMem (V.sp + 1280#64) (M.getMem (V.sp + 1064#64))) p
        (Cut.rowsOf v.ann) k.bR ∧
      Cut.PubWords V.pi V.R0 (((m1.setMem (V.sp + 1264#64) (M.getMem (V.sp + 1048#64))).setMem (V.sp + 1272#64)
          (M.getMem (V.sp + 1056#64))).setMem (V.sp + 1280#64) (M.getMem (V.sp + 1064#64))) ∧
      Cut.Tr V.env V.pbs V.R0 (((m1.setMem (V.sp + 1264#64) (M.getMem (V.sp + 1048#64))).setMem (V.sp + 1272#64)
          (M.getMem (V.sp + 1056#64))).setMem (V.sp + 1280#64) (M.getMem (V.sp + 1064#64))) v.t1 := by
  have hfrn := hO.frn
  have e1288 := hO.sl_toNat (o := 1288) (by decide)
  have hw : ∀ {o : Nat}, 0x4f0 ≤ o → o + 8 ≤ 0x5b0 → V.env.stackLimit.toNat ≤ (V.sp + BitVec.ofNat 64 o).toNat ∧
      ((V.sp + BitVec.ofNat 64 o).toNat < V.sp.toNat ∨ (V.sp.toNat + 0x4f0 ≤ (V.sp + BitVec.ofNat 64 o).toNat ∧
        (V.sp + BitVec.ofNat 64 o).toNat < V.sp.toNat + 0x5b0)) := fun h1 h2 => by
    rw [hO.sl_toNat (by omega)]; omega
  have hW : FrameW (fun a => V.env.stackLimit.toNat ≤ a.toNat ∧ (a.toNat < V.sp.toNat ∨
      (V.sp.toNat + 0x4f0 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x5b0))) M
      (((m1.setMem (V.sp + 1264#64) (M.getMem (V.sp + 1048#64))).setMem (V.sp + 1272#64)
        (M.getMem (V.sp + 1056#64))).setMem (V.sp + 1280#64) (M.getMem (V.sp + 1064#64))) :=
    (((h14.mono fun a ha => by
      rcases ha with ha | ha
      · exact ⟨ha.1, .inl ha.2⟩
      · rw [e1288] at ha; simp only [show (168#64).toNat = 168 from rfl] at ha; omega).setMem
      (hw (by decide) (by decide))).setMem (hw (by decide) (by decide))).setMem (hw (by decide) (by decide))
  have hB := bk_stk hheap hW fun a ha => ha.1
  refine ⟨fun regs h2 => hO.fr_stk hfr hW (fun a ha => ⟨ha.1, by omega⟩) h2
      (V.env.static_frameW hfr.static hW fun a ha => .inr (by have := V.env.layout; omega))
      (by simp only [MachineState.code_setMem, h18]), heapAt_stk hheap hW fun a ha => ha.1, ?_, ?_,
    hO.words_keep hwords hW fun a ha => by omega, hO.tr_keep htr hW fun a ha => ⟨ha.1, by omega, by omega⟩⟩
  · unfold Cut.LayAt; rw [hO.sl_eq]; exact layout_move hlay (wk_layout hO h16) hB.right
  · refine hrows.keep hB.left.right ?_
    obtain ⟨-, hbuf, -⟩ := hrows
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, hbe, hba, hbs⟩
    · omega
    · have := heapAt_bnd hheap b (by simp [hbe])
      have := le_alignSize 48
      omega

/-- **The stack's log read at `sp + 0x598`** (label 225): the layout's word, past the three stores. -/
theorem front_stack (hO : Ok V L need) {M1 : MachineState} {l : Model.LayoutRust} {bL : List Hole} {w0 w1 w2 : Word}
    (h : Cut.LayAt V.R0 (((M1.setMem (V.sp + 1264#64) w0).setMem (V.sp + 1272#64) w1).setMem (V.sp + 1280#64) w2) l
      bL) : M1.getMem (V.sp + 1432#64) = BitVec.ofNat 64 l.stackLog ∧ l.stackLog < 2 ^ 64 := by
  have h8 := h.2.2.2.2.2.2.2.2.1
  rw [hO.sl_eq, addK_addK] at h8
  simp only [GenF.Layouts.Layout.stack_log, Nat.reduceAdd] at h8
  rw [getMem_sl_ne (by decide), getMem_sl_ne (by decide), getMem_sl_ne (by decide)] at h8
  exact ⟨h8, h.2.2.1⟩

set_option rv_sym.heap true in
/-- **Labels 215 to 231, 323 to 331**: from `C2`, to `E501` (`build_layout`'s `Err`), `E498` (the stack's log out of
range) or `S232`. -/
theorem segLay (hO : Ok V L need) (hK : ∀ v k lv r M, S232 V v k lv r M → At V 464 r M) (hE1 : KE501 V)
    (hE2 : KE498 V) (v : Cut.V) : K2 V v := by
  intro k lv r M hC
  obtain ⟨hfr, ⟨hns, hck⟩, hnf, h23, h19, ⟨h25, h20⟩, hann, hrows, hwords, htr, hres⟩ := hC
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  obtain ⟨nC, hmc, hnC⟩ := hO.callees.memcpy
  have h2 : r .x2 = V.sp := hfr.sp.trans hO.sp_eq
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  obtain ⟨e0, ht, hb⟩ := hO.out_toNat (o := 0) (by decide)
  simp only [hO.sl_eq] at hres
  rcases hbl : Model.buildLayoutRust V.bc.len (Cut.lmOf v.ann) (Cut.rowsOf v.ann) with _ | l
  · rw [hbl] at hres
    obtain ⟨htag, hheap⟩ := hres
    simp only [Cut.errTag, GenF.Layouts.ResultSummary.Err.tag] at htag
    unfold At Layout.Frame.At
    have hR := And.intro h2 h23
    rv_introT hR
    rv_symTH hp stop [464, 996, 1002] with [htag, hL, hnC] using [hmc]
    all_goals try exact absurd htag hc
    all_goals try exact absurd htag hc_1
    have H := fun (r' : Reg → Word) (h2' : r' .x2 = r .x2) => hO.err3 hfr hheap h2' 18446744073709551615#64
      (M.getMem (V.sp + 1056#64)) (M.getMem (V.sp + 1064#64))
    refine hE1 k.bA k.bR lv _ _ ⟨⟨(H _ ((Tactic.rf_get_x2 ..).trans h2.symm)).1, (H r rfl).2.2.trans rfl,
      Cut.errFin_built hns hck hbl hnf⟩, by rw [Tactic.rf_get_x26, Tactic.rf_get_x27]; exact hann,
      by rw [Tactic.rf_get_x24]; exact hrows.2.1,
      ⟨(Tactic.rf_get_x25 ..).trans h25, (Tactic.rf_get_x20 ..).trans h20⟩, ⟨3, alignSize 48, (H r rfl).2.1⟩⟩
  · rw [hbl] at hres
    obtain ⟨hne, hlay, hheap⟩ := hres
    simp only [Cut.errTag, GenF.Layouts.ResultSummary.Err.tag] at hne
    unfold At Layout.Frame.At
    have hR := And.intro h2 h23
    rv_introT hR
    rv_symTH hp stop [464, 996, 1002] with [hL, hnC] using [hmc]
    · exact absurd hc hne
    · exact hfr.static
    · exact hO.readOk (by decide) (by decide)
    all_goals obtain ⟨f3, hh3, hl3, hr3, hw3, ht3⟩ :=
      front_post hO hfr hheap hlay hrows hwords htr hret1_14 hret1_16 hret1_18
    all_goals obtain ⟨hsl, hlt⟩ := front_stack hO hl3
    all_goals rw [hsl] at hc
    · have hs : ¬ (16 ≤ l.stackLog ∧ l.stackLog ≤ 30) := fun ⟨h1, h3⟩ => by revert hc; bv_omega
      have H := fun (r' : Reg → Word) (h2' : r' .x2 = r .x2) => hO.err2 (f3 r h2) hh3 h2' 18446744073709551615#64
        28#64
      refine hE2 k.bA k.bR k.bL lv _ _ ⟨⟨(H _ ((Tactic.rf_get_x2 ..).trans h2.symm)).1, (H r rfl).2.2.trans rfl,
        Cut.errFin_stack hns hck hbl hs hnf⟩, by rw [Tactic.rf_get_x26, Tactic.rf_get_x27]; exact hann,
        by rw [Tactic.rf_get_x24]; exact hrows.2.1, ⟨l, ?_⟩,
        ⟨(Tactic.rf_get_x25 ..).trans h25, (Tactic.rf_get_x20 ..).trans h20⟩, ⟨3, alignSize 48, (H r rfl).2.1⟩⟩
      unfold Cut.LayAt at hl3 ⊢
      refine layout_move hl3 (fun o ho _ => hO.out_keep2 _ _ ?_) (fun y hy => hO.out_keep2 _ _ ?_)
      · rw [hO.sl_eq, addK_addK, hO.sl_toNat (by omega)]; omega
      · exact heapAt_lt_top hO hh3 (fun b hb => by simp [hb]) y hy
    · have hs : 16 ≤ l.stackLog ∧ l.stackLog ≤ 30 := by constructor <;> (revert hc; bv_omega)
      exact hK { v with l := l } k lv _ _ ⟨f3 _ (Tactic.rf_get_x2 ..), ⟨hns, hck, hbl, hs, hnf⟩,
        Tactic.rf_get_x23 .., (Tactic.rf_get_x19 ..).trans h19,
        ⟨(Tactic.rf_get_x25 ..).trans h25, (Tactic.rf_get_x20 ..).trans h20⟩,
        by rw [Tactic.rf_get_x26, Tactic.rf_get_x27]; exact hann, by rw [Tactic.rf_get_x24]; exact hr3, hw3, ht3,
        hl3, hh3⟩

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.wk_layout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.wk_layout

/-- info: 'Rv64mc.ProofF.Walk.front_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.front_post

/-- info: 'Rv64mc.ProofF.Walk.front_stack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.front_stack

/-- info: 'Rv64mc.ProofF.Walk.segLay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.segLay

end Rv64mc.ProofF.Walk
