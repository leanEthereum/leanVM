/-
  Rv64mcFaithful.ProofF.Walk.P8CG

  **The public claims' grow** (labels 807 to 810): from `S807c`, the claims full, `grow_one` (809) on the claims'
  header at `sp + 0x328` to `max (2 len) 4`, their buffer moved by the byte copy (the claims' points kept in their
  blocks); back to label 784 with room (`S784c`). The grow's stop halts only without `Room`, bounded by
  `Cut.budget_own`.

  ## Main definitions

  * `H8c`

  ## Main results

  * `growW_ws8c`, `bk8c`, `S807c.charge8c`, `heapAt_keep8c`, `S807c.grow8c`, `seg8cG`
-/

import Rv64mcFaithful.ProofF.Walk.P8CCommon
import Rv64mcFaithful.ProofF.Walk.P7Rsv

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (BK)
open Rv64mc.ProofF.Layout (InBlocks)
open Rv64mc.ProofF.Auto (AllocAtS GrowNew GrowHdrW)

variable {V : Ent} {L : Link} {need : Nat}

/-- The claims' header's capacity and pointer words, from `sp`. -/
abbrev H8c (sp a : Word) : Prop := sp.toNat + 808 ≤ a.toNat ∧ a.toNat < sp.toNat + 824

/-- **A grow of the claims' header within `WS` over `H8c`**, for blocks in use other than the freed buffer. -/
theorem growW_ws8c (hO : Ok V L need) {lv lvp own : List Hole} {Rg : Reg → Word} {M m1 : MachineState}
    (hRg : Rg .x2 = V.sp)
    (hk : ∀ a, ¬ GrowHdrW V.env lv own (V.sp + 808#64) Rg M a → m1.getMem a = M.getMem a)
    (hp : ∀ b ∈ lvp, b ∈ lv ∧ b ∉ own) : FrameW (WS V lvp (H8c V.sp)) M m1 := fun a ha => hk a fun hw => by
  have hfrn := hO.frn
  have e0 : (V.sp + 808#64).toNat = V.sp.toNat + 808 := hO.sl_toNat (by decide)
  unfold GrowHdrW HeapW MayWriteH at hw
  rw [hRg] at hw
  apply ha
  rcases hw with h | h | h | ⟨h1, h3, hp'⟩
  · exact .inl h
  · refine .inr (.inl ?_)
    unfold H8c
    rcases h with rfl | rfl
    · rw [e0]; omega
    · rw [show (V.sp + 808#64 + 8).toNat = V.sp.toNat + 816 by bv_omega]; omega
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨h1, h3, fun ⟨b, hb, _, hm⟩ => hp' ⟨b, (hp b hb).1, (hp b hb).2, hm⟩⟩))

/-- **Blocks held at a cut kept** by a run within `WS` over `H8c` that protects them. -/
theorem bk8c (hO : Ok V L need) {M M' : MachineState} {lv lvp own bs : List Hole} {j oc : Nat}
    (hH : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) (hf : FrameW (WS V lvp (H8c V.sp)) M M')
    (hown : ∀ b ∈ bs, b ∈ own) (hlvp : ∀ b ∈ bs, b ∈ lvp) : BK M M' bs := fun y ⟨b, hb, hm⟩ => by
  have hly := V.env.layout
  have hfrn := hO.frn
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  have hi := (hH.fresh b (hown b hb)).2
  unfold InHeapB at hi
  simp only [Hole.Mem, Hole.stop] at hm
  refine hf y ?_
  rintro (h | h | h | ⟨-, -, h⟩)
  · omega
  · omega
  · omega
  · exact h ⟨b, hlvp b hb, List.not_mem_nil, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **The grow's charge**: the push onto the full claims is `ocPub`'s next push, within `walk`'s own buffers. -/
theorem S807c.charge8c {v : Cut.V} {k : Cut.Bk} {n : Nat} {bQ : List Hole} {b : Hole} {lv : List Hole}
    {r : Reg → Word} {M : MachineState} (hS : S807c V v k n bQ b lv r M) :
    Cut.ocPub v.bus v.evs v.m0p.variableCount (n + 1) n + alignSize (48 * max (2 * len8c v n) 4) =
      Cut.ocPub v.bus v.evs v.m0p.variableCount (n + 1) (n + 1) ∧
    Cut.ocPub v.bus v.evs v.m0p.variableCount (n + 1) (n + 1) ≤ walkOwnP V.bc V.pi V.pf := by
  have hm := hS.model
  have hn := hS.idx
  have ep := Cut.ocPub_push (bus := v.bus) (evs := v.evs) v.m0p.variableCount (n + 1) n hm.c.g.b.lenT_le_capT
  rw [Cut.pushesB_one, show Cut.lenT v.bus v.evs + n = len8c v n from rfl, hS.claims.2.2] at ep
  simp only [Nat.lt_irrefl, ↓reduceIte, GenF.Layouts.ColumnClaim.byteSize] at ep
  exact ⟨ep.symm, hm.c.ocPub_le8 hm.m0 (by omega) (by omega)⟩

/-- **The blocks a grow keeps**: a cut's blocks other than the freed buffer `O`, and the entry's, are in use and
outside `O`. -/
theorem heapAt_keep8c {M : MachineState} {lv T O E P B : List Hole} {j oc : Nat}
    (hH : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (T ++ (O ++ (E ++ (P ++ B)))) j oc) :
    ∀ x ∈ T ++ E ++ P ++ B ++ V.live, x ∈ lv ∧ x ∉ O := fun x hx => by
  have hnd2 := List.nodup_append.1 hH.nodup
  have hnd3 := List.nodup_append.1 hnd2.2.1
  rcases List.mem_append.1 hx with hx | hx
  · rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_append.1 hx with hx | hx
        · exact ⟨heapAt_mem8 hH (List.mem_append_left _ hx),
            fun ho => hnd2.2.2 x hx x (List.mem_append_left _ ho) rfl⟩
        · exact ⟨heapAt_mem8 hH (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hx))),
            fun ho => hnd3.2.2 x ho x (List.mem_append_left _ hx) rfl⟩
      · have hx' : x ∈ E ++ (P ++ B) := List.mem_append_right _ (List.mem_append_left _ hx)
        exact ⟨heapAt_mem8 hH (List.mem_append_right _ (List.mem_append_right _ hx')),
          fun ho => hnd3.2.2 x ho x hx' rfl⟩
    · have hx' : x ∈ E ++ (P ++ B) := List.mem_append_right _ (List.mem_append_right _ hx)
      exact ⟨heapAt_mem8 hH (List.mem_append_right _ (List.mem_append_right _ hx')),
        fun ho => hnd3.2.2 x ho x hx' rfl⟩
  · exact ⟨heapAt_sub hH x hx, fun ho => (hH.fresh x (List.mem_append_right _ (List.mem_append_left _ ho))).1 hx⟩

-- The assembly of `S784c` after the grow: the claims moved, the frame, the point, the zip, the clone and the heap
-- each kept across the grow's write set.
set_option maxHeartbeats 950000 in
/-- **`S784c` after the grow** (labels 809, 810): the grow's new block for the old claims' buffer, the claims moved
to it at `max (2 len) 4`, the push charged; the registers `B8c` reads kept by the callee. -/
theorem S807c.grow8c (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {n : Nat} {bQ : List Hole} {b : Hole}
    {lv : List Hole} {r : Reg → Word} {M : MachineState} (hS : S807c V v k n bQ b lv r M) {g : LHeap} {τc : Nat}
    (hbud : τc + walkOwnP V.bc V.pi V.pf ≤
      V.τ + Cut.spentTo V.bc V.pi V.pf 8 + Cut.ocPub v.bus v.evs v.m0p.variableCount (n + 1) n)
    {Rg : Reg → Word} (hRg : Rg .x2 = V.sp) {m1 : MachineState}
    (hk : ∀ a, ¬ GrowHdrW V.env lv (oldBlocks (len8c v n) (M.getMem (Cut.sl V.R0 0x330)).toNat 48)
      (V.sp + 808#64) Rg M a → m1.getMem a = M.getMem a)
    (hst : V.env.Static m1) (hcd : m1.code = M.code) {q : Nat} {g' : LHeap}
    (hN : GrowNew V.env g lv τc (len8c v n) (M.getMem (Cut.sl V.R0 0x330)).toNat (max (2 * len8c v n) 4) 8 48 q
      g' m1)
    (hc1 : memNat m1 (V.sp + 808#64).toNat = max (2 * len8c v n) 4)
    (hq1 : memNat m1 ((V.sp + 808#64).toNat + 8) = q)
    (hcp : Copied M m1 (M.getMem (Cut.sl V.R0 0x330)).toNat q (48 * len8c v n))
    {r' : Reg → Word} (h2 : r' .x2 = V.sp) (h8 : r' .x8 = r .x8) (h9 : r' .x9 = r .x9) (h18 : r' .x18 = r .x18)
    (h19 : r' .x19 = r .x19) (h20 : r' .x20 = r .x20) (h21 : r' .x21 = r .x21) (h23 : r' .x23 = r .x23)
    (h24 : r' .x24 = r .x24) (h26 : r' .x26 = r .x26) (h27 : r' .x27 = r .x27) :
    ∃ bQ' lv', S784c V v k n bQ' b lv' r' m1 := by
  have hfrn := hO.frn
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  have hm := hS.model
  have hn2 := hS.idx
  have hlen := hm.cs8c_length (n := n) (by omega)
  obtain ⟨hcv, hcw, hfull⟩ := hS.claims
  have hb60 := cap8c hm (by omega) hcv (m := len8c v n + 1) (by omega)
  obtain ⟨ecap, -⟩ := capTo_full GenF.Layouts.ColumnClaim.byteSize hfull
  rw [ecap] at hb60
  obtain ⟨c, hc64, hc0, hl0, hB⟩ := Cut.ClaimBuf.of_vec8 hcv
  have ec : c = len8c v n := by
    have h := congrArg BitVec.toNat (hc0.symm.trans hcw)
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64, Nat.mod_eq_of_lt (by omega)] at h
  subst ec
  have e8 : Cut.sl V.R0 0x328 + 8#64 = Cut.sl V.R0 0x330 := by rw [Cut.sl, Cut.sl, BitVec.add_assoc]; rfl
  have e16 : Cut.sl V.R0 0x328 + 16#64 = Cut.sl V.R0 0x338 := by rw [Cut.sl, Cut.sl, BitVec.add_assoc]; rfl
  rw [e8] at hB
  rw [e16] at hl0
  obtain ⟨buf, ebs, hle, -, hpl, hbuf, hel, hE, hbs⟩ := hB
  have hold := Rv64mc.ProofF.Layout.BuildLayout.FReserve.bufH_old hbuf (by decide)
  generalize hnc : max (2 * len8c v n) 4 = nc at hN hc1 ecap
  have hnc4 : 4 ≤ nc := by omega
  have hncl : len8c v n < nc := by omega
  have hH : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M
      (k.toM ++ (oldBlocks (len8c v n) (M.getMem (Cut.sl V.R0 0x330)).toNat 48 ++ (ebs.flatten ++ (k.bP ++ [b]))))
      8 (Cut.ocPub v.bus v.evs v.m0p.variableCount (n + 1) n) := by
    have := hS.heap
    rw [hbs, hold] at this
    simpa only [List.append_assoc] using this
  have hfrs := hH.fresh
  have hlvp : ∀ x ∈ k.toM ++ ebs.flatten ++ k.bP ++ [b] ++ V.live, x ∈ lv ∧
      x ∉ oldBlocks (len8c v n) (M.getMem (Cut.sl V.R0 0x330)).toNat 48 := heapAt_keep8c hH
  have hf := growW_ws8c hO hRg hk hlvp
  have hsl : ∀ o, o < 0x620 → o ≠ 808 → o ≠ 816 → m1.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o) :=
    fun o ho h1 h3 => by rw [hO.sl_eq]; exact hk _ (hO.notGrow7 hRg ho h1 h3)
  have hown : ∀ x ∈ k.toM ++ ebs.flatten ++ k.bP ++ [b], x ∈
      k.toM ++ (oldBlocks (len8c v n) (M.getMem (Cut.sl V.R0 0x330)).toNat 48 ++ (ebs.flatten ++ (k.bP ++ [b]))) :=
    fun x hx => by
      have h : ∀ T E P B O : List Hole, x ∈ T ++ E ++ P ++ B → x ∈ T ++ (O ++ (E ++ (P ++ B))) := by
        intro T E P B O h; simp only [List.mem_append] at h ⊢; tauto
      exact h _ _ _ _ _ hx
  have hBK : BK M m1 (k.toM ++ ebs.flatten ++ k.bP ++ [b]) :=
    bk8c hO hH hf hown fun x hx => List.mem_append_left _ hx
  have hF := hO.fix8_keep hS.fix hS.heap
    (fun x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))) hf
    (fun y hy => by unfold O8; omega)
    (fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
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
  have hp8 : len8c v n ≠ 0 → (M.getMem (Cut.sl V.R0 0x330)).toNat % 8 = 0 := fun h0 => by
    have ho : oldBlocks (len8c v n) (M.getMem (Cut.sl V.R0 0x330)).toNat 48 =
        [⟨(M.getMem (Cut.sl V.R0 0x330)).toNat, alignSize (48 * len8c v n)⟩] := by
      rw [oldBlocks, ite_eq_right_of_eq_false _ _ (eq_false h0)]
    exact (hfrs ⟨(M.getMem (Cut.sl V.R0 0x330)).toNat, alignSize (48 * len8c v n)⟩
      (List.mem_append_right _ (List.mem_append_left _ (by rw [ho]; exact List.mem_singleton_self _)))).2.2.2
  have hCB := ClaimBuf.grow7 (m1 := m1) (Q := m1.getMem (Cut.sl V.R0 0x330)) (nc := nc) hle hpl hel hE hp8
    (by rw [hQ]; exact hN.al8) (by omega) (by omega) (by rw [hQ]; omega) (by omega) (by omega) (by rw [hQ]; exact hcp)
    fun x hx y h1 h3 => hBK y ⟨x, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)), h1, h3⟩
  -- the heap
  obtain ⟨hch, hchw⟩ := hS.charge8c
  rw [hnc] at hch
  have hH' := heapAt_grow7 (O := k.toM) hH hbud hN (by omega) hchw
  -- the kept words and blocks
  have hfE : FrameW (fun y => m1.getMem y ≠ M.getMem y) M m1 := fun y h => not_not.1 h
  obtain ⟨⟨hpt, hpc, hpc0⟩, g20, g26, g2427, g21⟩ := hS.point
  obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9⟩ := hS.zip
  obtain ⟨g9, g1918, g8⟩ := hS.rg
  refine ⟨⟨q, alignSize (48 * nc)⟩ :: ebs.flatten,
    growLive lv (len8c v n) (M.getMem (Cut.sl V.R0 0x330)).toNat 48 q nc,
    ⟨hF, hm, hn2, h23.trans hS.slotReg, ⟨⟨?_, ?_, ?_⟩, ?_, h26.trans g26, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  -- the point
  · refine EVecAtH.keep hpt hfE ⟨?_, ?_, ?_⟩ fun x hx y h1 h3 =>
    not_not.2 (hBK y ⟨x, List.mem_append_left _ (List.mem_append_right _ hx), h1, h3⟩)
    all_goals exact not_not.2 (by
      rw [Cut.sl, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact hsl _ (by decide) (by decide) (by decide))
  · rw [hsl 0x340 (by decide) (by decide) (by decide)]; exact hpc
  · rw [hsl 0xc0 (by decide) (by decide) (by decide), hsl 0x348 (by decide) (by decide) (by decide)]; exact hpc0
  · rw [h20, g20, hsl 0x348 (by decide) (by decide) (by decide)]
  · rw [h24, h27]; exact g2427
  · rw [h21, g21, hsl 0x58 (by decide) (by decide) (by decide)]
  -- the zip
  · exact (hsl 0x418 (by decide) (by decide) (by decide)).trans z0
  · exact (hsl 0x420 (by decide) (by decide) (by decide)).trans z1
  · exact (hsl 0x428 (by decide) (by decide) (by decide)).trans z2
  · exact (hsl 0x430 (by decide) (by decide) (by decide)).trans z3
  · exact (hsl 0x438 (by decide) (by decide) (by decide)).trans z4
  · exact (hsl 0x440 (by decide) (by decide) (by decide)).trans z5
  · exact (hsl 0x448 (by decide) (by decide) (by decide)).trans z6
  · exact (hsl 0x450 (by decide) (by decide) (by decide)).trans z7
  · exact (hsl 0x458 (by decide) (by decide) (by decide)).trans z8
  · exact (hsl 0x460 (by decide) (by decide) (by decide)).trans z9
  -- the clone
  · refine EVecAtH.keep hS.clone hfE ⟨?_, ?_, ?_⟩ fun x hx y h1 h3 =>
      not_not.2 (hBK y ⟨x, List.mem_append_right _ hx, h1, h3⟩)
    all_goals exact not_not.2 (by
      rw [Cut.sl, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact hsl _ (by decide) (by decide) (by decide))
  -- the registers
  · exact h9.trans g9
  · rw [h19, h18]; exact g1918
  · exact h8.trans g8
  -- the transcript
  · exact hO.tr_ws (fun y hy => by omega)
      (fun y hy => by simp only [GenF.Layouts.Transcript.byteSize]; omega) hS.transcript hf
      (fun x hx => List.mem_append_right _ hx)
  -- the claims
  · rw [hQ] at hCB
    refine Cut.ClaimBuf.to_vec8 hCB hcap ?_ ?_
    · rw [e8]
    · rw [e16, hsl 0x338 (by decide) (by decide) (by decide), hl0]
  · rw [hcap, ecap]
  · rw [ecap]; exact hncl
  -- the heap
  · simpa only [List.append_assoc, List.cons_append] using hH'

set_option rv_sym.heap true in
/-- **Labels 807 to 810**: from `S807c`, the grow to label 784 with room, at the new claims' blocks. -/
theorem seg8cG (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {n : Nat} {bQ : List Hole} {b : Hole}
    {lv : List Hole} {r : Reg → Word} {M : MachineState} (hS : S807c V v k n bQ b lv r M)
    (k784 : ∀ bQ' lv' r' M', S784c V v k n bQ' b lv' r' M' → At V 1568 r' M') : At V 1614 r M := by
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
  have hb60 := cap8c hm (by have := hS.idx; omega) hcv (m := len8c v n) (by omega)
  rw [hfull] at hb60
  obtain ⟨c, hc64, hc0, -, hB⟩ := Cut.ClaimBuf.of_vec8 hcv
  have ec : c = len8c v n := by
    have h := congrArg BitVec.toNat (hc0.symm.trans hcw)
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64, Nat.mod_eq_of_lt (by omega)] at h
  subst ec
  have e8 : Cut.sl V.R0 0x328 + 8#64 = Cut.sl V.R0 0x330 := by rw [Cut.sl, Cut.sl, BitVec.add_assoc]; rfl
  rw [e8] at hB
  obtain ⟨buf, ebs, -, -, -, hbuf, -, -, hbs⟩ := hB
  have hold := Rv64mc.ProofF.Layout.BuildLayout.FReserve.bufH_old hbuf (by decide)
  have hg := hgr.siteHdr hae (g := g) (lv := lv) hτ (a := V.sp + 808#64) (cap := len8c v n)
    (ptr := (M.getMem (Cut.sl V.R0 0x330)).toNat) (s := 48) (n := max (2 * len8c v n) 4) hold.symm
  have e808 : (V.sp + 808#64).toNat = V.sp.toNat + 808 := hO.sl_toNat (by decide)
  have e816 : (V.sp + 816#64).toNat = (V.sp + 808#64).toNat + 8 := by
    rw [hO.sl_toNat (by decide), e808]
  obtain ⟨hch, hchw⟩ := hS.charge8c
  have hbl : ∀ x ∈ buf, x ∈ lv := fun x hx => heapAt_mem8 hS.heap (by simp [hbs, hx])
  unfold At Layout.Frame.At
  have hR' := h2
  rv_introT hR'
  rv_symTH hp stop [1568] with [hL, hnG] using [hg]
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
    -- Budget note: `grow_one` stops only without `Room` for the new buffer's `alignSize (48 max (2 len) 4)`
    -- above `τc`, which `Cut.budget_own` at `j = 8` (own `ocPub (n + 1) n`) bounds by `walkP` above the entry's
    -- `τ`: the grow is the push charged in `ocPub (n + 1) (n + 1)` (`Cut.ocPub_push`, `Cut.pushesB_one` at the
    -- count `capTo`), within `walkOwnP` (`RunC.ocPub_le8` at `k = n + 1 ≤ 2`, `p = n + 1 ≤ 3`).
    have hb := Cut.budget_own (own := Cut.ocPub v.bus v.evs v.m0p.variableCount (n + 1) n) hbud
      (by rw [hch]; exact hchw)
    exact hnr (by unfold Room at hRm ⊢; omega)
  · -- the grow done: room for the push
    obtain ⟨q, g', hN, hc1, hq1, hcp⟩ := hret1_16
    rw [hold] at hret1_14
    obtain ⟨bQ', lv', hS'⟩ := S807c.grow8c hO hS hbud (Rg := _) rfl hret1_14 hret1_15 hret1_17 hN hc1 hq1 hcp
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..)
      (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x23 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
    exact k784 _ _ _ _ hS'

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.growW_ws8c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms growW_ws8c

/-- info: 'Rv64mc.ProofF.Walk.bk8c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bk8c

/-- info: 'Rv64mc.ProofF.Walk.S807c.charge8c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms S807c.charge8c

/-- info: 'Rv64mc.ProofF.Walk.heapAt_keep8c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms heapAt_keep8c

/-- info: 'Rv64mc.ProofF.Walk.S807c.grow8c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms S807c.grow8c

/-- info: 'Rv64mc.ProofF.Walk.seg8cG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg8cG

end Rv64mc.ProofF.Walk
