/-
  Rv64mcFaithful.ProofF.Walk.PECommon

  **What the `Err` ladder's parts share** (labels 437 to 521): one step of the ladder, a `deallocate` of a block the
  cut holds (`pe_free`) or a drop of a value whose blocks it holds (`pe_drop`), keeps `ErrFin` at any register file
  with `walk`'s `sp`, the heap at the cut without the blocks freed, every word at or above `sp` and every word of the
  blocks still held (`pe_after`). `Eo`'s facts move to such a state (`pe_eo`).

  ## Main results

  * `pe_perm`, `pe_mem`, `pe_sub`, `pe_fin`, `pe_diff_app`
  * `pe_after`, `pe_free`, `pe_drop`, `pe_claimsB`, `pe_wk`, `pe_sl`, `pe_eo`
-/

import Rv64mcFaithful.ProofF.Walk.P6Err
import Rv64mcFaithful.ProofF.Shared.Lemmas.DropBridge

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK layout_move)
open Rv64mc.ProofF.Layout (addN InBlocks)

variable {V : Ent} {L : Link} {need : Nat}

/-- **A permutation of lists of blocks by counts.** -/
theorem pe_perm {l l' : List Hole} (h : ∀ a, l.count a = l'.count a) : l.Perm l' := List.perm_iff_count.2 h

/-- A block a cut holds is in use. -/
theorem pe_mem {M : MachineState} {lv own : List Hole} {j oc : Nat}
    (hh : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) {b : Hole} (hb : b ∈ own) : b ∈ lv :=
  hh.perm.symm.subset (List.mem_append_left _ hb)

/-- **A part of the blocks a cut holds**: distinct and in use. -/
theorem pe_sub {M : MachineState} {lv own rest bs B : List Hole} {j oc : Nat}
    (hh : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) (hp : own.Perm (rest ++ bs)) (hB : B.Perm bs) :
    B.Nodup ∧ ∀ b ∈ B, b ∈ lv := by
  have hn : (rest ++ bs).Nodup := hp.nodup_iff.1 hh.nodup
  refine ⟨hB.nodup_iff.2 (List.nodup_append.1 hn).2.1, fun b hb => pe_mem hh (hp.symm.subset ?_)⟩
  exact List.mem_append_right _ (hB.subset hb)

/-- **`ErrFin` at any register file with `walk`'s `sp`.** -/
theorem pe_fin (hO : Ok V L need) {r r' : Reg → Word} {M : MachineState}
    (h : Cut.ErrFin V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M) (h2 : r' .x2 = V.sp) :
    Cut.ErrFin V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r' M :=
  ⟨{ h.fr with sp := h2.trans hO.sp_eq.symm }, h.tag, h.model⟩

/-- `(B ++ X).diff B = X`. -/
theorem pe_diff_app (B X : List Hole) : (B ++ X).diff B = X := by
  induction B with
  | nil => simp
  | cons b B ih => simp [List.diff_cons, ih]

/-- **After a step within `StepW`**: `ErrFin` at any register file with `walk`'s `sp`, every word at or above `sp`
kept, every word of the blocks the cut still holds kept. -/
theorem pe_after (hO : Ok V L need) {lv' rest : List Hole} {r : Reg → Word} {M M2 : MachineState} {j oc : Nat}
    (hfin : Cut.ErrFin V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M)
    (hf : FrameW (StepW V.env lv' V.sp) M M2)
    (hh : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv' M2 rest j oc) (hS : V.env.Static M2)
    (hc : M2.code = M.code) :
    (∀ r' : Reg → Word, r' .x2 = V.sp → Cut.ErrFin V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r' M2) ∧
      (∀ y : Word, V.sp.toNat ≤ y.toNat → M2.getMem y = M.getMem y) ∧ BK M M2 rest := by
  have hk : ∀ y : Word, V.sp.toNat ≤ y.toNat → M2.getMem y = M.getMem y := fun y h1 =>
    hf y (hO.mw_frame (lv := lv') (own := []) (out := fun _ => False) h1 id)
  refine ⟨fun r' h2 => ⟨hO.fr_ws (out := fun _ => False) (fun a ha => ha.elim) hfin.fr hf (heapAt_sub hh) h2 hS hc,
    ?_, hfin.model⟩, hk, fun y hy => hf y (hO.mw_blk hh (fun a ha => ha.elim) hy)⟩
  have := (hO.out_toNat (o := 0) (by decide)).2.1
  have := hO.frn
  rw [hk _ (by omega)]
  exact hfin.tag

/-- **One `deallocate` of a block `b` the cut holds**, and the `used` update after it: `pe_after`'s facts, the heap
at the cut without `b`. -/
theorem pe_free (hO : Ok V L need) {own rest lv : List Hole} {b : Hole} {r regs r1 : Reg → Word}
    {M m1 : MachineState} {j oc τ : Nat} {g : LHeap}
    (hfin : Cut.ErrFin V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M)
    (hh : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) (hp : own.Perm (rest ++ [b]))
    (hA : AllocAt V.env.alloc M g lv) (hτ : g.list.hi ≤ τ)
    (hbu : τ + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf j + oc)
    (h2 : regs .x2 = V.sp) (h10 : regs .x10 = 0xa0002010#64) (h11 : (regs .x11).toNat = b.addr)
    (h13 : alignSize (regs .x13).toNat = b.size)
    (hf : FrameW (Alloc.Hyps.DeallocW V.env g.list regs M) M m1)
    (hpost : Alloc.Hyps.DeallocPost g.list regs M r1 m1) (hS : V.env.Static m1) (hc : m1.code = M.code) :
    (∀ r' : Reg → Word, r' .x2 = V.sp → Cut.ErrFin V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r'
        (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11))) ∧
      (∃ lv', Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv'
        (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) rest j oc) ∧
      (∀ y : Word, V.sp.toNat ≤ y.toNat →
        (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)).getMem y = M.getMem y) ∧
      BK M (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) rest := by
  have hae := hO.fx.ctx.hae
  have hh' := heapAt_perm6 hh hp
  have hbl : b ∈ lv := pe_mem hh' (List.mem_append_right _ (List.mem_singleton_self b))
  obtain ⟨l', hdl, -, -, hA4, hF4⟩ := dealloc_site (offs_of_image hae) hA hbl
    (by rw [h10, hae]; rfl) h11 h13 hf hpost (a := 2684362760#64) (by rw [hae]; rfl) rfl
  rw [h2] at hF4
  have hst : V.env.Static (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) := by
    have hlay := V.env.layout
    have hok := V.env.alloc_ok
    unfold AllocEnv.Ok at hok
    rw [hae] at hlay hok
    simp only [AllocEnv.image] at hlay hok
    refine V.env.static_setMem hS ?_
    show 2684362760 < _ ∨ _ ≤ 2684362760
    omega
  have hh1 := heapAt_free6 hh' hA hτ hbu hdl hA4
  obtain ⟨h1, h2', h3⟩ := pe_after hO hfin hF4 hh1 hst (by rw [MachineState.code_setMem, hc])
  exact ⟨h1, ⟨_, hh1⟩, h2', h3⟩

/-- **One drop of a value whose blocks `B` (a permutation of `bs`) the cut holds**: `pe_after`'s facts, the heap at
the cut without `bs`. -/
theorem pe_drop (hO : Ok V L need) {own rest bs B lv live' : List Hole} {r rr : Reg → Word} {M m1 : MachineState}
    {j oc τ : Nat} {g g' : LHeap}
    (hfin : Cut.ErrFin V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M)
    (hh : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) (hp : own.Perm (rest ++ bs)) (hB : B.Perm bs)
    (hA : AllocAt V.env.alloc M g lv) (hτ : g.list.hi ≤ τ)
    (hbu : τ + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf j + oc) (hrr : rr .x2 = V.sp)
    (hf : ∀ a, ¬ HeapW V.env lv B (fun _ _ _ => False) rr M a → m1.getMem a = M.getMem a)
    (hA1 : AllocAt V.env.alloc m1 g' live') (hrel : PostRel lv B τ 0 live')
    (hD : Drop.VecVecForm.DropPost lv B live') (hS : V.env.Static m1) (hc : m1.code = M.code) :
    (∀ r' : Reg → Word, r' .x2 = V.sp → Cut.ErrFin V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r' m1) ∧
      (∃ lv', Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv' m1 rest j oc) ∧
      (∀ y : Word, V.sp.toNat ≤ y.toNat → m1.getMem y = M.getMem y) ∧ BK M m1 rest := by
  have hh' := heapAt_perm6 hh hp
  have hF : FrameW (StepW V.env live' V.sp) M m1 := fun a ha => hf a fun hw => ha (by
    rw [← hrr]
    rcases hw with h | h | h | ⟨h1, h2, hpr⟩
    · exact .inl h
    · exact h.elim
    · exact .inr (.inr (.inl h))
    · refine .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, _, hm⟩ => hpr ⟨b, ?_, fun hbB => hD.2 b hbB hb, hm⟩⟩))
      rw [hD.1] at hb
      exact List.diff_subset _ _ hb)
  have hg : g'.list.hi ≤ τ := by
    have := post_hi hA.1 hτ hA1.1 hrel V.env.alloc_ok.2.1
    omega
  have hperm : live'.Perm (rest ++ V.live) := by
    rw [hD.1, List.Perm.diff_left lv hB]
    refine (hh'.perm.diff_right bs).trans ?_
    refine (List.Perm.diff_right bs (l₁ := rest ++ bs ++ V.live) (l₂ := bs ++ (rest ++ V.live))
      (pe_perm fun a => by simp only [List.count_append]; omega)).trans ?_
    rw [pe_diff_app]
  have hh1 : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ live' m1 rest j oc :=
    ⟨hperm, fun b hb => hh'.fresh b (List.mem_append_left _ hb),
      hh'.nodup.sublist (List.sublist_append_left _ _), ⟨τ, ⟨g', hA1, by simp, hg⟩, hbu⟩, hh'.charged⟩
  obtain ⟨h1, h2', h3⟩ := pe_after hO hfin hF hh1 hS hc
  exact ⟨h1, ⟨_, hh1⟩, h2', h3⟩

open LeanVM.Protocol.Verifier in
open Rv64mc.ProofF.Layout.DropBridge (vecB_perm oldBlocks_eq vec_header ofNat_add ofNat_toNat) in
/-- **A `Vec<ColumnClaim>`'s blocks in the drop's order**, and its length within its capacity. -/
theorem pe_claimsB {M : MachineState} {a : Word} {cs : List ColumnClaim} {bk : List Hole}
    (h : ColumnClaimsAtH M a cs bk) :
    (Drop.Bus.claimsB M a.toNat).Perm bk ∧ Drop.VecVecForm.hlen M a.toNat ≤ Drop.VecVecForm.hcap M a.toNat := by
  refine ⟨vecB_perm (by decide) (fun c' p x eb hc he => ?_) (ofNat_toNat a) h, ?_⟩
  · exact .of_eq (oldBlocks_eq (by decide) (ofNat_add hc _) he.1)
  · obtain ⟨-, -, hL, hle, -⟩ := vec_header (ofNat_toNat a) h
    omega

/-- **Frame words kept** in `WK`'s form, from every word at or above `sp` kept. -/
theorem pe_wk (hO : Ok V L need) {M M' : MachineState}
    (hk : ∀ y : Word, V.sp.toNat ≤ y.toNat → M'.getMem y = M.getMem y) {o n : Nat} (hn : o + n < 0x620) :
    WK M M' (Cut.sl V.R0 o) (Cut.sl V.R0 o) n := fun o' h1 _ => by
  have := hO.frn
  rw [addN]
  show M'.getMem (Cut.sl V.R0 (o + o')) = M.getMem (Cut.sl V.R0 (o + o'))
  rw [hO.sl_eq]
  exact hk _ (by rw [hO.sl_toNat (by omega)]; omega)

/-- A frame slot kept, from every word at or above `sp` kept. -/
theorem pe_sl (hO : Ok V L need) {M M' : MachineState}
    (hk : ∀ y : Word, V.sp.toNat ≤ y.toNat → M'.getMem y = M.getMem y) {o : Nat} (ho : o < 0x620) :
    M'.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o) := by
  rw [hO.sl_eq]; exact hk _ (by rw [hO.sl_toNat ho]; omega)

/-- **`Eo` after a step**: `ErrFin` at the new state, the registers `Eo` names kept, the frame and the layout's
blocks kept. -/
theorem pe_eo (hO : Ok V L need) {bA bL bH bO : List Hole} {r r' : Reg → Word} {M M' : MachineState}
    (h : Cut.Eo V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M bA bL bH bO)
    (hfin : Cut.ErrFin V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r' M')
    (hk : ∀ y : Word, V.sp.toNat ≤ y.toNat → M'.getMem y = M.getMem y) (hb : BK M M' bL)
    (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) (e21 : r' .x21 = r .x21) (e8 : r' .x8 = r .x8)
    (e25 : r' .x25 = r .x25) (e20 : r' .x20 = r .x20) :
    Cut.Eo V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r' M' bA bL bH bO := by
  obtain ⟨-, hann, ⟨l, hl⟩, hhv, ⟨a25, a20⟩, ⟨c, o1, o2, o3⟩⟩ := h
  exact ⟨hfin, by rw [e26, e27]; exact hann, ⟨l, layout_move hl (pe_wk hO hk (by decide)) hb⟩,
    by rw [e21, e8]; exact hhv, ⟨e25.trans a25, e20.trans a20⟩,
    ⟨c, (pe_sl hO hk (by decide)).trans o1, o2, by rw [pe_sl hO hk (by decide)]; exact o3⟩⟩

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.pe_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pe_perm

/-- info: 'Rv64mc.ProofF.Walk.pe_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pe_mem

/-- info: 'Rv64mc.ProofF.Walk.pe_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pe_sub

/-- info: 'Rv64mc.ProofF.Walk.pe_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pe_fin

/-- info: 'Rv64mc.ProofF.Walk.pe_diff_app' depends on axioms: [propext] -/
#guard_msgs in #print axioms pe_diff_app

/-- info: 'Rv64mc.ProofF.Walk.pe_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pe_after

/-- info: 'Rv64mc.ProofF.Walk.pe_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pe_free

/-- info: 'Rv64mc.ProofF.Walk.pe_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pe_drop

/-- info: 'Rv64mc.ProofF.Walk.pe_claimsB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pe_claimsB

/-- info: 'Rv64mc.ProofF.Walk.pe_wk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pe_wk

/-- info: 'Rv64mc.ProofF.Walk.pe_sl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pe_sl

/-- info: 'Rv64mc.ProofF.Walk.pe_eo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pe_eo

end Rv64mc.ProofF.Walk
