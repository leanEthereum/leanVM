/-
  Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Grow

  **`grow_one` on a full side** of the `Flushes` (`Flushes::pair`'s pushes, in `state_derived` and `counted`): from a
  cut of the pushes and `GrowSpecT.siteHdr`'s post, the cut at the drift plus the new buffer (`pushP`), the side over
  its new buffer with its old elements' bytes copied, and the words the grow keeps.

  ## Main results

  * `memNat_of`, `getMem_of_memNat`, `oldBlocks_eq24`
  * `grow_core`, `grow_cut`, `PB.perm`, `PB.regs`, `PB.store`, `hdrOk_side`, `stop_push`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Exit
import Rv64mcFaithful.ProofF.Shared.Lemmas.Bytes

namespace Rv64mc.ProofF.Layout.StateDerived

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Auto (GrowNew GrowHdrW)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK)
open Rv64mc.GenF.Verifier.Layout.Flushes.StateDerived (Link)

theorem memNat_of {M : MachineState} {w : Word} {c : Nat} (h : M.getMem w = BitVec.ofNat 64 c) (hc : c < 2 ^ 64) :
    memNat M w.toNat = c := by
  unfold memNat; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

theorem getMem_of_memNat {M : MachineState} {w : Word} {n c : Nat} (hw : w.toNat = n) (h : memNat M n = c) :
    M.getMem w = BitVec.ofNat 64 c := by
  unfold memNat at h
  have e : BitVec.ofNat 64 n = w := by rw [← hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e] at h; rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem oldBlocks_eq24 {ptr : Word} {cap : Nat} {buf : List Hole} (h : BufH ptr (24 * cap) buf) :
    oldBlocks cap ptr.toNat 24 = buf := by
  unfold oldBlocks
  rcases h with ⟨h0, rfl⟩ | ⟨h0, b, rfl, hb1, hb2⟩
  · simp [show cap = 0 by omega]
  · simp only [show cap ≠ 0 by omega, ↓reduceIte, List.cons.injEq, and_true]
    rw [← hb1, ← hb2]

variable {V : Ent} {L : Link} {needC needG : Nat} {f : Flushes} {npc nfp : Form} {ebs nbs fbs : List Hole}

/-- **A full side regrown, at any frame** (`len = cap`): the side at offset `o` of the header, its buffer's block
`Pb` in the cut's `B` (with the rest `R`), its elements' blocks `Eb` in use and apart from the header; from
`GrowSpecT.siteHdr`'s post at drift `D`, the ghost heap at `D + pushP cap` with the new buffer's block for `Pb`,
the frame, every word from `sp` to `top` kept, the side over the new buffer, its new header's capacity and pointer,
the new block not in use before, the blocks in use but `Pb` still in use, and every word kept outside `Pb` and the
header's two words the grow writes. -/
theorem grow_core (hI : Img V) {D : Nat} {B Pb R : List Hole} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hH : HA V D B M g lv) (hFr : FrameW (HeapW V.env V.live V.own FlushesOut V.R0 V.m0) V.m0 M)
    (hB : B.Perm (Pb ++ R)) {o : Nat} (ho : o = 0 ∨ o = 24) {xs : List (List Form)} {Eb : List Hole}
    {cap : Nat} {ptr : Word} (hv : FormVecsAtH M (V.R0 .x10 + BitVec.ofNat 64 o) xs (Pb ++ Eb))
    (hc : M.getMem (V.R0 .x10 + BitVec.ofNat 64 o) = BitVec.ofNat 64 cap) (hcap : cap < 2 ^ 64)
    (hp : M.getMem (V.R0 .x10 + BitVec.ofNat 64 (o + 8)) = ptr) (hb : BufH ptr (24 * cap) Pb)
    (hfull : xs.length = cap)
    (hEb : ∀ b ∈ Eb, b ∈ lv ∧ b ∉ Pb ∧ ((V.R0 .x10).toNat + 48 ≤ b.addr ∨ b.stop ≤ (V.R0 .x10).toNat))
    {sp : Word} (hsp : V.env.stackLimit.toNat ≤ sp.toNat ∧ sp.toNat ≤ V.top.toNat) {Rc : Reg → Word}
    {M' : MachineState} (hRc : Rc .x2 = sp)
    (hfr : FrameW (GrowHdrW V.env lv Pb (V.R0 .x10 + BitVec.ofNat 64 o) Rc M) M M')
    (hpo : ∃ q g', GrowNew V.env g lv (V.τ + D) cap ptr.toNat (max (2 * cap) 4) 8 24 q g' M' ∧
      memNat M' (V.R0 .x10 + BitVec.ofNat 64 o).toNat = max (2 * cap) 4 ∧
      memNat M' ((V.R0 .x10 + BitVec.ofNat 64 o).toNat + 8) = q ∧ Copied M M' ptr.toNat q (24 * cap)) :
    ∃ (q : Word) (nb : Hole) (g' : LHeap) (lv' : List Hole),
      HA V (D + pushP cap) ([nb] ++ R) M' g' lv' ∧
      FrameW (HeapW V.env V.live V.own FlushesOut V.R0 V.m0) V.m0 M' ∧
      (∀ y : Word, sp.toNat ≤ y.toNat → y.toNat < V.top.toNat → M'.getMem y = M.getMem y) ∧
      FormVecsAtH M' (V.R0 .x10 + BitVec.ofNat 64 o) xs ([nb] ++ Eb) ∧
      M'.getMem (V.R0 .x10 + BitVec.ofNat 64 o) = BitVec.ofNat 64 (max (2 * cap) 4) ∧
      M'.getMem (V.R0 .x10 + BitVec.ofNat 64 (o + 8)) = q ∧ BufH q (24 * max (2 * cap) 4) [nb] ∧
      max (2 * cap) 4 < 2 ^ 64 ∧ nb ∉ lv ∧ (∀ b ∈ lv, b ∉ Pb → b ∈ lv') ∧
      ∀ y : Word, ((∃ c ∈ lv, c ∉ Pb ∧ c.Mem y.toNat ∧
          (y.toNat < (V.R0 .x10).toNat ∨ (V.R0 .x10).toNat + 48 ≤ y.toNat)) ∨
        ((V.R0 .x10).toNat ≤ y.toNat ∧ y.toNat < (V.R0 .x10).toNat + 48 ∧
          y.toNat ≠ (V.R0 .x10).toNat + o ∧ y.toNat ≠ (V.R0 .x10).toNat + o + 8)) →
        M'.getMem y = M.getMem y := by
  have hi : V.env.alloc.heap = 0xa0002008 ∧ V.env.alloc.statSize = 48 ∧ V.env.alloc.bottom = 0x20000000 ∧
      V.env.alloc.top = 0x78000000 := by
    rw [hI.hae]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hss := V.env.stat_le_stack
  have := hI.top_le; have := hI.slim; have := hI.stk; obtain ⟨hsp1, hsp2⟩ := hsp
  have ha48 := hI.a48
  obtain ⟨q, g', hG, hcm, hqm, hcp⟩ := hpo
  have eo : ∀ k, k < 48 → (V.R0 .x10 + BitVec.ofNat 64 k).toNat = (V.R0 .x10).toNat + k := fun k hk =>
    toNat_add_ofNat (a := V.R0 .x10) (k := k) (by omega)
  have hoo : o + 16 < 48 := by omega
  have hPbB : ∀ b ∈ Pb, b ∈ B := fun b hb => hB.symm.subset (List.mem_append_left _ hb)
  have hRB : ∀ b ∈ R, b ∈ B := fun b hb => hB.symm.subset (List.mem_append_right _ hb)
  have hh := hI.hdr
  simp only [GenF.Layouts.Flushes.byteSize] at hh
  -- the words the grow keeps
  have kp : ∀ y : Word, ¬ (V.env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < sp.toNat) →
      y.toNat ≠ (V.R0 .x10).toNat + o → y.toNat ≠ (V.R0 .x10).toNat + o + 8 →
      ¬ (V.env.alloc.heap ≤ y.toNat ∧ y.toNat < V.env.alloc.heap + V.env.alloc.statSize) →
      (¬ (V.env.alloc.bottom ≤ y.toNat ∧ y.toNat < V.env.alloc.top) ∨ Prot lv Pb y.toNat) →
      M'.getMem y = M.getMem y := fun y h1 h2 h3 h4 h5 => hfr y (by
    rintro (h | h | h | ⟨h6, h7, h8⟩)
    · rw [hRc] at h; exact h1 h
    · rcases h with h | h
      · exact h2 (by rw [h, eo o (by omega)])
      · have e : (V.R0 .x10 + BitVec.ofNat 64 o + 8).toNat = (V.R0 .x10).toNat + o + 8 := by
          show (V.R0 .x10 + BitVec.ofNat 64 o + 8#64).toNat = _
          rw [Layout.addN]; exact toNat_add_ofNat (a := V.R0 .x10) (k := o + 8) (by omega)
        exact h3 (by rw [h, e])
    · exact h4 h
    · rcases h5 with h5 | h5
      · exact h5 ⟨h6, h7⟩
      · exact h8 h5)
  have kall : ∀ y : Word, ((∃ c ∈ lv, c ∉ Pb ∧ c.Mem y.toNat ∧
        (y.toNat < (V.R0 .x10).toNat ∨ (V.R0 .x10).toNat + 48 ≤ y.toNat)) ∨
      ((V.R0 .x10).toNat ≤ y.toNat ∧ y.toNat < (V.R0 .x10).toNat + 48 ∧
        y.toNat ≠ (V.R0 .x10).toNat + o ∧ y.toNat ≠ (V.R0 .x10).toNat + o + 8)) →
      M'.getMem y = M.getMem y := by
    rintro y (⟨c, hc, hcP, hm, hy⟩ | ⟨h1, h2, h3, h4⟩)
    · have := blk_img hI.hae hH.1 hc
      simp only [Hole.Mem, Hole.stop] at hm
      exact kp y (by omega) (by omega) (by omega) (by omega)
        (.inr ⟨c, hc, hcP, by simp only [Hole.Mem, Hole.stop]; omega⟩)
    · rcases hh.2 with ⟨h5, h6⟩ | ⟨c, hc, hco, h5, h6⟩
      · exact kp y (by omega) h3 h4 (by omega) (.inl (by omega))
      · have := hI.live_heap hc
        simp only [Hole.stop] at h6
        have hck := hI.mem_diff hc hco
        exact kp y (by omega) h3 h4 (by omega) (.inr ⟨c, hH.memK hck, fun h => hH.notK (hPbB c h) hck,
          by simp only [Hole.Mem, Hole.stop]; omega⟩)
  -- the new header and buffer
  have hov := hG.noOvf
  unfold GrowOvf at hov
  have hq1 := hG.lo
  have hq2 := hG.hi
  have hq8 := hG.al8
  have hasz := le_alignSize (24 * max (2 * cap) 4)
  have hnc : max (2 * cap) 4 < 2 ^ 64 := by omega
  have hq64 : q < 2 ^ 64 := by omega
  have hc' : M'.getMem (V.R0 .x10 + BitVec.ofNat 64 o) = BitVec.ofNat 64 (max (2 * cap) 4) :=
    getMem_of_memNat rfl hcm
  have hp' : M'.getMem (V.R0 .x10 + BitVec.ofNat 64 o + 8#64) = BitVec.ofNat 64 q :=
    getMem_of_memNat (by rw [Layout.addN, eo (o + 8) (by omega), eo o (by omega)]; omega) hqm
  obtain ⟨cap', buf, ebs', hc0, hl0, -, hlt, hov', -, -, -⟩ := Layout.VecAtH.arr hv
  rw [show BitVec.ofNat 64 GenF.Layouts.Vec.cap = 0#64 from rfl, BitVec.add_zero] at hc0
  simp only [GenF.Layouts.Vec.byteSize, show BitVec.ofNat 64 GenF.Layouts.Vec.ptr = 8#64 from rfl,
    show BitVec.ofNat 64 GenF.Layouts.Vec.len = 16#64 from rfl] at hov' hl0
  have hcc : cap' = cap := by
    have h1 := congrArg BitVec.toNat (hc0.symm.trans hc)
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hcap] at h1
  subst hcc
  have hp8 : M.getMem (V.R0 .x10 + BitVec.ofNat 64 o + 8#64) = ptr := by rw [Layout.addN]; exact hp
  rw [hp8] at hov'
  have hl' : M'.getMem (V.R0 .x10 + BitVec.ofNat 64 o + 16#64) = BitVec.ofNat 64 xs.length := by
    rw [← hl0]
    have e : (V.R0 .x10 + BitVec.ofNat 64 o + 16#64).toNat = (V.R0 .x10).toNat + (o + 16) := by
      rw [Layout.addN]; exact eo (o + 16) (by omega)
    exact kall _ (.inr ⟨by omega, by omega, by omega, by omega⟩)
  have hpa : 0 < cap' → ptr.toNat % 8 = 0 := fun h0 => by
    rcases hb with ⟨h, -⟩ | ⟨-, b, rfl, hb1, -⟩
    · omega
    · rw [← hb1]; exact (blk_img hI.hae hH.1 (hH.memB (hPbB b (List.mem_singleton_self b)))).2.2.1
  have ea : ∀ (w : Word) (x : Nat), w + BitVec.ofNat 64 x = BitVec.ofNat 64 (w.toNat + x) := fun w x => by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]
  have hV' := vecs_grow (nb := ⟨q, alignSize (24 * max (2 * cap') 4)⟩) (nc := max (2 * cap') 4) hv hc hlt hp8 hb
    hc' hp' hl' (by omega) hnc (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq64]; omega)
    (.inr ⟨by omega, _, rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq64], rfl⟩)
    (fun k hk o' ho' h8 => by
      rw [Layout.addN, Layout.addN, ea, ea, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq64]
      exact word_of_bytes_nat hq8 (hpa (by omega)) (by omega) hov' (by omega) (by omega) hcp)
    (fun y ⟨b, hb', hm⟩ => by
      obtain ⟨hbl, hbP, hba⟩ := hEb b hb'
      simp only [Hole.Mem, Hole.stop] at hm hba
      exact kall y (.inl ⟨b, hbl, hbP, by simp only [Hole.Mem, Hole.stop]; omega, by omega⟩))
  -- the live set
  have hl1 : lv.Perm (Pb ++ (R ++ V.live.diff V.own)) :=
    hH.2.1.trans (by rw [← List.append_assoc]; exact hB.append_right _)
  have hperm' : (growLive lv cap' ptr.toNat 24 q (max (2 * cap') 4)).Perm
      ([⟨q, alignSize (24 * max (2 * cap') 4)⟩] ++ R ++ V.live.diff V.own) := by
    unfold growLive
    rcases hb with ⟨h0, rfl⟩ | ⟨h0, ob, rfl, hb1, hb2⟩
    · simp only [show cap' = 0 by omega, ↓reduceIte, List.cons_append]
      exact hl1.cons _
    · simp only [show cap' ≠ 0 by omega, ↓reduceIte, List.cons_append]
      have hob : ob ∈ lv := hl1.symm.subset (List.mem_append_left _ (List.mem_singleton_self ob))
      have hne : (⟨q, alignSize (24 * max (2 * cap') 4)⟩ : Hole) ≠ ⟨ptr.toNat, alignSize (24 * cap')⟩ := by
        intro h; apply hG.fresh; rw [h, ← hb1, ← hb2]; exact hob
      rw [List.erase_cons_tail (by simpa using hne)]
      rw [show (⟨ptr.toNat, alignSize (24 * cap')⟩ : Hole) = ob by rw [← hb1, ← hb2]]
      refine List.Perm.cons _ ?_
      have := hl1.erase ob
      rwa [List.singleton_append, List.erase_cons_head] at this
  have hkeep : ∀ b ∈ lv, b ∉ Pb → b ∈ growLive lv cap' ptr.toNat 24 q (max (2 * cap') 4) := fun b hb' hbP => by
    unfold growLive
    rcases hb with ⟨h0, rfl⟩ | ⟨h0, ob, rfl, hb1, hb2⟩
    · simp only [show cap' = 0 by omega, ↓reduceIte]; exact List.mem_cons_of_mem _ hb'
    · simp only [show cap' ≠ 0 by omega, ↓reduceIte]
      have hne : b ≠ ⟨ptr.toNat, alignSize (24 * cap')⟩ := fun h => hbP (by
        rw [h, show (⟨ptr.toNat, alignSize (24 * cap')⟩ : Hole) = ob by rw [← hb1, ← hb2]]
        exact List.mem_singleton_self ob)
      exact (List.mem_erase_of_ne hne).2 (List.mem_cons_of_mem _ hb')
  have hP' : pushP cap' = alignSize (24 * max (2 * cap') 4) := by simp only [pushP, GenF.Layouts.Vec.byteSize]
  refine ⟨BitVec.ofNat 64 q, _, g', _, ⟨hG.mem, hperm', fun b hb' => ?_, by have := hG.top; omega⟩,
    hFr.trans hfr fun x hx => ?_, fun y h1 h3 => ?_, hV', hc', by rw [← Layout.addN]; exact hp',
    .inr ⟨by omega, _, rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq64], rfl⟩, hnc, hG.fresh, hkeep, kall⟩
  · rcases List.mem_append.1 hb' with hb' | hb'
    · rw [List.mem_singleton.1 hb']
      by_cases hown : (⟨q, alignSize (24 * max (2 * cap') 4)⟩ : Hole) ∈ V.own
      · exact .inl hown
      · refine .inr ⟨fun hl => hG.fresh (hH.memK (hI.mem_diff hl hown)), ?_⟩
        have := hG.rel.2 _ hG.live hG.fresh
        omega
    · rcases hH.2.2.1 b (hRB b hb') with h | ⟨h, h'⟩
      · exact .inl h
      · exact .inr ⟨h, by omega⟩
  · rcases hx with h | h | h | ⟨h1, h3, hpr⟩
    · rw [hRc] at h; exact .inl ⟨h.1, by rw [hI.hsp]; omega⟩
    · refine .inr (.inl ?_)
      rcases h with h | h
      · exact (hdr_word hI (k := o) (by omega) (by rw [h, eo o (by omega)])).2.1
      · refine (hdr_word hI (k := o + 8) (by omega) ?_).2.1
        rw [h]; show (V.R0 .x10 + BitVec.ofNat 64 o + 8#64).toNat = _
        rw [Layout.addN]; exact eo (o + 8) (by omega)
    · exact .inr (.inr (.inl h))
    · refine .inr (.inr (.inr ⟨h1, h3, fun ⟨c, hc, hco, hm⟩ => hpr ⟨c, hH.memK (hI.mem_diff hc hco),
        fun h => hH.notK (hPbB c h) (hI.mem_diff hc hco), hm⟩⟩))
  · -- a frame slot
    rcases hh.2 with ⟨h5, h6⟩ | ⟨c, hc, -, h5, h6⟩
    · exact kp y (by omega) (by omega) (by omega) (by omega) (.inl (by omega))
    · have := hI.live_heap hc
      simp only [Hole.stop] at h6
      exact kp y (by omega) (by omega) (by omega) (by omega) (.inl (by omega))

/-- **A full side regrown** (`grow_core` at `state_derived`'s frame): the cut at `D + pushP cap` with the new
buffer's block for `Pb`, and `grow_core`'s other facts. -/
theorem grow_cut (hO : Ok V L needC needG f npc nfp ebs nbs fbs) {D : Nat} {B Pb R : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hP : PB V D B r M g lv)
    (hB : B.Perm (Pb ++ R)) {o : Nat} (ho : o = 0 ∨ o = 24) {xs : List (List Form)} {Eb : List Hole}
    {cap : Nat} {ptr : Word} (hv : FormVecsAtH M (V.R0 .x10 + BitVec.ofNat 64 o) xs (Pb ++ Eb))
    (hc : M.getMem (V.R0 .x10 + BitVec.ofNat 64 o) = BitVec.ofNat 64 cap) (hcap : cap < 2 ^ 64)
    (hp : M.getMem (V.R0 .x10 + BitVec.ofNat 64 (o + 8)) = ptr) (hb : BufH ptr (24 * cap) Pb)
    (hfull : xs.length = cap)
    (hEb : ∀ b ∈ Eb, b ∈ lv ∧ b ∉ Pb ∧ ((V.R0 .x10).toNat + 48 ≤ b.addr ∨ b.stop ≤ (V.R0 .x10).toNat))
    {Rc r' : Reg → Word} {M' : MachineState} (hRc : Rc .x2 = V.sp)
    (hfr : FrameW (GrowHdrW V.env lv Pb (V.R0 .x10 + BitVec.ofNat 64 o) Rc M) M M')
    (hS : V.env.Static M') (hcd : M'.code = V.m0.code)
    (hpo : ∃ q g', GrowNew V.env g lv (V.τ + D) cap ptr.toNat (max (2 * cap) 4) 8 24 q g' M' ∧
      memNat M' (V.R0 .x10 + BitVec.ofNat 64 o).toNat = max (2 * cap) 4 ∧
      memNat M' ((V.R0 .x10 + BitVec.ofNat 64 o).toNat + 8) = q ∧ Copied M M' ptr.toNat q (24 * cap))
    (h2 : r' .x2 = V.sp) (hks : KS V r') :
    ∃ (q : Word) (nb : Hole) (g' : LHeap) (lv' : List Hole),
      PB V (D + pushP cap) ([nb] ++ R) r' M' g' lv' ∧
      FormVecsAtH M' (V.R0 .x10 + BitVec.ofNat 64 o) xs ([nb] ++ Eb) ∧
      M'.getMem (V.R0 .x10 + BitVec.ofNat 64 o) = BitVec.ofNat 64 (max (2 * cap) 4) ∧
      M'.getMem (V.R0 .x10 + BitVec.ofNat 64 (o + 8)) = q ∧ BufH q (24 * max (2 * cap) 4) [nb] ∧
      max (2 * cap) 4 < 2 ^ 64 ∧ nb ∉ lv ∧ (∀ b ∈ lv, b ∉ Pb → b ∈ lv') ∧
      ∀ y : Word, ((∃ c ∈ lv, c ∉ Pb ∧ c.Mem y.toNat ∧
          (y.toNat < (V.R0 .x10).toNat ∨ (V.R0 .x10).toNat + 48 ≤ y.toNat)) ∨
        ((V.R0 .x10).toNat ≤ y.toNat ∧ y.toNat < (V.R0 .x10).toNat + 48 ∧
          y.toNat ≠ (V.R0 .x10).toNat + o ∧ y.toNat ≠ (V.R0 .x10).toNat + o + 8)) →
        M'.getMem y = M.getMem y := by
  have hf := hO.fr
  obtain ⟨q, nb, g', lv', hH', hF', hk, rest⟩ := grow_core hO.toImg hP.heap hP.frame hB ho hv hc hcap hp hb hfull
    hEb (sp := V.sp) ⟨by omega, by omega⟩ hRc hfr hpo
  exact ⟨q, nb, g', lv', ⟨h2, saved_keep hO hP.saved hk, hks, hH', hF', hS, hcd⟩, rest⟩

/-- **A cut's blocks up to order.** -/
theorem PB.perm {D : Nat} {B B' : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (h : PB V D B r M g lv) (hB : B.Perm B') : PB V D B' r M g lv :=
  ⟨h.hsp, h.saved, h.ks, ⟨h.heap.1, h.heap.2.1.trans (hB.append_right _),
    fun b hb => h.heap.2.2.1 b (hB.symm.subset hb), h.heap.2.2.2⟩, h.frame, h.static, h.code⟩

/-- **A cut's registers swapped** for others with the same `sp` and callee-saved registers. -/
theorem PB.regs {D : Nat} {B : List Hole} {r r' : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (h : PB V D B r M g lv) (h2 : r' .x2 = V.sp) (hks : KS V r') : PB V D B r' M g lv :=
  ⟨h2, h.saved, hks, h.heap, h.frame, h.static, h.code⟩

/-- **A cut after stores** in the contract's write set that keep the frame's slots, the static data and the
allocator. -/
theorem PB.store (hO : Ok V L needC needG f npc nfp ebs nbs fbs) {D : Nat} {B : List Hole} {r r' : Reg → Word}
    {M M' : MachineState} {g : LHeap} {lv : List Hole} (h : PB V D B r M g lv)
    (hF : FrameW (HeapW V.env V.live V.own FlushesOut V.R0 V.m0) M M') (hS : V.env.Static M → V.env.Static M')
    (hA : AllocAt V.env.alloc M' g lv)
    (hk : ∀ y : Word, V.sp.toNat ≤ y.toNat → y.toNat < V.top.toNat → M'.getMem y = M.getMem y)
    (hc : M'.code = M.code) (h2 : r' .x2 = V.sp) (hks : KS V r') : PB V D B r' M' g lv :=
  ⟨h2, saved_keep hO h.saved hk, hks, ⟨hA, h.heap.2⟩, h.frame.trans hF fun _ h => h, hS h.static, hc.trans h.code⟩

/-- **A side's header for a grow** (`HdrOk`): on the caller's stack or inside an unowned block in use, not the side's
buffer. -/
theorem hdrOk_side (hI : Img V) {D : Nat} {B Pb : List Hole} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hH : HA V D B M g lv) (hPb : ∀ b ∈ Pb, b ∈ B) {o : Nat} (ho : o = 0 ∨ o = 24) {sp : Word}
    (hsp : sp.toNat ≤ V.top.toNat) : HdrOk lv Pb sp (V.R0 .x10 + BitVec.ofNat 64 o).toNat := by
  have hh := hI.hdr
  have ha48 := hI.a48
  simp only [GenF.Layouts.Flushes.byteSize] at hh
  rw [toNat_add_ofNat (a := V.R0 .x10) (k := o) (by omega)]
  refine ⟨by have := hh.1; rcases ho with rfl | rfl <;> omega, ?_⟩
  rcases hh.2 with ⟨h1, h2⟩ | ⟨c, hc, hco, h1, h2⟩
  · exact .inl ⟨by omega, by omega⟩
  · have hck := hI.mem_diff hc hco
    exact .inr ⟨c, hH.memK hck, fun h => hH.notK (hPb c h) hck, by omega, by omega⟩

/-- **A grow's stop is the method's**, with the push charged within the peak. -/
theorem stop_push {D P cap : Nat} {regs r' : Reg → Word} {m m' : MachineState}
    (h : HeapStop V.env.alloc (V.τ + D) (alignSize (24 * max (2 * cap) 4)) regs m r' m') (hD : D + pushP cap ≤ P) :
    r' .x10 = 2 ∧ ¬ Room V.env.alloc V.τ P := by
  have e : pushP cap = alignSize (24 * max (2 * cap) 4) := by simp only [pushP, GenF.Layouts.Vec.byteSize]
  exact ⟨h.1, fun hr => h.2 (by unfold Room at hr ⊢; omega)⟩

end Rv64mc.ProofF.Layout.StateDerived
