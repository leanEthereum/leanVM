/-
  Rv64mcFaithful.ProofF.Main.P5P

  **P5's frees of the proof's openings** (labels 452 to 523): for each phase its paths' leaves and siblings (469 to
  491, `leaf469`, `sib480`), the next path or the phase's end (467, `head467`), the phase's paths' buffer (492 to
  505, `end492`), the next phase or the openings' end (452, `head452`), the next phase's header (454 to 466,
  `enter454`), then the openings' outer buffer and the bytecode's header (506 to 523, `tail506`), to `P5B`'s loops.
  The loops run on `Q467` and `X452`, `M5Q` and `M5P` with the blocks they name a sub-multiset of the blocks in use.
  Label 506 is reached from 448 with `s1` never set when there is no phase, so `X506` carries `Fy`, `Fz` without
  `s1`.

  ## Main results

  * `tail506`, `leaf469`, `sib480`, `head467`, `end492`, `head452`, `enter454`: the steps
  * `q467_total`, `p452_total`: the loops, to `K577`
  * `k452`, `k467`: `K452`, `K467` from `K577`
-/

import Rv64mcFaithful.ProofF.Main.P5B
import Rv64mcFaithful.ProofF.Shared.Lemmas.Transcript

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.MainDecode
  LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.ProofF.Shared (allocA InHeapB PathAtH PhaseAtH BufH Agree)
open Rv64mc.ProofF.Walk (walkFail)
open Rv64mc.ProofF.Main.Cut
open Rv64mc.GenF.Main (Link tmpl)
open Rv64mc.ProofF.BytecodeNew (BlocksAt)

variable {V : Ent} {L : Link} {need : Nat}

/-- **`Fz` without `s1`**: label 506 is reached from 448 with `s1` never set when there is no phase. -/
structure Fy (V : Ent) (regs : Reg → Word) (m : MachineState) (bc : List K) (pi : Digest) (pf : Proof)
    (b : Model.BytecodeRust) (bbs pbs : List Hole) : Prop where
  dec : Dec V.env V.words V.R0 V.m0 regs m bc pi pf b bbs pbs
  noFail : ¬ walkFail b (Model.digestBits pi) pf
  verdict : Verdict b pi pf (regs .x19)

/-- `Fz` forgetting `s1`. -/
theorem Cut.Fz.fy {r : Reg → Word} {M : MachineState} {bc : List K} {pi : Digest} {pf : Proof}
    {b : Model.BytecodeRust} {bbs pbs : List Hole} (h : Fz V.env V.words V.R0 V.m0 r M bc pi pf b bbs pbs) :
    Fy V r M bc pi pf b bbs pbs :=
  ⟨h.dec, h.noFail, h.verdict⟩

/-- **`Fy` kept by a free** (`Ok.free`'s changed words, over the blocks `lv'` still in use, the bytecode's among
them), keeping the registers it reads. -/
theorem Ok.fy_keep (hO : Ok V L need) {r r' : Reg → Word} {M M' : MachineState} {bc : List K} {pi : Digest}
    {pf : Proof} {b : Model.BytecodeRust} {bbs pbs lv lv' : List Hole} {h : LHeap}
    (hz : Fy V r M bc pi pf b bbs pbs) (hat : AllocAt V.env.alloc M h lv)
    (hb : ∀ x ∈ bbs, x ∈ lv) (hb' : ∀ x ∈ bbs, x ∈ lv')
    (hchg : ∀ a, M'.getMem a ≠ M.getMem a →
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat) ∨
      (V.env.alloc.heap ≤ a.toNat ∧ a.toNat < V.env.alloc.heap + V.env.alloc.statSize) ∨
      (V.env.alloc.bottom ≤ a.toNat ∧ a.toNat < V.env.alloc.top ∧ ∀ c ∈ lv', ¬ c.Mem a.toNat))
    (hF : FrameW (MW V) M M') (hc : M'.code = M.code) (e2 : r' .x2 = r .x2)
    (e19 : r' .x19 = r .x19) (e20 : r' .x20 = r .x20) : Fy V r' M' bc pi pf b bbs pbs := by
  have hw := hO.win
  unfold WinFacts at hw
  have hi := hO.img
  unfold ImgFacts at hi
  have hfrn := hO.frn
  have hae := hO.fx.hae
  have hbb : ∀ x ∈ bbs, InHeapB V.env x := fun x hx => by
    have := Shared.alloc_block_bd hae hat (hb x hx); unfold InHeapB; omega
  have hd := hO.hd_keep (W := fun a => MW V a ∧ M'.getMem a ≠ M.getMem a) (regs' := r')
    ⟨hz.dec.fr, hz.dec.bytecode, hz.dec.pub⟩ hbb
    (fun a ha => by_contra fun hne => ha ⟨by_contra fun hm => hne (hF a hm), hne⟩) (fun a ⟨hm, hne⟩ => by
      refine ⟨hm, fun hs => ?_, fun x hx hxm => ?_⟩
      · rcases hchg a hne with h | h | h <;> omega
      · have := hbb x hx
        unfold InHeapB at this; unfold Hole.Mem Hole.stop at hxm
        rcases hchg a hne with h | h | h
        · omega
        · omega
        · exact h.2.2 x (hb' x hx) hxm) hc e2 e20
  exact ⟨⟨hd.fr, hz.dec.dec, hd.bytecode, hd.pub⟩, hz.noFail, by rw [e19]; exact hz.verdict⟩

/-- **`Fz` kept by a free** (`Ok.free`'s changed words, over the blocks `lv'` still in use, the bytecode's among
them), keeping the registers it reads. -/
theorem Ok.fz_keep (hO : Ok V L need) {r r' : Reg → Word} {M M' : MachineState} {bc : List K} {pi : Digest}
    {pf : Proof} {b : Model.BytecodeRust} {bbs pbs lv lv' : List Hole} {h : LHeap}
    (hz : Fz V.env V.words V.R0 V.m0 r M bc pi pf b bbs pbs) (hat : AllocAt V.env.alloc M h lv)
    (hb : ∀ x ∈ bbs, x ∈ lv) (hb' : ∀ x ∈ bbs, x ∈ lv')
    (hchg : ∀ a, M'.getMem a ≠ M.getMem a →
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat) ∨
      (V.env.alloc.heap ≤ a.toNat ∧ a.toNat < V.env.alloc.heap + V.env.alloc.statSize) ∨
      (V.env.alloc.bottom ≤ a.toNat ∧ a.toNat < V.env.alloc.top ∧ ∀ c ∈ lv', ¬ c.Mem a.toNat))
    (hF : FrameW (MW V) M M') (hc : M'.code = M.code) (e2 : r' .x2 = r .x2) (e9 : r' .x9 = r .x9)
    (e19 : r' .x19 = r .x19) (e20 : r' .x20 = r .x20) : Fz V.env V.words V.R0 V.m0 r' M' bc pi pf b bbs pbs := by
  have y := hO.fy_keep hz.fy hat hb hb' hchg hF hc e2 e19 e20
  exact ⟨y.dec, y.noFail, y.verdict, by rw [e9]; exact hz.list⟩

/-- **`Fv` from `Fy`** where `s0` and `s5` hold the bytecode's buffer pointer and block count (loaded at 518, 519):
the bytecode's outer buffer `o` and its blocks' buffers. -/
theorem fb_of_fz {r : Reg → Word} {M : MachineState} {bc : List K} {pi : Digest} {pf : Proof}
    {b : Model.BytecodeRust} {bbs pbs : List Hole} (hz : Fy V r M bc pi pf b bbs pbs)
    (h8 : r .x8 = M.getMem (V.sp + 96#64)) (h21 : r .x21 = M.getMem (V.sp + 104#64)) :
    ∃ o bbs', Fv V r M bc pi pf b o ∧ BlocksAt M (r .x8) b.blocks bbs' ∧
      bbs = o :: bbs'.flatten := by
  obtain ⟨hfr, hdec, ⟨hnew, hbc⟩, -⟩ := hz.dec
  obtain ⟨o, bbs', ho, hos, hB, rfl⟩ := hbc.blocks
  have e8 : sl V.R0 0x58 + 8#64 = V.sp + 96#64 := add_ofNat_add_ofNat _ _ _
  have e16 : sl V.R0 0x58 + 16#64 = V.sp + 104#64 := add_ofNat_add_ofNat _ _ _
  rw [e8] at ho hB
  refine ⟨o, bbs', ⟨hfr, ⟨hdec, hnew⟩, hz.noFail, hz.verdict, hbc.cap, ?_, ?_, ?_, ?_, hos⟩, h8 ▸ hB, rfl⟩
  · rw [h8]
  · have := hbc.nlen; rw [e16] at this; exact this
  · rw [h21]; have := hbc.nlen; rw [e16] at this; exact this
  · rw [h8]; apply BitVec.eq_of_toNat_eq; rw [ho, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have := (M.getMem (V.sp + 96#64)).isLt; omega

/-- **Label 506**: every phase freed, the openings' outer buffer `bo` left (`s11` its capacity, `s0` its pointer). -/
structure X506 (V : Ent) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bc : List K) (pi : Digest)
    (pf : Proof) (b : Model.BytecodeRust) (bbs pbs bo : List Hole) : Prop where
  fz : Fy V regs m bc pi pf b bbs pbs
  outer : ∃ c, regs .x27 = BitVec.ofNat 64 c ∧ BufH (regs .x8) (24 * c) bo
  heap : ∃ τ, HeapPre V.env.alloc live [] τ m ∧ (bbs ++ bo).Subperm live

set_option linter.unusedTactic false in
set_option rv_sym.heap true in
/-- **Labels 506 to 523**: the openings' outer buffer freed when it is not empty, the bytecode's header loaded, to
its first block (`X526` at `0`) or, with no block, the tail (`X563`). -/
theorem tail506 (hO : Ok V L need) {lv : List Hole} {r : Reg → Word} {M : MachineState} {bc : List K}
    {pi : Digest} {pf : Proof} {b : Model.BytecodeRust} {bbs pbs bo : List Hole}
    (hX : X506 V lv r M bc pi pf b bbs pbs bo)
    (kT : ∀ o lv' r' M', X563 V lv' r' M' bc pi pf b o → At V 1126 r' M')
    (kE : ∀ o later lv' r' M', X526 V lv' r' M' bc pi pf b o 0 later → At V 1052 r' M') :
    At V 1012 r M := by
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hw := hO.win
  unfold WinFacts at hw
  have hi := hO.img
  unfold ImgFacts at hi
  have hae := hO.fx.hae
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hfr := hX.fz.dec.fr
  have h2 : r .x2 = V.sp := hfr.sp
  have hWs : WindowsH V.env V.top M := hO.fx.win.after hfr.code
  have hst := hfr.static
  obtain ⟨τ, hH, hsub⟩ := hX.heap
  obtain ⟨h, hat, -, -⟩ := id hH
  obtain ⟨c, h27, hbuf⟩ := hX.outer
  have hx20 : r .x20 = allocA := by rw [hfr.alloc]; unfold allocW; rw [hae]; rfl
  have hl : allocA + 8#64 = allocW V.env + 8#64 := by unfold allocW; rw [hae]; rfl
  have hbl : ∀ x ∈ bbs, x ∈ lv := fun x hx => hsub.subset (List.mem_append_left _ hx)
  have e60 := hO.sl_toNat (o := 0x60) (by decide)
  have e68 := hO.sl_toNat (o := 0x68) (by decide)
  -- the continuation after 518, from any memory the free left
  have post : ∀ lv' (r' : Reg → Word) (M' : MachineState), Fy V r' M' bc pi pf b bbs pbs →
      (∃ τ', HeapPre V.env.alloc lv' [] τ' M') → (∀ x ∈ bbs, x ∈ lv') → bbs.Subperm lv' →
      r' .x8 = M'.getMem (V.sp + 96#64) → r' .x21 = M'.getMem (V.sp + 104#64) →
      (r' .x21 = 0#64 → At V 1126 r' M') ∧
      (r' .x21 ≠ 0#64 → r' .x22 = 0#64 → r' .x9 = allocW V.env + 8#64 → At V 1052 r' M') := by
    intro lv' r' M' hz ⟨τ', hH'⟩ hbl' hsub' h8 h21
    obtain ⟨o, bbs', hfb, hB, rfl⟩ := fb_of_fz hz h8 h21
    refine ⟨fun _ => kT o lv' r' M' ⟨hfb, τ', hH', hbl' o (by simp)⟩, fun h0 h22 h9 => kE o bbs' lv' r' M'
      ⟨hfb.fb h9, ⟨?_, by rw [h22], by simpa using hB.1⟩, by simpa using hB, τ', hH', hsub'⟩⟩
    obtain ⟨-, -, -, g21, -, -⟩ := hfb.header
    rcases Nat.eq_zero_or_pos b.blocks.length with hz0 | hz0
    · exact absurd (by rw [g21, hz0]) h0
    · exact hz0
  rcases hbuf with ⟨hc0, rfl⟩ | ⟨hcp, ob, rfl, hoa, hos⟩
  · have h27' : r .x27 = 0#64 := by rw [h27, show c = 0 by omega]
    have hs : bbs.Subperm lv := by simpa using hsub
    have hz : ∀ r' : Reg → Word, r' .x2 = V.sp → r' .x19 = r .x19 → r' .x20 = allocA →
        Fy V r' M bc pi pf b bbs pbs := fun r' e2 e19 e20 =>
      hO.fy_keep hX.fz hat hbl hbl (fun a h => absurd rfl h) (FrameW.refl _ M) rfl (e2.trans h2.symm) e19
        (e20.trans hx20.symm)
    have hR := And.intro h2 (And.intro hx20 h27')
    unfold At
    rv_introT hR
    rv_symTH hp stop [1052, 1126] with [hL]
    · exact (post lv _ M (hz _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..)) ⟨τ, hH⟩ hbl hs
        (Tactic.rf_get_x8 ..) (Tactic.rf_get_x21 ..)).1 (by rw [Tactic.rf_get_x21]; exact hc)
    · exact (post lv _ M (hz _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..)) ⟨τ, hH⟩ hbl hs
        (Tactic.rf_get_x8 ..) (Tactic.rf_get_x21 ..)).2 (by rw [Tactic.rf_get_x21]; exact hc) (Tactic.rf_get_x22 ..)
        (by rw [Tactic.rf_get_x9]; exact hl)
  · have hol : ob ∈ lv := hsub.subset (by simp)
    obtain ⟨ho1, ho2, ho3, ho4⟩ := Shared.alloc_block_bd hae hat hol
    have hosz := Shared.le_alignSize (24 * c)
    have hx8n : (r .x8).toNat = ob.addr := hoa.symm
    have h13 : alignSize (r .x27 <<< 4 + r .x27 <<< 3).toNat = ob.size := by
      rw [h27, ofNat_shl24, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hos]
    have hP : (ob :: bbs).Subperm lv := (List.perm_append_comm (l₁ := [ob]) (l₂ := bbs)).subperm.trans hsub
    have hE : bbs.Subperm (lv.erase ob) := by simpa using hP.erase ob
    have hR := And.intro h2 (And.intro hx20 h27)
    unfold At
    rv_introT hR
    have hne : ∀ o, o < 0x1a0 → V.sp + BitVec.ofNat 64 o ≠ allocA := fun o ho he => by
      have := congrArg BitVec.toNat he
      rw [toNat_add_ofNat (by omega), show allocA.toNat = 2684362760 from rfl] at this
      omega
    rv_symTH hp stop [1052, 1126] with [hL] using [free_contractA hae hD h lv ob 8#64 ⟨1, rfl⟩]
    all_goals first
      | (rw [inWindow_iff, show allocA.toNat = 2684362760 from rfl]; omega)
      | (rw [show allocA.toNat = 2684362760 from rfl])
      | (with_reducible show RiscvZkvm.Rv64.noCodeAt _ _ _ = true
         refine WindowsH.noCodeAt_of_code hWs hret1_17 ?_ (by decide)
         rw [inWindow_iff, show allocA.toNat = 2684362760 from rfl]; omega)
      | skip
    · exact absurd hc_1 (by rw [← BitVec.toNat_inj, BitVec.toNat_ofNat]; simp; omega)
    · exact absurd hc_1 (by rw [← BitVec.toNat_inj, BitVec.toNat_ofNat]; simp; omega)
    · refine freePreA_intro hat hol ?_ ?_ ?_ ?_ <;> rw [Tactic.rf_set_x1]
      · rw [Tactic.rf_get_x10]; rfl
      · rw [Tactic.rf_get_x11]; exact hx8n
      · rw [Tactic.rf_get_x12]
      · rw [Tactic.rf_get_x13]; rw [h27] at h13; exact h13
    · rw [h27] at h13
      obtain ⟨⟨h', hA'⟩, hchg, hF', -, hc'⟩ := hO.free (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15)
        (hc1 := hret1_17) (by rw [Tactic.rf_set_x1, Tactic.rf_get_x2]) hat hol
        (by rw [Tactic.rf_set_x1, Tactic.rf_get_x10]; rfl) (by rw [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact hx8n)
        (by rw [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
      have e96 := MachineState.getMem_setMem_ne (s := m1) (a := allocA) (a' := V.sp + 96#64)
        (v := m1.getMem allocA - r1 .x11) (hne 96 (by decide))
      have e104 := MachineState.getMem_setMem_ne (s := m1) (a := allocA) (a' := V.sp + 104#64)
        (v := m1.getMem allocA - r1 .x11) (hne 104 (by decide))
      generalize MachineState.setMem m1 allocA (MachineState.getMem m1 allocA - r1 .x11) = M'
        at hA' hchg hF' hc' e96 e104 ⊢
      refine (post (lv.erase ob) _ M' (hO.fy_keep hX.fz hat hbl (fun x hx => hE.subset hx) hchg hF' hc' ?_ ?_ ?_)
        ⟨_, h', hA', by simp, le_refl _⟩ (fun x hx => hE.subset hx) hE ?_ ?_).1 ?_
      · exact (Tactic.rf_get_x2 ..).trans h2.symm
      · exact Tactic.rf_get_x19 ..
      · exact (Tactic.rf_get_x20 ..).trans hx20.symm
      · exact (Tactic.rf_get_x8 ..).trans e96.symm
      · exact (Tactic.rf_get_x21 ..).trans e104.symm
      · rw [Tactic.rf_get_x21]; exact hc
    · rw [h27] at h13
      obtain ⟨⟨h', hA'⟩, hchg, hF', -, hc'⟩ := hO.free (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15)
        (hc1 := hret1_17) (by rw [Tactic.rf_set_x1, Tactic.rf_get_x2]) hat hol
        (by rw [Tactic.rf_set_x1, Tactic.rf_get_x10]; rfl) (by rw [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact hx8n)
        (by rw [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
      have e96 := MachineState.getMem_setMem_ne (s := m1) (a := allocA) (a' := V.sp + 96#64)
        (v := m1.getMem allocA - r1 .x11) (hne 96 (by decide))
      have e104 := MachineState.getMem_setMem_ne (s := m1) (a := allocA) (a' := V.sp + 104#64)
        (v := m1.getMem allocA - r1 .x11) (hne 104 (by decide))
      generalize MachineState.setMem m1 allocA (MachineState.getMem m1 allocA - r1 .x11) = M'
        at hA' hchg hF' hc' e96 e104 ⊢
      refine (post (lv.erase ob) _ M' (hO.fy_keep hX.fz hat hbl (fun x hx => hE.subset hx) hchg hF' hc' ?_ ?_ ?_)
        ⟨_, h', hA', by simp, le_refl _⟩ (fun x hx => hE.subset hx) hE ?_ ?_).2 ?_ ?_ ?_
      · exact (Tactic.rf_get_x2 ..).trans h2.symm
      · exact Tactic.rf_get_x19 ..
      · exact (Tactic.rf_get_x20 ..).trans hx20.symm
      · exact (Tactic.rf_get_x8 ..).trans e96.symm
      · exact (Tactic.rf_get_x21 ..).trans e104.symm
      · rw [Tactic.rf_get_x21]; exact hc
      · exact Tactic.rf_get_x22 ..
      · rw [Tactic.rf_get_x9]; exact hl

/-- An offset taken back by a literal `c = 2^64 - d`. -/
theorem add_ofNat_sub {a c : Word} {x d : Nat} (hc : c.toNat + d = 2 ^ 64) (hd : d ≤ x) (ha : a.toNat + x < 2 ^ 64) :
    a + BitVec.ofNat 64 x + c = a + BitVec.ofNat 64 (x - d) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_lit hc (by rw [toNat_add_ofNat ha]; omega), toNat_add_ofNat ha, toNat_add_ofNat (by omega)]
  omega

/-- **The openings' outer vector and the later phases** at phase `k` (`s0` the buffer, `s11` its capacity): phases
after `k` live from `x8 + 24 (k + 1)`. -/
def Outer (pf : Proof) (regs : Reg → Word) (m : MachineState) (bo : List Hole) (k : Nat)
    (later : List (List Hole)) : Prop :=
  (∃ c, regs .x27 = BitVec.ofNat 64 c ∧ pf.openings.length ≤ c ∧ BufH (regs .x8) (24 * c) bo) ∧
    later.length + k + 1 = pf.openings.length ∧
    ∀ j (h : j < later.length), ∃ ph, pf.openings[k + 1 + j]? = some ph ∧
      PhaseAtH m (regs .x8 + BitVec.ofNat 64 (24 * (k + 1 + j))) ph later[j]

/-- **Phase `k`'s header and its paths from `i0`** (`s7` the header, `s2` the paths' buffer `bp`, `s9` the end):
path `i0 + j` at `s2 + 56 (i0 + j)` owning `paths[j]`. -/
def PhaseHd (pf : Proof) (regs : Reg → Word) (m : MachineState) (bp : List Hole) (k i0 : Nat)
    (paths : List (List Hole)) : Prop :=
  regs .x23 = regs .x8 + BitVec.ofNat 64 (24 * k) ∧ regs .x18 = m.getMem (regs .x23 + 8#64) ∧
    ∃ ph, pf.openings[k]? = some ph ∧ m.getMem (regs .x23 + 16#64) = BitVec.ofNat 64 ph.length ∧
      (∃ c, m.getMem (regs .x23) = BitVec.ofNat 64 c ∧ ph.length ≤ c ∧ BufH (regs .x18) (56 * c) bp) ∧
      regs .x25 = regs .x18 + BitVec.ofNat 64 (56 * ph.length + 0x20) ∧ paths.length + i0 = ph.length ∧
      ∀ j (h : j < paths.length), ∃ o, ph[i0 + j]? = some o ∧
        PathAtH m (regs .x18 + BitVec.ofNat 64 (56 * (i0 + j))) o paths[j]

/-- **`M5Q` with more blocks in use** (label 467): path `i` of phase `k` freed (`s8` its header plus `0x20`). -/
structure Q467 (V : Ent) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bc : List K) (pi : Digest)
    (pf : Proof) (b : Model.BytecodeRust) (bbs pbs bo bp : List Hole) (k i : Nat) (paths later : List (List Hole)) :
    Prop where
  fz : Fz V.env V.words V.R0 V.m0 regs m bc pi pf b bbs pbs
  idx : regs .x22 = BitVec.ofNat 64 k ∧ regs .x21 = BitVec.ofNat 64 pf.openings.length
  outer : Outer pf regs m bo k later
  phase : PhaseHd pf regs m bp k (i + 1) paths ∧ regs .x24 = regs .x18 + BitVec.ofNat 64 (56 * i + 0x20)
  heap : ∃ τ, HeapPre V.env.alloc live [] τ m ∧ (bbs ++ bo ++ bp ++ paths.flatten ++ later.flatten).Subperm live

/-- **Label 469**: path `i` of phase `k` next (`s8` its header plus `0x20`), the paths from `i` on live. -/
structure X469 (V : Ent) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bc : List K) (pi : Digest)
    (pf : Proof) (b : Model.BytecodeRust) (bbs pbs bo bp : List Hole) (k i : Nat) (paths later : List (List Hole)) :
    Prop where
  fz : Fz V.env V.words V.R0 V.m0 regs m bc pi pf b bbs pbs
  idx : regs .x22 = BitVec.ofNat 64 k ∧ regs .x21 = BitVec.ofNat 64 pf.openings.length
  outer : Outer pf regs m bo k later
  phase : PhaseHd pf regs m bp k i paths ∧ regs .x24 = regs .x18 + BitVec.ofNat 64 (56 * i + 0x20)
  heap : ∃ τ, HeapPre V.env.alloc live [] τ m ∧ (bbs ++ bo ++ bp ++ paths.flatten ++ later.flatten).Subperm live

/-- **Label 480**: path `i`'s leaf freed, its siblings' buffer `bsib` (capacity at `+24`, pointer at `+32`) left. -/
structure X480 (V : Ent) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bc : List K) (pi : Digest)
    (pf : Proof) (b : Model.BytecodeRust) (bbs pbs bo bp bsib : List Hole) (k i : Nat)
    (paths later : List (List Hole)) : Prop where
  fz : Fz V.env V.words V.R0 V.m0 regs m bc pi pf b bbs pbs
  idx : regs .x22 = BitVec.ofNat 64 k ∧ regs .x21 = BitVec.ofNat 64 pf.openings.length
  outer : Outer pf regs m bo k later
  phase : PhaseHd pf regs m bp k (i + 1) paths ∧ regs .x24 = regs .x18 + BitVec.ofNat 64 (56 * i + 0x20) ∧
    BufH (m.getMem (regs .x18 + BitVec.ofNat 64 (56 * i + 32)))
      (32 * (m.getMem (regs .x18 + BitVec.ofNat 64 (56 * i + 24))).toNat) bsib
  heap : ∃ τ, HeapPre V.env.alloc live [] τ m ∧
    (bbs ++ bo ++ bp ++ bsib ++ paths.flatten ++ later.flatten).Subperm live

/-- **Memory kept on the blocks `S`**. -/
def KeepOn (M M' : MachineState) (S : List Hole) : Prop :=
  ∀ c ∈ S, ∀ a : Word, c.Mem a.toNat → M'.getMem a = M.getMem a

/-- **Blocks the heap bounds**: 8-aligned, below `2^32`. -/
def Bd (S : List Hole) : Prop := ∀ c ∈ S, c.addr % 8 = 0 ∧ c.addr + c.size < 2 ^ 32

/-- Memory kept on `S` agrees on each bounded block of `S`. -/
theorem KeepOn.agree {M M' : MachineState} {S : List Hole} (hk : KeepOn M M' S) (hb : Bd S) {c : Hole}
    (hc : c ∈ S) : Agree M M' (c.addr / 8 * 8) (c.addr + c.size) := fun x h1 h2 => by
  have := hb c hc
  exact hk c hc x ⟨by omega, by unfold Hole.stop; omega⟩

/-- Memory kept on `S` keeps each word inside a block of `S`. -/
theorem KeepOn.word {M M' : MachineState} {S : List Hole} (hk : KeepOn M M' S) {c : Hole}
    (hc : c ∈ S) {a : Word} {x : Nat} (ha : a.toNat = x) (h1 : c.addr ≤ x) (h2 : x < c.addr + c.size) :
    M'.getMem a = M.getMem a :=
  hk c hc a ⟨by omega, by unfold Hole.stop; omega⟩

/-- `KeepOn` on fewer blocks. -/
theorem KeepOn.mono {M M' : MachineState} {S T : List Hole} (hk : KeepOn M M' S) (h : ∀ c ∈ T, c ∈ S) :
    KeepOn M M' T := fun c hc => hk c (h c hc)

/-- `Bd` on fewer blocks. -/
theorem Bd.mono {S T : List Hole} (hb : Bd S) (h : ∀ c ∈ T, c ∈ S) : Bd T := fun c hc => hb c (h c hc)

/-- **`Outer` kept** where the outer buffer and the later phases' blocks are. -/
theorem Outer.keep {pf : Proof} {r r' : Reg → Word} {M M' : MachineState} {bo : List Hole} {k : Nat}
    {later : List (List Hole)} (h : Outer pf r M bo k later) (e8 : r' .x8 = r .x8) (e27 : r' .x27 = r .x27)
    (hk : KeepOn M M' (bo ++ later.flatten)) (hb : Bd (bo ++ later.flatten)) : Outer pf r' M' bo k later := by
  obtain ⟨⟨c, h27, hcl, hbuf⟩, hl, hph⟩ := h
  refine ⟨⟨c, by rw [e27]; exact h27, hcl, by rw [e8]; exact hbuf⟩, hl, fun j hj => ?_⟩
  obtain ⟨ph, hph', hat⟩ := hph j hj
  refine ⟨ph, hph', ?_⟩
  rcases hbuf with ⟨h0, -⟩ | ⟨-, ob, rfl, hoa, hos⟩
  · omega
  have hob := hb ob (by simp)
  have hosz := Shared.le_alignSize (24 * c)
  have hA : ∀ e, e < 24 → (r .x8 + BitVec.ofNat 64 (24 * (k + 1 + j)) + BitVec.ofNat 64 e).toNat =
      ob.addr + 24 * (k + 1 + j) + e := fun e he => by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]; omega
  rw [e8]
  refine PhaseAtH.agree hat (hk.word (c := ob) (by simp) (hA 0 (by decide)) (by omega) (by omega))
    (hk.word (c := ob) (by simp) (hA 8 (by decide)) (by omega) (by omega))
    (hk.word (c := ob) (by simp) (hA 16 (by decide)) (by omega) (by omega)) fun x hx => hk.agree hb ?_
  exact List.mem_append_right _ (List.mem_flatten.2 ⟨_, List.getElem_mem hj, hx⟩)

/-- **`PhaseHd` kept** where the header's words, the paths' buffer and the paths' blocks are. -/
theorem PhaseHd.keep {pf : Proof} {r r' : Reg → Word} {M M' : MachineState} {bp : List Hole} {k i0 : Nat}
    {paths : List (List Hole)} (h : PhaseHd pf r M bp k i0 paths) (e8 : r' .x8 = r .x8) (e18 : r' .x18 = r .x18)
    (e23 : r' .x23 = r .x23) (e25 : r' .x25 = r .x25) (h0 : M'.getMem (r .x23) = M.getMem (r .x23))
    (h8 : M'.getMem (r .x23 + 8#64) = M.getMem (r .x23 + 8#64))
    (h16 : M'.getMem (r .x23 + 16#64) = M.getMem (r .x23 + 16#64))
    (hk : KeepOn M M' (bp ++ paths.flatten)) (hb : Bd (bp ++ paths.flatten)) : PhaseHd pf r' M' bp k i0 paths := by
  obtain ⟨i23, i18, ph, hph, hlen, ⟨c, hc, hcl, hbuf⟩, h25, hpl, hpaths⟩ := h
  unfold PhaseHd
  rw [e8, e18, e23, e25, h0, h8, h16]
  refine ⟨i23, i18, ph, hph, hlen, ⟨c, hc, hcl, hbuf⟩, h25, hpl, fun j hj => ?_⟩
  obtain ⟨o, ho, hat⟩ := hpaths j hj
  refine ⟨o, ho, ?_⟩
  rcases hbuf with ⟨h0, -⟩ | ⟨-, pb, rfl, hpa, hps⟩
  · omega
  have hpb := hb pb (by simp)
  have hpsz := Shared.le_alignSize (56 * c)
  have hA : (r .x18 + BitVec.ofNat 64 (56 * (i0 + j))).toNat = pb.addr + 56 * (i0 + j) := by
    rw [toNat_add_ofNat (by omega)]; omega
  refine PathAtH.agree hat (by rw [hA]; simp only [GenF.Layouts.MerklePath.byteSize]; omega) (fun x h1 h2 => ?_)
    fun x hx => hk.agree hb (List.mem_append_right _ (List.mem_flatten.2 ⟨_, List.getElem_mem hj, hx⟩))
  simp only [GenF.Layouts.MerklePath.byteSize] at h1 h2
  rw [hA] at h1 h2
  exact hk.word (c := pb) (by simp) rfl (by omega) (by omega)

/-- **The paths after the first**. -/
theorem PhaseHd.tail {pf : Proof} {r : Reg → Word} {M : MachineState} {bp : List Hole} {k i : Nat}
    {pb : List Hole} {paths : List (List Hole)} (h : PhaseHd pf r M bp k i (pb :: paths)) :
    PhaseHd pf r M bp k (i + 1) paths := by
  obtain ⟨i23, i18, ph, hph, hlen, hc, h25, hpl, hpaths⟩ := h
  refine ⟨i23, i18, ph, hph, hlen, hc, h25, by simp only [List.length_cons] at hpl; omega, fun j hj => ?_⟩
  obtain ⟨o, ho, hat⟩ := hpaths (j + 1) (by simp; omega)
  rw [show i + (j + 1) = i + 1 + j by omega] at ho hat
  exact ⟨o, ho, hat⟩

/-- **A block taken out of a sub-multiset** `L ~ a :: T` of the blocks in use. -/
theorem subperm_erase {L T lv : List Hole} {a : Hole} (hp : L.Perm (a :: T)) (h : L.Subperm lv) :
    T.Subperm (lv.erase a) := by
  simpa using (hp.symm.subperm.trans h).erase a

/-- The blocks a leaf's free keeps, in use before and after. -/
theorem mem_leaf {c ob pbb : Hole} {bbs bsib X : List Hole} {paths later : List (List Hole)}
    (hc : c ∈ [ob] ++ later.flatten ++ ([pbb] ++ bsib ++ paths.flatten)) :
    c ∈ bbs ++ [ob] ++ [pbb] ++ bsib ++ paths.flatten ++ later.flatten ∧
      c ∈ bbs ++ [ob] ++ [pbb] ++ ((X ++ bsib) :: paths).flatten ++ later.flatten := by
  simp only [List.mem_append, List.mem_singleton, List.flatten_cons] at hc ⊢
  tauto

set_option linter.unusedTactic false in
set_option rv_sym.heap true in
/-- **Labels 469 to 479**: path `i`'s leaf freed when it owns a block, to `X480`. -/
theorem leaf469 (hO : Ok V L need) {lv : List Hole} {r : Reg → Word} {M : MachineState} {bc : List K}
    {pi : Digest} {pf : Proof} {b : Model.BytecodeRust} {bbs pbs bo bp pb : List Hole} {k i : Nat}
    {paths later : List (List Hole)} (hX : X469 V lv r M bc pi pf b bbs pbs bo bp k i (pb :: paths) later)
    (kN : ∀ bsib lv' r' M', X480 V lv' r' M' bc pi pf b bbs pbs bo bp bsib k i paths later → At V 960 r' M') :
    At V 938 r M := by
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hw := hO.win
  unfold WinFacts at hw
  have hi := hO.img
  unfold ImgFacts at hi
  have hae := hO.fx.hae
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hfr := hX.fz.dec.fr
  have h2 : r .x2 = V.sp := hfr.sp
  have hWs : WindowsH V.env V.top M := hO.fx.win.after hfr.code
  have hst := hfr.static
  obtain ⟨τ, hH, hsub⟩ := hX.heap
  obtain ⟨h, hat, -, -⟩ := id hH
  have hx20 : r .x20 = allocA := by rw [hfr.alloc]; unfold allocW; rw [hae]; rfl
  have hx9 : r .x9 = 0xa0002010#64 := by rw [hX.fz.list]; unfold allocW; rw [hae]; rfl
  have hPH := hX.phase.1
  have h24 := hX.phase.2
  obtain ⟨i23, i18, ph, hph, hlen16, ⟨c, hcap, hcl, hbuf⟩, h25, hpl, hpaths⟩ := id hPH
  obtain ⟨o, ho, hpath⟩ := hpaths 0 (by simp)
  simp only [Nat.add_zero, List.getElem_cons_zero] at ho hpath
  obtain ⟨bl, bsib, hleaf, hsib, -, rfl⟩ := hpath
  obtain ⟨lbuf, hlb, rfl⟩ := Shared.PVecAtH.blocks hleaf
  obtain ⟨bsib, hsb, rfl⟩ := Shared.PVecAtH.blocks hsib
  simp only [List.length_cons] at hpl
  rcases hbuf with ⟨h0, -⟩ | ⟨-, pbb, rfl, hpa, hps⟩
  · omega
  have hpbl : pbb ∈ lv := hsub.subset (by simp)
  obtain ⟨hb1, hb2, hb3, hb4⟩ := Shared.alloc_block_bd hae hat hpbl
  have hpsz := Shared.le_alignSize (56 * c)
  have hx18n : (r .x18).toNat = pbb.addr := hpa.symm
  have tA : ∀ e, e < 56 → (r .x18 + BitVec.ofNat 64 (56 * i + e)).toNat = pbb.addr + 56 * i + e := fun e he => by
    rw [toNat_add_ofNat (by omega)]; omega
  have eA : ∀ e d (c' : Word), c'.toNat + d = 2 ^ 64 → d ≤ 32 → e = 32 - d →
      r .x18 + BitVec.ofNat 64 (56 * i + 32) + c' = r .x18 + BitVec.ofNat 64 (56 * i + e) := fun e d c' hc hd he => by
    rw [add_ofNat_sub hc (by omega) (by omega)]; congr 2; omega
  have eP : ∀ x y, r .x18 + BitVec.ofNat 64 (56 * i) + BitVec.ofNat 64 x + BitVec.ofNat 64 y =
      r .x18 + BitVec.ofNat 64 (56 * i + (x + y)) := fun x y => by
    rw [add_ofNat_add_ofNat, add_ofNat_add_ofNat]
  simp only [GenF.Layouts.MerklePath.leaf, GenF.Layouts.MerklePath.siblings, GenF.Layouts.Vec.cap,
    GenF.Layouts.Vec.ptr, eP, Nat.add_zero, Nat.reduceAdd, GenF.Layouts.K.byteSize] at hlb hsb
  have hBd : Bd lv := fun c hc => by have := Shared.alloc_block_bd hae hat hc; omega
  obtain ⟨⟨co, h27, hcol, hobuf⟩, hll, -⟩ := id hX.outer
  rcases hobuf with ⟨h0, -⟩ | ⟨-, ob, rfl, hoa, hos⟩
  · omega
  have hobl : ob ∈ lv := hsub.subset (by simp)
  obtain ⟨hc1, hc2, hc3, hc4⟩ := Shared.alloc_block_bd hae hat hobl
  have hosz := Shared.le_alignSize (24 * co)
  have tH : ∀ e, e < 24 → (r .x23 + BitVec.ofNat 64 e).toNat = ob.addr + 24 * k + e := fun e he => by
    rw [i23, toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]; omega
  have tH0 : (r .x23).toNat = ob.addr + 24 * k := by rw [i23, toNat_add_ofNat (by omega)]; omega
  have post : ∀ lv' (r' : Reg → Word) (M' : MachineState), Fz V.env V.words V.R0 V.m0 r' M' bc pi pf b bbs pbs →
      (∃ τ', HeapPre V.env.alloc lv' [] τ' M') →
      (bbs ++ [ob] ++ [pbb] ++ bsib ++ paths.flatten ++ later.flatten).Subperm lv' →
      KeepOn M M' ([ob] ++ later.flatten ++ ([pbb] ++ bsib ++ paths.flatten)) → r' .x8 = r .x8 →
      r' .x18 = r .x18 → r' .x21 = r .x21 → r' .x22 = r .x22 → r' .x23 = r .x23 → r' .x24 = r .x24 →
      r' .x25 = r .x25 → r' .x27 = r .x27 → At V 960 r' M' := by
    intro lv' r' M' hz ⟨τ', hH'⟩ hsub' hk e8 e18 e21 e22 e23 e24 e25 e27
    have hS : ∀ c ∈ [ob] ++ later.flatten ++ ([pbb] ++ bsib ++ paths.flatten), c ∈ lv := fun c hc =>
      hsub.subset (by simp only [List.mem_append, List.mem_singleton, List.flatten_cons] at hc ⊢; tauto)
    have hb := hBd.mono hS
    have m1 : ∀ c ∈ [ob] ++ later.flatten, c ∈ [ob] ++ later.flatten ++ ([pbb] ++ bsib ++ paths.flatten) :=
      fun c hc => List.mem_append_left _ hc
    have m2 : ∀ c ∈ [pbb] ++ paths.flatten, c ∈ [ob] ++ later.flatten ++ ([pbb] ++ bsib ++ paths.flatten) :=
      fun c hc => by
        rcases List.mem_append.1 hc with h | h
        · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ h))
        · exact List.mem_append_right _ (List.mem_append_right _ h)
    have hph := PhaseHd.keep hPH.tail e8 e18 e23 e25 (hk.word (c := ob) (by simp) tH0 (by omega) (by omega))
      (hk.word (c := ob) (by simp) (tH 8 (by omega)) (by omega) (by omega))
      (hk.word (c := ob) (by simp) (tH 16 (by omega)) (by omega) (by omega)) (hk.mono m2) (hb.mono m2)
    refine kN bsib lv' r' M' ⟨hz, ⟨by rw [e22]; exact hX.idx.1, by rw [e21]; exact hX.idx.2⟩,
      hX.outer.keep e8 e27 (hk.mono m1) (hb.mono m1), ⟨hph, by rw [e24, e18]; exact h24, ?_⟩, τ', hH', hsub'⟩
    rw [e18, hk.word (c := pbb) (by simp) (tA 32 (by omega)) (by omega) (by omega),
      hk.word (c := pbb) (by simp) (tA 24 (by omega)) (by omega) (by omega)]
    exact hsb
  have hbl : ∀ x ∈ bbs, x ∈ lv := fun x hx => hsub.subset (by simp [hx])
  have hzr : ∀ r' : Reg → Word, r' .x2 = V.sp → r' .x9 = 0xa0002010#64 → r' .x19 = r .x19 →
      r' .x20 = allocA →
      Fz V.env V.words V.R0 V.m0 r' M bc pi pf b bbs pbs := fun r' e2 e9 e19 e20 =>
    hO.fz_keep hX.fz hat hbl hbl (fun a h => absurd rfl h) (FrameW.refl _ M) rfl (e2.trans h2.symm)
      (e9.trans hx9.symm) e19 (e20.trans hx20.symm)
  have hR := And.intro h2 (And.intro hx20 (And.intro hx9 h24))
  unfold At
  rv_introT hR
  rcases hlb with ⟨hl0, rfl⟩ | ⟨hlp, lb, rfl, hla, hls⟩
  · rv_symTH hp stop [960] with [hL] using [free_contractA hae hD h lv pbb 8#64 ⟨1, rfl⟩]
    all_goals first
      | (rw [eA 0 32 _ rfl (by omega) rfl, inWindow_iff, tA 0 (by omega)]; omega)
      | (rw [eA 0 32 _ rfl (by omega) rfl, tA 0 (by omega)]; omega)
      | (rw [eA 8 24 _ rfl (by omega) rfl, inWindow_iff, tA 8 (by omega)]; omega)
      | (rw [eA 8 24 _ rfl (by omega) rfl, tA 8 (by omega)]; omega)
      | skip
    · exact post lv _ M (hzr _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x19 ..)
        (Tactic.rf_get_x20 ..)) ⟨τ, hH⟩ (by simpa using hsub) (fun _ _ _ _ => rfl) (Tactic.rf_get_x8 ..)
        (Tactic.rf_get_x18 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..)
        ((Tactic.rf_get_x24 ..).trans h24.symm) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..)
    all_goals
      rw [eA 0 32 _ rfl (by omega) rfl, Nat.add_zero] at hc
      exact absurd (BitVec.eq_of_toNat_eq (by simp; omega)) hc
  · have hlbl : lb ∈ lv := hsub.subset (by simp)
    obtain ⟨hl1, hl2, hl3, hl4⟩ := Shared.alloc_block_bd hae hat hlbl
    have hlsz := Shared.le_alignSize (8 * (M.getMem (r .x18 + BitVec.ofNat 64 (56 * i))).toNat)
    have hmid := List.perm_middle (a := lb) (l₁ := bbs ++ [ob] ++ [pbb])
      (l₂ := bsib ++ paths.flatten ++ later.flatten)
    have hE : (bbs ++ [ob] ++ [pbb] ++ bsib ++ paths.flatten ++ later.flatten).Subperm (lv.erase lb) :=
      subperm_erase (by simpa using hmid) hsub
    have h11 : (M.getMem (r .x18 + BitVec.ofNat 64 (56 * i + 32) + 18446744073709551592#64)).toNat = lb.addr := by
      rw [eA 8 24 _ rfl (by omega) rfl, hla]
    have h13 : alignSize (M.getMem (r .x18 + BitVec.ofNat 64 (56 * i + 32) + 18446744073709551584#64) <<< 3).toNat =
        lb.size := by
      rw [eA 0 32 _ rfl (by omega) rfl, Nat.add_zero, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega), hls]
      congr 1; omega
    rv_symTH hp stop [960] with [hL] using [free_contractA hae hD h lv lb 8#64 ⟨1, rfl⟩]
    all_goals first
      | (rw [eA 0 32 _ rfl (by omega) rfl, inWindow_iff, tA 0 (by omega)]; omega)
      | (rw [eA 0 32 _ rfl (by omega) rfl, tA 0 (by omega)]; omega)
      | (rw [eA 8 24 _ rfl (by omega) rfl, inWindow_iff, tA 8 (by omega)]; omega)
      | (rw [eA 8 24 _ rfl (by omega) rfl, tA 8 (by omega)]; omega)
      | skip
    · rw [eA 0 32 _ rfl (by omega) rfl, Nat.add_zero] at hc
      have := congrArg BitVec.toNat hc
      simp at this; omega
    · refine freePreA_intro hat hlbl ?_ ?_ ?_ ?_ <;> rw [Tactic.rf_set_x1]
      · rw [Tactic.rf_get_x10]
      · rw [Tactic.rf_get_x11]; exact h11
      · rw [Tactic.rf_get_x12]
      · rw [Tactic.rf_get_x13]; exact h13
    obtain ⟨⟨h', hA'⟩, hchg, hF', -, hc'⟩ := hO.free (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15)
      (hc1 := hret1_17) (by rw [Tactic.rf_set_x1, Tactic.rf_get_x2]) hat hlbl
      (by rw [Tactic.rf_set_x1, Tactic.rf_get_x10]) (by rw [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
      (by rw [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    have hk := hO.kept hchg
    generalize MachineState.setMem m1 allocA (MachineState.getMem m1 allocA - r1 .x11) = M' at hk hA' hchg hF' hc' ⊢
    refine post (lv.erase lb) _ M' (hO.fz_keep hX.fz hat hbl (fun x hx => hE.subset (by simp [hx])) hchg hF' hc'
      ((Tactic.rf_get_x2 ..).trans h2.symm) ((Tactic.rf_get_x9 ..).trans hx9.symm) (Tactic.rf_get_x19 ..)
      ((Tactic.rf_get_x20 ..).trans hx20.symm)) ⟨_, h', hA', by simp, le_refl _⟩ hE (fun c hc a ha => ?_)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..)
      ((Tactic.rf_get_x24 ..).trans h24.symm) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..)
    have hcl : c ∈ lv.erase lb := hE.subset (mem_leaf (X := [lb]) hc).1
    have hcl' : c ∈ lv := hsub.subset (mem_leaf (X := [lb]) (bbs := bbs) hc).2
    exact hk a (.inr ⟨c, hcl, ha, by have := Shared.alloc_block_bd hae hat hcl'; unfold Hole.stop; omega⟩)

/-- The blocks a siblings' free keeps, in use before and after. -/
theorem mem_sib {c ob pbb : Hole} {bbs X : List Hole} {paths later : List (List Hole)}
    (hc : c ∈ [ob] ++ later.flatten ++ ([pbb] ++ paths.flatten)) :
    c ∈ bbs ++ [ob] ++ [pbb] ++ paths.flatten ++ later.flatten ∧
      c ∈ bbs ++ [ob] ++ [pbb] ++ X ++ paths.flatten ++ later.flatten := by
  simp only [List.mem_append, List.mem_singleton] at hc ⊢
  tauto

set_option linter.unusedTactic false in
set_option rv_sym.heap true in
/-- **Labels 480 to 491**: path `i`'s siblings freed when they own a block, to `M5Q` at `i` (`Q467`). -/
theorem sib480 (hO : Ok V L need) {lv : List Hole} {r : Reg → Word} {M : MachineState} {bc : List K}
    {pi : Digest} {pf : Proof} {b : Model.BytecodeRust} {bbs pbs bo bp bsib : List Hole} {k i : Nat}
    {paths later : List (List Hole)} (hX : X480 V lv r M bc pi pf b bbs pbs bo bp bsib k i paths later)
    (kN : ∀ lv' r' M', Q467 V lv' r' M' bc pi pf b bbs pbs bo bp k i paths later → At V 934 r' M') :
    At V 960 r M := by
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hw := hO.win
  unfold WinFacts at hw
  have hi := hO.img
  unfold ImgFacts at hi
  have hae := hO.fx.hae
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hfr := hX.fz.dec.fr
  have h2 : r .x2 = V.sp := hfr.sp
  have hWs : WindowsH V.env V.top M := hO.fx.win.after hfr.code
  have hst := hfr.static
  obtain ⟨τ, hH, hsub⟩ := hX.heap
  obtain ⟨h, hat, -, -⟩ := id hH
  have hx20 : r .x20 = allocA := by rw [hfr.alloc]; unfold allocW; rw [hae]; rfl
  have hx9 : r .x9 = 0xa0002010#64 := by rw [hX.fz.list]; unfold allocW; rw [hae]; rfl
  obtain ⟨hPH, h24, hsb⟩ := hX.phase
  obtain ⟨i23, i18, ph, hph, hlen16, ⟨c, hcap, hcl, hbuf⟩, h25, hpl, -⟩ := id hPH
  rcases hbuf with ⟨h0, -⟩ | ⟨-, pbb, rfl, hpa, hps⟩
  · omega
  have hpbl : pbb ∈ lv := hsub.subset (by simp)
  obtain ⟨hb1, hb2, hb3, hb4⟩ := Shared.alloc_block_bd hae hat hpbl
  have hpsz := Shared.le_alignSize (56 * c)
  have hx18n : (r .x18).toNat = pbb.addr := hpa.symm
  have tA : ∀ e, e < 56 → (r .x18 + BitVec.ofNat 64 (56 * i + e)).toNat = pbb.addr + 56 * i + e := fun e he => by
    rw [toNat_add_ofNat (by omega)]; omega
  have eA : ∀ e d (c' : Word), c'.toNat + d = 2 ^ 64 → d ≤ 32 → e = 32 - d →
      r .x18 + BitVec.ofNat 64 (56 * i + 32) + c' = r .x18 + BitVec.ofNat 64 (56 * i + e) := fun e d c' hc hd he => by
    rw [add_ofNat_sub hc (by omega) (by omega)]; congr 2; omega
  have hBd : Bd lv := fun c hc => by have := Shared.alloc_block_bd hae hat hc; omega
  obtain ⟨⟨co, h27, hcol, hobuf⟩, hll, -⟩ := id hX.outer
  rcases hobuf with ⟨h0, -⟩ | ⟨-, ob, rfl, hoa, hos⟩
  · omega
  have hobl : ob ∈ lv := hsub.subset (by simp)
  obtain ⟨hc1, hc2, hc3, hc4⟩ := Shared.alloc_block_bd hae hat hobl
  have hosz := Shared.le_alignSize (24 * co)
  have tH : ∀ e, e < 24 → (r .x23 + BitVec.ofNat 64 e).toNat = ob.addr + 24 * k + e := fun e he => by
    rw [i23, toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]; omega
  have tH0 : (r .x23).toNat = ob.addr + 24 * k := by rw [i23, toNat_add_ofNat (by omega)]; omega
  have post : ∀ lv' (r' : Reg → Word) (M' : MachineState), Fz V.env V.words V.R0 V.m0 r' M' bc pi pf b bbs pbs →
      (∃ τ', HeapPre V.env.alloc lv' [] τ' M') →
      (bbs ++ [ob] ++ [pbb] ++ paths.flatten ++ later.flatten).Subperm lv' →
      KeepOn M M' ([ob] ++ later.flatten ++ ([pbb] ++ paths.flatten)) → r' .x8 = r .x8 →
      r' .x18 = r .x18 → r' .x21 = r .x21 → r' .x22 = r .x22 → r' .x23 = r .x23 → r' .x24 = r .x24 →
      r' .x25 = r .x25 → r' .x27 = r .x27 → At V 934 r' M' := by
    intro lv' r' M' hz ⟨τ', hH'⟩ hsub' hk e8 e18 e21 e22 e23 e24 e25 e27
    have hb := hBd.mono fun c hc => hsub.subset (mem_sib (X := bsib) (bbs := bbs) hc).2
    have m1 : ∀ c ∈ [ob] ++ later.flatten, c ∈ [ob] ++ later.flatten ++ ([pbb] ++ paths.flatten) :=
      fun c hc => List.mem_append_left _ hc
    have m2 : ∀ c ∈ [pbb] ++ paths.flatten, c ∈ [ob] ++ later.flatten ++ ([pbb] ++ paths.flatten) :=
      fun c hc => List.mem_append_right _ hc
    have hph := PhaseHd.keep hPH e8 e18 e23 e25 (hk.word (c := ob) (by simp) tH0 (by omega) (by omega))
      (hk.word (c := ob) (by simp) (tH 8 (by omega)) (by omega) (by omega))
      (hk.word (c := ob) (by simp) (tH 16 (by omega)) (by omega) (by omega)) (hk.mono m2) (hb.mono m2)
    exact kN lv' r' M' ⟨hz, ⟨by rw [e22]; exact hX.idx.1, by rw [e21]; exact hX.idx.2⟩,
      hX.outer.keep e8 e27 (hk.mono m1) (hb.mono m1), ⟨hph, by rw [e24, e18]; exact h24⟩, τ', hH', hsub'⟩
  have hbl : ∀ x ∈ bbs, x ∈ lv := fun x hx => hsub.subset (by simp [hx])
  have hzr : ∀ r' : Reg → Word, r' .x2 = V.sp → r' .x9 = 0xa0002010#64 → r' .x19 = r .x19 →
      r' .x20 = allocA →
      Fz V.env V.words V.R0 V.m0 r' M bc pi pf b bbs pbs := fun r' e2 e9 e19 e20 =>
    hO.fz_keep hX.fz hat hbl hbl (fun a h => absurd rfl h) (FrameW.refl _ M) rfl (e2.trans h2.symm)
      (e9.trans hx9.symm) e19 (e20.trans hx20.symm)
  have hR := And.intro h2 (And.intro hx20 (And.intro hx9 h24))
  unfold At
  rv_introT hR
  rcases hsb with ⟨hs0, rfl⟩ | ⟨hsp, sb, rfl, hsa, hss⟩
  · rv_symTH hp stop [934] with [hL] using [free_contractA hae hD h lv pbb 1#64 ⟨8, rfl⟩]
    all_goals first
      | (rw [eA 24 8 _ rfl (by omega) rfl, inWindow_iff, tA 24 (by omega)]; omega)
      | (rw [eA 24 8 _ rfl (by omega) rfl, tA 24 (by omega)]; omega)
      | (rw [inWindow_iff, tA 32 (by omega)]; omega)
      | (rw [tA 32 (by omega)]; omega)
      | skip
    · exact post lv _ M (hzr _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x19 ..)
        (Tactic.rf_get_x20 ..)) ⟨τ, hH⟩ (by simpa using hsub) (fun _ _ _ _ => rfl) (Tactic.rf_get_x8 ..)
        (Tactic.rf_get_x18 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..)
        ((Tactic.rf_get_x24 ..).trans h24.symm) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..)
    all_goals
      rw [eA 24 8 _ rfl (by omega) rfl] at hc
      exact absurd (BitVec.eq_of_toNat_eq (by simp; omega)) hc
  · have hsbl : sb ∈ lv := hsub.subset (by simp)
    obtain ⟨hl1, hl2, hl3, hl4⟩ := Shared.alloc_block_bd hae hat hsbl
    have hssz := Shared.le_alignSize (32 * (M.getMem (r .x18 + BitVec.ofNat 64 (56 * i + 24))).toNat)
    have hmid := List.perm_middle (a := sb) (l₁ := bbs ++ [ob] ++ [pbb]) (l₂ := paths.flatten ++ later.flatten)
    have hE : (bbs ++ [ob] ++ [pbb] ++ paths.flatten ++ later.flatten).Subperm (lv.erase sb) :=
      subperm_erase (by simpa using hmid) hsub
    have h11 : (M.getMem (r .x18 + BitVec.ofNat 64 (56 * i + 32))).toNat = sb.addr := hsa.symm
    have h13 : alignSize (M.getMem (r .x18 + BitVec.ofNat 64 (56 * i + 32) + 18446744073709551608#64) <<< 5).toNat =
        sb.size := by
      rw [eA 24 8 _ rfl (by omega) rfl, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), hss]
      congr 1; omega
    rv_symTH hp stop [934] with [hL] using [free_contractA hae hD h lv sb 1#64 ⟨8, rfl⟩]
    all_goals first
      | (rw [eA 24 8 _ rfl (by omega) rfl, inWindow_iff, tA 24 (by omega)]; omega)
      | (rw [eA 24 8 _ rfl (by omega) rfl, tA 24 (by omega)]; omega)
      | (rw [inWindow_iff, tA 32 (by omega)]; omega)
      | (rw [tA 32 (by omega)]; omega)
      | skip
    · rw [eA 24 8 _ rfl (by omega) rfl] at hc
      have := congrArg BitVec.toNat hc
      simp at this; omega
    · refine freePreA_intro hat hsbl ?_ ?_ ?_ ?_ <;> rw [Tactic.rf_set_x1]
      · rw [Tactic.rf_get_x10]
      · rw [Tactic.rf_get_x11]; exact h11
      · rw [Tactic.rf_get_x12]
      · rw [Tactic.rf_get_x13]; exact h13
    obtain ⟨⟨h', hA'⟩, hchg, hF', -, hc'⟩ := hO.free (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15)
      (hc1 := hret1_17) (by rw [Tactic.rf_set_x1, Tactic.rf_get_x2]) hat hsbl
      (by rw [Tactic.rf_set_x1, Tactic.rf_get_x10]) (by rw [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
      (by rw [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    have hk := hO.kept hchg
    generalize MachineState.setMem m1 allocA (MachineState.getMem m1 allocA - r1 .x11) = M' at hk hA' hchg hF' hc' ⊢
    refine post (lv.erase sb) _ M' (hO.fz_keep hX.fz hat hbl (fun x hx => hE.subset (by simp [hx])) hchg hF' hc'
      ((Tactic.rf_get_x2 ..).trans h2.symm) ((Tactic.rf_get_x9 ..).trans hx9.symm) (Tactic.rf_get_x19 ..)
      ((Tactic.rf_get_x20 ..).trans hx20.symm)) ⟨_, h', hA', by simp, le_refl _⟩ hE (fun c hc a ha => ?_)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..)
      ((Tactic.rf_get_x24 ..).trans h24.symm) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..)
    have hcl : c ∈ lv.erase sb := hE.subset (mem_sib (X := [sb]) hc).1
    have hcl' : c ∈ lv := hsub.subset (mem_sib (X := [sb]) (bbs := bbs) hc).2
    exact hk a (.inr ⟨c, hcl, ha, by have := Shared.alloc_block_bd hae hat hcl'; unfold Hole.stop; omega⟩)

/-- **`Outer` at the same memory** with the registers it reads. -/
theorem Outer.regs {pf : Proof} {r r' : Reg → Word} {M : MachineState} {bo : List Hole} {k : Nat}
    {later : List (List Hole)} (h : Outer pf r M bo k later) (e8 : r' .x8 = r .x8) (e27 : r' .x27 = r .x27) :
    Outer pf r' M bo k later := by
  unfold Outer at *; rw [e8, e27]; exact h

/-- **`PhaseHd` at the same memory** with the registers it reads. -/
theorem PhaseHd.regs {pf : Proof} {r r' : Reg → Word} {M : MachineState} {bp : List Hole} {k i0 : Nat}
    {paths : List (List Hole)} (h : PhaseHd pf r M bp k i0 paths) (e8 : r' .x8 = r .x8) (e18 : r' .x18 = r .x18)
    (e23 : r' .x23 = r .x23) (e25 : r' .x25 = r .x25) : PhaseHd pf r' M bp k i0 paths := by
  unfold PhaseHd at *; rw [e8, e18, e23, e25]; exact h

/-- **`Fz` at the same memory** with the registers it reads. -/
theorem Cut.Fz.regs {V : Ent} {r r' : Reg → Word} {M : MachineState} {bc : List K} {pi : Digest} {pf : Proof}
    {b : Model.BytecodeRust} {bbs pbs : List Hole} (h : Fz V.env V.words V.R0 V.m0 r M bc pi pf b bbs pbs)
    (e2 : r' .x2 = r .x2) (e9 : r' .x9 = r .x9) (e19 : r' .x19 = r .x19) (e20 : r' .x20 = r .x20) :
    Fz V.env V.words V.R0 V.m0 r' M bc pi pf b bbs pbs := by
  obtain ⟨⟨hfr, hd, hbc, hpi⟩, hn, hv, hl⟩ := h
  exact ⟨⟨⟨hfr.pre, hfr.len, hfr.image, by rw [e2]; exact hfr.sp, hfr.frame, hfr.static, hfr.code, hfr.saved,
    hfr.input, by rw [e20]; exact hfr.alloc⟩, hd, hbc, hpi⟩, hn, by rw [e19]; exact hv, by rw [e9]; exact hl⟩

/-- **Label 492**: every path of phase `k` freed, its paths' buffer `bp` left (`s7` the header, `s2` the buffer). -/
structure X492 (V : Ent) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bc : List K) (pi : Digest)
    (pf : Proof) (b : Model.BytecodeRust) (bbs pbs bo bp : List Hole) (k : Nat) (later : List (List Hole)) :
    Prop where
  fz : Fz V.env V.words V.R0 V.m0 regs m bc pi pf b bbs pbs
  idx : regs .x22 = BitVec.ofNat 64 k ∧ regs .x21 = BitVec.ofNat 64 pf.openings.length
  outer : Outer pf regs m bo k later
  phase : regs .x23 = regs .x8 + BitVec.ofNat 64 (24 * k) ∧
    ∃ c, m.getMem (regs .x23) = BitVec.ofNat 64 c ∧ BufH (regs .x18) (56 * c) bp
  heap : ∃ τ, HeapPre V.env.alloc live [] τ m ∧ (bbs ++ bo ++ bp ++ later.flatten).Subperm live

set_option linter.unusedTactic false in
set_option rv_sym.heap true in
/-- **Labels 467, 468**: the next path (`X469`), or with every path of phase `k` freed its buffer (`X492`). -/
theorem head467 (hO : Ok V L need) {lv : List Hole} {r : Reg → Word} {M : MachineState} {bc : List K}
    {pi : Digest} {pf : Proof} {b : Model.BytecodeRust} {bbs pbs bo bp : List Hole} {k i : Nat}
    {paths later : List (List Hole)} (hX : Q467 V lv r M bc pi pf b bbs pbs bo bp k i paths later)
    (kE : ∀ lv' r' M', X492 V lv' r' M' bc pi pf b bbs pbs bo bp k later → At V 984 r' M')
    (kN : ∀ pb rest, paths = pb :: rest →
      ∀ lv' r' M', X469 V lv' r' M' bc pi pf b bbs pbs bo bp k (i + 1) (pb :: rest) later → At V 938 r' M') :
    At V 934 r M := by
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hX.fz.dec.fr
  have h2 : r .x2 = V.sp := hfr.sp
  obtain ⟨τ, hH, hsub⟩ := hX.heap
  obtain ⟨hPH, h24⟩ := hX.phase
  obtain ⟨i23, i18, ph, hph, hlen16, ⟨c, hcap, hcl, hbuf⟩, h25, hpl, -⟩ := id hPH
  rcases hbuf with ⟨h0, -⟩ | ⟨-, pbb, rfl, hpa, hps⟩
  · omega
  have hpbl : pbb ∈ lv := hsub.subset (by simp)
  obtain ⟨h, hat, -, -⟩ := id hH
  obtain ⟨hb1, hb2, hb3, hb4⟩ := Shared.alloc_block_bd hO.fx.hae hat hpbl
  have hpsz := Shared.le_alignSize (56 * c)
  have tA : (r .x18 + BitVec.ofNat 64 (56 * i + 32) + 56#64).toNat = pbb.addr + 56 * i + 88 := by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]; omega
  have tB : (r .x18 + BitVec.ofNat 64 (56 * ph.length + 32)).toNat = pbb.addr + 56 * ph.length + 32 := by
    rw [toNat_add_ofNat (by omega)]; omega
  have hR := And.intro h2 (And.intro h24 h25)
  unfold At
  rv_introT hR
  rv_symTH hp stop [938, 984] with [hL]
  · refine kE lv _ M ⟨hX.fz.regs ((Tactic.rf_get_x2 ..).trans h2.symm) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x19 ..)
      (Tactic.rf_get_x20 ..), ⟨by rw [Tactic.rf_get_x22]; exact hX.idx.1,
      by rw [Tactic.rf_get_x21]; exact hX.idx.2⟩, hX.outer.regs (Tactic.rf_get_x8 ..) (Tactic.rf_get_x27 ..),
      ⟨by rw [Tactic.rf_get_x23, Tactic.rf_get_x8]; exact i23, c, by rw [Tactic.rf_get_x23]; exact hcap,
      by rw [Tactic.rf_get_x18]; exact .inr ⟨by omega, pbb, rfl, hpa, hps⟩⟩,
      τ, hH, ?_⟩
    cases paths with
    | nil => simpa using hsub
    | cons pb rest =>
      have := congrArg BitVec.toNat hc
      rw [tA, tB] at this
      simp only [List.length_cons] at hpl; omega
  · cases paths with
    | nil => exact absurd (by apply BitVec.eq_of_toNat_eq; rw [tA, tB]; simp at hpl; omega) hc
    | cons pb rest =>
      refine kN pb rest rfl lv _ M ⟨hX.fz.regs ((Tactic.rf_get_x2 ..).trans h2.symm) (Tactic.rf_get_x9 ..)
        (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..), ⟨by rw [Tactic.rf_get_x22]; exact hX.idx.1,
        by rw [Tactic.rf_get_x21]; exact hX.idx.2⟩,
        hX.outer.regs (Tactic.rf_get_x8 ..) (Tactic.rf_get_x27 ..),
        ⟨hPH.regs (Tactic.rf_get_x8 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x23 ..) ?_, ?_⟩, τ, hH, hsub⟩
      · rw [Tactic.rf_get_x25]; exact h25.symm
      · rw [Tactic.rf_get_x24, Tactic.rf_get_x18, add_ofNat_add_ofNat,
          show 56 * i + 32 + 56 = 56 * (i + 1) + 32 by ring]

/-- **Label 452**: phase `k`'s blocks freed, the later phases' left. -/
structure X452 (V : Ent) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bc : List K) (pi : Digest)
    (pf : Proof) (b : Model.BytecodeRust) (bbs pbs bo : List Hole) (k : Nat) (later : List (List Hole)) :
    Prop where
  fz : Fz V.env V.words V.R0 V.m0 regs m bc pi pf b bbs pbs
  idx : regs .x22 = BitVec.ofNat 64 k ∧ regs .x21 = BitVec.ofNat 64 pf.openings.length
  outer : Outer pf regs m bo k later
  heap : ∃ τ, HeapPre V.env.alloc live [] τ m ∧ (bbs ++ bo ++ later.flatten).Subperm live

/-- The outer buffer's and later phases' blocks among those in use. -/
theorem mem_outer {c : Hole} {bbs bo : List Hole} {later : List (List Hole)} (hc : c ∈ bo ++ later.flatten) :
    c ∈ bbs ++ bo ++ later.flatten := by
  simp only [List.mem_append] at hc ⊢; tauto

set_option linter.unusedTactic false in
set_option rv_sym.heap true in
/-- **Labels 492 to 505**: phase `k`'s paths' buffer freed when it is not empty, to `X452`. -/
theorem end492 (hO : Ok V L need) {lv : List Hole} {r : Reg → Word} {M : MachineState} {bc : List K}
    {pi : Digest} {pf : Proof} {b : Model.BytecodeRust} {bbs pbs bo bp : List Hole} {k : Nat}
    {later : List (List Hole)} (hX : X492 V lv r M bc pi pf b bbs pbs bo bp k later)
    (kN : ∀ lv' r' M', X452 V lv' r' M' bc pi pf b bbs pbs bo k later → At V 904 r' M') :
    At V 984 r M := by
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hw := hO.win
  unfold WinFacts at hw
  have hi := hO.img
  unfold ImgFacts at hi
  have hae := hO.fx.hae
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hfr := hX.fz.dec.fr
  have h2 : r .x2 = V.sp := hfr.sp
  have hWs : WindowsH V.env V.top M := hO.fx.win.after hfr.code
  have hst := hfr.static
  obtain ⟨τ, hH, hsub⟩ := hX.heap
  obtain ⟨h, hat, -, -⟩ := id hH
  have hx20 : r .x20 = allocA := by rw [hfr.alloc]; unfold allocW; rw [hae]; rfl
  have hx9 : r .x9 = 0xa0002010#64 := by rw [hX.fz.list]; unfold allocW; rw [hae]; rfl
  obtain ⟨i23, c, hcap, hbuf⟩ := hX.phase
  have hBd : Bd lv := fun c hc => by have := Shared.alloc_block_bd hae hat hc; omega
  obtain ⟨⟨co, h27, hcol, hobuf⟩, hll, -⟩ := id hX.outer
  rcases hobuf with ⟨h0, -⟩ | ⟨-, ob, rfl, hoa, hos⟩
  · omega
  have hobl : ob ∈ lv := hsub.subset (by simp)
  obtain ⟨hc1, hc2, hc3, hc4⟩ := Shared.alloc_block_bd hae hat hobl
  have hosz := Shared.le_alignSize (24 * co)
  have tH0 : (r .x23).toNat = ob.addr + 24 * k := by rw [i23, toNat_add_ofNat (by omega)]; omega
  have hbl : ∀ x ∈ bbs, x ∈ lv := fun x hx => hsub.subset (by simp [hx])
  have hS : ∀ c ∈ [ob] ++ later.flatten, c ∈ lv := fun c hc => hsub.subset (by
    simp only [List.mem_append, List.mem_singleton] at hc ⊢; tauto)
  have hR := And.intro h2 (And.intro hx20 hx9)
  unfold At
  rv_introT hR
  rcases hbuf with ⟨h0, rfl⟩ | ⟨hc0, pbb, rfl, hpa, hps⟩
  · obtain rfl : c = 0 := by omega
    rv_symTH hp stop [904] with [hL]
    all_goals first
      | (rw [inWindow_iff, tH0]; omega)
      | (rw [tH0]; omega)
      | skip
    · refine kN lv _ M ⟨hX.fz.regs ((Tactic.rf_get_x2 ..).trans h2.symm) ((Tactic.rf_get_x9 ..).trans hx9.symm)
        (Tactic.rf_get_x19 ..) ((Tactic.rf_get_x20 ..).trans hx20.symm), ⟨by rw [Tactic.rf_get_x22]; exact hX.idx.1,
        by rw [Tactic.rf_get_x21]; exact hX.idx.2⟩, hX.outer.regs (Tactic.rf_get_x8 ..) (Tactic.rf_get_x27 ..),
        τ, hH, by simpa using hsub⟩
    · exact absurd hcap hc
  · have hpbl : pbb ∈ lv := hsub.subset (by simp)
    obtain ⟨hb1, hb2, hb3, hb4⟩ := Shared.alloc_block_bd hae hat hpbl
    have hpsz := Shared.le_alignSize (56 * c)
    have hcs : c < 2 ^ 32 := by omega
    have hE : (bbs ++ [ob] ++ later.flatten).Subperm (lv.erase pbb) := by
      have hmid := List.perm_middle (a := pbb) (l₁ := bbs ++ [ob]) (l₂ := later.flatten)
      exact subperm_erase (by simpa using hmid) hsub
    have h13 : alignSize (BitVec.ofNat 64 c <<< 6 - BitVec.ofNat 64 c <<< 3).toNat = pbb.size := by
      rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := c) (by omega), Nat.mod_eq_of_lt (a := c * 2 ^ 6) (by omega),
        Nat.mod_eq_of_lt (a := c * 2 ^ 3) (by omega), hps]
      congr 1; omega
    rv_symTH hp stop [904] with [hL] using [free_contractA hae hD h lv pbb 8#64 ⟨1, rfl⟩]
    all_goals first
      | (rw [inWindow_iff, tH0]; omega)
      | (rw [tH0]; omega)
      | skip
    · rw [hcap] at hc
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega)] at this
      simp at this; omega
    · refine freePreA_intro hat hpbl ?_ ?_ ?_ ?_ <;> rw [Tactic.rf_set_x1]
      · rw [Tactic.rf_get_x10]
      · rw [Tactic.rf_get_x11]; exact hpa.symm
      · rw [Tactic.rf_get_x12]
      · rw [Tactic.rf_get_x13, hcap]; exact h13
    obtain ⟨⟨h', hA'⟩, hchg, hF', -, hc'⟩ := hO.free (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15)
      (hc1 := hret1_17) (by rw [Tactic.rf_set_x1, Tactic.rf_get_x2]) hat hpbl
      (by rw [Tactic.rf_set_x1, Tactic.rf_get_x10]) (by rw [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact hpa.symm)
      (by rw [Tactic.rf_set_x1, Tactic.rf_get_x13, hcap]; exact h13)
    have hk := hO.kept hchg
    generalize MachineState.setMem m1 allocA (MachineState.getMem m1 allocA - r1 .x11) = M' at hk hA' hchg hF' hc' ⊢
    have hko : KeepOn M M' ([ob] ++ later.flatten) := fun c hc a ha => by
      have hcl : c ∈ lv.erase pbb := hE.subset (mem_outer hc)
      exact hk a (.inr ⟨c, hcl, ha, by have := Shared.alloc_block_bd hae hat (hS c hc); unfold Hole.stop; omega⟩)
    exact kN (lv.erase pbb) _ M' ⟨hO.fz_keep hX.fz hat hbl (fun x hx => hE.subset (by simp [hx])) hchg hF' hc'
      ((Tactic.rf_get_x2 ..).trans h2.symm) ((Tactic.rf_get_x9 ..).trans hx9.symm) (Tactic.rf_get_x19 ..)
      ((Tactic.rf_get_x20 ..).trans hx20.symm), ⟨by rw [Tactic.rf_get_x22]; exact hX.idx.1,
      by rw [Tactic.rf_get_x21]; exact hX.idx.2⟩,
      hX.outer.keep (Tactic.rf_get_x8 ..) (Tactic.rf_get_x27 ..) hko (hBd.mono hS), _,
      ⟨h', hA', by simp, le_refl _⟩, hE⟩

/-- **The openings' outer vector and the phases from `k`** (`s0` the buffer, `s11` its capacity). -/
def OuterAt (pf : Proof) (regs : Reg → Word) (m : MachineState) (bo : List Hole) (k : Nat)
    (later : List (List Hole)) : Prop :=
  (∃ c, regs .x27 = BitVec.ofNat 64 c ∧ pf.openings.length ≤ c ∧ BufH (regs .x8) (24 * c) bo) ∧
    later.length + k = pf.openings.length ∧
    ∀ j (h : j < later.length), ∃ ph, pf.openings[k + j]? = some ph ∧
      PhaseAtH m (regs .x8 + BitVec.ofNat 64 (24 * (k + j))) ph later[j]

/-- `Outer` after phase `k` is `OuterAt` from `k + 1`. -/
theorem Outer.at {pf : Proof} {r : Reg → Word} {M : MachineState} {bo : List Hole} {k : Nat}
    {later : List (List Hole)} (h : Outer pf r M bo k later) : OuterAt pf r M bo (k + 1) later :=
  ⟨h.1, by have := h.2.1; omega, h.2.2⟩

/-- `OuterAt` from phase `k` is `Outer` after it. -/
theorem OuterAt.tail {pf : Proof} {r : Reg → Word} {M : MachineState} {bo cur : List Hole} {k : Nat}
    {rest : List (List Hole)} (h : OuterAt pf r M bo k (cur :: rest)) : Outer pf r M bo k rest := by
  obtain ⟨hc, hl, hph⟩ := h
  refine ⟨hc, by simp only [List.length_cons] at hl; omega, fun j hj => ?_⟩
  obtain ⟨ph, h1, h2⟩ := hph (j + 1) (by simp; omega)
  rw [show k + (j + 1) = k + 1 + j by omega] at h1 h2
  exact ⟨ph, h1, h2⟩

/-- **`OuterAt` at the same memory** with the registers it reads. -/
theorem OuterAt.regs {pf : Proof} {r r' : Reg → Word} {M : MachineState} {bo : List Hole} {k : Nat}
    {later : List (List Hole)} (h : OuterAt pf r M bo k later) (e8 : r' .x8 = r .x8) (e27 : r' .x27 = r .x27) :
    OuterAt pf r' M bo k later := by
  unfold OuterAt at *; rw [e8, e27]; exact h

/-- **Label 454**: phase `k` next, the phases from `k` live. -/
structure X454 (V : Ent) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bc : List K) (pi : Digest)
    (pf : Proof) (b : Model.BytecodeRust) (bbs pbs bo : List Hole) (k : Nat) (later : List (List Hole)) :
    Prop where
  fz : Fz V.env V.words V.R0 V.m0 regs m bc pi pf b bbs pbs
  idx : k < pf.openings.length ∧ regs .x22 = BitVec.ofNat 64 k ∧ regs .x21 = BitVec.ofNat 64 pf.openings.length
  outer : OuterAt pf regs m bo k later
  heap : ∃ τ, HeapPre V.env.alloc live [] τ m ∧ (bbs ++ bo ++ later.flatten).Subperm live

set_option linter.unusedTactic false in
set_option rv_sym.heap true in
/-- **Labels 452, 453**: the next phase (`X454`), or with every phase freed the outer buffer (`X506`). -/
theorem head452 (hO : Ok V L need) {lv : List Hole} {r : Reg → Word} {M : MachineState} {bc : List K}
    {pi : Digest} {pf : Proof} {b : Model.BytecodeRust} {bbs pbs bo : List Hole} {k : Nat}
    {later : List (List Hole)} (hX : X452 V lv r M bc pi pf b bbs pbs bo k later)
    (kT : ∀ lv' r' M', X506 V lv' r' M' bc pi pf b bbs pbs bo → At V 1012 r' M')
    (kN : ∀ lv' r' M', X454 V lv' r' M' bc pi pf b bbs pbs bo (k + 1) later → At V 908 r' M') :
    At V 904 r M := by
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hae := hO.fx.hae
  have hfr := hX.fz.dec.fr
  have h2 : r .x2 = V.sp := hfr.sp
  obtain ⟨τ, hH, hsub⟩ := hX.heap
  obtain ⟨h, hat, -, -⟩ := id hH
  obtain ⟨h22, h21⟩ := hX.idx
  obtain ⟨⟨co, h27, hcol, hobuf⟩, hll, -⟩ := id hX.outer
  rcases hobuf with ⟨h0, -⟩ | ⟨-, ob, rfl, hoa, hos⟩
  · omega
  have hobl : ob ∈ lv := hsub.subset (by simp)
  obtain ⟨hc1, hc2, hc3, hc4⟩ := Shared.alloc_block_bd hae hat hobl
  have hosz := Shared.le_alignSize (24 * co)
  have hR := And.intro h2 (And.intro h22 h21)
  unfold At
  rv_introT hR
  have hz : ∀ r' : Reg → Word, r' .x2 = V.sp → r' .x9 = r .x9 → r' .x19 = r .x19 → r' .x20 = r .x20 →
      Fz V.env V.words V.R0 V.m0 r' M bc pi pf b bbs pbs := fun r' e2 e9 e19 e20 =>
    hX.fz.regs (e2.trans h2.symm) e9 e19 e20
  rv_symTH hp stop [1012, 908] with [hL]
  · have := congrArg BitVec.toNat hc
    rw [BitVec.ofNat_add_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k + 1 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show pf.openings.length < 2 ^ 64 by omega)] at this
    obtain rfl : later = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact kT lv _ M ⟨(hz _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x19 ..)
      (Tactic.rf_get_x20 ..)).fy, ⟨co, by rw [Tactic.rf_get_x27]; exact h27,
      by rw [Tactic.rf_get_x8]; exact .inr ⟨by omega, ob, rfl, hoa, hos⟩⟩,
      τ, hH, by simpa using hsub⟩
  · exact kN lv _ M ⟨hz _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..),
      ⟨by by_contra hh; exact hc (by rw [BitVec.ofNat_add_ofNat]; congr 1; omega),
        by rw [Tactic.rf_get_x22, BitVec.ofNat_add_ofNat], by rw [Tactic.rf_get_x21]⟩,
      hX.outer.at.regs (Tactic.rf_get_x8 ..) (Tactic.rf_get_x27 ..), τ, hH, hsub⟩

/-- **`56 n` as the code computes it** (`n << 6 - n << 3`). -/
theorem ofNat_shl56 {n : Nat} (h : n < 2 ^ 32) :
    BitVec.ofNat 64 n <<< 6 - BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (56 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := n) (by omega),
    Nat.mod_eq_of_lt (a := n * 2 ^ 6) (by omega), Nat.mod_eq_of_lt (a := n * 2 ^ 3) (by omega),
    Nat.mod_eq_of_lt (a := 56 * n) (by omega)]
  omega

set_option linter.unusedTactic false in
set_option rv_sym.heap true in
/-- **Labels 454 to 466**: phase `k`'s header read, to its first path (`X469` at `0`) or, with no path, its buffer's
free (`X492`). -/
theorem enter454 (hO : Ok V L need) {lv : List Hole} {r : Reg → Word} {M : MachineState} {bc : List K}
    {pi : Digest} {pf : Proof} {b : Model.BytecodeRust} {bbs pbs bo cur : List Hole} {k : Nat}
    {rest : List (List Hole)} (hX : X454 V lv r M bc pi pf b bbs pbs bo k (cur :: rest))
    (kE : ∀ bp lv' r' M', X492 V lv' r' M' bc pi pf b bbs pbs bo bp k rest → At V 984 r' M')
    (kN : ∀ bp pb paths lv' r' M', X469 V lv' r' M' bc pi pf b bbs pbs bo bp k 0 (pb :: paths) rest →
      At V 938 r' M') :
    At V 908 r M := by
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hw := hO.win
  unfold WinFacts at hw
  have hi := hO.img
  unfold ImgFacts at hi
  have hae := hO.fx.hae
  have hfr := hX.fz.dec.fr
  have h2 : r .x2 = V.sp := hfr.sp
  have hWs : WindowsH V.env V.top M := hO.fx.win.after hfr.code
  have hst := hfr.static
  obtain ⟨τ, hH, hsub⟩ := hX.heap
  obtain ⟨h, hat, -, -⟩ := id hH
  obtain ⟨hk, h22, h21⟩ := hX.idx
  obtain ⟨⟨co, h27, hcol, hobuf⟩, hll, hphs⟩ := id hX.outer
  rcases hobuf with ⟨h0, -⟩ | ⟨-, ob, rfl, hoa, hos⟩
  · omega
  have hobl : ob ∈ lv := hsub.subset (by simp)
  obtain ⟨hc1, hc2, hc3, hc4⟩ := Shared.alloc_block_bd hae hat hobl
  have hosz := Shared.le_alignSize (24 * co)
  have tH : ∀ e, e < 24 → (r .x8 + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 e).toNat = ob.addr + 24 * k + e :=
    fun e he => by
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]; omega
  obtain ⟨ph, hph, hat0⟩ := hphs 0 (by simp)
  simp only [Nat.add_zero, List.getElem_cons_zero] at hph hat0
  obtain ⟨cap, ptr, buf, ebs, hcm, hpm, hlm, hlc, hc64, hpb, hbuf, hebl, hel, rfl⟩ := hat0
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, GenF.Layouts.MerklePath.byteSize,
    BitVec.add_zero] at hcm hpm hlm hbuf hel
  have e23 := ofNat_shl24 k
  have hz : ∀ r' : Reg → Word, r' .x2 = V.sp → r' .x9 = r .x9 → r' .x19 = r .x19 → r' .x20 = r .x20 →
      Fz V.env V.words V.R0 V.m0 r' M bc pi pf b bbs pbs := fun r' e2 e9 e19 e20 =>
    hX.fz.regs (e2.trans h2.symm) e9 e19 e20
  have hR := And.intro h2 h22
  unfold At
  rv_introT hR
  rv_symTH hp stop [984, 938] with [hL]
  all_goals first
    | (rw [e23, inWindow_iff, tH 16 (by omega)]; omega)
    | (rw [e23, tH 16 (by omega)]; omega)
    | (rw [e23, inWindow_iff, tH 8 (by omega)]; omega)
    | (rw [e23, tH 8 (by omega)]; omega)
    | skip
  · rw [e23, hlm] at hc
    have hl0 : ph.length = 0 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simpa using this
    obtain rfl : ebs = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine kE buf lv _ M ⟨hz _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x19 ..)
      (Tactic.rf_get_x20 ..), ⟨by rw [Tactic.rf_get_x22], by rw [Tactic.rf_get_x21]; exact h21⟩,
      hX.outer.tail.regs (Tactic.rf_get_x8 ..) (Tactic.rf_get_x27 ..),
      ⟨by rw [Tactic.rf_get_x23, Tactic.rf_get_x8, e23],
      cap, by rw [Tactic.rf_get_x23, e23]; exact hcm, by rw [Tactic.rf_get_x18, e23, hpm]; exact hbuf⟩, τ, hH, ?_⟩
    simpa using hsub
  · rw [e23, hlm] at hc
    have hl0 : ph.length ≠ 0 := fun h0 => hc (by rw [h0])
    rcases hbuf with ⟨h0, -⟩ | ⟨-, pbb, rfl, hpa, hps⟩
    · omega
    have hpbl : pbb ∈ lv := hsub.subset (by simp)
    obtain ⟨hb1, hb2, hb3, hb4⟩ := Shared.alloc_block_bd hae hat hpbl
    have hpsz := Shared.le_alignSize (56 * cap)
    obtain ⟨pb, paths, rfl⟩ : ∃ pb paths, ebs = pb :: paths := by
      cases ebs with
      | nil => simp at hebl; omega
      | cons pb paths => exact ⟨pb, paths, rfl⟩
    have e25 : ptr + 32#64 + (BitVec.ofNat 64 ph.length <<< 6 - BitVec.ofNat 64 ph.length <<< 3) =
        ptr + BitVec.ofNat 64 (56 * ph.length + 0x20) := by
      rw [ofNat_shl56 (by omega), show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, add_ofNat_add_ofNat]
      congr 2; omega
    have hbf : BufH ptr (56 * cap) [pbb] := .inr ⟨by omega, pbb, rfl, hpa, hps⟩
    refine kN [pbb] pb paths lv _ M ⟨hz _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x19 ..)
      (Tactic.rf_get_x20 ..), ⟨by rw [Tactic.rf_get_x22], by rw [Tactic.rf_get_x21]; exact h21⟩,
      hX.outer.tail.regs (Tactic.rf_get_x8 ..) (Tactic.rf_get_x27 ..),
      ⟨⟨by rw [Tactic.rf_get_x23, Tactic.rf_get_x8, e23],
      by rw [Tactic.rf_get_x18, Tactic.rf_get_x23], ph, hph, by rw [Tactic.rf_get_x23, e23]; exact hlm,
      ⟨cap, by rw [Tactic.rf_get_x23, e23]; exact hcm, hlc, by rw [Tactic.rf_get_x18, e23, hpm]; exact hbf⟩,
      by rw [Tactic.rf_get_x25, Tactic.rf_get_x18, e23, hlm, hpm]; exact e25, by simpa using hebl,
      fun j hj => ⟨ph[j]'(by simp at hebl hj; omega), by simp, ?_⟩⟩,
      by rw [Tactic.rf_get_x24, Tactic.rf_get_x18, e23, hpm]⟩, τ, hH, by simpa using hsub⟩
    rw [Tactic.rf_get_x18, e23, hpm, Nat.zero_add]
    exact hel j _ (by simpa using hj)

/-- **Labels 467 to 505 from path `i`'s free on**: the rest of phase `k`'s paths and its buffer freed, to `X452`. -/
theorem q467_total (hO : Ok V L need) {bc : List K} {pi : Digest} {pf : Proof} {b : Model.BytecodeRust}
    {bbs pbs bo bp : List Hole} {k : Nat} {later : List (List Hole)}
    (hB : ∀ lv r M, X452 V lv r M bc pi pf b bbs pbs bo k later → At V 904 r M) :
    ∀ paths i lv r M, Q467 V lv r M bc pi pf b bbs pbs bo bp k i paths later → At V 934 r M := by
  intro paths
  induction paths with
  | nil =>
    exact fun i lv r M hX => head467 hO hX (fun _ _ _ h => end492 hO h hB) fun _ _ e => nomatch e
  | cons pb rest ih =>
    refine fun i lv r M hX => head467 hO hX (fun _ _ _ h => end492 hO h hB) fun _ _ e lv' r' M' h => ?_
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    exact leaf469 hO h fun _ _ _ _ h' => sib480 hO h' fun _ _ _ h'' => ih (i + 1) _ _ _ h''

/-- **Labels 452 to 505 after phase `k`**: the later phases freed, then the outer buffer and the bytecode's blocks
(`tail506`, `x526_total`, `tail563`). -/
theorem p452_total (hO : Ok V L need) (kV : K577 V) {bc : List K} {pi : Digest} {pf : Proof}
    {b : Model.BytecodeRust} {bbs pbs bo : List Hole} :
    ∀ later k lv r M, X452 V lv r M bc pi pf b bbs pbs bo k later → At V 904 r M := by
  intro later
  induction later with
  | nil =>
    refine fun k lv r M hX => head452 hO hX (fun _ _ _ h => tail506 hO h (fun _ _ _ _ h' => tail563 hO h' kV)
      fun _ _ _ _ _ h' => x526_total hO kV h') fun _ _ _ h => ?_
    have := h.idx.1
    have := h.outer.2.1
    simp only [List.length_nil] at this
    omega
  | cons cur rest ih =>
    refine fun k lv r M hX => head452 hO hX (fun _ _ _ h => tail506 hO h (fun _ _ _ _ h' => tail563 hO h' kV)
      fun _ _ _ _ _ h' => x526_total hO kV h') fun _ _ _ h => ?_
    exact enter454 hO h (fun _ _ _ _ h' => end492 hO h' (ih (k + 1)))
      fun _ _ _ _ _ _ h' => leaf469 hO h' fun _ _ _ _ h'' => sib480 hO h'' fun _ _ _ h3 =>
        q467_total hO (ih (k + 1)) _ 0 _ _ _ h3

/-- **`M5P` as `X452`**: its exact heap a `Subperm`. -/
theorem Cut.M5P.x452 {lv : List Hole} {r : Reg → Word} {M : MachineState} {bc : List K} {pi : Digest} {pf : Proof}
    {b : Model.BytecodeRust} {bbs pbs bo : List Hole} {k : Nat} {later : List (List Hole)}
    (h : M5P V.env V.words V.R0 V.m0 lv r M bc pi pf b bbs pbs bo k later) :
    X452 V lv r M bc pi pf b bbs pbs bo k later := by
  obtain ⟨τ, hH, hp, -⟩ := h.heap
  exact ⟨h.fz, h.idx.2, h.outer, τ, hH, hp.symm.subperm⟩

/-- **`M5Q` as `Q467`**: its exact heap a `Subperm`. -/
theorem Cut.M5Q.q467 {lv : List Hole} {r : Reg → Word} {M : MachineState} {bc : List K} {pi : Digest} {pf : Proof}
    {b : Model.BytecodeRust} {bbs pbs bo bp : List Hole} {k i : Nat} {paths later : List (List Hole)}
    (h : M5Q V.env V.words V.R0 V.m0 lv r M bc pi pf b bbs pbs bo bp k i paths later) :
    Q467 V lv r M bc pi pf b bbs pbs bo bp k i paths later := by
  obtain ⟨τ, hH, hp, -⟩ := h.heap
  obtain ⟨h22, h21, h23, h18⟩ := h.idx
  obtain ⟨ph, hph, -, hlen, hcap, h24, h25, hpl, hpaths⟩ := h.phase
  exact ⟨h.fz, ⟨h22, h21⟩, h.outer, ⟨⟨h23, h18, ph, hph, hlen, hcap, h25, by omega, hpaths⟩, h24⟩, τ, hH,
    hp.symm.subperm⟩

/-- **`K452`**: `M5P` (label 452) is total. -/
theorem k452 (hO : Ok V L need) (kV : K577 V) (k : Nat) : K452 V k :=
  fun _ _ _ _ _ _ _ later lv r M h => p452_total hO kV later k lv r M h.x452

/-- **`K467`**: `M5Q` (label 467) is total. -/
theorem k467 (hO : Ok V L need) (kV : K577 V) (k i : Nat) : K467 V k i :=
  fun _ _ _ _ _ _ _ _ paths later lv r M h => q467_total hO (p452_total hO kV later k) paths i lv r M h.q467

/-- info: 'Rv64mc.ProofF.Main.Cut.Fz.fy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cut.Fz.fy
/-- info: 'Rv64mc.ProofF.Main.Ok.fy_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.fy_keep
/-- info: 'Rv64mc.ProofF.Main.Ok.fz_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.fz_keep
/-- info: 'Rv64mc.ProofF.Main.fb_of_fz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fb_of_fz
/-- info: 'Rv64mc.ProofF.Main.tail506' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tail506
/-- info: 'Rv64mc.ProofF.Main.add_ofNat_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms add_ofNat_sub
/-- info: 'Rv64mc.ProofF.Main.KeepOn.agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KeepOn.agree
/-- info: 'Rv64mc.ProofF.Main.KeepOn.word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KeepOn.word
/-- info: 'Rv64mc.ProofF.Main.KeepOn.mono' does not depend on any axioms -/
#guard_msgs in #print axioms KeepOn.mono
/-- info: 'Rv64mc.ProofF.Main.Bd.mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms Bd.mono
/-- info: 'Rv64mc.ProofF.Main.Outer.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Outer.keep
/-- info: 'Rv64mc.ProofF.Main.PhaseHd.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PhaseHd.keep
/-- info: 'Rv64mc.ProofF.Main.PhaseHd.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PhaseHd.tail
/-- info: 'Rv64mc.ProofF.Main.subperm_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms subperm_erase
/-- info: 'Rv64mc.ProofF.Main.mem_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_leaf
/-- info: 'Rv64mc.ProofF.Main.leaf469' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leaf469
/-- info: 'Rv64mc.ProofF.Main.mem_sib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_sib
/-- info: 'Rv64mc.ProofF.Main.sib480' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sib480
/-- info: 'Rv64mc.ProofF.Main.Outer.regs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Outer.regs
/-- info: 'Rv64mc.ProofF.Main.PhaseHd.regs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PhaseHd.regs
/-- info: 'Rv64mc.ProofF.Main.Cut.Fz.regs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cut.Fz.regs
/-- info: 'Rv64mc.ProofF.Main.head467' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms head467
/-- info: 'Rv64mc.ProofF.Main.mem_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_outer
/-- info: 'Rv64mc.ProofF.Main.end492' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms end492
/-- info: 'Rv64mc.ProofF.Main.Outer.at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Outer.at
/-- info: 'Rv64mc.ProofF.Main.OuterAt.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms OuterAt.tail
/-- info: 'Rv64mc.ProofF.Main.OuterAt.regs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OuterAt.regs
/-- info: 'Rv64mc.ProofF.Main.head452' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms head452
/-- info: 'Rv64mc.ProofF.Main.ofNat_shl56' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ofNat_shl56
/-- info: 'Rv64mc.ProofF.Main.enter454' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms enter454
/-- info: 'Rv64mc.ProofF.Main.q467_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms q467_total
/-- info: 'Rv64mc.ProofF.Main.p452_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms p452_total
/-- info: 'Rv64mc.ProofF.Main.Cut.M5P.x452' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cut.M5P.x452
/-- info: 'Rv64mc.ProofF.Main.Cut.M5Q.q467' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cut.M5Q.q467
/-- info: 'Rv64mc.ProofF.Main.k452' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms k452
/-- info: 'Rv64mc.ProofF.Main.k467' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms k467

end Rv64mc.ProofF.Main
