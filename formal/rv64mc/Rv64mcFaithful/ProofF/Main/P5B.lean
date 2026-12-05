/-
  Rv64mcFaithful.ProofF.Main.P5B

  **P5's frees of the bytecode's blocks** (labels 524 to 576): for each block its members' positions (539 to 550,
  `body539`), its members' buffer (551 to 562, `head537`), the next block's header (526 to 536, `enter526`), then the
  bytecode's outer buffer and the verdict word plus one (563 to 576, `tail563`), to `M5V`. The loops run on `R537`
  and `B524`, `M5R` and `M5B` with the blocks they name a sub-multiset of the blocks in use: `ResAt` lets an empty
  block own a buffer, which `main` never frees (its capacity word is `0`), so `M5B` does not hold after such a block.

  ## Main results

  * `body539`, `head537`, `enter526`, `head524`, `tail563`: the steps
  * `r537_total`, `b524_total`, `x526_total`: the loops, to `K577`
  * `k524`, `k537`: `K524`, `K537` from `K577`
-/

import Rv64mcFaithful.ProofF.Main.P5Free
import Rv64mcFaithful.ProofF.Main.Model
import Rv64mcFaithful.ProofF.BytecodeNew.Front.Model
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.MainDecode
  LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.ProofF.Shared (allocA)
open Rv64mc.ProofF.Walk (walkFail)
open Rv64mc.ProofF.Main.Cut
open Rv64mc.ProofF.BytecodeNew (BlocksAt BlockAtH ResAt ResultAt MemberAtH)
open Rv64mc.GenF.Main (Link tmpl)

/-- **Label 539**: `M5R` before member `j` of block `k` (`s8` its positions header plus `0x10`), the members from `j`
on still to free. -/
structure X539 (V : Ent) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bc : List K) (pi : Digest)
    (pf : Proof) (b : Model.BytecodeRust) (o r : Hole) (k j : Nat) (mems later : List (List Hole)) : Prop where
  fb : Fb V.env V.words V.R0 V.m0 regs m bc pi pf b o
  idx : k < b.blocks.length ∧ regs .x22 = BitVec.ofNat 64 k ∧ later.length + k + 1 = b.blocks.length ∧
    regs .x23 = regs .x8 + BitVec.ofNat 64 (24 * k) ∧ regs .x18 = m.getMem (regs .x23 + 8#64)
  blocks : BlocksAt m (regs .x8 + BitVec.ofNat 64 (24 * (k + 1))) (b.blocks.drop (k + 1)) later
  block : ∃ ms, b.blocks[k]? = some ms ∧ m.getMem (regs .x23) = BitVec.ofNat 64 ms.length ∧
    regs .x18 = BitVec.ofNat 64 r.addr ∧ r.size = alignSize (32 * ms.length) ∧
    regs .x24 = regs .x18 + BitVec.ofNat 64 (32 * j + 0x10) ∧
    regs .x25 = regs .x18 + BitVec.ofNat 64 (32 * ms.length + 0x10) ∧ mems.length + j = ms.length ∧
    ∀ i (h : i < mems.length), ∃ cnt, m.getMem (regs .x18 + BitVec.ofNat 64 (32 * (j + i) + 8)) = cnt ∧
      (mems[i] = [] ∧ cnt = 0#64 ∨ ∃ p, mems[i] = [p] ∧
        m.getMem (regs .x18 + BitVec.ofNat 64 (32 * (j + i) + 0x10)) = BitVec.ofNat 64 p.addr ∧
        p.size = alignSize (2 * cnt.toNat) ∧ 0 < cnt.toNat)
  heap : ∃ τ, HeapPre V.env.alloc live [] τ m ∧ (o :: r :: mems.flatten ++ later.flatten).Subperm live

/-- **`M5R` with more blocks in use** (label 537): the blocks `M5R` names among those in use, as a sub-multiset. An
empty block whose result `ResAt` lets own a buffer is never freed (its capacity word is `0`), so from that block on
the blocks in use are more than `M5B`'s and `M5R`'s. -/
structure R537 (V : Ent) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bc : List K) (pi : Digest)
    (pf : Proof) (b : Model.BytecodeRust) (o r : Hole) (k j : Nat) (mems later : List (List Hole)) : Prop where
  fb : Fb V.env V.words V.R0 V.m0 regs m bc pi pf b o
  idx : k < b.blocks.length ∧ regs .x22 = BitVec.ofNat 64 k ∧ later.length + k + 1 = b.blocks.length ∧
    regs .x23 = regs .x8 + BitVec.ofNat 64 (24 * k) ∧ regs .x18 = m.getMem (regs .x23 + 8#64)
  blocks : BlocksAt m (regs .x8 + BitVec.ofNat 64 (24 * (k + 1))) (b.blocks.drop (k + 1)) later
  block : ∃ ms, b.blocks[k]? = some ms ∧ j < ms.length ∧ m.getMem (regs .x23) = BitVec.ofNat 64 ms.length ∧
    regs .x18 = BitVec.ofNat 64 r.addr ∧ r.size = alignSize (32 * ms.length) ∧
    regs .x24 = regs .x18 + BitVec.ofNat 64 (32 * j + 0x10) ∧
    regs .x25 = regs .x18 + BitVec.ofNat 64 (32 * ms.length + 0x10) ∧ mems.length + j + 1 = ms.length ∧
    ∀ i (h : i < mems.length), ∃ cnt, m.getMem (regs .x18 + BitVec.ofNat 64 (32 * (j + 1 + i) + 8)) = cnt ∧
      (mems[i] = [] ∧ cnt = 0#64 ∨ ∃ p, mems[i] = [p] ∧
        m.getMem (regs .x18 + BitVec.ofNat 64 (32 * (j + 1 + i) + 0x10)) = BitVec.ofNat 64 p.addr ∧
        p.size = alignSize (2 * cnt.toNat) ∧ 0 < cnt.toNat)
  heap : ∃ τ, HeapPre V.env.alloc live [] τ m ∧ (o :: r :: mems.flatten ++ later.flatten).Subperm live

/-- **`M5B` with more blocks in use** (label 524), as `R537`. -/
structure B524 (V : Ent) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bc : List K) (pi : Digest)
    (pf : Proof) (b : Model.BytecodeRust) (o : Hole) (k : Nat) (later : List (List Hole)) : Prop where
  fb : Fb V.env V.words V.R0 V.m0 regs m bc pi pf b o
  idx : k < b.blocks.length ∧ regs .x22 = BitVec.ofNat 64 k ∧ later.length + k + 1 = b.blocks.length
  blocks : BlocksAt m (regs .x8 + BitVec.ofNat 64 (24 * (k + 1))) (b.blocks.drop (k + 1)) later
  heap : ∃ τ, HeapPre V.env.alloc live [] τ m ∧ (o :: later.flatten).Subperm live

theorem Cut.M5R.r537 {V : Ent} {live : List Hole} {regs : Reg → Word} {m : MachineState} {bc : List K} {pi : Digest}
    {pf : Proof} {b : Model.BytecodeRust} {o r : Hole} {k j : Nat} {mems later : List (List Hole)}
    (h : M5R V.env V.words V.R0 V.m0 live regs m bc pi pf b o r k j mems later) :
    R537 V live regs m bc pi pf b o r k j mems later :=
  have ⟨τ, hH, hp, _⟩ := h.heap
  ⟨h.fb, h.idx, h.blocks, h.block, τ, hH, hp.symm.subperm⟩

theorem Cut.M5B.b524 {V : Ent} {live : List Hole} {regs : Reg → Word} {m : MachineState} {bc : List K} {pi : Digest}
    {pf : Proof} {b : Model.BytecodeRust} {o : Hole} {k : Nat} {later : List (List Hole)}
    (h : M5B V.env V.words V.R0 V.m0 live regs m bc pi pf b o k later) : B524 V live regs m bc pi pf b o k later :=
  have ⟨τ, hH, hp, _⟩ := h.heap
  ⟨h.fb, h.idx, h.blocks, τ, hH, hp.symm.subperm⟩

variable {V : Ent} {L : Link} {need : Nat}

private theorem toNat3 {a : Word} {x y z : Nat} (h : a.toNat + x + y + z < 2 ^ 64) :
    (a + BitVec.ofNat 64 x + BitVec.ofNat 64 y + BitVec.ofNat 64 z).toNat = a.toNat + x + y + z := by
  rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega),
    toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega),
    toNat_add_ofNat (by omega)]

/-- **`Fb` kept** by a run writing inside `MW` and nothing at or above `sp`, keeping the registers it reads. -/
theorem Ok.fb_keep (hO : Ok V L need) {r r' : Reg → Word} {M M' : MachineState} {bc : List K} {pi : Digest}
    {pf : Proof} {b : Model.BytecodeRust} {o : Hole} (h : Fb V.env V.words V.R0 V.m0 r M bc pi pf b o)
    (hf : FrameW (MW V) M M') (hc : M'.code = M.code)
    (hkS : ∀ a : Word, V.sp.toNat ≤ a.toNat → M'.getMem a = M.getMem a)
    (e2 : r' .x2 = r .x2) (e8 : r' .x8 = r .x8) (e9 : r' .x9 = r .x9) (e19 : r' .x19 = r .x19)
    (e20 : r' .x20 = r .x20) (e21 : r' .x21 = r .x21) : Fb V.env V.words V.R0 V.m0 r' M' bc pi pf b o := by
  obtain ⟨g58, g60, g68, g21, g8, gos⟩ := h.header
  have hs : ∀ o, o < 0x1a0 → M'.getMem (sl V.R0 o) = M.getMem (sl V.R0 o) := fun o ho =>
    hkS _ (by rw [hO.sl_toNat ho]; omega)
  refine ⟨hO.fr_keep h.fr hf hc e2 e20, h.dec, h.noFail, by rw [e19]; exact h.verdict, by rw [e9]; exact h.list,
    ⟨(hs _ (by decide)).trans g58, by rw [e8]; exact (hs _ (by decide)).trans g60, (hs _ (by decide)).trans g68,
      by rw [e21]; exact g21, by rw [e8]; exact g8, gos⟩⟩

set_option linter.unusedTactic false in
set_option rv_sym.heap true in
/-- **Labels 539 to 550**: member `j`'s positions freed (when it owns a block), to `M5R` at `j`. -/
theorem body539 (hO : Ok V L need) {lv : List Hole} {r : Reg → Word} {M : MachineState} {bc : List K}
    {pi : Digest} {pf : Proof} {b : Model.BytecodeRust} {o rb : Hole} {k j : Nat} {mm : List Hole}
    {mems later : List (List Hole)} (hX : X539 V lv r M bc pi pf b o rb k j (mm :: mems) later)
    (kR : ∀ lv' r' M', R537 V lv' r' M' bc pi pf b o rb k j mems later → At V 1074 r' M') :
    At V 1078 r M := by
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hw := hO.win
  unfold WinFacts at hw
  have hi := hO.img
  unfold ImgFacts at hi
  have hae := hO.fx.hae
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hfr := hX.fb.fr
  have h2 : r .x2 = V.sp := hfr.sp
  have hWs : WindowsH V.env V.top M := hO.fx.win.after hfr.code
  have hst := hfr.static
  obtain ⟨τ, ⟨h, hat, -, -⟩, hsub⟩ := hX.heap
  obtain ⟨ms, hms, hcap, h18, hrs, h24, h25, hlen, hmem⟩ := hX.block
  obtain ⟨cnt, hcnt, hcase⟩ := hmem 0 (by simp)
  have hx20 : r .x20 = allocA := by rw [hfr.alloc]; unfold allocW; rw [hae]; rfl
  have hx9 : r .x9 = 0xa0002010#64 := by rw [hX.fb.list]; unfold allocW; rw [hae]; rfl
  have hrl : rb ∈ lv := hsub.subset (by simp)
  have hol : o ∈ lv := hsub.subset (by simp)
  obtain ⟨hr1, hr2, hr3, hr4⟩ := Shared.alloc_block_bd hae hat hrl
  have hrsz := Shared.le_alignSize (32 * ms.length)
  have hjl : j < ms.length := by simp only [List.length_cons] at hlen; omega
  have hx18n : (r .x18).toNat = rb.addr := by rw [h18, BitVec.toNat_ofNat]; omega
  have hA16 : (r .x18 + BitVec.ofNat 64 (32 * j + 16)).toNat = rb.addr + 32 * j + 16 := by
    rw [toNat_add_ofNat (by omega), hx18n]; omega
  have hA8 : (r .x18 + BitVec.ofNat 64 (32 * j + 16) + 18446744073709551608#64).toNat = rb.addr + 32 * j + 8 := by
    rw [toNat_add_lit (k := 8) rfl (by omega), hA16]; omega
  have e8 : r .x18 + BitVec.ofNat 64 (32 * j + 16) + 18446744073709551608#64 =
      r .x18 + BitVec.ofNat 64 (32 * j + 8) := by
    apply BitVec.eq_of_toNat_eq; rw [hA8, toNat_add_ofNat (by omega), hx18n]; omega
  simp only [Nat.add_zero] at hcnt
  rcases hcase with ⟨hmm, hc0⟩ | ⟨p, hmm, hpa, hps, hpos⟩
  · simp only [List.getElem_cons_zero] at hmm
    subst hmm
    have hR := And.intro h2 (And.intro h24 (And.intro hx20 hx9))
    unfold At
    rv_introT hR
    rv_symTH hp stop [1074] with [hL]
    all_goals first
      | (rw [inWindow_iff, hA8]; omega)
      | (rw [hA8]; omega)
      | (rw [e8, hcnt] at hc; exact absurd hc0 hc)
      | skip
    refine kR lv _ M ⟨⟨hO.fr_keep hfr (FrameW.refl _ M) rfl (by rw [Tactic.rf_get_x2]; exact h2.symm)
      (by rw [Tactic.rf_get_x20]; exact hx20.symm), hX.fb.dec, hX.fb.noFail,
      by rw [Tactic.rf_get_x19]; exact hX.fb.verdict, by rw [Tactic.rf_get_x9]; exact hx9.symm.trans hX.fb.list,
      by simp only [Tactic.rf_get_x8, Tactic.rf_get_x21]; exact hX.fb.header⟩,
      by simp only [Tactic.rf_get_x8, Tactic.rf_get_x18, Tactic.rf_get_x22, Tactic.rf_get_x23]; exact hX.idx,
      by simp only [Tactic.rf_get_x8]; exact hX.blocks, ⟨ms, hms, by simp at hlen; omega, ?_⟩,
      ⟨h.list.hi, ⟨h, hat, by simp, le_refl _⟩, by simpa using hsub⟩⟩
    simp only [Tactic.rf_get_x18, Tactic.rf_get_x23, Tactic.rf_get_x24, Tactic.rf_get_x25]
    refine ⟨hcap, h18, hrs, trivial, h25, by simp only [List.length_cons] at hlen; omega, fun i hi => ?_⟩
    obtain ⟨c, hc, hcs⟩ := hmem (i + 1) (by simp; omega)
    rw [show j + (i + 1) = j + 1 + i by omega] at hc hcs
    simp only [List.getElem_cons_succ] at hcs
    exact ⟨c, hc, hcs⟩
  simp only [Nat.add_zero] at hpa
  simp only [List.getElem_cons_zero] at hmm
  subst hmm
  have hpl : p ∈ lv := hsub.subset (by simp)
  obtain ⟨hp1, hp2, hp3, hp4⟩ := Shared.alloc_block_bd hae hat hpl
  have hc2 : 2 * cnt.toNat ≤ p.size := hps ▸ Shared.le_alignSize _
  have hp11 : (M.getMem (r .x18 + BitVec.ofNat 64 (32 * j + 16))).toNat = p.addr := by
    rw [hpa, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hp13 : alignSize (M.getMem (r .x18 + BitVec.ofNat 64 (32 * j + 16) + 18446744073709551608#64) <<< 1).toNat =
      p.size := by
    rw [e8, hcnt, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
      show cnt.toNat * 2 ^ 1 = 2 * cnt.toNat by omega, hps]
  have hR := And.intro h2 (And.intro h24 (And.intro hx20 hx9))
  unfold At
  rv_introT hR
  rv_symTH hp stop [1074] with [hL] using [free_contractA hae hD h lv p 2#64 ⟨4, rfl⟩]
  all_goals first
    | (rw [inWindow_iff, hA8]; omega)
    | (rw [hA8]; omega)
    | (rw [inWindow_iff, hA16]; omega)
    | (rw [hA16]; omega)
    | skip
  · rw [e8, hcnt] at hc
    subst hc
    simp at hpos
  · refine freePreA_intro hat hpl ?_ ?_ ?_ ?_ <;> rw [Tactic.rf_set_x1]
    · rw [Tactic.rf_get_x10]
    · rw [Tactic.rf_get_x11]; exact hp11
    · rw [Tactic.rf_get_x12]
    · rw [Tactic.rf_get_x13]; exact hp13
  obtain ⟨⟨h', hA'⟩, hchg, hF', hS', hc'⟩ := hO.free (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15)
    (hc1 := hret1_17) (by rw [Tactic.rf_set_x1, Tactic.rf_get_x2]) hat hpl
    (by rw [Tactic.rf_set_x1, Tactic.rf_get_x10]) (by rw [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact hp11)
    (by rw [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact hp13)
  have hk := hO.kept hchg
  generalize MachineState.setMem m1 allocA (MachineState.getMem m1 allocA - r1 .x11) = M' at hk hA' hF' hS' hc' ⊢
  -- the live set without `p`
  have hpm : (o :: rb :: ([p] :: mems).flatten ++ later.flatten).Perm
      (p :: (o :: rb :: mems.flatten ++ later.flatten)) := by
    simpa using List.perm_middle (a := p) (l₁ := [o, rb]) (l₂ := mems.flatten ++ later.flatten)
  have hP : (p :: (o :: rb :: mems.flatten ++ later.flatten)).Subperm lv := hpm.symm.subperm.trans hsub
  have hE : (o :: rb :: mems.flatten ++ later.flatten).Subperm (lv.erase p) := by
    simpa using hP.erase p
  have hkB : ∀ c ∈ o :: rb :: mems.flatten ++ later.flatten, ∀ a : Word, c.Mem a.toNat →
      M'.getMem a = M.getMem a := fun c hc a ha => hk a (.inr ⟨c, hE.subset hc, ha, by
      have := Shared.alloc_block_bd hae hat (hP.subset (List.mem_cons_of_mem _ hc))
      unfold Hole.stop; omega⟩)
  have hkS : ∀ a : Word, V.sp.toNat ≤ a.toNat → M'.getMem a = M.getMem a := fun a ha => hk a (.inl ha)
  obtain ⟨g58, g60, g68, g21, g8, gos⟩ := hX.fb.header
  obtain ⟨ik, i22, ilat, i23, i18⟩ := hX.idx
  obtain ⟨ho1, ho2, ho3, ho4⟩ := Shared.alloc_block_bd hae hat hol
  have hosz := Shared.le_alignSize (24 * b.blocks.length)
  have hx8n : (r .x8).toNat = o.addr := by rw [g8, BitVec.toNat_ofNat]; omega
  have hx23n : (r .x23).toNat = o.addr + 24 * k := by rw [i23, toNat_add_ofNat (by omega), hx8n]
  have hoM : o ∈ o :: rb :: mems.flatten ++ later.flatten := by simp
  have hrM : rb ∈ o :: rb :: mems.flatten ++ later.flatten := by simp
  have hlen' : mems.length + j + 1 = ms.length := by simp only [List.length_cons] at hlen; omega
  refine kR (lv.erase p) _ M' ⟨⟨hO.fr_keep hfr hF' hc' (by rw [Tactic.rf_get_x2]; exact h2.symm)
    (by rw [Tactic.rf_get_x20]; exact hx20.symm), hX.fb.dec, hX.fb.noFail,
    by rw [Tactic.rf_get_x19]; exact hX.fb.verdict, by rw [Tactic.rf_get_x9]; exact hx9.symm.trans hX.fb.list,
    ⟨(hkS _ (by rw [hO.sl_toNat (by decide)]; omega)).trans g58,
      by rw [Tactic.rf_get_x8]; exact (hkS _ (by rw [hO.sl_toNat (by decide)]; omega)).trans g60,
      (hkS _ (by rw [hO.sl_toNat (by decide)]; omega)).trans g68, by rw [Tactic.rf_get_x21]; exact g21,
      by rw [Tactic.rf_get_x8]; exact g8, gos⟩⟩,
    ⟨ik, by rw [Tactic.rf_get_x22]; exact i22, ilat, by rw [Tactic.rf_get_x23, Tactic.rf_get_x8]; exact i23,
      by rw [Tactic.rf_get_x18, Tactic.rf_get_x23]; exact i18.trans (hkB o hoM _
        ⟨by rw [toNat_add_ofNat (by omega), hx23n]; omega,
          by unfold Hole.stop; rw [toNat_add_ofNat (by omega), hx23n]; omega⟩).symm⟩,
    ?_, ?_, ⟨h'.list.hi, ⟨h', hA', by simp, le_refl _⟩, hE⟩⟩
  · rw [Tactic.rf_get_x8]
    refine BytecodeNew.Front.BlocksAt.keep hX.blocks (fun c hc => ?_) (fun j' hj' c hc => ?_) fun y ⟨c, hc, hm⟩ =>
      hkB c (List.mem_append_right _ hc) y hm
    · have := Shared.alloc_block_bd hae hat (b := c) (hsub.subset (List.mem_append_right _ hc))
      exact ⟨this.2.2.2, by omega⟩
    · simp only [List.length_drop] at hj'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      exact hkB o hoM _ ⟨by rw [toNat3 (by omega), hx8n]; omega,
        by unfold Hole.stop; rw [toNat3 (by omega), hx8n]; omega⟩
  · refine ⟨ms, hms, by omega, ?_, by rw [Tactic.rf_get_x18]; exact h18, hrs,
      by rw [Tactic.rf_get_x24, Tactic.rf_get_x18], by rw [Tactic.rf_get_x25, Tactic.rf_get_x18]; exact h25, hlen',
      fun i hi => ?_⟩
    · rw [Tactic.rf_get_x23]
      exact (hkB o hoM _ ⟨by rw [hx23n]; omega, by unfold Hole.stop; rw [hx23n]; omega⟩).trans hcap
    · obtain ⟨c, hc, hcs⟩ := hmem (i + 1) (by simp; omega)
      rw [Tactic.rf_get_x18]
      rw [show j + (i + 1) = j + 1 + i by omega] at hc hcs
      simp only [List.getElem_cons_succ] at hcs
      have hin : ∀ e, e < 32 → (rb.Mem (r .x18 + BitVec.ofNat 64 (32 * (j + 1 + i) + e)).toNat) := fun e he =>
        ⟨by rw [toNat_add_ofNat (by omega), hx18n]; omega,
          by unfold Hole.stop; rw [toNat_add_ofNat (by omega), hx18n]; omega⟩
      refine ⟨c, (hkB rb hrM _ (hin 8 (by omega))).trans hc, ?_⟩
      rcases hcs with h0 | ⟨q, hq, hqa, hqs, hqp⟩
      · exact .inl h0
      · exact .inr ⟨q, hq, (hkB rb hrM _ (hin 16 (by omega))).trans hqa, hqs, hqp⟩
set_option linter.unusedTactic false in
set_option rv_sym.heap true in
/-- **Labels 537, 538, then 539 or 551 to 562**: the next member, or (every member freed) the members' buffer freed,
to `M5B` at `k`. -/
theorem head537 (hO : Ok V L need) {lv : List Hole} {r : Reg → Word} {M : MachineState} {bc : List K}
    {pi : Digest} {pf : Proof} {b : Model.BytecodeRust} {o rb : Hole} {k j : Nat}
    {mems later : List (List Hole)} (hX : R537 V lv r M bc pi pf b o rb k j mems later)
    (kB : ∀ lv' r' M', B524 V lv' r' M' bc pi pf b o k later → At V 1048 r' M')
    (kR : ∀ mm rest, mems = mm :: rest →
      ∀ lv' r' M', R537 V lv' r' M' bc pi pf b o rb k (j + 1) rest later → At V 1074 r' M') :
    At V 1074 r M := by
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hw := hO.win
  unfold WinFacts at hw
  have hi := hO.img
  unfold ImgFacts at hi
  have hae := hO.fx.hae
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hfr := hX.fb.fr
  have h2 : r .x2 = V.sp := hfr.sp
  have hWs : WindowsH V.env V.top M := hO.fx.win.after hfr.code
  have hst := hfr.static
  obtain ⟨τ, ⟨h, hat, -, -⟩, hsub⟩ := hX.heap
  obtain ⟨ms, hms, hjl, hcap, h18, hrs, h24, h25, hlen, hmem⟩ := hX.block
  have hx20 : r .x20 = allocA := by rw [hfr.alloc]; unfold allocW; rw [hae]; rfl
  have hx9 : r .x9 = 0xa0002010#64 := by rw [hX.fb.list]; unfold allocW; rw [hae]; rfl
  have hrl : rb ∈ lv := hsub.subset (by simp)
  have hol : o ∈ lv := hsub.subset (by simp)
  obtain ⟨hr1, hr2, hr3, hr4⟩ := Shared.alloc_block_bd hae hat hrl
  have hrsz := Shared.le_alignSize (32 * ms.length)
  have hx18n : (r .x18).toNat = rb.addr := by rw [h18, BitVec.toNat_ofNat]; omega
  have hA24 : (r .x18 + BitVec.ofNat 64 (32 * j + 16) + 32#64).toNat = rb.addr + 32 * j + 48 := by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega), hx18n]; omega
  have hA25 : (r .x18 + BitVec.ofNat 64 (32 * ms.length + 16)).toNat = rb.addr + 32 * ms.length + 16 := by
    rw [toNat_add_ofNat (by omega), hx18n]; omega
  obtain ⟨ik, i22, ilat, i23, i18⟩ := hX.idx
  obtain ⟨ho1, ho2, ho3, ho4⟩ := Shared.alloc_block_bd hae hat hol
  have hosz := Shared.le_alignSize (24 * b.blocks.length)
  obtain ⟨g58, g60, g68, g21, g8, gos⟩ := hX.fb.header
  have hx8n : (r .x8).toNat = o.addr := by rw [g8, BitVec.toNat_ofNat]; omega
  have hx23n : (r .x23).toNat = o.addr + 24 * k := by rw [i23, toNat_add_ofNat (by omega), hx8n]
  have hlen0 : 0 < ms.length := by omega
  have hcapN : (M.getMem (r .x23)).toNat = ms.length := by rw [hcap, BitVec.toNat_ofNat]; omega
  have hceq : (r .x18 + BitVec.ofNat 64 (32 * j + 16) + 32#64 = r .x18 + BitVec.ofNat 64 (32 * ms.length + 16)) ↔
      mems = [] := by
    constructor
    · intro he
      have := congrArg BitVec.toNat he
      rw [hA24, hA25] at this
      exact List.length_eq_zero_iff.1 (by omega)
    · intro he
      subst he
      apply BitVec.eq_of_toNat_eq
      rw [hA24, hA25]; simp only [List.length_nil] at hlen; omega
  have hp13 : alignSize (M.getMem (r .x23) <<< 5).toNat = rb.size := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hcapN, Nat.mod_eq_of_lt (by omega),
      show ms.length * 2 ^ 5 = 32 * ms.length by omega, hrs]
  have hR := And.intro h2 (And.intro h24 (And.intro h25 (And.intro hx20 hx9)))
  unfold At
  rv_introT hR
  rv_symTH hp stop [1048, 1078] with [hL] using [free_contractA hae hD h lv rb 8#64 ⟨1, rfl⟩]
  all_goals first
    | (rw [inWindow_iff, hx23n]; omega)
    | (rw [hx23n]; omega)
    | skip
  · have := congrArg BitVec.toNat hc
    rw [hcapN, BitVec.toNat_ofNat] at this
    omega
  · refine freePreA_intro hat hrl ?_ ?_ ?_ ?_ <;> rw [Tactic.rf_set_x1]
    · rw [Tactic.rf_get_x10]
    · rw [Tactic.rf_get_x11]; exact hx18n
    · rw [Tactic.rf_get_x12]
    · rw [Tactic.rf_get_x13]; exact hp13
  · have hm0 := hceq.1 hc_1
    subst hm0
    simp only [List.flatten_nil] at hsub
    obtain ⟨⟨h', hA'⟩, hchg, hF', hS', hc'⟩ := hO.free (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15)
      (hc1 := hret1_17) (by rw [Tactic.rf_set_x1, Tactic.rf_get_x2]) hat hrl
      (by rw [Tactic.rf_set_x1, Tactic.rf_get_x10]) (by rw [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact hx18n)
      (by rw [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact hp13)
    have hk := hO.kept hchg
    generalize MachineState.setMem m1 allocA (MachineState.getMem m1 allocA - r1 .x11) = M' at hk hA' hF' hS' hc' ⊢
    have hP : (rb :: o :: later.flatten).Subperm lv := (List.Perm.swap o rb _).subperm.trans hsub
    have hE : (o :: later.flatten).Subperm (lv.erase rb) := by simpa using hP.erase rb
    have hkB : ∀ c ∈ o :: later.flatten, ∀ a : Word, c.Mem a.toNat → M'.getMem a = M.getMem a :=
      fun c hc a ha => hk a (.inr ⟨c, hE.subset hc, ha, by
        have := Shared.alloc_block_bd hae hat (hP.subset (List.mem_cons_of_mem _ hc))
        unfold Hole.stop; omega⟩)
    have hkS : ∀ a : Word, V.sp.toNat ≤ a.toNat → M'.getMem a = M.getMem a := fun a ha => hk a (.inl ha)
    refine kB (lv.erase rb) _ M' ⟨hO.fb_keep hX.fb hF' hc' hkS (by rw [Tactic.rf_get_x2]; exact h2.symm)
      (by rw [Tactic.rf_get_x8]) (by rw [Tactic.rf_get_x9]; exact hx9.symm) (by rw [Tactic.rf_get_x19])
      (by rw [Tactic.rf_get_x20]; exact hx20.symm) (by rw [Tactic.rf_get_x21]),
      ⟨ik, by rw [Tactic.rf_get_x22]; exact i22, ilat⟩, ?_,
      ⟨h'.list.hi, ⟨h', hA', by simp, le_refl _⟩, hE⟩⟩
    rw [Tactic.rf_get_x8]
    refine BytecodeNew.Front.BlocksAt.keep hX.blocks (fun c hc => ?_) (fun j' hj' c hc => ?_) fun y ⟨c, hc, hm⟩ =>
      hkB c (List.mem_cons_of_mem _ hc) y hm
    · have := Shared.alloc_block_bd hae hat (b := c) (hsub.subset (by simp [hc]))
      exact ⟨this.2.2.2, by omega⟩
    · simp only [List.length_drop] at hj'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      exact hkB o (by simp) _ ⟨by rw [toNat3 (by omega), hx8n]; omega,
        by unfold Hole.stop; rw [toNat3 (by omega), hx8n]; omega⟩
  · cases mems with
    | nil => exact absurd (hceq.2 rfl) hc
    | cons mm rest =>
      refine body539 hO ⟨hO.fb_keep hX.fb (FrameW.refl _ M) rfl (fun _ _ => rfl)
        (by rw [Tactic.rf_get_x2]; exact h2.symm) (by rw [Tactic.rf_get_x8]) (by rw [Tactic.rf_get_x9]; exact hx9.symm)
        (by rw [Tactic.rf_get_x19]) (by rw [Tactic.rf_get_x20]; exact hx20.symm) (by rw [Tactic.rf_get_x21]),
        by simp only [Tactic.rf_get_x8, Tactic.rf_get_x18, Tactic.rf_get_x22, Tactic.rf_get_x23]; exact hX.idx,
        by simp only [Tactic.rf_get_x8]; exact hX.blocks, ⟨ms, hms, by rw [Tactic.rf_get_x23]; exact hcap,
          by rw [Tactic.rf_get_x18]; exact h18, hrs, ?_, by rw [Tactic.rf_get_x25, Tactic.rf_get_x18],
          by simp only [List.length_cons] at hlen ⊢; omega, fun i hi => by rw [Tactic.rf_get_x18]; exact hmem i hi⟩,
        hX.heap⟩ (kR mm rest rfl)
      rw [Tactic.rf_get_x24, Tactic.rf_get_x18]
      apply BitVec.eq_of_toNat_eq
      rw [hA24, toNat_add_ofNat (by omega), hx18n]; omega

/-- **`Fb` without `s1`**: label 563 is reached from 448 with `s1` never set when there is no phase and no block. -/
structure Fv (V : Ent) (regs : Reg → Word) (m : MachineState) (bc : List K) (pi : Digest) (pf : Proof)
    (b : Model.BytecodeRust) (o : Hole) : Prop where
  fr : Fr V.env V.words V.R0 V.m0 regs m
  dec : decodeInput V.words = some (bc, pi, pf) ∧ newOf bc = some b
  noFail : ¬ walkFail b (Model.digestBits pi) pf
  verdict : Verdict b pi pf (regs .x19)
  header : m.getMem (sl V.R0 0x58) = BitVec.ofNat 64 b.blocks.length ∧ m.getMem (sl V.R0 0x60) = regs .x8 ∧
    m.getMem (sl V.R0 0x68) = BitVec.ofNat 64 b.blocks.length ∧ regs .x21 = BitVec.ofNat 64 b.blocks.length ∧
    regs .x8 = BitVec.ofNat 64 o.addr ∧ o.size = alignSize (24 * b.blocks.length)

/-- `Fb` forgetting `s1`. -/
theorem Cut.Fb.fv {r : Reg → Word} {M : MachineState} {bc : List K} {pi : Digest} {pf : Proof}
    {b : Model.BytecodeRust} {o : Hole} (h : Fb V.env V.words V.R0 V.m0 r M bc pi pf b o) : Fv V r M bc pi pf b o :=
  ⟨h.fr, h.dec, h.noFail, h.verdict, h.header⟩

/-- `Fv` with `s1` the allocator's list is `Fb`. -/
theorem Fv.fb {r : Reg → Word} {M : MachineState} {bc : List K} {pi : Digest} {pf : Proof}
    {b : Model.BytecodeRust} {o : Hole} (h : Fv V r M bc pi pf b o) (hl : r .x9 = allocW V.env + 8#64) :
    Fb V.env V.words V.R0 V.m0 r M bc pi pf b o :=
  ⟨h.fr, h.dec, h.noFail, h.verdict, hl, h.header⟩

/-- **Label 563**: every block freed, the bytecode's outer buffer `o` the only block left in use. -/
structure X563 (V : Ent) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bc : List K) (pi : Digest)
    (pf : Proof) (b : Model.BytecodeRust) (o : Hole) : Prop where
  fb : Fv V regs m bc pi pf b o
  heap : ∃ τ, HeapPre V.env.alloc live [] τ m ∧ o ∈ live

/-- `24 c` as the code computes it, `(c << 4) + (c << 3)`. -/
theorem ofNat_shl24 (c : Nat) :
    BitVec.ofNat 64 c <<< 4 + BitVec.ofNat 64 c <<< 3 = BitVec.ofNat 64 (24 * c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- The verdict word plus one is `0` exactly at the `Err` niche. -/
theorem succ_eq_zero (x : Word) : (x + 1#64 = 0#64) ↔ x = errW := by
  constructor
  · intro h
    rw [← BitVec.add_sub_cancel x 1#64, h]; rfl
  · rintro rfl; rfl

set_option linter.unusedTactic false in
set_option rv_sym.heap true in
/-- **Labels 563 to 576**: the verdict word plus one, the outer buffer freed when it is not empty, to `M5V`. -/
theorem tail563 (hO : Ok V L need) {lv : List Hole} {r : Reg → Word} {M : MachineState} {bc : List K}
    {pi : Digest} {pf : Proof} {b : Model.BytecodeRust} {o : Hole} (hX : X563 V lv r M bc pi pf b o)
    (kV : K577 V) : At V 1126 r M := by
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hw := hO.win
  unfold WinFacts at hw
  have hi := hO.img
  unfold ImgFacts at hi
  have hae := hO.fx.hae
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hfr := hX.fb.fr
  have h2 : r .x2 = V.sp := hfr.sp
  have hWs : WindowsH V.env V.top M := hO.fx.win.after hfr.code
  have hst := hfr.static
  obtain ⟨τ, ⟨h, hat, -, -⟩, hol⟩ := hX.heap
  obtain ⟨g58, g60, g68, g21, g8, gos⟩ := hX.fb.header
  have hvk : ∀ r' : Reg → Word, r' .x19 = r .x19 + 1#64 →
      (Model.verifyExecutionRust b (Model.digestBits pi) pf = none ↔ r' .x19 = 0#64) := fun r' e => by
    rw [e, succ_eq_zero]; exact hX.fb.verdict
  have hx20 : r .x20 = allocA := by rw [hfr.alloc]; unfold allocW; rw [hae]; rfl
  obtain ⟨ho1, ho2, ho3, ho4⟩ := Shared.alloc_block_bd hae hat hol
  have hosz := Shared.le_alignSize (24 * b.blocks.length)
  have hx8n : (r .x8).toNat = o.addr := by rw [g8, BitVec.toNat_ofNat]; omega
  have hl : 24 * b.blocks.length < 2 ^ 32 := by omega
  have h13 : alignSize (M.getMem (V.sp + 88#64) <<< 4 + M.getMem (V.sp + 88#64) <<< 3).toNat = o.size := by
    rw [show V.sp + 88#64 = sl V.R0 88 from rfl, g58, ofNat_shl24, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), gos]
  have hR := And.intro h2 hx20
  unfold At
  rv_introT hR
  rv_symTH hp stop [1154] with [hL] using [free_contractA hae hD h lv o 8#64 ⟨1, rfl⟩]
  all_goals first
    | (rw [inWindow_iff, show allocA.toNat = 2684362760 from rfl]; omega)
    | (rw [show allocA.toNat = 2684362760 from rfl])
    | (with_reducible show RiscvZkvm.Rv64.noCodeAt _ _ _ = true
       refine WindowsH.noCodeAt_of_code hWs hret1_17 ?_ (by decide)
       rw [inWindow_iff, show allocA.toNat = 2684362760 from rfl]; omega)
    | skip
  · exact kV bc pi pf b lv _ M ⟨hO.fr_keep hfr (FrameW.refl _ M) rfl (by rw [Tactic.rf_get_x2]; exact h2.symm)
      (by rw [Tactic.rf_get_x20]; exact hx20.symm), hX.fb.dec, hX.fb.noFail, hvk _ (Tactic.rf_get_x19 ..),
      ⟨h.list.hi, ⟨h, hat, by simp, le_refl _⟩⟩⟩
  · refine freePreA_intro hat hol ?_ ?_ ?_ ?_ <;> rw [Tactic.rf_set_x1]
    · rw [Tactic.rf_get_x10]; rfl
    · rw [Tactic.rf_get_x11]; exact hx8n
    · rw [Tactic.rf_get_x12]
    · rw [Tactic.rf_get_x13]; exact h13
  obtain ⟨⟨h', hA'⟩, -, hF', hS', hc'⟩ := hO.free (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15)
    (hc1 := hret1_17) (by rw [Tactic.rf_set_x1, Tactic.rf_get_x2]) hat hol
    (by rw [Tactic.rf_set_x1, Tactic.rf_get_x10]; rfl) (by rw [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact hx8n)
    (by rw [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
  exact kV bc pi pf b (lv.erase o) _ _ ⟨hO.fr_keep hfr hF' hc' (by rw [Tactic.rf_get_x2]; exact h2.symm)
    (by rw [Tactic.rf_get_x20]; exact hx20.symm), hX.fb.dec, hX.fb.noFail, hvk _ (Tactic.rf_get_x19 ..),
    ⟨h'.list.hi, ⟨h', hA', by simp, le_refl _⟩⟩⟩

/-- Two offsets added as one. -/
theorem add_ofNat_add_ofNat (a : Word) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

private theorem flatten_singletons (l : List Hole) : (l.map fun p => [p]).flatten = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- **The first header and the rest**: `BlocksAt` at `bp` of a first block, its header at `bp`, the rest from
`bp + 24`. -/
theorem blocksAt_cons {M : MachineState} {bp : Word} {ms : List (Word × List (BitVec 16))}
    {rest : List (List (Word × List (BitVec 16)))} {blk : List Hole} {later : List (List Hole)}
    (h : BlocksAt M bp (ms :: rest) (blk :: later)) : BlockAtH M bp ms blk ∧ BlocksAt M (bp + 24#64) rest later := by
  obtain ⟨hl, hB⟩ := h
  have h0 := hB 0 (by simp) (by simp)
  rw [List.getElem_cons_zero, List.getElem_cons_zero, Nat.mul_zero, show bp + BitVec.ofNat 64 0 = bp from
    BitVec.add_zero bp] at h0
  refine ⟨h0, by simpa using hl, fun i hi hi' => ?_⟩
  have := hB (i + 1) (by simp; omega) (by simp; omega)
  simp only [List.getElem_cons_succ] at this
  rwa [show bp + BitVec.ofNat 64 (24 * (i + 1)) = bp + 24#64 + BitVec.ofNat 64 (24 * i) by
    rw [add_ofNat_add_ofNat]; congr 2; omega] at this

/-- **Label 526**: blocks before `k` freed, block `k` next (`s6 = k`); the outer buffer and the blocks from `k` on
live. -/
structure X526 (V : Ent) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bc : List K) (pi : Digest)
    (pf : Proof) (b : Model.BytecodeRust) (o : Hole) (k : Nat) (later : List (List Hole)) : Prop where
  fb : Fb V.env V.words V.R0 V.m0 regs m bc pi pf b o
  idx : k < b.blocks.length ∧ regs .x22 = BitVec.ofNat 64 k ∧ later.length + k = b.blocks.length
  blocks : BlocksAt m (regs .x8 + BitVec.ofNat 64 (24 * k)) (b.blocks.drop k) later
  heap : ∃ τ, HeapPre V.env.alloc live [] τ m ∧ (o :: later.flatten).Subperm live

set_option linter.unusedTactic false in
set_option rv_sym.heap true in
/-- **Labels 526 to 536, then 551 and 552 for an empty block**: block `k`'s header read, to its first member (`X539`
at `0`) or, with no member, straight to `M5B` at `k`. -/
theorem enter526 (hO : Ok V L need) {lv : List Hole} {r : Reg → Word} {M : MachineState} {bc : List K}
    {pi : Digest} {pf : Proof} {b : Model.BytecodeRust} {o : Hole} {k : Nat} {blk : List Hole}
    {later : List (List Hole)} (hX : X526 V lv r M bc pi pf b o k (blk :: later))
    (kB : ∀ lv' r' M', B524 V lv' r' M' bc pi pf b o k later → At V 1048 r' M')
    (kR : ∀ rb mm mems, ∀ lv' r' M', X539 V lv' r' M' bc pi pf b o rb k 0 (mm :: mems) later → At V 1078 r' M') :
    At V 1052 r M := by
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hw := hO.win
  unfold WinFacts at hw
  have hi := hO.img
  unfold ImgFacts at hi
  have hae := hO.fx.hae
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hfr := hX.fb.fr
  have h2 : r .x2 = V.sp := hfr.sp
  have hWs : WindowsH V.env V.top M := hO.fx.win.after hfr.code
  have hst := hfr.static
  obtain ⟨τ, hH, hsub⟩ := hX.heap
  obtain ⟨h, hat, -, -⟩ := id hH
  obtain ⟨g58, g60, g68, g21, g8, gos⟩ := hX.fb.header
  obtain ⟨ik, i22, ilat⟩ := hX.idx
  have hblocks := hX.blocks
  rw [List.drop_eq_getElem_cons ik] at hblocks
  obtain ⟨⟨e0, e16, hres⟩, hBt⟩ := blocksAt_cons hblocks
  have hA24k : r .x8 + BitVec.ofNat 64 (24 * (k + 1)) = r .x8 + BitVec.ofNat 64 (24 * k) + 24#64 := by
    rw [add_ofNat_add_ofNat]; congr 2
  have hx20 : r .x20 = allocA := by rw [hfr.alloc]; unfold allocW; rw [hae]; rfl
  have hx9 : r .x9 = 0xa0002010#64 := by rw [hX.fb.list]; unfold allocW; rw [hae]; rfl
  have hol : o ∈ lv := hsub.subset (by simp)
  obtain ⟨ho1, ho2, ho3, ho4⟩ := Shared.alloc_block_bd hae hat hol
  have hosz := Shared.le_alignSize (24 * b.blocks.length)
  have hx8n : (r .x8).toNat = o.addr := by rw [g8, BitVec.toNat_ofNat]; omega
  have hAe : r .x8 + (BitVec.ofNat 64 k <<< 4 + BitVec.ofNat 64 k <<< 3) = r .x8 + BitVec.ofNat 64 (24 * k) := by
    rw [ofNat_shl24]
  have hAn : (r .x8 + BitVec.ofNat 64 (24 * k)).toNat = o.addr + 24 * k := by rw [toNat_add_ofNat (by omega), hx8n]
  have hfb : ∀ r' : Reg → Word, r' .x2 = V.sp → r' .x8 = r .x8 → r' .x9 = 0xa0002010#64 → r' .x19 = r .x19 →
      r' .x20 = allocA → r' .x21 = r .x21 → Fb V.env V.words V.R0 V.m0 r' M bc pi pf b o :=
    fun r' e2 e8 e9 e19 e20 e21 => hO.fb_keep hX.fb (FrameW.refl _ M) rfl (fun _ _ => rfl) (e2.trans h2.symm) e8
      (e9.trans hx9.symm) e19 (e20.trans hx20.symm) e21
  have hR := And.intro h2 (And.intro hx20 (And.intro hx9 i22))
  unfold At
  rv_introT hR
  rv_symTH hp stop [1048, 1078] with [hL] using [free_contractA hae hD h lv o 8#64 ⟨1, rfl⟩]
  all_goals first
    | (rw [inWindow_iff, hAe, toNat_add_ofNat (by omega), hAn]; omega)
    | (rw [hAe, toNat_add_ofNat (by omega), hAn]; omega)
    | (rw [inWindow_iff, hAe, hAn]; omega)
    | (rw [hAe, hAn]; omega)
    | skip
  · refine kB lv _ M ⟨hfb _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..)
      (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..),
      ⟨ik, Tactic.rf_get_x22 .., by simp only [List.length_cons] at ilat; omega⟩,
      by rw [Tactic.rf_get_x8, hA24k]; exact hBt, τ, hH, ?_⟩
    exact (List.Sublist.cons_cons o (List.sublist_append_right blk _)).subperm.trans hsub
  · rw [hAe] at hc hc_1; exact absurd (e0.trans (e16.symm.trans hc_1)) hc
  · rw [hAe] at hc hc_1; exact absurd (e0.trans (e16.symm.trans hc_1)) hc
  rw [hAe] at hc
  have hne : b.blocks[k] ≠ [] := fun h0 => hc (by rw [e16, h0]; rfl)
  rcases hres with ⟨h0, -, -⟩ | ⟨rb, pbs, hblk, hq, hrs, hl, hq64, hmem⟩
  · exact absurd h0 hne
  subst hblk
  obtain ⟨p0, pbs, rfl⟩ : ∃ p0 pbs', pbs = p0 :: pbs' := by
    cases pbs with
    | nil => exact absurd (List.length_eq_zero_iff.1 (by simpa using hl.symm)) hne
    | cons p0 pbs' => exact ⟨p0, pbs', rfl⟩
  have hrl : rb ∈ lv := hsub.subset (by simp)
  obtain ⟨hr1, hr2, hr3, hr4⟩ := Shared.alloc_block_bd hae hat hrl
  have hrsz := Shared.le_alignSize (32 * b.blocks[k].length)
  have hqe : M.getMem (r .x8 + BitVec.ofNat 64 (24 * k) + 8#64) = BitVec.ofNat 64 rb.addr := by
    apply BitVec.eq_of_toNat_eq; rw [hq, BitVec.toNat_ofNat]; omega
  refine kR rb [p0] (pbs.map fun p => [p]) lv _ M ⟨hfb _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..)
    (Tactic.rf_get_x9 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..),
    ⟨ik, Tactic.rf_get_x22 .., by simp only [List.length_cons] at ilat; omega,
      by rw [Tactic.rf_get_x23, Tactic.rf_get_x8, hAe], by rw [Tactic.rf_get_x18, Tactic.rf_get_x23]⟩,
    by rw [Tactic.rf_get_x8, hA24k]; exact hBt,
    ⟨b.blocks[k], List.getElem?_eq_getElem ik, by rw [Tactic.rf_get_x23, hAe]; exact e0,
      by rw [Tactic.rf_get_x18, hAe]; exact hqe, hrs, by rw [Tactic.rf_get_x24, Tactic.rf_get_x18], ?_,
      by simpa using hl, fun i hi => ?_⟩, τ, hH, ?_⟩
  · rw [Tactic.rf_get_x25, Tactic.rf_get_x18, hAe, e16, hqe]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  · have hi' : i < (p0 :: pbs).length := by simpa using hi
    have hil : i < b.blocks[k].length := hl ▸ hi'
    obtain ⟨-, c, hc8, hc16, -, hlc, hps, -⟩ := hmem i hil hi'
    have hpl : (p0 :: pbs)[i] ∈ lv := hsub.subset (List.mem_cons_of_mem _ (by
      rw [List.flatten_cons]; exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.getElem_mem hi'))))
    obtain ⟨hp1, hp2, hp3, hp4⟩ := Shared.alloc_block_bd hae hat hpl
    have hc2 : 2 * c ≤ (p0 :: pbs)[i].size := hps ▸ Shared.le_alignSize _
    have hpos := newRust_member_pos hX.fb.dec.2 _ (List.getElem_mem ik) _ (List.getElem_mem hil)
    have hcN : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; omega
    rw [add_ofNat_add_ofNat] at hc8 hc16
    refine ⟨BitVec.ofNat 64 c, ?_, .inr ⟨(p0 :: pbs)[i], ?_, ?_, by rw [hcN]; exact hps, by rw [hcN]; omega⟩⟩
    · rw [Tactic.rf_get_x18, hAe, Nat.zero_add]; exact hc8
    · cases i <;> simp
    · rw [Tactic.rf_get_x18, hAe, Nat.zero_add]; exact hc16
  · have := flatten_singletons pbs
    simp only [List.flatten_cons] at this ⊢
    rw [this]; simpa using hsub

set_option linter.unusedTactic false in
set_option rv_sym.heap true in
/-- **Labels 524, 525**: the next block (`X526`), or with every block freed the tail (`X563`). -/
theorem head524 (hO : Ok V L need) {lv : List Hole} {r : Reg → Word} {M : MachineState} {bc : List K}
    {pi : Digest} {pf : Proof} {b : Model.BytecodeRust} {o : Hole} {k : Nat} {later : List (List Hole)}
    (hX : B524 V lv r M bc pi pf b o k later)
    (kT : ∀ lv' r' M', X563 V lv' r' M' bc pi pf b o → At V 1126 r' M')
    (kE : ∀ lv' r' M', X526 V lv' r' M' bc pi pf b o (k + 1) later → At V 1052 r' M') :
    At V 1048 r M := by
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hX.fb.fr
  have h2 : r .x2 = V.sp := hfr.sp
  obtain ⟨τ, hH, hsub⟩ := hX.heap
  obtain ⟨g58, g60, g68, g21, g8, gos⟩ := hX.fb.header
  obtain ⟨ik, i22, ilat⟩ := hX.idx
  have hfb : ∀ r' : Reg → Word, r' .x2 = V.sp → r' .x8 = r .x8 → r' .x9 = r .x9 → r' .x19 = r .x19 →
      r' .x20 = r .x20 → r' .x21 = BitVec.ofNat 64 b.blocks.length → Fb V.env V.words V.R0 V.m0 r' M bc pi pf b o :=
    fun r' e2 e8 e9 e19 e20 e21 => hO.fb_keep hX.fb (FrameW.refl _ M) rfl (fun _ _ => rfl) (e2.trans h2.symm) e8 e9
      e19 e20 (e21.trans g21.symm)
  have hR := And.intro h2 (And.intro i22 g21)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1052, 1126] with [hL]
  · exact kT lv _ M ⟨(hfb _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..)
      (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..)).fv, τ, hH, hsub.subset (by simp)⟩
  · have hne : k + 1 ≠ b.blocks.length := fun he => hc (by rw [BitVec.ofNat_add_ofNat, he])
    exact kE lv _ M ⟨hfb _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..)
      (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..),
      ⟨by omega, by rw [Tactic.rf_get_x22, BitVec.ofNat_add_ofNat], by omega⟩,
      by rw [Tactic.rf_get_x8]; exact hX.blocks, τ, hH, hsub⟩

/-- **The members' loop**: from `R537` at any member, given the block's end (`B524` at `k`). -/
theorem r537_total (hO : Ok V L need) {bc : List K} {pi : Digest} {pf : Proof} {b : Model.BytecodeRust}
    {o rb : Hole} {k : Nat} {later : List (List Hole)}
    (hB : ∀ lv r M, B524 V lv r M bc pi pf b o k later → At V 1048 r M) :
    ∀ mems j lv r M, R537 V lv r M bc pi pf b o rb k j mems later → At V 1074 r M := by
  intro mems
  induction mems with
  | nil => exact fun j lv r M hX => head537 hO hX hB fun _ _ he => nomatch he
  | cons mm rest ih =>
    exact fun j lv r M hX => head537 hO hX hB fun mm' rest' he lv' r' M' hR => by
      obtain ⟨-, rfl⟩ := List.cons.inj he
      exact ih (j + 1) lv' r' M' hR

/-- **The blocks' loop**: from `B524` at any block, to the verdict (`K577`). -/
theorem b524_total (hO : Ok V L need) (kV : K577 V) {bc : List K} {pi : Digest} {pf : Proof}
    {b : Model.BytecodeRust} {o : Hole} :
    ∀ later k lv r M, B524 V lv r M bc pi pf b o k later → At V 1048 r M := by
  intro later
  induction later with
  | nil =>
    refine fun k lv r M hX => head524 hO hX (fun _ _ _ hT => tail563 hO hT kV) fun _ _ _ hE => ?_
    have := hE.idx
    simp only [List.length_nil] at this
    omega
  | cons blk later ih =>
    exact fun k lv r M hX => head524 hO hX (fun _ _ _ hT => tail563 hO hT kV) fun _ _ _ hE =>
      enter526 hO hE (ih (k + 1)) fun _ _ mems _ _ _ h539 => body539 hO h539 (r537_total hO (ih (k + 1)) mems 0)

/-- **From label 526 at any block**, to the verdict. -/
theorem x526_total (hO : Ok V L need) (kV : K577 V) {lv : List Hole} {r : Reg → Word} {M : MachineState}
    {bc : List K} {pi : Digest} {pf : Proof} {b : Model.BytecodeRust} {o : Hole} {k : Nat}
    {later : List (List Hole)} (hX : X526 V lv r M bc pi pf b o k later) : At V 1052 r M := by
  cases later with
  | nil =>
    have := hX.idx
    simp only [List.length_nil] at this
    omega
  | cons blk later =>
    exact enter526 hO hX (b524_total hO kV later k) fun _ _ mems _ _ _ h539 =>
      body539 hO h539 (r537_total hO (b524_total hO kV later k) mems 0)

/-- **`K524`**: `M5B` (label 524) is total. -/
theorem k524 (hO : Ok V L need) (kV : K577 V) (k : Nat) : K524 V k :=
  fun _ _ _ _ _ later lv r M h => b524_total hO kV later k lv r M h.b524

/-- **`K537`**: `M5R` (label 537) is total. -/
theorem k537 (hO : Ok V L need) (kV : K577 V) (k j : Nat) : K537 V k j :=
  fun _ _ _ _ _ _ mems later lv r M h => r537_total hO (b524_total hO kV later k) mems j lv r M h.r537

/-- info: 'Rv64mc.ProofF.Main.Ok.fb_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.fb_keep

/-- info: 'Rv64mc.ProofF.Main.Cut.M5R.r537' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cut.M5R.r537

/-- info: 'Rv64mc.ProofF.Main.Cut.M5B.b524' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cut.M5B.b524

/-- info: 'Rv64mc.ProofF.Main.body539' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms body539

/-- info: 'Rv64mc.ProofF.Main.head537' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms head537

/-- info: 'Rv64mc.ProofF.Main.succ_eq_zero' depends on axioms: [propext] -/
#guard_msgs in #print axioms succ_eq_zero

/-- info: 'Rv64mc.ProofF.Main.tail563' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tail563

/-- info: 'Rv64mc.ProofF.Main.blocksAt_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms blocksAt_cons

/-- info: 'Rv64mc.ProofF.Main.enter526' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms enter526

/-- info: 'Rv64mc.ProofF.Main.head524' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms head524

/-- info: 'Rv64mc.ProofF.Main.r537_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms r537_total

/-- info: 'Rv64mc.ProofF.Main.b524_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms b524_total

/-- info: 'Rv64mc.ProofF.Main.x526_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms x526_total

/-- info: 'Rv64mc.ProofF.Main.k524' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms k524

/-- info: 'Rv64mc.ProofF.Main.k537' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms k537

/-- info: 'Rv64mc.ProofF.Main.ofNat_shl24' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ofNat_shl24

/-- info: 'Rv64mc.ProofF.Main.add_ofNat_add_ofNat' depends on axioms: [propext] -/
#guard_msgs in #print axioms add_ofNat_add_ofNat

/-- info: 'Rv64mc.ProofF.Main.Cut.Fb.fv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cut.Fb.fv
/-- info: 'Rv64mc.ProofF.Main.Fv.fb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Fv.fb

end Rv64mc.ProofF.Main
