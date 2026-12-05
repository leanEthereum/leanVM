/-
  Rv64mcFaithful.ProofF.Main.P5S

  **P5's frees of the summary and the stream** (labels 414 to 451): `walk`'s result read (414 to 417), the
  summary's table rows and bytecode point freed when `walk` returned `Ok` (418 to 437), the proof's stream freed
  (438 to 447), then to the phases' frees (`X454` at `0`) or, with no phase, the openings' outer buffer (`X506`).
  `walk`'s summary and the proof are read into `Y427`, `Y438`, `Y448` once at 414: the stream's and the summary's
  buffers by their pointers, the openings by `OuterAt` from phase `0`.

  ## Main results

  * `s414`, `s427`, `s438`, `s448`: the steps
  * `x454_total`: label 454 is total, from `K577`
  * `k414`: `K414` from `K577`
-/

import Rv64mcFaithful.ProofF.Main.P5P

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.MainDecode
  LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.ProofF.Shared (allocA InHeapB PathAtH PhaseAtH BufH Agree)
open Rv64mc.ProofF.Walk (walkFail)
open Rv64mc.ProofF.Main.Cut
open Rv64mc.GenF.Main (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

/-- **`OuterAt` kept** where the outer buffer and the phases' blocks are. -/
theorem OuterAt.keep {pf : Proof} {r r' : Reg → Word} {M M' : MachineState} {bo : List Hole} {k : Nat}
    {later : List (List Hole)} (h : OuterAt pf r M bo k later) (e8 : r' .x8 = r .x8) (e27 : r' .x27 = r .x27)
    (hk : KeepOn M M' (bo ++ later.flatten)) (hb : Bd (bo ++ later.flatten)) : OuterAt pf r' M' bo k later := by
  obtain ⟨⟨c, h27, hcl, hbuf⟩, hl, hph⟩ := h
  refine ⟨⟨c, by rw [e27]; exact h27, hcl, by rw [e8]; exact hbuf⟩, hl, fun j hj => ?_⟩
  obtain ⟨ph, hph', hat⟩ := hph j hj
  refine ⟨ph, hph', ?_⟩
  rcases hbuf with ⟨h0, -⟩ | ⟨-, ob, rfl, hoa, hos⟩
  · omega
  have hob := hb ob (by simp)
  have hosz := Shared.le_alignSize (24 * c)
  have hA : ∀ e, e < 24 → (r .x8 + BitVec.ofNat 64 (24 * (k + j)) + BitVec.ofNat 64 e).toNat =
      ob.addr + 24 * (k + j) + e := fun e he => by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]; omega
  rw [e8]
  refine PhaseAtH.agree hat (hk.word (c := ob) (by simp) (hA 0 (by decide)) (by omega) (by omega))
    (hk.word (c := ob) (by simp) (hA 8 (by decide)) (by omega) (by omega))
    (hk.word (c := ob) (by simp) (hA 16 (by decide)) (by omega) (by omega)) fun x hx => hk.agree hb ?_
  exact List.mem_append_right _ (List.mem_flatten.2 ⟨_, List.getElem_mem hj, hx⟩)

/-- **Label 448**: the summary and the stream freed, every phase left (`s5` the phase count). -/
structure Y448 (V : Ent) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bc : List K) (pi : Digest)
    (pf : Proof) (b : Model.BytecodeRust) (bbs pbs bo : List Hole) (later : List (List Hole)) : Prop where
  fy : Fy V regs m bc pi pf b bbs pbs
  outer : OuterAt pf regs m bo 0 later ∧ regs .x21 = BitVec.ofNat 64 pf.openings.length
  heap : ∃ τ, HeapPre V.env.alloc live [] τ m ∧ (bbs ++ bo ++ later.flatten).Subperm live

/-- **Label 438**: the summary freed, the stream's buffer `bst` left (`s9` its capacity, `s6` its pointer). -/
structure Y438 (V : Ent) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bc : List K) (pi : Digest)
    (pf : Proof) (b : Model.BytecodeRust) (bbs pbs bst bo : List Hole) (later : List (List Hole)) : Prop where
  fy : Fy V regs m bc pi pf b bbs pbs
  outer : OuterAt pf regs m bo 0 later ∧ regs .x21 = BitVec.ofNat 64 pf.openings.length
  stream : BufH (regs .x22) (16 * (regs .x25).toNat) bst
  heap : ∃ τ, HeapPre V.env.alloc live [] τ m ∧ (bbs ++ bst ++ bo ++ later.flatten).Subperm live

/-- **Label 427**: the summary's table rows freed, its bytecode point's buffer `b2` left (capacity at `0x100`,
pointer at `0x108`). -/
structure Y427 (V : Ent) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bc : List K) (pi : Digest)
    (pf : Proof) (b : Model.BytecodeRust) (bbs pbs b2 bst bo : List Hole) (later : List (List Hole)) : Prop where
  fy : Fy V regs m bc pi pf b bbs pbs
  outer : OuterAt pf regs m bo 0 later ∧ regs .x21 = BitVec.ofNat 64 pf.openings.length
  stream : BufH (regs .x22) (16 * (regs .x25).toNat) bst
  point : BufH (m.getMem (V.sp + 264#64)) (16 * (m.getMem (V.sp + 256#64)).toNat) b2
  heap : ∃ τ, HeapPre V.env.alloc live [] τ m ∧ (bbs ++ b2 ++ bst ++ bo ++ later.flatten).Subperm live

set_option linter.unusedTactic false in
set_option rv_sym.heap true in
/-- **Labels 448 to 451**: to the first phase (`X454` at `0`) or, with no phase, the outer buffer (`X506`). -/
theorem s448 (hO : Ok V L need) {lv : List Hole} {r : Reg → Word} {M : MachineState} {bc : List K}
    {pi : Digest} {pf : Proof} {b : Model.BytecodeRust} {bbs pbs bo : List Hole} {later : List (List Hole)}
    (hX : Y448 V lv r M bc pi pf b bbs pbs bo later)
    (kT : ∀ lv' r' M', X506 V lv' r' M' bc pi pf b bbs pbs bo → At V 1012 r' M')
    (kN : ∀ lv' r' M', X454 V lv' r' M' bc pi pf b bbs pbs bo 0 later → At V 908 r' M') :
    At V 896 r M := by
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hae := hO.fx.hae
  have hfr := hX.fy.dec.fr
  have h2 : r .x2 = V.sp := hfr.sp
  have hx20 : r .x20 = allocA := by rw [hfr.alloc]; unfold allocW; rw [hae]; rfl
  obtain ⟨τ, hH, hsub⟩ := hX.heap
  obtain ⟨h, hat, -, -⟩ := id hH
  obtain ⟨hout, h21⟩ := hX.outer
  obtain ⟨⟨co, h27, hcol, hobuf⟩, hll, -⟩ := id hout
  have hbl : ∀ x ∈ bbs, x ∈ lv := fun x hx => hsub.subset (by simp [hx])
  have hz : ∀ r' : Reg → Word, r' .x2 = V.sp → r' .x19 = r .x19 → r' .x20 = allocA →
      Fy V r' M bc pi pf b bbs pbs := fun r' e2 e19 e20 =>
    hO.fy_keep hX.fy hat hbl hbl (fun a h => absurd rfl h) (FrameW.refl _ M) rfl (e2.trans h2.symm) e19
      (e20.trans hx20.symm)
  have hlen : pf.openings.length < 2 ^ 32 := by
    rcases hobuf with ⟨h0, -⟩ | ⟨-, ob, rfl, hoa, hos⟩
    · omega
    have hobl : ob ∈ lv := hsub.subset (by simp)
    have := Shared.alloc_block_bd hae hat hobl
    have := Shared.le_alignSize (24 * co)
    omega
  have hzz : ∀ r' : Reg → Word, r' .x2 = V.sp → r' .x9 = allocA + 8#64 → r' .x19 = r .x19 →
      r' .x20 = allocA →
      Fz V.env V.words V.R0 V.m0 r' M bc pi pf b bbs pbs := fun r' e2 e9 e19 e20 =>
    have y := hz r' e2 e19 e20
    ⟨y.dec, y.noFail, y.verdict, by rw [e9]; unfold allocW; rw [hae]; rfl⟩
  have hR := And.intro h2 hx20
  unfold At
  rv_introT hR
  rv_symTH hp stop [1012, 908] with [hL]
  · rw [h21] at hc
    have h0 : pf.openings.length = 0 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simpa using this
    obtain rfl : later = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact kT lv _ M ⟨hz _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..),
      ⟨co, by rw [Tactic.rf_get_x27]; exact h27, by rw [Tactic.rf_get_x8]; exact hobuf⟩, τ, hH,
      by simpa using hsub⟩
  · rw [h21] at hc
    refine kN lv _ M ⟨?_, ⟨?_, ?_, by rw [Tactic.rf_get_x21]; exact h21⟩,
      hout.regs (Tactic.rf_get_x8 ..) (Tactic.rf_get_x27 ..), τ, hH, hsub⟩
    · exact hzz _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..)
    · exact Nat.pos_of_ne_zero fun h0 => hc (by rw [h0])
    · rw [Tactic.rf_get_x22]

set_option linter.unusedTactic false in
set_option rv_sym.heap true in
/-- **Labels 438 to 447**: the stream's buffer freed when it is not empty, to `Y448`. -/
theorem s438 (hO : Ok V L need) {lv : List Hole} {r : Reg → Word} {M : MachineState} {bc : List K}
    {pi : Digest} {pf : Proof} {b : Model.BytecodeRust} {bbs pbs bst bo : List Hole} {later : List (List Hole)}
    (hX : Y438 V lv r M bc pi pf b bbs pbs bst bo later)
    (kN : ∀ lv' r' M', Y448 V lv' r' M' bc pi pf b bbs pbs bo later → At V 896 r' M') :
    At V 876 r M := by
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hw := hO.win
  unfold WinFacts at hw
  have hi := hO.img
  unfold ImgFacts at hi
  have hae := hO.fx.hae
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hfr := hX.fy.dec.fr
  have h2 : r .x2 = V.sp := hfr.sp
  have hWs : WindowsH V.env V.top M := hO.fx.win.after hfr.code
  have hst := hfr.static
  obtain ⟨τ, hH, hsub⟩ := hX.heap
  obtain ⟨h, hat, -, -⟩ := id hH
  have hx20 : r .x20 = allocA := by rw [hfr.alloc]; unfold allocW; rw [hae]; rfl
  obtain ⟨hout, h21⟩ := hX.outer
  have hBd : Bd lv := fun c hc => by have := Shared.alloc_block_bd hae hat hc; omega
  have hbl : ∀ x ∈ bbs, x ∈ lv := fun x hx => hsub.subset (by simp [hx])
  have hS : ∀ c ∈ bo ++ later.flatten, c ∈ lv := fun c hc => hsub.subset (by
    simp only [List.mem_append] at hc ⊢; tauto)
  have hR := And.intro h2 hx20
  unfold At
  rv_introT hR
  rcases hX.stream with ⟨h0, rfl⟩ | ⟨hc0, sb, rfl, hsa, hss⟩
  · have hz : (r .x25).toNat = 0 := by omega
    rv_symTH hp stop [896] with [hL]
    · refine kN lv _ M ⟨hO.fy_keep hX.fy hat hbl hbl (fun a h => absurd rfl h) (FrameW.refl _ M) rfl
        ((Tactic.rf_get_x2 ..).trans h2.symm) (Tactic.rf_get_x19 ..) ((Tactic.rf_get_x20 ..).trans hx20.symm),
        ⟨hout.regs (Tactic.rf_get_x8 ..) (Tactic.rf_get_x27 ..), by rw [Tactic.rf_get_x21]; exact h21⟩, τ, hH,
        by simpa using hsub⟩
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using hz)) hc
  · have hsbl : sb ∈ lv := hsub.subset (by simp)
    obtain ⟨hb1, hb2, hb3, hb4⟩ := Shared.alloc_block_bd hae hat hsbl
    have hssz := Shared.le_alignSize (16 * (r .x25).toNat)
    have hE : (bbs ++ bo ++ later.flatten).Subperm (lv.erase sb) := by
      exact subperm_erase (by simp) hsub
    have h13 : alignSize (r .x25 <<< 4).toNat = sb.size := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), hss]
      congr 1; omega
    rv_symTH hp stop [896] with [hL] using [free_contractA hae hD h lv sb 8#64 ⟨1, rfl⟩]
    all_goals first
      | (rw [inWindow_iff, show allocA.toNat = 2684362760 from rfl]; omega)
      | (rw [show allocA.toNat = 2684362760 from rfl])
      | (with_reducible show RiscvZkvm.Rv64.noCodeAt _ _ _ = true
         refine WindowsH.noCodeAt_of_code hWs hret1_17 ?_ (by decide)
         rw [inWindow_iff, show allocA.toNat = 2684362760 from rfl]; omega)
      | skip
    · have hz : (r .x25).toNat = 0 := by rw [hc]; rfl
      omega
    · refine freePreA_intro hat hsbl ?_ ?_ ?_ ?_ <;> rw [Tactic.rf_set_x1]
      · rw [Tactic.rf_get_x10]; rfl
      · rw [Tactic.rf_get_x11]; exact hsa.symm
      · rw [Tactic.rf_get_x12]
      · rw [Tactic.rf_get_x13]; exact h13
    obtain ⟨⟨h', hA'⟩, hchg, hF', -, hc'⟩ := hO.free (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15)
      (hc1 := hret1_17) (by rw [Tactic.rf_set_x1, Tactic.rf_get_x2]) hat hsbl
      (by rw [Tactic.rf_set_x1, Tactic.rf_get_x10]; rfl) (by rw [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact hsa.symm)
      (by rw [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    have hk := hO.kept hchg
    generalize MachineState.setMem m1 allocA (MachineState.getMem m1 allocA - r1 .x11) = M' at hk hA' hchg hF' hc' ⊢
    have hko : KeepOn M M' (bo ++ later.flatten) := fun c hc a ha => by
      have hcl : c ∈ lv.erase sb := hE.subset (mem_outer hc)
      exact hk a (.inr ⟨c, hcl, ha, by have := Shared.alloc_block_bd hae hat (hS c hc); unfold Hole.stop; omega⟩)
    exact kN (lv.erase sb) _ M' ⟨hO.fy_keep hX.fy hat hbl (fun x hx => hE.subset (by simp [hx])) hchg hF' hc'
      ((Tactic.rf_get_x2 ..).trans h2.symm) (Tactic.rf_get_x19 ..) ((Tactic.rf_get_x20 ..).trans hx20.symm),
      ⟨hout.keep (Tactic.rf_get_x8 ..) (Tactic.rf_get_x27 ..) hko (hBd.mono hS),
        by rw [Tactic.rf_get_x21]; exact h21⟩,
      _, ⟨h', hA', by simp, le_refl _⟩, hE⟩

/-- The outer buffer's and the phases' blocks among those in use with the stream's. -/
theorem mem_outer' {c : Hole} {bbs bst bo : List Hole} {later : List (List Hole)} (hc : c ∈ bo ++ later.flatten) :
    c ∈ bbs ++ bst ++ bo ++ later.flatten := by
  simp only [List.mem_append] at hc ⊢; tauto

set_option linter.unusedTactic false in
set_option rv_sym.heap true in
/-- **Labels 427 to 437**: the summary's bytecode point's buffer freed when it is not empty, to `Y438`. -/
theorem s427 (hO : Ok V L need) {lv : List Hole} {r : Reg → Word} {M : MachineState} {bc : List K}
    {pi : Digest} {pf : Proof} {b : Model.BytecodeRust} {bbs pbs b2 bst bo : List Hole} {later : List (List Hole)}
    (hX : Y427 V lv r M bc pi pf b bbs pbs b2 bst bo later)
    (kN : ∀ lv' r' M', Y438 V lv' r' M' bc pi pf b bbs pbs bst bo later → At V 876 r' M') :
    At V 854 r M := by
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hw := hO.win
  unfold WinFacts at hw
  have hi := hO.img
  unfold ImgFacts at hi
  have hae := hO.fx.hae
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hfr := hX.fy.dec.fr
  have h2 : r .x2 = V.sp := hfr.sp
  have hWs : WindowsH V.env V.top M := hO.fx.win.after hfr.code
  have hst := hfr.static
  obtain ⟨τ, hH, hsub⟩ := hX.heap
  obtain ⟨h, hat, -, -⟩ := id hH
  have hx20 : r .x20 = allocA := by rw [hfr.alloc]; unfold allocW; rw [hae]; rfl
  obtain ⟨hout, h21⟩ := hX.outer
  have hBd : Bd lv := fun c hc => by have := Shared.alloc_block_bd hae hat hc; omega
  have hbl : ∀ x ∈ bbs, x ∈ lv := fun x hx => hsub.subset (by simp [hx])
  have hS : ∀ c ∈ bo ++ later.flatten, c ∈ lv := fun c hc => hsub.subset (by
    simp only [List.mem_append] at hc ⊢; tauto)
  have hR := And.intro h2 hx20
  unfold At
  rv_introT hR
  rcases hX.point with ⟨h0, rfl⟩ | ⟨hc0, pb, rfl, hpa, hps⟩
  · have hz : (M.getMem (V.sp + 256#64)).toNat = 0 := by omega
    rv_symTH hp stop [876] with [hL]
    · refine kN lv _ M ⟨hO.fy_keep hX.fy hat hbl hbl (fun a h => absurd rfl h) (FrameW.refl _ M) rfl
        ((Tactic.rf_get_x2 ..).trans h2.symm) (Tactic.rf_get_x19 ..) ((Tactic.rf_get_x20 ..).trans hx20.symm),
        ⟨hout.regs (Tactic.rf_get_x8 ..) (Tactic.rf_get_x27 ..), by rw [Tactic.rf_get_x21]; exact h21⟩,
        by rw [Tactic.rf_get_x22, Tactic.rf_get_x25]; exact hX.stream, τ, hH, by simpa using hsub⟩
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using hz)) hc
  · have hpbl : pb ∈ lv := hsub.subset (by simp)
    obtain ⟨hb1, hb2, hb3, hb4⟩ := Shared.alloc_block_bd hae hat hpbl
    have hpsz := Shared.le_alignSize (16 * (M.getMem (V.sp + 256#64)).toNat)
    have hE : (bbs ++ bst ++ bo ++ later.flatten).Subperm (lv.erase pb) := by
      exact subperm_erase (by simp) hsub
    have h13 : alignSize (M.getMem (V.sp + 256#64) <<< 4).toNat = pb.size := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), hps]
      congr 1; omega
    rv_symTH hp stop [876] with [hL] using [free_contractA hae hD h lv pb 8#64 ⟨1, rfl⟩]
    all_goals first
      | (rw [inWindow_iff, show allocA.toNat = 2684362760 from rfl]; omega)
      | (rw [show allocA.toNat = 2684362760 from rfl])
      | (with_reducible show RiscvZkvm.Rv64.noCodeAt _ _ _ = true
         refine WindowsH.noCodeAt_of_code hWs hret1_17 ?_ (by decide)
         rw [inWindow_iff, show allocA.toNat = 2684362760 from rfl]; omega)
      | skip
    · have hz : (M.getMem (V.sp + 256#64)).toNat = 0 := by rw [hc]; rfl
      omega
    · refine freePreA_intro hat hpbl ?_ ?_ ?_ ?_ <;> rw [Tactic.rf_set_x1]
      · rw [Tactic.rf_get_x10]; rfl
      · rw [Tactic.rf_get_x11]; exact hpa.symm
      · rw [Tactic.rf_get_x12]
      · rw [Tactic.rf_get_x13]; exact h13
    obtain ⟨⟨h', hA'⟩, hchg, hF', -, hc'⟩ := hO.free (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15)
      (hc1 := hret1_17) (by rw [Tactic.rf_set_x1, Tactic.rf_get_x2]) hat hpbl
      (by rw [Tactic.rf_set_x1, Tactic.rf_get_x10]; rfl) (by rw [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact hpa.symm)
      (by rw [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    have hk := hO.kept hchg
    generalize MachineState.setMem m1 allocA (MachineState.getMem m1 allocA - r1 .x11) = M' at hk hA' hchg hF' hc' ⊢
    have hko : KeepOn M M' (bo ++ later.flatten) := fun c hc a ha => by
      have hcl : c ∈ lv.erase pb := hE.subset (mem_outer' hc)
      exact hk a (.inr ⟨c, hcl, ha, by have := Shared.alloc_block_bd hae hat (hS c hc); unfold Hole.stop; omega⟩)
    exact kN (lv.erase pb) _ M' ⟨hO.fy_keep hX.fy hat hbl (fun x hx => hE.subset (by simp [hx])) hchg hF' hc'
      ((Tactic.rf_get_x2 ..).trans h2.symm) (Tactic.rf_get_x19 ..) ((Tactic.rf_get_x20 ..).trans hx20.symm),
      ⟨hout.keep (Tactic.rf_get_x8 ..) (Tactic.rf_get_x27 ..) hko (hBd.mono hS),
        by rw [Tactic.rf_get_x21]; exact h21⟩,
      by rw [Tactic.rf_get_x22, Tactic.rf_get_x25]; exact hX.stream, _, ⟨h', hA', by simp, le_refl _⟩, hE⟩

set_option linter.unusedTactic false in
set_option rv_sym.heap true in
/-- **Labels 414 to 426**: `walk`'s result read; on `Ok` the summary's table rows freed when not empty, to `Y427`,
on `Err` to `Y438`. -/
theorem s414 (hO : Ok V L need) {lv : List Hole} {r : Reg → Word} {M : MachineState} {bc : List K}
    {pi : Digest} {pf : Proof} {b : Model.BytecodeRust} {bbs pbs : List Hole}
    (hX : M4 V.env V.words V.R0 V.m0 lv r M bc pi pf b bbs pbs)
    (kP : ∀ b2 bst bo later lv' r' M', Y427 V lv' r' M' bc pi pf b bbs pbs b2 bst bo later → At V 854 r' M')
    (kS : ∀ bst bo later lv' r' M', Y438 V lv' r' M' bc pi pf b bbs pbs bst bo later → At V 876 r' M') :
    At V 828 r M := by
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hw := hO.win
  unfold WinFacts at hw
  have hi := hO.img
  unfold ImgFacts at hi
  have hae := hO.fx.hae
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  obtain ⟨hdec, ⟨hpf, h25, h22, h24, h27, h8, h21⟩, hnf, hres⟩ := hX
  have hfr := hdec.fr
  have h2 : r .x2 = V.sp := hfr.sp
  have hWs : WindowsH V.env V.top M := hO.fx.win.after hfr.code
  have hst := hfr.static
  have hx20 : r .x20 = allocA := by rw [hfr.alloc]; unfold allocW; rw [hae]; rfl
  obtain ⟨bst, bop, hsv, hov, rfl⟩ := hpf.parts
  obtain ⟨bst, hsb, rfl⟩ := Shared.PVecAtH.blocks hsv
  obtain ⟨co, ptr, buf, ebs, hcm, hpm, hlm, hlc, hc64, hpb, hbuf, hebl, hel, rfl⟩ := hov
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, GenF.Layouts.Proof.stream,
    GenF.Layouts.Proof.merkle_openings, GenF.Layouts.E.byteSize, GenF.Layouts.Vec.byteSize, sl,
    add_ofNat_add_ofNat, Nat.reduceAdd] at hsb hcm hpm hlm hbuf hel h25 h22 h24 h27 h8 h21
  have hsb' : BufH (r .x22) (16 * (r .x25).toNat) bst := by rw [h22, h25]; exact hsb
  have hout : OuterAt pf r M buf 0 ebs := ⟨⟨co, by rw [h27, hcm], hlc, by rw [h8, hpm]; exact hbuf⟩,
    by simp [hebl], fun j hj => ⟨pf.openings[j]'(by omega), by simp, by
      rw [h8, hpm, Nat.zero_add]; exact hel j (by omega) hj⟩⟩
  have h21' : r .x21 = BitVec.ofNat 64 pf.openings.length := h21.trans hlm
  have hfy : ∀ r' : Reg → Word, r' .x2 = V.sp → r' .x20 = allocA → r' .x19 = M.getMem (V.sp + 232#64) →
      Verdict b pi pf (M.getMem (V.sp + 232#64)) → Fy V r' M bc pi pf b bbs (bst ++ (buf ++ ebs.flatten)) :=
    fun r' e2 e20 e19 hv => ⟨⟨hO.fr_keep hfr (FrameW.refl _ M) rfl (e2.trans h2.symm) (e20.trans hx20.symm),
      hdec.dec, hdec.bytecode, hdec.pub⟩, hnf, by rw [e19]; exact hv⟩
  have hR := And.intro h2 hx20
  unfold At
  rv_introT hR
  cases hv : Model.verifyExecutionRust b (Model.digestBits pi) pf with
  | none =>
    rw [hv] at hres
    obtain ⟨he, τ, hH, hperm, -⟩ := hres
    have hvd : Verdict b pi pf (M.getMem (V.sp + 232#64)) := ⟨fun _ => he, fun _ => hv⟩
    rv_symTH hp stop [876, 854] with [hL]
    · exact kS bst buf ebs lv _ M ⟨hfy _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x19 ..) hvd,
        ⟨hout.regs (Tactic.rf_get_x8 ..) (Tactic.rf_get_x27 ..), by rw [Tactic.rf_get_x21]; exact h21'⟩,
        by rw [Tactic.rf_get_x22, Tactic.rf_get_x25]; exact hsb', τ, hH, by simpa using hperm.symm.subperm⟩
    all_goals exact absurd he hc_1
  | some sm =>
    rw [hv] at hres
    obtain ⟨bS, ⟨-, b1, b2, hu1, hu2, -, -, -, -, rfl⟩, hne, τ, hH, hperm, -⟩ := hres
    obtain ⟨b1, hb1, rfl⟩ := Shared.PVecAtH.blocks hu1
    obtain ⟨b2, hb2, rfl⟩ := Shared.PVecAtH.blocks hu2
    simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Summary.table_rows,
      GenF.Layouts.Summary.bytecode_point, GenF.Layouts.K.byteSize, GenF.Layouts.E.byteSize, sl,
      add_ofNat_add_ofNat, Nat.reduceAdd] at hb1 hb2
    have hb1' : BufH (M.getMem (V.sp + 240#64)) (8 * (M.getMem (V.sp + 232#64)).toNat) b1 := hb1
    have hb2' : BufH (M.getMem (V.sp + 264#64)) (16 * (M.getMem (V.sp + 256#64)).toNat) b2 := hb2
    have hne' : M.getMem (V.sp + 232#64) ≠ errW := hne
    have hvd : Verdict b pi pf (M.getMem (V.sp + 232#64)) :=
      ⟨fun h => (nomatch hv.symm.trans h), fun h => absurd h hne'⟩
    have hT : (b1 ++ (bbs ++ b2 ++ bst ++ buf ++ ebs.flatten)).Perm lv := by
      have := ((List.perm_append_comm (l₁ := b2) (l₂ := bbs)).append_right
        (bst ++ (buf ++ ebs.flatten))).append_left b1
      simp only [List.append_assoc] at this hperm ⊢
      exact this.symm.trans hperm.symm
    obtain ⟨h, hat, -, -⟩ := id hH
    have hlv : ∀ x, x ∈ b1 ++ (bbs ++ b2 ++ bst ++ buf ++ ebs.flatten) → x ∈ lv := fun x hx => hT.subset hx
    have hbl : ∀ x ∈ bbs, x ∈ lv := fun x hx => hlv x (by simp [hx])
    rcases hb1' with ⟨h0, rfl⟩ | ⟨hc0, tb, rfl, hta, hts⟩
    · have hz : (M.getMem (V.sp + 232#64)).toNat = 0 := by omega
      rv_symTH hp stop [876, 854] with [hL]
      · exact absurd hc hne'
      · exact kP b2 bst buf ebs lv _ M ⟨hfy _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x19 ..)
          hvd,
          ⟨hout.regs (Tactic.rf_get_x8 ..) (Tactic.rf_get_x27 ..), by rw [Tactic.rf_get_x21]; exact h21'⟩,
          by rw [Tactic.rf_get_x22, Tactic.rf_get_x25]; exact hsb', hb2', τ, hH, by simpa using hT.subperm⟩
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using hz)) hc
    · have htbl : tb ∈ lv := hlv tb (by simp)
      obtain ⟨hb1, hb2, hb3, hb4⟩ := Shared.alloc_block_bd hae hat htbl
      have htsz := Shared.le_alignSize (8 * (M.getMem (V.sp + 232#64)).toNat)
      have hE : (bbs ++ b2 ++ bst ++ buf ++ ebs.flatten).Subperm (lv.erase tb) :=
        subperm_erase (List.Perm.refl _) hT.subperm
      have h13 : alignSize (M.getMem (V.sp + 232#64) <<< 3).toNat = tb.size := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), hts]
        congr 1; omega
      have hBd : Bd lv := fun c hc => by have := Shared.alloc_block_bd hae hat hc; omega
      have hS : ∀ c ∈ buf ++ ebs.flatten, c ∈ lv := fun c hc => hlv c (by
        simp only [List.mem_append] at hc ⊢; tauto)
      rv_symTH hp stop [876, 854] with [hL] using [free_contractA hae hD h lv tb 8#64 ⟨1, rfl⟩]
      all_goals first
        | (rw [inWindow_iff, show allocA.toNat = 2684362760 from rfl]; omega)
        | (rw [show allocA.toNat = 2684362760 from rfl])
        | (with_reducible show RiscvZkvm.Rv64.noCodeAt _ _ _ = true
           refine WindowsH.noCodeAt_of_code hWs hret1_17 ?_ (by decide)
           rw [inWindow_iff, show allocA.toNat = 2684362760 from rfl]; omega)
        | skip
      · exact absurd hc hne'
      · have hz : (M.getMem (V.sp + 232#64)).toNat = 0 := by rw [hc]; rfl
        omega
      · refine freePreA_intro hat htbl ?_ ?_ ?_ ?_ <;> rw [Tactic.rf_set_x1]
        · rw [Tactic.rf_get_x10]; rfl
        · rw [Tactic.rf_get_x11]; exact hta.symm
        · rw [Tactic.rf_get_x12]
        · rw [Tactic.rf_get_x13]; exact h13
      obtain ⟨⟨h', hA'⟩, hchg, hF', -, hc'⟩ := hO.free (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15)
        (hc1 := hret1_17) (by rw [Tactic.rf_set_x1, Tactic.rf_get_x2]) hat htbl
        (by rw [Tactic.rf_set_x1, Tactic.rf_get_x10]; rfl)
        (by rw [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact hta.symm)
        (by rw [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
      have hk := hO.kept hchg
      have hsp : ∀ o, o < 0x1a0 → V.sp.toNat ≤ (V.sp + BitVec.ofNat 64 o).toNat := fun o ho => by
        rw [toNat_add_ofNat (by omega)]; omega
      generalize MachineState.setMem m1 allocA (MachineState.getMem m1 allocA - r1 .x11) = M'
        at hk hA' hchg hF' hc' ⊢
      have hko : KeepOn M M' (buf ++ ebs.flatten) := fun c hc a ha => by
        have hcl : c ∈ lv.erase tb := hE.subset (mem_outer' (bbs := bbs ++ b2) (bst := bst) hc)
        exact hk a (.inr ⟨c, hcl, ha, by have := Shared.alloc_block_bd hae hat (hS c hc); unfold Hole.stop; omega⟩)
      refine kP b2 bst buf ebs (lv.erase tb) _ M' ⟨hO.fy_keep (hfy _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..)
        (Tactic.rf_get_x19 ..) hvd) hat hbl (fun x hx => hE.subset (by simp [hx])) hchg
        hF' hc' rfl rfl rfl, ⟨hout.keep (Tactic.rf_get_x8 ..) (Tactic.rf_get_x27 ..) hko (hBd.mono hS),
        by rw [Tactic.rf_get_x21]; exact h21'⟩, by rw [Tactic.rf_get_x22, Tactic.rf_get_x25]; exact hsb', ?_, _,
        ⟨h', hA', by simp, le_refl _⟩, hE⟩
      rw [hk _ (.inl (hsp 256 (by decide))), hk _ (.inl (hsp 264 (by decide)))]
      exact hb2'

/-- **Labels 454 to 505 from phase `k`**: phase `k` and the later phases freed, then the tail (`p452_total`). -/
theorem x454_total (hO : Ok V L need) (kV : K577 V) {lv : List Hole} {r : Reg → Word} {M : MachineState}
    {bc : List K} {pi : Digest} {pf : Proof} {b : Model.BytecodeRust} {bbs pbs bo : List Hole} {k : Nat}
    {later : List (List Hole)} (hX : X454 V lv r M bc pi pf b bbs pbs bo k later) : At V 908 r M := by
  cases later with
  | nil =>
    have := hX.idx.1
    have := hX.outer.2.1
    simp only [List.length_nil] at this
    omega
  | cons cur rest =>
    exact enter454 hO hX (fun _ _ _ _ h => end492 hO h (p452_total hO kV rest k))
      fun _ _ _ _ _ _ h => leaf469 hO h fun _ _ _ _ h' => sib480 hO h' fun _ _ _ h'' =>
        q467_total hO (p452_total hO kV rest k) _ 0 _ _ _ h''

/-- **`K414`**: `M4` (label 414) is total, from `K577`. -/
theorem k414 (hO : Ok V L need) (kV : K577 V) : K414 V := by
  intro bc pi pf b bbs pbs lv r M hX
  have k448 : ∀ bo later lv r M, Y448 V lv r M bc pi pf b bbs pbs bo later → At V 896 r M :=
    fun _ _ _ _ _ h => s448 hO h (fun _ _ _ h' => tail506 hO h' (fun _ _ _ _ h'' => tail563 hO h'' kV)
      fun _ _ _ _ _ h'' => x526_total hO kV h'') fun _ _ _ h' => x454_total hO kV h'
  exact s414 hO hX (fun _ _ _ _ _ _ _ h => s427 hO h fun _ _ _ h' => s438 hO h' fun _ _ _ h'' => k448 _ _ _ _ _ h'')
    fun _ _ _ _ _ _ h => s438 hO h fun _ _ _ h' => k448 _ _ _ _ _ h'

/-- info: 'Rv64mc.ProofF.Main.OuterAt.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms OuterAt.keep
/-- info: 'Rv64mc.ProofF.Main.s448' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms s448
/-- info: 'Rv64mc.ProofF.Main.s438' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms s438
/-- info: 'Rv64mc.ProofF.Main.mem_outer'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_outer'
/-- info: 'Rv64mc.ProofF.Main.s427' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms s427
/-- info: 'Rv64mc.ProofF.Main.s414' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms s414
/-- info: 'Rv64mc.ProofF.Main.x454_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms x454_total
/-- info: 'Rv64mc.ProofF.Main.k414' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms k414

end Rv64mc.ProofF.Main
