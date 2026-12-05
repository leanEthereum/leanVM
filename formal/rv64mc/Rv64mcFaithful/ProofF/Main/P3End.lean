/-
  Rv64mcFaithful.ProofF.Main.P3End

  **A phase's end** (labels 384 to 399), from `X384`: the phase's header (its paths' capacity from `0x18`, their
  pointer from `0x48`, their count `s11`) stored at the outer buffer's slot `0x20`'s count, the count raised, the
  outer capacity, the stream's pointer and the paths' bound restored from `0x50`, `0x30` and `0x28`; on to `M3P` at the
  next phase (399 back to 173), or past the last phase to `X400`.

  ## Main results

  * `store384`: the stores' effect
  * `seg384`: `X384` is total from 384, given `K173b` at its measure and `K400`
-/

import Rv64mcFaithful.ProofF.Main.P3Defs
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
  LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Rv64mc.MainDecode
open Rv64mc.ProofF.Main.Cut
open Rv64mc.GenF.Main (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

/-- **The header stores at 391 to 394**: phase `acc.length`'s header written at its slot `A` of the outer buffer; the
frame, the stream, the heap kept, the outer buffer grown by the phase. -/
theorem store384 (hO : Ok V L need) {h : Head} {b : Model.BytecodeRust} {bbs bst bop bpa lv : List Hole}
    {nph : Nat} {acc : List (List Opening)} {ph : List Opening} {r : Reg → Word} {M : MachineState} {A : Word}
    (hX : X384 V.env V.words V.R0 V.m0 lv r M h b bbs bst bop bpa nph acc ph)
    (hA : A = r .x8 + BitVec.ofNat 64 (24 * acc.length)) :
    (A.toNat = (r .x8).toNat + 24 * acc.length ∧ 0x20000000 ≤ A.toNat ∧ A.toNat + 24 ≤ 0x78000000 ∧
      A.toNat % 8 = 0) ∧
    (∀ regs : Reg → Word, regs .x2 = V.sp → regs .x20 = allocW V.env →
      Hd V.env V.words V.R0 V.m0 regs (((M.setMem A (BitVec.ofNat 64 ph.length)).setMem (A + 8#64)
        (M.getMem (sl V.R0 0x48))).setMem (A + 16#64) (BitVec.ofNat 64 ph.length)) h.bytecode h.publicInput b bbs) ∧
    (∀ o, o < 0x1a0 → (((M.setMem A (BitVec.ofNat 64 ph.length)).setMem (A + 8#64)
        (M.getMem (sl V.R0 0x48))).setMem (A + 16#64) (BitVec.ofNat 64 ph.length)).getMem (sl V.R0 o) =
        M.getMem (sl V.R0 o)) ∧
    BufPre GenF.Layouts.E.byteSize (fun M a e eb => EAtH M a (limbsW e) ∧ eb = []) (((M.setMem A
        (BitVec.ofNat 64 ph.length)).setMem (A + 8#64) (M.getMem (sl V.R0 0x48))).setMem (A + 16#64)
        (BitVec.ofNat 64 ph.length)) (M.getMem (sl V.R0 0x30)) h.stream.length h.stream bst ∧
    BufPre GenF.Layouts.Vec.byteSize PhaseAtH (((M.setMem A (BitVec.ofNat 64 ph.length)).setMem (A + 8#64)
        (M.getMem (sl V.R0 0x48))).setMem (A + 16#64) (BitVec.ofNat 64 ph.length)) (r .x8) nph (acc ++ [ph])
      (bop ++ bpa) ∧
    HeapM V.env lv (((M.setMem A (BitVec.ofNat 64 ph.length)).setMem (A + 8#64)
        (M.getMem (sl V.R0 0x48))).setMem (A + 16#64) (BitVec.ofNat 64 ph.length)) (bbs ++ bst ++ (bop ++ bpa))
      (phasesSpent h nph (acc ++ [ph])) := by
  obtain ⟨hd, ⟨-, -, hst⟩, ⟨hlt, -, -, -, -⟩, hout, ⟨-, -, hpa⟩, -, -, hheap⟩ := hX
  have hfr := hd.fr
  have hw := hO.win
  unfold WinFacts at hw
  have hfrn := hO.frn
  have hi := hO.img
  unfold ImgFacts at hi
  obtain ⟨hbO, hov⟩ := outer_blk hout (by decide) (by omega)
  set blkO : Hole := ⟨(r .x8).toNat, alignSize (GenF.Layouts.Vec.byteSize * nph)⟩ with hblkO
  have hown : blkO ∈ bbs ++ bst ++ bop ++ bpa := by simp [hbO]
  have hOH := hheap.heap _ hown
  rw [hblkO] at hOH
  unfold InHeapB at hOH
  dsimp only at hOH
  have hsz := le_alignSize (GenF.Layouts.Vec.byteSize * nph)
  simp only [GenF.Layouts.Vec.byteSize] at hsz hov hOH
  have hk24 : 24 * acc.length + 24 ≤ 24 * nph := by omega
  have eA : A.toNat = (r .x8).toNat + 24 * acc.length := by rw [hA, toNat_add_ofNat (by omega)]
  have eA8 : (A + 8#64).toNat = (r .x8).toNat + 24 * acc.length + 8 := by
    rw [toNat_add_ofNat (k := 8) (by omega), eA]
  have eA16 : (A + 16#64).toNat = (r .x8).toNat + 24 * acc.length + 16 := by
    rw [toNat_add_ofNat (k := 16) (by omega), eA]
  have hin : ∀ a : Word, (a = A ∨ a = A + 8#64 ∨ a = A + 16#64) → blkO.Mem a.toNat ∧
      (r .x8).toNat + 24 * acc.length ≤ a.toNat ∧ a.toNat < (r .x8).toNat + 24 * acc.length + 24 := by
    rintro a (rfl | rfl | rfl) <;> simp only [hblkO, Hole.Mem, Hole.stop, eA, eA8, eA16, GenF.Layouts.Vec.byteSize] <;>
      omega
  set M' := ((M.setMem A (BitVec.ofNat 64 ph.length)).setMem (A + 8#64) (M.getMem (sl V.R0 0x48))).setMem
    (A + 16#64) (BitVec.ofNat 64 ph.length) with hM'
  have ne1 : A ≠ A + 8#64 := fun e => by have := congrArg BitVec.toNat e; omega
  have ne2 : A ≠ A + 16#64 := fun e => by have := congrArg BitVec.toNat e; omega
  have ne3 : A + 8#64 ≠ A + 16#64 := fun e => by have := congrArg BitVec.toNat e; omega
  have hf : FrameW (fun a => a = A ∨ a = A + 8#64 ∨ a = A + 16#64) M M' := by
    intro a ha
    simp only [not_or] at ha
    rw [hM', MachineState.getMem_setMem_ne ha.2.2, MachineState.getMem_setMem_ne ha.2.1,
      MachineState.getMem_setMem_ne ha.1]
  have hnO : ∀ x ∈ bbs ++ bst ++ bop ++ bpa, x ≠ blkO → ∀ a : Word,
      (a = A ∨ a = A + 8#64 ∨ a = A + 16#64) →
      ¬ x.Mem a.toNat := fun x hx hne a ha => Rv64mc.ProofF.Main.HeapM.notMem hheap hx hown hne (hin a ha).1
  have hagO : ∀ x ∈ bbs ++ bst ++ bop ++ bpa, x ≠ blkO → Agree M M' (x.addr / 8 * 8) (x.addr + x.size) :=
    fun x hx hne => fun y h1 h2 => hf y fun hy => by
      have hxH := hheap.heap x hx
      unfold InHeapB at hxH
      exact hnO x hx hne y hy (by unfold Hole.Mem Hole.stop; omega)
  have hnd := hheap.nodup
  have hbbO : ∀ x ∈ bbs, x ≠ blkO := fun x hx =>
    ne_own (l1 := bbs ++ bst) (l2 := bop) (hnd.sublist (by simp)) (by simp [hx]) hbO
  have hbsO : ∀ x ∈ bst, x ≠ blkO := fun x hx =>
    ne_own (l1 := bbs ++ bst) (l2 := bop) (hnd.sublist (by simp)) (by simp [hx]) hbO
  have hbpO : ∀ x ∈ bpa, x ≠ blkO := fun x hx e =>
    ne_own (l1 := bbs ++ bst ++ bop) (l2 := bpa) hnd (by simp [hbO]) hx e.symm
  have hslot : ∀ o, o < 0x1a0 → ¬ (sl V.R0 o = A ∨ sl V.R0 o = A + 8#64 ∨ sl V.R0 o = A + 16#64) :=
    fun o ho hs => by
      have := (hin _ hs).1
      simp only [hblkO, Hole.Mem, Hole.stop, GenF.Layouts.Vec.byteSize] at this
      rw [hO.sl_toNat ho] at this
      omega
  refine ⟨⟨eA, by omega, by omega, by omega⟩, fun regs h2' h20' => ?_, fun o ho => hf _ (hslot o ho), ?_, ?_,
    ?_⟩
  · refine hO.hd_keep hd (fun x hx => hheap.heap x (by simp [hx])) hf (fun a ha => ?_)
      (by simp only [hM', code_setMem']) (h2'.trans hfr.sp.symm) (h20'.trans hfr.alloc.symm)
    have := (hin a ha).1
    simp only [hblkO, Hole.Mem, Hole.stop, GenF.Layouts.Vec.byteSize] at this
    exact ⟨by unfold MW; omega, by omega, fun x hx => hnO x (by simp [hx]) (hbbO x hx) a ha⟩
  · exact BufPre.keep (fun M M' p x eb ⟨he, heb⟩ hp hk' _ => ⟨EAtH.keep (fun y h1 h2 => hk' y h1
      (by simpa [GenF.Layouts.E.byteSize] using h2)) he (by simp only [GenF.Layouts.E.byteSize] at hp; omega), heb⟩)
      hst hf fun a ha x hx => hnO x (by simp [hx]) (hbsO x hx) a ha
  · -- the outer buffer grown by the phase
    have hsO : bop.Sublist (bbs ++ bst ++ bop ++ bpa) :=
      (List.sublist_append_right (bbs ++ bst) bop).trans (List.sublist_append_left _ bpa)
    have hgrow := BufPre.agree (M' := M') hout (by decide) (by decide) (by omega)
      (hnd.sublist hsO) (fun y h1 h2 => hf y fun hy => by
        have := (hin y hy).2.1; simp only [GenF.Layouts.Vec.byteSize] at h2; omega)
      (fun x hx hne => hagO x (by simp [hx]) hne)
      (fun p x eb _ h1 h2 h3 he => phaseAt_el p x eb h1 h2 h3 he)
    refine BufPre.snoc hgrow (by omega) ?_
    rw [← hA]
    have hal : (M.getMem (sl V.R0 0x48)).toNat % 8 = 0 := by
      by_cases h0 : ph.length = 0
      · obtain ⟨-, -, -, -, -, -, h8, -⟩ := hpa
        rw [h8 h0]; rfl
      · obtain ⟨hbP, -⟩ := outer_blk hpa (by decide) (by omega)
        have := hheap.heap ⟨(M.getMem (sl V.R0 0x48)).toNat,
          alignSize (GenF.Layouts.MerklePath.byteSize * ph.length)⟩ (by simp [hbP])
        unfold InHeapB at this
        exact this.2.2
    have hpaM := BufPre.agree (M' := M') hpa (by decide) (by decide) hal
      (hnd.sublist (List.sublist_append_right _ _))
      (fun y h1 h2 => hf y fun hy => ?_) (fun x hx _ => hagO x (by simp [hx]) (hbpO x hx))
      (fun p x eb hal h1 h2 h3 he => pathAt_el p x eb hal h1 h2 h3 he)
    · refine vecAtH_of_bufPre hpaM ?_ ?_ ?_
      · simp only [GenF.Layouts.Vec.cap, BitVec.add_zero]
        rw [hM', MachineState.getMem_setMem_ne ne2, MachineState.getMem_setMem_ne ne1,
          MachineState.getMem_setMem_eq]
      · simp only [GenF.Layouts.Vec.ptr]
        rw [hM', MachineState.getMem_setMem_ne ne3, MachineState.getMem_setMem_eq]
      · simp only [GenF.Layouts.Vec.len]
        rw [hM', MachineState.getMem_setMem_eq]
    · -- the paths written so far lie in their own block, apart from the outer buffer's
      have hl0 : ph.length ≠ 0 := by
        intro h0; rw [h0] at h2; simp at h2; omega
      obtain ⟨hbP, -⟩ := outer_blk hpa (by decide) (by omega)
      have hPm : (⟨(M.getMem (sl V.R0 0x48)).toNat, alignSize (GenF.Layouts.MerklePath.byteSize * ph.length)⟩ :
          Hole).Mem y.toNat := by
        have := le_alignSize (GenF.Layouts.MerklePath.byteSize * ph.length)
        have := Nat.mul_le_mul_left GenF.Layouts.MerklePath.byteSize (le_refl ph.length)
        unfold Hole.Mem Hole.stop; simp only [GenF.Layouts.MerklePath.byteSize] at *; omega
      exact hnO _ (by simp [hbP]) (hbpO _ hbP) y hy hPm
  · rw [show bbs ++ bst ++ (bop ++ bpa) = bbs ++ bst ++ bop ++ bpa by simp]
    refine Rv64mc.ProofF.Main.HeapM.keep hheap hf fun a ha => ?_
    have := (hin a ha).1
    simp only [hblkO, Hole.Mem, Hole.stop, GenF.Layouts.Vec.byteSize] at this
    exact ⟨by omega, Or.inr ⟨blkO, hown, (hin a ha).1⟩⟩

/-- `24 k` as the code computes it (`k << 4 + k << 3`), for `24 k` below `2^64`. -/
theorem shl24 {k : Nat} (hk : 24 * k < 2 ^ 64) :
    BitVec.ofNat 64 k <<< 4 + BitVec.ofNat 64 k <<< 3 = BitVec.ofNat 64 (24 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := k) (by omega),
    Nat.mod_eq_of_lt (a := k * 2 ^ 4) (by omega), Nat.mod_eq_of_lt (a := k * 2 ^ 3) (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- **After the stores, on to the next phase or past the last** (labels 395 to 399). -/
theorem fin384 (hO : Ok V L need) (h400 : K400 V) {N : Nat} (h173 : K173b V N) {h : Head}
    {b : Model.BytecodeRust} {bbs bst bop bpa lv : List Hole} {nph : Nat} {acc : List (List Opening)}
    {ph : List Opening} {r : Reg → Word} {M : MachineState}
    (hX : X384 V.env V.words V.R0 V.m0 lv r M h b bbs bst bop bpa nph acc ph) (hmu : MuLe V (r .x23) 0 N)
    {A v0 v1 : Word} (hA : A = r .x8 + (M.getMem (V.sp + 32#64) <<< 4 + M.getMem (V.sp + 32#64) <<< 3))
    (hv0 : v0 = M.getMem (V.sp + 24#64)) (hv1 : v1 = (M.setMem A v0).getMem (V.sp + 72#64)) (r' : Reg → Word)
    (h2' : r' .x2 = V.sp) (h20' : r' .x20 = allocW V.env) (h8' : r' .x8 = r .x8)
    (h9' : r' .x9 = (((M.setMem A v0).setMem (A + 8#64) v1).setMem (A + 16#64) (r .x27)).getMem (V.sp + 40#64))
    (h12' : r' .x12 = M.getMem (V.sp + 32#64) + 1#64) (h19' : r' .x19 = r .x19) (h21' : r' .x21 = r .x21)
    (h22' : r' .x22 = (((M.setMem A v0).setMem (A + 8#64) v1).setMem (A + 16#64) (r .x27)).getMem (V.sp + 48#64))
    (h23' : r' .x23 = r .x23) (h24' : r' .x24 = r .x24) (h25' : r' .x25 = r .x25) (h26' : r' .x26 = r .x26)
    (h27' : r' .x27 = (((M.setMem A v0).setMem (A + 8#64) v1).setMem (A + 16#64) (r .x27)).getMem (V.sp + 80#64)) :
    (¬ M.getMem (V.sp + 32#64) + 1#64 = r .x21 →
      At V 346 r' (((M.setMem A v0).setMem (A + 8#64) v1).setMem (A + 16#64) (r .x27))) ∧
    (M.getMem (V.sp + 32#64) + 1#64 = r .x21 →
      At V 800 r' (((M.setMem A v0).setMem (A + 8#64) v1).setMem (A + 16#64) (r .x27))) := by
  have hX' := hX
  obtain ⟨hd, ⟨h24, h25, -⟩, ⟨hlt, e20, h21, e50, h19⟩, hout, ⟨e18, h27, -⟩, e28,
    ⟨pos, hptr, hleft, hpos, hT⟩, -⟩ := hX
  have hfr := hd.fr
  obtain ⟨-, hov⟩ := outer_blk hout (by decide) (by omega)
  simp only [GenF.Layouts.Vec.byteSize] at hov
  have hk59 : 24 * acc.length < 2 ^ 64 := by omega
  have e20' : M.getMem (V.sp + 32#64) = BitVec.ofNat 64 acc.length := e20
  have hA' : A = r .x8 + BitVec.ofNat 64 (24 * acc.length) := by rw [hA, e20', shl24 hk59]
  obtain ⟨⟨eA, hA1, hA2, -⟩, hhd, hsl, hst, hob, hhp⟩ := store384 hO hX' hA'
  have hfrn := hO.frn
  have hw := hO.win
  unfold WinFacts at hw
  have hv0' : v0 = BitVec.ofNat 64 ph.length := hv0.trans e18
  have hv1' : v1 = M.getMem (sl V.R0 0x48) := by
    rw [hv1, MachineState.getMem_setMem_ne fun e => by
      have := congrArg BitVec.toNat e; rw [hO.sl_toNat (o := 0x48) (by decide)] at this; omega]
  subst hv0' hv1'
  rw [h27] at *
  have e30 : (((M.setMem A (BitVec.ofNat 64 ph.length)).setMem (A + 8#64) (M.getMem (sl V.R0 0x48))).setMem
      (A + 16#64) (BitVec.ofNat 64 ph.length)).getMem (V.sp + 48#64) = M.getMem (sl V.R0 0x30) := hsl 0x30 (by decide)
  have e28' : (((M.setMem A (BitVec.ofNat 64 ph.length)).setMem (A + 8#64) (M.getMem (sl V.R0 0x48))).setMem
      (A + 16#64) (BitVec.ofNat 64 ph.length)).getMem (V.sp + 40#64) = M.getMem (sl V.R0 0x28) := hsl 0x28 (by decide)
  have e50' : (((M.setMem A (BitVec.ofNat 64 ph.length)).setMem (A + 8#64) (M.getMem (sl V.R0 0x48))).setMem
      (A + 16#64) (BitVec.ofNat 64 ph.length)).getMem (V.sp + 80#64) = M.getMem (sl V.R0 0x50) := hsl 0x50 (by decide)
  have hn64 : nph < 2 ^ 64 := by omega
  have ek1 : M.getMem (V.sp + 32#64) + 1#64 = BitVec.ofNat 64 (acc.length + 1) := by
    rw [e20']; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hlen : (acc ++ [ph]).length = acc.length + 1 := by simp
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have hne : acc.length + 1 ≠ nph := fun e => hc (by rw [ek1, h21, e])
    refine h173 h b bbs bst (bop ++ bpa) nph (acc ++ [ph]) lv r' _ ⟨⟨hhd r' h2' h20', ⟨by rw [h24', h24],
      by rw [h25', h24', h25], by rw [h22', e30]; exact hst⟩, ⟨by rw [hlen]; omega, by rw [h12', ek1, hlen],
      by rw [h21', h21], by rw [h27']; exact e50'.trans e50, by rw [h27'], by rw [h19', h19]⟩,
      by rw [h8']; exact hob, by rw [h9']; exact e28'.trans e28, ⟨pos, by rw [h23', hptr], by rw [h26', hleft],
      hpos, by rw [hlen, show nph - (acc.length + 1) = nph - acc.length - 1 by omega]; exact hT⟩, hhp⟩,
      by rw [h23']; exact hmu⟩
  · have he : acc.length + 1 = nph := ofNat_inj (by omega) hn64 (by rw [← ek1, hc, h21])
    refine h400 h b bbs bst (bop ++ bpa) nph (acc ++ [ph]) lv r' _ ⟨hhd r' h2' h20', ⟨by rw [h24', h24],
      by rw [h25', h24', h25], by rw [h22', e30]; exact hst⟩, ⟨by rw [hlen, he], by rw [h21', h21],
      by rw [h27']; exact e50'.trans e50⟩, by rw [h8']; exact hob, ⟨pos, by rw [h26', hleft], hpos, ?_⟩, hhp⟩
    rw [show nph - acc.length - 1 = 0 by omega] at hT
    exact hT

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- **Labels 384 to 399** from `X384`: the phase's header stored, on to `M3P` at the next phase or to `X400`. -/
theorem seg384 (hO : Ok V L need) (h400 : K400 V) {N : Nat} (h173 : K173b V N) {h : Head}
    {b : Model.BytecodeRust} {bbs bst bop bpa lv : List Hole} {nph : Nat} {acc : List (List Opening)}
    {ph : List Opening} {r : Reg → Word} {M : MachineState}
    (hX : X384 V.env V.words V.R0 V.m0 lv r M h b bbs bst bop bpa nph acc ph) (hmu : MuLe V (r .x23) 0 N) :
    At V 768 r M := by
  have hfr := hX.hd.fr
  have h2 : r .x2 = V.sp := hfr.sp
  have h20 := hfr.alloc
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hWs : WindowsH V.env V.top M := hO.fx.win.after hfr.code
  have hlt := hX.phase.1
  obtain ⟨-, hov⟩ := outer_blk hX.outer (by decide) (by omega)
  simp only [GenF.Layouts.Vec.byteSize] at hov
  have hk59 : 24 * acc.length < 2 ^ 64 := by omega
  have e20 : M.getMem (V.sp + 32#64) = BitVec.ofNat 64 acc.length := hX.phase.2.1
  obtain ⟨⟨eA, hA1, hA2, hA3⟩, -⟩ := store384 (A := r .x8 + BitVec.ofNat 64 (24 * acc.length)) hO hX rfl
  have eS : r .x8 + (M.getMem (V.sp + 32#64) <<< 4 + M.getMem (V.sp + 32#64) <<< 3) =
      r .x8 + BitVec.ofNat 64 (24 * acc.length) := by rw [e20, shl24 hk59]
  have e8 : (r .x8 + BitVec.ofNat 64 (24 * acc.length) + 8#64).toNat =
      (r .x8 + BitVec.ofNat 64 (24 * acc.length)).toNat + 8 := toNat_add_ofNat (k := 8) (by omega)
  have e16 : (r .x8 + BitVec.ofNat 64 (24 * acc.length) + 16#64).toNat =
      (r .x8 + BitVec.ofNat 64 (24 * acc.length)).toNat + 16 := toNat_add_ofNat (k := 16) (by omega)
  have hR := And.intro h2 h20
  unfold At
  rv_introT hR
  rv_symTH hp stop [346, 800] with [hL] using []
  all_goals first
    | exact hfr.static
    | (with_reducible show RiscvZkvm.Rv64.noCodeAt _ _ _ = true
       refine WindowsH.noCodeAt_of_code hWs (by simp only [code_setMem']) ?_ (by decide)
       rw [inWindow_iff]; simp only [eS, e8, e16]; omega)
    | (rw [inWindow_iff]; simp only [eS, e8, e16]; omega)
    | (simp only [eS, e8, e16]; omega)
    | skip
  · exact (fin384 hO h400 h173 hX hmu rfl rfl rfl _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x19 ..)
      (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..)
      (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)).1 hc
  · exact (fin384 hO h400 h173 hX hmu rfl rfl rfl _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x19 ..)
      (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..)
      (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)).2 hc

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Main.seg384' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg384

end Rv64mc.ProofF.Main
