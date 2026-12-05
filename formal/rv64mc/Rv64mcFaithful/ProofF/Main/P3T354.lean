/-
  Rv64mcFaithful.ProofF.Main.P3T354

  **A path's end** (labels 354 to 375), from `X354`: the path's `MerklePath` (its leaf's header, its siblings'
  header, its leaf index) stored at slot `i` of the paths' buffer (pointer at `0x48`), the count raised, the reader and
  the stream's capacity moved back into `s1`, `s6` and `s9`; on to `M3Q` at the next path (374 back to 202), or past
  the phase's last path to `X384` and the phase's end.

  ## Main results

  * `store354`: the stores' effect
  * `seg354`: `X354` is total from 354, given the heads below its measure and `K400`
-/

import Rv64mcFaithful.ProofF.Main.P3TDefs
import Rv64mcFaithful.ProofF.Main.P3Phase

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
  LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Rv64mc.MainDecode
open Rv64mc.ProofF.Main.Cut
open Rv64mc.GenF.Main (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

/-- **The path stores at 362 to 369**: path `i`'s `MerklePath` written at its slot `A` of the paths' buffer; the frame,
the stream, the outer buffer and the heap kept, the paths' buffer grown by the path. -/
theorem store354 (hO : Ok V L need) {h : Head} {b : Model.BytecodeRust} {bbs bst bop bpa bl bsb lv : List Hole}
    {nph npa : Nat} {q : Loop} {idx : Nat} {leaf : List K} {path : List Digest} {r : Reg → Word} {M : MachineState}
    {A v6 : Word} (hX : X354 V.env V.words V.R0 V.m0 lv r M h b bbs bst bop bpa bl bsb nph npa q idx leaf path)
    (hA : A = M.getMem (sl V.R0 0x48) + BitVec.ofNat 64 (56 * q.pacc.length)) (hv6 : v6 = BitVec.ofNat 64 idx) :
    (A.toNat = (M.getMem (sl V.R0 0x48)).toNat + 56 * q.pacc.length ∧ 0x20000000 ≤ A.toNat ∧
      A.toNat + 56 ≤ 0x78000000 ∧ A.toNat % 8 = 0) ∧
    (∀ regs : Reg → Word, regs .x2 = V.sp → regs .x20 = allocW V.env →
      Hd V.env V.words V.R0 V.m0 regs (st354 M A (r .x18) (r .x29) (r .x11) (r .x10) (r .x25) v6) h.bytecode
        h.publicInput b bbs) ∧
    (∀ o, o < 0x1a0 → (st354 M A (r .x18) (r .x29) (r .x11) (r .x10) (r .x25) v6).getMem (sl V.R0 o) =
      M.getMem (sl V.R0 o)) ∧
    BufPre GenF.Layouts.E.byteSize (fun M a e eb => EAtH M a (limbsW e) ∧ eb = [])
      (st354 M A (r .x18) (r .x29) (r .x11) (r .x10) (r .x25) v6) (M.getMem (sl V.R0 0x30)) h.stream.length
      h.stream bst ∧
    BufPre GenF.Layouts.Vec.byteSize PhaseAtH (st354 M A (r .x18) (r .x29) (r .x11) (r .x10) (r .x25) v6) (r .x8)
      nph q.acc bop ∧
    BufPre GenF.Layouts.MerklePath.byteSize PathAtH (st354 M A (r .x18) (r .x29) (r .x11) (r .x10) (r .x25) v6)
      (M.getMem (sl V.R0 0x48)) npa (q.push idx leaf path).pacc (bpa ++ (bl ++ bsb)) ∧
    HeapM V.env lv (st354 M A (r .x18) (r .x29) (r .x11) (r .x10) (r .x25) v6)
      (bbs ++ bst ++ bop ++ (bpa ++ (bl ++ bsb))) (pathsSpent h nph npa q + vecBytes leaf.length 8 +
        vecBytes path.length 32) := by
  obtain ⟨⟨hd, -, ⟨-, -, hst⟩, -, hout, ⟨-, hlt, hpa⟩, -⟩, -, ⟨h18, hlf⟩, ⟨h25, h11, hsb⟩, -, -, hheap⟩ := hX
  have hfr := hd.fr
  have hw := hO.win
  unfold WinFacts at hw
  have hfrn := hO.frn
  have hi := hO.img
  unfold ImgFacts at hi
  set P := M.getMem (sl V.R0 0x48) with hP
  obtain ⟨hbP, hov⟩ := outer_blk hpa (by decide) (by omega)
  set blkP : Hole := ⟨P.toNat, alignSize (GenF.Layouts.MerklePath.byteSize * npa)⟩ with hblkP
  have hown : blkP ∈ bbs ++ bst ++ bop ++ bpa ++ bl ++ bsb := by simp [hbP]
  have hOH := hheap.heap _ hown
  rw [hblkP] at hOH
  unfold InHeapB at hOH
  dsimp only at hOH
  have hsz := le_alignSize (GenF.Layouts.MerklePath.byteSize * npa)
  simp only [GenF.Layouts.MerklePath.byteSize] at hsz hov hOH
  have hk : 56 * q.pacc.length + 56 ≤ 56 * npa := by omega
  have eA : A.toNat = P.toNat + 56 * q.pacc.length := by rw [hA, toNat_add_ofNat (by omega)]
  have e8 : (A + 8#64).toNat = P.toNat + 56 * q.pacc.length + 8 := by rw [toNat_add_ofNat (k := 8) (by omega), eA]
  have e16 : (A + 16#64).toNat = P.toNat + 56 * q.pacc.length + 16 := by
    rw [toNat_add_ofNat (k := 16) (by omega), eA]
  have e24 : (A + 24#64).toNat = P.toNat + 56 * q.pacc.length + 24 := by
    rw [toNat_add_ofNat (k := 24) (by omega), eA]
  have e32 : (A + 32#64).toNat = P.toNat + 56 * q.pacc.length + 32 := by
    rw [toNat_add_ofNat (k := 32) (by omega), eA]
  have e40 : (A + 40#64).toNat = P.toNat + 56 * q.pacc.length + 40 := by
    rw [toNat_add_ofNat (k := 40) (by omega), eA]
  have e48 : (A + 48#64).toNat = P.toNat + 56 * q.pacc.length + 48 := by
    rw [toNat_add_ofNat (k := 48) (by omega), eA]
  set W : Word → Prop := fun a => a = A ∨ a = A + 8#64 ∨ a = A + 16#64 ∨ a = A + 24#64 ∨ a = A + 32#64 ∨
    a = A + 40#64 ∨ a = A + 48#64 with hWd
  have hin : ∀ a : Word, W a → blkP.Mem a.toNat ∧ P.toNat + 56 * q.pacc.length ≤ a.toNat ∧
      a.toNat < P.toNat + 56 * q.pacc.length + 56 := by
    rintro a (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp only [hblkP, Hole.Mem, Hole.stop, eA, e8, e16, e24, e32, e40, e48, GenF.Layouts.MerklePath.byteSize] <;>
      omega
  set M' := st354 M A (r .x18) (r .x29) (r .x11) (r .x10) (r .x25) v6 with hM'
  have hf : FrameW W M M' := by
    intro a ha
    simp only [hWd, not_or] at ha
    rw [hM', MachineState.getMem_setMem_ne ha.2.2.2.2.2.2, MachineState.getMem_setMem_ne ha.2.2.2.2.2.1,
      MachineState.getMem_setMem_ne ha.2.2.2.2.1, MachineState.getMem_setMem_ne ha.2.2.2.1,
      MachineState.getMem_setMem_ne ha.2.2.1, MachineState.getMem_setMem_ne ha.2.1,
      MachineState.getMem_setMem_ne ha.1]
  have hnO : ∀ x ∈ bbs ++ bst ++ bop ++ bpa ++ bl ++ bsb, x ≠ blkP → ∀ a : Word, W a → ¬ x.Mem a.toNat :=
    fun x hx hne a ha => Rv64mc.ProofF.Main.HeapM.notMem hheap hx hown hne (hin a ha).1
  have hagO : ∀ x ∈ bbs ++ bst ++ bop ++ bpa ++ bl ++ bsb, x ≠ blkP →
      Agree M M' (x.addr / 8 * 8) (x.addr + x.size) :=
    fun x hx hne => fun y h1 h2 => hf y fun hy => by
      have hxH := hheap.heap x hx
      unfold InHeapB at hxH
      exact hnO x hx hne y hy (by unfold Hole.Mem Hole.stop; omega)
  have hnd := hheap.nodup
  have hpre : ∀ x ∈ bbs ++ bst ++ bop, x ≠ blkP := fun x hx =>
    ne_own (l1 := bbs ++ bst ++ bop) (l2 := bpa)
      (hnd.sublist ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))) hx hbP
  have hpost : ∀ x ∈ bl ++ bsb, x ≠ blkP := fun x hx e =>
    ne_own (l1 := bpa) (l2 := bl ++ bsb)
      (hnd.sublist (by
        simpa only [List.append_assoc, List.append_nil] using
          (List.infix_append (bbs ++ bst ++ bop) (bpa ++ (bl ++ bsb)) []).sublist))
      hbP hx e.symm
  have hal : ∀ x ∈ bbs ++ bst ++ bop ++ bpa ++ bl ++ bsb, x.addr % 8 = 0 := fun x hx => (hheap.heap x hx).2.2
  have hslot : ∀ o, o < 0x1a0 → ¬ W (sl V.R0 o) := fun o ho hs => by
    have := (hin _ hs).1
    simp only [hblkP, Hole.Mem, Hole.stop, GenF.Layouts.MerklePath.byteSize] at this
    rw [hO.sl_toNat ho] at this
    omega
  refine ⟨⟨eA, by omega, by omega, by omega⟩, fun regs h2' h20' => ?_, fun o ho => hf _ (hslot o ho), ?_, ?_, ?_,
    ?_⟩
  · refine hO.hd_keep hd (fun x hx => hheap.heap x (by simp [hx])) hf (fun a ha => ?_)
      (by simp only [hM', code_setMem']) (h2'.trans hfr.sp.symm) (h20'.trans hfr.alloc.symm)
    have := (hin a ha).1
    simp only [hblkP, Hole.Mem, Hole.stop, GenF.Layouts.MerklePath.byteSize] at this
    exact ⟨by unfold MW; omega, by omega, fun x hx => hnO x (by simp [hx]) (hpre x (by simp [hx])) a ha⟩
  · exact BufPre.keep (fun M M' p x eb ⟨he, heb⟩ hp hk' _ => ⟨EAtH.keep (fun y h1 h2 => hk' y h1
      (by simpa [GenF.Layouts.E.byteSize] using h2)) he (by simp only [GenF.Layouts.E.byteSize] at hp; omega), heb⟩)
      hst hf fun a ha x hx => hnO x (by simp [hx]) (hpre x (by simp [hx])) a ha
  · exact BufPre.keepW hout (by decide) (by decide) (fun x hx => hal x (by simp [hx]))
      (hnd.sublist (by
        simpa only [List.append_assoc, List.append_nil] using
          (List.infix_append (bbs ++ bst) bop (bpa ++ bl ++ bsb)).sublist))
      hf (fun a ha x hx => hnO x (by simp [hx]) (hpre x (by simp [hx])) a ha)
      (fun p x eb _ h1 h2 h3 he => phaseAt_el p x eb h1 h2 h3 he)
  · -- the paths' buffer grown by the path
    have hgrow := BufPre.agree (M' := M') hpa (by decide) (by decide) hOH.2.2
      (hnd.sublist (by
        simpa only [List.append_assoc, List.append_nil] using
          (List.infix_append (bbs ++ bst ++ bop) bpa (bl ++ bsb)).sublist))
      (fun y h1 h2 => hf y fun hy => by
        have := (hin y hy).2.1; simp only [GenF.Layouts.MerklePath.byteSize] at h2; omega)
      (fun x hx hne => hagO x (by simp [hx]) hne)
      (fun p x eb hal h1 h2 h3 he => pathAt_el p x eb hal h1 h2 h3 he)
    refine BufPre.snoc hgrow hlt ?_
    rw [show P + BitVec.ofNat 64 (GenF.Layouts.MerklePath.byteSize * q.pacc.length) = A from hA.symm]
    have hWl : ∀ a, W a → ∀ x ∈ bl, ¬ x.Mem a.toNat := fun a ha x hx =>
      hnO x (by simp [hx]) (hpost x (by simp [hx])) a ha
    have hWs : ∀ a, W a → ∀ x ∈ bsb, ¬ x.Mem a.toNat := fun a ha x hx =>
      hnO x (by simp [hx]) (hpost x (by simp [hx])) a ha
    refine pathAt_of (o := ⟨idx, leaf, path⟩)
      (LeafAt.keepW hlf (fun x hx => hal x (by simp [hx]))
        (hnd.sublist (by
          simpa only [List.append_assoc, List.append_nil] using
            (List.infix_append (bbs ++ bst ++ bop ++ bpa) bl bsb).sublist))
        hf hWl)
      (SibsAt.keepW hsb (fun x hx => hal x (by simp [hx]))
        (hnd.sublist (by
          simpa only [List.append_assoc, List.append_nil] using
            (List.infix_append (bbs ++ bst ++ bop ++ bpa ++ bl) bsb []).sublist))
        hf hWs) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      rw [hM'] <;>
      simp (disch := (simp only [eA, e8, e16, e24, e32, e40, e48]; omega)) only [st354, st6, getMem_setMem_toNat,
        MachineState.getMem_setMem_eq]
    · exact h18
    · exact h18
    · exact h11.trans h25
    · exact h25
    · exact hv6
  · rw [show bbs ++ bst ++ bop ++ (bpa ++ (bl ++ bsb)) = bbs ++ bst ++ bop ++ bpa ++ bl ++ bsb by simp]
    refine Rv64mc.ProofF.Main.HeapM.keep hheap hf fun a ha => ?_
    have := (hin a ha).1
    simp only [hblkP, Hole.Mem, Hole.stop, GenF.Layouts.MerklePath.byteSize] at this
    exact ⟨by omega, Or.inr ⟨blkP, hown, (hin a ha).1⟩⟩

/-- `56 k` as the code computes it, for `k` within the paths' bound. -/
theorem shl56 {k : Nat} (hk : k ≤ 0x0249249249249249) :
    BitVec.ofNat 64 k <<< 6 - BitVec.ofNat 64 k <<< 3 = BitVec.ofNat 64 (56 * k) := by
  have h : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [size56 (by rw [h]; exact hk), h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **After the stores, on to the next path or past the phase's last** (labels 370 to 375). -/
theorem fin354 (hO : Ok V L need) (h400 : K400 V) {N : Nat} (ih : ∀ m < N, HeadsB V m) {h : Head}
    {b : Model.BytecodeRust} {bbs bst bop bpa bl bsb lv : List Hole} {nph npa : Nat} {q : Loop} {idx : Nat}
    {leaf : List K} {path : List Digest} {r : Reg → Word} {M : MachineState}
    (hX : X354 V.env V.words V.R0 V.m0 lv r M h b bbs bst bop bpa bl bsb nph npa q idx leaf path)
    (hmu : MuLe V (r .x23) 2 N) {A v6 : Word}
    (hA : A = M.getMem (sl V.R0 0x48) + BitVec.ofNat 64 (56 * q.pacc.length)) (hv6 : v6 = BitVec.ofNat 64 idx)
    (r' : Reg → Word) (h2' : r' .x2 = V.sp) (h20' : r' .x20 = allocW V.env) (h8' : r' .x8 = r .x8)
    (h9' : r' .x9 = r .x23) (h10' : r' .x10 = M.getMem (V.sp + 64#64) + 1#64) (h19' : r' .x19 = 1#64)
    (h21' : r' .x21 = r .x21) (h22' : r' .x22 = r .x26) (h23' : r' .x23 = r .x23) (h24' : r' .x24 = r .x24)
    (h25' : r' .x25 = (st354 M A (r .x18) (r .x29) (r .x11) (r .x10) (r .x25) v6).getMem (V.sp + 16#64))
    (h26' : r' .x26 = r .x26) (h27' : r' .x27 = r .x27) :
    (¬ M.getMem (V.sp + 64#64) + 1#64 = r .x27 →
      At V 404 r' (st354 M A (r .x18) (r .x29) (r .x11) (r .x10) (r .x25) v6)) ∧
    (M.getMem (V.sp + 64#64) + 1#64 = r .x27 →
      At V 768 r' (st354 M A (r .x18) (r .x29) (r .x11) (r .x10) (r .x25) v6)) := by
  have hX' := hX
  obtain ⟨⟨hd, hhead, ⟨hs24, hs10, -⟩, ⟨hph1, hph2, hph3, hph4, hph5⟩, -, ⟨hp18, hlt, -⟩, hb28⟩,
    ⟨e40, hix, -⟩, -, -, hnpa, ⟨pos, hptr, hleft, hpos, hT⟩, -⟩ := hX
  have hfr := hd.fr
  have hlen : V.words.length < 2 ^ 24 := hfr.len
  obtain ⟨⟨eA, -, hA2, -⟩, hhd, hsl, hst, hob, hpb, hhp⟩ := store354 hO hX' hA hv6
  have e40' : M.getMem (V.sp + 64#64) = BitVec.ofNat 64 q.pacc.length := e40
  have hn64 : npa < 2 ^ 64 := by
    obtain ⟨-, -, -, hcap, -⟩ := hX'.pq.paths.2.2; exact hcap
  have hi1 : M.getMem (V.sp + 64#64) + 1#64 = BitVec.ofNat 64 (q.pacc.length + 1) := by
    rw [e40']; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hmu0 := hmu pos hpos hptr
  have e25 : r' .x25 = BitVec.ofNat 64 h.stream.length := by rw [h25']; exact (hsl 0x10 (by decide)).trans hs10
  have hpush : (q.push idx leaf path).pacc = q.pacc ++ [⟨idx, leaf, path⟩] := rfl
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have hne : q.pacc.length + 1 ≠ npa := fun e => hc (by rw [hi1, hnpa, e])
    have hm : 4 * (V.words.length - pos) + 1 < N := by omega
    refine (ih _ hm).2.1 h b bbs bst bop (bpa ++ (bl ++ bsb)) nph npa (q.push idx leaf path) lv r' _
      ⟨⟨⟨hhd r' h2' h20', hhead, ⟨h24'.trans hs24, (hsl 0x10 (by decide)).trans hs10,
        by rw [hsl 0x30 (by decide)]; exact hst⟩, ⟨hph1, (hsl 0x20 (by decide)).trans hph2, h21'.trans hph3,
        (hsl 0x50 (by decide)).trans hph4, hph5⟩, by rw [h8']; exact hob,
        ⟨(hsl 0x18 (by decide)).trans hp18, by rw [hpush]; simp; omega, by rw [hsl 0x48 (by decide)]; exact hpb⟩,
        (hsl 0x28 (by decide)).trans hb28⟩, ⟨by rw [h10', hi1, hpush]; simp, h27'.trans hnpa, h19',
        by simp only [Loop.push, List.length_append, List.length_singleton]; omega⟩,
        ⟨pos, h9'.trans hptr, h22'.trans hleft, hpos, hT⟩, ?_⟩, ?_⟩
    · rw [pathsSpent_push']; simpa [pathBytes, Nat.add_assoc] using hhp
    · rw [h9', hptr]; exact muLe_of hlen hpos
  · have he : q.pacc.length + 1 = npa := ofNat_inj (by omega) hn64 (by rw [← hi1, hc, hnpa])
    have hq0 : q.paths = 0 := by omega
    have hm : 4 * (V.words.length - pos) < N := by omega
    have hl : (q.pacc ++ [(⟨idx, leaf, path⟩ : Opening)]).length = npa := by simp; omega
    have hTn := hT.next (s' := .phase q.head q.phases (q.acc ++ [q.pacc ++ [⟨idx, leaf, path⟩]]))
      (r' := V.words.drop pos)
      (by unfold MainDecode.step; simp [Loop.push, hq0])
    rw [hhead, show q.phases = nph - q.acc.length - 1 by omega] at hTn
    refine seg384 hO h400 (ih _ hm).1 (lv := lv) (acc := q.acc) (ph := q.pacc ++ [⟨idx, leaf, path⟩])
      ⟨hhd r' h2' h20', ⟨h24'.trans hs24, e25.trans (h24'.trans hs24).symm, by rw [hsl 0x30 (by decide)]; exact hst⟩,
        ⟨hph1, (hsl 0x20 (by decide)).trans hph2, h21'.trans hph3, (hsl 0x50 (by decide)).trans hph4, h19'⟩,
        by rw [h8']; exact hob, ⟨by rw [hsl 0x18 (by decide), hp18, hl], by rw [h27', hnpa, hl], by
          rw [hsl 0x48 (by decide), hl]; exact hpb⟩, (hsl 0x28 (by decide)).trans hb28,
        ⟨pos, h23'.trans hptr, h26'.trans hleft, hpos, hTn⟩, ?_⟩ ?_
    · have := phasesSpent_snoc' h nph (q.push idx leaf path)
      rw [hpush, hl, pathsSpent_push'] at this
      rw [show q.acc = (q.push idx leaf path).acc from rfl, this]
      simpa [pathBytes, Nat.add_assoc] using hhp
    · rw [h23', hptr]; exact muLe_of hlen hpos

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- **Labels 354 to 375** from `X354` at measure `N`: the path stored, on to `M3Q` at the next path or to `X384`. -/
theorem seg354 (hO : Ok V L need) (h400 : K400 V) (N : Nat) (ih : ∀ m < N, HeadsB V m) {h : Head}
    {b : Model.BytecodeRust} {bbs bst bop bpa bl bsb lv : List Hole} {nph npa : Nat} {q : Loop} {idx : Nat}
    {leaf : List K} {path : List Digest} {r : Reg → Word} {M : MachineState}
    (hX : X354 V.env V.words V.R0 V.m0 lv r M h b bbs bst bop bpa bl bsb nph npa q idx leaf path)
    (hmu : MuLe V (r .x23) 2 N) : At V 708 r M := by
  have hfr := hX.pq.hd.fr
  have h2 : r .x2 = V.sp := hfr.sp
  have h20 := hfr.alloc
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hWs : WindowsH V.env V.top M := hO.fx.win.after hfr.code
  have hw := hO.win
  unfold WinFacts at hw
  have hfrn := hO.frn
  have e40 : M.getMem (V.sp + 64#64) = BitVec.ofNat 64 q.pacc.length := hX.ix.1
  obtain ⟨eA, hA1, hA2, hA3⟩ := (store354 (A := M.getMem (sl V.R0 0x48) + BitVec.ofNat 64 (56 * q.pacc.length))
    (v6 := BitVec.ofNat 64 idx) hO hX rfl rfl).1
  have eS : M.getMem (V.sp + 72#64) + (M.getMem (V.sp + 64#64) <<< 6 - M.getMem (V.sp + 64#64) <<< 3) =
      M.getMem (sl V.R0 0x48) + BitVec.ofNat 64 (56 * q.pacc.length) := by
    rw [e40, shl56 (by omega)]
  have ek : ∀ k, k ≤ 48 → (M.getMem (sl V.R0 0x48) + BitVec.ofNat 64 (56 * q.pacc.length) +
      BitVec.ofNat 64 k).toNat = (M.getMem (sl V.R0 0x48) + BitVec.ofNat 64 (56 * q.pacc.length)).toNat + k :=
    fun k hk => toNat_add_ofNat (by omega)
  have e8 := ek 8 (by decide)
  have e16 := ek 16 (by decide)
  have e24 := ek 24 (by decide)
  have e32 := ek 32 (by decide)
  have e40' := ek 40 (by decide)
  have e48 := ek 48 (by decide)
  have hsp56 : (V.sp + 56#64).toNat = V.sp.toNat + 56 := hO.sl_toNat (o := 56) (by decide)
  have hv6 : (st6 M (M.getMem (V.sp + 72#64) + (M.getMem (V.sp + 64#64) <<< 6 - M.getMem (V.sp + 64#64) <<< 3))
      (r .x18) (r .x29) (r .x11) (r .x10) (r .x25)).getMem (V.sp + 56#64) = BitVec.ofNat 64 idx := by
    rw [eS]
    simp (disch := (simp only [hsp56, e8, e16, e24, e32, e40']; omega)) only [st6, getMem_setMem_toNat]
    exact hX.ix.2.2
  have hR := And.intro h2 h20
  unfold At
  rv_introT hR
  rv_symTH hp stop [404, 768] with [hL] using []
  all_goals first
    | exact hfr.static
    | (with_reducible show RiscvZkvm.Rv64.noCodeAt _ _ _ = true
       refine WindowsH.noCodeAt_of_code hWs (by simp only [code_setMem']) ?_ (by decide)
       rw [inWindow_iff]; simp only [eS, e8, e16, e24, e32, e40', e48]; omega)
    | (rw [inWindow_iff]; simp only [eS, e8, e16, e24, e32, e40', e48]; omega)
    | (simp only [eS, e8, e16, e24, e32, e40', e48]; omega)
    | skip
  · exact (fin354 hO h400 ih hX hmu eS hv6 _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x8 ..)
      (Tactic.rf_get_x9 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)).1 hc
  · exact (fin354 hO h400 ih hX hmu eS hv6 _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x8 ..)
      (Tactic.rf_get_x9 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)).2 hc

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Main.seg354' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg354

end Rv64mc.ProofF.Main
