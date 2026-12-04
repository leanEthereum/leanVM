/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Counted.End

  **From the last cut before the pushes to the pushes** (label 130, pc 260): the `Flushes`' header and its blocks are
  as at entry at any `Cut` (`hdrC_keep`, `liveC_keep`), so the push's and the pull's `Vec`s are read from the entry's
  precondition, and `Cut` with the `Flushes`' buffers and the two new `Vec<Form>`s' blocks gives `at130`'s
  hypotheses (`at260`).

  ## Main results

  * `hdrC_keep`, `liveC_keep`, `at260`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Counted.Push
import Rv64mcFaithful.ProofF.Layout.Flushes.Counted.Calls

namespace Rv64mc.ProofF.Layout.Counted

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout (InBlocks addN)
open Rv64mc.ProofF.Layout.StateDerived (Ent At HA Img blk_img apartB)
open Rv64mc.GenF.Verifier.Layout.Flushes.Counted (Link tmpl)

variable {V : Ent} {L : Link} {nK nD nC nG : Nat} {A : Args}

section Keep

variable {D : Nat} {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}

/-- **A word of a block of the entry other than `counter`'s is as at entry** at a cut before the pushes. -/
theorem liveC_keep (hO : Ok V L nK nD nC nG A) (hB : Cut V A.cbs D B r M g lv) {b : Hole} (hb : b ∈ V.live)
    (hbc : b ∉ A.cbs) {y : Word} (hm : b.Mem y.toNat) : M.getMem y = V.m0.getMem y := by
  have hI := hO.toImg
  have hf := hO.fr
  have hss := V.env.stat_le_stack
  have hh := hI.live_heap hb
  simp only [Hole.Mem, Hole.stop] at hm hh
  refine hB.frame _ fun h => ?_
  rcases h with h | h | h | ⟨-, -, hp⟩
  · omega
  · exact h
  · rw [hO.hae] at h; simp only [AllocEnv.image] at h; omega
  · exact hp ⟨b, hb, hbc, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **A word of the `Flushes`' header is as at entry** at a cut before the pushes. -/
theorem hdrC_keep (hO : Ok V L nK nD nC nG A) (hB : Cut V A.cbs D B r M g lv) {k : Nat} (hk : k < 48) :
    M.getMem (V.R0 .x10 + BitVec.ofNat 64 k) = V.m0.getMem (V.R0 .x10 + BitVec.ofNat 64 k) := by
  have hI := hO.toImg
  have ha48 := hI.a48
  have hf := hO.fr
  have hss := V.env.stat_le_stack
  have e : (V.R0 .x10 + BitVec.ofNat 64 k).toNat = (V.R0 .x10).toNat + k := toNat_add_ofNat (by omega)
  have hh := hI.hdr
  simp only [GenF.Layouts.Flushes.byteSize] at hh
  rcases hh.2 with ⟨h1, -⟩ | ⟨c, hc, hco, h1, h3⟩
  · refine hB.frame _ fun h => ?_
    have := hI.stk
    rcases h with h | h | h | ⟨-, h, -⟩
    · omega
    · exact h
    · rw [hO.hae] at h hss; simp only [AllocEnv.image] at h hss; omega
    · rw [hO.hae] at h; simp only [AllocEnv.image] at h; omega
  · have hcc : c ∉ A.cbs := fun h => hco (by rw [hO.pre.1]; exact List.mem_append_right _ h)
    exact liveC_keep hO hB hc hcc (by simp only [Hole.Mem, Hole.stop] at h3 ⊢; omega)

/-- **A header word as `memNat` of the entry's memory.** -/
theorem hdrC_nat (hO : Ok V L nK nD nC nG A) (hB : Cut V A.cbs D B r M g lv) {k : Nat} (hk : k < 48) :
    memNat V.m0 ((V.R0 .x10).toNat + k) = (M.getMem (V.R0 .x10 + BitVec.ofNat 64 k)).toNat := by
  have ha48 := hO.toImg.a48
  have e : (V.R0 .x10 + BitVec.ofNat 64 k).toNat = (V.R0 .x10).toNat + k := toNat_add_ofNat (by omega)
  rw [hdrC_keep hO hB hk, ← e]
  unfold memNat
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

end Keep

/-- **The last cut before the pushes** (label 130): from `Cut` whose blocks are the `Flushes`' buffers and the new
blocks of the two `Vec<Form>`s at `sp` and `sp + 0x18`, `at130`. -/
theorem at260 (hO : Ok V L nK nD nC nG A) {D : Nat} {B e1b e2b : List Hole} {r : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} (hB : Cut V A.cbs D B r M g lv)
    (hBp : B.Perm (flushesBufs V.m0 (V.R0 .x10).toNat ++ (e1b ++ e2b)))
    (hlv : ∀ b ∈ V.live, b ∉ A.cbs → b ∈ lv)
    (hD : D + pushP A.f.push.length + pushP A.f.pull.length ≤ PK V A) (h8 : r .x8 = V.R0 .x10)
    (he1 : SlotV V M 0 (A.pre ++ [A.counter] ++ A.suffix) e1b)
    (he2 : SlotV V M 24 (A.pre ++ [colRust (cntC V) 0] ++ A.suffix) e2b) :
    At V 260 r M := by
  have hI := hO.toImg
  have hH := hB.heap
  obtain ⟨hown, hndo, ⟨-, ⟨bs, ⟨bp, bq, hpush0, hpull0, rfl⟩, hbsp⟩, hKe⟩, -⟩ := hO.pre
  have hndo' := hndo
  rw [hown] at hndo'
  have hdis := List.nodup_append.1 hndo'
  have hown' := hI.own_sub
  have hbl : ∀ b ∈ bp ++ bq, b ∈ V.live ∧ b ∉ A.cbs := fun b hb => by
    rcases List.mem_append.1 (hbsp.subset hb) with h | h
    · exact ⟨hown' b (by rw [hown]; exact List.mem_append_left _ h), fun hc => hdis.2.2 b h b hc rfl⟩
    · exact ⟨(hKe b h).1, fun hc => (hKe b h).2.1 (by rw [hown]; exact List.mem_append_right _ hc)⟩
  have hpush1 : FormVecsAtH M (V.R0 .x10 + BitVec.ofNat 64 0) A.f.push bp :=
    Multilinear.ExtendClaims.formVecs_move hpush0
      (fun o ho _ => by simp only [addN]; exact hdrC_keep hO hB (k := 0 + o) (by omega))
      (fun y ⟨b, hb, hm⟩ => liveC_keep hO hB (hbl b (List.mem_append_left _ hb)).1
        (hbl b (List.mem_append_left _ hb)).2 hm)
  have hpull1 : FormVecsAtH M (V.R0 .x10 + BitVec.ofNat 64 24) A.f.pull bq :=
    Multilinear.ExtendClaims.formVecs_move hpull0
      (fun o ho _ => by simp only [addN]; exact hdrC_keep hO hB (k := 24 + o) (by omega))
      (fun y ⟨b, hb, hm⟩ => liveC_keep hO hB (hbl b (List.mem_append_right _ hb)).1
        (hbl b (List.mem_append_right _ hb)).2 hm)
  obtain ⟨cap1, ptr1, P1, E1, hc1, hp1, -, -, hcap1, -, hb1, -, -, rfl⟩ := id hpush1
  obtain ⟨cap2, ptr2, P2, E2, hc2, hp2, -, -, hcap2, -, hb2, -, -, rfl⟩ := id hpull1
  have hc1' : M.getMem (V.R0 .x10 + BitVec.ofNat 64 0) = BitVec.ofNat 64 cap1 := by rw [← hc1, addN]; rfl
  have hp1' : M.getMem (V.R0 .x10 + BitVec.ofNat 64 (0 + 8)) = ptr1 := by rw [← hp1, addN]
  have hc2' : M.getMem (V.R0 .x10 + BitVec.ofNat 64 24) = BitVec.ofNat 64 cap2 := by rw [← hc2, addN]; rfl
  have hp2' : M.getMem (V.R0 .x10 + BitVec.ofNat 64 (24 + 8)) = ptr2 := by rw [← hp2, addN]
  have hp1'' : M.getMem (V.R0 .x10 + BitVec.ofNat 64 8) = ptr1 := hp1'
  have hp2'' : M.getMem (V.R0 .x10 + BitVec.ofNat 64 32) = ptr2 := hp2'
  have hFB : flushesBufs V.m0 (V.R0 .x10).toNat = P1 ++ P2 := by
    show oldBlocks (memNat V.m0 ((V.R0 .x10).toNat + 0)) (memNat V.m0 ((V.R0 .x10).toNat + 8)) 24 ++
      oldBlocks (memNat V.m0 ((V.R0 .x10).toNat + 24)) (memNat V.m0 ((V.R0 .x10).toNat + 32)) 24 = _
    rw [hdrC_nat hO hB (by omega), hdrC_nat hO hB (by omega), hdrC_nat hO hB (by omega),
      hdrC_nat hO hB (by omega), hc1', hp1'', hc2', hp2'', BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hcap1, Nat.mod_eq_of_lt hcap2, ← BufH.eq_oldBlocks (by decide) hb1,
      ← BufH.eq_oldBlocks (by decide) hb2]
  have hE : (E1.flatten ++ E2.flatten).Perm A.ebs := by
    have h := hbsp
    rw [hFB, List.perm_iff_count] at h
    rw [List.perm_iff_count]
    intro x
    have := h x
    simp only [List.count_append] at this ⊢
    omega
  have hndB := (List.nodup_append.1 (hH.2.1.nodup_iff.1 (Rv64mc.ProofF.Heap.canon_nodup hH.1.1.2.2.1))).1
  have hdB := List.nodup_append.1 (hBp.nodup_iff.1 hndB)
  rw [hFB] at hdB
  have hP : ∀ b ∈ e1b ++ e2b, b ∉ P1 ∧ b ∉ P2 := fun b hb =>
    ⟨fun h => hdB.2.2 b (List.mem_append_left _ h) b hb rfl, fun h => hdB.2.2 b (List.mem_append_right _ h) b hb rfl⟩
  have hNB : ∀ b ∈ e1b ++ e2b, b ∈ B := fun b hb => hBp.symm.subset (List.mem_append_right _ hb)
  have hK : ∀ b, (b ∈ e1b ++ e2b ∨ b ∈ A.ebs) → b ∈ lv ∧ b ∉ P1 ∧ b ∉ P2 ∧
      ((V.R0 .x10).toNat + 48 ≤ b.addr ∨ b.stop ≤ (V.R0 .x10).toNat) := by
    rintro b (hb | hb)
    · exact ⟨hH.memB (hNB b hb), (hP b hb).1, (hP b hb).2, apartB hI hH (hNB b hb)⟩
    · obtain ⟨k1, k2, k3⟩ := hKe b hb
      have hkc : b ∉ A.cbs := fun h => k2 (by rw [hown]; exact List.mem_append_right _ h)
      have hk2 : b ∉ P1 ++ P2 := fun h => k2 (by rw [hown, hFB]; exact List.mem_append_left _ h)
      exact ⟨hlv b k1 hkc, fun h => hk2 (List.mem_append_left _ h), fun h => hk2 (List.mem_append_right _ h), k3⟩
  refine at130 hO ((hB.toPC hO).perm (hBp.trans (by rw [hFB]))) hD h8 hpush1 hc1' hcap1 hp1' hb1 hpull1 hc2'
    hcap2 hp2' hb2 he1 he2 (fun b hb => hK b ?_) (fun b hb => hK b ?_) ?_
  · rcases List.mem_append.1 hb with h | h
    · exact .inr (hE.subset (List.mem_append_left _ h))
    · exact .inl (List.mem_append_left _ h)
  · rcases List.mem_append.1 hb with h | h
    · exact .inr (hE.subset (List.mem_append_right _ h))
    · exact .inl (List.mem_append_right _ h)
  · rw [List.perm_iff_count]
    intro x
    have := (List.perm_iff_count.1 hE) x
    simp only [List.count_append] at this ⊢
    omega

end Rv64mc.ProofF.Layout.Counted
