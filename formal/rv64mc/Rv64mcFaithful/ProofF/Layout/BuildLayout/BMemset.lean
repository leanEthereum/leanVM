/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.BMemset

  **`memset` and the slices of `build_layout`'s `SO` part** (`GSO`): `memset(q, 0, 16 * 158)` on the offsets' new
  block (labels 1047 to 1051) leaves `158` words of `None` there (`oel_zero`), and its write set is the one
  `Frame.allocG` takes (`memset_w`); the blocks' kappas' buffer is the slice `stack_offsets` reads, kept by its
  allocations (`slice_of_bufW`).

  ## Main results

  * `zero_words`, `oel_zero`, `memset_w`, `slice_of_bufW`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.BSO
import Rv64mcFaithful.ProofF.Shared.Lemmas.Bytes
import Rv64mcFaithful.ProofF.Shared.Lemmas.MultilinearArgs

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model

/-- **Doublewords inside a zeroed range** are zero. -/
theorem zero_words {M : MachineState} {d : Word} {n : Nat} (hd : d.toNat % 8 = 0) (hn : d.toNat + n < 2 ^ 64)
    (h : ∀ k, k < n → M.getByte (d + BitVec.ofNat 64 k) = 0#8) {o : Nat} (ho : o % 8 = 0) (hon : o + 8 ≤ n) :
    M.getMem (d + BitVec.ofNat 64 o) = 0#64 :=
  have hdo : (d + BitVec.ofNat 64 o).toNat = d.toNat + o := toNat_add_ofNat (by omega)
  eq_of_forall_extractByte fun t ht => by
    rw [← getByte_aligned (by rw [hdo]; omega) ht, addK_addK, h _ (by omega)]
    simp [extractByte]

/-- **The offsets' buffer zeroed**: `158` entries of `None`. -/
theorem oel_zero {M : MachineState} {q : Word} {bs : List Hole} (hq : q.toNat % 8 = 0)
    (hw : q.toNat + 16 * 158 < 2 ^ 64) (hb : BufH q (16 * 158) bs)
    (h : ∀ k, k < 16 * 158 → M.getByte (q + BitVec.ofNat 64 k) = 0#8) :
    BufW 16 OEl M q 158 (List.replicate 158 none) bs := by
  refine ⟨bs, List.replicate 158 [], by simp, by decide, hw, hb, by simp, fun k hk _ => ?_, by simp⟩
  simp only [List.length_replicate] at hk
  simp only [OEl, List.getElem_replicate, true_and]
  exact zero_words hq hw h (by omega) (by omega)

/-- **`memset`'s write set on a block's first `n ≤ alignSize s` bytes**, from the frame's `sp`: the block and the
stack below `sp`, in `Frame.allocG`'s form. -/
theorem memset_w {env : EnvH} {sp q : Word} {n s : Nat} {P : Word → Prop} {M M' : MachineState}
    (hq : q.toNat % 8 = 0) (hn : n ≤ alignSize s)
    (h : FrameW (StackW env sp fun a => q.toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < q.toNat + n) M M') :
    FrameW (fun a => (q.toNat ≤ a.toNat ∧ a.toNat < q.toNat + alignSize s) ∨ P a ∨
      (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat)) M M' :=
  h.mono fun a ha => by
    rcases ha with h1 | h1
    · exact .inr (.inr h1)
    · exact .inl ⟨by omega, by omega⟩

/-- **A buffer of words in the heap is a slice a callee reads, and an allocating callee keeps.** -/
theorem slice_of_bufW {env : EnvH} {sp ptr : Word} {c : Nat} {xs : List Nat} {bs : List Hole} {M : MachineState}
    {g : LHeap} {lv : List Hole} (hae : env.alloc = AllocEnv.image) (hA : AllocAt env.alloc M g lv)
    (h : BufW 8 UEl M ptr c xs bs) (hbl : ∀ b ∈ bs, b ∈ lv) (hsl : 0xa0000000 ≤ env.stackLimit.toNat) :
    UsizeSliceH env sp ptr (BitVec.ofNat 64 xs.length) xs M ∧ KeptH env lv [] sp ptr (8 * xs.length) := by
  obtain ⟨buf, ebs, hle, -, hw, hbuf, hE, hel, rfl⟩ := h
  have hu : usizeBytes = 8 := rfl
  rcases Nat.eq_zero_or_pos xs.length with h0 | hpos
  · refine ⟨⟨rfl, by rw [hu, h0]; omega, fun k hk => absurd hk (by omega), .inl (List.length_eq_zero_iff.1 h0)⟩,
      by rw [h0, Nat.mul_zero]; exact KeptH.zero⟩
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · omega
  have hb : b ∈ lv := hbl b (by simp)
  obtain ⟨h1, h2, -, h4⟩ := alloc_block_bd hae hA hb
  have hal := le_alignSize (8 * c)
  have hbot : env.alloc.bottom = 0x20000000 := by rw [hae]; rfl
  refine ⟨⟨rfl, by rw [hu]; omega, fun k hk => ?_, .inr ⟨by omega, inWindow_iff.2 (.inl ⟨by omega, by
    rw [hu]; omega⟩), .inl (by rw [hu]; omega)⟩⟩, KeptH.of_block hb List.not_mem_nil (by omega)
    (by simp only [Hole.stop]; omega) (by omega) (by rw [hae]; simp only [Hole.stop]; exact h2)⟩
  obtain ⟨e1, e2, -⟩ := hel k hk (by omega)
  exact ⟨e1, by rw [hu]; exact e2⟩

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.oel_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.oel_zero
