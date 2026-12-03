/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Lemmas

  **The bridges between `tables`' cuts and the seven `Flushes` contracts** (`Flushes/Defs.lean`; review
  `review-wl2-flushes.md`, finding 6), for the fifteen parts that call one.

  * Into a call: a `Flushes` at a cut (`FlushesAtH`, its blocks `bs` distinct and in use, the call owning none of
    them but its two buffers, the header apart from them) is the contracts' `FlushesArgH`, its blocks its buffers
    (`flushesBufs`) and the kept `ebs`.
  * Out of a call: `FlushesPost`'s `bufs` are distinct and apart from what the call kept, so the new `bs` is
    distinct; and a cut's `HeapAt` holds again with `bufs` beside the blocks it had but the owned ones, its bound
    raised by the call's drift.

  ## Main results

  * `flushesBufs_perm`, `flushesArgH_of`: into a call
  * `diff_append_of_sub`, `bufs_nodup`, `bs_nodup`, `heapAt_perm`, `heapAt_post`: out of a call
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Defs
import Rv64mcFaithful.ProofF.Layout.Tables.Cut

namespace Rv64mc.ProofF.Layout

open RiscvZkvm.Rv64 Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.ProofF.Alloc.Hyps (oldBlocks)

/-! ## Into a call -/

/-- A `Vec<Vec<Form>>` header at `a + o`: its buffer's blocks are `oldBlocks` of the words `memNat` reads. -/
private theorem vecs_split {m : MachineState} {a : Word} {o : Nat} {fss : List (List Form)} {bs : List Hole}
    (h : FormVecsAtH m (a + BitVec.ofNat 64 o) fss bs) :
    ∃ ebs, bs = oldBlocks (memNat m (a.toNat + o + GenF.Layouts.Vec.cap))
      (memNat m (a.toNat + o + GenF.Layouts.Vec.ptr)) GenF.Layouts.Vec.byteSize ++ ebs := by
  obtain ⟨cap, ptr, buf, ebs, hc, hp, -, -, hcap, -, hB, -, -, rfl⟩ := h
  refine ⟨ebs.flatten, ?_⟩
  have e : ∀ k, BitVec.ofNat 64 (a.toNat + o + k) = a + BitVec.ofNat 64 o + BitVec.ofNat 64 k := fun k => by
    rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hc' : memNat m (a.toNat + o + GenF.Layouts.Vec.cap) = cap := by
    simp only [memNat, e, hc, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hcap
  have hp' : memNat m (a.toNat + o + GenF.Layouts.Vec.ptr) = ptr.toNat := by simp only [memNat, e, hp]
  rw [hc', hp', BufH.eq_oldBlocks (by decide) hB]

/-- **A `Flushes`' blocks are its two buffers and the rest**, up to order. -/
theorem flushesBufs_perm {m : MachineState} {a : Word} {f : Flushes} {bs : List Hole} (h : FlushesAtH m a f bs) :
    ∃ ebs, bs.Perm (flushesBufs m a.toNat ++ ebs) := by
  obtain ⟨b1, b2, h1, h2, rfl⟩ := h
  obtain ⟨e1, rfl⟩ := vecs_split h1
  obtain ⟨e2, rfl⟩ := vecs_split h2
  refine ⟨e1 ++ e2, ?_⟩
  unfold flushesBufs
  rw [List.perm_iff_count]; intro x; simp only [List.count_append]; omega

/-- **Bridge (a): a cut's `Flushes` is a call's `FlushesArgH`**: from the header where `HdrH` says, the `Flushes`'
blocks `bs` distinct and in use, owned by the call only where they are its two buffers, and apart from the header. -/
theorem flushesArgH_of {live own : List Hole} {sp : Word} {m : MachineState} {a : Word} {f : Flushes}
    {bs : List Hole} (hH : HdrH live own sp a.toNat GenF.Layouts.Flushes.byteSize) (hF : FlushesAtH m a f bs)
    (hnd : bs.Nodup) (hlv : ∀ b ∈ bs, b ∈ live) (hown : ∀ b ∈ bs, b ∈ own → b ∈ flushesBufs m a.toNat)
    (hap : ∀ b ∈ bs, a.toNat + GenF.Layouts.Flushes.byteSize ≤ b.addr ∨ b.stop ≤ a.toNat) :
    ∃ ebs, FlushesArgH live own sp m a f ebs ∧ bs.Perm (flushesBufs m a.toNat ++ ebs) := by
  obtain ⟨ebs, hp⟩ := flushesBufs_perm hF
  refine ⟨ebs, ⟨hH, ⟨bs, hF, hp⟩, fun b hb => ?_⟩, hp⟩
  have hbs : b ∈ bs := hp.symm.subset (List.mem_append_right _ hb)
  refine ⟨hlv b hbs, fun ho => ?_, hap b hbs⟩
  exact List.disjoint_of_nodup_append (hp.nodup_iff.1 hnd) (hown b hbs ho) hb

/-! ## Out of a call -/

/-- **`List.diff` past an appended list**: removing distinct elements of `B` from `B ++ L` leaves `L` whole. -/
theorem diff_append_of_sub {B L own : List Hole} (hown : ∀ b ∈ own, b ∈ B) (hnd : own.Nodup) :
    (B ++ L).diff own = B.diff own ++ L := by
  induction own generalizing B with
  | nil => rfl
  | cons a own ih =>
    have ha : a ∈ B := hown a (List.mem_cons_self ..)
    rw [List.diff_cons, List.diff_cons, List.erase_append_left L ha]
    refine ih (fun b hb => ?_) (List.nodup_cons.1 hnd).2
    have hba : b ≠ a := fun e => (List.nodup_cons.1 hnd).1 (by rw [← e]; exact hb)
    exact (List.mem_erase_of_ne hba).2 (hown b (List.mem_cons_of_mem a hb))

/-- **Bridge (b), the new buffers**: from the live set `live'` distinct, `FlushesPost`'s `bufs` are distinct and
apart from the blocks the call left (`live.diff own`). -/
theorem bufs_nodup {bufs X live' : List Hole} (hn : live'.Nodup) (hp : live'.Perm (bufs ++ X)) :
    bufs.Nodup ∧ ∀ b ∈ bufs, b ∉ X := by
  have h := hp.nodup_iff.1 hn
  exact ⟨(List.nodup_append.1 h).1, fun b hb hx => List.disjoint_of_nodup_append h hb hx⟩

/-- **Bridge (b), the new `bs`**: `bufs ++ kept` up to order is distinct when `kept` is and lies among the blocks
the call left. -/
theorem bs_nodup {bufs kept X bs live' : List Hole} (hn : live'.Nodup) (hp : live'.Perm (bufs ++ X))
    (hbs : bs.Perm (bufs ++ kept)) (hk : kept.Nodup) (hkX : ∀ b ∈ kept, b ∈ X) : bs.Nodup := by
  obtain ⟨h1, h2⟩ := bufs_nodup hn hp
  refine hbs.nodup_iff.2 (List.nodup_append.2 ⟨h1, hk, ?_⟩)
  intro b hb c hc e
  exact h2 b hb (e ▸ hkX c hc)

/-- **`HeapAt` up to the order of `B`.** -/
theorem heapAt_perm {env : EnvH} {live : List Hole} {τ D : Nat} {B B' : List Hole} {M : MachineState} {g : LHeap}
    {lv : List Hole} (hp : B.Perm B') (h : Tables.HeapAt env live τ D B M g lv) :
    Tables.HeapAt env live τ D B' M g lv :=
  ⟨h.1, h.2.1.trans (hp.append_right live), fun b hb => h.2.2.1 b (hp.symm.subset hb), h.2.2.2⟩

/-- **Bridge (b), the cut's heap after a call**: a cut's `HeapAt` at `D` (its live set `lv` the blocks `B` and the
entry's `live0`), a call owning distinct blocks of `B` whose post names its live set `bufs ++ lv.diff own` with
`bufs` new or owned (`FlushesPost`) and whose drift is `P` (`PostRel` at `τ + D`): `HeapAt` at `D + P` with `bufs`
beside `B` but `own`. -/
theorem heapAt_post {env : EnvH} {live0 : List Hole} {τ D P : Nat} {B own bufs lv live' : List Hole}
    {M' : MachineState} {g' : LHeap} (hlv : lv.Perm (B ++ live0)) (hB : ∀ b ∈ B, b ∉ live0 ∧ b.stop ≤ τ + D)
    (hown : ∀ b ∈ own, b ∈ B) (hownd : own.Nodup) (hA : AllocAt env.alloc M' g' live')
    (hR : PostRel lv own (τ + D) P live') (hL : live'.Perm (bufs ++ lv.diff own))
    (hN : ∀ b ∈ bufs, b ∉ lv ∨ b ∈ own) (hhi : g'.list.hi ≤ τ + (D + P)) :
    Tables.HeapAt env live0 τ (D + P) (bufs ++ B.diff own) M' g' live' := by
  refine ⟨hA, ?_, fun b hb => ?_, hhi⟩
  · have h1 := hlv.diff_right own
    rw [diff_append_of_sub hown hownd] at h1
    rw [List.append_assoc]
    exact hL.trans (h1.append_left bufs)
  · rcases List.mem_append.1 hb with hb | hb
    · rcases hN b hb with h | h
      · refine ⟨fun h0 => h (hlv.symm.subset (List.mem_append_right _ h0)), ?_⟩
        have := hR.2 b (hL.symm.subset (List.mem_append_left _ hb)) h
        omega
      · have := hB b (hown b h)
        exact ⟨this.1, by omega⟩
    · have := hB b (List.diff_subset _ _ hb)
      exact ⟨this.1, by omega⟩

end Rv64mc.ProofF.Layout

/-- info: 'Rv64mc.ProofF.Layout.flushesArgH_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.flushesArgH_of

/-- info: 'Rv64mc.ProofF.Layout.bs_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.bs_nodup

/-- info: 'Rv64mc.ProofF.Layout.heapAt_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.heapAt_post
