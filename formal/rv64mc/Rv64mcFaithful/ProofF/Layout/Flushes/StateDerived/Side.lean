/-
  Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Side

  **One of `Flushes::pair`'s pushes, in memory** (`state_derived`'s and `counted`'s code alike): the side at offset
  `o` of the header (`push` at `0`, `pull` at `24`) with room, the element's three words stored at the end of its
  buffer and the length one more. The side holds the element pushed; the stores lie in the contract's write set, miss
  the static data, keep the allocator and every other word.

  ## Main results

  * `shl24_eq`: the code's `24 n`, as two shifts
  * `side_mem`: the push's memory
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Facts
import Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Push

namespace Rv64mc.ProofF.Layout.StateDerived

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Auto (KeepA allocAt_setMem)
open Rv64mc.ProofF.Layout (InBlocks)
open Rv64mc.ProofF.Multilinear.ExtendClaims (BK)

/-- **The code's `24 n`**, as two shifts. -/
theorem shl24_eq (n : Nat) : BitVec.ofNat 64 n <<< 4 + BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (24 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

/-- The memory after a push's four stores. -/
abbrev mem4 (M : MachineState) (s : Word) (c p l : Word) (hw : Word) (len : Word) : MachineState :=
  (((M.setMem s c).setMem (s + 8#64) p).setMem (s + 16#64) l).setMem hw len

variable {V : Ent}

/-- **A push into the side at offset `o`** of the header at `a0`, with room: from the side's vector `xs` (its buffer's
block `Pb` in the cut's `B`, its elements' blocks `Eb`) and the element `e` given by its header's words `c`, `p`, `l`
(its blocks `eb`), each block of `Eb` and `eb` in use, not the buffer's, apart from the header; the four stores give
the side holding `xs ++ [e]`, lie in the contract's write set, miss the static data, keep the allocator and every word
outside the buffer's block but the length. -/
theorem side_mem (hI : Img V) {D : Nat} {B : List Hole} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hH : HA V D B M g lv) {o : Nat} (ho : o = 0 ∨ o = 24) {xs : List (List Form)} {Pb Eb : List Hole}
    {cap : Nat} {ptr : Word} (hv : FormVecsAtH M (V.R0 .x10 + BitVec.ofNat 64 o) xs (Pb ++ Eb))
    (hc : M.getMem (V.R0 .x10 + BitVec.ofNat 64 o) = BitVec.ofNat 64 cap) (hcap : cap < 2 ^ 64)
    (hp : M.getMem (V.R0 .x10 + BitVec.ofNat 64 (o + 8)) = ptr) (hb : BufH ptr (24 * cap) Pb)
    (hroom : xs.length < cap) (hPb : ∀ b ∈ Pb, b ∈ B) {c p l : Word} {e : List Form} {eb : List Hole}
    (he : FormsV M c p l e eb)
    (hK : ∀ b ∈ Eb ++ eb, b ∈ lv ∧ b ∉ Pb ∧ ((V.R0 .x10).toNat + 48 ≤ b.addr ∨ b.stop ≤ (V.R0 .x10).toNat)) :
    FormVecsAtH (mem4 M (ptr + (BitVec.ofNat 64 xs.length <<< 4 + BitVec.ofNat 64 xs.length <<< 3)) c p l
        (V.R0 .x10 + BitVec.ofNat 64 (o + 16)) (BitVec.ofNat 64 xs.length + 1#64)) (V.R0 .x10 + BitVec.ofNat 64 o)
        (xs ++ [e]) (Pb ++ Eb ++ eb) ∧
      FrameW (HeapW V.env V.live V.own FlushesOut V.R0 V.m0) M
        (mem4 M (ptr + (BitVec.ofNat 64 xs.length <<< 4 + BitVec.ofNat 64 xs.length <<< 3)) c p l
          (V.R0 .x10 + BitVec.ofNat 64 (o + 16)) (BitVec.ofNat 64 xs.length + 1#64)) ∧
      (V.env.Static M → V.env.Static
        (mem4 M (ptr + (BitVec.ofNat 64 xs.length <<< 4 + BitVec.ofNat 64 xs.length <<< 3)) c p l
          (V.R0 .x10 + BitVec.ofNat 64 (o + 16)) (BitVec.ofNat 64 xs.length + 1#64))) ∧
      AllocAt V.env.alloc
        (mem4 M (ptr + (BitVec.ofNat 64 xs.length <<< 4 + BitVec.ofNat 64 xs.length <<< 3)) c p l
          (V.R0 .x10 + BitVec.ofNat 64 (o + 16)) (BitVec.ofNat 64 xs.length + 1#64)) g lv ∧
      ∀ y : Word, (∀ b ∈ Pb, ¬ b.Mem y.toNat) → y ≠ V.R0 .x10 + BitVec.ofNat 64 (o + 16) →
        (mem4 M (ptr + (BitVec.ofNat 64 xs.length <<< 4 + BitVec.ofNat 64 xs.length <<< 3)) c p l
          (V.R0 .x10 + BitVec.ofNat 64 (o + 16)) (BitVec.ofNat 64 xs.length + 1#64)).getMem y = M.getMem y := by
  -- the header and the side's vector
  have hh := hI.hdr
  simp only [GenF.Layouts.Flushes.byteSize] at hh
  have ha48 : (V.R0 .x10).toNat + 48 ≤ 0xc0000000 := by
    rcases hh.2 with h | ⟨c', hc', -, -, h2⟩
    · omega
    · have := hI.live_heap hc'; simp only [Hole.stop] at h2; omega
  have hap0 := fun {D B M g lv} (hH : HA V D B M g lv) {b} (hb : b ∈ B) => apartB hI hH hb
  set a := V.R0 .x10 with ha
  set s := ptr + (BitVec.ofNat 64 xs.length <<< 4 + BitVec.ofNat 64 xs.length <<< 3) with hsd
  set M' := mem4 M s c p l (a + BitVec.ofNat 64 (o + 16)) (BitVec.ofNat 64 xs.length + 1#64) with hM'
  have eo : ∀ k, k < 48 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk => toNat_add_ofNat (by omega)
  obtain ⟨cap', buf, ebs, hc0, -, -, hlt, hov, hb', -, hbs⟩ := Layout.VecAtH.arr hv
  rw [show BitVec.ofNat 64 GenF.Layouts.Vec.cap = 0#64 from rfl, BitVec.add_zero] at hc0
  have hcc : cap' = cap := by
    have h1 := congrArg BitVec.toNat (hc0.symm.trans hc)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hcap] at h1
    exact h1
  subst hcc
  have hp' : M.getMem (a + BitVec.ofNat 64 o + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = ptr := by
    rw [Layout.addN]; exact hp
  rw [hp'] at hov hb'
  simp only [GenF.Layouts.Vec.byteSize] at hov hb'
  have hbb : buf = Pb := Shared.BufH.unique hb' hb
  subst hbb
  obtain ⟨bq, rfl, hqa, hqs⟩ : ∃ bq, buf = [bq] ∧ bq.addr = ptr.toNat ∧ bq.size = alignSize (24 * cap') := by
    rcases hb with ⟨h0, -⟩ | ⟨-, bq, rfl, h1, h2⟩
    · omega
    · exact ⟨bq, rfl, h1, h2⟩
  have hla := le_alignSize (24 * cap')
  have hbqB : bq ∈ B := hPb bq (List.mem_singleton_self _)
  have hap := hap0 hH hbqB
  -- the stores' addresses
  have hs : s = ptr + BitVec.ofNat 64 (24 * xs.length) := by simp only [s, shl24_eq]
  have es : ∀ k, k < 24 → (s + BitVec.ofNat 64 k).toNat = ptr.toNat + 24 * xs.length + k := fun k hk => by
    rw [hs, Layout.addN, toNat_add_ofNat (a := ptr) (k := 24 * xs.length + k) (by omega), Nat.add_assoc]
  have es0 : s.toNat = ptr.toNat + 24 * xs.length := by simpa using es 0 (by omega)
  have mq : ∀ k, k < 24 → bq.Mem (s + BitVec.ofNat 64 k).toNat := fun k hk => by
    rw [es k hk]; simp only [Hole.Mem, Hole.stop]; omega
  have mq0 : bq.Mem s.toNat := by rw [es0]; simp only [Hole.Mem, Hole.stop]; omega
  have bw0 := blk_word hI hH hbqB mq0
  have bw8 := blk_word hI hH hbqB (mq 8 (by omega))
  have bw16 := blk_word hI hH hbqB (mq 16 (by omega))
  have hw3 : (a + BitVec.ofNat 64 (o + 16)).toNat = a.toNat + (o + 16) := eo _ (by omega)
  have hd3 := hdr_word hI (k := o + 16) (by omega) hw3
  -- the four addresses are distinct, and the kept words
  have n38 : ∀ k, k < 24 → a + BitVec.ofNat 64 (o + 16) ≠ s + BitVec.ofNat 64 k := fun k hk he' => by
    have := congrArg BitVec.toNat he'; rw [hw3, es k hk] at this
    simp only [Hole.stop] at hap; rw [hqa, hqs] at hap; omega
  have e0 : s + BitVec.ofNat 64 0 = s := by simp
  have keep : ∀ y : Word, (∀ k, k < 24 → y ≠ s + BitVec.ofNat 64 k) → y ≠ a + BitVec.ofNat 64 (o + 16) →
      M'.getMem y = M.getMem y := fun y h1 h2 => by
    simp only [M', mem4]
    rw [MachineState.getMem_setMem_ne h2, MachineState.getMem_setMem_ne (h1 16 (by omega)),
      MachineState.getMem_setMem_ne (h1 8 (by omega)),
      MachineState.getMem_setMem_ne (by simpa [e0] using h1 0 (by omega))]
  have keepB : ∀ y : Word, ∀ b ∈ lv, b ≠ bq → b.Mem y.toNat →
      (a.toNat + 48 ≤ b.addr ∨ b.stop ≤ a.toNat) → M'.getMem y = M.getMem y :=
    fun y b hb hne hm hapb => keep y (fun k hk he' => by
        have := (blk_word hI hH hbqB (mq k hk)).2.2.2.2 b hb hne
        exact this (he' ▸ hm))
      (fun he' => by
        subst he'; rw [hw3] at hm; simp only [Hole.Mem, Hole.stop] at hm hapb; omega)
  have nss : ∀ j k, j < 24 → k < 24 → j ≠ k → s + BitVec.ofNat 64 j ≠ s + BitVec.ofNat 64 k :=
    fun j k hj hk hjk he' => by
      have := congrArg BitVec.toNat he'; rw [es j hj, es k hk] at this; omega
  have g3 : M'.getMem (a + BitVec.ofNat 64 (o + 16)) = BitVec.ofNat 64 xs.length + 1#64 :=
    MachineState.getMem_setMem_eq
  have g16 : M'.getMem (s + 16#64) = l := by
    simp only [M', mem4]; rw [MachineState.getMem_setMem_ne (n38 16 (by omega)).symm, MachineState.getMem_setMem_eq]
  have g8 : M'.getMem (s + 8#64) = p := by
    simp only [M', mem4]
    rw [MachineState.getMem_setMem_ne (n38 8 (by omega)).symm,
      MachineState.getMem_setMem_ne (nss 8 16 (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq]
  have g0 : M'.getMem s = c := by
    have h0 := n38 0 (by omega); rw [e0] at h0
    have h1 := nss 0 16 (by omega) (by omega) (by omega); rw [e0] at h1
    have h2 := nss 0 8 (by omega) (by omega) (by omega); rw [e0] at h2
    simp only [M', mem4]
    rw [MachineState.getMem_setMem_ne h0.symm, MachineState.getMem_setMem_ne h1, MachineState.getMem_setMem_ne h2,
      MachineState.getMem_setMem_eq]
  have hW : ∀ k, k < 24 → ∀ y : Word, ∀ b ∈ lv, b ≠ bq → b.Mem y.toNat → y ≠ s + BitVec.ofNat 64 k :=
    fun k hk y b hb hne hm he' => (blk_word hI hH hbqB (mq k hk)).2.2.2.2 b hb hne (he' ▸ hm)
  refine ⟨?_, ?_, fun hst => ?_, ?_, fun y hy hy3 => ?_⟩
  · -- the side pushed
    have hvP : FormVecsAtH M (a + BitVec.ofNat 64 o) xs ([bq] ++ Eb) := hv
    have h8w : a + BitVec.ofNat 64 o + 8#64 = a + BitVec.ofNat 64 (o + 8) := Layout.addN a o 8
    have h16w : a + BitVec.ofNat 64 o + 16#64 = a + BitVec.ofNat 64 (o + 16) := Layout.addN a o 16
    have hsw : M.getMem (a + BitVec.ofNat 64 o + 8#64) + BitVec.ofNat 64 (24 * xs.length) = s := by
      rw [h8w, hp, hs]
    have khd : ∀ k, k < 16 → M'.getMem (a + BitVec.ofNat 64 (o + k)) = M.getMem (a + BitVec.ofNat 64 (o + k)) :=
      fun k hk => keep _ (fun j hj he' => by
          have := congrArg BitVec.toNat he'; rw [eo _ (by omega), es j hj] at this
          simp only [Hole.stop] at hap; rw [hqa, hqs] at hap; omega)
        (fun he' => by have := congrArg BitVec.toNat he'; rw [eo _ (by omega), hw3] at this; omega)
    have := vecs_push (M' := M') (e := e) (eb := eb) (c := c) (p := p) (l := l) hvP
      (by rw [hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap]; exact hroom)
      (by simpa using khd 0 (by omega)) (by rw [h8w]; exact khd 8 (by omega))
      (by rw [h16w, g3, BitVec.ofNat_add]) (by rw [hsw]; exact g0) (by rw [hsw]; exact g8) (by rw [hsw]; exact g16)
      (fun y h1 h2 => keep y (fun k hk he' => by
          have := congrArg BitVec.toNat he'; rw [h8w, hp] at h1 h2; rw [es k hk] at this; omega)
        (fun he' => by
          have := congrArg BitVec.toNat he'; rw [h8w, hp] at h1 h2; rw [hw3] at this
          simp only [Hole.stop] at hap; rw [hqa, hqs] at hap; omega))
      (fun y ⟨b, hb, hm⟩ => by
        obtain ⟨hbl, hbn, hapb⟩ := hK b (List.mem_append_left _ hb)
        exact keepB y b hbl (fun e' => hbn (e' ▸ List.mem_singleton_self _)) hm hapb)
      (he.keepB fun y ⟨b, hb, hm⟩ => by
        obtain ⟨hbl, hbn, hapb⟩ := hK b (List.mem_append_right _ hb)
        exact keepB y b hbl (fun e' => hbn (e' ▸ List.mem_singleton_self _)) hm hapb)
    simpa only [List.append_assoc] using this
  · -- the stores' write set
    simp only [M', mem4]
    have e0' : bq.Mem (s + BitVec.ofNat 64 0).toNat := mq 0 (by omega)
    exact (((((FrameW.refl _ M).setMem bw0.1).setMem bw8.1).setMem bw16.1).setMem (.inr (.inl hd3.2.1)))
  · simp only [M', mem4]
    exact EnvH.static_setMem (EnvH.static_setMem (EnvH.static_setMem (EnvH.static_setMem hst bw0.2.1) bw8.2.1)
      bw16.2.1) hd3.2.2.1
  · simp only [M', mem4]
    exact allocAt_setMem (allocAt_setMem (allocAt_setMem (allocAt_setMem hH.1 bw0.2.2.2.1) bw8.2.2.2.1)
      bw16.2.2.2.1) (hd3.2.2.2 hH)
  · exact keep y (fun k hk he' => hy bq (List.mem_singleton_self _) (he' ▸ mq k hk)) hy3

end Rv64mc.ProofF.Layout.StateDerived
