/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideSelBase

  **What part B32 of `verify_bus_balance` reads** (wave B2), labels 2797 to 2869: side `k`'s layout (its two
  placement vectors, as `SelectorsC` asks them) and a heap `Vec<E>` as a slice.

  ## Main results

  * `lay_side`: side `k`'s layout among the three
  * `shl4`: a length shifted by four, added to a pointer
  * `readOk_blk`, `pvec_blk`: a heap block in use readable, a plain `Vec` in such blocks
  * `esl_evec`: a `Vec<E>` in heap blocks in use as a slice, kept
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BlkBase
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideKeep
import Rv64mcFaithful.ProofF.Bus.Selectors.Defs
import Rv64mcFaithful.ProofF.Bus.Shifted.Defs
import Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Keep

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Blk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance

/-- **Side `k`'s layout** at `sp + 0x218 + 56 k`, owning blocks among the layouts'. -/
theorem lay_side {l : Model.LayoutRust} {sp : Word} {M : MachineState} {bL : List Hole} (h : LayoutsAt l sp M bL)
    {k : Nat} (hk : k < 3) : ∃ bs', (∀ b ∈ bs', b ∈ bL) ∧
      BusLayoutAtH M (sp + BitVec.ofNat 64 (0x218 + 56 * k)) (if k < 2 then fwRows l else []) (sideBlocks l k) bs' := by
  obtain ⟨b0, b1, b2, rfl, h0, h1, h2⟩ := h
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · exact ⟨b0, fun b hb => by simp [hb], h0⟩
  · exact ⟨b1, fun b hb => by simp [hb], h1⟩
  · exact ⟨b2, fun b hb => by simp [hb], h2⟩

/-- `ptr + (n << 4)` is `ptr + 16 n` within a buffer. -/
theorem shl4 {ptr : Word} {n : Nat} (h : ptr.toNat + 16 * n < 2 ^ 64) :
    (ptr + (BitVec.ofNat 64 n <<< 4)).toNat = ptr.toNat + 16 * n := by
  have e : BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (16 * n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

section

variable {env : EnvH}

/-- **Bytes of a heap block in use from its start are readable.** -/
theorem readOk_blk {lv : List Hole} {M : MachineState} {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc M g lv)
    (hae : env.alloc = AllocEnv.image) {b : Hole} (hb : b ∈ lv) {ptr : Word} (hp : ptr.toNat = b.addr) {n : Nat}
    (hn : n ≤ b.size) (h8 : b.size % 8 = 0) {sp : Word} : ReadOk env sp ptr n := by
  obtain ⟨c1, c2, c3⟩ := allocAt_block hA hb
  have hst := env.stat_le_stack
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  rw [hae] at c1 c2 hst hlay hao
  simp only [AllocEnv.image] at c1 c2 hst hlay hao
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · exact .inl h0
  refine .inr ⟨?_, .inl ?_⟩
  · rw [inWindow_iff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    left; constructor <;> omega
  · omega

/-- **A `Vec` of plain elements in heap blocks in use**: its pointer, aligned and readable when nonempty, kept by a call
that owns none of them. -/
theorem pvec_blk {α : Type} {sz : Nat} {El : MachineState → Word → α → Prop} {lv : List Hole} {M : MachineState}
    {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc M g lv) (hae : env.alloc = AllocEnv.image) {a : Word}
    {xs : List α} {bs : List Hole} (h : PVecAtH sz El M a xs bs) (hbs : ∀ b ∈ bs, b ∈ lv) (hsz : 0 < sz)
    {sp : Word} :
    M.getMem (a + 16#64) = BitVec.ofNat 64 xs.length ∧
      (M.getMem (a + 8#64)).toNat + sz * xs.length < 2 ^ 64 ∧
      (xs = [] ∨ (M.getMem (a + 8#64)).toNat % 8 = 0 ∧ ReadOk env sp (M.getMem (a + 8#64)) (sz * xs.length) ∧
        KeptH env lv [] sp (M.getMem (a + 8#64)) (sz * xs.length)) ∧
      ∀ k (hk : k < xs.length), El M (M.getMem (a + 8#64) + BitVec.ofNat 64 (sz * k)) xs[k] := by
  obtain ⟨cap, ptr, buf, ebs, hc, hp, hl, hle, hcl, hpl, hb, hel, he, rfl⟩ := h
  simp only [GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len] at hp hl
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hp]
  refine ⟨hl, by have := Nat.mul_le_mul_left sz hle; omega, ?_, fun k hk => (he k hk (hel ▸ hk)).1⟩
  rcases Nat.eq_zero_or_pos xs.length with h0 | hpos
  · exact .inl (List.length_eq_zero_iff.1 h0)
  rcases hb with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs'⟩
  · have := Nat.mul_le_mul_left sz hle; rw [h0] at this
    exact absurd this (by have := Nat.mul_pos hsz hpos; omega)
  have hbl : b ∈ lv := hbs b (by simp)
  obtain ⟨c1, c2, c3⟩ := allocAt_block hA hbl
  have hsize : sz * xs.length ≤ b.size := by
    rw [hbs']; exact (Nat.mul_le_mul_left sz hle).trans (le_alignSize _)
  have hal : b.size % 8 = 0 := by rw [hbs']; exact (by unfold alignSize alignUp minSize; omega)
  have hst := env.stat_le_stack
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  refine .inr ⟨by omega, readOk_blk hA hae hbl hba.symm hsize hal, KeptH.of_block hbl (by simp) (by omega)
    (by simp only [Hole.stop]; omega) c1 (by simpa [Hole.stop] using c2)⟩

/-- **A `Vec<E>` in heap blocks in use as a slice**, kept by a call that owns none of them. -/
theorem esl_evec {lv : List Hole} {M : MachineState} {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc M g lv)
    (hae : env.alloc = AllocEnv.image) {a : Word} {es : List E} {bs : List Hole}
    (h : EVecAtH M a (es.map Model.limbs) bs) (hbs : ∀ b ∈ bs, b ∈ lv) {sp : Word} :
    Contracts.ESliceH env sp (M.getMem (a + 8#64)) (M.getMem (a + 16#64)) es M ∧
      KeptH env lv [] sp (M.getMem (a + 8#64)) (GenF.Layouts.E.byteSize * es.length) := by
  obtain ⟨hl, hend, hne, hel⟩ := pvec_blk hA hae h hbs (by decide) (sp := sp)
  simp only [List.length_map] at hl hend hne hel
  have hst := env.stat_le_stack
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  rcases hne with h0 | ⟨h8, hr, hk⟩
  · simp only [List.map_eq_nil_iff] at h0
    subst h0
    exact ⟨⟨by simpa using hl, ⟨by simpa using hend, fun k hk => by simp at hk⟩, .inl rfl⟩, KeptH.zero⟩
  refine ⟨⟨hl, ⟨by simpa using hend, fun k hk => ?_⟩, ?_⟩, hk⟩
  · simp only [List.length_map] at hk
    exact hel k hk
  · rcases hr with h0 | ⟨hw, hs⟩
    · left
      rcases es with _ | ⟨e, es⟩
      · rfl
      · simp [GenF.Layouts.E.byteSize] at h0
    · right
      have e : BitVec.ofNat 64 ((M.getMem (a + 8#64)).toNat / 8 * 8) = M.getMem (a + 8#64) :=
        BitVec.eq_of_toNat_eq (by simp; omega)
      rw [e, show ((M.getMem (a + 8#64)).toNat + GenF.Layouts.E.byteSize * es.length + 7) / 8 * 8 -
        (M.getMem (a + 8#64)).toNat / 8 * 8 = GenF.Layouts.E.byteSize * es.length by
          simp only [GenF.Layouts.E.byteSize]; omega] at hw
      refine ⟨h8, hw, ?_⟩
      rcases hs with hs | hs
      · left; simp only [GenF.Layouts.E.byteSize] at hs ⊢; omega
      · right; omega

end

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Blk.lay_side' depends on axioms:
  [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lay_side

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Blk.esl_evec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms esl_evec

end Rv64mc.ProofF.Bus.VerifyBusBalance.Blk
