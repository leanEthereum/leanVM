/-
  Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Facts

  **Where a `Flushes` method's words lie** (`state_derived`'s and `counted`'s): the image's facts at the entry
  (`Img`); the `Flushes`' header (on the caller's stack or inside a block in use the call does not own, apart from
  every block of a cut's `B`); a word of a block of `B` (in the contract's write set, missing the static data, below
  the stack, keeping the allocator, in no other block in use).

  ## Main definitions

  * `Img`: the image, the header where `HdrH` says, the entry's allocator

  ## Main results

  * `HA.nodup`, `HA.memB`, `HA.memK`, `HA.notK`, `Img.mem_diff`: a cut's blocks
  * `Img.live_heap`, `Img.a48`, `hdr_word`, `apartB`: the header
  * `hdrH_word_of`: a word of a region placed by `HdrH`
  * `blk_word`: a word of a block of `B`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Defs

namespace Rv64mc.ProofF.Layout.StateDerived

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Auto (KeepA keepA_out keepA_live)
open Rv64mc.GenF.Verifier.Layout.Flushes.StateDerived (Link tmpl)

variable {V : Ent}

/-- **The image's facts at a `Flushes` method's entry**: the image's allocator, `sp` the frame's top, the stack's
window, the header of `a0` where `HdrH` says, the entry's allocator in memory below `τ`, the owned blocks in use. -/
structure Img (V : Ent) : Prop where
  hae : V.env.alloc = AllocEnv.image
  hsp : V.R0 .x2 = V.top
  top_le : V.top.toNat ≤ 0xc0000000
  slim : 0xa0000000 ≤ V.env.stackLimit.toNat
  stk : V.env.stackLimit.toNat ≤ V.top.toNat
  hdr : HdrH V.live V.own V.top (V.R0 .x10).toNat GenF.Layouts.Flushes.byteSize
  heap : ∃ g, AllocAt V.env.alloc V.m0 g V.live ∧ g.list.hi ≤ V.τ
  own_sub : ∀ b ∈ V.own, b ∈ V.live

/-! ## A cut's blocks -/

section HA

variable {D : Nat} {B : List Hole} {M : MachineState} {g : LHeap} {lv : List Hole}

theorem HA.nodup (h : HA V D B M g lv) : (B ++ V.live.diff V.own).Nodup :=
  h.2.1.nodup_iff.1 (canon_nodup h.1.1.2.2.1)

theorem HA.memB (h : HA V D B M g lv) {b : Hole} (hb : b ∈ B) : b ∈ lv :=
  h.2.1.symm.subset (List.mem_append_left _ hb)

theorem HA.memK (h : HA V D B M g lv) {b : Hole} (hb : b ∈ V.live.diff V.own) : b ∈ lv :=
  h.2.1.symm.subset (List.mem_append_right _ hb)

/-- A block of `B` is not an unowned block of the entry. -/
theorem HA.notK (h : HA V D B M g lv) {b : Hole} (hb : b ∈ B) : b ∉ V.live.diff V.own :=
  fun hk => List.disjoint_of_nodup_append h.nodup hb hk

/-- **A block in use lies in the image's heap.** -/
theorem blk_img (hae : V.env.alloc = AllocEnv.image) (hA : AllocAt V.env.alloc M g lv) {b : Hole} (hb : b ∈ lv) :
    0x20000000 ≤ b.addr ∧ b.addr + b.size ≤ 0x78000000 ∧ b.addr % 8 = 0 ∧ 0 < b.size := by
  have hk := hA.1.2.2.1.block b hb
  have hbot := hA.1.1
  have htp := hA.1.2.1
  rw [hae] at hbot htp
  have : 0 < minSize := by decide
  simp only [Hole.stop, AllocEnv.image] at hk hbot htp
  omega

end HA

/-! ## The entry's blocks and the header -/

section Img

variable (hI : Img V)
include hI

/-- An unowned block of the entry. -/
theorem Img.mem_diff {b : Hole} (hb : b ∈ V.live) (ho : b ∉ V.own) : b ∈ V.live.diff V.own := by
  obtain ⟨g, hA, -⟩ := hI.heap
  exact (List.Nodup.mem_sdiff_iff (canon_nodup hA.1.2.2.1)).2 ⟨hb, ho⟩

/-- **A block of the entry** lies in the image's heap and ends by `τ`. -/
theorem Img.live_heap {b : Hole} (hb : b ∈ V.live) :
    0x20000000 ≤ b.addr ∧ b.addr + b.size ≤ 0x78000000 ∧ b.stop ≤ V.τ := by
  obtain ⟨g, hA, hτ⟩ := hI.heap
  have h1 := blk_img hI.hae hA hb
  have h2 := hA.1.2.2.1.stop_le_hi hb
  exact ⟨h1.1, h1.2.1, by omega⟩

/-- The header ends below the stack window's top. -/
theorem Img.a48 : (V.R0 .x10).toNat + 48 ≤ 0xc0000000 := by
  have hh := hI.hdr
  simp only [GenF.Layouts.Flushes.byteSize] at hh
  rcases hh.2 with h | ⟨c, hc, -, -, h2⟩
  · omega
  · have := hI.live_heap hc; simp only [Hole.stop] at h2; omega

/-- **A word of the header**: below the heap's end or at or above the frame's top, in the contract's `Out`, missing
the static data, keeping the allocator at any cut. -/
theorem hdr_word {w : Word} {k : Nat} (hk : k < 48) (hw : w.toNat = (V.R0 .x10).toNat + k) :
    (w.toNat < 0x78000000 ∨ V.top.toNat ≤ w.toNat) ∧ FlushesOut V.R0 V.m0 w ∧
      (w.toNat < V.env.staticLo.toNat ∨ V.env.staticHi.toNat ≤ w.toNat) ∧
      ∀ {D : Nat} {B : List Hole} {M : MachineState} {g : LHeap} {lv : List Hole}, HA V D B M g lv →
        KeepA V.env g w := by
  have hae := hI.hae
  have ht := hI.top_le
  have hsl := hI.slim
  have hst := hI.stk
  have hl := V.env.layout
  have hs := V.env.stat_le_stack
  rw [hae] at hs hl
  simp only [AllocEnv.image] at hs hl
  have hh := hI.hdr
  simp only [GenF.Layouts.Flushes.byteSize] at hh
  refine ⟨?_, ⟨by omega, by simp only [GenF.Layouts.Flushes.byteSize]; omega⟩, ?_, fun hH => ?_⟩
  · rcases hh.2 with h | ⟨c, hc, -, h1, h2⟩
    · omega
    · have := hI.live_heap hc; simp only [Hole.stop] at h2; omega
  · rcases hh.2 with h | ⟨c, hc, -, h1, h2⟩
    · omega
    · have := hI.live_heap hc; simp only [Hole.stop] at h2; omega
  · rcases hh.2 with h | ⟨c, hc, hco, h1, h2⟩
    · exact keepA_out hH.1.1 (by rw [hae]; simp only [AllocEnv.image]; omega)
    · have := hI.live_heap hc
      simp only [Hole.stop] at h2
      exact keepA_live hH.1.1 (by rw [hae]; simp only [AllocEnv.image]; omega) (hH.memK (hI.mem_diff hc hco))
        (by simp only [Hole.Mem, Hole.stop]; omega)

/-- **A block of `B` is apart from the header.** -/
theorem apartB {D : Nat} {B : List Hole} {M : MachineState} {g : LHeap} {lv : List Hole} (hH : HA V D B M g lv)
    {b : Hole} (hb : b ∈ B) : (V.R0 .x10).toNat + 48 ≤ b.addr ∨ b.stop ≤ (V.R0 .x10).toNat := by
  have hbh := blk_img hI.hae hH.1 (hH.memB hb)
  have hh := hI.hdr
  simp only [GenF.Layouts.Flushes.byteSize] at hh
  rcases hh.2 with h | ⟨c, hc, hco, h1, h2⟩
  · have := hI.slim; have := hI.stk; simp only [Hole.stop]; omega
  · have hck := hI.mem_diff hc hco
    have hne : c ≠ b := fun e => hH.notK hb (e ▸ hck)
    have hd := Layout.live_disj hH.1 (hH.memK hck) (hH.memB hb) hne
    unfold Disj at hd
    simp only [Hole.stop] at hd h2 ⊢
    omega

/-- **A word of a block of `B`**: in the contract's write set, missing the static data, below the heap's end, keeping
the allocator, in no other block in use. -/
theorem blk_word {D : Nat} {B : List Hole} {M : MachineState} {g : LHeap} {lv : List Hole} (hH : HA V D B M g lv)
    {b : Hole} (hb : b ∈ B) {w : Word} (hx : b.Mem w.toNat) :
    HeapW V.env V.live V.own FlushesOut V.R0 V.m0 w ∧
      (w.toNat < V.env.staticLo.toNat ∨ V.env.staticHi.toNat ≤ w.toNat) ∧ w.toNat < 0x78000000 ∧
      KeepA V.env g w ∧ ∀ c ∈ lv, c ≠ b → ¬ c.Mem w.toNat := by
  have hbh := blk_img hI.hae hH.1 (hH.memB hb)
  have hae := hI.hae
  have hl := V.env.layout
  have hs := V.env.stat_le_stack
  have hok := V.env.alloc_ok.2.2.2.2
  rw [hae] at hs hl hok
  simp only [AllocEnv.image] at hs hl hok
  simp only [Hole.Mem, Hole.stop] at hx
  have hd : ∀ c ∈ lv, c ≠ b → ¬ c.Mem w.toNat := fun c hc hne hm => by
    have := Layout.live_disj hH.1 hc (hH.memB hb) hne
    unfold Disj at this; simp only [Hole.Mem, Hole.stop] at this hm; omega
  refine ⟨.inr (.inr (.inr ⟨by rw [hae]; simp only [AllocEnv.image]; omega,
    by rw [hae]; simp only [AllocEnv.image]; omega, fun ⟨c, hc, hco, hm⟩ => ?_⟩)), by omega, by omega,
    keepA_live hH.1.1 (by rw [hae]; simp only [AllocEnv.image]; omega) (hH.memB hb)
      (by simp only [Hole.Mem, Hole.stop]; omega), hd⟩
  have hck := hI.mem_diff hc hco
  exact hd c (hH.memK hck) (fun e => hH.notK hb (e ▸ hck)) hm

end Img

/-- **A word of a region a precondition places by `HdrH`**, for any method's fixed facts: its number, outside the
stack, in a window. -/
theorem hdrH_word_of (hw : WindowsH V.env V.top V.m0) (hae : V.env.alloc = AllocEnv.image)
    (hlive : ∀ b ∈ V.live, 0x20000000 ≤ b.addr ∧ b.addr + b.size ≤ 0x78000000 ∧ b.stop ≤ V.τ)
    (hs : V.env.stackLimit.toNat ≤ V.top.toNat) (hl : 0xa0000000 ≤ V.env.stackLimit.toNat) {w : Word} {n : Nat}
    (h : HdrH V.live V.own V.top w.toNat n) {k : Nat} (hk : k + 8 ≤ n) : (w + BitVec.ofNat 64 k).toNat = w.toNat + k ∧
      ¬(V.env.stackLimit.toNat ≤ (w + BitVec.ofNat 64 k).toNat ∧ (w + BitVec.ofNat 64 k).toNat < V.top.toNat) ∧
      inWindow (w + BitVec.ofNat 64 k) 8 = true := by
  have hn : w.toNat + n ≤ 0xc0000000 := by
    rcases h.2 with ⟨-, h3⟩ | ⟨c, hc, -, -, h3⟩
    · exact h3
    · have := hlive c hc; simp only [Hole.stop] at h3 this; omega
  have e : (w + BitVec.ofNat 64 k).toNat = w.toNat + k := toNat_add_ofNat (by omega)
  refine ⟨e, ?_, ?_⟩
  · rw [e]
    rcases h.2 with ⟨h1, -⟩ | ⟨c, hc, -, h1, h3⟩
    · omega
    · have := hlive c hc; simp only [Hole.stop] at h3 this; omega
  · rcases h.2 with ⟨h1, h3⟩ | ⟨c, hc, -, h1, h3⟩
    · exact hw.stackObj (by rw [e]; omega) (by rw [e]; omega)
    · have := hlive c hc
      simp only [Hole.stop] at h3
      exact hw.heapObj (by rw [e]; omega) (by rw [e, hae]; simp only [AllocEnv.image]; omega)

end Rv64mc.ProofF.Layout.StateDerived
