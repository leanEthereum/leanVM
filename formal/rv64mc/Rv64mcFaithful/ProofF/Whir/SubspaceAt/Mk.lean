/-
  Rv64mcFaithful.ProofF.Whir.SubspaceAt.Mk

  **`Subspace::at`'s cut predicates from the first part's states.** After the allocation (`alloc_site`), the
  memory `B0` holds the new buffer's block in use (`AllocB`); the header's stores and, for a nonempty zip, the
  loop's spills give `ExitI` (`exit_alloc`, the zip empty) or `LoopI 0` (`loop_alloc`). Without an allocation
  (`roots` empty) the exit is `exit_empty`.

  ## Main definitions

  * `AllocB`

  ## Main results

  * `exit_alloc`, `loop_alloc`, `exit_empty`
-/

import Rv64mcFaithful.ProofF.Whir.SubspaceAt.Keep
import Rv64mc.Proof.Whir.Arith

namespace Rv64mc.ProofF.Whir.SubspaceAt

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.Proof.Whir.SubspaceAtW (bas)

/-- **The heap after the buffer's allocation** at `P`, in `B0`: the block in use, fresh, below `τ` plus its size,
in the heap; the frame since the entry inside `HeapW`, the saves kept, the static data and the code map. -/
def AllocB (env : EnvH) (live : List Hole) (τ n : Nat) (regs : Reg → Word) (m : MachineState) (P : Nat) (g : LHeap)
    (B0 : MachineState) : Prop :=
  AllocAt env.alloc B0 g (⟨P, alignSize (8 * n)⟩ :: live) ∧ (⟨P, alignSize (8 * n)⟩ : Hole) ∉ live ∧
    g.list.hi ≤ τ + alignSize (8 * n) ∧ env.alloc.bottom ≤ P ∧ P + alignSize (8 * n) ≤ env.alloc.top ∧
    P % 8 = 0 ∧
    FrameW (HeapW env live [] (SretOut GenF.Layouts.Vec.byteSize) regs m) m B0 ∧ SavedH m (regs .x2) regs B0 ∧
    env.Static B0 ∧ B0.code = m.code

/-- Stores into the frame below the saves keep the allocator, `HeapW`, the saves, the static data, the code. -/
theorem frame_stores {env : EnvH} {live : List Hole} {regs : Reg → Word} {m B0 M : MachineState} {g : LHeap}
    {lv : List Hole} (hlim : env.stackLimit.toNat + 0xc0 ≤ (regs .x2).toNat)
    (hA : AllocAt env.alloc B0 g lv)
    (hF : FrameW (HeapW env live [] (SretOut GenF.Layouts.Vec.byteSize) regs m) m B0)
    (hsv : SavedH m (regs .x2) regs B0) (hS : env.Static B0) (hc : B0.code = m.code)
    (hf : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat - 0x68) B0 M)
    (hcM : M.code = B0.code) :
    AllocAt env.alloc M g lv ∧ FrameW (HeapW env live [] (SretOut GenF.Layouts.Vec.byteSize) regs m) m M ∧
      SavedH m (regs .x2) regs M ∧ env.Static M ∧ M.code = m.code := by
  have hl := env.layout
  have hss := env.stat_le_stack
  refine ⟨allocAt_stack (top := regs .x2) hA (hf.mono fun a h => ⟨h.1, by omega⟩),
    hF.trans hf fun a h => HeapW.stack h.1 (by omega),
    fun a ha => ?_, env.static_frameW hS hf fun a h => .inr (by omega), hcM.trans hc⟩
  have ht : (regs .x2 + 0xffffffffffffff98#64).toNat = (regs .x2).toNat - 0x68 := subK rfl (by omega)
  have ha' := BitVec.le_def.1 ha
  rw [ht] at ha'
  rw [hf a fun h => by omega]
  exact hsv a ha

/-- A store into the frame's slot `top - k` (`c` the word `-k`), below the saves. -/
theorem fr_slot {env : EnvH} {top : Word} {X Y : MachineState}
    (h : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 0x68) X Y) (c : Word) {k : Nat}
    (hc : c.toNat + k = 2 ^ 64) (hk1 : 0x68 < k) (hk2 : env.stackLimit.toNat + k ≤ top.toNat) (v : Word) :
    FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 0x68) X (Y.setMem (top + c) v) :=
  h.setMem (by rw [subK hc (by omega)]; omega)

/-- **The new buffer in the post's terms**: in the live set, fresh, a `PostRel` at the call's charge. -/
theorem post_new {env : EnvH} {live : List Hole} {τ n P : Nat} {g : LHeap} {M : MachineState}
    (hA : AllocAt env.alloc M g (⟨P, alignSize (8 * n)⟩ :: live)) (hhi : g.list.hi ≤ τ + alignSize (8 * n)) :
    PostRel live [] τ (alignSize (8 * n)) ([⟨P, alignSize (8 * n)⟩] ++ live) := by
  refine ⟨fun b hb _ => List.mem_append_right _ hb, fun b hb hn => ?_⟩
  rcases List.mem_append.1 hb with h | h
  · rw [List.mem_singleton.1 h]
    have := hA.1.2.2.1.stop_le_hi (List.mem_cons_self ..)
    omega
  · exact absurd h hn

/-- `alignSize (8 n)` bounds `8 n`. -/
theorem le_alignSize (x : Nat) : x ≤ alignSize x := by
  unfold alignSize alignUp minSize
  have : x ≤ max x 16 := le_max_left _ _
  omega

/-- The charge of a nonempty buffer. -/
theorem atP_eq {s : Model.SubspaceRust} {regs : Reg → Word} {m : MachineState} (h : s.roots.length ≠ 0) :
    atP s regs m = alignSize (8 * s.roots.length) := by
  simp [atP, abuf, h, GenF.Layouts.K.byteSize]

/-- The header's three words over `B0`. -/
def hdr3 (B0 : MachineState) (top sret cap ptr : Word) : MachineState :=
  ((B0.setMem (spF top) sret).setMem (top + 0xffffffffffffff80#64) cap).setMem (top + 0xffffffffffffff88#64) ptr

theorem hdrH_hdr3 (B0 : MachineState) (top sret cap ptr : Word) : HdrH (hdr3 B0 top sret cap ptr) top sret cap ptr := by
  unfold hdr3 HdrH spF
  refine ⟨?_, ?_, ?_⟩
  · rw [off_ne (by decide), off_ne (by decide)]; simp
  · rw [off_ne (by decide)]; simp
  · simp

theorem hdr3_frame {env : EnvH} {B0 : MachineState} {top sret cap ptr : Word}
    (hlim : env.stackLimit.toNat + 0xc0 ≤ top.toNat) :
    FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 0x68) B0 (hdr3 B0 top sret cap ptr) :=
  fr_slot (fr_slot (fr_slot (FrameW.refl _ _) _ (k := 0xc0) rfl (by omega) hlim _) _ (k := 0x80) rfl (by omega)
    (by omega) _) _ (k := 0x78) rfl (by omega) (by omega) _

/-- **The exit after an allocation, the zip empty.** -/
theorem exit_alloc {env : EnvH} {s : Model.SubspaceRust} {live : List Hole} {τ : Nat} {regs : Reg → Word}
    {m : MachineState} {P : Nat} {g : LHeap} {B0 : MachineState} {R : Reg → Word}
    (hlim : env.stackLimit.toNat + 0xc0 ≤ (regs .x2).toNat) (hn0 : s.roots.length ≠ 0)
    (hc0 : min s.roots.length s.inverses.length = 0) (hB : AllocB env live τ s.roots.length regs m P g B0)
    (h2 : R .x2 = spF (regs .x2)) :
    ExitI env s live τ regs m R ((hdr3 B0 (regs .x2) (regs .x10) (BitVec.ofNat 64 s.roots.length)
      (BitVec.ofNat 64 P)).setMem (regs .x2 + 0xffffffffffffff90#64) 0#64) := by
  obtain ⟨hA, hfr, hhi, hb1, hb2, hb3, hF, hsv, hS, hc⟩ := hB
  have hP : P < 2 ^ 64 := by have := env.layout; have := env.staticHi.isLt; omega
  obtain ⟨hA', hF', -, hS', hc'⟩ := frame_stores hlim hA hF hsv hS hc
    (fr_slot (hdr3_frame hlim) 0xffffffffffffff90#64 (k := 0x70) rfl (by omega) (by omega) _) (by simp [hdr3])
  obtain ⟨-, -, hsv3, -, -⟩ := frame_stores hlim hA hF hsv hS hc (hdr3_frame hlim)
    (by simp [hdr3] : (hdr3 B0 (regs .x2) (regs .x10) (BitVec.ofNat 64 s.roots.length)
      (BitVec.ofNat 64 P)).code = B0.code)
  have h8 := le_alignSize (8 * s.roots.length)
  refine ⟨BitVec.ofNat 64 P, [⟨P, alignSize (8 * s.roots.length)⟩], g, _, h2, hsv3, hdrH_hdr3 .., ?_,
    .inr ⟨by omega, _, rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hP], rfl⟩,
    by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hP]; have := env.layout; have := env.staticHi.isLt; omega,
    fun j hj => ?_, hA', by rw [atP_eq hn0]; exact post_new hA hhi, by simpa using hfr, by simpa using ⟨hb1, hb2⟩,
    hF', hS', hc'⟩
  · intro a _; rw [hc0]
  · rw [Model.SubspaceRust.at, Rv64mc.Proof.Whir.SubspaceAtW.length_at, hc0] at hj; omega

theorem spills_frame {env : EnvH} {X : MachineState} {top ip rp : Word} {c : Nat}
    (hlim : env.stackLimit.toNat + 0xc0 ≤ top.toNat) :
    FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 0x68) X (spills X top c ip rp) :=
  fr_slot (fr_slot (fr_slot (fr_slot (fr_slot (fr_slot (fr_slot (FrameW.refl _ _) 0xffffffffffffff78#64
    (k := 0x88) rfl (by omega) (by omega) _) 0xffffffffffffff70#64 (k := 0x90) rfl (by omega) (by omega) _)
    0xffffffffffffff68#64 (k := 0x98) rfl (by omega) (by omega) _) 0xffffffffffffff60#64 (k := 0xa0) rfl
    (by omega) (by omega) _) 0xffffffffffffff58#64 (k := 0xa8) rfl (by omega) (by omega) _) 0xffffffffffffff50#64
    (k := 0xb0) rfl (by omega) (by omega) _) 0xffffffffffffff48#64 (k := 0xb8) rfl (by omega) (by omega) _

theorem spills_x50 (X : MachineState) (top ip rp : Word) (c : Nat) :
    (spills X top c ip rp).getMem (top + 0xffffffffffffff90#64) = X.getMem (top + 0xffffffffffffff90#64) := by
  unfold spills
  rw [off_ne (by decide), off_ne (by decide), off_ne (by decide), off_ne (by decide), off_ne (by decide),
    off_ne (by decide), off_ne (by decide)]

/-- **The loop's head at its first iteration, after an allocation.** -/
theorem loop_alloc {env : EnvH} {s : Model.SubspaceRust} {live : List Hole} {τ : Nat} {regs : Reg → Word}
    {m : MachineState} {P : Nat} {g : LHeap} {B0 : MachineState} {R : Reg → Word} {rp ip : Word}
    (hlim : env.stackLimit.toNat + 0xc0 ≤ (regs .x2).toNat)
    (hc0 : 0 < min s.roots.length s.inverses.length) (hB : AllocB env live τ s.roots.length regs m P g B0)
    (hrA : Arr m live rp s.roots) (hiA : Arr m live ip s.inverses)
    (h2 : R .x2 = spF (regs .x2)) (h9 : R .x9 = regs .x12) (h19 : R .x19 = BitVec.ofNat 64 P)
    (h20 : R .x20 = BitVec.ofNat 64 s.roots.length) (h21 : R .x21 = 0#64) (h22 : R .x22 = 0#64)
    (h24 : R .x24 = 0x0000ffff0000ffff#64) :
    LoopI env s live τ regs m 0 R (spills ((hdr3 B0 (regs .x2) (regs .x10) (BitVec.ofNat 64 s.roots.length)
      (BitVec.ofNat 64 P)).setMem (regs .x2 + 0xffffffffffffff90#64) 0#64) (regs .x2)
        (min s.roots.length s.inverses.length) ip rp) := by
  obtain ⟨hA, hfr, hhi, hb1, hb2, hb3, hF, hsv, hS, hc⟩ := hB
  have hP : P < 2 ^ 64 := by have := env.layout; have := env.staticHi.isLt; omega
  have hX := fr_slot (hdr3_frame (sret := regs .x10) (cap := BitVec.ofNat 64 s.roots.length)
    (ptr := BitVec.ofNat 64 P) (B0 := B0) hlim) 0xffffffffffffff90#64 (k := 0x70) rfl (by omega) (by omega) 0#64
  obtain ⟨hA', hF', -, hS', hc'⟩ := frame_stores hlim hA hF hsv hS hc (hX.trans (spills_frame hlim) fun _ h => h)
    (by simp [spills, hdr3])
  obtain ⟨-, -, hsvX, -, -⟩ := frame_stores hlim hA hF hsv hS hc hX (by simp [hdr3])
  obtain ⟨d1, d2, d3⟩ := hdrH_hdr3 B0 (regs .x2) (regs .x10) (BitVec.ofNat 64 s.roots.length) (BitVec.ofNat 64 P)
  refine ⟨rp, ip, ⟨P, alignSize (8 * s.roots.length)⟩, g, hc0, hrA, hiA, h2, ?_, h19, h20, h21, h22, h24,
    ⟨_, hsvX, ⟨?_, ?_, ?_⟩, fun a _ => (setMem_same ?_ a).symm⟩, fun j hj => absurd hj (Nat.not_lt_zero _), hA',
    hfr,
    rfl, ?_, hb1, hb2, hb3, hF', hS', hc'⟩
  · rw [h9]; simp [bas, BF64.toBitVec_ofBitVec]
  · unfold spF at d1 ⊢; rw [off_ne (by decide)]; exact d1
  · rw [off_ne (by decide)]; exact d2
  · rw [off_ne (by decide)]; exact d3
  · rw [spills_x50]; simp
  · have := hA.1.2.2.1.stop_le_hi (List.mem_cons_self ..)
    simp only [Hole.stop] at this ⊢
    omega

/-- **The exit without an allocation**: `roots` empty, the dangling pointer `8`. -/
theorem exit_empty {env : EnvH} {s : Model.SubspaceRust} {live : List Hole} {τ : Nat} {regs : Reg → Word}
    {m : MachineState} {g : LHeap} {R : Reg → Word} (hlim : env.stackLimit.toNat + 0xc0 ≤ (regs .x2).toNat)
    (hn : s.roots.length = 0) (hA : AllocAt env.alloc m g live) (hst : env.Static m) (h2 : R .x2 = spF (regs .x2)) :
    ExitI env s live τ regs m R ((hdr3 (pro m (regs .x2) regs) (regs .x2) (regs .x10)
      (BitVec.ofNat 64 s.roots.length) 8#64).setMem (regs .x2 + 0xffffffffffffff90#64) 0#64) := by
  have hp := pro_frame (regs := regs) (m := m) (env := env) (top := regs .x2) (by omega)
  have hF : FrameW (HeapW env live [] (SretOut GenF.Layouts.Vec.byteSize) regs m) m (pro m (regs .x2) regs) :=
    hp.mono fun a h => HeapW.stack h.1 h.2
  have hS : env.Static (pro m (regs .x2) regs) :=
    env.static_frameW hst hp fun a h => .inr (by have := env.layout; omega)
  have hc : (pro m (regs .x2) regs).code = m.code := by simp [pro]
  have hsv : SavedH m (regs .x2) regs (pro m (regs .x2) regs) := fun _ _ => rfl
  have hA1 := allocAt_stack (top := regs .x2) hA hp
  obtain ⟨hA', hF', -, hS', hc'⟩ := frame_stores hlim hA1 hF hsv hS hc
    (fr_slot (hdr3_frame hlim) 0xffffffffffffff90#64 (k := 0x70) rfl (by omega) (by omega) _) (by simp [hdr3])
  obtain ⟨-, -, hsv3, -, -⟩ := frame_stores hlim hA1 hF hsv hS hc (hdr3_frame hlim)
    (by simp [hdr3] : (hdr3 (pro m (regs .x2) regs) (regs .x2) (regs .x10) (BitVec.ofNat 64 s.roots.length)
      8#64).code = (pro m (regs .x2) regs).code)
  have hc0 : min s.roots.length s.inverses.length = 0 := by omega
  refine ⟨8#64, [], g, _, h2, hsv3, hdrH_hdr3 .., fun a _ => by rw [hc0], .inl ⟨by omega, rfl⟩,
    by rw [hn]; decide, fun j hj => ?_, hA', ⟨fun b hb _ => hb, fun b hb hn => absurd hb hn⟩, by simp,
    by simp, hF', hS', hc'⟩
  rw [Model.SubspaceRust.at, Rv64mc.Proof.Whir.SubspaceAtW.length_at, hc0] at hj; omega

theorem ofNat_shl3 {a : Nat} (h : 8 * a < 2 ^ 64) : BitVec.ofNat 64 a <<< 3 = BitVec.ofNat 64 (8 * a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]
  omega

theorem ofNat_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a < BitVec.ofNat 64 b ↔ a < b := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem ofNat_le {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b ↔ a ≤ b := by
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

end Rv64mc.ProofF.Whir.SubspaceAt
