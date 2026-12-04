/-
  Rv64mcFaithful.ProofF.Layout.FlushesArith.TBase

  **The tail's state after the result is moved to `sret`** (labels 796 to 879 of `flushes_arith`): `s1` is a scratch
  register from label 799 on and the memory differs from the entry's in `sret`'s 48 bytes, so the tail's cuts hold
  `BaseG` at a frame without `s1` (`layT`) against the memory `Mm` right after the move, the move's frame against the
  entry's memory, and the `Flushes` at `sret`. A free keeps the state (`tb_free`).

  ## Main definitions

  * `layT`, `OutW`, `TB`

  ## Main results

  * `sret_loc`, `sret_out`, `tb_free`, `tb_regs`, `tb_perm`
-/

import Rv64mcFaithful.ProofF.Layout.FlushesArith.Drop
import Rv64mcFaithful.ProofF.Layout.Tables.T9b
import Rv64mcFaithful.ProofF.Layout.Tables.T14
import Rv64mcFaithful.ProofF.Layout.Tables.Move

namespace Rv64mc.ProofF.Layout.FlushesArith

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl flushes_keepG)
open Rv64mc.GenF.Verifier.Layout.FlushesArith (Link tmpl)

namespace T

/-- `flushes_arith`'s frame without `sret` in `s1`. -/
abbrev layT : Frame.Lay := ⟨0x1a0, 0, 0x138, Saved, fun _ _ => True⟩

/-- The contract's write set: `StepW` of the entry or `sret`'s 48 bytes. -/
def OutW (V : Ent) (a : Word) : Prop :=
  StepW V.env V.live (V.sp + 0x1a0#64) a ∨
    ((V.R0 .x10).toNat ≤ a.toNat ∧ a.toNat < (V.R0 .x10).toNat + GenF.Layouts.Flushes.byteSize)

/-- **The tail's state**: `BaseG` at `layT` against the memory `Mm` after the move, the move within `OutW`, the
`Flushes` at `sret` owning `bF`, the other blocks `B`, the allocator's registers, the words kept against `Ms`. -/
def TB (V : Ent) (D : Nat) (bF B : List Hole) (Ms : MachineState) (r : Reg → Word) (M : MachineState) (g : LHeap)
    (lv : List Hole) : Prop :=
  (∃ Mm, Frame.BaseG layT V.env V.sp V.R0 Mm V.live V.τ D (B ++ bF) r M g lv ∧ FrameW (OutW V) V.m0 Mm ∧
    Mm.code = V.m0.code) ∧
  FlushesAtH M (V.R0 .x10) (flushesArithRust V.op V.mul) bF ∧ Alc r ∧ Kp V lv Ms M

variable {V : Ent} {L : Link} {need : Nat}

theorem Ok.ctxT (hO : Ok V L need) : Frame.Ctx layT V.g need (tmpl L) :=
  let c := hO.ctx
  ⟨c.hp, c.hae, c.top, c.spN, c.stk, c.fsn, c.fs16, c.al, c.win, c.hheap, c.lohi, c.hifs, c.km,
    fun _ _ _ _ => trivial⟩

/-- **`sret`'s 48 bytes**: 8-aligned, on the caller's stack or inside a block in use at entry. -/
theorem sret_loc (hO : Ok V L need) : (V.R0 .x10).toNat % 8 = 0 ∧
    ((V.top.toNat ≤ (V.R0 .x10).toNat ∧ (V.R0 .x10).toNat + 48 ≤ 0xc0000000) ∨
      ∃ c ∈ V.live, c.addr ≤ (V.R0 .x10).toNat ∧ (V.R0 .x10).toNat + 48 ≤ c.stop) := by
  have hsr := hO.fx.pre.2
  rw [hO.fx.hsp, sp_add] at hsr
  obtain ⟨hs8, hs⟩ := hsr
  simp only [GenF.Layouts.Flushes.byteSize] at hs
  refine ⟨hs8, ?_⟩
  rcases hs with h | ⟨c, hc, -, h1, h2⟩
  · exact .inl h
  · exact .inr ⟨c, hc, h1, h2⟩

/-- **`sret` is outside every step's write set** whose blocks in use hold the entry's. -/
theorem sret_out (hO : Ok V L need) {lv : List Hole} {M : MachineState} {g : LHeap}
    (hA : AllocAt V.env.alloc M g lv) (hl : ∀ c ∈ V.live, c ∈ lv) {a : Word}
    (ha : (V.R0 .x10).toNat ≤ a.toNat ∧ a.toNat < (V.R0 .x10).toNat + 48) : ¬ StepW V.env lv V.sp a := by
  intro hw
  have hfr := hO.fr
  have hss := V.env.stat_le_stack
  rw [hO.fx.hae] at hss; simp only [AllocEnv.image] at hss
  have hw' := Frame.stepW_img hO.ctx hw
  simp only [Ent.g] at hw'
  rcases (sret_loc hO).2 with h | ⟨c, hc, h1, h2⟩
  · rcases hw' with h' | h' | h' <;> omega
  · have hb := fa_blk_bd hO hA (hl c hc)
    simp only [Hole.stop] at h2
    rcases hw' with h' | h' | ⟨-, -, h'⟩
    · omega
    · omega
    · exact h' c (hl c hc) (by simp only [Hole.Mem, Hole.stop]; omega)

/-- **A step keeps the `Flushes` at `sret`**, its blocks in use after it. -/
theorem sret_keep (hO : Ok V L need) {lv : List Hole} {M M' : MachineState} {g : LHeap}
    (hA : AllocAt V.env.alloc M' g lv) (hl : ∀ c ∈ V.live, c ∈ lv) (hF : FrameW (StepW V.env lv V.sp) M M')
    {f : Flushes} {bs : List Hole} (hf : FlushesAtH M (V.R0 .x10) f bs) (hbs : ∀ b ∈ bs, b ∈ lv) :
    FlushesAtH M' (V.R0 .x10) f bs := by
  have hfr := hO.fr
  have h8 := (sret_loc hO).2
  refine flushes_keepG hF (fun o ho => sret_out hO hA hl ?_) hf fun b hb x h1 h2 hw => ?_
  · have hx : (V.R0 .x10).toNat + 48 ≤ 2 ^ 64 := by
      rcases h8 with h | ⟨c, hc, -, h2⟩
      · omega
      · have := fa_blk_bd hO hA (hl c hc); simp only [Hole.stop] at h2; omega
    rw [toNat_add_ofNat (by omega)]; omega
  · have hb' := fa_blk_bd hO hA (hbs b hb)
    have hss := V.env.stat_le_stack
    rw [hO.fx.hae] at hss; simp only [AllocEnv.image] at hss
    have hw' := Frame.stepW_img hO.ctx hw
    simp only [Ent.g] at hw'
    rcases hw' with h' | h' | ⟨-, -, h'⟩
    · omega
    · omega
    · exact h' b (hbs b hb) ⟨h1, h2⟩

/-- **`BaseG` without a freed block**, against any memory `Mm` (`Frame.base_free` at `Mm`). -/
theorem base_freeM (hO : Ok V L need) {D : Nat} {B : List Hole} {r r' : Reg → Word} {Mm M M2 : MachineState}
    {g : LHeap} {lv : List Hole} {b : Hole} {l' : HoleList} {u : Nat}
    (hB : Frame.BaseG layT V.env V.sp V.R0 Mm V.live V.τ D B r M g lv) (hb : b ∈ B)
    (hd : g.list.deallocate b.addr b.size = some l') (hA : AllocAt V.env.alloc M2 ⟨l', u⟩ (lv.erase b))
    (hF : FrameW (StepW V.env (lv.erase b) V.sp) M M2) (hS : V.env.Static M2) (hc : M2.code = M.code)
    (h2 : r' .x2 = V.sp) :
    Frame.BaseG layT V.env V.sp V.R0 Mm V.live V.τ D (B.erase b) r' M2 ⟨l', u⟩ (lv.erase b) := by
  obtain ⟨-, hkm, -, ⟨hA0, hp, hbs, hhi⟩, hF0, -, hcd⟩ := hB
  have hC := Ok.ctxT hO
  have hfr := hC.fr
  have hbl : b ∈ lv := hp.symm.subset (List.mem_append_left _ hb)
  have hbn : b ∉ V.live := (hbs b hb).1
  have hp' : (lv.erase b).Perm (B.erase b ++ V.live) := by
    rw [← List.erase_append_left _ hb]; exact hp.erase b
  have hlv : ∀ c ∈ V.live, c ∈ lv.erase b := fun c hc =>
    (List.mem_erase_of_ne fun e => hbn (by rw [← e]; exact hc)).2 (hp.symm.subset (List.mem_append_right _ hc))
  refine ⟨h2, hC.km M M2 (fun o ho _ => Frame.stepW_sl hC hF ho) hkm, trivial, ⟨hA, hp', fun c hc => hbs c
    (List.mem_of_mem_erase hc), le_trans (Canon.dealloc_hi hA0.1.2.2.1 hbl hd) hhi⟩,
    FrameW.trans hF0 hF fun a h => h.mono hlv ?_, hS, hc.trans hcd⟩
  have := hO.fr
  rw [show V.sp + BitVec.ofNat 64 layT.fs = V.top from sp_add V]; omega

/-- **A free site of a block of `TB`'s `B`**: after `deallocate` and the `used` update, `TB` without the block at
any registers with `sp` and the allocator's. -/
theorem tb_free (hO : Ok V L need) {D : Nat} {bF B : List Hole} {Ms : MachineState} {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} {b : Hole} (hT : TB V D bF B Ms r M g lv) (hb : b ∈ B)
    {regs r1 : Reg → Word} {m1 : MachineState} (h2 : regs .x2 = V.sp)
    (h10 : (regs .x10).toNat = V.env.alloc.heap + 8) (h11 : (regs .x11).toNat = b.addr)
    (h13 : alignSize (regs .x13).toNat = b.size)
    (hf : FrameW (Alloc.Hyps.DeallocW V.env g.list regs M) M m1) (hpost : Alloc.Hyps.DeallocPost g.list regs M r1 m1)
    (hS : V.env.Static m1) (hc : m1.code = M.code) :
    ∃ g', ∀ r' : Reg → Word, r' .x2 = V.sp → Alc r' →
      TB V D bF (B.erase b) Ms r' (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) g' (lv.erase b) := by
  obtain ⟨⟨Mm, hB, hFm, hcm⟩, hF, -, hK⟩ := hT
  have hbB : b ∈ B ++ bF := List.mem_append_left _ hb
  have hbl : b ∈ lv := hB.heap.2.1.symm.subset (List.mem_append_left _ hbB)
  obtain ⟨l', hd, -, -, hA4, hF4⟩ := dealloc_site (offs_of_image hO.fx.hae) hB.heap.1 hbl h10 h11 h13 hf hpost
    (a := 2684362760#64) (by rw [hO.fx.hae]; rfl) rfl
  rw [h2] at hF4
  have hS2 : V.env.Static (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) := by
    have hlay := V.env.layout
    have hok := V.env.alloc_ok
    unfold AllocEnv.Ok at hok
    rw [hO.fx.hae] at hlay hok; simp only [AllocEnv.image] at hlay hok
    refine V.env.static_setMem hS ?_
    show 2684362760 < _ ∨ _ ≤ 2684362760; omega
  have hB2 := base_freeM hO hB hbB hd hA4 hF4 hS2 (by rw [MachineState.code_setMem, hc]) (r' := fun _ => V.sp) rfl
  rw [List.erase_append_left _ hb] at hB2
  have hlv : ∀ c ∈ V.live, c ∈ lv.erase b := fun c hc => hB2.heap.2.1.symm.subset (List.mem_append_right _ hc)
  have hbF : ∀ c ∈ bF, c ∈ lv.erase b := fun c hc =>
    hB2.heap.2.1.symm.subset (List.mem_append_left _ (List.mem_append_right _ hc))
  exact ⟨_, fun r' h2' hA' => ⟨⟨Mm, { hB2 with hsp := h2', kr := trivial }, hFm, hcm⟩,
    sret_keep hO hA4 hlv hF4 hF hbF, hA', hK.step hO hB.heap.1 (fun c hc => List.mem_of_mem_erase hc) hF4⟩⟩

/-- **`TB` at other registers** with `sp` and the allocator's, the memory unchanged. -/
theorem tb_regs {D : Nat} {bF B : List Hole} {Ms : MachineState} {r r' : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (hT : TB V D bF B Ms r M g lv) (h2 : r' .x2 = V.sp) (hA : Alc r') :
    TB V D bF B Ms r' M g lv :=
  let ⟨⟨Mm, hB, hFm, hcm⟩, hF, _, hK⟩ := hT
  ⟨⟨Mm, { hB with hsp := h2, kr := trivial }, hFm, hcm⟩, hF, hA, hK⟩

/-- **`TB` is up to a permutation of `B`.** -/
theorem tb_perm {D : Nat} {bF B B' : List Hole} {Ms : MachineState} {r : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (hT : TB V D bF B Ms r M g lv) (hp : B.Perm B') : TB V D bF B' Ms r M g lv :=
  let ⟨⟨Mm, hB, hFm, hcm⟩, hF, hA, hK⟩ := hT
  ⟨⟨Mm, { hB with heap := ⟨hB.heap.1, hB.heap.2.1.trans ((hp.append_right _).append_right _), fun b hb =>
    hB.heap.2.2.1 b ((hp.append_right _).symm.subset hb), hB.heap.2.2.2⟩ }, hFm, hcm⟩, hF, hA, hK⟩

end T

end Rv64mc.ProofF.Layout.FlushesArith

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.T.sret_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.T.sret_out

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.T.sret_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.T.sret_keep

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.T.base_freeM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.T.base_freeM

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.T.tb_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.T.tb_free
