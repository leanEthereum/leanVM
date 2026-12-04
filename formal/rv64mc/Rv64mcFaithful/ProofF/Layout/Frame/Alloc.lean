/-
  Rv64mcFaithful.ProofF.Layout.Frame.Alloc

  **Inlined allocation sites, for any frame** (`Tables/T16.lean`'s `allocS` and `Tables/T8.lean`'s `allocG` over
  `BaseG`): the allocator called from the frame's `sp` (`AffSpecT`'s `.site`, its result's header in three words of
  a scratch slot), the allocator's `used` updated, then, for `allocG`, stores into the new block and a window of
  scratch slots. Each keeps `BaseG` at the bound raised by `alignSize s` with the block added, and the words outside
  what it wrote (`KpO`, or `KpG` for two windows).

  ## Main definitions

  * `KpG`: the frame slots outside a set and the words of the blocks in use as in a starting memory

  ## Main results

  * `KpG.form`, `KpG.flushes`, `notStep_sl`, `site_keep`, `allocS`, `allocG`
-/

import Rv64mcFaithful.ProofF.Layout.Frame.Call
import Rv64mcFaithful.ProofF.Auto.Site

namespace Rv64mc.ProofF.Layout.Frame

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl flushes_keepG frameW_ne)
open Rv64mc.ProofF.Auto (allocAt_frame keepA_out)

variable {Λ : Lay} {V : Ent} {need : Nat} {fd : Lfundef (Op Reg) Reg}

/-- **The frame slots outside `P` and the words of the blocks in use `lv`** as in `Ms` (`KpO` for any set). -/
def KpG (Λ : Lay) (V : Ent) (lv : List Hole) (P : Nat → Prop) (Ms M : MachineState) : Prop :=
  (∀ o', o' < Λ.fs → ¬ P o' → M.getMem (sl V.sp o') = Ms.getMem (sl V.sp o')) ∧
    ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = Ms.getMem a

theorem KpG.form {lv : List Hole} {P : Nat → Prop} {Ms M : MachineState} (hK : KpG Λ V lv P Ms M) {a : Nat}
    (ha : a + 24 ≤ Λ.fs) (hw : ∀ o', P o' → o' < a ∨ a + 24 ≤ o') {f : Form} {bs : List Hole}
    (hF : FormAtH Ms (sl V.sp a) f bs) (hbs : ∀ b ∈ bs, b ∈ lv) : FormAtH M (sl V.sp a) f bs :=
  hF.keep (frameW_ne Ms M) (fun k hk h => h (by
      rw [addN]; exact hK.1 _ (by omega) fun hp => by have := hw _ hp; omega))
    fun b hb x h1 h2 h => h (hK.2 b (hbs b hb) x ⟨h1, h2⟩)

theorem KpG.flushes {lv : List Hole} {P : Nat → Prop} {Ms M : MachineState} (hK : KpG Λ V lv P Ms M) {a : Nat}
    (ha : a + 48 ≤ Λ.fs) (hw : ∀ o', P o' → o' < a ∨ a + 48 ≤ o') {f : Flushes} {bs : List Hole}
    (hF : FlushesAtH Ms (sl V.sp a) f bs) (hbs : ∀ b ∈ bs, b ∈ lv) : FlushesAtH M (sl V.sp a) f bs :=
  flushes_keepG (frameW_ne Ms M) (fun k hk h => h (by
      rw [addN]; exact hK.1 _ (by omega) fun hp => by have := hw _ hp; omega)) hF
    fun b hb x h1 h2 h => h (hK.2 b (hbs b hb) x ⟨h1, h2⟩)

/-- A frame slot is not in a step's write set. -/
theorem notStep_sl (hC : Ctx Λ V need fd) {lv : List Hole} {o : Nat} (ho : o < Λ.fs) :
    ¬ StepW V.env lv V.sp (sl V.sp o) := by
  have e := sl_toNat hC ho
  have hfr := hC.fr
  have hss := V.env.stat_le_stack
  have hae := hC.hae
  rw [hae] at hss; simp only [AllocEnv.image] at hss
  rintro (h | h | h | ⟨-, h, -⟩)
  · omega
  · exact h
  · rw [hae] at h; simp only [AllocEnv.image] at h; omega
  · rw [hae] at h; simp only [AllocEnv.image] at h; omega

/-- **A frame slot outside an allocation's result** is kept by the allocator's call. -/
theorem site_keep (hC : Ctx Λ V need fd) {lv : List Hole} {o o' : Nat} {M m1 : MachineState}
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = sl V.sp o ∨ a = sl V.sp o + 8 ∨ a = sl V.sp o + 16) M m1)
    (ho : o + 24 ≤ Λ.fs) (ho' : o' < Λ.fs) (hw : o' < o ∨ o + 24 ≤ o') :
    m1.getMem (sl V.sp o') = M.getMem (sl V.sp o') := by
  have e := sl_toNat hC ho'
  have e0 := sl_toNat hC (o := o) (by omega)
  have hfr := hC.fr
  refine hf1 _ fun h => ?_
  rcases h with h | h | h | h
  · exact notStep_sl hC ho' h
  · have := congrArg BitVec.toNat h; rw [e, e0] at this; omega
  · have := congrArg BitVec.toNat h; rw [e, BitVec.toNat_add, e0] at this; simp at this; omega
  · have := congrArg BitVec.toNat h; rw [e, BitVec.toNat_add, e0] at this; simp at this; omega

/-- **An inlined allocation of `s` bytes, its result in the scratch slot `sp + o`**, `used` updated after it, the
registers' invariant given: `BaseG` at `D + alignSize s` with the block added, and `KpO` for the blocks in use
before. -/
theorem allocS (hC : Ctx Λ V need fd) {D s o : Nat} (ho1 : Λ.lo ≤ o) (ho2 : o + 24 ≤ Λ.hi) {B : List Hole}
    {r r' : Reg → Word} {M m1 : MachineState} {g g' : LHeap} {lv : List Hole} {q : Nat} {v : Word}
    (hB : BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv)
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + BitVec.ofNat 64 o ∨
      a = V.sp + BitVec.ofNat 64 o + 8 ∨ a = V.sp + BitVec.ofNat 64 o + 16) M m1)
    (hD : Auto.AllocNew V.env g lv (V.τ + D) s 8 q g' (m1.setMem 2684362760#64 v))
    (hst : V.env.Static (m1.setMem 2684362760#64 v)) (hc : m1.code = M.code) (h2 : r' .x2 = V.sp)
    (hkr : Λ.Kr V.R0 r') :
    BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize s) (B ++ [⟨q, alignSize s⟩]) r'
      (m1.setMem 2684362760#64 v) g' (⟨q, alignSize s⟩ :: lv) ∧
      KpO Λ V lv o 24 M (m1.setMem 2684362760#64 v) := by
  have hfr := hC.fr
  have hh := hC.hifs
  have hae := hC.hae
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  have e0 : (V.sp + BitVec.ofNat 64 o).toNat = V.sp.toNat + o := toNat_add_ofNat (by omega)
  have e8 : (V.sp + BitVec.ofNat 64 o + 8).toNat = V.sp.toNat + o + 8 := by
    rw [BitVec.toNat_add, e0]; simp; omega
  have e16 : (V.sp + BitVec.ofNat 64 o + 16).toNat = V.sp.toNat + o + 16 := by
    rw [BitVec.toNat_add, e0]; simp; omega
  have hx2 := hB.hsp
  have hFr : FrameW (HeapW V.env lv [] (fun _ _ a => V.sp.toNat + o ≤ a.toNat ∧
      a.toNat < V.sp.toNat + o + 24) r M) M (m1.setMem 2684362760#64 v) := by
    refine (hf1.mono fun a ha => ?_).setMem ?_
    · rcases ha with h | rfl | rfl | rfl
      · exact h.heapW (fun b hb _ => hb) (by rw [hx2])
      · exact .inr (.inl ⟨by omega, by omega⟩)
      · exact .inr (.inl ⟨by omega, by omega⟩)
      · exact .inr (.inl ⟨by omega, by omega⟩)
    · exact .inr (.inr (.inl ⟨by rw [i1]; rfl, by rw [i1, i2]; decide⟩))
  exact base_call hC hB (regs := r) (bufs := [⟨q, alignSize s⟩]) hx2 (fun a ha => ha) ho1 ho2
    hD.mem (hD.postRel []) (by simp) (by simpa using hD.fresh) hFr hst
    (by simp only [MachineState.code_setMem, hc]) h2 hkr

/-- **An inlined allocation of `s` bytes, its result in the slots `[o, o + 24)`, then stores into the new block and
into the frame window `[w0, w1)`**, both windows within the scratch slots `[lo, hi)`, the registers' invariant
given: `BaseG` at `D + alignSize s` with the block added, and `KpG` of the two windows for the blocks in use
before. -/
theorem allocG (hC : Ctx Λ V need fd) {D s o w0 w1 lo hi : Nat} {B : List Hole} {r r' : Reg → Word}
    {M m1 M' : MachineState} {g g' : LHeap} {lv : List Hole} {q : Nat} {v : Word}
    (hlo : Λ.lo ≤ lo) (hhi : hi ≤ Λ.hi) (ho1 : lo ≤ o) (ho2 : o + 24 ≤ hi) (hw1 : lo ≤ w0) (hw2 : w1 ≤ hi)
    (hB : BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv)
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = sl V.sp o ∨ a = sl V.sp o + 8 ∨ a = sl V.sp o + 16) M m1)
    (hD : Auto.AllocNew V.env g lv (V.τ + D) s 8 q g' (m1.setMem 2684362760#64 v))
    (hf2 : FrameW (fun a => (q ≤ a.toNat ∧ a.toNat < q + alignSize s) ∨ FW V w0 w1 a ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat)) (m1.setMem 2684362760#64 v) M')
    (hst : V.env.Static M') (hc : M'.code = M.code) (h2 : r' .x2 = V.sp) (hkr : Λ.Kr V.R0 r') :
    BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize s) (B ++ [⟨q, alignSize s⟩]) r' M' g'
      (⟨q, alignSize s⟩ :: lv) ∧
      KpG Λ V lv (fun o' => (o ≤ o' ∧ o' < o + 24) ∨ (w0 ≤ o' ∧ o' < w1)) M M' := by
  have hfr := hC.fr
  have hh := hC.hifs
  have hae := hC.hae
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  have hss := V.env.stat_le_stack
  have hlo' := hD.lo
  have hhi' := hD.hi
  have e0 : (sl V.sp o).toNat = V.sp.toNat + o := sl_toNat hC (by omega)
  have e8 : (sl V.sp o + 8).toNat = V.sp.toNat + o + 8 := by rw [BitVec.toNat_add, e0]; simp; omega
  have e16 : (sl V.sp o + 16).toNat = V.sp.toNat + o + 16 := by rw [BitVec.toNat_add, e0]; simp; omega
  have hblk : ∀ a : Word, q ≤ a.toNat → a.toNat < q + alignSize s → (⟨q, alignSize s⟩ : Hole).Mem a.toNat :=
    fun a h1 h3 => by simp only [Hole.Mem, Hole.stop]; omega
  have hA' : AllocAt V.env.alloc M' g' (⟨q, alignSize s⟩ :: lv) := allocAt_frame hD.mem hf2 fun a ha => by
    rcases ha with ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact hD.keepA (hblk a h1 h3)
    · exact keepA_out hD.mem.1 (by omega)
    · exact keepA_out hD.mem.1 (by omega)
  have hx2 := hB.hsp
  have hFr : FrameW (HeapW V.env lv [] (fun _ _ a => (V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + 24) ∨
      FW V w0 w1 a) r M) M M' := by
    refine FrameW.trans ((hf1.mono fun a ha => ?_).setMem ?_) hf2 fun a ha => ?_
    · rcases ha with h | rfl | rfl | rfl
      · exact h.heapW (fun b hb _ => hb) (by rw [hx2])
      · exact .inr (.inl (.inl ⟨by omega, by omega⟩))
      · exact .inr (.inl (.inl ⟨by omega, by omega⟩))
      · exact .inr (.inl (.inl ⟨by omega, by omega⟩))
    · exact .inr (.inr (.inl ⟨by rw [i1]; rfl, by rw [i1, i2]; decide⟩))
    · rcases ha with ⟨h1, h3⟩ | h | ⟨h1, h3⟩
      · exact (hD.stepW (sp := V.sp) (hblk a h1 h3)).heapW (fun b hb _ => hb) (by rw [hx2])
      · exact .inr (.inl (.inr h))
      · exact .inl ⟨h1, by rw [hx2]; exact h3⟩
  rw [hae] at hss; simp only [AllocEnv.image] at hss
  refine ⟨(base_call hC hB (regs := r) (bufs := [⟨q, alignSize s⟩]) (o := lo) (n := hi - lo) hx2
    (fun a ha => by rcases ha with h | h; omega; unfold FW at h; omega) hlo (by omega) hA' (hD.postRel [])
    (by simp) (by simpa using hD.fresh) hFr hst hc h2 hkr).1, fun o' ho' hP => hFr _ fun h => ?_,
    fun c hc a ha => hFr _ fun h => ?_⟩
  · have e := sl_toNat hC ho'
    rcases h with h | h | h | ⟨-, h, -⟩
    · rw [hx2] at h; omega
    · rcases h with h | h
      · exact hP (.inl ⟨by omega, by omega⟩)
      · unfold FW at h; exact hP (.inr ⟨by omega, by omega⟩)
    · rw [hae] at h; simp only [AllocEnv.image] at h; omega
    · rw [hae] at h; simp only [AllocEnv.image] at h; omega
  · have hb := blk_heap hC hB.heap.1 hc
    have ha' := ha
    simp only [Hole.Mem, Hole.stop] at ha'
    rcases h with h | h | h | ⟨-, -, hp⟩
    · omega
    · rcases h with h | h
      · omega
      · unfold FW at h; omega
    · rw [hae] at h; simp only [AllocEnv.image] at h; omega
    · exact hp ⟨c, hc, by simp, ha⟩

end Rv64mc.ProofF.Layout.Frame

/-- info: 'Rv64mc.ProofF.Layout.Frame.allocS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Frame.allocS

/-- info: 'Rv64mc.ProofF.Layout.Frame.allocG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Frame.allocG
