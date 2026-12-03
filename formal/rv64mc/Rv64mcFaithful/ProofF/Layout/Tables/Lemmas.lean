/-
  Rv64mcFaithful.ProofF.Layout.Tables.Lemmas

  **What the parts of `tables`' proof share**: the frame's numbers from `Ok`, a window of frame slots `FW` as the
  write set of a run of stores, and what such a run keeps: `Base`, a block's bytes, a `Form` and a `Flushes` at a
  slot outside the window.

  ## Main definitions

  * `FW`: the frame slots from `sp + lo` to `sp + hi`

  ## Main results

  * `sp_add`, `Ok.fr`, `sl_toNat`, `fw_sl`, `fw_low`, `fw_out`, `blk_heap`, `fw_blk`
  * `base_keep`, `form_keep`, `flushes_keep`, `getMem_sl_ne`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.Parts
import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecForm

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link)

variable {V : Ent} {L : Link} {need : Nat}

theorem sp_add (V : Ent) : V.sp + 0x600#64 = V.top := by
  simp only [Ent.sp, BitVec.add_assoc]; exact BitVec.add_zero _

/-- **The frame's numbers**: `sp + 0x600 = top`, `need ≥ 0xc00` bytes of stack below `top`, the stack window. -/
theorem Ok.fr (hO : Ok V L need) : V.sp.toNat + 0x600 = V.top.toNat ∧ V.env.stackLimit.toNat + 0xc00 ≤ V.sp.toNat
    + 0x600 ∧ V.top.toNat ≤ 0xc0000000 ∧ 0xa0000000 ≤ V.env.stackLimit.toNat := by
  have hs := hO.fx.stk
  have hn := hO.fx.needLe
  rw [sp_add] at hs
  have ht := hO.pre.2.top_le
  have hl := hO.pre.2.stackLimit_ge
  simp only [GenF.Needs.Verifier.Layout.Tables] at hn
  have e : V.sp.toNat + 0x600 = V.top.toNat := by
    unfold Ent.sp; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  omega

theorem sl_toNat (hO : Ok V L need) {o : Nat} (ho : o < 0x600) : (sl V.sp o).toNat = V.sp.toNat + o := by
  have := hO.fr; exact toNat_add_ofNat (by omega)

/-- A frame slot is in the stack window. -/
theorem sl_win (hO : Ok V L need) {o w : Nat} (ho : o + w ≤ 0x600) :
    inWindow (V.sp + BitVec.ofNat 64 o) w = true := by
  have hf := hO.fr
  have e : (V.sp + BitVec.ofNat 64 o).toNat = V.sp.toNat + o := toNat_add_ofNat (by omega)
  exact inWindow_iff.2 (by omega)

/-- A store into a frame slot hits no code. -/
theorem sl_nc (hO : Ok V L need) {M : MachineState} (hc : M.code = V.m0.code) {o : Nat} (ho : o + 8 ≤ 0x600) :
    noCodeAt M (V.sp + BitVec.ofNat 64 o) 8 = true :=
  (hO.pre.2.after hc).noCodeAt (sl_win hO ho) (by decide)

/-- A frame slot at an 8-aligned offset is 8-aligned. -/
theorem sl_al (hO : Ok V L need) {o : Nat} (ho : o < 0x600) (h8 : o % 8 = 0) :
    (V.sp + BitVec.ofNat 64 o).toNat % 8 = 0 := by
  have := sl_toNat hO ho; have := hO.fx.al; rw [sp_add] at this; have := hO.fr; unfold sl at *; omega

/-- **The frame slots from `sp + lo` to `sp + hi`**, the write set of a run of stores into the frame. -/
def FW (V : Ent) (lo hi : Nat) (a : Word) : Prop := V.sp.toNat + lo ≤ a.toNat ∧ a.toNat < V.sp.toNat + hi

theorem fw_sl (hO : Ok V L need) {lo hi o : Nat} (h1 : lo ≤ o) (h2 : o < hi) (h3 : hi ≤ 0x600) :
    FW V lo hi (V.sp + BitVec.ofNat 64 o) := by
  have := sl_toNat hO (o := o) (by omega); unfold sl at this; unfold FW; omega

theorem fw_low (hO : Ok V L need) {lo hi : Nat} {M M' : MachineState} (h : FrameW (FW V lo hi) M M') {a : Word}
    (ha : a.toNat < V.env.stackLimit.toNat) : M'.getMem a = M.getMem a :=
  h a fun hw => by have := hO.fr; unfold FW at hw; omega

/-- A slot outside the window is kept. -/
theorem fw_out (hO : Ok V L need) {lo hi o : Nat} {M M' : MachineState} (h : FrameW (FW V lo hi) M M')
    (ho : o < 0x600) (hw : o < lo ∨ hi ≤ o) : M'.getMem (sl V.sp o) = M.getMem (sl V.sp o) :=
  h _ fun hx => by have := sl_toNat hO ho; unfold FW at hx; omega

/-- **A block in use lies in the image's heap**, below `0x78000000`. -/
theorem blk_heap (hO : Ok V L need) {M : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) {b : Hole} (hb : b ∈ lv) : b.addr + b.size ≤ 0x78000000 := by
  have hk := hA.1.2.2.1.block b hb
  have htp := hA.1.2.1
  have hae := hO.fx.hae
  rw [hae] at htp
  simp only [AllocEnv.image, Hole.stop] at htp hk
  omega

/-- A window of the frame misses every block in use. -/
theorem fw_blk (hO : Ok V L need) {M : MachineState} {g : LHeap} {lv : List Hole} (hA : AllocAt V.env.alloc M g lv)
    {lo hi : Nat} {b : Hole} (hb : b ∈ lv) (x : Word) (hx : x.toNat < b.addr + b.size) : ¬ FW V lo hi x := by
  have := blk_heap hO hA hb; have := hO.fr; unfold FW; omega

/-- **`Base` is kept by stores into a window of the frame** that misses the saves and `sret`. -/
theorem base_keep (hO : Ok V L need) {D : Nat} {B : List Hole} {r r' : Reg → Word} {M M' : MachineState}
    {g : LHeap} {lv : List Hole} {lo hi : Nat} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv)
    (hf : FrameW (FW V lo hi) M M') (hlo : 0x18 ≤ lo) (hhi : hi ≤ 0x598) (hc : M'.code = M.code)
    (h2 : r' .x2 = V.sp) : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r' M' g lv := by
  have hfr := hO.fr
  obtain ⟨-, hsv, hsr, ⟨hA, hp, hb, hhi'⟩, hF, hst, hcd⟩ := hB
  have e : ∀ o, 0x598 ≤ o → o < 0x600 → M'.getMem (sl V.sp o) = M.getMem (sl V.sp o) := fun o h1 h2 =>
    fw_out hO hf h2 (.inr (by omega))
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := hsv
  refine ⟨h2, ⟨(e _ (by decide) (by decide)).trans s1, (e _ (by decide) (by decide)).trans s2,
    (e _ (by decide) (by decide)).trans s3, (e _ (by decide) (by decide)).trans s4,
    (e _ (by decide) (by decide)).trans s5, (e _ (by decide) (by decide)).trans s6,
    (e _ (by decide) (by decide)).trans s7, (e _ (by decide) (by decide)).trans s8,
    (e _ (by decide) (by decide)).trans s9, (e _ (by decide) (by decide)).trans s10,
    (e _ (by decide) (by decide)).trans s11, (e _ (by decide) (by decide)).trans s12,
    (e _ (by decide) (by decide)).trans s13⟩, (fw_out hO hf (by decide) (.inl (by omega))).trans hsr,
    ⟨Drop.VecVecForm.allocAt_above hA fun a ha => fw_low hO hf ha, hp, hb, hhi'⟩,
    fun a ha => (hf a fun hw => ha (StepW.stack (by unfold FW at hw; omega)
      (by rw [toNat_add_ofNat (by omega)]; unfold FW at hw; omega))).trans (hF a ha),
    V.env.static_frameW hst hf fun a hw => by have := V.env.layout; unfold FW at hw; omega, hc.trans hcd⟩

/-- **A `Form` at a slot outside the window**, owning blocks in use, is kept. -/
theorem form_keep (hO : Ok V L need) {M M' : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) {lo hi a : Nat} (hf : FrameW (FW V lo hi) M M') (ha : a + 24 ≤ 0x600)
    (hw : a + 24 ≤ lo ∨ hi ≤ a) {f : Form} {bs : List Hole} (hF : FormAtH M (sl V.sp a) f bs)
    (hbs : ∀ b ∈ bs, b ∈ lv) : FormAtH M' (sl V.sp a) f bs := by
  refine hF.keep hf (fun o ho => ?_) fun b hb x _ hx => fw_blk hO hA (hbs b hb) x (by omega)
  have : (sl V.sp a + BitVec.ofNat 64 o) = sl V.sp (a + o) := addN _ _ _
  rw [this]; intro hx
  have := sl_toNat hO (o := a + o) (by omega)
  unfold FW at hx; omega

/-- **A `Flushes` at a slot outside the window**, owning blocks in use, is kept. -/
theorem flushes_keep (hO : Ok V L need) {M M' : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) {lo hi a : Nat} (hf : FrameW (FW V lo hi) M M') (ha : a + 48 ≤ 0x600)
    (hw : a + 48 ≤ lo ∨ hi ≤ a) {f : Flushes} {bs : List Hole} (hF : FlushesAtH M (sl V.sp a) f bs)
    (hbs : ∀ b ∈ bs, b ∈ lv) : FlushesAtH M' (sl V.sp a) f bs := by
  obtain ⟨b1, b2, h1, h2, rfl⟩ := hF
  have hb : ∀ (o : Nat) (fss : List (List Form)) (bs' : List Hole), o + 24 ≤ 48 → (∀ b ∈ bs', b ∈ lv) →
      FormVecsAtH M (sl V.sp a + BitVec.ofNat 64 o) fss bs' →
        FormVecsAtH M' (sl V.sp a + BitVec.ofNat 64 o) fss bs' :=
    fun o fss bs' ho hbs' h => by
      have e : ∀ k, sl V.sp a + BitVec.ofNat 64 o + BitVec.ofNat 64 k = sl V.sp (a + o + k) := fun k => by
        simp only [sl, addN, Nat.add_assoc]
      have nw : ∀ k, k < 24 → ¬ FW V lo hi (sl V.sp a + BitVec.ofNat 64 o + BitVec.ofNat 64 k) := fun k hk hx => by
        rw [e] at hx; have := sl_toNat hO (o := a + o + k) (by omega); unfold FW at hx; omega
      refine VecAtH.keep h hf ⟨nw _ (by decide), nw _ (by decide), nw _ (by decide)⟩
        (fun b hb x _ hx => fw_blk hO hA (hbs' b hb) x (by omega)) fun _ _ _ _ hw hb' he => ?_
      exact he.keep hf ⟨hw 0 (by decide), hw 8 (by decide), hw 16 (by decide)⟩ hb'
  exact ⟨b1, b2, hb _ _ _ (by decide) (fun b h => hbs b (List.mem_append_left _ h)) h1,
    hb _ _ _ (by decide) (fun b h => hbs b (List.mem_append_right _ h)) h2, rfl⟩

/-- A store into one frame slot misses another. -/
theorem getMem_sl_ne {M : MachineState} {t : Word} {c d : Word} {v : Word} (h : c ≠ d) :
    (M.setMem (t + d) v).getMem (t + c) = M.getMem (t + c) :=
  MachineState.getMem_setMem_ne fun he => h ((BitVec.add_right_inj t).1 he)

end Rv64mc.ProofF.Layout.Tables
