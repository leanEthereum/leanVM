/-
  Rv64mcFaithful.ProofF.Layout.Tables.Lemmas

  **What the parts of `tables`' proof share**: the frame's numbers from `Ok`, a window of frame slots `FW` as the
  write set of a run of stores, and what such a run keeps: `Base`, a block's bytes, a `Form` and a `Flushes` at a
  slot outside the window.

  ## Main definitions

  * `FW`: the frame slots from `sp + lo` to `sp + hi`

  ## Main results

  * `sp_add`, `Ok.fr`, `sl_toNat`, `fw_sl`, `fw_low`, `fw_out`, `blk_heap`, `blk_bd`, `fw_blk`
  * `base_keep`, `form_keep`, `flushes_keep`, `getMem_sl_ne`
  * `PW`, `getMem_p0_ne`, `getMem_pp_ne`: a buffer's words, stores into a buffer missing its other words
  * `optMemH_eq`: closure 3's `OptMemH` is the cuts' `OptUsizeAtH`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.Parts
import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecForm
import Rv64mcFaithful.ProofF.Shared.Lemmas.BufAt
import Rv64mcFaithful.ProofF.Shared.Lemmas.Store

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

/-- **`Base` is kept by stores into the frame** that miss the saves and `sret`. -/
theorem base_keepW (hO : Ok V L need) {D : Nat} {B : List Hole} {r r' : Reg → Word} {M M' : MachineState}
    {g : LHeap} {lv : List Hole} {W : Word → Prop} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv)
    (hf : FrameW W M M') (hW : ∀ x, W x → V.sp.toNat + 0x18 ≤ x.toNat ∧ x.toNat < V.sp.toNat + 0x598)
    (hc : M'.code = M.code) (h2 : r' .x2 = V.sp) : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r' M' g lv := by
  have hfr := hO.fr
  obtain ⟨-, hsv, hsr, ⟨hA, hp, hb, hhi'⟩, hF, hst, hcd⟩ := hB
  have e : ∀ o, o < 0x600 → (o < 0x18 ∨ 0x598 ≤ o) → M'.getMem (sl V.sp o) = M.getMem (sl V.sp o) :=
    fun o h1 h2 => hf _ fun hx => by have := hW _ hx; have := sl_toNat hO h1; omega
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := hsv
  refine ⟨h2, ⟨(e _ (by decide) (by decide)).trans s1, (e _ (by decide) (by decide)).trans s2,
    (e _ (by decide) (by decide)).trans s3, (e _ (by decide) (by decide)).trans s4,
    (e _ (by decide) (by decide)).trans s5, (e _ (by decide) (by decide)).trans s6,
    (e _ (by decide) (by decide)).trans s7, (e _ (by decide) (by decide)).trans s8,
    (e _ (by decide) (by decide)).trans s9, (e _ (by decide) (by decide)).trans s10,
    (e _ (by decide) (by decide)).trans s11, (e _ (by decide) (by decide)).trans s12,
    (e _ (by decide) (by decide)).trans s13⟩, (e _ (by decide) (by decide)).trans hsr,
    ⟨Drop.VecVecForm.allocAt_above hA fun a ha => hf a fun hx => by have := hW _ hx; omega, hp, hb, hhi'⟩,
    fun a ha => (hf a fun hw => ha (StepW.stack (by have := hW _ hw; omega)
      (by rw [toNat_add_ofNat (by omega)]; have := hW _ hw; omega))).trans (hF a ha),
    V.env.static_frameW hst hf fun a hw => by have := V.env.layout; have := hW _ hw; omega, hc.trans hcd⟩

theorem base_keep (hO : Ok V L need) {D : Nat} {B : List Hole} {r r' : Reg → Word} {M M' : MachineState}
    {g : LHeap} {lv : List Hole} {lo hi : Nat} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv)
    (hf : FrameW (FW V lo hi) M M') (hlo : 0x18 ≤ lo) (hhi : hi ≤ 0x598) (hc : M'.code = M.code)
    (h2 : r' .x2 = V.sp) : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r' M' g lv :=
  base_keepW hO hB hf (fun x hx => by unfold FW at hx; omega) hc h2

/-- **A `Form` at a slot the stores miss**, owning blocks in use, is kept. -/
theorem form_keepW (hO : Ok V L need) {M M' : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) {W : Word → Prop} {a : Nat} (hf : FrameW W M M') (ha : a + 24 ≤ 0x600)
    (hW : ∀ x, W x → V.sp.toNat ≤ x.toNat ∧ (x.toNat < V.sp.toNat + a ∨ V.sp.toNat + a + 24 ≤ x.toNat))
    {f : Form} {bs : List Hole} (hF : FormAtH M (sl V.sp a) f bs) (hbs : ∀ b ∈ bs, b ∈ lv) :
    FormAtH M' (sl V.sp a) f bs := by
  refine hF.keep hf (fun o ho => ?_) fun b hb x _ hx hw => ?_
  · have : (sl V.sp a + BitVec.ofNat 64 o) = sl V.sp (a + o) := addN _ _ _
    rw [this]; intro hx
    have := sl_toNat hO (o := a + o) (by omega)
    have := hW _ hx; omega
  · have := blk_heap hO hA (hbs b hb); have := hO.fr; have := hW _ hw; omega

theorem form_keep (hO : Ok V L need) {M M' : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) {lo hi a : Nat} (hf : FrameW (FW V lo hi) M M') (ha : a + 24 ≤ 0x600)
    (hw : a + 24 ≤ lo ∨ hi ≤ a) {f : Form} {bs : List Hole} (hF : FormAtH M (sl V.sp a) f bs)
    (hbs : ∀ b ∈ bs, b ∈ lv) : FormAtH M' (sl V.sp a) f bs :=
  form_keepW hO hA hf ha (fun x hx => by unfold FW at hx; omega) hF hbs

/-- **A `Flushes` at a slot the stores miss**, owning blocks in use, is kept. -/
theorem flushes_keepW (hO : Ok V L need) {M M' : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) {W : Word → Prop} {a : Nat} (hf : FrameW W M M') (ha : a + 48 ≤ 0x600)
    (hW : ∀ x, W x → V.sp.toNat ≤ x.toNat ∧ (x.toNat < V.sp.toNat + a ∨ V.sp.toNat + a + 48 ≤ x.toNat))
    {f : Flushes} {bs : List Hole} (hF : FlushesAtH M (sl V.sp a) f bs) (hbs : ∀ b ∈ bs, b ∈ lv) :
    FlushesAtH M' (sl V.sp a) f bs := by
  have hfr := hO.fr
  obtain ⟨b1, b2, h1, h2, rfl⟩ := hF
  have hb : ∀ (o : Nat) (fss : List (List Form)) (bs' : List Hole), o + 24 ≤ 48 → (∀ b ∈ bs', b ∈ lv) →
      FormVecsAtH M (sl V.sp a + BitVec.ofNat 64 o) fss bs' →
        FormVecsAtH M' (sl V.sp a + BitVec.ofNat 64 o) fss bs' :=
    fun o fss bs' ho hbs' h => by
      have e : ∀ k, sl V.sp a + BitVec.ofNat 64 o + BitVec.ofNat 64 k = sl V.sp (a + o + k) := fun k => by
        simp only [sl, addN, Nat.add_assoc]
      have nw : ∀ k, k < 24 → ¬ W (sl V.sp a + BitVec.ofNat 64 o + BitVec.ofNat 64 k) := fun k hk hx => by
        rw [e] at hx; have := sl_toNat hO (o := a + o + k) (by omega); have := hW _ hx; omega
      refine VecAtH.keep h hf ⟨nw _ (by decide), nw _ (by decide), nw _ (by decide)⟩
        (fun b hb x _ hx hw => by have := blk_heap hO hA (hbs' b hb); have := hW _ hw; omega)
        fun _ _ _ _ hw hb' he => ?_
      exact he.keep hf ⟨hw 0 (by decide), hw 8 (by decide), hw 16 (by decide)⟩ hb'
  exact ⟨b1, b2, hb _ _ _ (by decide) (fun b h => hbs b (List.mem_append_left _ h)) h1,
    hb _ _ _ (by decide) (fun b h => hbs b (List.mem_append_right _ h)) h2, rfl⟩

theorem flushes_keep (hO : Ok V L need) {M M' : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) {lo hi a : Nat} (hf : FrameW (FW V lo hi) M M') (ha : a + 48 ≤ 0x600)
    (hw : a + 48 ≤ lo ∨ hi ≤ a) {f : Flushes} {bs : List Hole} (hF : FlushesAtH M (sl V.sp a) f bs)
    (hbs : ∀ b ∈ bs, b ∈ lv) : FlushesAtH M' (sl V.sp a) f bs :=
  flushes_keepW hO hA hf ha (fun x hx => by unfold FW at hx; omega) hF hbs

/-- **Stores into the frame slots `os`**, each offset below `0x600`. -/
def SW (V : Ent) (os : List Nat) (x : Word) : Prop := ∃ o ∈ os, o < 0x600 ∧ x = V.sp + BitVec.ofNat 64 o

theorem sw_sl {os : List Nat} {o : Nat} (h : o ∈ os) (h2 : o < 0x600) : SW V os (V.sp + BitVec.ofNat 64 o) :=
  ⟨o, h, h2, rfl⟩

/-- **A run of stores into the listed frame slots, as a frame** (`FrameW (SW V os) M M'`, `M'` the stores' chain). -/
macro "fw_tac" : tactic =>
  `(tactic| ((repeat refine FrameW.setMem ?_ (sw_sl (by decide) (by decide))); exact FrameW.refl _ _))

/-- The slots `os` lie between `lo` and `hi`, none in `[a, a + n)`. -/
theorem sw_within (hO : Ok V L need) {os : List Nat} {lo hi a n : Nat}
    (h : ∀ o ∈ os, lo ≤ o ∧ o < hi ∧ (o < a ∨ a + n ≤ o)) :
    ∀ x, SW V os x → V.sp.toNat + lo ≤ x.toNat ∧ x.toNat < V.sp.toNat + hi ∧
      (x.toNat < V.sp.toNat + a ∨ V.sp.toNat + a + n ≤ x.toNat) := by
  rintro x ⟨o, ho, h6, rfl⟩
  have e : (V.sp + BitVec.ofNat 64 o).toNat = V.sp.toNat + o := sl_toNat hO h6
  have := h o ho; omega

/-- A slot not among `os` is kept. -/
theorem sw_out (hO : Ok V L need) {os : List Nat} {M M' : MachineState} (hf : FrameW (SW V os) M M') {o : Nat}
    (ho : o < 0x600) (hn : o ∉ os) : M'.getMem (sl V.sp o) = M.getMem (sl V.sp o) :=
  hf _ fun ⟨o', ho', h6, he⟩ => hn (by
    have e := congrArg BitVec.toNat he
    rw [sl_toNat hO ho, show (V.sp + BitVec.ofNat 64 o').toNat = _ from sl_toNat hO h6] at e
    rw [show o = o' by omega]; exact ho')

theorem optU_keep {M M' : MachineState} {a : Word} {v : Option Nat} (h0 : M'.getMem a = M.getMem a)
    (h8 : M'.getMem (a + 8#64) = M.getMem (a + 8#64)) (h : OptUsizeAtH M a v) : OptUsizeAtH M' a v := by
  cases v with
  | none => exact h0.trans h
  | some _ => exact ⟨h0.trans h.1, h8.trans h.2⟩

theorem sl_add8 (sp : Word) (o : Nat) : sl sp o + 8#64 = sl sp (o + 8) := addN _ _ _

/-- **The lane tables are kept** where the slots `[0x120, 0x460)` are. -/
theorem laneTabs_keep {sp : Word} {M M' : MachineState}
    (h : ∀ o, 0x120 ≤ o → o < 0x460 → M'.getMem (sl sp o) = M.getMem (sl sp o)) (hL : LaneTabs sp M) :
    LaneTabs sp M' := fun c hc => by
  simp only [keccakCellsRust] at hc
  obtain ⟨a1, a2, a3, a4⟩ := hL c hc
  refine ⟨optU_keep (h _ (by omega) (by omega)) ?_ a1, optU_keep (h _ (by omega) (by omega)) ?_ a2,
    optU_keep (h _ (by omega) (by omega)) ?_ a3, optU_keep (h _ (by omega) (by omega)) ?_ a4⟩ <;>
  · rw [sl_add8]; exact h _ (by omega) (by omega)

/-- **Side `t`'s tuple is kept** where the slots `[0x470 + 40 t, 0x498 + 40 t)` are. -/
theorem sideTup_keep {sp : Word} {M M' : MachineState} {t : Nat}
    (h : ∀ o, 0x470 + 40 * t ≤ o → o < 0x498 + 40 * t → M'.getMem (sl sp o) = M.getMem (sl sp o))
    (hT : SideTup sp M t) : SideTup sp M' t := by
  obtain ⟨a1, a2, a3, a4⟩ := hT
  refine ⟨(h _ (by omega) (by omega)).trans a1, (h _ (by omega) (by omega)).trans a2,
    (h _ (by omega) (by omega)).trans a3, optU_keep (h _ (by omega) (by omega)) ?_ a4⟩
  rw [sl_add8]; exact h _ (by omega) (by omega)

/-- **A small number's successor as a word.** -/
theorem ofNat_succ_eq {c n : Nat} (hc : c + 1 < 2 ^ 64) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 n ↔ c + 1 = n := by
  rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat]
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
  · intro h; rw [h]

/-- A store into one frame slot misses another. -/
theorem getMem_sl_ne {M : MachineState} {t : Word} {c d : Word} {v : Word} (h : c ≠ d) :
    (M.setMem (t + d) v).getMem (t + c) = M.getMem (t + c) :=
  MachineState.getMem_setMem_ne fun he => h ((BitVec.add_right_inj t).1 he)

/-- **Closure 3's `OptMemH` is the cuts' `OptUsizeAtH`** (`Closure3Pre`'s `missing` from `SideSlots`). -/
theorem optMemH_eq (M : MachineState) (a : Word) (o : Option Nat) : OptMemH M a o = OptUsizeAtH M a o := by
  cases o <;> rfl

/-- A block in use lies in the heap, 8-aligned, at least a header. -/
theorem blk_bd (hO : Ok V L need) {M : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) {b : Hole} (hb : b ∈ lv) :
    0x20000000 ≤ b.addr ∧ b.addr + b.size ≤ 0x78000000 ∧ 16 ≤ b.size ∧ b.addr % 8 = 0 :=
  alloc_block_bd hO.fx.hae hA hb

/-- The buffer's words from `p + lo` to `p + hi`, a run of stores into it. -/
def PW (p : Word) (lo hi : Nat) (a : Word) : Prop := ∃ d, lo ≤ d ∧ d < hi ∧ a = p + BitVec.ofNat 64 d

theorem getMem_p0_ne {M : MachineState} {p v : Word} {d : Nat} (hd : d % 2 ^ 64 ≠ 0) :
    (M.setMem (p + BitVec.ofNat 64 d) v).getMem p = M.getMem p :=
  MachineState.getMem_setMem_ne fun he => hd (by
    have := congrArg BitVec.toNat ((BitVec.add_right_inj p).1 (he.symm.trans (BitVec.add_zero p).symm))
    simpa using this)

theorem getMem_pp_ne {M : MachineState} {p v : Word} {c d : Nat} (h : c % 2 ^ 64 ≠ d % 2 ^ 64) :
    (M.setMem (p + BitVec.ofNat 64 d) v).getMem (p + BitVec.ofNat 64 c) = M.getMem (p + BitVec.ofNat 64 c) :=
  MachineState.getMem_setMem_ne fun he => h (by
    have := congrArg BitVec.toNat ((BitVec.add_right_inj p).1 he)
    simpa using this)

end Rv64mc.ProofF.Layout.Tables
