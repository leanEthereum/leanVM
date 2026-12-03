/-
  Rv64mcFaithful.ProofF.Layout.Tables.T32a

  **What T32 of `tables` writes, as words, and the result it makes**: a table's words in the result's buffer
  (`TabW`), the write sets of its stores (`WA`, `PW`, `SR`), and `asm`: from `CJ5`'s state, the six tables' words
  in the buffer and the result's header at `sret`, `CR`'s memory facts (`LBm`): the ghost heap, the `Vec<Table>`
  `tablesRust` at `sret`, the frame, the saves.

  ## Main definitions

  * `TabW`, `WA`, `PW`, `SR`, `LA`, `LBm`, `LB`

  ## Main results

  * `o48`, `getMem_p0_ne`, `getMem_pp_ne`, `getMem_sp_p`, `getMem_sp_p0`, `wa_p`, `wa_p0`, `wa_sl`, `blk_bd'`, `buf_bd`,
    `slotA`, `pw_lo`, `sret_bd`
  * `tabW_keep`: a table's words are kept by stores elsewhere
  * `tab_move`: a finished table whose words are in the buffer is a `Table` there
  * `asm`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.Move
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout (InBlocks)
open Rv64mc.GenF.Verifier.Layout.Tables (Link)

/-- **Table `c / 80`'s words in the result's buffer at `p`**: the padding's header (capacity and length `n`, the
pointer `pa`), the flushes' six words as the frame's at `sp + f` in `M0`, the opcode `op`. -/
def TabW (M M0 : MachineState) (sp p : Word) (c n : Nat) (pa : Word) (f op : Nat) : Prop :=
  M.getMem (p + BitVec.ofNat 64 c) = BitVec.ofNat 64 n ∧ M.getMem (p + BitVec.ofNat 64 (c + 8)) = pa ∧
    M.getMem (p + BitVec.ofNat 64 (c + 16)) = BitVec.ofNat 64 n ∧
    (∀ o, o < 48 → o % 8 = 0 →
      M.getMem (p + BitVec.ofNat 64 (c + 24 + o)) = M0.getMem (sp + BitVec.ofNat 64 (f + o))) ∧
    M.getMem (p + BitVec.ofNat 64 (c + 72)) = BitVec.ofNat 64 op

/-- The write set of T32's stores before the result's header: the frame slots `[0x120, 0x150)` (`JUMP`'s flushes
copied there) and the result's buffer at `p`. -/
def WA (V : Ent) (p a : Word) : Prop := FW V 0x120 0x150 a ∨ (p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + 0x1e0)

/-- The buffer's words from `p + lo` to `p + hi`, a run of stores into it. -/
def PW (p : Word) (lo hi : Nat) (a : Word) : Prop := ∃ d, lo ≤ d ∧ d < hi ∧ a = p + BitVec.ofNat 64 d

/-- The result's header at `sret`. -/
def SR (V : Ent) (a : Word) : Prop := (V.R0 .x10).toNat ≤ a.toNat ∧ a.toNat < (V.R0 .x10).toNat + 24

/-- **`CR`'s memory facts** and the saves: the ghost heap, `tablesRust` at `sret`, the frame, the static data, the
code. -/
def LBm (V : Ent) (D : Nat) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  Saved V.sp V.R0 M ∧ ∃ bs, HeapAt V.env V.live V.τ D bs M g lv ∧
    VecAtH GenF.Layouts.Table.byteSize TableAtH M (V.R0 .x10) tablesRust bs ∧
    FrameW (fun a => StepW V.env V.live (V.sp + 0x600#64) a ∨
      ((V.R0 .x10).toNat ≤ a.toNat ∧ a.toNat < (V.R0 .x10).toNat + GenF.Layouts.Vec.byteSize)) V.m0 M ∧
    V.env.Static M ∧ M.code = V.m0.code

/-- **The result written** (label 2806): `LBm`, `sp` and the saves not yet restored. -/
def LB (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  r .x2 = V.sp ∧ LBm V D M g lv

/-- **After `XOR`, `MUL` and `SET` are written** (label 2754): `CJ5`'s state `r0`, `M0`, the three tables' words
in the result's buffer, `JUMP`'s flushes copied to `sp + 0x120`, `DEREF`'s capacity `14` in `a0` and its first two
flushes words in `a2`, `a3`. -/
def LA (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ r0 M0, V.on CJ5 D r0 M0 g lv ∧ r .x2 = V.sp ∧ r .x8 = r0 .x8 ∧ r .x18 = r0 .x18 ∧ r .x19 = r0 .x19 ∧
    r .x20 = r0 .x20 ∧ r .x21 = r0 .x21 ∧ r .x22 = r0 .x22 ∧ r .x24 = r0 .x24 ∧ r .x10 = 14#64 ∧
    r .x12 = M0.getMem (V.sp + 1336#64) ∧ r .x13 = M0.getMem (V.sp + 1344#64) ∧
    FrameW (WA V (r0 .x21)) M0 M ∧ M.code = M0.code ∧
    (∀ k, k < 6 →
      M.getMem (V.sp + BitVec.ofNat 64 (0x120 + 8 * k)) = M0.getMem (V.sp + BitVec.ofNat 64 (0x460 + 8 * k))) ∧
    TabW M M0 V.sp (r0 .x21) 0 13 (M0.getMem (V.sp + 40#64)) 0x60 0 ∧
    TabW M M0 V.sp (r0 .x21) 80 13 (M0.getMem (V.sp + 32#64)) 0x90 1 ∧
    TabW M M0 V.sp (r0 .x21) 160 7 (M0.getMem (V.sp + 24#64)) 0xc0 2

variable {V : Ent} {L : Link} {need : Nat}

theorem o48 {o : Nat} (h1 : o < 48) (h2 : o % 8 = 0) :
    o = 0 ∨ o = 8 ∨ o = 16 ∨ o = 24 ∨ o = 32 ∨ o = 40 := by omega

theorem add_ofNat_zero (p : Word) : p + BitVec.ofNat 64 0 = p := BitVec.add_zero p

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

/-- A store into the buffer misses every frame slot. -/
theorem getMem_sp_p (hO : Ok V L need) {p : Word} (hp : p.toNat + 0x1e0 ≤ 0x78000000) {M : MachineState}
    {o d : Nat} {v : Word} (ho : o < 0x600) (hd : d < 0x1e0) :
    (M.setMem (p + BitVec.ofNat 64 d) v).getMem (V.sp + BitVec.ofNat 64 o) = M.getMem (V.sp + BitVec.ofNat 64 o) :=
  MachineState.getMem_setMem_ne fun he => by
    have := congrArg BitVec.toNat he
    rw [sl_toNat hO ho, toNat_add_ofNat (by omega)] at this
    have := hO.fr; omega

theorem getMem_sp_p0 (hO : Ok V L need) {p : Word} (hp : p.toNat + 0x1e0 ≤ 0x78000000) {M : MachineState}
    {o : Nat} {v : Word} (ho : o < 0x600) :
    (M.setMem p v).getMem (V.sp + BitVec.ofNat 64 o) = M.getMem (V.sp + BitVec.ofNat 64 o) :=
  MachineState.getMem_setMem_ne fun he => by
    have := congrArg BitVec.toNat he
    rw [sl_toNat hO ho] at this
    have := hO.fr; omega

theorem wa_p {p : Word} (hp : p.toNat + 0x1e0 ≤ 0x78000000) {d : Nat} (hd : d < 0x1e0) :
    WA V p (p + BitVec.ofNat 64 d) := by
  have := toNat_add_ofNat (a := p) (k := d) (by omega); right; omega

theorem wa_p0 {p : Word} : WA V p p := .inr ⟨le_refl _, by omega⟩

theorem wa_sl (hO : Ok V L need) {p : Word} {o : Nat} (h1 : 0x120 ≤ o) (h2 : o < 0x150) :
    WA V p (V.sp + BitVec.ofNat 64 o) := .inl (fw_sl hO h1 h2 (by decide))

/-- A block in use lies in the image's heap, 8-aligned, at least a header. -/
theorem blk_bd' (hO : Ok V L need) {M : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) {b : Hole} (hb : b ∈ lv) :
    0x20000000 ≤ b.addr ∧ b.addr + b.size ≤ 0x78000000 ∧ 16 ≤ b.size ∧ b.addr % 8 = 0 := by
  have hk := hA.1.2.2.1.block b hb
  have hbot := hA.1.1
  have htp := hA.1.2.1
  rw [hO.fx.hae] at hbot htp
  simp only [AllocEnv.image, Hole.stop, minSize] at hbot htp hk
  omega

/-- The result's buffer lies in the heap. -/
theorem buf_bd (hO : Ok V L need) {D : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : V.on CJ5 D r M g lv) :
    0x20000000 ≤ (r .x21).toNat ∧ (r .x21).toNat + 0x1e0 ≤ 0x78000000 ∧ (r .x21).toNat % 8 = 0 := by
  obtain ⟨bK, bT, b3, b4, hB, -, -, ⟨b, bk, hba, hbs, -, -, rfl⟩, -⟩ := hC
  have hbl : b ∈ lv := hB.heap.2.1.symm.subset (by simp)
  have := blk_bd' hO hB.heap.1 hbl
  have := le_alignSize' 0x1e0
  omega

/-- A frame slot outside `[0x120, 0x150)` is kept by stores into `WA`. -/
theorem slotA (hO : Ok V L need) {p : Word} (hx : p.toNat + 0x1e0 ≤ 0x78000000) {M0 M : MachineState}
    (hF : FrameW (WA V p) M0 M) {o : Nat} (ho : o < 0x600) (hw : o < 0x120 ∨ 0x150 ≤ o) :
    M.getMem (V.sp + BitVec.ofNat 64 o) = M0.getMem (V.sp + BitVec.ofNat 64 o) :=
  hF _ fun h => by
    have : (V.sp + BitVec.ofNat 64 o).toNat = V.sp.toNat + o := sl_toNat hO ho
    have := hO.fr
    rcases h with h | h
    · unfold FW at h; omega
    · omega

/-- A word of the buffer below `p + lo` is not among the stores from `p + lo`. -/
theorem pw_lo {p : Word} (hp : p.toNat + 0x1e0 ≤ 0x78000000) {lo hi c : Nat} (hc : c < lo) (hhi : hi ≤ 0x1e0) :
    ¬ PW p lo hi (p + BitVec.ofNat 64 c) := fun ⟨d, h1, h2, he⟩ => by
  have := congrArg BitVec.toNat he
  rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at this
  omega

/-- **`sret`'s slot, as numbers**: 8-aligned, on the caller's stack or in the heap. -/
theorem sret_bd (hO : Ok V L need) {M : MachineState} {g : LHeap} {lv : List Hole} (hA : AllocAt V.env.alloc M g lv)
    (hl : ∀ c ∈ V.live, c ∈ lv) : (V.R0 .x10).toNat % 8 = 0 ∧
      ((V.sp.toNat + 0x600 ≤ (V.R0 .x10).toNat ∧ (V.R0 .x10).toNat + 24 ≤ 0xc0000000) ∨
        (0x20000000 ≤ (V.R0 .x10).toNat ∧ (V.R0 .x10).toNat + 24 ≤ 0x78000000)) := by
  have hsr := hO.fx.pre.2
  rw [hO.fx.hsp] at hsr
  obtain ⟨hs8, hs⟩ := hsr
  simp only [GenF.Layouts.Vec.byteSize] at hs
  rw [sp_add, ← hO.fr.1] at hs
  refine ⟨hs8, ?_⟩
  rcases hs with h | ⟨c, hc, -, h1, h2⟩
  · exact .inl h
  · have := blk_bd' hO hA (hl c hc); simp only [Hole.stop] at h2; omega

/-- **A table's words are kept** by stores missing them. -/
theorem tabW_keep {M M' M0 : MachineState} {W : Word → Prop} {sp p pa : Word} {c n f op : Nat}
    (hF : FrameW W M M') (hW : ∀ e, e < 80 → ¬ W (p + BitVec.ofNat 64 (c + e)))
    (h : TabW M M0 sp p c n pa f op) : TabW M' M0 sp p c n pa f op := by
  obtain ⟨h0, h8, h16, hf, h72⟩ := h
  refine ⟨(hF _ (hW 0 (by decide))).trans h0, (hF _ (hW 8 (by decide))).trans h8,
    (hF _ (hW 16 (by decide))).trans h16, fun o h1 h2 => (hF _ ?_).trans (hf o h1 h2),
    (hF _ (hW 72 (by decide))).trans h72⟩
  have := hW (24 + o) (by omega); rwa [← Nat.add_assoc] at this

/-- **A finished table whose words are in the buffer is a `Table` there**, owning its blocks reordered (padding
first). -/
theorem tab_move {M M0 : MachineState} {sp p pa : Word} {c n f op : Nat} {t : TableRust} {bs : List Hole}
    (h : TabAt M0 (sp + BitVec.ofNat 64 f) pa t bs) (hw : TabW M M0 sp p c n pa f op)
    (hn : (t.padding.map Model.limbs).length = n) (hop : t.opcode = op) (hn64 : n < 2 ^ 64) (hop64 : op < 2 ^ 64)
    (hk : ∀ y, InBlocks bs y → M.getMem y = M0.getMem y) :
    ∃ bs', TableAtH M (p + BitVec.ofNat 64 c) t bs' ∧ bs'.Perm bs := by
  obtain ⟨b1, b2, hF, hE, rfl⟩ := h
  obtain ⟨w0, w8, w16, wf, w72⟩ := hw
  refine ⟨b2 ++ b1, ⟨by omega, ?_, b2, b1, ?_, ?_, rfl⟩, List.perm_append_comm⟩
  · simp only [GenF.Layouts.Table.opcode, addN, hop]; exact w72
  · simp only [GenF.Layouts.Table.padding, add_ofNat_zero]
    refine eVecAtH_of_ebuf hE (by omega) ?_ ?_ ?_ fun y ⟨x, hx, hm⟩ => hk y ⟨x, List.mem_append_right _ hx, hm⟩
    · simp only [GenF.Layouts.Vec.cap, add_ofNat_zero, hn]; exact w0
    · simp only [GenF.Layouts.Vec.ptr, addN]; exact w8
    · simp only [GenF.Layouts.Vec.len, addN, hn]; exact w16
  · refine flushesAtH_move hF (fun o h1 h2 => ?_) fun y ⟨x, hx, hm⟩ => hk y ⟨x, List.mem_append_left _ hx, hm⟩
    simp only [GenF.Layouts.Table.flushes, addN]; exact wf o h1 h2

/-- **The result made** (labels 2802 to 2805 and what T32 wrote before): from `CJ5`'s state, a memory `MX` written
only in `WA` and holding the six tables' words, the `Vec` header `(6, p, 6)` stored at `sret` gives `LBm`. -/
theorem asm (hO : Ok V L need) {D : Nat} {r0 : Reg → Word} {M0 MX : MachineState} {g : LHeap} {lv : List Hole}
    (hC : V.on CJ5 D r0 M0 g lv) (hF : FrameW (WA V (r0 .x21)) M0 MX) (hc : MX.code = M0.code)
    (t0 : TabW MX M0 V.sp (r0 .x21) 0 13 (M0.getMem (V.sp + 40#64)) 0x60 0)
    (t1 : TabW MX M0 V.sp (r0 .x21) 80 13 (M0.getMem (V.sp + 32#64)) 0x90 1)
    (t2 : TabW MX M0 V.sp (r0 .x21) 160 7 (M0.getMem (V.sp + 24#64)) 0xc0 2)
    (t3 : TabW MX M0 V.sp (r0 .x21) 240 14 (r0 .x18) 0x538 3)
    (t4 : TabW MX M0 V.sp (r0 .x21) 320 14 (r0 .x8) 0x460 4)
    (t5 : TabW MX M0 V.sp (r0 .x21) 400 92 (r0 .x19) 0x30 5) :
    LBm V D (((MX.setMem (V.R0 .x10) 6#64).setMem (V.R0 .x10 + 8#64) (r0 .x21)).setMem (V.R0 .x10 + 16#64) 6#64)
      g lv := by
  obtain ⟨bK, bT, b3, b4, hB, -, -, ⟨b, bk, hba, hbs, -, hK5, rfl⟩, ⟨e0, e1, e2, hT0, hT1, hT2, rfl⟩, hT3,
    hT4⟩ := hC
  generalize r0 .x21 = p at *
  have hfr := hO.fr
  have hwf := hO.pre.2.winFacts
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hO.fx.hae
  unfold WinFacts at hwf
  obtain ⟨hA, hperm, hBb, hhi⟩ := hB.heap
  have hcn := hA.1.2.2.1
  have htop := hA.1.2.1
  have hbot := hA.1.1
  have hnd : (b :: (bk ++ (e0 ++ e1 ++ e2) ++ b3 ++ b4)).Nodup := by
    have := (hperm.nodup_iff.1 (canon_nodup hcn)).sublist (List.sublist_append_left _ _)
    simpa only [List.cons_append, List.append_assoc] using this
  have hbn := (List.nodup_cons.1 hnd).1
  have inLv : ∀ c ∈ b :: bk ++ (e0 ++ e1 ++ e2) ++ b3 ++ b4, c ∈ lv :=
    fun c hc => hperm.symm.subset (List.mem_append_left _ hc)
  have liveLv : ∀ c ∈ V.live, c ∈ lv := fun c hc => hperm.symm.subset (List.mem_append_right _ hc)
  have hbl : b ∈ lv := inLv b (by simp)
  have hbnl : b ∉ V.live := (hBb b (by simp)).1
  have hbd := blk_bd' hO hA hbl
  have hal := le_alignSize' 0x1e0
  have eqm : ∀ {c d : Hole}, c ∈ lv → d ∈ lv → ∀ x, c.Mem x → d.Mem x → c = d := fun hc hd x hcx hdx =>
    hcn.eq_of_mem (List.mem_append_right _ hc) (List.mem_append_right _ hd) hcx hdx
  have inB : ∀ y : Word, p.toNat ≤ y.toNat → y.toNat < p.toNat + 0x1e0 → b.Mem y.toNat := fun y h1 h2 => by
    simp only [Hole.Mem, Hole.stop]; omega
  -- `sret`'s slot
  have hsr := hO.fx.pre.2
  rw [hO.fx.hsp] at hsr
  obtain ⟨hs8, hs⟩ := hsr
  simp only [GenF.Layouts.Vec.byteSize] at hs
  rw [sp_add, ← hfr.1] at hs
  have hsN : (V.sp.toNat + 0x600 ≤ (V.R0 .x10).toNat ∧ (V.R0 .x10).toNat + 24 ≤ 0xc0000000) ∨
      (0x20000000 ≤ (V.R0 .x10).toNat ∧ (V.R0 .x10).toNat + 24 ≤ 0x78000000) := by
    rcases hs with h | ⟨c, hc, -, h1, h2⟩
    · exact .inl h
    · have := blk_bd' hO hA (liveLv c hc); simp only [Hole.stop] at h2; omega
  -- what the stores write misses the other blocks
  have notW : ∀ c ∈ lv, c ≠ b → c ∉ V.live → ∀ y : Word, c.Mem y.toNat → ¬ (WA V p y ∨ SR V y) := by
    intro c hc hcb hcl y hy hw
    have hcd := blk_bd' hO hA hc
    have hy' := hy
    simp only [Hole.Mem, Hole.stop] at hy'
    rcases hw with (hw | hw) | hw
    · unfold FW at hw; omega
    · exact hcb (eqm hc hbl _ hy (inB y hw.1 hw.2))
    · unfold SR at hw
      rcases hs with hs | ⟨c', hc', -, h1, h2⟩
      · omega
      · exact hcl (eqm hc (liveLv c' hc') _ hy (by simp only [Hole.Mem, Hole.stop] at h2 ⊢; omega) ▸ hc')
  have pSR : ∀ y : Word, p.toNat ≤ y.toNat → y.toNat < p.toNat + 0x1e0 → ¬ SR V y := fun y h1 h2 hw => by
    unfold SR at hw
    rcases hs with hs | ⟨c', hc', -, h3, h4⟩
    · omega
    · exact hbnl (eqm hbl (liveLv c' hc') _ (inB y h1 h2) (by simp only [Hole.Mem, Hole.stop] at h4 ⊢; omega)
        ▸ hc')
  have e8 : (V.R0 .x10 + 8#64).toNat = (V.R0 .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (V.R0 .x10 + 16#64).toNat = (V.R0 .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have hFs : FrameW (SR V) MX (((MX.setMem (V.R0 .x10) 6#64).setMem (V.R0 .x10 + 8#64) p).setMem
      (V.R0 .x10 + 16#64) 6#64) :=
    (((FrameW.refl _ _).setMem ⟨le_refl _, by omega⟩).setMem ⟨by omega, by omega⟩).setMem
      ⟨by omega, by omega⟩
  generalize hM : ((MX.setMem (V.R0 .x10) 6#64).setMem (V.R0 .x10 + 8#64) p).setMem (V.R0 .x10 + 16#64) 6#64 = M
    at hFs
  have hFall : FrameW (fun a => WA V p a ∨ SR V a) M0 M := (hF.mono fun a h => .inl h).trans hFs fun a h => .inr h
  have memB : ∀ c ∈ bk ++ (e0 ++ e1 ++ e2) ++ b3 ++ b4, c ∈ b :: bk ++ (e0 ++ e1 ++ e2) ++ b3 ++ b4 :=
    fun c hc => by simp only [List.cons_append, List.mem_cons]; exact .inr hc
  have kp : ∀ c ∈ bk ++ (e0 ++ e1 ++ e2) ++ b3 ++ b4, ∀ y : Word, c.Mem y.toNat → M.getMem y = M0.getMem y :=
    fun c hc y hy => hFall y (notW c (inLv c (memB c hc)) (fun h => hbn (by rw [← h]; exact hc))
      (hBb c (memB c hc)).1 y hy)
  have kpI : ∀ X : List Hole, (∀ c ∈ X, c ∈ bk ++ (e0 ++ e1 ++ e2) ++ b3 ++ b4) →
      ∀ y, InBlocks X y → M.getMem y = M0.getMem y := fun X hX y ⟨c, hc, hm⟩ => kp c (hX c hc) y hm
  have tk : ∀ {c n f op : Nat} {pa : Word}, c + 80 ≤ 0x1e0 → TabW MX M0 V.sp p c n pa f op →
      TabW M M0 V.sp p c n pa f op := fun {c _ _ _ _} hc h => tabW_keep hFs (fun e he => by
        have := toNat_add_ofNat (a := p) (k := c + e) (by omega)
        exact pSR _ (by omega) (by omega)) h
  obtain ⟨c0, hc0, q0⟩ := tab_move hT0 (tk (by decide) t0) (by rw [List.length_map]; rfl) rfl (by decide)
    (by decide) (kpI _ fun c h => by simp [h])
  obtain ⟨c1, hc1, q1⟩ := tab_move hT1 (tk (by decide) t1) (by rw [List.length_map]; rfl) rfl (by decide)
    (by decide) (kpI _ fun c h => by simp [h])
  obtain ⟨c2, hc2, q2⟩ := tab_move hT2 (tk (by decide) t2) (by rw [List.length_map]; rfl) rfl (by decide)
    (by decide) (kpI _ fun c h => by simp [h])
  obtain ⟨c3, hc3, q3⟩ := tab_move hT3 (tk (by decide) t3) (by rw [List.length_map]; rfl) rfl (by decide)
    (by decide) (kpI _ fun c h => by simp [h])
  obtain ⟨c4, hc4, q4⟩ := tab_move hT4 (tk (by decide) t4) (by rw [List.length_map]; rfl) rfl (by decide)
    (by decide) (kpI _ fun c h => by simp [h])
  obtain ⟨c5, hc5, q5⟩ := tab_move hK5 (tk (by decide) t5)
    (by rw [List.length_map]; exact keccakPadding_length) rfl (by decide) (by decide) (kpI _ fun c h => by simp [h])
  have hP : ([b] ++ [c0, c1, c2, c3, c4, c5].flatten).Perm (b :: bk ++ (e0 ++ e1 ++ e2) ++ b3 ++ b4) := by
    rw [List.perm_iff_count]; intro a
    have := q0.count_eq a; have := q1.count_eq a; have := q2.count_eq a; have := q3.count_eq a
    have := q4.count_eq a; have := q5.count_eq a
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.count_append,
      List.cons_append, List.count_cons, List.count_nil]
    omega
  -- what the stores keep: the allocator, the static data, the saves
  have holeOk : ∀ a : Word, (V.env.stackLimit.toNat ≤ a.toNat ∨ ∃ c ∈ lv, c.Mem a.toNat) →
      ¬ (V.env.alloc.heap ≤ a.toNat ∧ a.toNat < V.env.alloc.heap + V.env.alloc.statSize) ∧
        ∀ h ∈ g.list.holes, ¬ h.Mem a.toNat := by
    rintro a (ha | ⟨c, hc, hm⟩)
    · refine ⟨by omega, fun h hh hm => ?_⟩
      have := (hcn.hole h hh).2.2.2.2
      rw [htop, hO.fx.hae] at this; simp only [AllocEnv.image, Hole.Mem, Hole.stop] at this hm; omega
    · have := blk_bd' hO hA hc
      simp only [Hole.Mem, Hole.stop] at hm
      exact ⟨by omega, fun h hh hm' =>
        (hcn.hole_live hh hc).not_mem hm' (by simp only [Hole.Mem, Hole.stop]; omega)⟩
  have inW : ∀ a : Word, (WA V p a ∨ SR V a) →
      V.env.stackLimit.toNat ≤ a.toNat ∨ ∃ c ∈ lv, c.Mem a.toNat := by
    rintro a ((ha | ha) | ha)
    · unfold FW at ha; left; omega
    · exact .inr ⟨b, hbl, inB a ha.1 ha.2⟩
    · unfold SR at ha
      rcases hs with hs | ⟨c', hc', -, h1, h2⟩
      · left; omega
      · exact .inr ⟨c', liveLv c' hc', by simp only [Hole.Mem, Hole.stop] at h2 ⊢; omega⟩
  have slot : ∀ o, 0x150 ≤ o → o < 0x600 → M.getMem (sl V.sp o) = M0.getMem (sl V.sp o) := fun o h1 h2 =>
    hFall _ fun hw => by
      have := sl_toNat hO h2
      rcases hw with (hw | hw) | hw
      · unfold FW at hw; omega
      · omega
      · unfold SR at hw; omega
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := hB.saved
  refine ⟨⟨(slot _ (by decide) (by decide)).trans s1, (slot _ (by decide) (by decide)).trans s2,
    (slot _ (by decide) (by decide)).trans s3, (slot _ (by decide) (by decide)).trans s4,
    (slot _ (by decide) (by decide)).trans s5, (slot _ (by decide) (by decide)).trans s6,
    (slot _ (by decide) (by decide)).trans s7, (slot _ (by decide) (by decide)).trans s8,
    (slot _ (by decide) (by decide)).trans s9, (slot _ (by decide) (by decide)).trans s10,
    (slot _ (by decide) (by decide)).trans s11, (slot _ (by decide) (by decide)).trans s12,
    (slot _ (by decide) (by decide)).trans s13⟩, [b] ++ [c0, c1, c2, c3, c4, c5].flatten,
    ⟨allocAt_keep' hA hFall fun a ha => holeOk a (inW a ha), hperm.trans (hP.symm.append_right _),
      fun c hc => hBb c (hP.subset hc), hhi⟩, ?_, ?_, ?_, ?_⟩
  · subst hM
    refine ⟨6, p, [b], [c0, c1, c2, c3, c4, c5], ?_, ?_, ?_, by decide, by decide, by show p.toNat + 480 < _; omega,
      .inr ⟨by decide, b, rfl, hba, hbs⟩, rfl, fun k hk hk' => ?_, rfl⟩
    · simp only [GenF.Layouts.Vec.cap, add_ofNat_zero]
      rw [getMem_p0_ne (by decide), getMem_p0_ne (by decide), MachineState.getMem_setMem_eq]
    · simp only [GenF.Layouts.Vec.ptr]
      rw [getMem_pp_ne (by decide), MachineState.getMem_setMem_eq]
    · show _ = BitVec.ofNat 64 6
      simp only [GenF.Layouts.Vec.len]
      exact MachineState.getMem_setMem_eq
    · have hk6 : k < 6 := hk'
      interval_cases k
      exacts [hc0, hc1, hc2, hc3, hc4, hc5]
  · refine (hB.frame.mono fun a h => .inl h).trans hFall fun a h => ?_
    rcases h with (ha | ha) | ha
    · unfold FW at ha
      exact .inl (StepW.stack (by omega) (by rw [sp_add]; omega))
    · exact .inl (StepW.free (by rw [i11]; omega) (by rw [i12]; omega) fun c hc hm =>
        hbnl ((eqm (liveLv c hc) hbl _ hm (inB a ha.1 ha.2)) ▸ hc))
    · exact .inr ha
  · refine V.env.static_frameW hB.static hFall fun a ha => ?_
    rcases inW a ha with h | ⟨c, hc, hm⟩
    · omega
    · have := blk_bd' hO hA hc; simp only [Hole.Mem, Hole.stop] at hm; omega
  · subst hM; simp only [MachineState.code_setMem, hc, hB.code]

end Rv64mc.ProofF.Layout.Tables
