/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfAsBase

  **What part B34 of `verify_bus_balance` reads** (labels 3016 to 3147): side `k`'s block `j`'s words (`log_rows`,
  `rows`, `owner`) through the layout's blocks, unchanged since the entry, and the point's scalars through `Rest`,
  each readable.

  ## Main results

  * `Vx.bb_vec`, `Vx.bb_word`: side `k`'s blocks, and block `j`'s words
  * `Vx.bb_low`: block `j`'s words below the frame
  * `pt_word`: the point's scalar `i`
  * `blk_fail`: a block's panic as the contract's
  * `loopOwn_mid`: the loop's own blocks around the forms'
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfShareK

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Bf

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance Rv64mc.ProofF.Bus.VerifyBusBalance.Blk

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **Side `k`'s blocks** in the layout at the entry, their blocks among the layout's. -/
theorem Vx.bb_vec (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {k : Nat} (hk : k < 3) :
    ∃ bk, VecAtH GenF.Layouts.BusBlock.byteSize BusBlockAtH m0
      (R0 .x11 + BitVec.ofNat 64 (GenF.Layouts.Layout.push + 24 * k)) (sideBlocks l k) bk ∧ ∀ b ∈ bk, b ∈ bl := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, bt, x1, x2, x3, x4, x5, -, hP, hPl, hC, -, -, hbt⟩ := V.pre.2.2.1
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · exact ⟨x1, hP, fun b hb => by rw [hbt]; simp [hb]⟩
  · exact ⟨x2, hPl, fun b hb => by rw [hbt]; simp [hb]⟩
  · exact ⟨x3, hC, fun b hb => by rw [hbt]; simp [hb]⟩

/-- **Side `k`'s block `j`'s words** (`log_rows`, `rows`, `owner`) in a memory that keeps `Fr`'s frame, and its words
readable. -/
theorem Vx.bb_word (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {M : MachineState}
    (hM : FrameW (VW env (R0 .x2) (R0 .x10) (R0 .x12) live0) m0 M) (hw : WindowsH env top M) {k j : Nat}
    (hk : k < 3) {b : BusBlock} (hb : (sideBlocks l k)[j]? = some b) :
    M.getMem (blocksPtr R0 m0 (GenF.Layouts.Layout.push + 24 * k) +
        BitVec.ofNat 64 (GenF.Layouts.BusBlock.byteSize * j) + 24#64) = BitVec.ofNat 64 b.logRows ∧
      M.getMem (blocksPtr R0 m0 (GenF.Layouts.Layout.push + 24 * k) +
        BitVec.ofNat 64 (GenF.Layouts.BusBlock.byteSize * j) + 32#64) = BitVec.ofNat 64 b.rows ∧
      M.getMem (blocksPtr R0 m0 (GenF.Layouts.Layout.push + 24 * k) +
        BitVec.ofNat 64 (GenF.Layouts.BusBlock.byteSize * j) + 40#64) = BitVec.ofNat 64 b.owner ∧
      b.logRows < 2 ^ 64 ∧ b.rows < 2 ^ 64 ∧ b.owner < 2 ^ 64 ∧
      ∀ c, c + 8 ≤ 48 → c % 8 = 0 →
        inWindow (blocksPtr R0 m0 (GenF.Layouts.Layout.push + 24 * k) +
          BitVec.ofNat 64 (GenF.Layouts.BusBlock.byteSize * j) + BitVec.ofNat 64 c) 8 = true ∧
        (blocksPtr R0 m0 (GenF.Layouts.Layout.push + 24 * k) +
          BitVec.ofNat 64 (GenF.Layouts.BusBlock.byteSize * j) + BitVec.ofNat 64 c).toNat % 8 = 0 := by
  have hbl := V.pre.2.2.2.2.2.1
  obtain ⟨g, hA, -⟩ := V.heap
  obtain ⟨bk, hv, hbk⟩ := Vx.bb_vec V hk
  obtain ⟨cap, ptr, buf, ebs, -, hptr, -, hle, -, hend, hbuf, hebs, hel, hbb⟩ := hv
  obtain ⟨hjl, hbj⟩ := List.getElem?_eq_some_iff.1 hb
  have hp : blocksPtr R0 m0 (GenF.Layouts.Layout.push + 24 * k) = ptr := by
    rw [← hptr, blocksPtr, BitVec.add_assoc, BitVec.ofNat_add]
  rw [hp]
  simp only [GenF.Layouts.BusBlock.byteSize] at hend hbuf hel ⊢
  obtain ⟨-, blk, rfl, hba, hbs'⟩ := hbuf.resolve_left fun h => by have := h.1; omega
  have hblk : blk ∈ bl := hbk blk (by rw [hbb]; simp)
  obtain ⟨c1, c2, c3⟩ := allocAt_block hA (hbl blk hblk).1
  have hal := le_alignSize (48 * cap)
  have e : ∀ c, c + 8 ≤ 48 → (ptr + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 c).toNat = ptr.toNat + (48 * j + c) :=
    fun c hc => by
      rw [BitVec.add_assoc, show BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 c = BitVec.ofNat 64 (48 * j + c) by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
      exact toNat_add_ofNat (by omega)
  have rd : ∀ c, c + 8 ≤ 48 → M.getMem (ptr + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 c) =
      m0.getMem (ptr + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 c) := fun c hc =>
    V.blk_word hM hblk (by rw [e c hc]; omega) (by rw [e c hc]; omega)
  obtain ⟨h1, h2, h3, w1, w2, w3, -⟩ := hel j (by omega) (by omega)
  rw [hbj] at h1 h2 h3 w1 w2 w3
  simp only [GenF.Layouts.BusBlock.log_rows, GenF.Layouts.BusBlock.rows, GenF.Layouts.BusBlock.owner] at w1 w2 w3
  refine ⟨(rd 24 (by norm_num)).trans w1, (rd 32 (by norm_num)).trans w2, (rd 40 (by norm_num)).trans w3, h1, h2, h3,
    fun c hc h8 => ⟨hw.heap (by rw [e c hc]; omega) (by rw [e c hc]; omega), by rw [e c hc]; omega⟩⟩

/-- **Side `k`'s block `j`'s words lie below the frame.** -/
theorem Vx.bb_low (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {k j : Nat} (hk : k < 3)
    {b : BusBlock} (hb : (sideBlocks l k)[j]? = some b) {c : Nat} (hc : c + 8 ≤ 48) :
    (blocksPtr R0 m0 (GenF.Layouts.Layout.push + 24 * k) + BitVec.ofNat 64 (GenF.Layouts.BusBlock.byteSize * j) +
      BitVec.ofNat 64 c).toNat + 8 ≤ (spOf R0).toNat := by
  have hbl := V.pre.2.2.2.2.2.1
  obtain ⟨g, hA, -⟩ := V.heap
  obtain ⟨bk, hv, hbk⟩ := Vx.bb_vec V hk
  obtain ⟨cap, ptr, buf, ebs, -, hptr, -, hle, -, hend, hbuf, -, -, hbb⟩ := hv
  obtain ⟨hjl, -⟩ := List.getElem?_eq_some_iff.1 hb
  have hp : blocksPtr R0 m0 (GenF.Layouts.Layout.push + 24 * k) = ptr := by
    rw [← hptr, blocksPtr, BitVec.add_assoc, BitVec.ofNat_add]
  rw [hp]
  simp only [GenF.Layouts.BusBlock.byteSize] at hend hbuf ⊢
  obtain ⟨-, blk, rfl, hba, hbs'⟩ := hbuf.resolve_left fun h => by have := h.1; omega
  have hblk : blk ∈ bl := hbk blk (by rw [hbb]; simp)
  obtain ⟨c1, c2, c3⟩ := allocAt_block hA (hbl blk hblk).1
  have hal := le_alignSize (48 * cap)
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hs := V.sp_toNat
  have hlim := V.lim
  have e : (ptr + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 c).toNat = ptr.toNat + (48 * j + c) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 c = BitVec.ofNat 64 (48 * j + c) by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
    exact toNat_add_ofNat (by omega)
  rw [e]
  omega

/-- **The point's scalar `i`** through `Rest`, its buffer in use: its two words, readable. -/
theorem pt_word {lv : List Hole} {M : MachineState} {g : Rv64mc.Heap.Llff.LHeap} {wb bp bm bk bb : List Hole} {B : Bcv}
    (hR : Rest l R0 lv M wb bp bm bk bb B) (hbp : ∀ x ∈ bp, x ∈ lv) (hA : AllocAt env.alloc M g lv)
    (hw : WindowsH env top M) {i : Nat} (hi : i < B.mid.pt.length) :
    (M.getMem (M.getMem (spOf R0 + 0x2e0#64) + BitVec.ofNat 64 (16 * i)),
        M.getMem (M.getMem (spOf R0 + 0x2e0#64) + BitVec.ofNat 64 (16 * i) + 8#64)) = Model.limbs B.mid.pt[i] ∧
      inWindow (M.getMem (spOf R0 + 0x2e0#64) + BitVec.ofNat 64 (16 * i)) 8 = true ∧
      (M.getMem (spOf R0 + 0x2e0#64) + BitVec.ofNat 64 (16 * i)).toNat % 8 = 0 ∧
      inWindow (M.getMem (spOf R0 + 0x2e0#64) + BitVec.ofNat 64 (16 * i) + 8#64) 8 = true ∧
      (M.getMem (spOf R0 + 0x2e0#64) + BitVec.ofNat 64 (16 * i) + 8#64).toNat % 8 = 0 := by
  obtain ⟨cap, ptr, -, hptr, -, hle', -, hbp', hE0⟩ := evec_point hR.kept.point.1
  have hx : M.getMem (spOf R0 + 0x2e0#64) = ptr := by
    rw [show spOf R0 + 0x2e0#64 = spOf R0 + 0x2d8#64 + 8#64 by rw [BitVec.add_assoc]; rfl]; exact hptr
  rw [hx]
  have hc0 : cap ≠ 0 := by omega
  have hmem : (⟨ptr.toNat, alignSize (16 * cap)⟩ : Hole) ∈ eBuf ptr cap := by simp [eBuf, vBuf, hc0]
  obtain ⟨c1, c2, c3⟩ := allocAt_block hA (hbp _ (hbp' ▸ hmem))
  have hal := le_alignSize (16 * cap)
  dsimp only at c1 c2 c3
  have hlay := env.layout
  have hst := env.stat_le_stack
  have hsl := env.stackLimit.isLt
  have e0 : (ptr + BitVec.ofNat 64 (16 * i)).toNat = ptr.toNat + 16 * i := toNat_add_ofNat (by omega)
  have e8 : (ptr + BitVec.ofNat 64 (16 * i) + 8#64).toNat = ptr.toNat + 16 * i + 8 := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat (by rw [e0]; omega), e0]
  obtain ⟨v0, v1⟩ := hE0 i hi
  simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero] at v0 v1
  refine ⟨by rw [v0, v1], hw.heap (by rw [e0]; omega) (by rw [e0]; omega), by rw [e0]; omega,
    hw.heap (by rw [e8]; omega) (by rw [e8]; omega), by rw [e8]; omega⟩

/-- **A block's panic is the contract's**: side `k`'s block `j` failing, the sides before done. -/
theorem blk_fail {V : Bcv} {tb : Model.TState} {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E}
    {S : SideVals} {j : Nat} {fj : List (List Form)} {pr : E} {b : BusBlock}
    (hm : BlocksModel l bc t V tb fp0 fp1 k fs ts S j fj pr) (hb : (sideBlocks l k)[j]? = some b)
    (hf : BlockFail l.tables V.mid.pt fs k (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2 b) : VerifyBusBalanceFail l bc t := by
  obtain ⟨⟨hc, h0, h1, hs⟩, hk, -, -⟩ := hm
  refine (vbbFail_split hc h0 h1).2
    (.inr ⟨k, List.mem_range.2 hk, fs, ts, hs, sideFail_iff.2 (.inr (.inl ⟨b, ?_, hf⟩))⟩)
  rw [sideArgs_layout, busLayout_tables_len, sideArgs_blocks, List.take_length]
  exact List.mem_of_getElem? hb

/-- **The loop's own blocks around the forms'**: the same blocks before and after them, whatever the forms'. -/
theorem loopOwn_mid (bL wb bp bm bk bb : List Hole) (bfs : List (List Hole)) (bt : List Hole) (k : Nat)
    (R0 : Reg → Word) (m : MachineState) :
    ∃ X Y : List Hole, ∀ F, loopOwn bL wb bp bm bk bb bfs F bt k R0 m = X ++ F ++ Y :=
  ⟨bpOwn bL wb bp bm bk bb R0 m ++ bfs.flatten, bt ++
    (eBuf (m.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k) + 8#64))
      (m.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k))).toNat ++
    eBuf (m.getMem (spOf R0 + 0xf8#64)) (m.getMem (spOf R0 + 0x4d8#64)).toNat ++
    eBuf (m.getMem (spOf R0 + 0x178#64)) (m.getMem (spOf R0 + 0x4f0#64)).toNat ++
    eBuf (m.getMem (spOf R0 + 0xd0#64)) (m.getMem (spOf R0 + 0x508#64)).toNat),
    fun F => by simp only [loopOwn, sideOwn, List.append_assoc]⟩

end Rv64mc.ProofF.Bus.VerifyBusBalance.Bf
