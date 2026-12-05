/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfInRead

  **What part B33 of `verify_bus_balance` reads** (wave B2, labels 2930 to 3013): side `k`'s block `j`'s words
  (`owner`, its coordinates' `Vec<Form>`) through the layout's blocks, unchanged since the entry; the forms' row of
  the owner; an element of a buffer in use; the side's weights.

  ## Main results

  * `Vx.in_bw`: block `j`'s owner and coordinates, readable
  * `in_row`: the forms' row `o`'s header words, readable
  * `ebuf_win`: element `n` of a `Vec<E>`'s buffer in use, readable
  * `in_wts`: the side's weight `n`, readable
  * `sw_lt`: the side's weights' count fits a word
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfShareK
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfInModel

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.BfIn

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance Rv64mc.ProofF.Bus.VerifyBusBalance.Blk Rv64mc.ProofF.Bus.VerifyBusBalance.Bf

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- Side `k`'s block `j`'s address. -/
abbrev blkA (R0 : Reg → Word) (m0 : MachineState) (k j : Nat) : Word :=
  blocksPtr R0 m0 (GenF.Layouts.Layout.push + 24 * k) + BitVec.ofNat 64 (GenF.Layouts.BusBlock.byteSize * j)

/-- Side `k`'s blocks in the layout at the entry, their blocks among the layout's. -/
theorem Vx.in_bv (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {k : Nat} (hk : k < 3) :
    ∃ bk, VecAtH GenF.Layouts.BusBlock.byteSize BusBlockAtH m0
      (R0 .x11 + BitVec.ofNat 64 (GenF.Layouts.Layout.push + 24 * k)) (sideBlocks l k) bk ∧ ∀ b ∈ bk, b ∈ bl := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, bt, x1, x2, x3, x4, x5, -, hP, hPl, hC, -, -, hbt⟩ := V.pre.2.2.1
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · exact ⟨x1, hP, fun b hb => by rw [hbt]; simp [hb]⟩
  · exact ⟨x2, hPl, fun b hb => by rw [hbt]; simp [hb]⟩
  · exact ⟨x3, hC, fun b hb => by rw [hbt]; simp [hb]⟩

/-- **Side `k`'s block `j`'s owner and coordinates** in a memory that keeps `Fr`'s frame: the owner and the
coordinates' length and pointer, the block's words readable, and each coordinate a form there, its header inside a
block of the layout's and its blocks the layout's. -/
theorem Vx.in_bw (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {M : MachineState}
    (hM : FrameW (VW env (R0 .x2) (R0 .x10) (R0 .x12) live0) m0 M) (hw : WindowsH env top M) {k j : Nat}
    (hk : k < 3) {b : BusBlock} (hb : (sideBlocks l k)[j]? = some b) :
    M.getMem (blkA R0 m0 k j + 40#64) = BitVec.ofNat 64 b.owner ∧ b.owner < 2 ^ 64 ∧
      M.getMem (blkA R0 m0 k j + 8#64) = m0.getMem (blkA R0 m0 k j + 8#64) ∧
      M.getMem (blkA R0 m0 k j + 16#64) = BitVec.ofNat 64 b.coordinates.length ∧
      (∀ c, c + 8 ≤ 48 → c % 8 = 0 →
        inWindow (blkA R0 m0 k j + BitVec.ofNat 64 c) 8 = true ∧ (blkA R0 m0 k j + BitVec.ofNat 64 c).toNat % 8 = 0) ∧
      ∃ ebs : List (List Hole), ebs.length = b.coordinates.length ∧
        (M.getMem (blkA R0 m0 k j + 8#64)).toNat + 24 * b.coordinates.length < 2 ^ 64 ∧
        (b.coordinates ≠ [] → ∃ cb ∈ bl, cb.addr = (M.getMem (blkA R0 m0 k j + 8#64)).toNat ∧
          (M.getMem (blkA R0 m0 k j + 8#64)).toNat + 24 * b.coordinates.length ≤ cb.stop) ∧
        (∀ n (h : n < b.coordinates.length) (h' : n < ebs.length),
          FormAtH M (M.getMem (blkA R0 m0 k j + 8#64) + BitVec.ofNat 64 (24 * n)) b.coordinates[n] ebs[n]) ∧
        ∀ x ∈ ebs.flatten, x ∈ bl := by
  have hbl := V.pre.2.2.2.2.2.1
  obtain ⟨g, hA, -⟩ := V.heap
  obtain ⟨bk, hv, hbk⟩ := Vx.in_bv V hk
  obtain ⟨cap, ptr, buf, ebs, -, hptr, -, hle, -, hend, hbuf, hebs, hel, hbb⟩ := hv
  obtain ⟨hjl, hbj⟩ := List.getElem?_eq_some_iff.1 hb
  have hp : blocksPtr R0 m0 (GenF.Layouts.Layout.push + 24 * k) = ptr := by
    rw [← hptr, blocksPtr, BitVec.add_assoc, BitVec.ofNat_add]
  simp only [blkA]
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
  have hje : j < ebs.length := by omega
  obtain ⟨h1, h2, h3, w1, w2, w3, hco⟩ := hel j (by omega) hje
  rw [hbj] at h1 h2 h3 w1 w2 w3 hco
  simp only [GenF.Layouts.BusBlock.log_rows, GenF.Layouts.BusBlock.rows, GenF.Layouts.BusBlock.owner,
    GenF.Layouts.BusBlock.coordinates, BitVec.add_zero] at w1 w2 w3 hco
  have hebj : ∀ x ∈ ebs[j], x ∈ bl := fun x hx => hbk x (by
    rw [hbb]; exact List.mem_append_right _ (List.mem_flatten.2 ⟨_, List.getElem_mem hje, hx⟩))
  obtain ⟨ccap, cptr, cbuf, cebs, -, hcp, hcl, hcle, -, hcend, hcbuf, hcebs, hcel, hcbb⟩ := hco
  simp only [GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, GenF.Layouts.Form.byteSize] at hcp hcl hcend hcbuf hcel
  have r8 : M.getMem (ptr + BitVec.ofNat 64 (48 * j) + 8#64) = cptr :=
    (rd 8 (by norm_num)).trans hcp
  have r16 : M.getMem (ptr + BitVec.ofNat 64 (48 * j) + 16#64) = BitVec.ofNat 64 b.coordinates.length :=
    (rd 16 (by norm_num)).trans hcl
  have hcin : ∀ x ∈ cbuf ++ cebs.flatten, x ∈ bl := fun x hx => hebj x (hcbb ▸ hx)
  refine ⟨(rd 40 (by norm_num)).trans w3, h3, rd 8 (by norm_num), r16, fun c hc h8 => ⟨hw.heap (by rw [e c hc]; omega)
    (by rw [e c hc]; omega), by rw [e c hc]; omega⟩, cebs, hcebs, ?_, fun hne => ?_, fun n hn hn' => ?_,
    fun x hx => hcin x (List.mem_append_right _ hx)⟩
  · rw [r8]; have : 24 * b.coordinates.length ≤ 24 * ccap := Nat.mul_le_mul_left _ hcle; omega
  · rw [r8]
    have hpos : 0 < b.coordinates.length := List.length_pos_iff.2 hne
    obtain ⟨-, cb, rfl, hcba, hcbs⟩ := hcbuf.resolve_left fun h => by have := h.1; omega
    have := le_alignSize (24 * ccap)
    have : 24 * b.coordinates.length ≤ 24 * ccap := Nat.mul_le_mul_left _ hcle
    exact ⟨cb, hcin cb (by simp), hcba, by simp only [Hole.stop]; omega⟩
  · rw [r8]
    have hF := hcel n hn hn'
    have hpos : 0 < b.coordinates.length := by omega
    obtain ⟨-, cb, rfl, hcba, hcbs⟩ := hcbuf.resolve_left fun h => by have := h.1; omega
    have := le_alignSize (24 * ccap)
    have hk24 : 24 * n + 24 ≤ 24 * ccap := by omega
    have hcb : cb ∈ bl := hcin cb (by simp)
    obtain ⟨d1, d2, -⟩ := allocAt_block hA (hbl cb hcb).1
    have en : ∀ o, o < 24 → (cptr + BitVec.ofNat 64 (24 * n) + BitVec.ofNat 64 o).toNat = cptr.toNat + 24 * n + o :=
      fun o ho => by
        rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
    refine form_keep hF (fun o ho => ?_) (fun x hx y hy1 hy2 => ?_)
    · simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, List.mem_cons, List.not_mem_nil,
        or_false] at ho
      have ho' : o < 24 := by rcases ho with rfl | rfl | rfl <;> norm_num
      exact V.blk_word hM hcb (by rw [en o ho']; omega) (by rw [en o ho']; omega)
    · have hxb : x ∈ bl := hcin x (List.mem_append_right _ (List.mem_flatten.2 ⟨_, List.getElem_mem hn', hx⟩))
      exact V.blk_word hM hxb hy1 (by simpa [Hole.stop] using hy2)

/-- **Element `n` of a `Vec<E>`'s buffer in use**: both limbs' words readable and aligned. -/
theorem ebuf_win {M : MachineState} {g : Rv64mc.Heap.Llff.LHeap} {lv : List Hole} (hA : AllocAt env.alloc M g lv)
    (hw : WindowsH env top M) {ptr : Word} {cap n : Nat} (hin : ∀ x ∈ eBuf ptr cap, x ∈ lv) (hn : n < cap) :
    inWindow (ptr + BitVec.ofNat 64 (16 * n)) 8 = true ∧ (ptr + BitVec.ofNat 64 (16 * n)).toNat % 8 = 0 ∧
      inWindow (ptr + BitVec.ofNat 64 (16 * n) + 8#64) 8 = true ∧
      (ptr + BitVec.ofNat 64 (16 * n) + 8#64).toNat % 8 = 0 ∧
      (ptr + BitVec.ofNat 64 (16 * n)).toNat + 16 ≤ env.alloc.top := by
  have hc : cap ≠ 0 := by omega
  obtain ⟨c1, c2, c3⟩ := allocAt_block hA (hin ⟨ptr.toNat, alignSize (16 * cap)⟩ (by simp [eBuf, vBuf, hc]))
  have hal := le_alignSize (16 * cap)
  have ha1 : (⟨ptr.toNat, alignSize (16 * cap)⟩ : Hole).addr = ptr.toNat := rfl
  have ha2 : (⟨ptr.toNat, alignSize (16 * cap)⟩ : Hole).size = alignSize (16 * cap) := rfl
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hsl := env.stackLimit.isLt
  have e0 : (ptr + BitVec.ofNat 64 (16 * n)).toNat = ptr.toNat + 16 * n := toNat_add_ofNat (by omega)
  have e8 : (ptr + BitVec.ofNat 64 (16 * n) + 8#64).toNat = ptr.toNat + 16 * n + 8 := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat (by rw [e0]; omega), e0]
  exact ⟨hw.heap (by rw [e0]; omega) (by rw [e0]; omega), by rw [e0]; omega,
    hw.heap (by rw [e8]; omega) (by rw [e8]; omega), by rw [e8]; omega, by rw [e0]; omega⟩

/-- **The forms' row `o`'s header words** (pointer, length) through `FormsAt`, readable, its length three. -/
theorem in_row {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc m g live) (hw : WindowsH env top m) {fj : List (List
    Form)}
    {caps : List (List Nat)} {bfm : List Hole} (h : FormsAt l R0 live m fj caps bfm) (hs : Shp l.tables.length fj)
    {o : Nat} (ho : o < l.tables.length) :
    m.getMem (m.getMem (spOf R0 + 0x3b0#64) + BitVec.ofNat 64 (24 * o) + 16#64) = 3#64 ∧
      (m.getMem (m.getMem (spOf R0 + 0x3b0#64) + BitVec.ofNat 64 (24 * o) + 8#64)).toNat % 8 = 0 ∧
      (m.getMem (m.getMem (spOf R0 + 0x3b0#64) + BitVec.ofNat 64 (24 * o) + 8#64)).toNat + 72 < 2 ^ 64 ∧
      inWindow (m.getMem (spOf R0 + 0x3b0#64) + BitVec.ofNat 64 (24 * o) + 8#64) 8 = true ∧
      (m.getMem (spOf R0 + 0x3b0#64) + BitVec.ofNat 64 (24 * o) + 8#64).toNat % 8 = 0 ∧
      inWindow (m.getMem (spOf R0 + 0x3b0#64) + BitVec.ofNat 64 (24 * o) + 16#64) 8 = true ∧
      (m.getMem (spOf R0 + 0x3b0#64) + BitVec.ofNat 64 (24 * o) + 16#64).toNat % 8 = 0 ∧
      ∃ rb ∈ bfm, rb.addr ≤ (m.getMem (spOf R0 + 0x3b0#64) + BitVec.ofNat 64 (24 * o)).toNat ∧
        (m.getMem (spOf R0 + 0x3b0#64) + BitVec.ofNat 64 (24 * o)).toNat + 24 ≤ rb.stop := by
  obtain ⟨⟨hF, hin, -⟩, -⟩ := h
  obtain ⟨cap, ptr, buf, ebs, -, hp, -, hle, -, hov, hbuf, hlen, hel, rfl⟩ := hF
  simp only [GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.byteSize] at hp hov hbuf hel
  have e3b0 : spOf R0 + 0x3a8#64 + BitVec.ofNat 64 8 = spOf R0 + 0x3b0#64 := by rw [BitVec.add_assoc]; rfl
  rw [e3b0] at hp
  rw [hp]
  have hol : o < fj.length := by rw [hs.1]; exact ho
  obtain ⟨cap', ptr', buf', fbs, -, hp', hl', hle', -, hov', hbuf', -, -, hfb⟩ := hel o hol (by omega)
  simp only [GenF.Layouts.Vec.len, GenF.Layouts.Vec.ptr, GenF.Layouts.Form.byteSize] at hl' hp' hov' hbuf'
  have h3 : fj[o].length = 3 := hs.2 o hol
  have hpos' : 0 < 24 * cap' := by omega
  obtain ⟨-, rb, rfl, hrba, -⟩ := hbuf'.resolve_left fun h => by have := h.1; omega
  obtain ⟨-, -, d3⟩ := allocAt_block hA (hin rb (by
    rw [List.mem_append]; right; exact List.mem_flatten.2 ⟨ebs[o]'(by omega), List.getElem_mem _, by rw [hfb]; simp⟩))
  have hpos : 0 < cap := by omega
  obtain ⟨-, b, rfl, hba, hbs⟩ := hbuf.resolve_left fun h => by have := h.1; omega
  obtain ⟨c1, c2, c3⟩ := allocAt_block hA (hin b (by simp))
  have hal := le_alignSize (24 * cap)
  have hoc : 24 * o + 24 ≤ 24 * cap := by omega
  have e : ∀ c, c < 24 → (ptr + BitVec.ofNat 64 (24 * o) + BitVec.ofNat 64 c).toNat = ptr.toNat + 24 * o + c :=
    fun c hc => by rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have e8 := e 8 (by norm_num)
  have e16 := e 16 (by norm_num)
  have hp8 : m.getMem (ptr + BitVec.ofNat 64 (24 * o) + 8#64) = ptr' := by
    exact hp'
  have e0 : (ptr + BitVec.ofNat 64 (24 * o)).toNat = ptr.toNat + 24 * o := toNat_add_ofNat (by omega)
  refine ⟨by rw [hl', h3], by rw [hp8]; omega, by rw [hp8]; omega, hw.heap (by rw [e8]; omega) (by rw [e8]; omega),
    by rw [e8]; omega, hw.heap (by rw [e16]; omega) (by rw [e16]; omega), by rw [e16]; omega,
    ⟨b, by simp, by rw [e0]; omega, by rw [e0]; simp only [Hole.stop]; omega⟩⟩

/-- **The side's weight `n`** from `sp + 0x118` (less 8): its two words readable and aligned, through where the
weights lie (the buffer `Rest` owns on sides `0` and `1`, a window on side `2`, whose weights are `[1]`). -/
theorem in_wts {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc m g live) (hw : WindowsH env top m) {wb bp bm bk bb
    : List Hole}
    {B : Bcv} (hR : Rest l R0 live m wb bp bm bk bb B) (hwb : ∀ x ∈ wb, x ∈ live) {k nb : Nat} {S : SideVals}
    {fp0 fp1 : List E}
    (hL : LoopAt env R0 m0 m l k nb S (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2) (hk : k < 3) {n : Nat}
    (hn : n < (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1.length) :
    inWindow (m.getMem (spOf R0 + 0x118#64) - 8#64 + BitVec.ofNat 64 (16 * n)) 8 = true ∧
      (m.getMem (spOf R0 + 0x118#64) - 8#64 + BitVec.ofNat 64 (16 * n)).toNat % 8 = 0 ∧
      inWindow (m.getMem (spOf R0 + 0x118#64) - 8#64 + BitVec.ofNat 64 (16 * n) + 8#64) 8 = true ∧
      (m.getMem (spOf R0 + 0x118#64) - 8#64 + BitVec.ofNat 64 (16 * n) + 8#64).toNat % 8 = 0 := by
  rcases (by omega : k < 2 ∨ k = 2) with hk2 | rfl
  · rw [hL.sw_loc.1 hk2]
    obtain ⟨cap, ptr, -, hptr, -, hle, -, hbe, -⟩ := evec_point hR.kept.weights.1
    have e : spOf R0 + 0x2c0#64 + 8#64 = spOf R0 + 0x2c8#64 := by rw [BitVec.add_assoc]; rfl
    rw [e] at hptr
    rw [hptr]
    have hsw : (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1 = B.mid.w := by
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl
    rw [hsw] at hn
    obtain ⟨a1, a2, a3, a4, -⟩ := ebuf_win (ptr := ptr) (cap := cap) (n := n) hA hw (fun x hx => hwb x (hbe ▸ hx)) (by
        omega)
    exact ⟨a1, a2, a3, a4⟩
  · have hn0 : n = 0 := by simp [sideArgs] at hn; omega
    subst hn0
    obtain ⟨hwin, h8, -⟩ := hL.sw_loc.2 rfl
    rw [inWindow_iff] at hwin
    simp only [Nat.mul_zero, BitVec.add_zero]
    have hsl : (m.getMem (spOf R0 + 0x118#64) - 8#64).toNat + 8 < 2 ^ 64 := by omega
    have e8 : (m.getMem (spOf R0 + 0x118#64) - 8#64 + 8#64).toNat =
        (m.getMem (spOf R0 + 0x118#64) - 8#64).toNat + 8 := toNat_add_ofNat (k := 8) hsl
    refine ⟨inWindow_iff.2 (by omega), h8, inWindow_iff.2 (by rw [e8]; omega), by rw [e8]; omega⟩

/-- **The side's weights' count** fits a word. -/
theorem sw_lt {wb bp bm bk bb : List Hole} {B : Bcv} (hR : Rest l R0 live m wb bp bm bk bb B) {fp0 fp1 : List E}
    {k : Nat} (hk : k < 3) : (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1.length < 2 ^ 64 := by
  rcases (by omega : k < 2 ∨ k = 2) with hk2 | rfl
  · have hsw : (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1 = B.mid.w := by
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl
    rw [hsw]
    obtain ⟨cap, -, -, -, -, hle, hcap, -⟩ := evec_point hR.kept.weights.1
    omega
  · simp [sideArgs]

end Rv64mc.ProofF.Bus.VerifyBusBalance.BfIn
