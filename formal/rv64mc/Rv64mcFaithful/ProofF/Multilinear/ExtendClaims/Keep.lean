/-
  Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Keep

  **What a callee keeps**: a callee entered below the frame with the blocks `lv` in use and nothing owned writes no
  word above the frame and no word inside a block of `lv` (`calleeW_top`, `calleeW_blk`); so `self`'s header, its blocks
  and the claims' array and layout survive (`Fx.hdrKeep`, `Fx.vecKeep`); the frame since the entry composes
  (`Fx.frameStep`); the heap's top after a call (`hi_after`).

  ## Main results

  * `calleeW_top`, `calleeW_blk`, `Fx.hdr`, `Fx.vecKeep`, `Fx.frameStep`, `hi_after`, `perm_spb`
-/

import Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Head

namespace Rv64mc.ProofF.Multilinear.ExtendClaims

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Multilinear.ExtendClaims.Lay (InBlocks)
open Rv64mc.GenF.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45 (Link)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {needE : Nat} {top : Word}

/-- **A word at or above the frame's top** is not written by a callee below it whose `Out` is in the stack. -/
theorem calleeW_top {lv : List Hole} {Out : (Reg → Word) → MachineState → Word → Prop} {r : Reg → Word}
    {M Mw : MachineState} {top x : Word} (hW : WindowsH env top Mw) (h2 : (r .x2).toNat ≤ top.toNat)
    (hOut : ∀ y, Out r M y → y.toNat < top.toNat) (hx : top.toNat ≤ x.toNat)
    (ht : env.stackLimit.toNat ≤ top.toNat) : ¬ HeapW env lv [] Out r M x := by
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hW
  have hss := env.layout
  have hsl := hW.stackLimit_ge
  rintro (h | h | h | ⟨-, h, -⟩)
  · omega
  · have := hOut _ h; omega
  · omega
  · omega

/-- **A word inside a block in use** is not written by a callee owning nothing whose `Out` is in the stack. -/
theorem calleeW_blk {lv : List Hole} {Out : (Reg → Word) → MachineState → Word → Prop} {r : Reg → Word}
    {M Mw : MachineState} {tw x : Word} {g : LHeap} (hW : WindowsH env tw Mw) (hA : AllocAt env.alloc M g lv)
    (hOut : ∀ y, Out r M y → env.stackLimit.toNat ≤ y.toNat) {b : Hole} (hb : b ∈ lv) (hm : b.Mem x.toNat) :
    ¬ HeapW env lv [] Out r M x := by
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hW
  obtain ⟨b1, b2, -⟩ := allocAt_block hA hb
  simp only [Hole.Mem, Hole.stop] at hm
  rintro (h | h | h | ⟨-, -, h⟩)
  · omega
  · have := hOut _ h; omega
  · omega
  · exact h ⟨b, hb, List.not_mem_nil, hm.1, by simp only [Hole.stop]; omega⟩

/-- **A callee's write set is within the loop's**: it owns nothing, its blocks in use include the loop's unowned
ones, its stack and `Out` lie below the frame's top. -/
theorem heapW_sub {live own lv : List Hole} {XO Out : (Reg → Word) → MachineState → Word → Prop}
    {R0 r : Reg → Word} {m0 M : MachineState} {top x : Word} (h2 : R0 .x2 = top) (hr2 : (r .x2).toNat ≤ top.toNat)
    (hOut : ∀ y, Out r M y → env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat)
    (hlv : ∀ b ∈ live, b ∉ own → b ∈ lv) (h : HeapW env lv [] Out r M x) : HeapW env live own XO R0 m0 x := by
  rcases h with h | h | h | ⟨h1, h3, hp⟩
  · exact .inl ⟨h.1, by rw [h2]; omega⟩
  · have := hOut _ h; exact .inl ⟨this.1, by rw [h2]; exact this.2⟩
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨h1, h3, fun ⟨b, hb, ho, hm⟩ => hp ⟨b, hlv b hb ho, List.not_mem_nil, hm⟩⟩))

/-- **A word the loop keeps is kept by a callee** whose write set is within the loop's. -/
theorem notW_sub {live own lv : List Hole} {XO Out : (Reg → Word) → MachineState → Word → Prop}
    {R0 r : Reg → Word} {m0 M : MachineState} {top x : Word} (h2 : R0 .x2 = top) (hr2 : (r .x2).toNat ≤ top.toNat)
    (hOut : ∀ y, Out r M y → env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat)
    (hlv : ∀ b ∈ live, b ∉ own → b ∈ lv) (hk : ¬ HeapW env live own XO R0 m0 x) : ¬ HeapW env lv [] Out r M x :=
  fun h => hk (heapW_sub h2 hr2 hOut hlv h)

/-- **The heap's top after a call**, at most the entry's bound plus the drift: by `PostRel` where that fits the heap,
else by the heap's end. -/
theorem hi_after {lv own lv' : List Hole} {g g' : LHeap} {M M' : MachineState} {τ D : Nat}
    (hA : AllocAt env.alloc M g lv) (hτ : g.list.hi ≤ τ) (hA' : AllocAt env.alloc M' g' lv')
    (hr : PostRel lv own τ D lv') : g'.list.hi ≤ τ + D := by
  by_cases hroom : τ + D ≤ env.alloc.top
  · have hb := GhostOk.bottom_le_hi hA.1 env.alloc_ok.2.1
    rw [hA.1.1] at hb
    exact hr.hi_le hA.1 hτ hA'.1 hroom (by omega)
  · have := hA'.1.2.2.1.hi_le_top
    rw [hA'.1.2.1] at this
    omega

/-- **An aligned range in a window is readable.** -/
theorem readOk_of {sp a : Word} {n : Nat} (ha : a.toNat % 8 = 0) (hn : n % 8 = 0) (hw : inWindow a n = true)
    (hs : a.toNat + n ≤ env.stackLimit.toNat ∨ sp.toNat ≤ a.toNat) : ReadOk env sp a n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · exact .inl h0
  refine .inr ⟨?_, ?_⟩
  · have e : BitVec.ofNat 64 (a.toNat / 8 * 8) = a := BitVec.eq_of_toNat_eq (by simp; omega)
    rw [e, show (a.toNat + n + 7) / 8 * 8 - a.toNat / 8 * 8 = n by omega]
    exact hw
  · rw [show (a.toNat + n + 7) / 8 * 8 = a.toNat + n by omega, show a.toNat / 8 * 8 = a.toNat by omega]
    exact hs

/-- **A slice kept** by a memory agreeing on its bytes. -/
theorem eslice_congr {sp ptr len : Word} {xs : List E} {M M' : MachineState}
    (h : Contracts.ESliceH env sp ptr len xs M)
    (hk : ∀ y : Word, ptr.toNat ≤ y.toNat → y.toNat < ptr.toNat + 16 * xs.length → M'.getMem y = M.getMem y) :
    Contracts.ESliceH env sp ptr len xs M' := by
  have hb := Contracts.ESliceH.bound h
  obtain ⟨hl, ⟨hb', he⟩, hr⟩ := h
  refine ⟨hl, ⟨hb', fun k hk' => ?_⟩, hr⟩
  have := he k hk'
  simp only [List.length_map] at hk'
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize] at this ⊢
  have e0 : (ptr + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 0).toNat = ptr.toNat + 16 * k := by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]; rfl
  have e8 : (ptr + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8).toNat = ptr.toNat + 16 * k + 8 := by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  rw [hk _ (by omega) (by omega), hk _ (by omega) (by omega)]
  exact this

/-- **Bytes off the free heap and outside the callee's stack are kept** by a callee owning nothing. -/
theorem kept_of_offFree {lv : List Hole} {sp a top : Word} {n : Nat} {M Mw : MachineState} {g : LHeap}
    (hW : WindowsH env top Mw) (hA : AllocAt env.alloc M g lv)
    (ho : OffFree env lv a n) (hs : a.toNat + n ≤ env.stackLimit.toNat ∨ sp.toNat ≤ a.toNat) :
    KeptH env lv [] sp a n := by
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hW
  intro x h1 h2
  rcases ho with h0 | ⟨hb, hh⟩ | ⟨b, hb, b1, b2⟩
  · omega
  · rintro (h | h | h | ⟨h, h', -⟩)
    · omega
    · exact h
    · omega
    · omega
  · obtain ⟨c1, c2, -⟩ := allocAt_block hA hb
    rintro (h | h | h | ⟨-, -, h⟩)
    · omega
    · exact h
    · omega
    · exact h ⟨b, hb, List.not_mem_nil, by omega, by simp only [Hole.stop]; omega⟩

/-- **A slice for a callee is one for a callee below it.** -/
theorem eslice_lower {sp sp' ptr len : Word} {xs : List E} {M : MachineState}
    (h : Contracts.ESliceH env sp ptr len xs M) (hs : sp'.toNat ≤ sp.toNat) :
    Contracts.ESliceH env sp' ptr len xs M := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  rcases h3 with h | ⟨a, b, c⟩
  · exact .inl h
  · exact .inr ⟨a, b, by omega⟩

section Fx

variable {L : Link} {R0 : Reg → Word} {m0 : MachineState} {cs : List (Model.StackWeightRust × E)}
  {claims : List ColumnClaim} {l : Model.LayoutRust} {cbs : List (List Hole)} {bc : Word} {lbs live own : List Hole}
  {τ : Nat}

/-- **`self`'s header is not written by a callee** owning nothing, with the loop's unowned blocks in use. -/
theorem Fx.hdrNotW (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) {lv : List Hole}
    {Out : (Reg → Word) → MachineState → Word → Prop} {r : Reg → Word} {M Mw : MachineState} {g : LHeap}
    (hW : WindowsH env top Mw) (hA : AllocAt env.alloc M g lv) (hlv : ∀ b ∈ live, b ∉ own → b ∈ lv)
    (hr2 : (r .x2).toNat ≤ top.toNat)
    (hOut : ∀ y, Out r M y → env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat) (x : Word)
    (h1 : (R0 .x10).toNat ≤ x.toNat) (h2 : x.toNat < (R0 .x10).toNat + 24) : ¬ HeapW env lv [] Out r M x := by
  obtain ⟨-, hs⟩ := F.self
  have hsl := F.win.stackLimit_ge
  have ht := F.room
  rcases hs with ⟨h, -⟩ | ⟨b, hb, hbo, hb1, hb2⟩
  · exact calleeW_top hW hr2 (fun y hy => (hOut y hy).2) (by omega) (by omega)
  · exact calleeW_blk hW hA (fun y hy => (hOut y hy).1) (hlv b hb hbo) ⟨by omega, by omega⟩

/-- **`self` kept** by a frame missing its header's words and its blocks: the vector and its capacity. -/
theorem Fx.vecKeep (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) {W : Word → Prop}
    {M M' : MachineState} {xs : List (Model.StackWeightRust × E)} {bufs : List Hole}
    (hS : StackClaimsAtH M (R0 .x10) xs bufs) (hf : FrameW W M M')
    (hh : ∀ x : Word, (R0 .x10).toNat ≤ x.toNat → x.toNat < (R0 .x10).toNat + 24 → ¬ W x)
    (hb : ∀ x, InBlocks bufs x → ¬ W x) :
    StackClaimsAtH M' (R0 .x10) xs bufs ∧ memNat M' (R0 .x10).toNat = memNat M (R0 .x10).toNat := by
  obtain ⟨w0, -, -, e8, -⟩ := F.selfWin
  have := win_end w0
  refine ⟨StackClaimsAtH.keep hS (WK.of_rk (fun y h1 h2 => hf y (hh y h1 h2)) (by omega)) fun y hy => hf y (hb y hy),
    ?_⟩
  unfold memNat
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hf _ (hh _ le_rfl (by omega))]

/-- **A callee's frame kept by the loop**: one owning nothing, with the loop's unowned blocks and `self`'s blocks in
use, its stack and `Out` below the saved words, keeps the saved words, `self` and its capacity, and composes with the
frame since the entry. -/
theorem Fx.keepStep (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) {lv : List Hole}
    {Out : (Reg → Word) → MachineState → Word → Prop} {r : Reg → Word} {M M' : MachineState} {g : LHeap}
    {xs : List (Model.StackWeightRust × E)} {bufs : List Hole}
    (hA : AllocAt env.alloc M g lv) (hlv : ∀ b ∈ live, b ∉ own → b ∈ lv) (hbl : ∀ b ∈ bufs, b ∈ lv)
    (hr2 : (r .x2).toNat ≤ top.toNat - 64)
    (hOut : ∀ y, Out r M y → env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat - 64)
    (hK : Saved top R0 m0 M) (hF0 : FrameW (HeapW env live own XOut R0 m0) m0 M)
    (hS : StackClaimsAtH M (R0 .x10) xs bufs) (hf : FrameW (HeapW env lv [] Out r M) M M') :
    Saved top R0 m0 M' ∧ FrameW (HeapW env live own XOut R0 m0) m0 M' ∧ StackClaimsAtH M' (R0 .x10) xs bufs ∧
      memNat M' (R0 .x10).toNat = memNat M (R0 .x10).toNat := by
  have hW := F.win
  have ht := F.room
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hW
  have hO' : ∀ y, Out r M y → env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat := fun y h =>
    ⟨(hOut y h).1, by have := (hOut y h).2; omega⟩
  have hr2' : (r .x2).toNat ≤ top.toNat := by omega
  refine ⟨keep_frame hK hf (by omega) fun a h => ?_, FrameW.trans hF0 hf fun a h => heapW_sub F.h2 hr2' hO' hlv h,
    ?_⟩
  · rcases h with h | h | h | ⟨h, h', -⟩
    · exact .inl (by omega)
    · exact .inl (hOut a h).2
    · exact .inl (by omega)
    · exact .inl (by omega)
  · exact F.vecKeep hS hf (fun x h1 h2 => F.hdrNotW hW hA hlv hr2' hO' x h1 h2) fun x ⟨b, hb, hm⟩ =>
      calleeW_blk hW hA (fun y hy => (hO' y hy).1) (hbl b hb) hm

end Fx

end Rv64mc.ProofF.Multilinear.ExtendClaims
