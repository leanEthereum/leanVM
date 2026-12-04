/-
  Rv64mcFaithful.ProofF.Runtime.FromElemE.Defs

  **What the proof of `vec![E::ZERO; n]` reads off its run** (wave T4). The run: six saves; `n` checked against
  `isize::MAX / 16` (`capacity_overflow`, unreachable under `Pre`); for no bytes the header `(0, 8, 0)`; else the
  inlined `GlobalAlloc::alloc` of `16 n` bytes (`allocate_first_fit` into `sp + 8`, `halt` on `Err`, `used` raised),
  for `n ≥ 2` `memset` of the first `n - 1` elements to zero, then the last element's two stores and the header
  (`tailT`, `Tail.lean`). After the allocation the run carries FromElemOpt's `Kept`.

  ## Main definitions

  * `TailR`: the registers at label 52, the last element's stores

  ## Main results

  * `ovf_big`: the overflow test fails only for `n ≥ 2 ^ 59`
  * `allocP_eq`, `sub16`: the stop's peak, the `memset` length
  * `sret_of`: `SretOk` as numbers, the slot unwritten by the run
  * `Kept.memset`: `Kept` through `memset` into the new block
  * `zero_elems`: the zeroed bytes as elements `(0, 0)`
-/

import Rv64mcFaithful.ProofF.Runtime.FromElemOpt.FromElemOpt
import Rv64mcFaithful.ProofF.Shared.Contracts.VecRuntime

namespace Rv64mc.ProofF.Runtime.FromElemE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Shifted (mem0)
open Rv64mc.ProofF.Runtime.FromElemOpt (Kept Unwritten unwritten_of heapW_of_blk)

/-- **The overflow test fails** only for `n ≥ 2 ^ 59`. -/
theorem ovf_big {n : Word}
    (h : ¬ BinOp.ult.eval 0#64 (n >>> 60) ||| BinOp.ult.eval 9223372036854775800#64 (n <<< 4) = 0#64) :
    2 ^ 59 ≤ n.toNat := by
  by_contra hlt
  have h1 : ¬ (0#64).ult (n >>> 60) := by
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat]
    omega
  have h2 : ¬ (9223372036854775800#64).ult (n <<< 4) := by
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  exact h (by simp [BinOp.eval, h1, h2])

theorem allocP_eq {k : Nat} (hk : k ≠ 0) : allocP (eB * k) = alignSize (16 * k) := by
  unfold allocP; split
  · rename_i h; simp only [eB, GenF.Layouts.E.byteSize] at h; omega
  · rfl

/-- `memset`'s length, `16 n - 16`. -/
theorem sub16 {x : Word} {n : Nat} (h : x.toNat = 16 * n) (hn : 1 ≤ n) :
    (x + 18446744073709551600#64).toNat = 16 * n - 16 := by
  rw [toNat_neg (k := 16) rfl (by omega), h]

/-- **The registers at label 52**: the frame's stack pointer, `n` in `s0` and `s4`, `sret` in `s1`, the block's
pointer `Qb` in `s3`, the last element's address in `s2`, the callee-saved registers above `s4` as at entry. -/
def TailR (top Qb : Word) (q : Nat) (regs R : Reg → Word) : Prop :=
  (R .x2 = top + 18446744073709551536#64 ∧ R .x8 = regs .x11 ∧ R .x9 = regs .x10 ∧ R .x19 = Qb ∧
    R .x20 = regs .x11 ∧ R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧
    R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27) ∧
    (R .x18).toNat = q + 16 * ((regs .x11).toNat - 1)

variable {env : EnvH} {live : List Hole} {regs : Reg → Word} {m : MachineState} {top : Word}

/-- **`SretOk` as numbers**: `sret` 8-aligned, on the caller's stack or in the heap, unwritten by the run. -/
theorem sret_of {g : LHeap} (hg : GhostOk env.alloc g live) (h2 : regs .x2 = top) (hs : SretOk env live regs) :
    (regs .x10).toNat % 8 = 0 ∧ ((top.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ 0xc0000000) ∨
      (env.alloc.bottom ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ env.alloc.top)) ∧
    Unwritten env live regs m (regs .x10) 24 := by
  obtain ⟨hd, hs8, hso⟩ := hs
  have hly := env.layout
  simp only [vecB, GenF.Layouts.Vec.byteSize] at hd hso
  have f1 : (regs .x10).toNat / 8 * 8 = (regs .x10).toNat := by omega
  have f2 : ((regs .x10).toNat + 24 + 7) / 8 * 8 = (regs .x10).toNat + 24 := by omega
  rcases hd with hd | hd | hd
  · exact absurd hd (by decide)
  all_goals rw [f1, f2] at hd
  all_goals refine ⟨hs8, by rw [← h2]; omega, unwritten_of hg (by omega) hso⟩

/-- **`Kept` through `memset`** of `len` bytes at the new block's start, with the callee's stack below `top - 80`. -/
theorem Kept.memset {g' : LHeap} {q sz len : Nat} {ret Qb : Word} {M M' : MachineState}
    (h : Kept env live g' q sz top ret regs m M) (h2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 80 ≤ top.toNat) (hq : Qb.toNat = q) (hlen : len ≤ sz)
    (hf : ∀ a : Word, ¬ StackW env (top + 18446744073709551536#64)
      (fun a => Qb.toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < Qb.toNat + len) a → M'.getMem a = M.getMem a)
    (hst : env.Static M') (hcd : M'.code = M.code) : Kept env live g' q sz top ret regs m M' := by
  obtain ⟨hA, hFr, hSv, hSt, hW, hcd0⟩ := h
  have hk := hA.1.2.2.1.block _ (List.mem_cons_self ..)
  rw [hA.1.1, hA.1.2.1] at hk
  simp only [Hole.stop] at hk
  have hly := env.layout
  have hao := env.alloc_ok.2.2.1
  have hss := env.stat_le_stack
  have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := toNat_neg rfl (by omega)
  have hW' : ∀ a : Word, StackW env (top + 18446744073709551536#64)
      (fun a => Qb.toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < Qb.toNat + len) a →
      (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 80) ∨ (q ≤ a.toNat ∧ a.toNat < q + sz) := by
    rintro a (⟨h1, h3⟩ | ⟨h1, h3⟩)
    · rw [e80] at h3; exact .inl ⟨h1, h3⟩
    · rw [hq] at h1 h3; exact .inr ⟨by omega, by omega⟩
  refine ⟨Auto.allocAt_frame hA hf fun a ha => ?_, fun y hy => ?_, fun y h1 h3 => ?_, hst,
    hW.after (by rw [hcd, hcd0]), by rw [hcd, hcd0]⟩
  · rcases hW' a ha with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact Auto.keepA_out hA.1 ⟨by omega, by omega⟩
    · exact Auto.keepA_live hA.1 (by omega) (List.mem_cons_self ..) (by simp only [Hole.Mem, Hole.stop]; omega)
  · rw [hf y fun hw => hy ?_]
    · exact hFr y hy
    rcases hW' y hw with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact HeapW.stack h1 (by rw [h2]; omega)
    · exact heapW_of_blk hA.1 h1 h3
  · rw [hf y fun hw => by rcases hW' y hw with h | h <;> omega]
    exact hSv y h1 h3

/-- **An aligned doubleword of zeroed bytes is zero.** -/
theorem zero_word {M : MachineState} {d : Word} {n k : Nat} (hd : d.toNat % 8 = 0) (hdn : d.toNat + n < 2 ^ 64)
    (hk : 8 * k + 8 ≤ n) (h : ∀ j, j < n → M.getByte (d + BitVec.ofNat 64 j) = BitVec.truncate 8 0#64) :
    M.getMem (d + BitVec.ofNat 64 (8 * k)) = 0#64 := by
  have ed : (d + BitVec.ofNat 64 (8 * k)).toNat = d.toNat + 8 * k := toNat_add_lt (by omega)
  apply eq_of_forall_extractByte
  intro j hj
  rw [← getByte_aligned (by rw [ed]; omega) hj]
  have e1 : d + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j = d + BitVec.ofNat 64 (8 * k + j) := by
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_lt (by rw [ed]; omega), ed, toNat_add_lt (by omega)]; omega
  rw [e1, h _ (by omega)]
  simp [extractByte]

/-- **`memset`'s zeroed bytes as elements**: the first `n` elements from the block's start are `(0, 0)`. -/
theorem zero_elems {M : MachineState} {Qb : Word} {q n : Nat} (hq : Qb.toNat = q) (hq8 : q % 8 = 0)
    (hn : q + 16 * n < 2 ^ 64)
    (h : ∀ j, j < 16 * n → M.getByte (Qb + BitVec.ofNat 64 j) = BitVec.truncate 8 0#64) :
    ∀ t, t < n → ∀ w : Word, w.toNat = q + 16 * t → EAtH M w (0, 0) := by
  intro t ht w hw
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1]
  have ew : ∀ c : Nat, c < 16 → (w + BitVec.ofNat 64 c).toNat = w.toNat + c := fun c hc => toNat_add_lt (by omega)
  refine ⟨?_, ?_⟩
  · rw [show w + BitVec.ofNat 64 0 = Qb + BitVec.ofNat 64 (8 * (2 * t)) from
      BitVec.eq_of_toNat_eq (by rw [ew 0 (by omega), toNat_add_lt (by omega), hq, hw]; omega)]
    exact zero_word (by rw [hq]; exact hq8) (by omega) (by omega) h
  · rw [show w + BitVec.ofNat 64 8 = Qb + BitVec.ofNat 64 (8 * (2 * t + 1)) from
      BitVec.eq_of_toNat_eq (by rw [ew 8 (by omega), toNat_add_lt (by omega), hq, hw]; omega)]
    exact zero_word (by rw [hq]; exact hq8) (by omega) (by omega) h

end Rv64mc.ProofF.Runtime.FromElemE
