/-
  Rv64mc.Proof.Runtime.CloneB

  `<Vec<T> as Clone>::clone` never aborts for `T` of 8 bytes (`usize`) and 16 bytes (`E`) where the heap at entry
  holds the new buffer and `alloc`'s rounding (`CloneSpecB`): the size check passes since the source's `len`
  elements lie in a vector's buffer below `NEXT`, so `handle_error` is not called, and `alloc` is called under `Fits`
  (`AllocB`). The proof is `CloneT`'s, with `alloc` through `AllocSpecB`.

  ## Main definitions

  * `cloneBudget`, `ClonePreB`, `CloneSpecB`

  ## Main results

  * `usize_total`, `e_total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Runtime.CloneT
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.Runtime.CloneB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT VecT)
open Rv64mc.Proof.Runtime.AllocB (AllocSpecB allocBudget)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Runtime.CloneT (ClonePreT ClonePostT shl_ok not_dwordsOf toNat_add_neg next_setMem_win
  next_setMem_win0)

/-- `clone`'s budget, for `T` of `size` bytes: the new buffer of `len` elements (`a2`) and `alloc`'s rounding. -/
def cloneBudget (size : Nat) (regs : Reg → Word) (_m : MachineState) : Nat := (regs .x12).toNat * size + 7

/-- `clone`'s precondition with no abort: `ClonePreT` and `Fits`. -/
def ClonePreB (env : Env) (size : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  ClonePreT env size regs m ∧ Fits env (cloneBudget size) regs m

/-- **`<Vec<T> as Clone>::clone` with no abort**, `T` of `size` bytes. -/
def CloneSpecB (env : Env) (size : Nat) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (ClonePreB env size) (ClonePostT env size) SretVecOut

/-- The size check passes where `x * 2^s` is at most `c`. -/
theorem chk_ok {x c : Word} {s : Nat} (hs : s < 64) (h : x.toNat * 2 ^ s ≤ c.toNat) :
    (BinOp.ult.eval 0#64 (x >>> (64 - s)) ||| BinOp.ult.eval c (x <<< s)) = 0#64 := by
  have hc := c.isLt
  have hp : (2 : Nat) ^ (64 - s) * 2 ^ s = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
  have hx : x.toNat < 2 ^ (64 - s) :=
    Nat.lt_of_mul_lt_mul_right (a := 2 ^ s) (by rw [hp]; omega)
  have h1 : (x >>> (64 - s)).toNat = 0 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]; exact .inr hx
  have hsh : (x <<< s).toNat = x.toNat * 2 ^ s := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have g1 : ¬ (0#64 : Word).ult (x >>> (64 - s)) := by
    simp only [BitVec.ult, decide_eq_true_eq, h1, show (0#64 : Word).toNat = 0 from rfl]; omega
  have g2 : ¬ c.ult (x <<< s) := by simp only [BitVec.ult, decide_eq_true_eq, hsh]; omega
  show ((if (0#64 : Word).ult (x >>> (64 - s)) = true then (1 : Word) else 0) |||
    (if c.ult (x <<< s) = true then (1 : Word) else 0)) = 0#64
  simp only [g1, g2, Bool.false_eq_true, ↓reduceIte]
  rfl

set_option hygiene false in
/-- What is left after `rv_autoT` of either template, for `T` of `2 ^ s` bytes: `alloc`'s `Fits`, the size
    check's failure refuted, then `CloneT`'s script. -/
local macro "clone_close " s:num : tactic => `(tactic| (
    all_goals try (show (env.next _).toNat + allocBudget _ _ ≤ env.heapEnd.toNat
                   obtain ⟨hsh, -⟩ := shl_ok (s := $s) (by decide) hc_1
                   have h11 := hpre_11
                   unfold Fits cloneBudget at h11
                   simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
                   rw [hsh]
                   exact h11)
    all_goals try (show False
                   have hEnd := hpre_13.heapEnd_le
                   have hle : (regs .x12).toNat * 2 ^ $s ≤ (9223372036854775800#64 : Word).toNat := by
                     rw [show (9223372036854775800#64 : Word).toNat = 9223372036854775800 from rfl]
                     rcases hpre_10 with h0 | ⟨-, hl, -⟩
                     · rw [h0, Nat.zero_mul]; omega
                     · unfold Env.Live at hl; simp only [Nat.reducePow]; omega
                   first | exact hc (chk_ok (by decide) hle) | exact hc_1 (chk_ok (by decide) hle))
    all_goals try simp only [rvCapAt, rvPtrAt, vecLen, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr,
      Layouts.Vec.len] at *
    all_goals try rv_closeT
    all_goals
      obtain ⟨hsh, hle⟩ := shl_ok (s := $s) (by decide) hc_1
      simp only [show (9223372036854775800#64 : Word).toNat = 9223372036854775800 from rfl, Nat.reducePow] at hsh hle
      have hl := env.layout
      have hEnd := hpre_13.heapEnd_le
      have ho : (regs .x10).toNat + 24 < 2 ^ 64 := hpre_7
    -- `len * size = 0` with `len ≠ 0`: not reached, `len` is below `2 ^ 61`
    all_goals try
      have h0 : (regs .x12 <<< $s).toNat = 0 := by rw [hc_2]; rfl
      exact absurd (BitVec.eq_of_toNat_eq (by rw [show (0#64 : Word).toNat = 0 from rfl]; omega)) hc
    -- the copy's source: the old buffer, below `NEXT`
    all_goals
      have hn0 : (regs .x12).toNat ≠ 0 := by
        intro h
        have h3 : regs .x12 <<< $s = 0#64 := BitVec.eq_of_toNat_eq (by rw [hsh, h]; rfl)
        first | exact hc_2 h3 | exact hc h3
    -- `len = 0` with `len * size ≠ 0`: not reached
    all_goals try exact absurd (congrArg BitVec.toNat hc) hn0
    all_goals
      obtain ⟨hq1, hq2, hq3⟩ := hpre_10.resolve_left hn0
      unfold Env.Live at hq2
    · omega
    · omega
    · intro _ b h1 h2
      unfold InRange at h1 h2
      omega
    · have hn2 := hret2_14.2.1
      rw [hsh]
      exact .inr ⟨.inl ⟨by omega, by omega⟩, by unfold OffStack; omega, inWindow_iff.2 (.inl ⟨by omega, by omega⟩),
        by unfold OffStack; omega⟩
    -- after the copy: the header's words, in the caller's object, kept by `memcpy`
    all_goals
      have hW : InWin env (regs .x10) 24 := hpre_8
      have hnP : env.next (((m2.setMem (regs .x10) (regs .x12)).setMem (regs .x10 + 8#64) (r2 .x10)).setMem
          (regs .x10 + 16#64) 0#64) = env.next m2 := by
        rw [next_setMem_win hW (o := 16) (by decide), next_setMem_win hW (o := 8) (by decide),
          next_setMem_win0 hW (by decide)]
      simp only [CopyOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hnP] at keep3_2
      have h8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
      have h48 : (top + 0xffffffffffffffd0#64).toNat = top.toNat - 48 := toNat_add_neg rfl (by omega)
      have hown : (regs .x10).toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x10).toNat := by
        rw [← hpre_2]; exact hpre_6
      have hn2 := hret2_14.2.1
      have hc3 : m3.getMem (regs .x10) = regs .x12 := by
        rw [keep3_2 _ (by omega) (not_dwordsOf hret2_17 (by omega)),
          MachineState.getMem_setMem_ne (FinishGrow.ne16 ho).symm,
          MachineState.getMem_setMem_ne (FinishGrow.ne8 ho).symm,
          MachineState.getMem_setMem_eq]
      have hp3 : m3.getMem (regs .x10 + 8#64) = r2 .x10 := by
        rw [keep3_2 _ (by omega) (not_dwordsOf hret2_17 (by omega)),
          MachineState.getMem_setMem_ne (FinishGrow.ne816 ho), MachineState.getMem_setMem_eq]
      have hnF : env.next (m3.setMem (regs .x10 + 16#64) (regs .x12)) = env.next m3 :=
        next_setMem_win hW (o := 16) (by decide)
      have hn3 := hret3_14.1
      rw [hnP] at hn3
      rw [hsh] at hret2_18
    · rw [hc3, hp3]
      refine .inr ⟨by omega, ?_, hret2_17⟩
      unfold Env.Live
      rw [hnF]
      omega
    · rw [hc3]; omega
    · rw [hc3]
    · exact .inr ⟨by rw [hp3]; omega, by rw [hp3, hnF]; omega⟩))

-- `CloneT`'s script with the two goals more exceeds the default heartbeats.
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **`<Vec<usize> as Clone>::clone` with no abort**, with 48 bytes of stack beyond its callees'. -/
theorem usize_total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Gen.Alloc.Vec.VecUsize.AsClone.Clone.Link)
    (hp : p[i]? = some (Gen.Alloc.Vec.VecUsize.AsClone.Clone.tmpl L)) (hL : L.WF p)
    {need needA needM needH : Nat} (hnA : 48 + needA ≤ need) (hnM : 48 + needM ≤ need) (hnH : 48 + needH ≤ need)
    (hal : AllocSpecB env p L.alloc.idx needA) (hcp : MemcpySpecT env p L.memcpy.idx needM)
    (hhe : Aborts env p L.handleError.idx needH) : CloneSpecB env 8 p i need := by
  rv_autoT hp with [hL] using [hal, hcp, hhe]
  clone_close 3

-- `CloneT`'s script with the two goals more exceeds the default heartbeats.
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **`<Vec<E> as Clone>::clone` with no abort**, with 48 bytes of stack beyond its callees'. -/
theorem e_total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Gen.Alloc.Vec.VecE.AsClone.Clone.Link)
    (hp : p[i]? = some (Gen.Alloc.Vec.VecE.AsClone.Clone.tmpl L)) (hL : L.WF p)
    {need needA needM needH : Nat} (hnA : 48 + needA ≤ need) (hnM : 48 + needM ≤ need) (hnH : 48 + needH ≤ need)
    (hal : AllocSpecB env p L.alloc.idx needA) (hcp : MemcpySpecT env p L.memcpy.idx needM)
    (hhe : Aborts env p L.handleError.idx needH) : CloneSpecB env 16 p i need := by
  rv_autoT hp with [hL] using [hal, hcp, hhe]
  clone_close 4

/-- `ClonePreB` at the heap end `hE = NEXT + cloneBudget`: the result's slot `Owned` (below `NEXT` or above the
    stack pointer), so `Placed`. -/
theorem preB_lower {env : Env} {size need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (ClonePreB env size) ret top regs m)
    (hle : (env.next m).toNat + cloneBudget size regs m = hE.toNat) : ClonePreB (env.lowerHeap hE) size regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hp, hw, ha, hb⟩, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨hp, Runtime.WinB.InWin.lower hw ?_ hn hge, ha, hb⟩, ?_⟩
  · rcases hp.1 with h1 | h1
    · exact .inl h1
    · rw [ht] at h1
      exact .inr (show env.stackLimit.toNat ≤ (regs .x10).toNat by omega)
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **`clone`'s heap use**: `NEXT` at most `cloneBudget` higher (`HoldsT.within`). -/
theorem within {env : Env} {size : Nat} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : CloneSpecB env size p i need)
    (hl : ∀ hE, CloneSpecB (env.lowerHeap hE) size p i need) :
    HoldsT env p i need (ClonePreB env size)
      (fun regs m r' m' => ClonePostT env size regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + cloneBudget size regs m) SretVecOut :=
  HoldsT.within (Pre := fun e => ClonePreB e size) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Runtime.CloneB

/-- info: 'Rv64mc.Proof.Runtime.CloneB.usize_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.CloneB.usize_total

/-- info: 'Rv64mc.Proof.Runtime.CloneB.e_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.CloneB.e_total
