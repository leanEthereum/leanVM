/-
  Rv64mc.Proof.Runtime.CloneT

  `<Vec<T> as Clone>::clone` is total for `T` of 8 bytes (`usize`) and 16 bytes (`E`): called with the result's
  slot (`a0`) and the source's buffer and length (`a1`, `a2`), it checks that `len * size` fits an `isize` (else
  `handle_error`), allocates the new buffer (`alloc`, none when there are no bytes), writes the header and copies the
  bytes (`memcpy`). Its result is a vector's (`VecReprT.VecT`) of the source's length, its buffer fresh; the run ends
  with the guest's abort (`AbortStop`) where `alloc` or `handle_error` does. The precondition: the result's slot
  `Spec/Runtime/Vec`'s `SretPre` (a caller's object), in a window and 8-byte aligned; the source a vector's buffer
  holding `len` elements (`BufT` with the length for the capacity). It does not state the bytes copied.

  The two templates differ only in the shifts by `T`'s size, so both proofs are one script over the shift
  (`clone_close`).

  ## Main definitions

  * `ClonePreT`, `ClonePostT`, `CloneSpecT`

  ## Main results

  * `usize_total`, `e_total`
  * `toNat_add_neg`: an offset below a word, as a number
  * `next_setMem_win`, `next_setMem_win0`: `NEXT` kept by a store into a range in a window
-/

import Rv64mc.Proof.Runtime.FinishGrow
import Rv64mc.Tactic.SymT
import Rv64mc.Proof.Runtime.Alloc
import Rv64mc.Proof.Runtime.CopyT

namespace Rv64mc.Proof.Runtime.CloneT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime





/-- `t + c` as a number, for `c` the word of `-k` and `k ≤ t`. -/
theorem toNat_add_neg {t c : Word} {k : Nat} (hc : c.toNat + k = 2 ^ 64) (hk : k ≤ t.toNat) :
    (t + c).toNat = t.toNat - k := by
  rw [BitVec.toNat_add]; omega

set_option hygiene false in
/-- What is left after `rv_autoT` of either template, for `T` of `2 ^ s` bytes. -/
local macro "clone_close " s:num : tactic => `(tactic| (
    all_goals try simp only [rvCapAt, rvPtrAt, vecLen, Gen.Layouts.RawVecInner.cap, Gen.Layouts.RawVecInner.ptr,
      Gen.Layouts.Vec.len] at *
    all_goals try rv_closeT
    all_goals
      obtain ⟨hsh, hle⟩ := shl_ok (s := $s) (by decide) hc_1
      simp only [show (9223372036854775800#64 : Word).toNat = 9223372036854775800 from rfl, Nat.reducePow] at hsh hle
      have hl := env.layout
      have hEnd := hpre_12.heapEnd_le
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

end Rv64mc.Proof.Runtime.CloneT
