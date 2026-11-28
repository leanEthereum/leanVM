/-
  Rv64mc.Proof.Layout.AddScaledFreshT.CloneCap

  `<Vec<usize> as Clone>::clone`'s total contract with a stronger postcondition than `CloneT.CloneSpecT`'s: besides
  `CloneT.ClonePostT`, the clone's capacity is the source's length (`CloneCapPostT`). `add_scaled` stores the clone
  of a monomial into `self`'s terms, and `AddScaledFreshT` needs every term's monomial's buffer by its capacity
  fresh or an entry term's: for an empty source `ClonePostT` states nothing of the clone's buffer, the capacity
  0 does. The proof is `CloneT.usize_total`'s script with the capacity's goal closed beside the others.

  ## Main definitions

  * `CloneCapPostT`, `CloneCapSpecT`

  ## Main results

  * `usize_total`, `CloneCapSpecT.weaken`
-/

import Rv64mc.Proof.Runtime.CloneT

namespace Rv64mc.Proof.Layout.AddScaledFreshT.CloneCap

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT VecT)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Runtime.CloneT

/-- `clone`'s postcondition with the capacity: `ClonePostT`, and the clone's capacity the source's length. -/
def CloneCapPostT (env : Env) (size : Nat) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  ClonePostT env size regs m r' m' ∧ vecCap m' (regs .x10) = regs .x12

/-- **The total contract of `<Vec<T> as Clone>::clone`** with the clone's capacity. -/
def CloneCapSpecT (env : Env) (size : Nat) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (ClonePreT env size) (CloneCapPostT env size) SretVecOut AbortStop

/-- The stronger contract gives `CloneSpecT`. -/
theorem CloneCapSpecT.weaken {env : Env} {size : Nat} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : CloneCapSpecT env size p i need) : CloneSpecT env size p i need :=
  Isa.TContract.mono h (fun _ _ _ _ hp => hp)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hp⟩, hc⟩ => ⟨⟨ha, hf, hs, hp.1⟩, hc⟩) fun _ _ _ _ _ _ _ hst => hst

set_option hygiene false in
/-- What is left after `rv_autoT` of the template, `CloneT`'s closing script with the capacity's goal. -/
local macro "clone_cap_close " s:num : tactic => `(tactic| (
    all_goals try simp only [rvCapAt, rvPtrAt, vecLen, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr,
      Layouts.Vec.len] at *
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
    · exact .inr ⟨by rw [hp3]; omega, by rw [hp3, hnF]; omega⟩
    · exact hc3))

set_option rv_sym.heap true in
/-- **`<Vec<usize> as Clone>::clone` is total** with the clone's capacity, with 48 bytes of stack beyond its
    callees'. -/
theorem usize_total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Gen.Alloc.Vec.VecUsize.AsClone.Clone.Link)
    (hp : p[i]? = some (Gen.Alloc.Vec.VecUsize.AsClone.Clone.tmpl L)) (hL : L.WF p)
    {need needA needM needH : Nat} (hnA : 48 + needA ≤ need) (hnM : 48 + needM ≤ need) (hnH : 48 + needH ≤ need)
    (hal : AllocSpecT env p L.alloc.idx needA) (hcp : MemcpySpecT env p L.memcpy.idx needM)
    (hhe : Aborts env p L.handleError.idx needH) : CloneCapSpecT env 8 p i need := by
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp with [hL] using [hal', hcp, hhe]
  clone_cap_close 3

end Rv64mc.Proof.Layout.AddScaledFreshT.CloneCap

/-- info: 'Rv64mc.Proof.Layout.AddScaledFreshT.CloneCap.usize_total' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.AddScaledFreshT.CloneCap.usize_total
