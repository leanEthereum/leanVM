module

public import ProverX64V3Clmul.Ntt.Deep.Ready

/-!
# `DeepPass::in_place`'s closure: the claim's bytes

The bytes a claim may write and keep across the sink's calls (`Stk`): its stack and return address
(`scratchRet m0 S`) and worker `0`'s `SCRATCH` cell (`cell0`), which `with_scratch` writes and which the claim's
`Same` leaves unstated (`SameAfterCell`). Each is `Safe` (`Ok.stk_safe`): not the sink's, not the runtime's,
data memory at the claim's start, in none of the heap's blocks and none of the workers' lines then. So are the
job's regions and the window (`Ok.rs_safe`, `Ok.win_safe`).
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters
open ProverX64V3Clmul.Ntt.HandOver (Safe inRange_base inRange_add')

@[expose] public section

namespace DCtx

variable (x : DCtx)

/-- Worker `0`'s `SCRATCH` cell. -/
def cell0 : BitVec 64 := scratchCell (x.tbs 0) x.off

/-- **The bytes the claim writes and keeps**: its stack below the return address, worker `0`'s cell. The return
address is not among them: no call writes it, so the closure's return finds it (`Loop.Done`), and the claim's
frame (`RtFrame`'s `scratch`) does not cover it. -/
def Stk (p : BitVec 64) : Prop := scratch x.m0 x.S p ∨ InRange x.cell0 scratchCellBytes p

end DCtx

end

public section

namespace DCtx

variable [Host] {x : DCtx}

/-- A byte of the sink's bytes is one of the job's. -/
theorem jx_jb {p : BitVec 64} (h : x.Jx p) : x.Jb p := .inr h

section
variable (hx : x.Ok)
include hx

theorem Ok.stackOk : StackOk x.m0 x.S := hx.pre.1.2.2.2.1
theorem Ok.rsp16 : (rspOf x.m0).toNat % 16 = 8 := hx.pre.1.2.2.2.2.1
theorem Ok.stackJ : ∀ p, scratchRet x.m0 x.S p → ¬ x.Jb p := hx.pre.1.2.2.2.2.2.1
theorem Ok.df : x.m0.df = false := hx.pre.1.2.2.2.2.2.2.2.2.2
theorem Ok.heap : HeapPre x.S x.σ0 x.T x.tbs x.off x.lines x.H x.m0 := hx.pre.2.1
theorem Ok.rtAt : RtAt x.rt x.σ0 x.m0.dmem := hx.pre.2.2.1
theorem Ok.tls : TlsScratch x.σ0 x.T x.tbs x.off x.lines x.m0.dmem := hx.pre.2.2.2.1
theorem Ok.offRt : ∀ p, x.Jb p ∨ scratchRet x.m0 x.S p → OffRt x.σ0 x.T x.tbs x.off x.lines p :=
  hx.pre.2.2.2.2

theorem Ok.T_pos : 0 < x.T := Nat.lt_of_le_of_lt (Nat.zero_le _) hx.claim.2.2

theorem Ok.S_le : x.S ≤ (rspOf x.m0).toNat := hx.stackOk.1
theorem Ok.rsp_lt : (rspOf x.m0).toNat + 8 ≤ 2 ^ 64 := hx.stackOk.2.1

theorem Ok.stackBase_toNat : (rspOf x.m0 - BitVec.ofNat 64 x.S).toNat = (rspOf x.m0).toNat - x.S := by
  have := hx.S_le
  have : x.S < 2 ^ 64 := by have := hx.rsp_lt; omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
  omega

/-- The claim's stack and return address, as an interval. -/
theorem Ok.scratchRet_iff {p : BitVec 64} :
    scratchRet x.m0 x.S p ↔ (rspOf x.m0).toNat - x.S ≤ p.toNat ∧ p.toNat < (rspOf x.m0).toNat + 8 := by
  unfold scratchRet
  have := hx.stackBase_toNat
  have := hx.S_le
  have := hx.rsp_lt
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
  omega

theorem Ok.scratch_iff {p : BitVec 64} :
    scratch x.m0 x.S p ↔ (rspOf x.m0).toNat - x.S ≤ p.toNat ∧ p.toNat < (rspOf x.m0).toNat := by
  unfold scratch
  have := hx.stackBase_toNat
  have := hx.S_le
  have := hx.rsp_lt
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
  omega

/-- The claim's stack is in its stack and return address. -/
theorem Ok.scratch_ret {p : BitVec 64} (hp : scratch x.m0 x.S p) : scratchRet x.m0 x.S p := by
  rw [hx.scratch_iff] at hp
  rw [hx.scratchRet_iff]
  omega

/-- **The claim's stack and return address are `Safe`.** -/
theorem Ok.stack_safe {p : BitVec 64} (hp : scratchRet x.m0 x.S p) : Safe x.σ0 x.T x.lines x.m0 x.Jx x.H p := by
  refine ⟨fun hj ↦ hx.stackJ p hp (jx_jb hj), (hx.offRt p (.inr hp)).1, ?_, fun b hb hin ↦ hx.heap.2 b hb p hin hp,
    fun i hi hin ↦ (hx.offRt p (.inr hp)).2.2 i hi (.inr hin)⟩
  obtain ⟨e, hi⟩ := inRange_base hp
  rw [← e]
  exact hx.stackOk.2.2 _ hi

/-- **Worker `i`'s `SCRATCH` cell is `Safe`.** -/
theorem Ok.cell_safe {i : Nat} (hi : i < x.T) {p : BitVec 64}
    (hp : InRange (scratchCell (x.tbs i) x.off) scratchCellBytes p) : Safe x.σ0 x.T x.lines x.m0 x.Jx x.H p := by
  refine ⟨fun hj ↦ (hx.offRt p (.inl (jx_jb hj))).2.2 i hi (.inl hp), ((hx.tls i hi).2.2.2 p hp).1, ?_,
    fun b hb hin ↦ ((hx.heap.1 b hb).2 p hin).2.2 i hi (.inl hp), fun j hj hin ↦ ?_⟩
  · obtain ⟨e, hi'⟩ := inRange_base hp
    rw [← e]
    exact (hx.tls i hi).1.2.2.2.2.2.2.2.2.1 _ hi'
  · by_cases hij : i = j
    · subst hij; exact ((hx.tls i hi).2.2.2 p hp).2.2 hin
    · exact (hx.tls i hi).2.2.1 j hj hij p (.inl hp) (.inr hin)

/-- **The bytes the claim keeps are `Safe`.** -/
theorem Ok.stk_safe {p : BitVec 64} (hp : x.Stk p) : Safe x.σ0 x.T x.lines x.m0 x.Jx x.H p :=
  hp.elim (fun h ↦ hx.stack_safe (hx.scratch_ret h)) (hx.cell_safe hx.T_pos)

theorem Ok.stk_got {p : BitVec 64} (hp : x.Stk p) : GotApart p 1 :=
  hp.elim (fun h ↦ (hx.offRt p (.inr (hx.scratch_ret h))).2.1) fun h ↦ ((hx.tls 0 hx.T_pos).2.2.2 p h).2.1

/-- **The job's regions and the window are `Safe`.** -/
theorem Ok.jb_safe {p : BitVec 64} (hp : InRegions (x.rs ++ [x.win]) p) : Safe x.σ0 x.T x.lines x.m0 x.Jx x.H p := by
  have hor := hx.offRt p (.inl (.inl hp))
  have hi := DArgs.inv_iff.mp hx.inv
  refine ⟨fun ⟨hs, hj⟩ ↦ ?_, hor.1, ?_, fun b hb hin ↦ ?_, fun i hi' hin ↦ hor.2.2 i hi' (.inr hin)⟩
  · cases hss : x.sink with
    | none => rw [hss] at hs; cases hs
    | some s => exact (hx.ctx hss).1.apart p hp hj
  · obtain ⟨r, hr, hin⟩ := hp
    rcases List.mem_append.mp hr with hr | hr
    · exact hi.1.rs_mapped ⟨r, hr, hin⟩
    · rw [List.mem_singleton] at hr
      subst hr
      obtain ⟨e, hi'⟩ := inRange_base hin
      rw [← e]
      exact hi.1.2.2.2.2.2.1 _ hi'
  · cases hss : x.sink with
    | none => rw [hx.heapNone hss] at hb; cases hb
    | some s =>
      obtain ⟨e, hlt⟩ := inRange_base hin
      exact hi.2.2 s (by rw [hss]; rfl) b hb _ hlt (by rw [e]; exact hp)

end

end DCtx

end

end ProverX64V3Clmul.Ntt.Deep
