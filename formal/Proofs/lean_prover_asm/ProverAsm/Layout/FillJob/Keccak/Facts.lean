module

public import ProverAsm.Layout.FillJob.Keccak.Cuts
public import ProverAsm.Layout.FillJob.Keccak
public import ProverAsm.Layout.FillJob.SpecIn
public import ProverAsm.Layout.FillJob.Keccak.Windows
public import ProverAsm.Witness.X64.Tramp.Run.Facts
public import ProverAsm.Witness.X64.Tramp.Run.Kit

/-!
# `KECCAK`'s fill's trampoline: a claim and what each cut carries

A claim of the trampoline (`Ctx`): the machine at its entry `m0`, the claim's stack `S` and the
stack `Sb` the block's piece and `memcpy` get, the runtime at `σ0` with the workers' scratches
holding `lines`, the claim, the fill's environment `y`, arguments `a` and dispatch start `d0`. `Ok`
is `JobSpec`'s precondition on it.

The cut proof's outer memory (`Ctx.Out`): the claim's stack below the frame's region, the runtime's
memory at the entry (its own and the scratches' lines), `TABLES`' 56 bytes and the claim's rows of
the windows (`fillW`). Every region of the cuts is off it: the stack's by arithmetic, the others are
the job's bytes (`FillJ`), which are off the runtime (`OffRt`), off the stack, and, but for `TABLES`'
56 bytes, apart from `TABLES` and the windows (`FillInv`).
-/

namespace ProverAsm.Contract.Layout.FillJobKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Witness.Tables (TableKind runRows)
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne inRange_one toNat_and_m32 byteOf_eq)

@[expose] public section

/-- **A claim of `KECCAK`'s trampoline.** -/
structure Ctx where
  /-- The machine at the trampoline's entry. -/
  m0 : MachineData
  rt : Runtime
  /-- The claim's stack, and the stack the block's piece and `memcpy` get. -/
  S : Nat
  Sb : Nat
  T : Nat
  tbs : Nat → BitVec 64
  off : Nat
  σ0 : RtState
  lines : Nat → BitVec 64 × Nat
  cl : Claim
  y : FillEnv
  a : FillArgs
  Fresh : BitVec 64 → Prop
  d0 : DataMem

namespace Ctx

variable (x : Ctx)

/-- RSP at the entry. -/
def rsp0 : BitVec 64 := rspOf x.m0

/-- The frame: the pushes' end aligned down to `32`, less `51488`. -/
def fr : BitVec 64 := ((x.rsp0 - 48#64) &&& 18446744073709551584#64) - 51488#64

/-- The claim's stack's lowest byte. -/
def lo : BitVec 64 := x.rsp0 - BitVec.ofNat 64 x.S

/-- The job's bytes. -/
def J [Kraken.Labels] (p : BitVec 64) : Prop := FillJ .keccak x.y x.a p

/-- A byte of a worker's scratch lines at the entry. -/
def InLines (p : BitVec 64) : Prop :=
  ∃ i < x.T, InRange (lineBlock (x.lines i)).1 (lineBlock (x.lines i)).2 p

/-- **The outer memory**: the claim's stack below the frame's region, the runtime's memory at the
entry, `TABLES`' 56 bytes and the claim's rows of the windows. -/
def Out [Kraken.Labels] (p : BitVec 64) : Prop :=
  InRange x.lo (x.fr - 8#64 - x.lo).toNat p ∨ x.σ0.own p ∨ x.InLines p ∨ T56 p ∨
    fillW .keccak x.a x.cl p

end Ctx

section
variable [Kraken.Labels]

/-- **What the entry gives**: `JobSpec`'s precondition on the claim, and the stack the callees get. -/
structure Ok (x : Ctx) : Prop where
  rdi : reg x.m0 .rdi = x.y.data
  rsi : (reg x.m0 .rsi).toNat = x.cl.start
  rdx : (reg x.m0 .rdx).toNat = x.cl.stop
  claim : x.cl.start < x.cl.stop
  stopLe : x.cl.stop ≤ (x.a.height + runRows - 1) / runRows
  stack : StackOk x.m0 x.S
  align : x.rsp0.toNat % 16 = 8
  big : x.Sb + 51600 ≤ x.S
  noJ : ∀ p, scratchRet x.m0 x.S p → ¬ x.J p
  inv : FillInv .keccak x.y x.a x.Fresh x.d0 x.m0.dmem
  rtAt : RtAt x.rt x.σ0 x.m0.dmem
  tls : TlsScratch x.σ0 x.T x.tbs x.off x.lines x.m0.dmem
  heap : HeapPre x.S x.σ0 x.T x.tbs x.off x.lines gPowBlocks x.m0
  offRt : ∀ p, x.J p ∨ scratchRet x.m0 x.S p → OffRt x.σ0 x.T x.tbs x.off x.lines p
  df : x.m0.df = false

end

/-! ## The frame -/

section
variable [Kraken.Labels] {x : Ctx}

theorem Ok.lo_toNat (hx : Ok x) : x.lo.toNat = x.rsp0.toNat - x.S := by
  have := hx.stack.1
  simp only [Ctx.lo, Ctx.rsp0] at *
  bv_omega

/-- **The frame's place**: `32`-aligned, `51544` to `51560` bytes below the entry's RSP, with the
callees' stack and more below it in the claim's stack. -/
theorem Ok.fr_toNat (hx : Ok x) :
    x.fr.toNat % 32 = 0 ∧ x.fr.toNat + 51544 ≤ x.rsp0.toNat ∧ x.rsp0.toNat ≤ x.fr.toNat + 51560 ∧
      x.lo.toNat + x.Sb + 16 ≤ x.fr.toNat := by
  have hs := hx.stack
  have hb := hx.big
  have ha := hx.align
  have hlo := hx.lo_toNat
  unfold StackOk at hs
  simp only [Ctx.rsp0] at *
  have h48 : (rspOf x.m0 - 48#64).toNat = (rspOf x.m0).toNat - 48 := by bv_omega
  have hm := toNat_and_m32 (rspOf x.m0 - 48#64)
  rw [h48] at hm
  have hf : x.fr.toNat = (rspOf x.m0).toNat - 48 - ((rspOf x.m0).toNat - 48) % 32 - 51488 := by
    simp only [Ctx.fr, Ctx.rsp0]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hm]; simp; omega), hm]
    simp
  omega

/-- A byte between the claim's stack's bottom and its return address is on it. -/
theorem Ok.stackOf (hx : Ok x) {p : BitVec 64} (h1 : x.lo.toNat ≤ p.toNat)
    (h2 : p.toNat < x.rsp0.toNat + 8) : scratchRet x.m0 x.S p := by
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  simp only [scratchRet, InRange, Ctx.rsp0, Ctx.lo] at *
  rw [BitVec.toNat_sub]
  omega

/-- A byte of the claim's stack is off the runtime, was data memory at the entry and is no byte of
the job's. -/
theorem Ok.stackOff (hx : Ok x) {p : BitVec 64} (hp : scratchRet x.m0 x.S p) :
    ¬ x.σ0.own p ∧ ¬ Unm x.m0 p ∧ OffRt x.σ0 x.T x.tbs x.off x.lines p ∧ ¬ x.J p := by
  have hst := hx.stack
  unfold StackOk at hst
  refine ⟨(hx.offRt p (.inr hp)).1, fun hu ↦ ?_, hx.offRt p (.inr hp), hx.noJ p hp⟩
  have hlt : (p - (rspOf x.m0 - BitVec.ofNat 64 x.S)).toNat < x.S + 8 := hp
  have e : p = rspOf x.m0 - BitVec.ofNat 64 x.S +
      BitVec.ofNat 64 (p - (rspOf x.m0 - BitVec.ofNat 64 x.S)).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have := hst.2.2 _ hlt
  rw [← e] at this
  unfold Unm at hu
  rw [Option.isNone_iff_eq_none.mp hu] at this
  cases this

/-- **Byte `i` of the frame's region** (the frame and the 8 bytes below it): on the claim's stack,
above the outer stack. -/
theorem Ok.frameByte (hx : Ok x) {i : Nat} (hi : i < 51496) :
    (x.fr - 8#64 + BitVec.ofNat 64 i).toNat = x.fr.toNat - 8 + i ∧
      scratchRet x.m0 x.S (x.fr - 8#64 + BitVec.ofNat 64 i) ∧
      ¬ InRange x.lo (x.fr - 8#64 - x.lo).toNat (x.fr - 8#64 + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2, h3, h4⟩ := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  simp only [Ctx.rsp0] at *
  have e : (x.fr - 8#64 + BitVec.ofNat 64 i).toNat = x.fr.toNat - 8 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  refine ⟨e, ?_, ?_⟩
  · simp only [scratchRet, InRange]
    rw [BitVec.toNat_sub, e, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · simp only [InRange]
    rw [BitVec.toNat_sub, e, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

/-- A byte between the frame region's bounds. -/
theorem Ok.frameIn (hx : Ok x) {p b : BitVec 64} (hb : b = x.fr - 8#64) {lo hi : Nat}
    (hhi : hi ≤ 51496) (h1 : b.toNat + lo ≤ p.toNat) (h2 : p.toNat < b.toNat + hi) :
    scratchRet x.m0 x.S p := by
  subst hb
  obtain ⟨i, hi, rfl⟩ := addr_of_range (n := 51496) (Nat.le_trans (Nat.le_add_right _ _) h1)
    (by omega)
  exact (hx.frameByte hi).2.1

/-- Byte `i` of the pushes' 48 bytes and the return address. -/
theorem Ok.pushByte (hx : Ok x) {i : Nat} (hi : i < 56) :
    (x.rsp0 - 48#64 + BitVec.ofNat 64 i).toNat = x.rsp0.toNat - 48 + i ∧
      scratchRet x.m0 x.S (x.rsp0 - 48#64 + BitVec.ofNat 64 i) ∧
      ¬ InRange x.lo (x.fr - 8#64 - x.lo).toNat (x.rsp0 - 48#64 + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2, h3, h4⟩ := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hst := hx.stack
  have hb := hx.big
  unfold StackOk at hst
  simp only [Ctx.rsp0] at *
  have e : (rspOf x.m0 - 48#64 + BitVec.ofNat 64 i).toNat = (rspOf x.m0).toNat - 48 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  refine ⟨e, hx.stackOf (by rw [e]; omega) (by rw [e]; simp only [Ctx.rsp0]; omega), ?_⟩
  simp only [InRange]
  rw [BitVec.toNat_sub, e, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- A byte between the pushes' bounds. -/
theorem Ok.pushIn (hx : Ok x) {p : BitVec 64} {lo hi : Nat} (hhi : hi ≤ 56)
    (h1 : (x.rsp0 - 48#64).toNat + lo ≤ p.toNat) (h2 : p.toNat < (x.rsp0 - 48#64).toNat + hi) :
    scratchRet x.m0 x.S p ∧ ¬ InRange x.lo (x.fr - 8#64 - x.lo).toNat p := by
  obtain ⟨i, hi, rfl⟩ := addr_of_range (n := 56) (Nat.le_trans (Nat.le_add_right _ _) h1)
    (by omega)
  exact (hx.pushByte hi).2

theorem Ok.frameNoWrap (hx : Ok x) : NoWrap (x.fr - 8#64) 51496 := by
  obtain ⟨h1, h2, h3, h4⟩ := hx.fr_toNat
  have hst := hx.stack
  unfold StackOk at hst
  unfold NoWrap
  simp only [Ctx.rsp0] at *
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem Ok.frameApartPush (hx : Ok x) : Apart (x.fr - 8#64) 51496 (x.rsp0 - 48#64) 56 := by
  obtain ⟨h1, h2, h3, h4⟩ := hx.fr_toNat
  have hst := hx.stack
  have hb := hx.big
  have hlo := hx.lo_toNat
  unfold StackOk at hst
  unfold Apart
  simp only [Ctx.rsp0] at *
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- A byte of the outer stack is on the claim's stack. -/
theorem Ok.outLow (hx : Ok x) {p : BitVec 64} (h : InRange x.lo (x.fr - 8#64 - x.lo).toNat p) :
    scratchRet x.m0 x.S p := by
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  have : (x.fr - 8#64 - x.lo).toNat = x.fr.toNat - 8 - x.lo.toNat := by
    simp only [Ctx.lo, Ctx.rsp0] at *; bv_omega
  simp only [scratchRet, InRange, Ctx.rsp0, Ctx.lo] at *
  omega

/-! ## The job's bytes -/

/-- The job's bytes were data memory at the entry. -/
theorem Ok.jMapped (hx : Ok x) {p : BitVec 64} (hp : x.J p) : (x.m0.dmem.get? p).isSome := by
  have hinv := hx.inv
  rcases hp with ⟨r, hr, hin⟩ | hp
  · -- a window: of the height, one of the fill's columns
    simp only [FillArgs.regions, List.mem_map, List.mem_filter] at hr
    obtain ⟨w, ⟨hw, -⟩, rfl⟩ := hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    rcases hinv.2.2.2.2.1 _ hw with h0 | hh
    · simp only [h0, Nat.mul_zero] at hin
      exact absurd hin (by simp [InRange])
    · by_cases h0 : x.a.windows[i].2 = 0
      · simp only [h0, Nat.mul_zero] at hin
        exact absurd hin (by simp [InRange])
      have hc := mem_fillAddrs (kind := .keccak) hi h0
      rw [eq_add_sub x.a.windows[i].1 p]
      exact (hinv.2.2.2.2.2.2.2.2.2.2.2.2.1.1 _ hc).1 _ (by simp only at hin; rw [← hh]; exact hin)
  · exact hinv.2.2.2.2.2.2.2.2.2.2.1 p hp

/-- **The job's bytes are off the outer memory but `TABLES`' 56 bytes and the windows**, off the
claim's stack, and data memory at the entry. -/
theorem Ok.readsOut (hx : Ok x) {p : BitVec 64} (hp : FillReads .keccak x.y x.a p) (h56 : ¬ T56 p) :
    ¬ x.Out p ∧ ¬ scratchRet x.m0 x.S p ∧ ¬ Unm x.m0 p := by
  have hJ : x.J p := .inr hp
  have hoff := hx.offRt p (.inl hJ)
  have hmap := hx.inv.2.2.2.2.2.2.2.2.2.2.1 p hp
  refine ⟨fun ho ↦ ?_, fun hs ↦ hx.noJ p hs hJ, fun hu ↦ by
    unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at hmap; cases hmap⟩
  rcases ho with ho | ho | ⟨i, hi, ho⟩ | ho | ho
  · exact hx.noJ p (hx.outLow ho) hJ
  · exact hoff.1 ho
  · exact hoff.2.2 i hi (.inr ho)
  · exact h56 ho
  · exact hx.inv.2.2.2.2.2.2.2.2.2.2.2.2.2 p (fillW_windows ho) hp

end

end

end ProverAsm.Contract.Layout.FillJobKeccak
