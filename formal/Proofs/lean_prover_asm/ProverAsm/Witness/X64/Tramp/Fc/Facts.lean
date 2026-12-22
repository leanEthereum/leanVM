module

public import ProverAsm.Witness.X64.Tramp.Fc.Cuts
public import ProverAsm.Witness.X64.Tramp.RtTrack
public import ProverAsm.Witness.X64.Tramp.Run.Facts
public import ProverAsm.Runtime.FirstDispatch
public import ProverAsm.Runtime.Sites.BlocksLink

/-!
# `from_committed`'s trampoline: what each cut carries

A claim of `from_committed`'s trampoline (`Ctx`): the machine at its entry `m0`, the runtime at
`σ0` with the workers' scratches holding `lines`, the claim's tasks `[start, stop)`, the
environment's words (`fromCommittedWords`) and the extent. `Ok` is what the trampoline's
precondition and the job's invariant give at the entry.

The cut proof's parameters (`ProverAsm.Witness.X64.Tramp.Fc.Cuts`):

- the outer memory `Out`: the claim's stack below the frame region, and the memory the runtime
  owned at the entry;
- the heap part `Exts lo hi`: the extent's blocks of tasks `[lo, hi)`, which the claim writes;
- the facts: the ghosts' meanings (`BaseG`, `TaskG`), the runtime now (`RtNow`).
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne inRange_one byteOf_eq wordAt_known toNat_and_m32)

@[expose] public section

/-- **A claim of `from_committed`'s trampoline.** -/
structure Ctx where
  /-- The machine at the trampoline's entry. -/
  m0 : MachineData
  rt : Runtime
  /-- The claim's stack, and the stack a callee gets. -/
  S : Nat
  S' : Nat
  T : Nat
  tbs : Nat → BitVec 64
  off : Nat
  σ0 : RtState
  lines : Nat → BitVec 64 × Nat
  start : Nat
  stop : Nat
  /-- The environment's word, the closure, and the closure's pointers. -/
  data : BitVec 64
  c : BitVec 64
  np : BitVec 64
  dp : BitVec 64
  sl : BitVec 64
  /-- The committed column, its length in words, `n` and `depth`. -/
  cm : BitVec 64
  len : Nat
  n : Nat
  depth : Nat
  /-- The extent, its blocks, the slots' capacity and array. -/
  ext : BitVec 64
  written : Nat
  cap : BitVec 64
  arr : BitVec 64

namespace Ctx

variable (x : Ctx)

/-- RSP at the entry. -/
def rsp0 : BitVec 64 := rspOf x.m0

/-- The frame: RSP after the prologue, the pushes' end aligned down to `32`, less `1408`. -/
def fr : BitVec 64 := ((x.rsp0 - 48#64) &&& 18446744073709551584#64) - 1408#64

/-- The claim's stack's lowest byte. -/
def lo : BitVec 64 := x.rsp0 - BitVec.ofNat 64 x.S

/-- **The outer memory**: the claim's stack below the frame's region (a callee's stack), and the
memory the runtime owned at the entry. -/
def Out (p : BitVec 64) : Prop := InRange x.lo (x.fr - 8#64 - x.lo).toNat p ∨ x.σ0.own p

/-- The environment's words (`fromCommittedWords`). -/
def ws : List (BitVec 64 × Nat) :=
  fromCommittedWords x.data x.c x.np x.dp x.sl x.cm x.len x.n x.depth x.ext x.written x.cap x.arr

/-- Slot `t`'s first round's address: block `t`'s first round in the extent. -/
def slotBase (t : Nat) : BitVec 64 := x.ext + BitVec.ofNat 64 (8 * 12800 * t)

/-- The extent's blocks of tasks `[a, b)`. -/
def Exts (a b : Nat) (p : BitVec 64) : Prop :=
  ∃ t, a ≤ t ∧ t < b ∧ InRanges ((extBuf x.ext x.written).ranges t) p

/-- The runtime now, with the trampoline's live blocks `bs`. -/
def RtNow [Kraken.Labels] (bs : List (BitVec 64 × Nat)) (d : DataMem) : Prop :=
  Tramp.RtNow x.rt x.T x.tbs x.off x.lines x.σ0 x.m0 bs d

end Ctx

section
variable [Kraken.Labels]

/-- **What the entry gives**: the trampoline's precondition and the job's invariant, as the cut
proof uses them. -/
structure Ok (x : Ctx) : Prop where
  rdi : reg x.m0 .rdi = x.data
  rsi : (reg x.m0 .rsi).toNat = x.start
  rdx : (reg x.m0 .rdx).toNat = x.stop
  claim : x.start < x.stop
  inside : x.stop ≤ x.written
  stack : StackOk x.m0 x.S
  align : x.rsp0.toNat % 16 = 8
  big : x.S' + 1500 ≤ x.S
  words : ∀ q ∈ x.ws, WordAt x.m0.dmem q.1 8 q.2
  noWrap : ∀ q ∈ x.ws, NoWrap q.1 8
  /-- The environment's words are apart from the claim's stack. -/
  wordsOff : ∀ q ∈ x.ws, ∀ i < 8, ¬ scratchRet x.m0 x.S (q.1 + BitVec.ofNat 64 i)
  /-- The closure's 40 bytes and the slots' `Vec`'s 24 do not wrap. -/
  closure : NoWrap x.c 40
  slNoWrap : NoWrap x.sl 24
  rtAt : RtAt x.rt x.σ0 x.m0.dmem
  tls : TlsScratch x.σ0 x.T x.tbs x.off x.lines x.m0.dmem
  offWords : ∀ q ∈ x.ws, ∀ i < 8, OffRt x.σ0 x.T x.tbs x.off x.lines (q.1 + BitVec.ofNat 64 i)
  offStack : ∀ p, scratchRet x.m0 x.S p → OffRt x.σ0 x.T x.tbs x.off x.lines p
  df : x.m0.df = false
  /-- The extent: `written` blocks of `25` rounds of `12800` words, data memory that does not
  wrap, off the claim's stack and the runtime, apart from the environment's words. -/
  extNoWrap : NoWrap x.ext (8 * (25 * (12800 * x.written)))
  extMapped : Mapped x.m0.dmem x.ext (8 * (25 * (12800 * x.written)))
  extOff : ∀ p, InRange x.ext (8 * (25 * (12800 * x.written))) p →
    ¬ scratchRet x.m0 x.S p ∧ OffRt x.σ0 x.T x.tbs x.off x.lines p
  wordsExt : ∀ q ∈ x.ws, ∀ i < 8,
    ¬ InRange x.ext (8 * (25 * (12800 * x.written))) (q.1 + BitVec.ofNat 64 i)
  /-- The committed column: `25` lanes of `n` words, at most its length, data memory that does
  not wrap, off the claim's stack and the runtime, apart from the extent. -/
  lenLe : 25 * x.n ≤ x.len
  blocks : 512 * x.written ≤ x.n
  colNoWrap : x.cm.toNat + 200 * x.n ≤ 2 ^ 64
  colMapped : Mapped x.m0.dmem x.cm (200 * x.n)
  colOff : ∀ p, InRange x.cm (200 * x.n) p →
    ¬ scratchRet x.m0 x.S p ∧ OffRt x.σ0 x.T x.tbs x.off x.lines p
  colExt : Apart x.cm (200 * x.n) x.ext (8 * (25 * (12800 * x.written)))
  /-- Each slot's two words do not wrap. -/
  slotNoWrap : ∀ t < x.written, NoWrap (x.arr + BitVec.ofNat 64 (16 * t)) 16

end

/-! ## Addresses -/

section
variable [Kraken.Labels]

theorem Ok.lo_toNat {x : Ctx} (hx : Ok x) : x.lo.toNat = x.rsp0.toNat - x.S := by
  have := hx.stack.1
  simp only [Ctx.lo, Ctx.rsp0] at *
  bv_omega

/-- **The frame's place**: `32`-aligned, `1456` to `1480` bytes below the entry's RSP, with the
callee's stack and more below it in the claim's stack. -/
theorem Ok.fr_toNat {x : Ctx} (hx : Ok x) :
    x.fr.toNat % 32 = 0 ∧ x.fr.toNat + 1456 ≤ x.rsp0.toNat ∧ x.rsp0.toNat ≤ x.fr.toNat + 1480 ∧
      x.lo.toNat + x.S' + 8 ≤ x.fr.toNat - 8 := by
  have hs := hx.stack
  have hb := hx.big
  have ha := hx.align
  have hlo := hx.lo_toNat
  unfold StackOk at hs
  simp only [Ctx.rsp0] at *
  have h48 : (rspOf x.m0 - 48#64).toNat = (rspOf x.m0).toNat - 48 := by bv_omega
  have hm := toNat_and_m32 (rspOf x.m0 - 48#64)
  rw [h48] at hm
  have hf : x.fr.toNat = (rspOf x.m0).toNat - 48 - ((rspOf x.m0).toNat - 48) % 32 - 1408 := by
    simp only [Ctx.fr, Ctx.rsp0]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hm]; simp; omega), hm]
    simp
  omega

/-- A byte of the claim's stack is off the runtime. -/
theorem Ok.stackOff {x : Ctx} (hx : Ok x) {p : BitVec 64} (hp : scratchRet x.m0 x.S p) :
    ¬ x.σ0.own p ∧ ¬ Unm x.m0 p ∧ OffRt x.σ0 x.T x.tbs x.off x.lines p := by
  have hst := hx.stack
  unfold StackOk at hst
  refine ⟨(hx.offStack p hp).1, fun hu ↦ ?_, hx.offStack p hp⟩
  have hlt : (p - (rspOf x.m0 - BitVec.ofNat 64 x.S)).toNat < x.S + 8 := hp
  have e : p = rspOf x.m0 - BitVec.ofNat 64 x.S +
      BitVec.ofNat 64 (p - (rspOf x.m0 - BitVec.ofNat 64 x.S)).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have := hst.2.2 _ hlt
  rw [← e] at this
  unfold Unm at hu
  rw [Option.isNone_iff_eq_none.mp hu] at this
  cases this

/-- **Byte `i` of the frame's region**: on the claim's stack, above the outer stack. -/
theorem Ok.frameByte {x : Ctx} (hx : Ok x) {i : Nat} (hi : i < 1416) :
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

/-- The frame's region does not wrap. -/
theorem Ok.frameNoWrap {x : Ctx} (hx : Ok x) : NoWrap (x.fr - 8#64) 1416 := by
  obtain ⟨h1, h2, h3, h4⟩ := hx.fr_toNat
  have hst := hx.stack
  unfold StackOk at hst
  unfold NoWrap
  simp only [Ctx.rsp0] at *
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The frame's region is apart from the pushes' and the return address. -/
theorem Ok.frameApartPush {x : Ctx} (hx : Ok x) : Apart (x.fr - 8#64) 1416 (x.rsp0 - 48#64) 56 := by
  obtain ⟨h1, h2, h3, h4⟩ := hx.fr_toNat
  have hst := hx.stack
  have hb := hx.big
  have hlo := hx.lo_toNat
  unfold StackOk at hst
  unfold Apart
  simp only [Ctx.rsp0] at *
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [Kraken.Labels] in
/-- **The slots' `Vec`'s bytes** are bytes of the environment's words. -/
theorem slByte {x : Ctx} {j : Nat} (hj : j < 24) :
    ∃ q ∈ x.ws, ∃ i < 8, x.sl + BitVec.ofNat 64 j = q.1 + BitVec.ofNat 64 i := by
  have key : ∀ o, o ≤ j → j < o + 8 → ∀ q ∈ x.ws, q.1 = x.sl + BitVec.ofNat 64 o →
      ∃ q ∈ x.ws, ∃ i < 8, x.sl + BitVec.ofNat 64 j = q.1 + BitVec.ofNat 64 i :=
    fun o h1 h2 q hq he ↦ ⟨q, hq, j - o, by omega, by
      rw [he, BitVec.add_assoc, ← BitVec.ofNat_add, show o + (j - o) = j by omega]⟩
  have m : ∀ q, q ∈ fromCommittedWords x.data x.c x.np x.dp x.sl x.cm x.len x.n x.depth x.ext
      x.written x.cap x.arr → q ∈ x.ws := fun q h ↦ h
  by_cases h0 : j < 8
  · exact key 0 (by omega) (by omega) _ (m (x.sl, x.cap.toNat)
      (by simp [fromCommittedWords, slotsWords])) (BitVec.add_zero _).symm
  by_cases h1 : j < 16
  · exact key 8 (by omega) (by omega) _ (m (x.sl + 8#64, x.arr.toNat)
      (by simp [fromCommittedWords, slotsWords])) rfl
  · exact key 16 (by omega) (by omega) _ (m (x.sl + 16#64, x.written)
      (by simp [fromCommittedWords, slotsWords])) rfl

omit [Kraken.Labels] in
/-- **The closure's bytes** are bytes of the environment's words. -/
theorem closureByte {x : Ctx} {j : Nat} (hj : j < 40) :
    ∃ q ∈ x.ws, ∃ i < 8, x.c + BitVec.ofNat 64 j = q.1 + BitVec.ofNat 64 i := by
  have key : ∀ o, o ≤ j → j < o + 8 → ∀ q ∈ x.ws, q.1 = x.c + BitVec.ofNat 64 o →
      ∃ q ∈ x.ws, ∃ i < 8, x.c + BitVec.ofNat 64 j = q.1 + BitVec.ofNat 64 i :=
    fun o h1 h2 q hq he ↦ ⟨q, hq, j - o, by omega, by
      rw [he, BitVec.add_assoc, ← BitVec.ofNat_add, show o + (j - o) = j by omega]⟩
  have m : ∀ q, q ∈ fromCommittedWords x.data x.c x.np x.dp x.sl x.cm x.len x.n x.depth x.ext
      x.written x.cap x.arr → q ∈ x.ws := fun q h ↦ h
  by_cases h0 : j < 8
  · exact key 0 (by omega) (by omega) _ (m (x.c, x.cm.toNat) (by simp [fromCommittedWords]))
      (BitVec.add_zero _).symm
  by_cases h1 : j < 16
  · exact key 8 (by omega) (by omega) _ (m (x.c + 8#64, x.len)
      (by simp [fromCommittedWords])) rfl
  by_cases h2 : j < 24
  · exact key 16 (by omega) (by omega) _ (m (x.c + 16#64, x.np.toNat)
      (by simp [fromCommittedWords])) rfl
  by_cases h3 : j < 32
  · exact key 24 (by omega) (by omega) _ (m (x.c + 24#64, x.dp.toNat)
      (by simp [fromCommittedWords])) rfl
  · exact key 32 (by omega) (by omega) _ (m (x.c + 32#64, x.sl.toNat)
      (by simp [fromCommittedWords])) rfl

/-- A byte of a word of the environment: data memory at the entry, off the claim's stack and the
runtime, no outer byte. -/
theorem Ok.wordByte {x : Ctx} (hx : Ok x) {q : BitVec 64 × Nat} (hq : q ∈ x.ws) {i : Nat}
    (hi : i < 8) :
    (x.m0.dmem.get? (q.1 + BitVec.ofNat 64 i)).isSome ∧
      ¬ scratchRet x.m0 x.S (q.1 + BitVec.ofNat 64 i) ∧
      OffRt x.σ0 x.T x.tbs x.off x.lines (q.1 + BitVec.ofNat 64 i) ∧
      ¬ x.Out (q.1 + BitVec.ofNat 64 i) := by
  refine ⟨(hx.words q hq).1 i hi, hx.wordsOff q hq i hi, hx.offWords q hq i hi, ?_⟩
  rintro (h | h)
  · exact hx.wordsOff q hq i hi (by
      have hfr := hx.fr_toNat
      have hlo := hx.lo_toNat
      have hst := hx.stack
      unfold StackOk at hst
      have : (x.fr - 8#64 - x.lo).toNat = x.fr.toNat - 8 - x.lo.toNat := by
        simp only [Ctx.lo, Ctx.rsp0] at *; bv_omega
      simp only [scratchRet, InRange, Ctx.rsp0, Ctx.lo] at *
      omega)
  · exact (hx.offWords q hq i hi).1 h

omit [Kraken.Labels] in
/-- The frame word `4096·t + 24` the code makes with a shift and an `or`. -/
theorem shl12_or24 (a : BitVec 64) : a <<< 12 ||| 24#64 = BitVec.ofNat 64 (4096 * a.toNat + 24) := by
  have h : a <<< 12 ||| 24#64 = a <<< 12 + 24#64 := by
    rw [BitVec.add_eq_or_of_and_eq_zero]
    ext i hi
    by_cases h : i < 12
    · simp [h]
    · have h24 : (24#64)[i] = false := by
        rw [BitVec.getElem_eq_testBit_toNat]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (24#64).toNat < 2 ^ 12)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h24]
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-! ## The regions -/

omit [Kraken.Labels] in
/-- The regions from the head on. -/
theorem regions_rs9 {c : Cut2} (hc : c.rs = rs9) {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64}
    {n : Nat} (h : (c.regions g)[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = 56) ∨ (r = 1 ∧ b = g 5 ∧ n = 8) ∨ (r = 2 ∧ b = g 18 ∧ n = 8) ∨
      (r = 3 ∧ b = g 19 ∧ n = 8) ∨ (r = 4 ∧ b = g 20 ∧ n = 1416) ∨ (r = 5 ∧ b = g 21 ∧ n = 40) ∨
      (r = 6 ∧ b = g 22 ∧ n = 8) ∨ (r = 7 ∧ b = g 23 ∧ n = 8) ∨ (r = 8 ∧ b = g 24 ∧ n = 24) := by
  rw [Cut.regions_get, hc] at h
  match r, h with
  | 0, h => simp [rs9, rs6] at h; exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
  | 1, h => simp [rs9, rs6] at h; exact .inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)
  | 2, h => simp [rs9, rs6] at h; exact .inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩))
  | 3, h => simp [rs9, rs6] at h; exact .inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)))
  | 4, h => simp [rs9, rs6] at h
            exact .inr (.inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩))))
  | 5, h => simp [rs9, rs6] at h
            exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)))))
  | 6, h => simp [rs9, rs6] at h
            exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩))))))
  | 7, h => simp [rs9, rs6] at h
            exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)))))))
  | 8, h => simp [rs9, rs6] at h
            exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, h.1.symm, h.2.symm⟩)))))))
  | r + 9, h => simp [rs9, rs6] at h

omit [Kraken.Labels] in
/-- The regions from `c10` on, before the head's. -/
theorem regions_rs6 {c : Cut2} (hc : c.rs = rs6) {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64}
    {n : Nat} (h : (c.regions g)[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = 56) ∨ (r = 1 ∧ b = g 5 ∧ n = 8) ∨ (r = 2 ∧ b = g 18 ∧ n = 8) ∨
      (r = 3 ∧ b = g 19 ∧ n = 8) ∨ (r = 4 ∧ b = g 20 ∧ n = 1416) ∨ (r = 5 ∧ b = g 21 ∧ n = 40) := by
  rw [Cut.regions_get, hc] at h
  match r, h with
  | 0, h => simp [rs6] at h; exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
  | 1, h => simp [rs6] at h; exact .inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)
  | 2, h => simp [rs6] at h; exact .inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩))
  | 3, h => simp [rs6] at h; exact .inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)))
  | 4, h => simp [rs6] at h; exact .inr (.inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩))))
  | 5, h => simp [rs6] at h; exact .inr (.inr (.inr (.inr (.inr ⟨rfl, h.1.symm, h.2.symm⟩))))
  | r + 6, h => simp [rs6] at h

end

/-- The runtime survives a write off it (`Tramp.RtNow.frame`). -/
theorem Ctx.RtNow.frame [Kraken.Labels] {x : Ctx} {bs : List (BitVec 64 × Nat)} {d d' : DataMem}
    (h : x.RtNow bs d) (hk : Kept d d') {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ p, W p → ¬ x.σ0.own p ∧ ¬ Unm x.m0 p ∧ OffRt x.σ0 x.T x.tbs x.off x.lines p) :
    x.RtNow bs d' :=
  Tramp.RtNow.frame h hk hs hW

/-! ## The ghosts -/

/-- The ghosts every cut from `c10` on knows: the frame's region (`20`) and the closure (`21`). -/
def FrameG (x : Ctx) (g : Nat → BitVec 64) : Prop := g 20 = x.fr - 8#64 ∧ g 21 = x.c

/-- The ghosts from the head on: the closure's address (`26`) and its pointers, the claim's end. -/
def BaseG (x : Ctx) (g : Nat → BitVec 64) : Prop :=
  FrameG x g ∧ g 26 = x.c ∧ g 22 = x.np ∧ g 23 = x.dp ∧ g 24 = x.sl ∧
    g 28 = BitVec.ofNat 64 x.stop

/-- The task (`25`) and its frame word `4096·t + 24` (`29`). -/
def TaskG (x : Ctx) (g : Nat → BitVec 64) : Prop :=
  x.start ≤ (g 25).toNat ∧ (g 25).toNat < x.stop ∧
    g 29 = BitVec.ofNat 64 (4096 * (g 25).toNat + 24)

/-! ## The extent -/

/-- The model's extent: `from_committed`'s values (`extVal` of the blocks rerun from the committed
column at the entry). -/
def fcVal (x : Ctx) (j : Nat) : UInt64 :=
  ProverAsm.Model.KeccakGkr.Witness.extVal x.written (fun g ↦
    ProverAsm.Model.KeccakGkr.Witness.committedInputs x.n g (decodeCommitted x.cm (25 * x.n) x.m0.dmem)) j

/-- **The extent's finished blocks**: every word of tasks `[a, b)`, in each of the `25` rounds, is
the model's. -/
def ExtDone (x : Ctx) (a b : Nat) (d : DataMem) : Prop :=
  ∀ t, a ≤ t → t < b → ∀ r < 25, ∀ k < 12800,
    WordAt d (x.ext + BitVec.ofNat 64 (8 * ((r * x.written + t) * 12800 + k))) 8
      (fcVal x ((r * x.written + t) * 12800 + k)).toNat

/-- A byte of an extent word of block `t < written` is the extent's. -/
theorem extWord_in {x : Ctx} {t r k j : Nat} (ht : t < x.written) (hr : r < 25) (hk : k < 12800)
    (hj : j < 8) :
    InRange x.ext (8 * (25 * (12800 * x.written)))
      (x.ext + BitVec.ofNat 64 (8 * ((r * x.written + t) * 12800 + k)) + BitVec.ofNat 64 j) := by
  have hle : 8 * ((r * x.written + t) * 12800 + k) + j < 8 * (25 * (12800 * x.written)) := by
    have h1 : r * x.written + t + 1 ≤ 25 * x.written := by
      have := Nat.mul_le_mul_right x.written (show r + 1 ≤ 25 by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    have h2 := Nat.mul_le_mul_right 12800 h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    rw [Nat.mul_comm 12800 x.written, ← Nat.mul_assoc]
    omega
  unfold InRange
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel,
    BitVec.toNat_ofNat]
  omega

/-- **The finished blocks stay** under a change of memory off the extent. -/
theorem ExtDone.frame {x : Ctx} {a b : Nat} (hb : b ≤ x.written) {d d' : DataMem} (h : ExtDone x a b d)
    {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ p, W p → ¬ InRange x.ext (8 * (25 * (12800 * x.written))) p) : ExtDone x a b d' :=
  fun t h1 h2 r hr k hk ↦ WordAt.of_sameOutside (h t h1 h2 r hr k hk) hs fun j hj _ hw ↦
    hW _ hw (extWord_in (by omega) hr hk hj)

end

end ProverAsm.Witness.X64.Tramp.Fc
