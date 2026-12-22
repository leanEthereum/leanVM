module

public import ProverAsm.Witness.X64.Tramp.Run.Cuts
public import ProverAsm.Witness.X64.Tramp.Run.Kit
public import ProverAsm.Witness.X64.Tramp.Interfaces
public import ProverAsm.Witness.X64.Tramp.Glue
public import ProverAsm.Runtime.FirstDispatch
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Runtime.LibcWitness.Heap
public import ProverAsm.Witness.X64.Tramp.RtTrack

/-!
# `run`'s trampoline: what each cut carries

A claim of `run`'s trampoline (`Ctx`): the machine at its entry `m0`, the runtime at `σ0` with the
workers' scratches holding `lines`, the claim's tasks `[start, stop)`, the environment's words
(`runWords`, no extent) and the model's shape. `Ok` is what the trampoline's precondition and the
job's invariant give at the entry.

The cut proof's parameters (`ProverAsm.Witness.X64.Tramp.Run.Cuts`):

- the outer memory `Out`: the claim's stack below the frame region, and the memory the runtime
  owned at the entry;
- the heap part `Cols lo hi`: the column's blocks of tasks `[lo, hi)`, which the claim writes;
- the facts: the ghosts' meanings (`BaseG`, `TaskG`), the runtime now (`RtNow`), the column's
  finished blocks (`ColDone`).
-/

namespace ProverAsm.Witness.X64.Tramp.Run

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Lanes (Table lanesTables TablesIn InTables)

@[expose] public section

/-- **A claim of `run`'s trampoline.** -/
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
  /-- The environment's word, the closure, and the closure's words. -/
  data : BitVec 64
  c : BitVec 64
  w : BitVec 64
  dp : BitVec 64
  sl : BitVec 64
  cp : BitVec 64
  pd : BitVec 64
  inp : BitVec 64
  col : BitVec 64
  pad : BitVec 64
  written : Nat
  depth : Nat
  nInputs : Nat
  n : Nat
  slots : Nat
  padLen : Nat
  /-- The job's tasks: the column's blocks. -/
  nBlocks : Nat
  /-- The model's shape. -/
  shape : ProverAsm.Model.KeccakGkr.Witness.Shape

namespace Ctx

variable (x : Ctx)

/-- RSP at the entry. -/
def rsp0 : BitVec 64 := rspOf x.m0

/-- The frame: RSP after the prologue, the pushes' end aligned down to `32`, less `1312`. -/
def fr : BitVec 64 := ((x.rsp0 - 48#64) &&& 18446744073709551584#64) - 1312#64

/-- The claim's stack's lowest byte. -/
def lo : BitVec 64 := x.rsp0 - BitVec.ofNat 64 x.S

/-- The column's blocks of tasks `[a, b)`. -/
def Cols (a b : Nat) (p : BitVec 64) : Prop :=
  ∃ t, a ≤ t ∧ t < b ∧ ColBlock x.col x.n x.slots t p

/-- **The outer memory**: the claim's stack below the frame's region (a callee's stack), the
memory the runtime owned at the entry, and the column's blocks of the claim's tasks (which the
`lanes` closure writes). -/
def Out (p : BitVec 64) : Prop :=
  InRange x.lo (x.fr - 8#64 - x.lo).toNat p ∨ x.σ0.own p ∨ x.Cols x.start x.stop p

/-- The environment's words (`runWords`, no extent). -/
def ws : List (BitVec 64 × Nat) :=
  runWords x.data x.c x.w x.dp x.sl x.cp x.pd x.written x.depth x.nInputs x.n x.slots x.inp x.col
    x.pad x.padLen none

end Ctx

/-- The constants the trampoline reads (`runTables`), `lanes` reads (`lanesTables`), and `linear`
reads with the round constants (`linearTables`, `rcLabel`), with their alignments. -/
def rdTables : List Table :=
  runTables ++ lanesTables ++
    (ProverAsm.Statement.Keccak.linearTables ++
      [(ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes)]).map
      fun t ↦ (t.1, t.2, ProverAsm.Statement.Keccak.tableAlign t.1)

section
variable [Kraken.Labels]

/-- **What the entry gives**: the trampoline's precondition and the job's invariant, as the cut
proof uses them. -/
structure Ok (x : Ctx) : Prop where
  rdi : reg x.m0 .rdi = x.data
  rsi : (reg x.m0 .rsi).toNat = x.start
  rdx : (reg x.m0 .rdx).toNat = x.stop
  claim : x.start < x.stop
  stack : StackOk x.m0 x.S
  align : x.rsp0.toNat % 16 = 8
  big : x.S' + 1400 ≤ x.S
  words : ∀ q ∈ x.ws, WordAt x.m0.dmem q.1 8 q.2
  noWrap : ∀ q ∈ x.ws, NoWrap q.1 8
  /-- The environment's words are apart from the claim's stack. -/
  wordsOff : ∀ q ∈ x.ws, ∀ i < 8, ¬ scratchRet x.m0 x.S (q.1 + BitVec.ofNat 64 i)
  /-- The closure's 56 bytes do not wrap. -/
  closure : NoWrap x.c 56
  rtAt : RtAt x.rt x.σ0 x.m0.dmem
  tls : TlsScratch x.σ0 x.T x.tbs x.off x.lines x.m0.dmem
  offWords : ∀ q ∈ x.ws, ∀ i < 8, OffRt x.σ0 x.T x.tbs x.off x.lines (q.1 + BitVec.ofNat 64 i)
  offStack : ∀ p, scratchRet x.m0 x.S p → OffRt x.σ0 x.T x.tbs x.off x.lines p
  df : x.m0.df = false
  /-- The column: `slots` rows of `nBlocks` blocks of `512` words, not wrapping, apart from the
  environment's words. -/
  hn : x.n = 512 * x.nBlocks
  stopLe : x.stop ≤ x.nBlocks
  colNoWrap : NoWrap x.col (8 * (x.slots * x.n))
  wordsCol : ∀ q ∈ x.ws, ∀ i < 8, ¬ InRange x.col (8 * (x.slots * x.n)) (q.1 + BitVec.ofNat 64 i)
  /-- The column is off the claim's stack and the runtime. -/
  colOff : ∀ p, InRange x.col (8 * (x.slots * x.n)) p →
    ¬ scratchRet x.m0 x.S p ∧ OffRt x.σ0 x.T x.tbs x.off x.lines p
  colMapped : Mapped x.m0.dmem x.col (8 * (x.slots * x.n))
  /-- The padding lanes (`PadOk`): `512` words per slot, not wrapping, apart from the column, off
  the claim's stack and the runtime, holding the model's padding block. -/
  padLen_eq : x.padLen = 512 * x.slots
  slotsPos : 0 < x.slots
  padNoWrap : NoWrap x.pad (8 * x.padLen)
  padMapped : Mapped x.m0.dmem x.pad (8 * x.padLen)
  colPad : Apart x.col (8 * (x.slots * x.n)) x.pad (8 * x.padLen)
  padOff : ∀ p, InRange x.pad (8 * x.padLen) p →
    ¬ scratchRet x.m0 x.S p ∧ OffRt x.σ0 x.T x.tbs x.off x.lines p
  padVal : ∀ s < x.slots, ∀ i < 512,
    WordAt x.m0.dmem (x.pad + BitVec.ofNat 64 (8 * (512 * s + i))) 8
      ((ProverAsm.Model.KeccakGkr.Witness.blockLanesInto x.shape.depth #[] none
        ⟨fun _ ↦ 0, fun _ ↦ 0⟩).col (s * 512 + i)).toNat
  /-- The inputs: `25` words per instance, not wrapping, data memory, off the claim's stack and the
  runtime, apart from the column. -/
  inpNoWrap : NoWrap x.inp (200 * x.nInputs)
  inpMapped : Mapped x.m0.dmem x.inp (200 * x.nInputs)
  inpOff : ∀ p, InRange x.inp (200 * x.nInputs) p → ¬ scratchRet x.m0 x.S p ∧
    OffRt x.σ0 x.T x.tbs x.off x.lines p ∧ ¬ InRange x.col (8 * (x.slots * x.n)) p
  /-- The constants the trampoline and its callees read, at their labels, off the claim's stack, the
  runtime and the column. -/
  tables : TablesIn x.m0.dmem rdTables
  tabOff : ∀ p, InTables rdTables p → ¬ scratchRet x.m0 x.S p ∧
    OffRt x.σ0 x.T x.tbs x.off x.lines p ∧ ¬ InRange x.col (8 * (x.slots * x.n)) p
  /-- The callee's stack covers `linear`'s. -/
  linStack : ProverAsm.Statement.Keccak.linearStack ≤ x.S'
  pdNoWrap : NoWrap x.pd 16
  cpNoWrap : NoWrap x.cp 24
  /-- The model's shape. -/
  valid : x.shape.Valid
  slots_eq : x.slots = x.shape.slots
  depth_eq : x.depth = x.shape.depth
  n_eq : x.n = x.shape.n
  nBlocks_eq : x.nBlocks = x.shape.nBlocks
  written_eq : x.written = (x.nInputs + 511) / 512

end

/-! ## Addresses -/

/-- Two ranges whose bytes differ are apart. -/
theorem apart_of_ne {a b : BitVec 64} {n m : Nat} (hn : 0 < n) (hm : 0 < m)
    (h : ∀ i < n, ∀ j < m, a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) : Apart a n b m :=
  Classical.byContradiction fun hc ↦ by
    obtain ⟨p, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hm hc
    obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
    obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
    exact h i hi j hj hj'

theorem inRange_one {a p : BitVec 64} : InRange a 1 p ↔ p = a := by
  unfold InRange
  constructor
  · intro h
    have h0 : (p - a).toNat = 0 := by omega
    rw [BitVec.toNat_sub] at h0
    have := p.isLt; have := a.isLt
    apply BitVec.eq_of_toNat_eq
    omega
  · rintro rfl
    simp

theorem byteOf_eq (v : BitVec 64) (i : Nat) :
    Sym.byteOf v i = UInt8.ofNat (v.toNat / 256 ^ i) := by
  rw [Sym.byteOf, Nat.pow_mul]

theorem shl12_add (a : BitVec 64) : a <<< 12 + 63#64 = BitVec.ofNat 64 (4096 * a.toNat + 63) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem neg_shl12 (a : BitVec 64) : -(a <<< 12) = 0#64 - BitVec.ofNat 64 (4096 * a.toNat) := by
  rw [BitVec.zero_sub]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem mul_102400 (a : BitVec 64) : a * 102400#64 = BitVec.ofNat 64 (102400 * a.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- A word's bytes, as a cut's known word states them. -/
theorem wordAt_known {d : DataMem} {a v : BitVec 64} {o : Nat}
    (h : WordAt d (a + BitVec.ofNat 64 o) 8 v.toNat) :
    ∀ i < 8, d.get? (a + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf v i) := fun i hi ↦ by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, WordAt.byte h hi, byteOf_eq]

/-- Aligning down to `32`. -/
theorem toNat_and_m32 (a : BitVec 64) :
    (a &&& 18446744073709551584#64).toNat = a.toNat - a.toNat % 32 := by
  have lo : ∀ i < 5, (18446744073709551584#64).getLsbD i = false := by decide
  have hiB : ∀ i < 64, 5 ≤ i → (18446744073709551584#64).getLsbD i = true := by decide
  have e : a &&& 18446744073709551584#64 = (a >>> 5) <<< 5 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h : i < 5
    · simp [h, lo i h]
    · simp [h, show 5 + (i - 5) = i by omega, hiB i hi (by omega), hi]
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have := a.isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

section
variable [Kraken.Labels]

theorem Ok.lo_toNat {x : Ctx} (hx : Ok x) : x.lo.toNat = x.rsp0.toNat - x.S := by
  have := hx.stack.1
  simp only [Ctx.lo, Ctx.rsp0] at *
  bv_omega

/-- **The frame's place**: `32`-aligned, `1360` to `1384` bytes below the entry's RSP, with the
callee's stack and more below it in the claim's stack. -/
theorem Ok.fr_toNat {x : Ctx} (hx : Ok x) :
    x.fr.toNat % 32 = 0 ∧ x.fr.toNat + 1360 ≤ x.rsp0.toNat ∧ x.rsp0.toNat ≤ x.fr.toNat + 1384 ∧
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
  have hf : x.fr.toNat = (rspOf x.m0).toNat - 48 - ((rspOf x.m0).toNat - 48) % 32 - 1312 := by
    simp only [Ctx.fr, Ctx.rsp0]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hm]; simp; omega), hm]
    simp
  omega

end

/-! ## The ghosts -/

/-- The ghosts every cut from `c10` on knows: the frame's region (`20`) and the closure (`21`). -/
def FrameG (x : Ctx) (g : Nat → BitVec 64) : Prop := g 20 = x.fr - 8#64 ∧ g 21 = x.c

/-- The ghosts from the head on: the closure's address (`26`) and its pointers, the claim's end. -/
def BaseG (x : Ctx) (g : Nat → BitVec 64) : Prop :=
  FrameG x g ∧ g 26 = x.c ∧ g 22 = x.w ∧ g 23 = x.dp ∧ g 24 = x.sl ∧
    g 28 = BitVec.ofNat 64 x.stop

/-- The task (`25`) and its frame words (`29`, `30`, `31`). -/
def TaskG (x : Ctx) (g : Nat → BitVec 64) : Prop :=
  x.start ≤ (g 25).toNat ∧ (g 25).toNat < x.stop ∧
    g 29 = BitVec.ofNat 64 (4096 * (g 25).toNat + 63) ∧
    g 30 = 0#64 - BitVec.ofNat 64 (4096 * (g 25).toNat) ∧
    g 31 = BitVec.ofNat 64 (102400 * (g 25).toNat)

/-! ## The runtime -/

section
variable [Kraken.Labels]

/-- **The runtime now** of the claim (`Tramp.RtNow`): from the runtime at the entry, with the
claim's live blocks `bs`. -/
abbrev RtNow (x : Ctx) (bs : List (BitVec 64 × Nat)) (d : DataMem) : Prop :=
  Tramp.RtNow x.rt x.T x.tbs x.off x.lines x.σ0 x.m0 bs d

/-- **The runtime survives a write off it** (`Tramp.RtNow.frame`). -/
theorem RtNow.frame {x : Ctx} {bs : List (BitVec 64 × Nat)} {d d' : DataMem} (h : RtNow x bs d)
    (hk : Kept d d') {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ p, W p → ¬ x.σ0.own p ∧ ¬ Unm x.m0 p ∧ OffRt x.σ0 x.T x.tbs x.off x.lines p) :
    RtNow x bs d' :=
  Tramp.RtNow.frame h hk hs hW

/-- A byte between the claim's stack's bottom and its return address is on it. -/
theorem Ok.stackOf {x : Ctx} (hx : Ok x) {a : BitVec 64} (h1 : x.lo.toNat ≤ a.toNat)
    (h2 : a.toNat < x.rsp0.toNat + 8) : scratchRet x.m0 x.S a := by
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  simp only [scratchRet, InRange, Ctx.rsp0, Ctx.lo] at *
  rw [BitVec.toNat_sub]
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
theorem Ok.frameByte {x : Ctx} (hx : Ok x) {i : Nat} (hi : i < 1320) :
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
theorem Ok.frameNoWrap {x : Ctx} (hx : Ok x) : NoWrap (x.fr - 8#64) 1320 := by
  obtain ⟨h1, h2, h3, h4⟩ := hx.fr_toNat
  have hst := hx.stack
  unfold StackOk at hst
  unfold NoWrap
  simp only [Ctx.rsp0] at *
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The frame's region is apart from the pushes' and the return address. -/
theorem Ok.frameApartPush {x : Ctx} (hx : Ok x) : Apart (x.fr - 8#64) 1320 (x.rsp0 - 48#64) 56 := by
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
/-- **The closure's bytes** are bytes of the environment's words. -/
theorem closureByte {x : Ctx} {j : Nat} (hj : j < 56) :
    ∃ q ∈ x.ws, ∃ i < 8, x.c + BitVec.ofNat 64 j = q.1 + BitVec.ofNat 64 i := by
  have key : ∀ o, o ≤ j → j < o + 8 → ∀ q ∈ x.ws, q.1 = x.c + BitVec.ofNat 64 o →
      ∃ q ∈ x.ws, ∃ i < 8, x.c + BitVec.ofNat 64 j = q.1 + BitVec.ofNat 64 i :=
    fun o h1 h2 q hq he ↦ ⟨q, hq, j - o, by omega, by
      rw [he, BitVec.add_assoc, ← BitVec.ofNat_add, show o + (j - o) = j by omega]⟩
  have m : ∀ q, q ∈ runWords x.data x.c x.w x.dp x.sl x.cp x.pd x.written x.depth x.nInputs x.n
      x.slots x.inp x.col x.pad x.padLen none → q ∈ x.ws := fun q h ↦ h
  by_cases h0 : j < 8
  · exact key 0 (by omega) (by omega) _ (m (x.c, x.w.toNat) (by simp [runWords]))
      (BitVec.add_zero _).symm
  by_cases h1 : j < 16
  · exact key 8 (by omega) (by omega) _ (m (x.c + 8#64, x.inp.toNat)
      (by simp [runWords])) rfl
  by_cases h2 : j < 24
  · exact key 16 (by omega) (by omega) _ (m (x.c + 16#64, x.nInputs)
      (by simp [runWords])) rfl
  by_cases h3 : j < 32
  · exact key 24 (by omega) (by omega) _ (m (x.c + 24#64, x.dp.toNat)
      (by simp [runWords])) rfl
  by_cases h4 : j < 40
  · exact key 32 (by omega) (by omega) _ (m (x.c + 32#64, x.sl.toNat)
      (by simp [runWords])) rfl
  by_cases h5 : j < 48
  · exact key 40 (by omega) (by omega) _ (m (x.c + 40#64, x.cp.toNat)
      (by simp [runWords])) rfl
  · exact key 48 (by omega) (by omega) _ (m (x.c + 48#64, x.pd.toNat)
      (by simp [runWords])) rfl

/-- Block `t`'s words of the column are the column's. -/
theorem Ok.colBlock_in {x : Ctx} (hx : Ok x) {t : Nat} (ht : t < x.nBlocks) {p : BitVec 64}
    (h : ColBlock x.col x.n x.slots t p) : InRange x.col (8 * (x.slots * x.n)) p := by
  obtain ⟨s, hs, hp⟩ := h
  have hnw := hx.colNoWrap
  have hn := hx.hn
  unfold NoWrap at hnw
  have hle : 8 * (s * x.n + 512 * t) + 4096 ≤ 8 * (x.slots * x.n) := by
    have : (s + 1) * x.n ≤ x.slots * x.n := Nat.mul_le_mul_right _ hs
    rw [Nat.succ_mul] at this
    omega
  unfold InRange at hp ⊢
  have e : (x.col + BitVec.ofNat 64 (8 * (s * x.n + 512 * t))).toNat =
      x.col.toNat + 8 * (s * x.n + 512 * t) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_sub] at hp ⊢
  rw [e] at hp
  have := p.isLt
  omega

/-- A byte of a word of the environment: data memory at the entry, off the claim's stack and the
runtime, no outer byte. -/
theorem Ok.wordByte {x : Ctx} (hx : Ok x) {q : BitVec 64 × Nat} (hq : q ∈ x.ws) {i : Nat}
    (hi : i < 8) :
    (x.m0.dmem.get? (q.1 + BitVec.ofNat 64 i)).isSome ∧
      ¬ scratchRet x.m0 x.S (q.1 + BitVec.ofNat 64 i) ∧
      OffRt x.σ0 x.T x.tbs x.off x.lines (q.1 + BitVec.ofNat 64 i) ∧
      ¬ x.Out (q.1 + BitVec.ofNat 64 i) := by
  refine ⟨(hx.words q hq).1 i hi, hx.wordsOff q hq i hi, hx.offWords q hq i hi, ?_⟩
  rintro (h | h | ⟨t, -, ht, hp⟩)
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
  · exact hx.wordsCol q hq i hi (hx.colBlock_in (by have := hx.stopLe; omega) hp)

/-! ## The regions -/

omit [Kraken.Labels] in
/-- The regions from the head on. -/
theorem regions_rs9 {c : Cut2} (hc : c.rs = rs9) {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64}
    {n : Nat} (h : (c.regions g)[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = 56) ∨ (r = 1 ∧ b = g 5 ∧ n = 8) ∨ (r = 2 ∧ b = g 18 ∧ n = 8) ∨
      (r = 3 ∧ b = g 19 ∧ n = 8) ∨ (r = 4 ∧ b = g 20 ∧ n = 1320) ∨ (r = 5 ∧ b = g 21 ∧ n = 56) ∨
      (r = 6 ∧ b = g 22 ∧ n = 8) ∨ (r = 7 ∧ b = g 23 ∧ n = 8) ∨ (r = 8 ∧ b = g 24 ∧ n = 8) := by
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
      (r = 3 ∧ b = g 19 ∧ n = 8) ∨ (r = 4 ∧ b = g 20 ∧ n = 1320) ∨ (r = 5 ∧ b = g 21 ∧ n = 56) := by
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

/-! ## The column -/

/-- The model's column: `run`'s values (`runVal`) of the inputs at the entry. -/
def colVal (x : Ctx) (j : Nat) : UInt64 :=
  ProverAsm.Model.KeccakGkr.Witness.writeCommitted x.shape (decodeInputs x.inp x.nInputs x.m0.dmem)
    (fun _ ↦ 0) 0 (fun _ ↦ 0) j

/-- **The column's finished blocks**: every word of tasks `[a, b)` is the model's. -/
def ColDone (x : Ctx) (a b : Nat) (d : DataMem) : Prop :=
  ∀ t, a ≤ t → t < b → ∀ s < x.slots, ∀ i < 512,
    WordAt d (x.col + BitVec.ofNat 64 (8 * (s * x.n + 512 * t + i))) 8
      (colVal x (s * x.n + 512 * t + i)).toNat

/-- **A GOT slot as the loader's**: the word the runtime's `GotSlots` gives, as `GotAt`'s bytes. -/
theorem bytesAt_of_word {d : DataMem} {a v : BitVec 64} (h : WordAt d a 8 v.toNat) :
    BytesAt d a (Int.toBytes 8 v.toInt) := fun i hi ↦ by
  have hi' : i < 8 := by simpa only [Int.toBytes_length] using hi
  have hv := Sym.toBytes_setWidth v 8 i hi'
  simp only [BitVec.setWidth_eq] at hv
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hv
  rw [hv, WordAt.byte h hi', byteOf_eq]

/-- A word from its bytes, as a cut's known word states them. -/
theorem wordAt_of_known {d : DataMem} {a v : BitVec 64} {o : Nat}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf v i)) :
    WordAt d (a + BitVec.ofNat 64 o) 8 v.toNat :=
  wordAt_of_digits (by have := v.isLt; simpa using this) fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, h i hi, byteOf_eq]

/-- Byte `i` of a range is in it. -/
theorem inRange_add {a : BitVec 64} {n i : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

/-- **Bytes of a word that stayed**: two memories with the same word at `a`, both mapped there,
agree on its bytes. -/
theorem byte_of_word_eq {d d' : DataMem} {a : BitVec 64} (h : Mapped d a 8) (h' : Mapped d' a 8)
    (he : wordOf d' a 8 = wordOf d a 8) {i : Nat} (hi : i < 8) :
    d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) := by
  rw [WordAt.byte (v := wordOf d a 8) ⟨h', he⟩ hi, WordAt.byte (v := wordOf d a 8) ⟨h, rfl⟩ hi]

/-- A byte of a column word of block `t < nBlocks` is the column's. -/
theorem Ok.colWord_in [Kraken.Labels] {x : Ctx} (hx : Ok x) {t s i j : Nat} (ht : t < x.nBlocks)
    (hs : s < x.slots) (hi : i < 512) (hj : j < 8) :
    InRange x.col (8 * (x.slots * x.n))
      (x.col + BitVec.ofNat 64 (8 * (s * x.n + 512 * t + i)) + BitVec.ofNat 64 j) := by
  have hnw := hx.colNoWrap
  have hn := hx.hn
  unfold NoWrap at hnw
  have hle : 8 * (s * x.n + 512 * t + i) + j < 8 * (x.slots * x.n) := by
    have : (s + 1) * x.n ≤ x.slots * x.n := Nat.mul_le_mul_right _ hs
    rw [Nat.succ_mul] at this
    omega
  unfold InRange
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel,
    BitVec.toNat_ofNat]
  omega

/-- **The finished blocks stay** under a change of memory off the column. -/
theorem ColDone.frame [Kraken.Labels] {x : Ctx} (hx : Ok x) {a b : Nat} (hb : b ≤ x.nBlocks) {d d' : DataMem}
    (h : ColDone x a b d) {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ p, W p → ¬ InRange x.col (8 * (x.slots * x.n)) p) : ColDone x a b d' :=
  fun t h1 h2 s hs' i hi ↦ WordAt.of_sameOutside (h t h1 h2 s hs' i hi) hs fun j hj _ hw ↦
    hW _ hw (hx.colWord_in (by omega) hs' hi hj)

end

end ProverAsm.Witness.X64.Tramp.Run
