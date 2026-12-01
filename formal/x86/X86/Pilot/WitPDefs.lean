module

public import X86.Pilot.WitPModel
public import X86.Pilot.Prove2Cuts
public import X86.Pilot.PermuteAvx2Walks
public import X86.Pilot.EqTabModel
public import X86.Pilot.Amb

/-!
# `Witness::prove` (`Prove`): the arguments in memory, the contract

The entry (System V, after LLVM's argument promotion: `output` is passed as `output.instance`'s pointer and length,
`lanes` being unread): the result (`Openings`, 48 bytes) in RDI, `&self` (`Witness`, 56 bytes) in RSI, `ps`
(`ProverState`, 280 bytes) in RDX, `committed` (`&[F64]`) in RCX and R8, `output.instance`'s pointer in R9 and its
length in the stack word above the return address. The witness: `blocks` (a `Vec<Vec<u64>>`) at 0, the `Shape` at 24
(`n_log`, `depth`, `segments`), `written` at 48.

The frame: the six pushes below the return address (`PB m`, RBP at its offset 40 the frame pointer), RSP aligned down
to 32, then 87904 bytes (a stack probe of 21 pages, `sub $1856`): RSP in the body is `B m`, at most 87976 bytes below
the entry RSP.

The witness's blocks (the layers' input) are a `Callees` object, read from memory by a `Rep` (`wtOf`, over the
bytes `wtFoot`), as are the claim and the tables at the cuts.
-/

namespace X86.Pilot.WitPDefs

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.WitPModel
open X86.Pilot.StackOpenDefs (at' esAt wsAt psOf PSOk PsBytes)
open X86.Pilot.StackOpenModel (PS Runs Mv)
open X86.Pilot.Prove2Model (Openings)
open X86.Pilot.StackOpenHead (MkBytes)
open X86.Pilot.KeccakF (rcL tbl)
open X86.Pilot.PermuteAvx2 (m0L m1L)

@[expose] public section

/-! ## The representation of the objects -/

/-- **Where `prove`'s objects sit**: the witness's blocks as the layers read them (`wtOf` at `&self`, over the bytes
`wtFoot`); a claim (304 bytes: `point` at 0, `weights` at 24, `mu` at 48) at an address; the tables by their six
header words. The claim and the tables also take the entry (their blocks being the call's). -/
structure Rep (C : Callees) where
  wtOf : DataMem → BitVec 64 → C.Wt
  wtFoot : DataMem → BitVec 64 → BitVec 64 → Prop
  clAt : MachineData → DataMem → BitVec 64 → C.Cl → Prop
  tbAt : MachineData → DataMem → List (BitVec 64) → C.Tb → Prop

/-! ## The entry -/

def outP (m : MachineData) : BitVec 64 := reg m .rdi
def selfP (m : MachineData) : BitVec 64 := reg m .rsi
def psP (m : MachineData) : BitVec 64 := reg m .rdx
def cmP (m : MachineData) : BitVec 64 := reg m .rcx
def cmN (m : MachineData) : Nat := (reg m .r8).toNat
def instP (m : MachineData) : BitVec 64 := reg m .r9
/-- `output.instance.len()`: the stack argument above the return address. -/
def instN (m : MachineData) : Nat := (word m.dmem (at' (rspOf m) 8)).toNat

/-- The witness's shape. -/
def shapeOf (m : MachineData) : Shape :=
  ⟨(word m.dmem (at' (selfP m) 24)).toNat, (word m.dmem (at' (selfP m) 32)).toNat,
    (word m.dmem (at' (selfP m) 40)).toNat⟩
/-- `committed`'s words. -/
def cmOf (m : MachineData) : List (BitVec 64) := wsAt m.dmem (cmP m) (cmN m)
/-- `output.instance`. -/
def instOf (m : MachineData) : List V := esAt m.dmem (instP m) (instN m)

/-- **The program the call runs**: `proveM` on the entry's values. -/
def whole (C : Callees) (R : Rep C) (m : MachineData) : Mv Openings :=
  proveM C (R.wtOf m.dmem (selfP m)) (shapeOf m) (cmOf m) (instOf m)

/-! ## The frame -/

/-- The pushes: RBX at 0 up to RBP at 40, the return address at 48. -/
def PB (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48
/-- RSP in the body: `PB` aligned down to 32, less 87904. -/
def B (m : MachineData) : BitVec 64 := (PB m &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 87904

/-- The frame's bound below the entry RSP: the pushes, the alignment's 24 bytes at most, 87904. -/
def FR : Nat := 87976

/-- The caller's words, from `PB`. -/
def svWs (m : MachineData) : List (Nat × BitVec 64) :=
  [(0, reg m .rbx), (8, reg m .r12), (16, reg m .r13), (24, reg m .r14), (32, reg m .r15), (40, reg m .rbp),
    (48, word m.dmem (rspOf m))]

section
variable [XHostV] [AllocModel]

/-- The stack the body and its callees use: the frame, `K` bytes below it, and the window an allocator call may
write, up to the return address. -/
def Stack (K : Nat) (m : MachineData) : BitVec 64 × Nat := (W (FR + K) m, stack + FR + K + 8)

/-- Read-only: data memory at the entry, not wrapping, apart from the stack, the registry, the result and the prover
state. -/
def RO (K : Nat) (m : MachineData) (a : BitVec 64) (n : Nat) : Prop :=
  Mapped m.dmem a n ∧ NoWrap a n ∧ Apart a n (Stack K m).1 (Stack K m).2 ∧ Apart a n base size ∧
    Apart a n (outP m) 48 ∧ Apart a n (psP m) 280

/-- The blocks of the prover state's vectors at the entry, which pushes may reallocate. -/
def PsBlocks (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (ptrAt m.dmem (at' (psP m) 232)) (16 * capAt m.dmem (at' (psP m) 232)) q ∨
    InRange (ptrAt m.dmem (at' (psP m) 256)) (24 * capAt m.dmem (at' (psP m) 256)) q

/-- **The precondition**, for `K` bytes of stack below the frame for the callees: the stack, aligned as at a call;
the image loaded; the shape one `Shape::new` builds; the run of the model ends (no panic, every grind finds its
nonce); the result's 48 bytes and the prover state's 280 data memory, apart from each other, the stack and the
registry, the prover state's vectors well formed, nothing held (its tag word zero), at most four scalars pending, and
the bytes it reads off the stack and the registry; the witness's 56 bytes (apart from the stack argument), the stack
argument (not wrapping), `committed`, `output.instance` and `keccak_f`'s round constants (outside the prover state's
blocks) read-only; every byte the witness's blocks are read through data memory, off the stack, the registry, the
result and the prover state; the stack and the prover state outside its blocks; the hints outside the state's first
256 bytes and the stream's block, the hints' block apart from the stream's; the first push's growth fits; no registry
entry at a byte that is not data memory; a nonce passing the grind below `2 ^ 64 - 1`; `first_nonce`'s mask tables
read-only, aligned, apart from the round constants and each other; `eq_table`'s three reduction tables and
`field::mul`'s read-only, aligned, holding `G_SPILL`, outside the prover state's blocks; `output.instance` and
`committed` outside those blocks; the stack argument outside them; the run's stream shorter than `2 ^ 56`; the
single-thread ambient state over the stack (`Amb`: the grind, `eq_table` and the pool's callers reach `dispatch`). -/
structure Pre (C : Callees) (R : Rep C) (K : Nat) (m : MachineData) : Prop where
  stk : Stk (FR + K) m
  al : (rspOf m).toNat % 16 = 8
  img : X86.Code.ImageLoaded m
  sh : (shapeOf m).Ok
  run : ∃ o s', Runs (whole C R m) (psOf m.dmem (psP m)) o s'
  oM : Mapped m.dmem (outP m) 48
  oN : NoWrap (outP m) 48
  oS : Apart (outP m) 48 (Stack K m).1 (Stack K m).2
  oG : Apart (outP m) 48 base size
  oP : Apart (outP m) 48 (psP m) 280
  psM : Mapped m.dmem (psP m) 280
  psN : NoWrap (psP m) 280
  psS : Apart (psP m) 280 (Stack K m).1 (Stack K m).2
  psG : Apart (psP m) 280 base size
  psOk : PSOk m.dmem (psP m)
  ground : word m.dmem (psP m) = 0
  n4 : (ProverTr.tOf m.dmem (psP m)).n ≤ 4
  psR : ∀ q, PsBytes m.dmem (psP m) q →
    (m.dmem.get? q).isSome ∧ ¬InRange (Stack K m).1 (Stack K m).2 q ∧ ¬InRange base size q
  self : RO K m (selfP m) 56
  arg : RO K m (at' (rspOf m) 8) 8
  sa : Apart (selfP m) 56 (at' (rspOf m) 8) 8
  argN : (rspOf m).toNat + 16 ≤ 2 ^ 64
  cm : RO K m (cmP m) (8 * cmN m)
  inst : RO K m (instP m) (16 * instN m)
  rc : RO K m (KeccakF.tbl KeccakF.rcL) 192
  rcB : ∀ q, InRange (KeccakF.tbl KeccakF.rcL) 192 q → ¬PsBlocks m q
  foot : ∀ q, R.wtFoot m.dmem (selfP m) q →
    (m.dmem.get? q).isSome ∧ ¬InRange (Stack K m).1 (Stack K m).2 q ∧ ¬InRange base size q ∧
      ¬InRange (outP m) 48 q ∧ ¬InRange (psP m) 280 q ∧ ¬PsBlocks m q
  stkB : ∀ q, InRange (Stack K m).1 (Stack K m).2 q → ¬PsBlocks m q
  psB : ∀ q, InRange (psP m) 280 q → ¬PsBlocks m q
  mkA : ∀ q, MkBytes m.dmem (psP m) q → ¬InRange (psP m) 256 q ∧
    ¬InRange (ptrAt m.dmem (at' (psP m) 232)) (capAt m.dmem (at' (psP m) 232) * 16) q
  sbH : capAt m.dmem (at' (psP m) 232) ≠ 0 → capAt m.dmem (at' (psP m) 256) ≠ 0 →
    Apart (ptrAt m.dmem (at' (psP m) 232)) (capAt m.dmem (at' (psP m) 232) * 16) (ptrAt m.dmem (at' (psP m) 256))
      (capAt m.dmem (at' (psP m) 256) * 24)
  fit : lenAt m.dmem (at' (psP m) 232) = capAt m.dmem (at' (psP m) 232) →
    ncap 16 (capAt m.dmem (at' (psP m) 232)) * 16 ≤ 2 ^ 63 - 8
  reg0 : ∀ q, m.dmem.get? q = none → live m.dmem q = none
  ex : ∃ n, n + 1 < 2 ^ 64 ∧
    GrindN.passes (psOf m.dmem (psP m)).t (Prove2Model.grindBits ((shapeOf m).segLog + laneBits)) n
  m0 : RO K m (tbl m0L) 32
  m1 : RO K m (tbl m1L) 32
  m0Al : (tbl m0L).toNat % 2 ^ 5 = 0
  m1Al : (tbl m1L).toNat % 2 ^ 5 = 0
  rcM0 : Apart (tbl rcL) 192 (tbl m0L) 32
  rcM1 : Apart (tbl rcL) 192 (tbl m1L) 32
  m0M1 : Apart (tbl m0L) 32 (tbl m1L) 32
  tb : ∀ t ∈ [EqTab.T1, EqTab.T2, EqTab.T3, FieldMul.tableAddr], RO K m t 16 ∧ t.toNat % 16 = 0 ∧
    word m.dmem t = BitVec.ofNat 64 VecLanes.G0 ∧ word m.dmem (t + BitVec.ofNat 64 8) = BitVec.ofNat 64 VecLanes.G1 ∧
    ∀ q, InRange t 16 q → ¬PsBlocks m q
  roB : ∀ q, (InRange (instP m) (16 * instN m) q ∨ InRange (cmP m) (8 * cmN m) q) → ¬PsBlocks m q
  argB : ∀ q, InRange (at' (rspOf m) 8) 8 q → ¬PsBlocks m q
  slen : ∀ o s', Runs (whole C R m) (psOf m.dmem (psP m)) o s' → s'.stream.length < 2 ^ 56
  amb : Amb (stack + (FR + K)) m

/-- What the call may write: the result, the prover state and its vectors' old blocks, the stack, the registry,
bytes not data memory at the entry. -/
def Wr (K : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (outP m) 48 q ∨ InRange (psP m) 280 q ∨ InRange (Stack K m).1 (Stack K m).2 q ∨ InRange base size q ∨
    m.dmem.get? q = none ∨ PsBlocks m q

/-- **The postcondition**: the transcript after the call is the model's run from the one before, with the
`Openings` at the result; the prover state's vectors well formed; every byte outside `Wr` as it was; the registry's
entries at the entry's data bytes outside the prover state's blocks kept; the callee-saved registers, DF and the
data bytes outside those blocks kept. -/
def Post (C : Callees) (R : Rep C) (K : Nat) (m m' : MachineData) : Prop :=
  (∃ o, Runs (whole C R m) (psOf m.dmem (psP m)) o (psOf m'.dmem (psP m)) ∧
      Prove2Cuts.OpeningsAt m'.dmem (outP m) o) ∧
    PSOk m'.dmem (psP m) ∧ SameOutside m.dmem m'.dmem (Wr K m) ∧
    (∀ q, (m.dmem.get? q).isSome → ¬PsBlocks m q → live m'.dmem q = live m.dmem q) ∧ SavedOut m m' (PsBlocks m)

end

end

end X86.Pilot.WitPDefs
