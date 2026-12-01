module

public import X86.Pilot.Prove2Model
public import X86.Pilot.StackOpenDefs

/-!
# `StableProver::prove` (`Prove_2`): the arguments in memory, the contract

The entry (System V): the result (`Result<(Proof, Stats), ProveError>`, 120 bytes) in RDI, `&program` in RSI, the
witness (`&[(String, Vec<Vec<E>>)]`) in RDX and RCX, `&public_input` (`[E; 2]`, 32 bytes) in R8, `log_inv_rate` in
R9. The program's fields `prove` reads itself: the bytecode's `Vec` at 0 (its length at 16), `stacked_bytecode` at
112 (pointer, length), the Fiat-Shamir IV's four words at 128.

The result as the binary writes it: `Ok` is the proof (`stream: Vec<E>` at 0, `merkle_openings:
Vec<Vec<MerklePath>>` at 24) then the `Stats` (`table_heights` at 48, `cycles` at 96, `total_committed` at 104,
`memory_used` at 112); `Err` is the niche `-1` at 0 and the `ProveError` from 8: `InvalidRate` (tag `2^63`,
`log_inv_rate` at 16), `UnconstrainedReads` (`2^63 + 2`, the `Vec<u32>` at 16), `WitnessOutOfRange` (`2^63 + 3`,
`log_committed` at 16).

The objects between the phases are a `Callees` record's abstract types; where they sit in memory, and the program
and witness as the callees read them, are a `Rep` (each to be fixed with its callee's contract).
-/

namespace X86.Pilot.Prove2Defs

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenDefs
  X86.Pilot.Prove2Model
open X86.Pilot.StackOpenModel hiding Callees

@[expose] public section

/-! ## The representation of the objects -/

section
variable [AllocModel]

/-- **An object's representation**: where it sits (`at_`), the bytes it reads (`foot`), and that a change keeping
those bytes, the data memory and the registry's entries at the data bytes keeps both. -/
structure Obj (α : Type) where
  at_ : DataMem → BitVec 64 → α → Prop
  foot : DataMem → BitVec 64 → α → BitVec 64 → Prop
  congr : ∀ {d d' : DataMem} {a : BitVec 64} {x : α}, at_ d a x → (∀ q, foot d a x q → d'.get? q = d.get? q) →
    Kept d d' → (∀ q, (d.get? q).isSome → live d' q = live d q) → at_ d' a x ∧ ∀ q, foot d' a x q ↔ foot d a x q

/-- **Where `prove`'s objects sit**: the program and the witness as `execute_scalars` and `build` read them (`inOf`,
over the bytes `inFoot`), and each phase's object. -/
structure Rep (C : Callees) where
  inOf : DataMem → BitVec 64 → BitVec 64 → Nat → C.In
  inFoot : DataMem → BitVec 64 → BitVec 64 → Nat → BitVec 64 → Prop
  ex : Obj C.Ex
  la : Obj C.La
  wt : Obj C.Wt
  cm : Obj C.Cm
  bu : Obj C.Bu
  cl : Obj C.Cl

end

/-! ## The entry -/

def outP (m : MachineData) : BitVec 64 := reg m .rdi
def progP (m : MachineData) : BitVec 64 := reg m .rsi
def witP (m : MachineData) : BitVec 64 := reg m .rdx
def witN (m : MachineData) : Nat := (reg m .rcx).toNat
def piP (m : MachineData) : BitVec 64 := reg m .r8
def rateOf (m : MachineData) : Nat := (reg m .r9).toNat

/-- The statement, each half high limb then low limb. -/
def piOf (m : MachineData) : V × V := (eAt m.dmem (piP m) 0, eAt m.dmem (piP m) 1)
/-- The statement's four words (`public_input_bytes`' words). -/
def pwOf (m : MachineData) : List (BitVec 64) := wsAt m.dmem (piP m) 4
/-- `program.fiat_shamir_iv()`'s words. -/
def ivOf (m : MachineData) : List (BitVec 64) := wsAt m.dmem (at' (progP m) 128) 4
/-- `program.prog.len()`. -/
def progLenOf (m : MachineData) : Nat := lenAt m.dmem (progP m)

/-- The transcript's start: `ProverState::new` on the IV and the statement. -/
def ps0 (m : MachineData) : PS := seed (ivOf m) (pwOf m)

/-- **The program the call runs**: `proveM` on the entry's values. -/
def whole [AllocModel] (C : Callees) (R : Rep C) (m : MachineData) : Mv Res :=
  proveM C (R.inOf m.dmem (progP m) (witP m) (witN m)) (piOf m) (progLenOf m) (rateOf m)

/-! ## The result -/

/-- `u32` values at `p`. -/
def u32sAt (d : DataMem) (p : BitVec 64) (n : Nat) : List Nat :=
  (List.range n).map fun i => (wordN d (at' p (4 * i)) 4).toNat

/-- A `Vec<Vec<MerklePath>>`'s paths, the header at `v`. -/
def hintsAt (d : DataMem) (v : BitVec 64) : List (List Path) :=
  (List.range (lenAt d v)).map fun i => pathsAt d (at' (ptrAt d v) (24 * i))

section
variable [AllocModel]

/-- The error tag `2^63 + k` of `ProveError`'s variant `k` past `Execution` (`InvalidRate` 0, `UnconstrainedReads` 2,
`WitnessOutOfRange` 3; the binary writes `2^63 - 8` plus `8 + k`). -/
def tagE (k : Nat) : BitVec 64 := BitVec.ofNat 64 (2 ^ 63 + k)

/-- **The result at `o`** for the model's result `r`, the transcript ending in `s`: an error's variant and fields,
or the proof (the stream and the hints, each vector well formed) and the stats. -/
def ResAt (d : DataMem) (o : BitVec 64) : Res → PS → Prop
  | .invalidRate n, _ => word d o = BitVec.allOnes 64 ∧ word d (at' o 8) = tagE 0 ∧ (word d (at' o 16)).toNat = n
  | .unread cs, _ => word d o = BitVec.allOnes 64 ∧ word d (at' o 8) = tagE 2 ∧ VecAt d (at' o 16) 4 ∧
      u32sAt d (ptrAt d (at' o 16)) (lenAt d (at' o 16)) = cs
  | .outOfRange mu, _ => word d o = BitVec.allOnes 64 ∧ word d (at' o 8) = tagE 3 ∧ (word d (at' o 16)).toNat = mu
  | .ok st, s => VecAt d o 16 ∧ elems d (ptrAt d o) 2 (lenAt d o) = s.stream ∧ VecAt d (at' o 24) 24 ∧
      hintsAt d (at' o 24) = s.merkle ∧ (∀ t < 6, (word d (at' o (48 + 8 * t))).toNat = st.heights.getD t 0) ∧
      (word d (at' o 96)).toNat = st.cycles ∧ (word d (at' o 104)).toNat = st.committed ∧
      (word d (at' o 112)).toNat = st.memUsed

end

/-! ## The contract -/

section
variable [XHostV] [AllocModel]

/-- The frame: 2440 bytes below the entry RSP, the six pushes (RBX at 2392 up to RBP at 2432) and `sub $2392`. -/
def FR : Nat := 2440
/-- RSP in the body. -/
def B (m : MachineData) : BitVec 64 := R FR m

/-- The caller's words: the pushes and the return address at 2440. -/
def svWs (m : MachineData) : List (Nat × BitVec 64) :=
  [(2392, reg m .rbx), (2400, reg m .r12), (2408, reg m .r13), (2416, reg m .r14), (2424, reg m .r15),
    (2432, reg m .rbp), (2440, word m.dmem (rspOf m))]

/-- The stack the body and its callees use: the frame, `K` bytes below it, and the window an allocator call may
write. -/
def Stack (K : Nat) (m : MachineData) : BitVec 64 × Nat := (W (FR + K) m, stack + FR + K + 8)

/-- Read-only: data memory at the entry, not wrapping, apart from the stack, the registry and the result. -/
def RO (K : Nat) (m : MachineData) (a : BitVec 64) (n : Nat) : Prop :=
  Mapped m.dmem a n ∧ NoWrap a n ∧ Apart a n (Stack K m).1 (Stack K m).2 ∧ Apart a n base size ∧
    Apart a n (outP m) 120

/-- An image table: not wrapping, apart from the stack, the registry and the result. -/
def TblOk (K : Nat) (m : MachineData) (a : BitVec 64) (n : Nat) : Prop :=
  NoWrap a n ∧ Apart a n (Stack K m).1 (Stack K m).2 ∧ Apart a n base size ∧ Apart a n (outP m) 120

/-- **The precondition**, for `K` bytes of stack below the frame for the callees: the stack, aligned as at a call;
the image loaded, `G_SPILL` (16-byte aligned) and Keccak's round constants apart (`TblOk`); the run of the model ends
(no panic, every grind finds its nonce); the result's 120 bytes data memory, apart from the stack and the registry; the
statement's 32 bytes and the program's first 160 read-only; every byte the program and the witness are read through
data memory, off the stack, the registry and the result. -/
structure Pre (C : Callees) (R : Rep C) (K : Nat) (m : MachineData) : Prop where
  stk : Stk (FR + K) m
  al : (rspOf m).toNat % 16 = 8
  img : X86.Code.ImageLoaded m
  gT : TblOk K m FieldMul.tableAddr 16
  gAl : FieldMul.tableAddr.toNat % 16 = 0
  rcT : TblOk K m (KeccakF.tbl KeccakF.rcL) 192
  run : ∃ r s', Runs (whole C R m) (ps0 m) r s'
  oM : Mapped m.dmem (outP m) 120
  oN : NoWrap (outP m) 120
  oS : Apart (outP m) 120 (Stack K m).1 (Stack K m).2
  oG : Apart (outP m) 120 base size
  pi : RO K m (piP m) 32
  prog : RO K m (progP m) 160
  foot : ∀ q, R.inFoot m.dmem (progP m) (witP m) (witN m) q →
    (m.dmem.get? q).isSome ∧ ¬InRange (Stack K m).1 (Stack K m).2 q ∧ ¬InRange base size q ∧
      ¬InRange (outP m) 120 q

/-- What the call may write: the result, the stack, the registry, bytes not data memory at the entry. -/
def Wr (K : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (outP m) 120 q ∨ InRange (Stack K m).1 (Stack K m).2 q ∨ InRange base size q ∨ m.dmem.get? q = none

/-- **The postcondition**: the result is the model's, its proof the transcript at the end of the model's run from
`ps0`; every byte outside `Wr` as it was; the registry's entries at the entry's data bytes kept; the callee-saved
registers, data memory and DF kept. -/
def Post (C : Callees) (R : Rep C) (K : Nat) (m m' : MachineData) : Prop :=
  (∃ r s', Runs (whole C R m) (ps0 m) r s' ∧ ResAt m'.dmem (outP m) r s') ∧
    SameOutside m.dmem m'.dmem (Wr K m) ∧ (∀ q, (m.dmem.get? q).isSome → live m'.dmem q = live m.dmem q) ∧
    Saved m m'

end

end

end X86.Pilot.Prove2Defs
