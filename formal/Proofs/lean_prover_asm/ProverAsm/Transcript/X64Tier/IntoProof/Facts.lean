module

public import ProverAsm.Transcript.X64Tier.IntoProof.Heap

/-!
# `into_proof`: the facts at its cuts

The openings are `O`, `N` of them, their headers at `hdrAt h c` (`c`'s 24 bytes in the openings'
block) and their bytes at `slotPtr h c`. The first loop appends them, the last first: with the
cursor at `c` (RBP the header `c`), the openings `c, ..., N - 1` are appended (`pushed O c`).

- `F1` (`c1`): the cursor at `c`; none started (`c = N`, R14 zero) or the opening `c` started, `j`
  of its bytes appended (R14 its byte `j`, R15 its end);
- `F3` (`c3`): the openings from `c` appended; `F3b` (`c3b`): and the header `c - 1` read next;
- `F6` (`c6`): the opening `c`'s byte `j` read next; `Fr` (`cr`) and `F8` (`c8`): the byte read
  (ghost 25), room for it in the proof's block, the proof's length (ghost 24) and, at `c8`, the
  byte's address (ghost 26);
- `F10` (`c10`): every opening appended;
- `F12` (`c12`): the result at `out`, the blocks of the openings below `i` freed, R12 at the header
  `i` plus 8; `F12r` (`c12r`): after `free` of the opening `i`'s block.

`Base`: the GOT slot's ghost, the openings' pointer, the direction flag clear. `Rd`: the openings'
block and the openings' blocks as at the entry (the first loop); `RdA`: the openings' block (the
second).
-/

namespace ProverAsm.Transcript.X64Tier.IntoProof

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## The openings -/

/-- The header of opening `c`. -/
def hdrAt (h : PsHeap) (c : Nat) : BitVec 64 := h.openings.ptr + BitVec.ofNat 64 (24 * c)

/-- Opening `c`'s pointer. -/
def slotPtr (h : PsHeap) (c : Nat) : BitVec 64 := (h.slots.getD c ⟨0, 0⟩).ptr

/-- Opening `c`'s length. -/
def lenAt (O : List (List UInt8)) (c : Nat) : Nat := (O.getD c []).length

/-- The openings from `c` on, the last first: what the first loop has appended at cursor `c`. -/
def pushed (O : List (List UInt8)) (c : Nat) : List UInt8 := (O.drop c).reverse.flatten

/-- The blocks of the openings below `i`. -/
def freedTo (h : PsHeap) (i : Nat) : List Region := (h.slots.take i).flatMap (·.block 1)

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (proof : List UInt8)
  (O : List (List UInt8)) (h : PsHeap) (m0 : MachineData)

/-- The proof's `Vec` holds the proof and `bytes`. -/
def HeapE (d : MachineData) (bytes : List UInt8) : Prop :=
  ∃ σ' hp, HeapAt rt σ0 h m0 [] d.dmem (reg m0 .rsi + BitVec.ofNat 64 proofOff) (proof ++ bytes) σ' hp

/-- The proof's `Vec` holds the proof and `bytes`, with room for one more byte; its length is
ghost 24 (and, `Q`, more of its header). -/
def HeapR (g : Nat → BitVec 64) (d : MachineData) (bytes : List UInt8) (Q : VecHdr → Prop) :
    Prop :=
  ∃ σ' hp, HeapAt rt σ0 h m0 [] d.dmem (reg m0 .rsi + BitVec.ofNat 64 proofOff) (proof ++ bytes) σ' hp ∧
    (proof ++ bytes).length < hp.cap.toNat ∧ g 24 = BitVec.ofNat 64 (proof ++ bytes).length ∧ Q hp

/-- The result at `out` holds the proof and the openings, the blocks of the openings below `i`
freed. -/
def HeapF (d : MachineData) (i : Nat) : Prop :=
  ∃ σ' hp, HeapAt rt σ0 h m0 (freedTo h i) d.dmem (reg m0 .rdi) (proof ++ pushed O 0) σ' hp

/-- The openings' block and the openings' blocks as at the entry. -/
def Rd (d : MachineData) : Prop :=
  ∀ p, InRegions (h.openings.block vecSize ++ h.slots.flatMap (·.block 1)) p →
    d.dmem.get? p = m0.dmem.get? p

/-- The openings' block as at the entry. -/
def RdA (d : MachineData) : Prop :=
  ∀ p, InRegions (h.openings.block vecSize) p → d.dmem.get? p = m0.dmem.get? p

/-- The ghosts every cut has, and the direction flag. -/
def Base (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 18 = gotAddr freeSym ∧ g 20 = h.openings.ptr ∧ d.df = false

/-- At `c1`. -/
def F1 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base h g d ∧ Rd h m0 d ∧ ∃ c, c ≤ O.length ∧ g 21 = hdrAt h c ∧
    ((c = O.length ∧ g 22 = 0 ∧ HeapE rt σ0 proof h m0 d (pushed O c)) ∨
      (c < O.length ∧ ∃ j, 0 < j ∧ j ≤ lenAt O c ∧ g 22 = slotPtr h c + BitVec.ofNat 64 j ∧
        g 23 = slotPtr h c + BitVec.ofNat 64 (lenAt O c) ∧
        HeapE rt σ0 proof h m0 d (pushed O (c + 1) ++ (O.getD c []).take j)))

/-- At `c3`. -/
def F3 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base h g d ∧ Rd h m0 d ∧ ∃ c, c ≤ O.length ∧ g 21 = hdrAt h c ∧
    HeapE rt σ0 proof h m0 d (pushed O c)

/-- At `c3b`. -/
def F3b (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base h g d ∧ Rd h m0 d ∧ ∃ c, 0 < c ∧ c ≤ O.length ∧ g 21 = hdrAt h c ∧
    g 27 = hdrAt h (c - 1) ∧ HeapE rt σ0 proof h m0 d (pushed O c)

/-- At `c6`. -/
def F6 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base h g d ∧ Rd h m0 d ∧ ∃ c j, c < O.length ∧ j < lenAt O c ∧ g 21 = hdrAt h c ∧
    g 22 = slotPtr h c + BitVec.ofNat 64 j ∧ g 23 = slotPtr h c + BitVec.ofNat 64 (lenAt O c) ∧
    HeapE rt σ0 proof h m0 d (pushed O (c + 1) ++ (O.getD c []).take j)

/-- At `cr`. -/
def Fr (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base h g d ∧ Rd h m0 d ∧ ∃ c j, c < O.length ∧ j < lenAt O c ∧ g 21 = hdrAt h c ∧
    g 22 = slotPtr h c + BitVec.ofNat 64 (j + 1) ∧
    g 23 = slotPtr h c + BitVec.ofNat 64 (lenAt O c) ∧ byteOf (g 25) 0 = (O.getD c []).getD j 0 ∧
    HeapR rt σ0 proof h m0 g d (pushed O (c + 1) ++ (O.getD c []).take j) fun _ => True

/-- At `c8`. -/
def F8 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base h g d ∧ Rd h m0 d ∧ ∃ c j, c < O.length ∧ j < lenAt O c ∧ g 21 = hdrAt h c ∧
    g 22 = slotPtr h c + BitVec.ofNat 64 (j + 1) ∧
    g 23 = slotPtr h c + BitVec.ofNat 64 (lenAt O c) ∧ byteOf (g 25) 0 = (O.getD c []).getD j 0 ∧
    HeapR rt σ0 proof h m0 g d (pushed O (c + 1) ++ (O.getD c []).take j)
      fun hp => g 26 = hp.ptr + g 24

/-- At `c10`. -/
def F10 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base h g d ∧ Rd h m0 d ∧ HeapE rt σ0 proof h m0 d (pushed O 0)

/-- At `c12`. -/
def F12 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base h g d ∧ RdA h m0 d ∧ ∃ i, i < O.length ∧ g 23 = BitVec.ofNat 64 (O.length - i) ∧
    g 27 = hdrAt h i ∧ g 29 = hdrAt h i + 8#64 ∧ HeapF rt σ0 proof O h m0 d i

/-- At `c12r`. -/
def F12r (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base h g d ∧ RdA h m0 d ∧ ∃ i, i < O.length ∧ g 23 = BitVec.ofNat 64 (O.length - i) ∧
    g 28 = hdrAt h i + 8#64 ∧ HeapF rt σ0 proof O h m0 d (i + 1)

end

end

end ProverAsm.Transcript.X64Tier.IntoProof
