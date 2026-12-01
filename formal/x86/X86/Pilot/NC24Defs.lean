module

public import X86.Pilot.HashManyCall
public import X86.Pilot.NC24Walks
public import X86.Cfg.Tac2

/-!
# `New_call_24`: the contract

The pool task of `MerkleTree::from_leaves` (`crates/stable_prover/pcs/src/merkle.rs`, through `parallel::chunks_mut`
and `for_each`): for each chunk `i` of the range `[s, e)` in RSI and RDX, `hash_many` of the `2 cnt` children from
child `2048 i` (64 bytes each, two digests) into the chunk's `cnt` parents, `cnt = min(w, plen - w i)`. The closure in
RDI: the children's `&Vec` at 0, the parents' pointer at 8, the chunk width `w` at 16, the parents' length at 24. LTO
made the children's offset `2 * 1024 i`, the constant `CHUNK`, while the parents' offset is `w i`. A child range past
the children's length panics (`ud2`): the precondition excludes it.
-/

namespace X86.Pilot.NC24

open X86.Sym X86.Pilot.HashManyCall X86.Cfg
open X86.Pilot.KeccakF (tbl)
open X86.Pilot.NC24Walks (zL)

@[expose] public section

/-- The arguments: the closure, the range. -/
def envOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
/-- The children's header, pointer and length (in digests). -/
def hdr (m : MachineData) : BitVec 64 := word m.dmem (envOf m)
def cptr (m : MachineData) : BitVec 64 := word m.dmem (hdr m + BitVec.ofNat 64 8)
def clen (m : MachineData) : Nat := (word m.dmem (hdr m + BitVec.ofNat 64 16)).toNat
/-- The parents' pointer, the chunk width, the parents' length (in digests). -/
def pptr (m : MachineData) : BitVec 64 := word m.dmem (envOf m + BitVec.ofNat 64 8)
def wd (m : MachineData) : Nat := (word m.dmem (envOf m + BitVec.ofNat 64 16)).toNat
def plen (m : MachineData) : Nat := (word m.dmem (envOf m + BitVec.ofNat 64 24)).toNat
/-- Chunk `i`'s parents. -/
def cnt (m : MachineData) (i : Nat) : Nat := min (wd m) (plen m - wd m * i)

/-- The stack: the task's frame and `hash_many`'s, 3104 bytes below the return address, and it. -/
def K (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 3104
/-- The frame: from `hash_many`'s return address up. -/
def B (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 80

/-- Child pair `t` of chunk `i`, and parent `t` of chunk `i`. -/
def inA (m : MachineData) (i t : Nat) : BitVec 64 := cptr m + BitVec.ofNat 64 (65536 * i + 64 * t)
def outA (m : MachineData) (i t : Nat) : BitVec 64 := pptr m + BitVec.ofNat 64 (32 * (wd m * i + t))

/-- The parents chunks `[s, i)` cover. -/
def outN (m : MachineData) (i : Nat) : Nat := 32 * (min (wd m * i) (plen m) - wd m * sOf m)

/-- The caller's words: the pushes and the return address, from `B`. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(32, m.regs.get64 .rbx), (40, m.regs.get64 .r12), (48, m.regs.get64 .r13), (56, m.regs.get64 .r14),
    (64, m.regs.get64 .r15), (72, m.regs.get64 .rbp), (80, word m.dmem (rspOf m))]

section
variable [XHostV]

/-- The precondition: the stack (`K`, the return address included) data memory, not wrapping, aligned as at a call;
DF clear; the closure, the children's header, the children, the parents and the zero state data memory, not
wrapping, apart from the stack; the zero state at a 32-bit address (`movl $label`); the parents apart from what is
read; the children's end an address and the parents below `2^63` bytes (Rust slices); the width nonzero, each
chunk of the range nonempty and its children in range (else the Rust panics); the tables `hash_many` reads. -/
structure Pre (m : MachineData) : Prop where
  kLo : 3104 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  kMap : Mapped m.dmem (K m) 3112
  kNw : NoWrap (K m) 3112
  df : m.df = false
  eMap : Mapped m.dmem (envOf m) 32
  eNw : NoWrap (envOf m) 32
  eK : Apart (envOf m) 32 (K m) 3112
  hMap : Mapped m.dmem (hdr m) 24
  hNw : NoWrap (hdr m) 24
  hK : Apart (hdr m) 24 (K m) 3112
  hP : Apart (hdr m) 24 (pptr m) (32 * plen m)
  cMap : Mapped m.dmem (cptr m) (32 * clen m)
  cNw : NoWrap (cptr m) (32 * clen m)
  cLt : (cptr m).toNat + 32 * clen m < 2 ^ 64
  cK : Apart (cptr m) (32 * clen m) (K m) 3112
  cP : Apart (cptr m) (32 * clen m) (pptr m) (32 * plen m)
  pMap : Mapped m.dmem (pptr m) (32 * plen m)
  pNw : NoWrap (pptr m) (32 * plen m)
  pLt : 32 * plen m < 2 ^ 63
  pK : Apart (pptr m) (32 * plen m) (K m) 3112
  zAt : BytesAt m.dmem (tbl zL) (List.replicate 200 0)
  zNw : NoWrap (tbl zL) 200
  zLo : (tbl zL).toNat < 2 ^ 32
  zK : Apart (tbl zL) 200 (K m) 3112
  zP : Apart (tbl zL) 200 (pptr m) (32 * plen m)
  w0 : 0 < wd m
  ch : ∀ i, sOf m ≤ i → i < eOf m → wd m * i < plen m ∧ 2048 * i + 2 * cnt m i ≤ clen m
  tabs : Tabs m.dmem
  tK : TabsAp (K m) 3112
  tP : TabsAp (pptr m) (32 * plen m)

/-- Parent `t` of chunk `i`: Keccak-256 of its child pair from the zero state (`hash_many`). -/
def Done (m : MachineData) (d : DataMem) (i : Nat) : Prop :=
  ∀ i', sOf m ≤ i' → i' < i → ∀ t < cnt m i', ∀ j < 4,
    word d (outA m i' t + BitVec.ofNat 64 (8 * j)) =
      (X86.Model.Keccak.lane (HashMany.finalAt m.dmem (tbl zL) (inA m i' t) 64) j).toBitVec

/-- What the task may write: the chunks' parents, the stack below the return address. -/
def Wr (m : MachineData) (i : Nat) (q : BitVec 64) : Prop :=
  InRange (pptr m + BitVec.ofNat 64 (32 * (wd m * sOf m))) (outN m i) q ∨ InRange (K m) 3104 q

/-- The postcondition: every chunk's parents written; every other byte as it was but the stack below the return
address; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  Done m m'.dmem (eOf m) ∧ SameOutside m.dmem m'.dmem (Wr m (eOf m)) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- The loop's head with chunks `[s, i)` done. -/
structure Hd (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 29)
  lo : sOf m ≤ i
  lt : i < eOf m
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (eOf m - i)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 2048 - BitVec.ofNat 64 (2048 * i)
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 (65536 * i)
  r8 : st.data.regs.get64 .r8 = outA m i 0
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (wd m)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (plen m - wd m * i)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (2048 * i)
  r15 : st.data.regs.get64 .r15 = hdr m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  w8 : word st.data.dmem (B m + BitVec.ofNat 64 8) = BitVec.ofNat 64 (32 * wd m)
  cf : CallFrame m (B m) (ws m) st.data
  done : Done m st.data.dmem i
  fr : SameOutside m.dmem st.data.dmem (Wr m i)

end

end

end X86.Pilot.NC24
