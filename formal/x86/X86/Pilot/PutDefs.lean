module

public import X86.Pilot.PutModel
public import X86.Pilot.ExecScalarsDec
public import X86.Pilot.StoreDefs

/-!
# `cpu::execute::Mem::put`: the contract

`put(&mut self, cell: u32, v: F128) -> Res<()>` (`crates/stable_prover/lean_vm_core/src/cpu/execute.rs`): `store`
the cell; if it was linked, a work list (`todo: Vec<u32>`, `malloc(4)`, `grow_one`, `free`) pops each cell, looks up
its chain (`WordMap::get` on `links`), empties it (`(NO_EDGE, NO_EDGE)`) and `store`s every edge's cell, pushing the
linked ones. `self` in RDI, the cell in ESI, `v` in RDX and RCX; the result in RAX, `0` for `Ok(())`, else the box.

The contract is stated on the decoded memory (`ExecScalarsDec.memOf`): where `putE` gives a result (the
precondition `fit`: every chain and edge index in range, the propagation within its fuel), the binary's is
`MemW.put`'s. `Ok` leaves the decoded memory `MemW.put` gives; `Err` a fresh box holding the conflict.
-/

namespace X86.Pilot.Put

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel

@[expose] public section

def storeL : Label := "_RNvMs6_NtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu7executeNtB5_3Mem5store"
def getL : Label := "_RNvMNtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu5hintsNtB2_7WordMap3get"
def goL : Label := "_RNvMs7_NtCsaWpKMZoDXGk_5alloc7raw_vecINtB5_6RawVecmE8grow_oneCsaLbVFTWdKgj_3isa"

def MOf (m : MachineData) : BitVec 64 := reg m .rdi
def cOf (m : MachineData) : Nat := (reg m .rsi).toNat % 2 ^ 32
def vOf (m : MachineData) : W2 := (reg m .rdx, reg m .rcx)

/-- The frame (the walks' region 0): a callee's return address, the locals, the pushes, then the return address. -/
def F (m : MachineData) : BitVec 64 := R 112 m
/-- The pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(64, reg m .rbx), (72, reg m .r12), (80, reg m .r13), (88, reg m .r14), (96, reg m .r15), (104, reg m .rbp),
    (112, word m.dmem (rspOf m))]

/-- The stack below the entry RSP the function and its callees use. -/
def nS : Nat := 536

section
variable [AllocModel]

/-- The blocks the memory owns: its header, the pages' array, the links' table, `chains`, `edges`,
`unwritten_reads`, the pages. -/
def blks (d : DataMem) (M : BitVec 64) : List (BitVec 64 × Nat) :=
  [(M, 144), vblk d M 24, (GPowX.mP d (at' M 24), 24 * GPowX.mN d (at' M 24)), vblk d (at' M 56) 8,
    vblk d (at' M 80) 8, vblk d (at' M 104) 4] ++ (List.range (lenAt d M)).map fun j => (pptr d M j, 1572864)

/-- The precondition: the stack (`Stk 536`, aligned as at a call); the memory's structures, their blocks apart from
each other and from the stack; the propagation in range and within its fuel (`fit`). -/
structure Pre (m : MachineData) : Prop where
  stk : Stk nS m
  al : (rspOf m).toNat % 16 = 8
  mM : Mapped m.dmem (MOf m) 144
  mN : NoWrap (MOf m) 144
  mG : Apart (MOf m) 144 base size
  pg : PagesAt m.dmem (MOf m)
  used : UsedOk m.dmem (MOf m)
  links : GPowX.MapOk m.dmem (at' (MOf m) 24)
  chains : VecAt m.dmem (at' (MOf m) 56) 8
  edges : VecAt m.dmem (at' (MOf m) 80) 8
  unread : VecAt m.dmem (at' (MOf m) 104) 4
  apart : apartL (blks m.dmem (MOf m))
  win : ∀ b ∈ blks m.dmem (MOf m), b.2 ≠ 0 → Apart b.1 b.2 (W nS m) (stack + nS + 8)
  fit : putE (memOf m.dmem (MOf m)) (cOf m) (vOf m) ≠ none

/-- The fault box `b` after the run: 56 fresh bytes (or the old pages' array's), live, `Fault::Conflict { cell, had,
new, hint: None }`. -/
def BoxIs (m m' : MachineData) (b : BitVec 64) : FaultW → Prop
  | .conflict c had new =>
    b ≠ 0 ∧ b.toNat % 16 = 0 ∧ NoWrap b 56 ∧ Mapped m'.dmem b 56 ∧ Apart b 56 base size ∧
      live m'.dmem b = some 56 ∧
      (∀ i < 56, ¬InArr m.dmem (MOf m) (b + BitVec.ofNat 64 i) → m.dmem.get? (b + BitVec.ofNat 64 i) = none) ∧
      wordN m'.dmem b 4 = 0 ∧ wordN m'.dmem (b + BitVec.ofNat 64 4) 4 = BitVec.ofNat 64 c ∧
      word m'.dmem (b + BitVec.ofNat 64 8) = had.1 ∧ word m'.dmem (b + BitVec.ofNat 64 16) = had.2 ∧
      word m'.dmem (b + BitVec.ofNat 64 24) = new.1 ∧ word m'.dmem (b + BitVec.ofNat 64 32) = new.2 ∧
      word m'.dmem (b + BitVec.ofNat 64 40) = 0
  | _ => False

/-- The memory's structures after the run: the pages grown (old pages where they were, new pages and a moved array
fresh or in the old array), the links, `chains`, `edges` and `unwritten_reads` headers, the links' table and the
`counts` word kept. -/
structure Keep (m m' : MachineData) : Prop where
  pg : PagesAt m'.dmem (MOf m)
  used : UsedOk m'.dmem (MOf m)
  le : lenAt m.dmem (MOf m) ≤ lenAt m'.dmem (MOf m)
  ptr : ∀ j < lenAt m.dmem (MOf m), pptr m'.dmem (MOf m) j = pptr m.dmem (MOf m) j
  newp : ∀ j, lenAt m.dmem (MOf m) ≤ j → j < lenAt m'.dmem (MOf m) → ∀ i < 1572864,
    ¬InArr m.dmem (MOf m) (pptr m'.dmem (MOf m) j + BitVec.ofNat 64 i) →
      m.dmem.get? (pptr m'.dmem (MOf m) j + BitVec.ofNat 64 i) = none
  arr : ∀ i < blkAt m'.dmem (MOf m) 24, ¬InArr m.dmem (MOf m) (ptrAt m'.dmem (MOf m) + BitVec.ofNat 64 i) →
    m.dmem.get? (ptrAt m'.dmem (MOf m) + BitVec.ofNat 64 i) = none
  hdr : ∀ i < 104, m'.dmem.get? (MOf m + BitVec.ofNat 64 (24 + i)) = m.dmem.get? (MOf m + BitVec.ofNat 64 (24 + i))
  cnt : ∀ i < 8, m'.dmem.get? (MOf m + BitVec.ofNat 64 (136 + i)) = m.dmem.get? (MOf m + BitVec.ofNat 64 (136 + i))
  links : GPowX.MapOk m'.dmem (at' (MOf m) 24)
  chains : VecAt m'.dmem (at' (MOf m) 56) 8
  edges : VecAt m'.dmem (at' (MOf m) 80) 8
  unread : VecAt m'.dmem (at' (MOf m) 104) 4

/-- The bytes the run may change: the pages' header and `used`, the old array and pages, the chains' block, bytes
not data memory at the entry, the registry, the stack below the return address. -/
def Fr (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (MOf m) 24 q ∨ InRange (MOf m + BitVec.ofNat 64 128) 8 q ∨ InArr m.dmem (MOf m) q ∨
    (∃ j < lenAt m.dmem (MOf m), InRange (pptr m.dmem (MOf m) j) 1572864 q) ∨
    InRange (ptrAt m.dmem (at' (MOf m) 56)) (blkAt m.dmem (at' (MOf m) 56) 8) q ∨ m.dmem.get? q = none ∨
    InRange base size q ∨ InRange (W nS m) (stack + nS) q

/-- The postcondition: `MemW.put` on the decoded memory; `Ok` (RAX 0) with the decoded memory after it, or `Err`
(RAX the box) with its fault; the structures kept, the frame, `SavedOut` outside the old array. -/
def Post (m m' : MachineData) : Prop :=
  (∀ mw, (memOf m.dmem (MOf m)).put (cOf m) (vOf m) = .ok mw → reg m' .rax = 0 ∧ memOf m'.dmem (MOf m) = mw) ∧
    (∀ f, (memOf m.dmem (MOf m)).put (cOf m) (vOf m) = .error f → BoxIs m m' (reg m' .rax) f) ∧
    Keep m m' ∧ SameOutside m.dmem m'.dmem (Fr m) ∧ SavedOut m m' (InArr m.dmem (MOf m))

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

end

end

end X86.Pilot.Put
