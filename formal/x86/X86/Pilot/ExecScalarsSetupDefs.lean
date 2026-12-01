module

public import X86.Pilot.ExecScalarsLoop

/-!
# `cpu::execute::execute_scalars`: the entry's first piece, the witness names' check

The prologue (0 to 22 or 50): six pushes, the 1688-byte frame, `main_frame` against `MAX_CELLS` (`ja _212`,
refuted by `initW = .ok`), frame words 24 (`&Program`), 32 (the result's slot), 40 (`B`). Then
`(1..n).find(|i| witness[..i].iter().any(|(name, _)| *name == witness[i].0))` over the `n` streams (48 bytes each:
the name's capacity, pointer, length at 0, 8, 16): the loop over `i` (22, `_3`: RCX `i`, RAX `n + 1`), over `j < i`
(31, `_5`: RSI the entry `j`, RDX the entry `i`, R13 its name's length, RCX `i + 1`), over the bytes of two names of
one length (37, `_7`: RBP and RDI their pointers, R8 the bytes equal so far). Distinct names (`WitOk.dist`) exclude the
`GivenTwice` exit, so the check ends at 50 (`_11`) with memory as after the prologue (`Pro`). The measure (`mu`) is
lexicographic in `(i, j, t)`.
-/

namespace X86.Pilot.ExecScalarsSetup

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts

@[expose] public section

variable [AllocModel]

/-- The witness slice. -/
def wit (m : MachineData) : BitVec 64 := reg m .rdx
/-- Entry `i` (48 bytes). -/
def entA (m : MachineData) (i : Nat) : BitVec 64 := at' (wit m) (48 * i)
/-- Entry `i`'s name: pointer, length, byte `t`. -/
def nameP (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (at' (entA m i) 8)
def nameL (m : MachineData) (i : Nat) : Nat := (word m.dmem (at' (entA m i) 16)).toNat
def nameB (m : MachineData) (i t : Nat) : BitVec 64 := wordN m.dmem (at' (nameP m i) t) 1

/-- **The witness the check reads**: each entry's first 24 bytes and each name's bytes, data memory outside the
stack window; the names pairwise distinct (else `GivenTwice`, an error the model does not have). -/
structure WitOk (m : MachineData) : Prop where
  nw : (wit m).toNat + 48 * nStreams m ≤ 2 ^ 64
  ent : ∀ i < nStreams m, Mapped m.dmem (entA m i) 24 ∧ Apart (entA m i) 24 (Wn m) nWn
  name : ∀ i < nStreams m, Mapped m.dmem (nameP m i) (nameL m i) ∧ NoWrap (nameP m i) (nameL m i) ∧
    (nameL m i ≠ 0 → Apart (nameP m i) (nameL m i) (Wn m) nWn)
  dist : ∀ i < nStreams m, ∀ j < i, nameL m i = nameL m j → ∃ t < nameL m i, nameB m i t ≠ nameB m j t

/-- **After the prologue**: the frame, the pushes, frame words 24, 32, 40 (`B`), nothing else written; R12
`main_frame`, R15 `&public_input`, RBX `n`, R14 the witness. -/
structure Pro (m : MachineData) (st : MachineState) : Prop where
  rsp : rspOf st.data = Fr m
  cf : CallFrame m (Fr m) (ws m) st.data
  same : SameOutside m.dmem st.data.dmem fun q => InRange (Fr m) 1736 q
  w24 : word st.data.dmem (at' (Fr m) 24) = progP m
  w32 : word st.data.dmem (at' (Fr m) 32) = outP m
  w40 : word st.data.dmem (at' (Fr m) 40) = word m.dmem (at' (progP m) 16)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (ctx m).mainFrame
  r15 : reg st.data .r15 = piP m
  rbx : reg st.data .rbx = reg m .rcx
  r14 : reg st.data .r14 = wit m

variable [XHostV]

/-- The loop over `i` (22). -/
structure At22 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 22)
  pro : Pro m st
  lt : 1 ≤ i ∧ i < nStreams m
  rcx : reg st.data .rcx = BitVec.ofNat 64 i
  rax : reg st.data .rax = BitVec.ofNat 64 (nStreams m + 1)

/-- The loop over `j < i` (31). -/
structure At31 (k : Nat) (m : MachineData) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 31)
  pro : Pro m st
  lt : j < i ∧ i < nStreams m
  rcx : reg st.data .rcx = BitVec.ofNat 64 (i + 1)
  rax : reg st.data .rax = BitVec.ofNat 64 (nStreams m + 1)
  rdx : reg st.data .rdx = entA m i
  rsi : reg st.data .rsi = entA m j
  r13 : reg st.data .r13 = BitVec.ofNat 64 (nameL m i)

/-- The bytes of names `i` and `j` (37), equal below `t`. -/
structure At37 (k : Nat) (m : MachineData) (i j t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 37)
  pro : Pro m st
  lt : j < i ∧ i < nStreams m
  rcx : reg st.data .rcx = BitVec.ofNat 64 (i + 1)
  rax : reg st.data .rax = BitVec.ofNat 64 (nStreams m + 1)
  rdx : reg st.data .rdx = entA m i
  rsi : reg st.data .rsi = entA m j
  r13 : reg st.data .r13 = BitVec.ofNat 64 (nameL m i)
  rbp : reg st.data .rbp = nameP m i
  rdi : reg st.data .rdi = nameP m j
  r8 : reg st.data .r8 = BitVec.ofNat 64 t
  len : nameL m j = nameL m i
  le : t ≤ nameL m i
  eq : ∀ u < t, nameB m i u = nameB m j u

/-- The check done (50). -/
structure At50 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 50)
  pro : Pro m st

/-- The measure's units. -/
def kT : Nat := 2 ^ 64 + 2
def kJ (n : Nat) : Nat := (n + 1) * kT

/-- **The check's cuts** by their measure. -/
def Srch (k : Nat) (m : MachineData) (mu : Nat) (st : MachineState) : Prop :=
  (∃ i, mu = (nStreams m - i) * kJ (nStreams m) ∧ At22 k m i st) ∨
  (∃ i j, mu = (nStreams m - i - 1) * kJ (nStreams m) + (i - j) * kT ∧ At31 k m i j st) ∨
  (∃ i j t, mu = (nStreams m - i - 1) * kJ (nStreams m) + (i - j - 1) * kT + (kT - 1 - t) ∧ At37 k m i j t st)

/-- What the entry's first piece needs: the stack, the `Program`'s first 100 bytes, `main_frame` below `MAX_CELLS`
(`initW = .ok`), the witness. -/
structure EP (m : MachineData) : Prop where
  stk : Stk (1736 + cStk) m
  pMap : Mapped m.dmem (progP m) 100
  pNw : NoWrap (progP m) 100
  pW : Apart (progP m) 100 (Wn m) nWn
  mf : (ctx m).mainFrame < maxCells
  wit : WitOk m

/-! ## The steps -/

/-- The loop over `j`'s and over the bytes' exits: the next `j`, the next `i`, or the end. -/
def Next (k : Nat) (m : MachineData) (i j : Nat) (st : MachineState) : Prop :=
  (j + 1 < i ∧ At31 k m i (j + 1) st) ∨ (j + 1 = i ∧ i + 1 < nStreams m ∧ At22 k m (i + 1) st) ∨
    (j + 1 = i ∧ i + 1 = nStreams m ∧ At50 k m st)

/-- **The prologue** (`wE`). -/
def ProOk (k : Nat) : Prop :=
  ∀ m, EP m → Eventually stepX (fun st => (2 ≤ nStreams m ∧ At22 k m 1 st) ∨ (nStreams m < 2 ∧ At50 k m st))
    ⟨m, Host.addrOf k⟩

/-- **Entry `i`'s name** (`wO`). -/
def OOk (k : Nat) : Prop := ∀ m i st, EP m → At22 k m i st → Eventually stepX (At31 k m i 0) st

/-- **Entry `j`'s name against entry `i`'s length** (`wJ`). -/
def JOk (k : Nat) : Prop :=
  ∀ m i j st, EP m → At31 k m i j st →
    Eventually stepX (fun st' => (nameL m j = nameL m i ∧ At37 k m i j 0 st') ∨ Next k m i j st') st

/-- **Byte `t` of both names** (`wI`): the next byte, or (they differ) as `JOk`. -/
def IOk (k : Nat) : Prop :=
  ∀ m i j t st, EP m → At37 k m i j t st →
    Eventually stepX (fun st' => (t + 1 ≤ nameL m i ∧ At37 k m i j (t + 1) st') ∨ Next k m i j st') st

end

end X86.Pilot.ExecScalarsSetup
