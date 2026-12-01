module

public import X86.Pilot.PBitsDefs
public import X86.Pilot.PWitWalks

/-!
# `cpu::execute::put_witness`: the model and the contract

`put_witness(m: &mut Mem, advice: &mut Advice, name: &str, base: u32, len: u32)`
(`crates/stable_prover/lean_vm_core/src/cpu/execute.rs`) pops the next entry of stream `name` (`Advice::pop`: the
first stream whose name has `name`'s bytes, its counter `next[i]` below the stream's entry count, the entry `len`
long), bumps the counter and writes the entry's values to cells `base + k` (`base + k` as a `u32`). RDI `m`, RSI
`advice`, RDX:RCX `name` (pointer, length), R8D `base`, R9D `len`; the result in RAX, `0` for `Ok(())`.

`Advice` at `A`: `next` (pointer `A + 8`, length `A + 16`), `witness` (pointer `A + 24`, length `A + 32`); a stream
is 48 bytes (its name's pointer at 8, length at 16; its entries' pointer at 32, count at 40); an entry 24 bytes (its
values' pointer at 8, count at 16); a value 16 bytes.

The precondition asks the pop to succeed at the stream `i` (`Found`, `Fits`) and the run of `put`s to be defined
and to succeed: the misfit path (a fault naming the stream) is left out. It asks the places read to be mapped, not
wrapping and apart from the window and from each other (the walks' regions), and the counter and the values to lie
outside the `Mem` (header, blocks, registry), so the `put`s keep them. The postcondition: `Ok`, the model's `Mem`
after the run, data memory changed as a `Mem` callee may with the window and the counter as extra writes, the
counter bumped.
-/

namespace X86.Pilot.PWit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Pilot.Put X86.Pilot.PBits X86.Pilot.PWitWalks

@[expose] public section

/-! ## The model -/

def MOf (m : MachineData) : BitVec 64 := reg m .rdi
def AOf (m : MachineData) : BitVec 64 := reg m .rsi
/-- The stream's name: pointer, length. -/
def nP (m : MachineData) : BitVec 64 := reg m .rdx
def nL (m : MachineData) : BitVec 64 := reg m .rcx
def bOf (m : MachineData) : Nat := (reg m .r8).toNat % 2 ^ 32
def lOf (m : MachineData) : Nat := (reg m .r9).toNat % 2 ^ 32

/-- `next`'s pointer and length, `witness`'s pointer and length. -/
def xP (m : MachineData) : BitVec 64 := word m.dmem (AOf m + BitVec.ofNat 64 8)
def xL (m : MachineData) : BitVec 64 := word m.dmem (AOf m + BitVec.ofNat 64 16)
def wP (m : MachineData) : BitVec 64 := word m.dmem (AOf m + BitVec.ofNat 64 24)
def wL (m : MachineData) : BitVec 64 := word m.dmem (AOf m + BitVec.ofNat 64 32)

/-- Stream `i`. -/
def ent (m : MachineData) (i : Nat) : BitVec 64 := wP m + BitVec.ofNat 64 (48 * i)
def nameP (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (ent m i + BitVec.ofNat 64 8)
def nameL (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (ent m i + BitVec.ofNat 64 16)
def eP (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (ent m i + BitVec.ofNat 64 32)
def eL (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (ent m i + BitVec.ofNat 64 40)

/-- Stream `i`'s name is `name`. -/
def NameEq (m : MachineData) (i : Nat) : Prop :=
  nameL m i = nL m ∧ ∀ j < (nL m).toNat,
    wordN m.dmem (nameP m i + BitVec.ofNat 64 j) 1 = wordN m.dmem (nP m + BitVec.ofNat 64 j) 1

/-- `i` is the first stream named `name`. -/
def Found (m : MachineData) (i : Nat) : Prop := i < (wL m).toNat ∧ NameEq m i ∧ ∀ i' < i, ¬NameEq m i'

/-- Stream `i`'s counter `next[i]`, its next entry, the entry's values (pointer, count). -/
def slot (m : MachineData) (i : Nat) : BitVec 64 := xP m + BitVec.ofNat 64 (8 * i)
def cnt (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (slot m i)
def ee (m : MachineData) (i : Nat) : BitVec 64 := eP m i + BitVec.ofNat 64 (24 * (cnt m i).toNat)
def dP (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (ee m i + BitVec.ofNat 64 8)
def dL (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (ee m i + BitVec.ofNat 64 16)

/-- Value `k`'s place. -/
def vA (m : MachineData) (i k : Nat) : BitVec 64 := dP m i + BitVec.ofNat 64 (16 * k)

/-- The `k`th `put`: cell `base + k` as a `u32`, value `k`. -/
def fOf (m : MachineData) (i k : Nat) : Nat × W2 :=
  ((bOf m + k) % 2 ^ 32, (word m.dmem (vA m i k), word m.dmem (vA m i k + BitVec.ofNat 64 8)))

/-- The model's run. -/
def R0 (m : MachineData) (i : Nat) : Option MemW := putsF (fOf m i) (memOf m.dmem (MOf m)) (lOf m)

theorem found_unique {m : MachineData} {i i' : Nat} (h : Found m i) (h' : Found m i') : i = i' := by
  rcases Nat.lt_trichotomy i i' with hl | he | hl
  · exact absurd h.2.1 (h'.2.2 i hl)
  · exact he
  · exact absurd h'.2.1 (h.2.2 i' hl)

/-! ## The contract -/

/-- The stack `put_witness` needs: its frame and `put`'s. -/
def N : Nat := cStk + 120

section
variable [AllocModel]

/-- A place read: mapped, not wrapping, apart from the window. -/
def Rd (m : MachineData) (x : BitVec 64) (n : Nat) : Prop :=
  Mapped m.dmem x n ∧ NoWrap x n ∧ Apart x n (W N m) (stack + N + 8)

/-- A place the `put`s keep: read, apart from the `Mem`'s header and the registry, outside its blocks. -/
def Kp (m : MachineData) (x : BitVec 64) (n : Nat) : Prop :=
  Rd m x n ∧ Apart x n (MOf m) 144 ∧ Apart x n base size ∧ ∀ q, InRange x n q → ¬InMem m.dmem (MOf m) q

/-- The pop succeeds at stream `i`, the `put`s are defined and succeed: see the module doc. -/
structure Fits (m : MachineData) (i : Nat) : Prop where
  found : Found m i
  adv : Rd m (AOf m) 40
  wit : Rd m (wP m) (48 * (wL m).toNat)
  wlt : (wP m).toNat + 48 * (wL m).toNat < 2 ^ 64
  aw : Apart (AOf m) 40 (wP m) (48 * (wL m).toNat)
  names : ∀ i' ≤ i, nameL m i' = nL m → 0 < (nL m).toNat →
    Rd m (nameP m i') (nL m).toNat ∧ Apart (nameP m i') (nL m).toNat (nP m) (nL m).toNat
  tgt : 0 < (nL m).toNat → Rd m (nP m) (nL m).toNat
  xlt : i < (xL m).toNat
  clt : (cnt m i).toNat < (eL m i).toNat
  dl : (dL m i).toNat = lOf m
  sl : Kp m (slot m i) 8
  en : Rd m (ee m i) 24
  data : 0 < lOf m → Kp m (dP m i) (16 * lOf m)
  sa : Apart (slot m i) 8 (AOf m) 40
  sw : Apart (slot m i) 8 (ent m i) 48
  se : Apart (slot m i) 8 (ee m i) 24
  sd : 0 < lOf m → Apart (slot m i) 8 (dP m i) (16 * lOf m)
  ae : Apart (AOf m) 40 (ee m i) 24
  we : Apart (ent m i) 48 (ee m i) 24
  ok : (R0 m i).isSome

/-- The precondition: `n = N` bytes of stack, the `Mem`'s facts (`MemAt`), the pop and the `put`s succeed. -/
structure Pre (m : MachineData) : Prop where
  mem : MemAt N m (MOf m)
  fits : ∃ i, Fits m i

/-- The extra writes: the window and the counter. -/
def X (m : MachineData) (i : Nat) (q : BitVec 64) : Prop := WinN N m q ∨ InRange (slot m i) 8 q

/-- The postcondition: see the module doc. -/
def Post (m m' : MachineData) : Prop :=
  (∀ i, Found m i → ∀ mw, R0 m i = some mw →
    reg m' .rax = 0 ∧ MemEff m.dmem m'.dmem (MOf m) (X m i) mw ∧ word m'.dmem (slot m i) = cnt m i + 1#64) ∧
  Regs m m'

/-- The frame (the walks' region 0, 136 bytes): `put`'s return slot, the pushes, the return address. -/
def B (m : MachineData) : BitVec 64 := R 128 m

/-- The pushes `put_witness` restores and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(80, reg m .rbx), (88, reg m .r12), (96, reg m .r13), (104, reg m .r14), (112, reg m .r15), (120, reg m .rbp),
    (128, word m.dmem (rspOf m))]

variable [XHostV]

/-- What every cut keeps: RSP, the frame's words, DF. -/
structure Fr (m : MachineData) (st : MachineState) : Prop where
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  words : WordsAt st.data.dmem (B m) (ws m)
  df : st.data.df = m.df

/-- The search's registers: the arguments, `witness`, its end. -/
structure SR (m : MachineData) (st : MachineState) : Prop where
  rax : reg st.data .rax = wP m + BitVec.ofNat 64 (48 * (wL m).toNat)
  rbx : reg st.data .rbx = nL m
  r8 : reg st.data .r8 = wP m
  r9 : reg st.data .r9 = reg m .r9
  r10 : reg st.data .r10 = wL m
  r12 : reg st.data .r12 = BitVec.ofNat 64 (bOf m)
  r13 : reg st.data .r13 = MOf m
  r14 : reg st.data .r14 = AOf m
  r15 : reg st.data .r15 = nP m

/-- The search's memory: changed only in the window. -/
structure SM (m : MachineData) (st : MachineState) : Prop where
  fr : SameOutside m.dmem st.data.dmem (WinN N m)
  kp : Kept m.dmem st.data.dmem

/-- The outer search loop's head at stream `i'`, at most the stream `i` found. -/
structure H22 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) (i' : Nat) : Prop where
  pc : st.pc = Host.addrOf (k + 22)
  fr : Fr m st
  sr : SR m st
  sm : SM m st
  rcx : reg st.data .rcx = ent m i'
  rbp : reg st.data .rbp = BitVec.ofNat 64 i'
  le : i' ≤ i

/-- The name comparison's head at stream `i'`, `j` bytes equal. -/
structure H27 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) (i' j : Nat) : Prop where
  pc : st.pc = Host.addrOf (k + 27)
  fr : Fr m st
  sr : SR m st
  sm : SM m st
  rcx : reg st.data .rcx = ent m i'
  rbp : reg st.data .rbp = BitVec.ofNat 64 i'
  le : i' ≤ i
  rdx : reg st.data .rdx = nameP m i'
  rsi : reg st.data .rsi = BitVec.ofNat 64 j
  jle : j ≤ (nL m).toNat
  len : nameL m i' = nL m
  eq : ∀ j' < j, wordN m.dmem (nameP m i' + BitVec.ofNat 64 j') 1 = wordN m.dmem (nP m + BitVec.ofNat 64 j') 1

/-- The match, at the stream found. -/
structure H42 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 42)
  fr : Fr m st
  sr : SR m st
  sm : SM m st
  rbp : reg st.data .rbp = BitVec.ofNat 64 i

/-- The `put` loop's head with `j` values written. -/
structure H65 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) (j : Nat) : Prop where
  pc : st.pc = Host.addrOf (k + 65)
  fr : Fr m st
  rbx : reg st.data .rbx = 0#64
  rcx : reg st.data .rcx = vA m i j
  r12 : reg st.data .r12 = BitVec.ofNat 64 ((bOf m + j) % 2 ^ 32)
  r13 : reg st.data .r13 = MOf m
  r14 : reg st.data .r14 = BitVec.ofNat 64 (16 * (lOf m - j))
  le : j ≤ lOf m
  cnt : word st.data.dmem (slot m i) = cnt m i + 1#64
  eff : ∃ mw, putsF (fOf m i) (memOf m.dmem (MOf m)) j = some mw ∧ MemEff m.dmem st.data.dmem (MOf m) (X m i) mw

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

end

end

end X86.Pilot.PWit
