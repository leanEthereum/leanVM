module

public import X86.Auto.MisfitCuts
public import X86.Auto.ViewFn
public import X86.Auto.ViewSpec
public import X86.Pilot.ExecFault
public import X86.Pilot.RustAlloc
public import X86.Pilot.Memcpy

/-!
# `Advice::misfit`: the contract as views

`misfit(&self, name, stream, len) -> Box<Fault>` builds `Fault::Witness(problem)` and boxes it (`crates/stable_prover/
lean_vm_core/src/cpu/execute.rs`). RDI `self` (an `Advice`, read at 8 (`next`'s pointer), 16 (its length), 24
(`witness`'s pointer) and 32 (its length)), RSI:RDX `name`, RCX `stream`'s tag (`Some` is 1), R8 its index `i`, R9D
`len`. The problem is, by `stream`: `None`, `Missing { name }`; `Some(i)`, `witness[i]`'s entries `E` and `n =
next[i]`: `EntryLength { name, entry: n, holds: E[n].len(), wants: len }` if `n < E.len()`, else `Exhausted { name,
needs: n + 1, has: E.len() }`. `name` is `String::from(name)`: a fresh block (`__rust_alloc`, then `memcpy`; dangling
for an empty name). The box is 56 bytes: the `Fault`'s tag (5) in its first four, then the problem in rustc's layout:
a niche in the first `String` field's capacity marks `Missing` (`2^63`) and `Exhausted` (`2^63 + 1`), so `Missing`
and `Exhausted` hold `(cap, ptr, len)` at 16, and `EntryLength` at 8, the fields after.
-/

namespace X86.Auto.Misfit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V

@[expose] public section

section
variable [XHostV] [AllocModel]

def selfP (m : MachineData) : BitVec 64 := reg m .rdi
def nmP (m : MachineData) : BitVec 64 := reg m .rsi
def nmL (m : MachineData) : BitVec 64 := reg m .rdx
def tagV (m : MachineData) : BitVec 64 := reg m .rcx
def idxV (m : MachineData) : BitVec 64 := reg m .r8
def lenV (m : MachineData) : BitVec 64 := (reg m .r9).setWidth 32 |>.setWidth 64
/-- `next`'s block and length, `witness`'s block and length. -/
def nxP (m : MachineData) : BitVec 64 := word m.dmem (selfP m + 8)
def nxL (m : MachineData) : BitVec 64 := word m.dmem (selfP m + 16)
def wtP (m : MachineData) : BitVec 64 := word m.dmem (selfP m + 24)
def wtL (m : MachineData) : BitVec 64 := word m.dmem (selfP m + 32)
/-- `witness[i]`, its entries' block and count, `next[i]`. -/
def sOf (m : MachineData) : BitVec 64 := wtP m + idxV m * 48#64
def eP (m : MachineData) : BitVec 64 := word m.dmem (sOf m + 32#64)
def eL (m : MachineData) : BitVec 64 := word m.dmem (sOf m + 40#64)
def nxI (m : MachineData) : BitVec 64 := word m.dmem (nxP m + idxV m * 8#64)
/-- `E[n].len()`. -/
def holdsV (m : MachineData) : BitVec 64 := word m.dmem (eP m + nxI m * 24#64 + 16#64)

/-- The stream is `Some(i)`. -/
def IsSome (m : MachineData) : Prop := tagV m = 1#64
/-- `n < E.len()`: `EntryLength`. -/
def InEnt (m : MachineData) : Prop := IsSome m ∧ (nxI m).toNat < (eL m).toNat

/-- The callees' window below the frame. -/
def cW : Nat := 40

/-- The cells the entry's heap ranges are: `name`, `witness`, `next`. -/
def H (m : MachineData) : List Rng :=
  [(nmP m, (nmL m).toNat), (wtP m, (wtL m * 48#64).toNat), (nxP m, (nxL m <<< 3).toNat)]

open Classical in
/-- `witness[i]`'s entries, a cell only when `EntryLength` reads them. -/
noncomputable def entsC (m : MachineData) : Rng := if InEnt m then (eP m, (eL m * 24#64).toNat) else (1#64, 0)

/-- The read-only cells: the callees' window below the frame, the entries read. -/
noncomputable def roV (m : MachineData) : List Rng := [(winBase m 136 cW, stack + cW), entsC m]

/-- **The precondition as views**: the frame (with `fault`'s argument slot and the pushes), `self`, the `name`,
`witness` and `next` blocks separated cells, the window below the frame; no trap (the name's length a `usize` of a
slice, `i` in range of both `witness` and `next` for `Some`), `rsp` aligned as at a function's entry. -/
structure PreV (m : MachineData) : Prop where
  sep : Sep m.dmem (entryCells m 136 [(5, 40)] ++ H m) (roV m)
  sp : stack + cW + 136 ≤ (rspOf m).toNat
  df : m.df = false
  al : (rspOf m).toNat % 16 = 8
  nlt : (nmL m).toNat < 2 ^ 63
  wlt : (wtL m).toNat < 2 ^ 58
  nlt' : (nxL m).toNat < 2 ^ 58
  elt : IsSome m → (eL m).toNat < 2 ^ 58
  wi : IsSome m → (idxV m).toNat < (wtL m).toNat
  ni : IsSome m → (idxV m).toNat < (nxL m).toNat

/-- The box's words by the problem (`word` at 8 to 48; the tag's four bytes are 5). -/
def Words (m : MachineData) (d : DataMem) (b P : BitVec 64) : Prop :=
  wordN d b 4 = 5#64 ∧
    (¬ IsSome m → word d (b + 8#64) = 2#64 ^ 63 ∧ word d (b + 16#64) = nmL m ∧ word d (b + 24#64) = P ∧
      word d (b + 32#64) = nmL m) ∧
    (IsSome m → ¬ InEnt m → word d (b + 8#64) = 2#64 ^ 63 + 1#64 ∧ word d (b + 16#64) = nmL m ∧
      word d (b + 24#64) = P ∧ word d (b + 32#64) = nmL m ∧ word d (b + 40#64) = nxI m + 1#64 ∧
      word d (b + 48#64) = eL m) ∧
    (InEnt m → word d (b + 8#64) = nmL m ∧ word d (b + 16#64) = P ∧ word d (b + 24#64) = nmL m ∧
      word d (b + 32#64) = nxI m ∧ word d (b + 40#64) = holdsV m ∧ word d (b + 48#64) = lenV m)

/-- **The postcondition as views**: `box` a fresh 56-byte block holding the `Fault`, its `String` the dangling pointer
(empty `name`) or a fresh block of `name`'s bytes, only the frame below the return slot and the callees' window (and
those blocks) written, `Saved`. -/
structure PostV (m m' : MachineData) : Prop where
  box_ne : reg m' .rax ≠ 0
  box_al : (reg m' .rax).toNat % 16 = 0
  box_fresh : Fresh m.dmem m'.dmem (reg m' .rax) 56
  box_adds : Adds m.dmem m'.dmem (reg m' .rax) 56
  str : ∃ P : BitVec 64, (nmL m = 0#64 → P = 1#64) ∧
    ((nmL m).toNat ≠ 0 → Fresh m.dmem m'.dmem P (nmL m).toNat ∧ Adds m.dmem m'.dmem P (nmL m).toNat ∧
      bytesOf m'.dmem P (nmL m).toNat = bytesOf m.dmem (nmP m) (nmL m).toNat ∧
      Apart P (nmL m).toNat (reg m' .rax) 56) ∧ Words m m'.dmem (reg m' .rax) P
  eff : Eff m.dmem m'.dmem [(winBase m 136 cW, stack + cW + 136)]
  saved : Saved m m'

end

end

end X86.Auto.Misfit
