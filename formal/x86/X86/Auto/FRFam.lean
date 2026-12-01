module

public import X86.Auto.MCFindFirstP
public import X86.Pilot.FoldReduceSlots
public import X86.Pilot.FRIt

/-!
# `fold_reduce` for `find_first`: `map_collect`'s entry and its task family

`map_collect`'s entry `m` is reached from `fold_reduce`'s entry `m0` (`Lk`): RSP at `B0`, the header at 40, the
closure's source at 64 (its words `&n`, `&blocks`, `&captures` at 72, 80, 88), the frame's slots `n`, the captures'
pointer and `blocks` at 16, 24, 32. The wrapper's read-only ranges `roP m` are read off `m` alone; `ro_eq` says they
are the frame's slots and the entry's inputs. The family's items are `Rd` (from `dispatch`'s entry) and `R` (from
`m`), both `ItP`: block `i`'s first hit over the predicate the captures at `p` give.
-/

namespace X86.Auto.FR

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.DispatchKit X86.Pilot.FoldReduce
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)

@[expose] public section

section
variable [XHostV]

/-- The captures' ranges from the pointer `p` over the memory `dm`. -/
def capsP (dm : DataMem) (p : BitVec 64) : List (BitVec 64 × Nat) :=
  [(p, 16), (word dm p, 32), (word dm (p + BitVec.ofNat 64 8), 8), (word dm (word dm p + BitVec.ofNat 64 8), 8),
    (word dm (word dm p + BitVec.ofNat 64 16), 8), (word dm (word dm p + BitVec.ofNat 64 24), 1)]

/-- The inputs over `dm` and the captures' pointer `p`. -/
def insP (dm : DataMem) (p : BitVec 64) : List (BitVec 64 × Nat) :=
  capsP dm p ++ [(word dm (word dm p), 200), (tbl rcL, 192), (tbl m0L, 32), (tbl m1L, 32)]

theorem insP_eq (m : MachineData) : insP m.dmem (pE m) = insE m := rfl

/-- The predicate over the captures at `p`. -/
def predP (dm : DataMem) (p : BitVec 64) (i : Nat) : Prop :=
  predV (lanesAt dm (word dm (word dm p))) (word dm (word dm (word dm p + BitVec.ofNat 64 8))).toNat
    (word dm (word dm (p + BitVec.ofNat 64 8))) (word dm (word dm (word dm p + BitVec.ofNat 64 16)))
    (wordN dm (word dm (word dm p + BitVec.ofNat 64 24)) 1).toNat i

omit [XHostV] in
theorem predP_eq (m : MachineData) (i : Nat) : predP m.dmem (pE m) i = predE m i := rfl

/-- Block `b`'s slot: the first hit of block `b` of `n`'s `nbk` blocks over the predicate the captures at `p` give. -/
noncomputable def ItP (dm : DataMem) (p : BitVec 64) (n nbk b : Nat) (dd : DataMem) (a : BitVec 64) : Prop :=
  open Classical in
  Enc (firstIn (fun i => decide (predP dm p i)) (blockAt n nbk b) (blockAt n nbk (b + 1))) (word dd a)
    (word dd (a + BitVec.ofNat 64 8))

end

/-- The wrapper's read-only ranges, read off its entry: the closure's source, the frame's three slots, the
captures. -/
def roP [XHostV] (m : MachineData) : List (BitVec 64 × Nat) :=
  [(reg m .rdx, 32), (rspOf m + BitVec.ofNat 64 16, 8), (rspOf m + BitVec.ofNat 64 32, 8),
    (rspOf m + BitVec.ofNat 64 24, 8)] ++ insP m.dmem (word m.dmem (rspOf m + BitVec.ofNat 64 24))

/-- `map_collect`'s items at its entry `m`: from the frame's slots `n`, `blocks` and the captures' pointer. -/
noncomputable def RP [XHostV] (m : MachineData) (i : Nat) (dd : DataMem) (a : BitVec 64) : Prop :=
  ItP m.dmem (word m.dmem (rspOf m + BitVec.ofNat 64 24)) (word m.dmem (rspOf m + BitVec.ofNat 64 16)).toNat
    (word m.dmem (rspOf m + BitVec.ofNat 64 32)).toNat i dd a

/-- `dispatch`'s items from its entry `d`: the closure's slots at `dataOf d`. -/
noncomputable def RdP [XHostV] (d : MachineData) (i : Nat) (dd : DataMem) (a : BitVec 64) : Prop :=
  ItP d.dmem (word d.dmem (word d.dmem (dataOf d + BitVec.ofNat 64 24)))
    (word d.dmem (word d.dmem (dataOf d + BitVec.ofNat 64 8))).toNat
    (word d.dmem (word d.dmem (dataOf d + BitVec.ofNat 64 16))).toNat i dd a

/-- The family. -/
noncomputable abbrev Q [XHostV] (S : Nat) : SlotsFam := SlotsFam.std S 16 32 MCFindFirst.task roP RdP RP

section
variable [XHostV] [AllocModel]

/-- **`map_collect`'s entry** from `fold_reduce`'s: registers, the closure's words, the frame's slots, memory
changed only in the frame and the allocator's window. -/
structure Lk (D : Nat) (m0 m : MachineData) : Prop where
  rsp : rspOf m = B0 m0
  rdi : reg m .rdi = B0 m0 + BitVec.ofNat 64 40
  rsi : reg m .rsi = BitVec.ofNat 64 (nb m0)
  rdx : reg m .rdx = B0 m0 + BitVec.ofNat 64 64
  c8 : word m.dmem (B0 m0 + BitVec.ofNat 64 72) = B0 m0 + BitVec.ofNat 64 16
  c16 : word m.dmem (B0 m0 + BitVec.ofNat 64 80) = B0 m0 + BitVec.ofNat 64 32
  c24 : word m.dmem (B0 m0 + BitVec.ofNat 64 88) = B0 m0 + BitVec.ofNat 64 24
  w16 : word m.dmem (B0 m0 + BitVec.ofNat 64 16) = BitVec.ofNat 64 (nE m0)
  w24 : word m.dmem (B0 m0 + BitVec.ofNat 64 24) = pE m0
  w32 : word m.dmem (B0 m0 + BitVec.ofNat 64 32) = BitVec.ofNat 64 (nb m0)
  f : SameOutside m0.dmem m.dmem (Fr D m0)
  kept : Kept m0.dmem m.dmem
  df : m.df = false
  fs : m.regs.fsBase = m0.regs.fsBase

end

end

end X86.Auto.FR
