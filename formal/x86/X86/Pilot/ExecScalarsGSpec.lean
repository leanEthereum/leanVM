module

public import X86.Pilot.ExecScalarsMemSpec

/-!
# `cpu::execute::execute_scalars`: `GPow::extend`'s contract in the model's terms

The loop's `grow_to(max(pc + 2, fp))` calls `GPow::extend(&mut g = RDI, upto = RSI)` when `upto` is not below the
powers' length (the word at `g + 16`). Its effect (`GEff`), as `MemEff` for the `Mem`: the decoded `GPow` the model's
`S.grow`, its invariant, its blocks apart from each other, from the registry and live, data memory kept outside its
88 header bytes, its blocks, the callee's window, fresh bytes and the registry; its new blocks made of its old blocks'
bytes and fresh ones; every other live block still live. `GrowSpec` (the call) and `GrowSkip` (`grow` is the
identity below the length) are hypotheses of the fetch, to be discharged from `GPow::extend`'s register-level contract
(`GPowX.spec`) once the `GPow`'s representation is instantiated.
-/

namespace X86.Pilot.ExecScalarsGSpec

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemSpec

@[expose] public section

/-- `GPow::extend`. -/
def extL : Label := "_RNvMs_NtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu5hintsNtB4_4GPow6extend"

variable [AllocModel] {S : Sem}

/-- A byte of the `GPow`'s blocks. -/
def InG (GR : GRep S) (d : DataMem) (g q : BitVec 64) : Prop := ∃ b ∈ GR.blk d g, InRange b.1 b.2 q

/-- The `GPow`'s invariant at `g` beyond `GR.ok`: its blocks apart, mapped, not wrapping, apart from the registry and
from its header, live with their sizes. -/
structure GInv (GR : GRep S) (d : DataMem) (g : BitVec 64) : Prop where
  ok : GR.ok d g
  apart : apartL (GR.blk d g)
  gh : ∀ b ∈ GR.blk d g, b.2 ≠ 0 → Apart b.1 b.2 base size
  hdr : ∀ b ∈ GR.blk d g, b.2 ≠ 0 → Apart b.1 b.2 g 88
  live : ∀ b ∈ GR.blk d g, b.2 ≠ 0 → live d b.1 = some b.2

/-- What a `GPow` callee may assume at its entry with the `GPow` at `g`: its window, the invariant, the header mapped,
not wrapping, apart from the window and the registry, the blocks apart from the window, RSP 8 above a multiple of 16.
-/
structure GCallAt (GR : GRep S) (m : MachineData) (g : BitVec 64) : Prop where
  stk : Stk (cStk - 8) m
  inv : GInv GR m.dmem g
  hMap : Mapped m.dmem g 88
  hNw : NoWrap g 88
  hW : Apart g 88 (W (cStk - 8) m) (stack + cStk)
  hG : Apart g 88 base size
  win : ∀ b ∈ GR.blk m.dmem g, b.2 ≠ 0 → Apart b.1 b.2 (W (cStk - 8) m) (stack + cStk)
  al : (rspOf m).toNat % 16 = 8

/-- **A `GPow` callee's effect** from `d` to `d'` on the `GPow` at `g`, writing also within `X`. -/
structure GEff (GR : GRep S) (d d' : DataMem) (g : BitVec 64) (X : BitVec 64 → Prop) (gw : S.G) : Prop where
  dec : GR.dec d' g = gw
  inv : GInv GR d' g
  same : SameOutside d d' fun q => InRange g 88 q ∨ InG GR d g q ∨ X q ∨ d.get? q = none ∨ InRange base size q
  new : ∀ b ∈ GR.blk d' g, ∀ i < b.2, InG GR d g (b.1 + BitVec.ofNat 64 i) ∨ d.get? (b.1 + BitVec.ofNat 64 i) = none
  live : ∀ q n, 0 < n → live d q = some n → Mapped d q n → (∀ i < n, ¬InG GR d g (q + BitVec.ofNat 64 i)) →
    live d' q = some n
  kept : KeptOut d d' (InG GR d g)

/-- `GPow::extend(&mut g = RDI, upto = RSI)`, `upto < 2^30` (else its assertion). -/
def GrowPre (GR : GRep S) (m : MachineData) : Prop := GCallAt GR m (reg m .rdi) ∧ (reg m .rsi).toNat < 2 ^ 30

/-- The model's `grow`. -/
def GrowPost (GR : GRep S) (m m' : MachineData) : Prop :=
  GEff GR m.dmem m'.dmem (reg m .rdi) (Win m) (S.grow (GR.dec m.dmem (reg m .rdi)) (reg m .rsi).toNat) ∧ Regs m m'

/-- **`GPow::extend`'s contract**, a hypothesis of the fetch. -/
def GrowSpec [XHost] (GR : GRep S) : Prop := Spec (Labels.label extL) (GrowPre GR) (GrowPost GR)

/-- **`grow_to` below the length is the identity**: the model's `grow` keeps a `GPow` whose powers' length (the word
at `g + 16`) exceeds the index. -/
def GrowSkip (GR : GRep S) : Prop :=
  ∀ d g n, GR.ok d g → n < (word d (at' g 16)).toNat → S.grow (GR.dec d g) n = GR.dec d g

end

end X86.Pilot.ExecScalarsGSpec
