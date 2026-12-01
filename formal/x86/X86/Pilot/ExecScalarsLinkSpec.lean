module

public import X86.Pilot.ExecScalarsMemSpec

/-!
# `cpu::execute::execute_scalars`: the link's callees in the model's terms

At a call from the loop with the `Mem` at `M` (`MemCallAt`), each callee's effect a `MemEff` with its window:
`Mem::at(c)` (`AtSpec`: the pages grown to `c`, the model's `ensure`, RAX cell `c`'s address), `WordMap::get_or_insert`
on the links (`GoiSpec`: RAX the value, the model's `mgoi`), `RawVec<(u32, u32)>::grow_one` on the chains or the
edges when full (`GrowPSpec`: the decoded `Mem` kept, room for one more). Hypotheses of the link's steps, to be
discharged from the proved contracts (`ExecAt`, `GetOrInsert`, `GrowOne`).
-/

namespace X86.Pilot.ExecScalarsLink

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec

@[expose] public section

/-- `Mem::at`. -/
def atL : Label := "_RNvMs6_NtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu7executeNtB5_3Mem2at"
/-- `WordMap::get_or_insert`. -/
def goiL : Label := "_RNvMNtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu5hintsNtB2_7WordMap13get_or_insert"
/-- `RawVec<(u32, u32)>::grow_one`. -/
def growPL : Label :=
  "_RNvMs7_NtCsaWpKMZoDXGk_5alloc7raw_vecINtB5_6RawVecTmmEE8grow_oneCs6aX68PUoJQI_19stable_lean_vm_core"

variable [AllocModel]

/-- `Mem::at(&mut self = RDI, c = ESI)`, the cell a `u32`. -/
def AtPre (m : MachineData) : Prop := MemCallAt m (reg m .rdi) ∧ (reg m .rsi).toNat < 2 ^ 32

/-- The pages grown to the cell (`ensure`), RAX its address. -/
def AtPost (m m' : MachineData) : Prop :=
  MemEff m.dmem m'.dmem (reg m .rdi) (Win m) ((memOf m.dmem (reg m .rdi)).ensure (reg m .rsi).toNat) ∧
    (reg m .rsi).toNat / 65536 < lenAt m'.dmem (reg m .rdi) ∧
    reg m' .rax = cellAddr m'.dmem (reg m .rdi) (reg m .rsi).toNat ∧ Regs m m'

/-- **`Mem::at`'s contract** in the model's terms. -/
def AtSpec [XHostV] : Prop := Spec (Labels.label atL) AtPre AtPost

/-- `get_or_insert(&mut self.links = RDI, key = RSI, v = RDX)` on the `Mem` at `M`, `RDI = M + 24`: the key and the
value `u32`s, the links' length within `get_or_insert`'s bound, zero while the map has no slots. -/
def GoiPre (m : MachineData) : Prop :=
  ∃ M, reg m .rdi = at' M 24 ∧ MemCallAt m M ∧ (reg m .rsi).toNat < 2 ^ 32 ∧ (reg m .rdx).toNat < 2 ^ 32 ∧
    (memOf m.dmem M).links.2.2 < 2 ^ 37 ∧ ((memOf m.dmem M).links.2.1 = 0 → (memOf m.dmem M).links.2.2 = 0)

/-- The model's `mgoi`: RAX its value, the links its map. -/
def GoiPost (m m' : MachineData) : Prop :=
  ∀ M, reg m .rdi = at' M 24 → MemCallAt m M →
    (reg m' .rax).toNat = (mgoi (memOf m.dmem M).links (reg m .rsi) (reg m .rdx).toNat).1 ∧
    MemEff m.dmem m'.dmem M (Win m)
      { memOf m.dmem M with links := (mgoi (memOf m.dmem M).links (reg m .rsi) (reg m .rdx).toNat).2 } ∧
    Regs m m'

/-- **`get_or_insert`'s contract** on the links, in the model's terms. -/
def GoiSpec [XHostV] : Prop := Spec (Labels.label goiL) GoiPre GoiPost

/-- `grow_one(&mut self.chains or self.edges = RDI)` on the `Mem` at `M`, the vector full, its capacity a `u32`. -/
def GrowPPre (m : MachineData) : Prop :=
  ∃ M o, (o = 56 ∨ o = 80) ∧ reg m .rdi = at' M o ∧ MemCallAt m M ∧
    lenAt m.dmem (at' M o) = capAt m.dmem (at' M o) ∧ capAt m.dmem (at' M o) < 2 ^ 32

/-- The decoded `Mem` kept, room for one more. -/
def GrowPPost (m m' : MachineData) : Prop :=
  ∀ M o, (o = 56 ∨ o = 80) → reg m .rdi = at' M o → MemCallAt m M →
    MemEff m.dmem m'.dmem M (Win m) (memOf m.dmem M) ∧ lenAt m'.dmem (at' M o) < capAt m'.dmem (at' M o) ∧
      Regs m m'

/-- **`grow_one`'s contract** on the chains or the edges, in the model's terms. -/
def GrowPSpec [XHostV] : Prop := Spec (Labels.label growPL) GrowPPre GrowPPost

end

end X86.Pilot.ExecScalarsLink
