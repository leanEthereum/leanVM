module

public import X86.Pilot.FromElemLv

/-!
# `<F128 as SpecFromElem>::from_elem`: the registry clause by the capacity

`PostLv` keeps every entry of the registry but the new buffer's when `n ≠ 0`. Since the capacity is at least `n`,
the exception may be stated by the capacity (`PostLv.lvC`): every entry kept but the buffer's when one is allocated.
-/

namespace X86.Pilot.FromElemF128

open X86.Alloc X86.AllocModel

@[expose] public section

variable [AllocModel]

/-- `PostLv`'s registry clause by the capacity: every entry kept but the buffer's when one is allocated. -/
theorem PostLv.lvC {m m' : MachineData} (hq : PostLv m m') :
    ∀ q, (capO m m' ≠ 0 → q ≠ ptrO m m') → (m.dmem.get? q).isSome → live m'.dmem q = live m.dmem q :=
  fun q h1 => hq.2 q fun hn => h1 (by have := hq.1.2.1; omega)

end

end X86.Pilot.FromElemF128
