module

public import X86.Pilot.CovDefs
public import X86.Pilot.CovEntryWalks
public import X86.Cfg.Sim2HeapBridge

/-!
# `coverage::sorted_firsts`: from the entry to the fill loop

`atEntry`: the caller's state at the entry cut `c0`, no heap. `toC16`: the entry's walk to `__rust_alloc(8 n, 8)`, the
block `c16`'s heap range (`At2H.rustAlloc`), `n` positive. `toC21`: `c16`'s walk into the fill loop at `i = 0`.
-/

namespace X86.Pilot.CovEntry

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.Cov

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData}

omit [AllocModel] in
/-- The `rust_alloc` label. -/
abbrev raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"

end

end

end X86.Pilot.CovEntry
