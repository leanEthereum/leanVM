module

public import X86.Pilot.ToBytes2Push

/-!
# Pilot: `AggregateClaims::to_bytes`

`claims::AggregateClaims::to_bytes`: the empty vector, then for leanXMSS and leanSPHINCS the count as a little-endian
`u64` and the 64-byte pairs (each key copied through the frame), then `0`, or `1` and the 32-byte DA root, each piece
through `spec_extend` and the tag through a push (`grow_one` when full); the vector returned through `out`. The
contract (`spec`): `out` holds `enc m`, the Rust's byte encoding, in a buffer that was not data memory at the entry.
-/

namespace X86.Pilot.ToBytes2

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Cfg X86.Pilot.MallocKit

@[expose] public section

section
variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
theorem len_encC (d : DataMem) (p c : BitVec 64) : (encC d p c).length = 8 + 64 * c.toNat := by
  simp only [encC, le8, List.length_append, List.length_map, List.length_range, bytesOf_length]

end

end

end X86.Pilot.ToBytes2
