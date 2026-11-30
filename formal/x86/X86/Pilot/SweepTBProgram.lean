module

public import X86.Pilot.SweepFTProgram
public import X86.Pilot.SpecExtendLvProgram
public import X86.Pilot.ToBytesAssembly
public import X86.Pilot.ToBytesEntry
public import X86.Pilot.ToBytesSteps
public import X86.Pilot.ToBytesMAll
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.Program
public import X86.Code.F.To_bytes
public import X86.Pilot.SdTail

/-!
# Sweep TB in the program

`AggregateProof::to_bytes` (`To_bytes`): `toBytesOfParts`, its
contract at its address from the entry step and the phase's steps (`ToBytes.spec_of_parts`), both `spec_extend`
copies discharged, libc's allocator succeeding. `toBytesLv`: with every registry entry at a byte of data memory at the
entry kept; `toBytes'`: without; both given `Sd.TopOk` (no live block ends at the top of the address space).
-/

namespace X86.Pilot

@[expose] public section

/-- `aggregation::proof::AggregateProof::to_bytes`: its contract at its address in the program from the entry step
and the phase's steps, libc's allocator succeeding. -/
theorem toBytesOfParts [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hentry : ∀ m, ToBytes.Pre m → Eventually (stepX) (fun st => ToBytes.A28 X86.Code.F.To_bytes.offset m 0 st ∨
      ToBytes.A38 X86.Code.F.To_bytes.offset m st) ⟨m, Host.addrOf X86.Code.F.To_bytes.offset⟩)
    (hph : ToBytes.PSteps X86.Code.F.To_bytes.offset) :
    Spec (Host.addrOf X86.Code.F.To_bytes.offset) ToBytes.Pre ToBytes.PostT :=
  ToBytes.spec_of_parts (X86.Code.F.To_bytes.placed h)
    (Spec.at_entry (X86.Code.F.Spec_extend.placed h) X86.Code.F.Spec_extend.entry_at (specExtendLv h hlibc))
    (Spec.at_entry (X86.Code.F.Spec_extend_3.placed h) X86.Code.F.Spec_extend_3.entry_at (specExtend3Lv h hlibc))
    hentry hph

/-- `aggregation::proof::AggregateProof::to_bytes`: its contract at its address in the program from the phase's steps,
the entry proved (`ToBytes.entry`), libc's allocator succeeding. -/
theorem toBytesOfPSteps [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hph : ToBytes.PSteps X86.Code.F.To_bytes.offset) :
    Spec (Host.addrOf X86.Code.F.To_bytes.offset) ToBytes.Pre ToBytes.PostT :=
  toBytesOfParts h hlibc (fun _ hpre => ToBytes.entry (X86.Code.F.To_bytes.placed h) hlibc hpre) hph

/-- `aggregation::proof::AggregateProof::to_bytes`: its contract at its address in the program, every callee
discharged (`spec_extend`, `grow_one`, `memmove`, `__rust_alloc`, libc's allocator succeeding), given a live block's
end below `2 ^ 64` (`ToBytes.LiveTop`, for `memmove`) and the levels' collection and compaction steps (`col`,
`cmp`). -/
theorem toBytesOfColCmp [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (htop : ToBytes.LiveTop)
    (hcol : ∀ m, ToBytes.Pre m → ∀ p c q l nb i st, ToBytes.A382 X86.Code.F.To_bytes.offset m p c q l nb i st →
      Eventually (stepX) (fun st' => ToBytes.A382 X86.Code.F.To_bytes.offset m p c q l nb (i + 1) st' ∨
        ToBytes.A411 X86.Code.F.To_bytes.offset m p c q l nb 0 st' ∨
        ToBytes.A430 X86.Code.F.To_bytes.offset m p c q l nb 0 st') st)
    (hcmp : ∀ m, ToBytes.Pre m → ∀ p c q l nb r st, ToBytes.A485 X86.Code.F.To_bytes.offset m p c q l nb r st →
      Eventually (stepX) (fun st' => ToBytes.A485 X86.Code.F.To_bytes.offset m p c q l nb (r + 1) st' ∨
        ToBytes.A430 X86.Code.F.To_bytes.offset m p c q l nb 0 st') st) :
    Spec (Host.addrOf X86.Code.F.To_bytes.offset) ToBytes.Pre ToBytes.PostT :=
  toBytesOfPSteps h hlibc (ToBytes.pstepsOf (X86.Code.F.To_bytes.placed h) hlibc
    (Spec.at_entry (X86.Code.F.Spec_extend_3.placed h) X86.Code.F.Spec_extend_3.entry_at (specExtend3Lv h hlibc))
    (Spec.at_entry (X86.Code.F.Grow_one_23.placed h) X86.Code.F.Grow_one_23.entry_at (GrowNN.growOne_24 h hlibc))
    (Spec.at_entry (X86.Code.F.Memmove.placed h) X86.Code.F.Memmove.entry_at (memmove h))
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at (rustAllocNN h hlibc))
    htop hcol hcmp)

/-- `aggregation::proof::AggregateProof::to_bytes`: its contract at its address in the program with every registry
entry at a byte of data memory at the entry kept, every step and callee proved, given a live block's end below
`2 ^ 64` (`ToBytes.LiveTop`: `memmove`'s precondition asks the moved slice's end be an address). -/
theorem toBytesLvOfTop [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (htop : ToBytes.LiveTop) :
    Spec (Host.addrOf X86.Code.F.To_bytes.offset) ToBytes.Pre
      (fun m m' => ToBytes.Post m m' ∧
        ∀ q, (m.dmem.get? q).isSome → AllocModel.live m'.dmem q = AllocModel.live m.dmem q) :=
  toBytesOfColCmp h hlibc htop (fun _ hpre => ToBytes.col (X86.Code.F.To_bytes.placed h) hpre)
    (fun _ hpre => ToBytes.cmp (X86.Code.F.To_bytes.placed h) hpre)

/-- `aggregation::proof::AggregateProof::to_bytes`: its contract at its address in the program, given
`ToBytes.LiveTop`. -/
theorem toBytes [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) (htop : ToBytes.LiveTop) :
    Spec (Host.addrOf X86.Code.F.To_bytes.offset) ToBytes.Pre ToBytes.Post :=
  (toBytesLvOfTop h hlibc htop).post fun _ _ _ h => h.1

/-- `ToBytes.LiveTop` from the allocator top bound. -/
theorem liveTop_of [AllocModel] (htop : Sd.TopOk) : ToBytes.LiveTop := fun d q n h _ => htop d q n h

/-- **`aggregation::proof::AggregateProof::to_bytes`** with the registry kept: its contract at its address in the
program, every step and callee proved (`spec_extend`, `grow_one`, `memmove`, `__rust_alloc`, libc's allocator
succeeding), every registry entry at a byte of data memory at the entry as it was, given that no live block ends at the
top of the address space (`Sd.TopOk`). -/
theorem toBytesLv [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) (htop : Sd.TopOk) :
    Spec (Host.addrOf X86.Code.F.To_bytes.offset) ToBytes.Pre
      (fun m m' => ToBytes.Post m m' ∧
        ∀ q, (m.dmem.get? q).isSome → AllocModel.live m'.dmem q = AllocModel.live m.dmem q) :=
  toBytesLvOfTop h hlibc (liveTop_of htop)

/-- **`aggregation::proof::AggregateProof::to_bytes`**: its contract at its address in the program, given
`Sd.TopOk`. -/
theorem toBytes' [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) (htop : Sd.TopOk) :
    Spec (Host.addrOf X86.Code.F.To_bytes.offset) ToBytes.Pre ToBytes.Post :=
  toBytes h hlibc (liveTop_of htop)

end

end X86.Pilot
