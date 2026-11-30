module

public import X86.Auto.MCFindFirstP
public import X86.Pilot.RustAllocNN
public import X86.Code.Placed

/-!
# `Stable_parallel_map_collect_0e1715cd` in the program, over a predicate of the entry

`X86.Auto.MCFindFirst.specP` at its address, as `X86.Pilot.mapCollectFindFirstI` is for `MCFindFirst.specI`:
`dispatch`'s single-thread contract proved of the code (`dispatchSpecI_of`, `144 ≤ D`), the allocator libc's. The
caller's predicate `Pw` carries what the grind task's contract needs beyond `MCPreI` (its own entry's facts).
-/

namespace X86.Pilot

@[expose] public section

open X86.Auto X86.Auto.MCFindFirst in
/-- **`map_collect` (`0e1715cd`, `find_first`'s slots) on one thread** over a predicate `Pw` of the entry. -/
theorem mapCollectFindFirstP [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hx : X86.Sym.ExtFs) {D S : Nat} (hD : 144 ≤ D) {ro : MachineData → List (BitVec 64 × Nat)}
    {Rd R : MachineData → Nat → DataMem → BitVec 64 → Prop}
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < 16, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      R m i d a → R m i d' a)
    (hloc : ∀ d i (dd dd' : DataMem) a,
      (∀ j < 16, dd'.get? (a + BitVec.ofNat 64 j) = dd.get? (a + BitVec.ofNat 64 j)) → Rd d i dd a → Rd d i dd' a)
    {Pw : MachineData → Prop} (hP : ∀ m, Pw m → MCPreI W (SlotsFam.std S 16 32 task ro Rd R) D m)
    (hT : ∀ m, Pw m → ∀ d G, SD (SlotsFam.std S 16 32 task ro Rd R) W.fsz (D + S) m d G →
      DispatchKit.Tasks (slotsF S 16 32 (ro m) Rd) d)
    (hRd : ∀ m, Pw m → ∀ d G, SD (SlotsFam.std S 16 32 task ro Rd R) W.fsz (D + S) m d G →
      ∀ i dd a, Rd d i dd a → R m i dd a) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_map_collect_0e1715cd.offset) Pw (MCPostL 16 8 80 (D + S) R) :=
  specP (X86.Code.F.Stable_parallel_map_collect_0e1715cd.placed h) hx (DispatchKit.dispatchSpecI_of h hlibc hD) hR hloc
    hP hT hRd
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h)
      X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) hlibc.mallocOk hlibc.posixMemalignOk))

end

end X86.Pilot
