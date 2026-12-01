module

public import X86.Auto.MCFindFirst

/-!
# `map_collect` for `find_first` over a caller's own precondition

`MCFindFirst.specI` takes the family's facts for every entry `MCPreI` allows (`MCW.StdFam`); the grind task's
contract also needs facts of `fold_reduce`'s entry (`bits < 64`, the captures apart), which `MCPreI` at the call does
not state. So the wrapper is run over a predicate `Pw` of the entry: `MCPreI` (`n > 0` in it, `MCPre.npos`) and what
the caller adds, with the tasks' contracts (`hT`) and the items' locality given for the entries in `Pw` only.
-/

namespace X86.Auto.MCFindFirst

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Stable_parallel_map_collect_0e1715cd X86.Pilot
  X86.Pilot.DispatchKit

@[expose] public section

/-- **`map_collect` (`0e1715cd`) on one thread over a predicate `Pw` of the entry.** -/
theorem specP [XHostV] [AllocModel] {k D S : Nat} {ro : MachineData → List (BitVec 64 × Nat)}
    {Rd R : MachineData → Nat → DataMem → BitVec 64 → Prop} (hp : Placed code k) (hx : ExtFs)
    (hd : DispatchKit.DispatchSpecI D)
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < 16, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      R m i d a → R m i d' a)
    (hloc : ∀ d i (dd dd' : DataMem) a,
      (∀ j < 16, dd'.get? (a + BitVec.ofNat 64 j) = dd.get? (a + BitVec.ofNat 64 j)) → Rd d i dd a → Rd d i dd' a)
    {Pw : MachineData → Prop} (hP : ∀ m, Pw m → MCPreI W (SlotsFam.std S 16 32 task ro Rd R) D m)
    (hT : ∀ m, Pw m → ∀ d G, SD (SlotsFam.std S 16 32 task ro Rd R) W.fsz (D + S) m d G →
      Tasks (slotsF S 16 32 (ro m) Rd) d)
    (hRd : ∀ m, Pw m → ∀ d G, SD (SlotsFam.std S 16 32 task ro Rd R) W.fsz (D + S) m d G →
      ∀ i dd a, Rd d i dd a → R m i dd a)
    (hra : Spec (Labels.label W.alloc) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post)) :
    Spec (Host.addrOf k) Pw (MCPostL 16 8 80 (D + S) R) :=
  MCW.specI (Q := SlotsFam.std S 16 32 task ro Rd R) hp hx ok (SlotsFam.std_laws hR) hd hP
    (fun m h => SlotsFam.std_ok (hT m h) hloc (hRd m h)) (fun h => nomatch h) (fun _ => hra)

end

end X86.Auto.MCFindFirst
