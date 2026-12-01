module

public import X86.Auto.FRPwLoc
public import X86.Pilot.AutoMCFindFirstProgram

/-!
# `map_collect` for `find_first` over `fold_reduce`'s entry predicate

`MCFindFirst.specP` at `Pw D` with the family's tasks (`hT`, from the grind task's contract) and items (`hRd`).
-/

namespace X86.Pilot

@[expose] public section

open X86.Auto X86.Auto.FR in
/-- **`map_collect` (`0e1715cd`) from `fold_reduce`'s entry**: the slots' items `RP`. -/
theorem mapCollectFR [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {D : Nat} (hD : 192 ≤ D) (hG : Spec (Labels.label MCFindFirst.task) GrindTask.Pre GrindTask.Post) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_map_collect_0e1715cd.offset) (Pw D)
      (MCPostL 16 8 80 (D - 48 + 2928) RP) :=
  MCFindFirst.specP (D := D - 48) (S := 2928) (ro := roP) (Rd := RdP) (R := RP) (Pw := Pw D)
    (X86.Code.F.Stable_parallel_map_collect_0e1715cd.placed h) hlibc.fsKept
    (DispatchKit.dispatchSpecI_of h hlibc (by omega)) (fun _ _ _ _ _ hh => ItP_loc hh)
    (fun _ _ _ _ _ hh => ItP_loc hh) (fun _ h => h.1) (fun _ hp => hT hG hp) (fun _ hp => hRd hp)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h)
      X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) hlibc.mallocOk hlibc.posixMemalignOk))

end

end X86.Pilot
