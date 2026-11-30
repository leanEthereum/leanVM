module

public import X86.Pilot.EqSumsS152

/-!
# `multilinear::eq_sums`: the contract

`spec`: `EqSumsIface.spec_of` over the proved steps (the entry and both calls of `eq_table`, `rows`, the `DIV`s, the
slots' `malloc`, `dispatch` over `New_call_39`, the sums' `malloc` and `memset`, the combine loop's entry and a
block's header), given the steps not yet proved (`Rest`: the XOR loop's turn with `free(ps b)`, the combine loop's
next block, the three frees, the exit).
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DispatchAlloc
open X86.Code.F.Multilinear_eq_sums

@[expose] public section

variable [XHost] [AllocModel]

/-- **The steps not yet proved.** -/
structure Rest (D k : Nat) : Prop where
  s162 : S162 D k
  s180 : S180 D k
  s184 : S184 D k
  s189 : S189 D k
  s199 : S199 D k
  s204 : S204 D k

/-- **`eq_sums`' contract**, given `eq_table`'s, `malloc`'s, `dispatch`'s (allocating families), `New_call_39`'s with
the registry's effect, `memset`'s and the steps not yet proved. -/
theorem spec {D k : Nat} (hp : Placed code k) (heq : Spec (Labels.label eqL) (EqTab.Pre D) (EqTab.Post D))
    (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)) (hd : ADispatchSpec D)
    (h39 : Spec (Labels.label EqSumsWalks.taskL) NC39Model.Pre PostR39)
    (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post) (hr : Rest D k) :
    Spec (Host.addrOf k) (Pre D) (Post D) :=
  spec_of
    { entry := entryOk hp heq
      s21 := s21Ok hp heq
      s28 := s28Ok hp
      s61 := s61Ok hp
      s66 := s66Ok hp
      s81 := s81Ok hp hmal
      s84 := s84Ok hp
      s88 := s88Ok hp hd h39
      s102 := s102Ok hp hmal
      s122 := s122Ok hp
      s134 := s134Ok hp hms
      s142 := s142Ok hp
      s152 := s152Ok hp
      s162 := hr.s162
      s180 := hr.s180
      s184 := hr.s184
      s189 := hr.s189
      s199 := hr.s199
      s204 := hr.s204 }

end

end X86.Pilot.EqSums
