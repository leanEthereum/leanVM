module

public import X86.Pilot.EqSumsS189
public import X86.Pilot.EqSumsS204
public import X86.Pilot.EqSumsZero

/-!
# `multilinear::eq_sums`: the contract

`spec`: `EqSumsIface.spec_of` over the steps: the entry and both calls of `eq_table`, `rows`, the `DIV`s, the slots'
`malloc`, `dispatch` over `New_call_39`, the sums' `malloc` and `memset`, the combine loop (a block's header, the XOR
loop's turn with `free(ps b)`, the next block), or with no column the skip loop, the three frees, the output and the
return.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DispatchAlloc
open X86.Code.F.Multilinear_eq_sums

@[expose] public section

variable [XHost] [AllocModel]

/-- **`eq_sums`' contract**, given `eq_table`'s, `malloc`'s, `free`'s, `dispatch`'s (allocating families),
`New_call_39`'s with the registry's effect and `memset`'s. -/
theorem spec {D k : Nat} (hp : Placed code k) (heq : Spec (Labels.label eqL) (EqTab.Pre D) (EqTab.Post D))
    (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)) (hd : ADispatchSpec D)
    (h39 : Spec (Labels.label EqSumsWalks.taskL) NC39Model.Pre PostR39)
    (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hfree : Spec (Labels.label "free") FreePre FreePost) :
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
      z134 := z134Ok hp
      z181 := z181Ok hp
      z221 := z221Ok hp
      s122 := s122Ok hp
      s134 := s134Ok hp hms
      s142 := s142Ok hp
      s152 := s152Ok hp
      s162 := s162Ok hp hfree
      s180 := s180Ok hp
      s184 := s184Ok hp hfree
      s189 := s189Ok hp hfree
      s199 := s199Ok hp hfree
      s204 := s204Ok hp }

end

end X86.Pilot.EqSums
