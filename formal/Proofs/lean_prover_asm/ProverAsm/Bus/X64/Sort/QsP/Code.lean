module

public import ProverAsm.Bus.X64.Sort.QsP.Checks
public import ProverAsm.Bus.X64.Sort.QsL.Entry

/-!
# `quicksort<(usize, Placement)>`'s code as a Lomuto `quicksort`

`CP`: the ingested code, its jump table, its callees' labels and the walks of `QsP.Walks` with the checks
of `QsP.Checks`.
-/

namespace ProverAsm.Bus.X64.Sort.QsP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Contract.Sort
open ProverX64V3Clmul.Witness.SplitStackClosure1Closure05

set_option Elab.async false

@[expose] public section

/-- The code. -/
def CP : QsL.Code sP where
  code := code
  jt := jumpTable code
  smallL := smallSortLabel
  heapL := heapsortLabel
  m3L := median3Label
  selfL := quicksortLabel
  wE := ⟨wEntry.S0, wEntry.S1, walk_of (B := QsL.entry sP) rfl wEntry, chkELp, chkESmall, regsE1.1, regsE1.2⟩
  wLp := ⟨_, walk_of (B := QsL.lp sP) rfl wLp, chkLp _ wLp⟩
  wM3 := ⟨_, walk_of (B := QsL.m3 sP) rfl wM3, chkM3 _ wM3⟩
  wAn
    | false => ⟨_, walk_of (B := QsL.anC sP false) rfl wAn, chkAn _ wAn⟩
    | true => ⟨_, walk_of (B := QsL.anC sP true) rfl wAnB, chkAnB _ wAnB⟩
  wPc eq r o h := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases eq
    exacts [
      ⟨_, walk_of (B := QsL.pl sP 1 0) rfl wPl0, chkPl0 _ wPl0⟩,
      ⟨_, walk_of (B := QsL.pe sP 1 0) rfl wPe0, chkPe0 _ wPe0⟩,
      ⟨_, walk_of (B := QsL.pl sP 1 24) rfl wPl1, chkPl1 _ wPl1⟩,
      ⟨_, walk_of (B := QsL.pe sP 1 24) rfl wPe1, chkPe1 _ wPe1⟩,
      ⟨_, walk_of (B := QsL.pl sP 2 0) rfl wPlA, chkPlA _ wPlA⟩,
      ⟨_, walk_of (B := QsL.pe sP 2 0) rfl wPeA, chkPeA _ wPeA⟩]
  wT
    | false, false, true => ⟨_, walk_of (B := QsL.ml sP true) rfl wMlS, chkMlS _ wMlS⟩
    | false, false, false => ⟨_, walk_of (B := QsL.ml sP false) rfl wMlA, chkMlA _ wMlA⟩
    | true, false, true => ⟨_, walk_of (B := QsL.me sP true) rfl wMeS, chkMeS _ wMeS⟩
    | true, false, false => ⟨_, walk_of (B := QsL.me sP false) rfl wMeA, chkMeA _ wMeA⟩
    | false, true, true => ⟨_, walk_of (B := QsL.tl sP true) rfl wTlS, chkTlS _ wTlS⟩
    | false, true, false => ⟨_, walk_of (B := QsL.tl sP false) rfl wTlA, chkTlA _ wTlA⟩
    | true, true, true => ⟨_, walk_of (B := QsL.te sP true) rfl wTeS, chkTeS _ wTeS⟩
    | true, true, false => ⟨_, walk_of (B := QsL.te sP false) rfl wTeA, chkTeA _ wTeA⟩
  wFs
    | true => ⟨_, walk_of (B := QsL.fs sP true) rfl wFs0, chkFs0 _ wFs0⟩
    | false => ⟨_, walk_of (B := QsL.fs sP false) rfl wFsA, chkFsA _ wFsA⟩
  wFe
    | true => ⟨_, walk_of (B := QsL.fe sP true) rfl wFe0, chkFe0 _ wFe0⟩
    | false => ⟨_, walk_of (B := QsL.fe sP false) rfl wFeA, chkFeA _ wFeA⟩
  wRq := ⟨_, walk_of (B := QsL.rq sP) rfl wRq, chkRq _ wRq⟩

end

end ProverAsm.Bus.X64.Sort.QsP
