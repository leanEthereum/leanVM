module

public import X86.Auto.MisfitEdges
public import X86.Auto.LSizesWalks
public import X86.Auto.MulLCuts
public meta import X86.Auto.MulLCuts
public meta import X86.Sym

/-! Frozen tests (round R4s): the skeleton layer's carves across heap ranges, definitions as known words, call cuts per
source, location hints made of loads, label regions at the entry. Each is the smallest failing case of the fan-out's
feedback, on the binary. -/

namespace X86.Auto.Tests.SkelT

open X86 X86.Sym X86.Cfg X86.Auto

/-- Two live elements in different heap ranges carved one after the other (`Layout_sizes`: `heights[i]` beside
`rows[i]`). -/
example :
    carveOkD LSizes.c5 LSizes.c6 31 8 1 (.bin .add .W64 (.var 28) (.bin .mul .W64 (.var 29) (.lit 8))) = true := by
  decide +kernel

/-- A named value re-read after a cut (`self.witness`'s pointer, `20 := load 1 24 8`): back from `memcpy` into the
stop at 46 (`Misfit`), undecided before `defsOf`. -/
example : nextOkHD [] Misfit.c4 Misfit.c5 Misfit.w4.S3 = true := by decide +kernel

/-- `next[i]` carved where `witness[i]` is placed (`Misfit`). -/
example : carveOkD Misfit.c7 Misfit.c8 28 8 2 Misfit.xn = true := by decide +kernel

/-- `fault` from one of its four sources, its own call cut (`.callFrom`). -/
example : callOk2H [] [(.rax, 40)] [] Misfit.c8 Misfit.c16 (relinE [] Misfit.c8.toCut Misfit.c16.toCut Misfit.w8.S0)
    (limOf Misfit.w8.S0) [] = true := by
  decide +kernel

/-- A location hint made of a load is rejected by `auto_cuts` (it is never checkable). -/
example : ({ Misfit.sk0 with locs := [(5, [(.rcx, .load 2 40 8)], [])] } : Skel).loadHints = [5] := by decide

section Mul

open X86.Code.F.X86_mul_b93ad682 X86.Auto.MulL

auto_walk wE := run code jumps sk.stops 0 (sk.startS cE)

example : retOk 0 cE wE.S0 (.var 16) = true := by decide +kernel

/-- The entry rule for it. -/
example [XHostV] {k : Nat} {m0 : MachineData} {O : List (BitVec 64 × Nat)}
    (hwf : ((Cut2.entryL 0 [] labs 40 [] cE.ret).envAt k (entryGL m0 0 labs 40) m0).WF)
    (hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), ((Cut2.entryL 0 [] labs 40 [] cE.ret).regions
      (entryGL m0 0 labs 40))[r]? = some (b, n) → ∀ o ∈ O, Apart b n o.1 o.2) (honw : ∀ o ∈ O, NoWrap o.1 o.2) :
    At2H k m0 0 O cE (fun _ _ => True) (entryGL m0 0 labs 40) ⟨m0, Host.addrOf k⟩ :=
  entryOL (by decide) hwf (fun _ hw => nomatch hw) hout honw

end Mul

end X86.Auto.Tests.SkelT
