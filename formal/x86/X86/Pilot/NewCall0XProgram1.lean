module

public import X86.Pilot.NewCall0XProgram
public import X86.Pilot.NewCall0XSteps2
public import X86.Pilot.NewCall0XSteps1
public import X86.Pilot.NewCall0XKit2
public import X86.Pilot.NewCall0W5
public import X86.Code.F.New_call_8b9d0ddb
public import X86.Sym
public import X86.Pilot.NewCall0XKit3
public import X86.Pilot.NewCall0WBase

/-!
# `__aggregate_with`'s witness task in the program, its leanXMSS arm by its remaining steps

`newCall0X` with the proved steps discharged (`NewCall0XSteps1.s1522`, `s1184`, `NewCall0XSteps2.s1180`,
`NewCall0XSteps3.s1344`, `NewCall0XSteps4.s1530`): the leanXMSS branch from the steps left (`NewCall0XRest.Rest`)
and the C library (`free`).
-/

namespace X86.Pilot.NewCall0XRest

open X86.AllocModel X86.Pilot.NewCall0XComp X86.Code.F.New_call_8b9d0ddb

@[expose] public section

variable [AllocModel] [XHostV]

/-- The leanXMSS branch's steps not yet proved. -/
structure Rest (k : Nat) : Prop where
  s42 : S42 k
  s153 : S153 k
  s158 : S158 k
  s168 : S168 k
  s174 : S174 k
  s199 : S199 k
  s204 : S204 k
  s212 : S212 k
  s217 : S217 k
  sch : SCh k
  s1334 : S1334 k
  s1367 : S1367 k
  s1393 : S1393 k
  s1438 : S1438 k
  s1442 : S1442 k
  s1482 : S1482 k
  s1496 : S1496 k
  s1504 : S1504 k
  s1511 : S1511 k
  s1517 : S1517 k
  s1524 : S1524 k

end

end X86.Pilot.NewCall0XRest

namespace X86.Pilot

@[expose] public section

end

end X86.Pilot
