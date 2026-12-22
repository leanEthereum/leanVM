module

public import NativeRustcVmX64.Whir.NextLevel.Head
public import NativeRustcVmX64.Whir.RowsMove
public import NativeRustcVmX64.Whir.GlueLevel.Mem

namespace NativeRustcVmX64.Whir.Levels.NL

open NativeRustcX64 NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmX64.Whir (WFr)
open NativeRustcVm (EWAt BufEWAt BufWordsAt)

@[expose] public section

abbrev workPtr (m : MachineData) := stackArg m 2
abbrev trPtr (m : MachineData) := reg m .rdi
abbrev merklePtr (m : MachineData) := off (workPtr m) merkleOff
abbrev queriesPtr (m : MachineData) (w : WhirStateW) := off (queryRegion m w) 8
abbrev start (m : MachineData) := (stackArg m 0).toNat
abbrev outputs (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (workPtr m) whirBytes q ∨ InRange (trPtr m) tstateBytes q
abbrev TailBody (m : MachineData) := WFr m 256 nextLevelStack slots (outputs m)

/-- The state and staging slots that survive the calls prior to committing the pending record. -/
structure Staged (m : MachineData) (w : WhirStateW) (ood : Array EW) (qs : Array UInt64)
    (v lam : EW) (d : MachineData) : Prop where
  work : WhirAt d.dmem (workPtr m) w
  point : BufEWAt d.dmem (pointRegion m w) stackCap ood.toList
  queries : BufWordsAt d.dmem (queryRegion m w) queryCap qs.toList
  oodValue : EWAt d.dmem (atF m 88) v
  challenge : EWAt d.dmem (atF m 184) lam

/-- Query authentication has returned successfully; the rows record is in the caller's scratch. -/
structure Opened [Kraken.Labels] (a : NativeRustcVm.Region) (m : MachineData) (w : WhirStateW)
    (ood : Array EW) (v : EW) (qs : Array UInt64) (lam : EW) (s : TState) (rows : RowsW)
    (d : MachineData) : Prop where
  body : TailBody m d
  staged : Staged m w ood qs v lam d
  ts : TStateAt d.dmem (trPtr m) a s
  rows : RowsAt d.dmem (atF m 16) a (merklePtr m) rows
  index : reg d .rbx = reg m .rsi
  workReg : reg d .r14 = workPtr m
  queriesReg : reg d .rbp = queriesPtr m w
  queryCount : reg d .r13 = BitVec.ofNat 64 qs.size
  envReg : reg d .r12 = atF m 16


/-- Every authenticated row was folded; the batch is in the caller's short-lived scratch. -/
structure Batched [Kraken.Labels] (a : NativeRustcVm.Region) (m : MachineData) (w : WhirStateW)
    (ood : Array EW) (v : EW) (qs : Array UInt64) (lam bt : EW) (s : TState) (d : MachineData) : Prop where
  body : TailBody m d
  staged : Staged m w ood qs v lam d
  ts : TStateAt d.dmem (trPtr m) a s
  batch : EWAt d.dmem (atF m 64) bt
  workReg : reg d .r14 = workPtr m

end
end NativeRustcVmX64.Whir.Levels.NL
