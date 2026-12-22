module

public import NativeRustcVmArm.Whir.NextLevel.Head

/-! Model continuations of the scalar, query grind and query sampling. -/

namespace NativeRustcVmArm.Whir.NextLevel

open NativeRustcArm NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir LeanVM.Parameters

@[expose] public section

abbrev depth (m0 : MachineData) (level : Whir.Level) : Nat := mu m0 + level.logInvRate

def queryM (m0 : MachineData) (level : Whir.Level) (w : WhirStateW) (point : Array EW) (v : EW) :
    VM WhirStateW := do
  let qs ← sampleQueries (depth m0 level) level.queries
  suffixM m0 point v qs w

def grindM (m0 : MachineData) (level : Whir.Level) (w : WhirStateW) (point : Array EW) (v : EW) :
    VM WhirStateW := do
  grind 17
  queryM m0 level w point v

def scalarM (m0 : MachineData) (level : Whir.Level) (w : WhirStateW) (point : Array EW) :
    VM WhirStateW := do
  let v ← readScalar
  grindM m0 level w point v

end

public section

theorem after_point {m0 : MachineData} {level : Whir.Level} {w : WhirStateW}
    {s s1 s2 : TState} {point : Array EW}
    (hrc : (commitment m0).run s = some ((), s1))
    (hsc : (sampleChallenges (mu m0)).run s1 = some (point, s2)) :
    runN level w m0 s = (scalarM m0 level w point).run s2 := by
  change ((commitment m0 >>= fun _ ↦ sampleChallenges (mu m0) >>= scalarM m0 level w).run s) = _
  simp only [StateT.run_bind, Option.bind_eq_bind, hrc, hsc, Option.bind_some]

theorem after_scalar {m0 : MachineData} {level : Whir.Level} {w : WhirStateW} {point : Array EW}
    {s2 : TState} {r : Option (EW × TState)} (hr : readScalar.run s2 = r) :
    (scalarM m0 level w point).run s2 = r.bind fun (v, s3) ↦ (grindM m0 level w point v).run s3 := by
  simp only [scalarM, StateT.run_bind, Option.bind_eq_bind, hr]

theorem after_grind {m0 : MachineData} {level : Whir.Level} {w : WhirStateW} {point : Array EW} {v : EW}
    {s3 : TState} {r : Option (Unit × TState)} (hr : (grind 17).run s3 = r) :
    (grindM m0 level w point v).run s3 = r.bind fun (_, s4) ↦ (queryM m0 level w point v).run s4 := by
  simp only [grindM, StateT.run_bind, Option.bind_eq_bind, hr]

theorem after_queries {m0 : MachineData} {level : Whir.Level} {w : WhirStateW}
    {point : Array EW} {v : EW} {s4 s5 : TState} {qs : Array UInt64}
    (hr : (sampleQueries (depth m0 level) level.queries).run s4 = some (qs, s5)) :
    (queryM m0 level w point v).run s4 = tailSample m0 point v qs w s5 := by
  simp only [queryM, StateT.run_bind, Option.bind_eq_bind, hr, Option.bind_some]

end

end NativeRustcVmArm.Whir.NextLevel
