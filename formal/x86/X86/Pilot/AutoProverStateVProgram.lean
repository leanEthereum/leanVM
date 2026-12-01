module

public import X86.Auto.AddScalarV
public import X86.Auto.AddScalarsV
public import X86.Auto.SampleV
public import X86.Pilot.SweepRPProgram

/-!
# The prover's transcript functions in the program, as views (X86/Auto)

`ProverState::add_scalar`, `add_scalars` and `sample`, their contracts as views (`Auto.AddScalarV`,
`Auto.AddScalarsV`, `Auto.SampleV`) for every transcript `t` and stream, from the kept program theorems
(`proverAddScalar`, `proverAddScalars`: libc's allocator succeeding; `sample`).
-/

namespace X86.Pilot

@[expose] public section

/-- **`ProverState::add_scalar`**, its contract as views. -/
theorem addScalarV [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) (t : ProverTr.T)
    (xs : List (List (BitVec 64))) :
    Spec (Host.addrOf X86.Code.F.Add_scalar_364b598d.offset) (Auto.AddScalarV.PreV t xs)
      (Auto.AddScalarV.PostV t xs) :=
  ((proverAddScalar h hlibc).pre fun _ hp => hp.toClassic).post fun _ _ hp hq => Auto.AddScalarV.postV hp hq

/-- **`ProverState::add_scalars`**, its contract as views. -/
theorem addScalarsV [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) (t : ProverTr.T)
    (ys : List (List (BitVec 64))) :
    Spec (Host.addrOf X86.Code.F.Add_scalars_7c6020c4.offset) (Auto.AddScalarsV.PreV t ys)
      (Auto.AddScalarsV.PostV t ys) :=
  ((proverAddScalars h hlibc).pre fun _ hp => hp.toClassic).post fun _ _ hp hq => Auto.AddScalarsV.postV hp hq

/-- **`ProverState::sample`**, its contract as views. -/
theorem sampleV [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (t : ProverTr.T) (xs : List (List (BitVec 64))) :
    Spec (Host.addrOf X86.Code.F.Sample_373eccbb.offset) (Auto.SampleV.PreV t xs) (Auto.SampleV.PostV t xs) :=
  ((sample h).pre fun _ hp => hp.toClassic).post fun _ _ hp hq => Auto.SampleV.postV hp hq

end

end X86.Pilot
