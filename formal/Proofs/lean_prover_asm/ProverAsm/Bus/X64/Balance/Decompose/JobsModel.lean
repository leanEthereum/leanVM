module

public import ProverAsm.Bus.X64.Balance.Decompose.KJobsLoop

/-!
# `prove_balance`'s jobs loop: the model's step

The sides loop's first `s` passes and side `s`'s first `j` jobs leave the claims of `sidesVal` and the first `j`
jobs' (`jobsRun_eq`); the first `j + 1` jobs are the first `j` jobs' run with job `j`'s value sent and its claim
appended (`jobsRun_succ`), and after all of side `s`'s jobs, the sides loop's first `s + 1` passes
(`jobsRun_done`).
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open ProverAsm.Statement.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Balance
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier LeanVM.Protocol.Compile ProverAsm.Contract.Bus
open ProverAsm.Statement.Transcript

@[expose] public section

/-- **The first `j` jobs' run** from the claims `cs0` the sides loop's first `s` passes leave (`sidesVal`). -/
theorem jobsRun_eq {a : BalanceArgs} {r : List E × E × List E} {s j : Nat} {sp sp' : Sponge}
    {fs : List (Array BusForm)} {cs : List ColumnClaim} {bs : List UInt8}
    (hr : transcriptRun (jobsRun a r s j) sp = some ((fs, cs), sp', bs)) :
    ∃ sp0 bs0, transcriptRun (sidesRun a r s) sp = some (((sidesVal a r s).1, (sidesVal a r s).2), sp0, bs0) ∧
      fs = (sidesVal a r s).1 ∧
      cs = (sidesVal a r s).2 ++ jobClaims a.colsA r.2.2 ((sideJobs a r s (sidesVal a r s).2).take j) ∧
      sp' = jobsSponge a.colsA r.2.2 ((sideJobs a r s (sidesVal a r s).2).take j) sp0 ∧
      bs = bs0 ++ ((jobClaims a.colsA r.2.2 ((sideJobs a r s (sidesVal a r s).2).take j)).map (·.value)).flatMap
        E.toBytes := by
  obtain ⟨sp0, bs0, hs⟩ := sidesRun_val a r s sp
  rw [jobsRun, transcriptRun_bind, hs, Option.bind_some, transcriptRun_bind, evalJobs_run] at hr
  simp only [Option.bind_some, transcriptRun, Option.map_some, Option.some.injEq, Prod.mk.injEq,
    List.append_nil] at hr
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hr
  exact ⟨sp0, bs0, hs, rfl, rfl, rfl, rfl⟩

/-- **The first `j + 1` jobs**: the first `j` jobs' run, job `j`'s value sent, its claim appended. -/
theorem jobsRun_succ {a : BalanceArgs} {r : List E × E × List E} {s j : Nat} {sp sp' : Sponge}
    {fs : List (Array BusForm)} {cs : List ColumnClaim} {bs : List UInt8}
    (hr : transcriptRun (jobsRun a r s j) sp = some ((fs, cs), sp', bs))
    (hj : j < (sideJobs a r s (sidesVal a r s).2).length) :
    transcriptRun (jobsRun a r s (j + 1)) sp =
        some ((fs, cs ++ [⟨(jobOf a r s (sidesVal a r s).2 j).1, r.2.2.take (jobOf a r s (sidesVal a r s).2 j).2,
          mleK (a.colsA.getD (jobOf a r s (sidesVal a r s).2 j).1 #[]) (r.2.2.take (jobOf a r s (sidesVal a r s).2 j).2)⟩]),
          observed sp' (mleK (a.colsA.getD (jobOf a r s (sidesVal a r s).2 j).1 #[])
            (r.2.2.take (jobOf a r s (sidesVal a r s).2 j).2)),
          bs ++ (mleK (a.colsA.getD (jobOf a r s (sidesVal a r s).2 j).1 #[])
            (r.2.2.take (jobOf a r s (sidesVal a r s).2 j).2)).toBytes) := by
  obtain ⟨sp0, bs0, hs, rfl, rfl, rfl, rfl⟩ := jobsRun_eq hr
  have ht : (sideJobs a r s (sidesVal a r s).2).take (j + 1) =
      (sideJobs a r s (sidesVal a r s).2).take j ++ [(sideJobs a r s (sidesVal a r s).2)[j]] :=
    List.take_succ_eq_append_getElem hj
  have hjo : jobOf a r s (sidesVal a r s).2 j = (sideJobs a r s (sidesVal a r s).2)[j] := by
    simp [jobOf, List.getElem?_eq_getElem hj]
  rw [jobsRun, transcriptRun_bind, hs, Option.bind_some, transcriptRun_bind, evalJobs_run, ht]
  simp only [Option.bind_some, transcriptRun, Option.map_some, Option.some.injEq, Prod.mk.injEq,
    List.append_nil, jobClaims_append, jobsSponge_append]
  rw [hjo]
  simp [jobClaims, jobsSponge]

/-- **All of side `s`'s jobs**: the sides loop's first `s + 1` passes. -/
theorem jobsRun_done {a : BalanceArgs} {r : List E × E × List E} {s j : Nat} {sp sp' : Sponge}
    {fs : List (Array BusForm)} {cs : List ColumnClaim} {bs : List UInt8}
    (hr : transcriptRun (jobsRun a r s j) sp = some ((fs, cs), sp', bs))
    (hj : (sideJobs a r s (sidesVal a r s).2).length ≤ j) :
    transcriptRun (sidesRun a r (s + 1)) sp =
      some ((fs ++ [(blocksRun a r s (sidesVal a r s).2 (sideBlks a s).length).1], cs), sp', bs) := by
  obtain ⟨sp0, bs0, hs, rfl, rfl, rfl, rfl⟩ := jobsRun_eq hr
  rw [List.take_of_length_le hj]
  rw [sidesRun, transcriptRun_bind, hs, Option.bind_some, sideProve_eq]
  simp only [transcriptRun_bind, evalJobs_run, Option.bind_some, transcriptRun, Option.map_some, List.append_nil]
  simp [sideJobs]

end

end ProverAsm.Bus.X64.Balance.Decompose
