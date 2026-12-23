module

public import ProverAsm.Bus.X64.Balance.Decompose.KJobsLoop

/-!
# `prove_balance`'s jobs loop: the model's step

`evalJobs` on the jobs `js` from the claims `cs` appends `jobClaims js` and sends each job's value
(`evalJobs_run`). So the sides loop's first `s` passes and side `s`'s first `j + 1` jobs are the first `j` jobs'
run with job `j`'s value sent and its claim appended (`jobsRun_succ`), and after all of side `s`'s jobs, the sides
loop's first `s + 1` passes (`jobsRun_done`).
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open ProverAsm.Statement.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Balance
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier LeanVM.Protocol.Compile ProverAsm.Contract.Bus
open ProverAsm.Statement.Transcript

@[expose] public section

/-- The sponge after sending the values of the jobs `js`, from `sp`. -/
def jobsSponge (cols : Array (Array K)) (zeta : List E) : List (Nat × Nat) → Sponge → Sponge
  | [], sp => sp
  | x :: js, sp => jobsSponge cols zeta js (observed sp (mleK (cols.getD x.1 #[]) (zeta.take x.2)))

/-- **`evalJobs` sends each job's value and appends its claim.** -/
theorem evalJobs_run (cols : Array (Array K)) (zeta : List E) :
    ∀ (js : List (Nat × Nat)) (cs : List ColumnClaim) (sp : Sponge),
      transcriptRun (evalJobs cols zeta js cs) sp = some (cs ++ jobClaims cols zeta js, jobsSponge cols zeta js sp,
        ((jobClaims cols zeta js).map (·.value)).flatMap E.toBytes)
  | [], cs, sp => by simp [evalJobs, jobClaims, jobsSponge, transcriptRun]
  | x :: js, cs, sp => by
    rw [evalJobs, transcriptRun_bind]
    show (transcriptRun (Script.send _ (.ret ())) sp).bind _ = _
    simp only [transcriptRun, Option.map_some, Option.bind_some]
    rw [evalJobs_run cols zeta js]
    simp [jobClaims, jobsSponge]

theorem jobClaims_append (cols : Array (Array K)) (zeta : List E) (js ks : List (Nat × Nat)) :
    jobClaims cols zeta (js ++ ks) = jobClaims cols zeta js ++ jobClaims cols zeta ks := by
  simp [jobClaims]

theorem jobsSponge_append (cols : Array (Array K)) (zeta : List E) :
    ∀ (js ks : List (Nat × Nat)) (sp : Sponge),
      jobsSponge cols zeta (js ++ ks) sp = jobsSponge cols zeta ks (jobsSponge cols zeta js sp)
  | [], _, _ => rfl
  | _ :: js, ks, _ => jobsSponge_append cols zeta js ks _

/-- **The first `j + 1` jobs**: the first `j` jobs' run, job `j`'s value sent, its claim appended. -/
theorem jobsRun_succ {a : BalanceArgs} {r : List E × E × List E} {s j : Nat} {sp sp' : Sponge}
    {fs : List (Array BusForm)} {cs : List ColumnClaim} {bs : List UInt8}
    (hr : transcriptRun (jobsRun a r s j) sp = some ((fs, cs), sp', bs))
    (hj : ∀ c0, cs = c0 ++ jobClaims a.colsA r.2.2 ((sideJobs a r s c0).take j) →
      j < (sideJobs a r s c0).length) :
    ∃ c0, cs = c0 ++ jobClaims a.colsA r.2.2 ((sideJobs a r s c0).take j) ∧ j < (sideJobs a r s c0).length ∧
      transcriptRun (jobsRun a r s (j + 1)) sp =
        some ((fs, cs ++ [⟨(jobOf a r s c0 j).1, r.2.2.take (jobOf a r s c0 j).2,
          mleK (a.colsA.getD (jobOf a r s c0 j).1 #[]) (r.2.2.take (jobOf a r s c0 j).2)⟩]),
          observed sp' (mleK (a.colsA.getD (jobOf a r s c0 j).1 #[]) (r.2.2.take (jobOf a r s c0 j).2)),
          bs ++ (mleK (a.colsA.getD (jobOf a r s c0 j).1 #[]) (r.2.2.take (jobOf a r s c0 j).2)).toBytes) := by
  rw [jobsRun, transcriptRun_bind] at hr
  rcases hs : transcriptRun (sidesRun a r s) sp with _ | ⟨⟨fs0, c0⟩, sp0, bs0⟩
  · rw [hs] at hr; cases hr
  rw [hs, Option.bind_some, transcriptRun_bind, evalJobs_run] at hr
  simp only [Option.bind_some, transcriptRun, Option.map_some, Option.some.injEq, Prod.mk.injEq,
    List.append_nil] at hr
  obtain ⟨⟨rfl, hcs⟩, hsp, hbs⟩ := hr
  have hj' := hj c0 hcs.symm
  refine ⟨c0, hcs.symm, hj', ?_⟩
  have ht : (sideJobs a r s c0).take (j + 1) = (sideJobs a r s c0).take j ++ [(sideJobs a r s c0)[j]] :=
    List.take_succ_eq_append_getElem hj'
  have hjo : jobOf a r s c0 j = (sideJobs a r s c0)[j] := by
    simp [jobOf, List.getElem?_eq_getElem hj']
  rw [jobsRun, transcriptRun_bind, hs, Option.bind_some, transcriptRun_bind, evalJobs_run, ht]
  simp only [Option.bind_some, transcriptRun, Option.map_some, Option.some.injEq, Prod.mk.injEq,
    List.append_nil, jobClaims_append, jobsSponge_append]
  rw [hjo]
  subst hcs hsp hbs
  simp [jobClaims, jobsSponge]

/-- **All of side `s`'s jobs**: the sides loop's first `s + 1` passes. -/
theorem jobsRun_done {a : BalanceArgs} {r : List E × E × List E} {s j : Nat} {sp sp' : Sponge}
    {fs : List (Array BusForm)} {cs : List ColumnClaim} {bs : List UInt8}
    (hr : transcriptRun (jobsRun a r s j) sp = some ((fs, cs), sp', bs))
    (hj : ∀ c0, cs = c0 ++ jobClaims a.colsA r.2.2 ((sideJobs a r s c0).take j) →
      (sideJobs a r s c0).length ≤ j) :
    ∃ c0, cs = c0 ++ jobClaims a.colsA r.2.2 (sideJobs a r s c0) ∧
      transcriptRun (sidesRun a r (s + 1)) sp =
        some ((fs ++ [(blocksRun a r s c0 (sideBlks a s).length).1], cs), sp', bs) := by
  rw [jobsRun, transcriptRun_bind] at hr
  rcases hs : transcriptRun (sidesRun a r s) sp with _ | ⟨⟨fs0, c0⟩, sp0, bs0⟩
  · rw [hs] at hr; cases hr
  rw [hs, Option.bind_some, transcriptRun_bind, evalJobs_run] at hr
  simp only [Option.bind_some, transcriptRun, Option.map_some, Option.some.injEq, Prod.mk.injEq,
    List.append_nil] at hr
  obtain ⟨⟨rfl, hcs⟩, hsp, hbs⟩ := hr
  have ht : (sideJobs a r s c0).take j = sideJobs a r s c0 := List.take_of_length_le (hj c0 hcs.symm)
  rw [ht] at hcs hsp hbs
  refine ⟨c0, hcs.symm, ?_⟩
  rw [sidesRun, transcriptRun_bind, hs, Option.bind_some, sideProve_eq]
  simp only [transcriptRun_bind, evalJobs_run, Option.bind_some, transcriptRun, Option.map_some, List.append_nil]
  subst hcs hsp hbs
  simp [sideJobs]

end

end ProverAsm.Bus.X64.Balance.Decompose
