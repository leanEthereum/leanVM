module

public import ProverX64V3Clmul.Mle.FillTab.Inline

/-!
# `fill_eq_table`'s contract from its parts (x86-64)

`fill_spec_of_pool`: by strong induction on `r`'s length, the entry (`head`), `low` (`low_spec`),
`high` and the recursive call (`high_spec`), the rows (`rows_spec`), `IN_TASK` (`task_spec`), and the
inline path (`inline_path`) or the pool's path (`PoolPath`), give `FillTabSpec`.
-/

namespace ProverX64V3Clmul.Mle.FillTab

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime
  ProverX64V3Clmul.Field.MultilinearFillEqTable

@[expose] public section

/-- **The pool's path**: from `POOL`'s test (directive 159), with two tasks and two threads at least,
the publication, the wake loop, `drain`, the join and the tail reach `Goal`. -/
def PoolPath [Host] (k : Nat) (rt : Runtime) (Sc : Nat) (X : Disp) : Prop :=
  ∀ S σ lines r m0, FillTabPre rt S Sc σ X lines r m0 →
    ∀ σc linesc lo hi R dz st, 2 ≤ (layout m0 lo hi R r).tasks → 2 ≤ X.T →
      AtDisp 159 k rt S σ X lines r m0 σc linesc lo hi R dz st →
      Eventually (step1 Host.exe) (Goal rt S σ X lines r m0) st

end

public section

variable [Host] {k kf kt : Nat} {rt : Runtime} {Sc : Nat} {X : Disp}

/-- **`fill_eq_table`'s contract**, given the pool's path. -/
theorem fill_spec_of_pool (hp : Placed code k)
    (hpF : Placed Field.MultilinearFillEqDoubling.code kf)
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kt) (hdk : DfKept)
    (hmal : MallocSpec rt Sc) (hfree : FreeSpec rt Sc) (htls : TlsGetAddrSpec rt Sc X.tb)
    (hplt : Kraken.label! "__tls_get_addr@PLT" = Kraken.label! "__tls_get_addr")
    (hpool : PoolPath k rt Sc X) : FillTabSpec rt Sc X := by
  intro S σ lines r
  induction hn : r.length using Nat.strong_induction_on generalizing S σ lines r with
  | _ n ih =>
  intro m0 hpre
  have ih' : ∀ S' σ' lines' (r' : List E), r'.length < r.length →
      SpecOrStop (Kraken.label! entryLabel) (FillTabPre rt S' Sc σ' X lines' r')
        (FillTabPost rt S' σ' X lines' r') := fun S' σ' lines' r' hlt ↦
    ih r'.length (hn ▸ hlt) S' σ' lines' r' rfl
  exact head hp hpF hdk hpre fun st h ↦
    low_spec hp hpF hdk hmal hpre h fun st σc lo h ↦
      high_spec hp hmal hpre ih' h fun st σc linesc hi h ↦
        rows_spec hp htls hplt hpre h fun st σc linesc R h ↦
          task_spec hp hpre h (fun st' h' ↦ inline_path hp hpT hdk hfree hpre h')
            fun st' ht hT h' ↦ hpool S σ lines r m0 hpre σc linesc lo hi R _ st' ht hT h'

end

end ProverX64V3Clmul.Mle.FillTab
