module

public import Bridge.ProverAsm.Statement.Runtime

/-!
# `DeepPass::in_place`'s closure: the stack budgets of its chain, at an instance

The end statements take the runtime's contracts at the budget `S0`, `drain`'s up to the workers' `Sw`
(`RuntimeContracts rt S0 Sw`), and give the entries `S0 + frames` bytes. No premise relates `S0`, `Sw` and `frames`,
so what the deep job's chain needs of them is a condition on the final instance's constants, not a consequence of the
premises. This file states the budgets the chain uses at an instance (`deepSd` and the others, from `S0` and the
sink's `Ss`) and checks every relation the proofs ask (`deep_budget`), with the three facts no proof supplies yet as
named hypotheses:

- `Sw`: the stack a worker gives a job (`TCB-runtime.md`'s "`Sw`, a worker's stack for a job": the pool's thread
  stack less its worker loop's and the trampoline's frames). `TCB-runtime.md` gives no number. The pool spawns its
  workers with `std::thread::Builder` and no `stack_size` (`crates/prover/parallel/src/lib.rs`), so std's default
  (`RUST_MIN_STACK` if set, else 2 MiB); the frames above a job are not measured.
- `Salloc`, `Rf` (`Sres := Salloc + Rf`): the allocator's budget and `do_reserve_and_handle`'s own frames for its
  64-byte-line copy (owed by the proof of `ReserveSpecFor pcsReserveSym lineBytes lineBytes true`; the `lean_vm_core`
  copy's are `Salloc + 128`).
- `Fpath`: the bytes from the entry's RSP to `commit_keeping`'s entry RSP (owed by the stack proof that bounds
  `frames`).

The relations, with their sources: `run_layers_spec_df` (`Sm + 1688 ≤ Sr`, `1824 ≤ Sr`, `memcpy` at `Sm := S0`); the
closure's frame (`Sc + 160 ≤ Sd`, `Sr + 208 ≤ Sd`, `register`'s `Srg + 56 ≤ Sc`; `__tls_get_addr`, `memset`,
`__cxa_thread_atexit_impl` at `S0 ≤ Sc`, `S0 ≤ Srg` by the contracts' monotonicity); `DeepInPlaceSpec`
(`Ss + 160 ≤ Sd`); `drain` (`S0 ≤ Sd ≤ Sw`); `transform`'s deep site: the proved segment theorems ask `Sd + drainFrame + 8 + fsz ≤ St` with
`fsz = 624` (`transform`'s six pushes and `subq $568` put every `drain` call at its entry RSP less `624`), that is
`Sd + 760`; `deepSt` takes `Sd + drainFrame + 8 + 640 = Sd + 776`, a sound over-approximation built on the kit's region
size `kfsz = 640` (not a stack depth); `TransformFits`, a separate bound of `transform`'s statement
(`Ss + 160 + (8 + drainFrame) + 640 ≤ St`, `Ss + 936`);
`commit_keeping` (`St + 8 ≤ Skeep`). The reserve's budget is `Sres := Salloc + Rf`, the allocator's budget `Salloc`
and `do_reserve_and_handle`'s own frames `Rf`.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open ProverAsm.Runtime (drainFrame)

@[expose] public section

/-- The deep job's claims' stack (`drain`'s budget at the deep site). -/
def deepSd (S0 Ss : Nat) : Nat := max (S0 + 1896) (max 2032 (Ss + 160))

/-- The runtime calls' budget in the closure (`__tls_get_addr`, `memset`, `do_reserve_and_handle`). -/
def deepSc (S0 Ss : Nat) : Nat := deepSd S0 Ss - 160

/-- `run_layers`' budget. -/
def deepSr (S0 Ss : Nat) : Nat := deepSd S0 Ss - 208

/-- `__cxa_thread_atexit_impl`'s budget under `register`. -/
def deepSrg (S0 Ss : Nat) : Nat := deepSc S0 Ss - 56

/-- The reserve's budget: the allocator's `Salloc` and `do_reserve_and_handle`'s own frames `Rf`. -/
abbrev Sres (Salloc Rf : Nat) : Nat := Salloc + Rf

/-- `transform`'s budget for its deep site, `Sd + 776`: an over-approximation of the segment theorems' `Sd + 760`
(`fsz = 624`), built on the kit's region size `kfsz = 640`. -/
def deepSt (S0 Ss : Nat) : Nat := deepSd S0 Ss + drainFrame + 8 + 640

/-- `commit_keeping`'s budget, for its call of `transform`. -/
def deepSkeep (S0 Ss : Nat) : Nat := deepSt S0 Ss + 8

/-- **The deep chain's stack relations at an instance**, given the open facts: the workers' stack `Sw` at least the
deep claims', the reserve's budget `Salloc + Rf` inside `Sc`, and the entries' `frames` covering the path `Fpath` to
`commit_keeping` and its budget. -/
theorem deep_budget (S0 Ss Sw Salloc Rf Fpath frames : Nat) (hSw : deepSd S0 Ss ≤ Sw)
    (hres : Sres Salloc Rf ≤ deepSc S0 Ss) (hpath : Fpath + deepSkeep S0 Ss ≤ S0 + frames) :
    let Sd := deepSd S0 Ss; let Sc := deepSc S0 Ss; let Sr := deepSr S0 Ss; let Srg := deepSrg S0 Ss
    let St := deepSt S0 Ss
    S0 + 1688 ≤ Sr ∧ 1824 ≤ Sr ∧ Sc + 160 ≤ Sd ∧ Sr + 208 ≤ Sd ∧ Srg + 56 ≤ Sc ∧ S0 ≤ Sc ∧ S0 ≤ Srg ∧
      Ss + 160 ≤ Sd ∧ S0 ≤ Sd ∧ Sd ≤ Sw ∧ Sres Salloc Rf ≤ Sc ∧ Sd + drainFrame + 8 + 624 ≤ St ∧
      Ss + 160 + (8 + drainFrame) + 640 ≤ St ∧
      St + 8 ≤ deepSkeep S0 Ss ∧ Fpath + deepSkeep S0 Ss ≤ S0 + frames := by
  intro Sd Sc Sr Srg St
  have h1 : S0 + 1896 ≤ Sd := Nat.le_max_left _ _
  have h2 : 2032 ≤ Sd := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have h3 : Ss + 160 ≤ Sd := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have eSc : Sc = Sd - 160 := rfl
  have eSr : Sr = Sd - 208 := rfl
  have eSrg : Srg = Sc - 56 := rfl
  have eSt : St = Sd + drainFrame + 8 + 640 := rfl
  have h4 : Sd + drainFrame + 8 + 624 ≤ St := by omega
  have h5 : Ss + 160 + (8 + drainFrame) + 640 ≤ St := by omega
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, h3, by omega, hSw, hres, h4, h5,
    Nat.le_refl _, hpath⟩

end

end ProverX64V3Clmul.Ntt.Deep
