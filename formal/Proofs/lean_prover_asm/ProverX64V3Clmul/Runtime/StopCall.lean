module

public import Elf.X64.Sym.Walk
public import Elf.X64.Frame
public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# A walk's leaves with the direction flag, and a call of a stop entry, from a walk's cut

`walk_df`: a walk's leaves, the direction flag kept (`DfKept`).

A walk's calls must all return to its cut's `ret` (`Stop.RetOk`), so a function's calls of stop
entries whose return addresses differ are cuts of its walks, each run on its own (`stop_call`): from
any machine state at the cut whose 8 bytes below RSP are data memory, a walk from `stopS` (RSP 8
into the 8 bytes below it) whose leaves all call stop entries returning to `d'` reaches a stop.
-/

namespace ProverX64V3Clmul

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

/-- The state of a stop call's walk: RSP 8 into the 8 bytes below it. -/
def stopS : SState := init [8] [(.rsp, .ptr 0 8)]

end

public section

variable [Host] {k : Nat} {code : List Directive}

/-- **A walk's leaves**, with the direction flag kept. -/
theorem walk_df {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k) (hdk : DfKept)
    {i : Nat} {S : SState} {lv : List Leaf} (hw : run code jt cuts i S = some lv) {env : Env}
    (hwf : env.WFRo) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ lf ∈ lv, lf.Holds env k st' ∧ st'.data.df = st.data.df) st :=
  ((walk_cases hp hw hwf hret hpc hm (R := fun st' ↦ ∃ lf ∈ lv, lf.Holds env k st')
    fun lf hlf _ h ↦ .done _ ⟨lf, hlf, h⟩).dfKept hdk).mono fun _ ⟨⟨lf, hlf, h⟩, hdf⟩ ↦
      ⟨lf, hlf, h, hdf⟩

/-- **A stop call from a walk's leaves**: from a state at `d` whose 8 bytes below RSP are data
memory, a walk from `stopS` whose leaves all call stop entries returning to `d'` reaches a stop. -/
theorem stop_call (hp : Placed code k) {d d' : Nat} {lv : List Leaf}
    (hw : run code (jumpTable code) [] d stopS = some lv)
    (hl : ∀ lf ∈ lv, ∃ l ∈ stopEntries, lf.stop = .call l d') {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat)
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop st := by
  let env := Env.ofMachine st.data [(rspOf st.data - 8#64, 8)] (fun _ => 0)
    (Host.addrOf (k + d')).toBitVec
  have hlo : (rspOf st.data - 8#64).toNat = (rspOf st.data).toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hwf : env.WFRo := by
    refine ⟨fun r b n hr => ?_, fun r b n hr i hi => ?_, fun r r' b b' n n' _ hne hr hr' => ?_⟩
    · match r, hr with
      | 0, hr =>
        simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        have := (rspOf st.data).isLt
        omega
    · match r, hr with
      | 0, hr =>
        simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact hmap i hi
    · match r, r', hr, hr' with
      | 0, 0, _, _ => exact absurd rfl hne
  refine walk_cases hp hw hwf (fun lf hlf => ?_) hpc ?_ fun lf hlf st' hh => ?_
  · obtain ⟨l, -, hs⟩ := hl lf hlf
    rw [hs]
    rfl
  · refine match_ofMachine (hregions := ⟨rfl, trivial⟩) ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf st.data = (rspOf st.data - 8#64) + BitVec.ofInt 64 8
    rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
  · obtain ⟨l, hle, hs⟩ := hl lf hlf
    have hok := hh.2.2
    rw [hs] at hok
    exact .done _ ⟨l, hle, hok.1⟩

end

end ProverX64V3Clmul
