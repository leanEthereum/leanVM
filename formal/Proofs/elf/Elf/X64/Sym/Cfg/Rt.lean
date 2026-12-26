module

public import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import Elf.X64.Sym.WalkAcc

/-!
# Calls into the runtime in a cut proof

The prover's code calls the C library (`memcpy`, the allocator) under contracts that frame the
runtime's memory, not a list of ranges (`ProverAsm.Runtime.RtPre`, `RtPost`, `Handed`). Here:

- a call's `RtPost` as a cut's `CallEff` is in `Cfg/RtKeep.lean` (`CallEff.of_rt`);
- `stop_call`: a call of a stop entry (a panic) whose return address is not its cut's is a cut of
  its own; a walk from `stopS`, the 8 bytes below RSP alone, reaches the stop entry, so a leaf there
  does (`At2.stop_leaf`). `stop_callAcc`: its steps access only those 8 bytes.
-/

namespace NativeRustcX64.Sym.Cfg

open ProverAsm.Runtime

@[expose] public section

/-! ## A call of a stop entry -/

/-- The state of a stop call's walk: RSP 8 into the 8 bytes below it. -/
def stopS : SState := init [8] [(.rsp, .ptr 0 8)]

section
variable [Host] {k : Nat}

/-- **A stop call from a walk's leaves**: from a state at `d` whose 8 bytes below RSP are data
memory, a walk from `stopS` whose leaves all call stop entries returning to `d'` reaches a stop,
each step reading and writing only those 8 bytes, which `Rd` and `Wr` hold. -/
theorem stop_callAcc {Rd Wr : BitVec 64 → Prop} {code : List Directive} {jt : List (Nat × Nat)}
    (hp : Placed code k) {d d' : Nat} {lv : List Leaf}
    (hw : run code jt [] d stopS = some lv)
    (hl : ∀ lf ∈ lv, ∃ l ∈ stopEntries, lf.stop = .call l d') {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat)
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8)
    (hRd : ∀ i < 8, Rd (rspOf st.data - 8#64 + BitVec.ofNat 64 i))
    (hWr : ∀ i < 8, Wr (rspOf st.data - 8#64 + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) AtStop st := by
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
  have hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      b = rspOf st.data - 8#64 ∧ n = 8 := by
    intro r b n hr
    match r, hr with
    | 0, hr =>
      simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
      exact ⟨hr.1.symm, hr.2.symm⟩
  refine walk_casesAcc hp hw hwf (fun lf hlf => ?_)
    (fun r b n hr i hi => by obtain ⟨rfl, rfl⟩ := hreg r b n hr; exact hRd i hi)
    (fun r b n hr _ i hi => by obtain ⟨rfl, rfl⟩ := hreg r b n hr; exact hWr i hi) hpc ?_
    fun lf hlf st' hh => ?_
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

/-- **A stop call from a walk's leaves**: `stop_callAcc` with the access check dropped. -/
theorem stop_call {code : List Directive} {jt : List (Nat × Nat)} (hp : Placed code k) {d d' : Nat}
    {lv : List Leaf}
    (hw : run code jt [] d stopS = some lv)
    (hl : ∀ lf ∈ lv, ∃ l ∈ stopEntries, lf.stop = .call l d') {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat)
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop st :=
  (stop_callAcc (Rd := fun _ => True) (Wr := fun _ => True) hp hw hl hpc h8 hmap
    (fun _ _ => trivial) (fun _ _ => trivial)).step1


/-- **A leaf at a stop call's cut**, RSP 8 into region 0 (of more than 8 bytes): the stop call's own
lemma `hs` (`stop_call` from the site) puts the run at a stop. -/
theorem At2.stop_leaf {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {rel : Option (BitVec 64 → Prop)}
    (hA : At2 k m0 fsz Out H A P g st rel) {b : BitVec 64} {n : Nat} (h0 : (A.envAt k g st.data).regions[0]? = some (b, n)) (hn : 8 < n)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hrsp : S.reg .rsp = some (.ptr 0 8))
    {d : Nat} (hs : ∀ st : MachineState, st.pc = Host.addrOf (k + d) → 8 ≤ (rspOf st.data).toNat →
      Mapped st.data.dmem (rspOf st.data - 8#64) 8 → Eventually (step1 Host.exe) AtStop st)
    (hpc : st'.pc = Host.addrOf (k + d)) :
    Eventually (step1 Host.exe) AtStop st' := by
  have hnw := hA.wf.noWrap 0 b n h0
  have hr : rspOf st'.data = b + 8#64 := by
    rw [show rspOf st'.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq h0]
    rfl
  have hb8 : (b + 8#64).toNat = b.toNat + 8 := toNat_add_ofNat b 8 (by omega)
  refine hs st' hpc (by rw [hr, hb8]; omega) fun i hi => ?_
  rw [hr, BitVec.add_sub_cancel]
  exact hm.kept_ro hA.wf _ (hA.wf.mapped 0 b n h0 i (by omega))

end

end

end NativeRustcX64.Sym.Cfg
