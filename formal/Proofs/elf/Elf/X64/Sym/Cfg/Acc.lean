module

public import Elf.X64.Sym.Cfg.At
public import Elf.X64.Sym.Cfg.At2
public import Elf.X64.Sym.WalkAcc

/-!
# Functions by their cuts, with their accesses in given bytes

`At.walk`, `At2.walk`, `Cfg.spec` and `Cfg.spec2` for runs whose every step reads only bytes of `Rd`
and writes only bytes of `Wr` (`step1Acc`): a walk from a cut, given `Rd` holding every byte of every
region of the cut's environment and `Wr` every byte of every writable one (`walk_thenAcc`), and a
function as a table of cuts, each step under `step1Acc`.
-/

namespace NativeRustcX64.Sym.Cfg

@[expose] public section

variable [Host] {Rd Wr : BitVec 64 → Prop} {k : Nat} {m0 : MachineData} {fsz : Nat}

/-- `At.walk` within `Rd` and `Wr` (`walk_thenAcc`). -/
theorem At.walkAcc {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {A : Cut}
    {X : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hp : Placed code k) (hA : At k m0 fsz A X P g st)
    {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv)
    (hret : AllOf (fun lf => lf.stop.RetOk (A.envAt k g st.data) k) lv)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      r ∉ (A.envAt k g st.data).roRegions → ∀ i < n, Wr (b + BitVec.ofNat 64 i))
    {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (A.envAt k g st.data) k st' →
      Eventually (step1Acc Rd Wr Host.exe) R st') lv) :
    Eventually (step1Acc Rd Wr Host.exe) R st :=
  walk_thenAcc hp hw hA.wf hret hRd hWr hA.pc hA.m cont

/-- `At2.walk` within `Rd` and `Wr` (`walk_thenAcc`). -/
theorem At2.walkAcc {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat}
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hp : Placed code k) (hA : At2 k m0 fsz Out H A P g st) {lv : List Leaf}
    (hw : run code jt cuts A.i A.S = some lv)
    (hret : AllOf (fun lf => lf.stop.RetOk (A.envAt k g st.data) k) lv)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      r ∉ (A.envAt k g st.data).roRegions → ∀ i < n, Wr (b + BitVec.ofNat 64 i))
    {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (A.envAt k g st.data) k st' →
      Eventually (step1Acc Rd Wr Host.exe) R st') lv) :
    Eventually (step1Acc Rd Wr Host.exe) R st :=
  walk_thenAcc hp hw hA.wf hret hRd hWr hA.pc hA.m cont

/-- `Cfg.spec` within `Rd` and `Wr`: each cut's step under `step1Acc`. -/
theorem Cfg.specAcc (node : Nat → Cut) (X : Nat → (Nat → BitVec 64) → BitVec 64 → Prop)
    (fact : Nat → (Nat → BitVec 64) → MachineData → Prop)
    (μ : Nat → (Nat → BitVec 64) → MachineData → Nat) {Q : MachineState → Prop}
    (step : ∀ j g st, At k m0 fsz (node j) (X j) (fact j) g st →
      Eventually (step1Acc Rd Wr Host.exe) (fun st' => Q st' ∨ ∃ j' g',
        At k m0 fsz (node j') (X j') (fact j') g' st' ∧ μ j' g' st'.data < μ j g st.data) st)
    {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (h : At k m0 fsz (node j) (X j) (fact j) g st) : Eventually (step1Acc Rd Wr Host.exe) Q st :=
  loop (fun n st => ∃ j g, n = μ j g st.data ∧ At k m0 fsz (node j) (X j) (fact j) g st)
    (fun _ st ⟨j, g, hn, h⟩ => Eventually.monoR (step j g st h) fun _ h' =>
      h'.imp id fun ⟨j', g', h2, hlt⟩ => ⟨_, hn ▸ hlt, j', g', rfl, h2⟩) ⟨j, g, rfl, h⟩

/-- `Cfg.spec2` within `Rd` and `Wr`: each cut's step under `step1Acc`. -/
theorem Cfg.spec2Acc {Out : BitVec 64 → Prop} (node : Nat → Cut2)
    (heap : Nat → (Nat → BitVec 64) → BitVec 64 → Prop)
    (fact : Nat → (Nat → BitVec 64) → MachineData → Prop)
    (μ : Nat → (Nat → BitVec 64) → MachineData → Nat) {Q : MachineState → Prop}
    (step : ∀ j g st, At2 k m0 fsz Out (heap j) (node j) (fact j) g st →
      Eventually (step1Acc Rd Wr Host.exe) (fun st' => Q st' ∨ ∃ j' g',
        At2 k m0 fsz Out (heap j') (node j') (fact j') g' st' ∧ μ j' g' st'.data < μ j g st.data)
        st)
    {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (h : At2 k m0 fsz Out (heap j) (node j) (fact j) g st) :
    Eventually (step1Acc Rd Wr Host.exe) Q st :=
  loop (fun n st => ∃ j g, n = μ j g st.data ∧ At2 k m0 fsz Out (heap j) (node j) (fact j) g st)
    (fun _ st ⟨j, g, hn, h⟩ => Eventually.monoR (step j g st h) fun _ h' =>
      h'.imp id fun ⟨j', g', h2, hlt⟩ => ⟨_, hn ▸ hlt, j', g', rfl, h2⟩) ⟨j, g, rfl, h⟩

end

end NativeRustcX64.Sym.Cfg
