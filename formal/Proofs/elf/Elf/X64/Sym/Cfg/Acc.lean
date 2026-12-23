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

/-- Byte `i` of the `n` bytes from `b`, `i < n`, is in their range. -/
theorem inRange_base_add {b : BitVec 64} {n i : Nat} (hi : i < n) : InRange b n (b + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

/-- A run under `R₁`, each step of which is one of `R₂`, then a run under `R₂`. -/
theorem _root_.Eventually.thenR {σ : Type} {R₁ R₂ : σ → (σ → Prop) → Prop} {P Q : σ → Prop} {s : σ}
    (hlift : ∀ s P, R₁ s P → R₂ s P) (h : Eventually R₁ P s) (k : ∀ s', P s' → Eventually R₂ Q s') :
    Eventually R₂ Q s :=
  eventually_trans _ _ _ _ (h.of_imp hlift) k

/-- **`Spec` under any step relation `tr`**: from `entry`, from each state `P` holds of, the run under
`tr` returns, RSP 8 above, in a state `Q` relates to the entry's. `Spec entry P Q` is
`SpecR (step1 Host.exe) entry P Q`. -/
def SpecR (tr : MachineState → (MachineState → Prop) → Prop) (entry : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually tr (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data)
    ⟨m, entry⟩

/-- `call_then` under any step relation: a block's `call l` exit, `l`'s contract `SpecR`, then `cont`
from the return. -/
theorem call_thenR [Kraken.Labels] {tr : MachineState → (MachineState → Prop) → Prop} {env : Env} {l : Label}
    {next : Int64} {st : MachineState} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    {R : MachineState → Prop} (hpc : PcOk env (.call l) next st)
    (hspec : SpecR tr (Kraken.Labels.label! l) P Q) (hP : P st.data)
    (cont : ∀ st', st'.pc = next → rspOf st'.data = rspOf st.data + 8#64 → Q st.data st'.data →
      Eventually tr R st') :
    Eventually tr R st := by
  obtain ⟨m, pc⟩ := st
  obtain ⟨hpc1, hpc2⟩ := hpc
  simp only at hpc1
  subst hpc1
  exact eventually_trans _ _ _ _ (hspec m hP) fun st' h => cont st' (h.1.trans hpc2) h.2.1 h.2.2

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
