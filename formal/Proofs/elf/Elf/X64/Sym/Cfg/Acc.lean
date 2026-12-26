module

public import Elf.X64.Sym.Cfg.At
public import Elf.X64.Sym.Cfg.At2
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Div
public import Elf.X64.Sym.WalkAcc

/-!
# Functions by their cuts, with their accesses in given bytes

`At.walk`, `At2.walk`, `Cfg.spec` and `Cfg.spec2` for runs whose every step reads only bytes of `Rd`
and writes only bytes of `Wr` (`step1Acc`): a walk from a cut, given `Rd` holding every byte of every
region of the cut's environment and `Wr` every byte of every writable one (`walk_thenAcc`), and a
function as a table of cuts, each step under `step1Acc`. Under any step relation `tr` such steps
lift to: a walk (`At2.walkR`, `walk_thenR`), a block to a panic (`panic_walkR`), a call leaf
(`At2.callR`), a function as a table of cuts (`Cfg.spec2R`).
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

/-- Sequencing under any step relation: a run to `P`, then from each state of `P` a run to `Q`. -/
theorem _root_.Eventually.bindR {σ : Type} {R : σ → (σ → Prop) → Prop} {P Q : σ → Prop} {s : σ}
    (h : Eventually R P s) (k : ∀ s', P s' → Eventually R Q s') : Eventually R Q s :=
  eventually_trans _ _ _ _ h k

/-- A run within one environment's regions is one within another's with the same regions. -/
theorem _root_.Eventually.envCongr {env env' : Env} (hr : env.regions = env'.regions)
    (hro : env.roRegions = env'.roRegions) {exe : Executable} {P : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1Env env exe) P s) : Eventually (step1Env env' exe) P s := by
  have h1 : env.Rd = env'.Rd := by funext q; simp only [Env.Rd, hr]
  have h2 : env.Wr = env'.Wr := by funext q; simp only [Env.Wr, hr, hro]
  show Eventually (step1Acc env'.Rd env'.Wr exe) P s
  rw [← h1, ← h2]
  exact h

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

/-- `call_leaf` under any step relation: a walk's `call l` leaf, `l`'s contract `SpecR`, then `cont` from
the return. -/
theorem call_leafR [Host] {tr : MachineState → (MachineState → Prop) → Prop} {env : Env} {k : Nat} {l : Label}
    {i : Nat} {st : MachineState} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    {R : MachineState → Prop} (hpc : Stop.Ok env k st (.call l i))
    (hspec : SpecR tr (Kraken.Labels.label! l) P Q) (hP : P st.data)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 →
      Q st.data st'.data → Eventually tr R st') :
    Eventually tr R st :=
  call_thenR (env := env) hpc hspec hP cont

/-- `call_leafS` under any step relation: the callee's run under `tr` returns or reaches `Stp`. -/
theorem call_leafSR [Host] {tr : MachineState → (MachineState → Prop) → Prop} {env : Env} {k : Nat}
    {l : Label} {i : Nat} {st : MachineState} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} {R Stp : MachineState → Prop}
    (hpc : Stop.Ok env k st (.call l i))
    (hspec : ∀ m, P m → Eventually tr (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ Stp st)
      ⟨m, Kraken.Labels.label! l⟩)
    (hP : P st.data)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 →
      Q st.data st'.data → Eventually tr R st')
    (hstop : ∀ st', Stp st' → Eventually tr R st') :
    Eventually tr R st := by
  obtain ⟨m, pc⟩ := st
  obtain ⟨h1, h2⟩ := hpc
  simp only at h1
  subst h1
  exact eventually_trans _ _ _ _ (hspec m hP) fun st' h =>
    h.elim (fun h => cont st' (h.1.trans h2) h.2.1 h.2.2) (hstop st')

/-- **The cut `c`'s regions at ghosts `g` are within `Rd`**, its writable ones within `Wr`: what a walk
from `c` may read and write (`walk_thenAcc`). -/
def Cut.In (Rd Wr : BitVec 64 → Prop) (c : Cut) (g : Nat → BitVec 64) : Prop :=
  ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.regions g)[r]? = some (b, n) → ∀ i < n,
    Rd (b + BitVec.ofNat 64 i) ∧ (r ∉ c.ro → Wr (b + BitVec.ofNat 64 i))

section
variable {Rd Wr : BitVec 64 → Prop} {c : Cut} {g : Nat → BitVec 64}

/-- The regions of `c`'s environment are within `Rd`. -/
theorem Cut.In.rd (h : c.In Rd Wr g) (d : MachineData) (ret : BitVec 64) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.env g d ret).regions[r]? = some (b, n) →
      ∀ i < n, Rd (b + BitVec.ofNat 64 i) :=
  fun r b n hb i hi => (h r b n hb i hi).1

/-- The writable regions of `c`'s environment are within `Wr`. -/
theorem Cut.In.wr (h : c.In Rd Wr g) (d : MachineData) (ret : BitVec 64) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.env g d ret).regions[r]? = some (b, n) →
      r ∉ (c.env g d ret).roRegions → ∀ i < n, Wr (b + BitVec.ofNat 64 i) :=
  fun r b n hb hr i hi => (h r b n hb i hi).2 hr

/-- A cut with no region from `p` on has none new from `p` on. -/
theorem Cut.In.fresh_none {B : Cut} {g' : Nat → BitVec 64} {p : Nat} (hl : B.rs.length ≤ p) :
    ∀ r, p ≤ r → ∀ (b : BitVec 64) (n : Nat), (B.regions g')[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i) ∧ (r ∉ B.ro → Wr (b + BitVec.ofNat 64 i)) := by
  intro r hr b n hb
  rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hb
  cases hb

/-- **A cut's regions are within `Rd` and `Wr` after an edge**: its first `p`, `A`'s (`inherits`), each
writable only if `A`'s is (`roOk`); its new ones by `hf`. -/
theorem Cut.In.inherit [Kraken.Labels] {σ : List (Nat × Sym)} {ex : List Nat} {A B : Cut2}
    {g' : Nat → BitVec 64} {d : MachineData} {ret : BitVec 64} {p : Nat}
    (hv : GOk σ ex (A.env g d ret) g') (hinh : inherits σ ex A.toCut B.toCut p = true)
    (hro : roOk σ ex A.toCut B.toCut p = true) (hA : A.In Rd Wr g)
    (hf : ∀ r, p ≤ r → ∀ (b : BitVec 64) (n : Nat), (B.regions g')[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i) ∧ (r ∉ B.ro → Wr (b + BitVec.ofNat 64 i))) :
    B.In Rd Wr g' := by
  intro r b n hb i hi
  by_cases hr : r < p
  · obtain ⟨r', nA, hm, hA', hs⟩ := inherited hv hinh hr hb
    exact (hA r' b nA hA' i (by omega)).imp_right fun h hrB => h (roOk_spec hro hr hm hrB)
  · exact hf r (by omega) b n hb i hi

end

variable [Host] {Rd Wr : BitVec 64 → Prop} {k : Nat} {m0 : MachineData} {fsz : Nat}
  {rel : Option (BitVec 64 → Prop)}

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
    (hp : Placed code k) (hA : At2 k m0 fsz Out H A P g st rel) {lv : List Leaf}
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

/-- **A leaf at a cut, its regions within `Rd` and `Wr`**: `At2.next`'s edge keeps `Cut.In`, the new
regions by `hf`. -/
theorem Cut.In.next {A B : Cut2} {g : Nat → BitVec 64} {d : MachineData} {σ : List (Nat × Sym)} {p : Nat}
    {S : SState} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B p S lim = true) (hA : A.In Rd Wr g)
    (hf : ∀ r, p ≤ r → ∀ (b : BitVec 64) (n : Nat), (B.regions (gOf σ (A.envAt k g d)))[r]? = some (b, n) →
      ∀ i < n, Rd (b + BitVec.ofNat 64 i) ∧ (r ∉ B.ro → Wr (b + BitVec.ofNat 64 i))) :
    B.In Rd Wr (gOf σ (A.envAt k g d)) := by
  simp only [edgeOk2, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hinh⟩, hro⟩, -⟩, -⟩, -⟩ := hok
  exact Cut.In.inherit (fun _ _ => rfl) hinh hro hA hf

/-- `At2.walkAcc` for a cut whose regions are within `Rd` and `Wr` (`Cut.In`). -/
theorem At2.walkIn {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat}
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hp : Placed code k) (hA : At2 k m0 fsz Out H A P g st rel) (hin : A.In Rd Wr g) {lv : List Leaf}
    (hw : run code jt cuts A.i A.S = some lv)
    (hret : AllOf (fun lf => lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (A.envAt k g st.data) k st' →
      Eventually (step1Acc Rd Wr Host.exe) R st') lv) :
    Eventually (step1Acc Rd Wr Host.exe) R st :=
  At2.walkAcc hp hA hw hret (hin.rd _ _) (hin.wr _ _) cont

/-- **A walk from a cut under any step relation `tr`** that takes every step within `Rd` and `Wr`
(`hlift`), the cut's regions within them (`Cut.In`). -/
theorem At2.walkR {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) {code : List Directive}
    {jt : List (Nat × Nat)} {cuts : List Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hp : Placed code k) (hA : At2 k m0 fsz Out H A P g st rel)
    (hin : A.In Rd Wr g) {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv)
    (hret : AllOf (fun lf => lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually tr R st') lv) :
    Eventually tr R st := by
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Host.addrOf (k + A.i) := hA.pc
  subst hpc
  exact Eventually.thenR hlift (run_reachesAcc hp hw hA.wf (fun _ h => mem_of_allOf hret h) hA.m
    (hin.rd _ _) (hin.wr _ _)) fun st ⟨lf, hlf, h⟩ => mem_of_allOf cont hlf st h

/-- **A walk under any step relation `tr`** that takes every step within `Rd` and `Wr` (`hlift`),
from a state `S` describes in `env` (`walk_then`), `env`'s regions within them. -/
theorem walk_thenR {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) {code : List Directive}
    {jt : List (Nat × Nat)} {cuts : List Nat} {env : Env} (hp : Placed code k) {i : Nat} {S : SState}
    {lv : List Leaf} (hw : run code jt cuts i S = some lv) (hwf : env.WFRo)
    (hret : AllOf (fun lf => lf.stop.RetOk env k) lv)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      r ∉ env.roRegions → ∀ i < n, Wr (b + BitVec.ofNat 64 i))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data)
    {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds env k st' → Eventually tr R st') lv) :
    Eventually tr R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  exact Eventually.thenR hlift (run_reachesAcc hp hw hwf (fun _ h => mem_of_allOf hret h) hm hRd hWr)
    fun st ⟨lf, hlf, h⟩ => mem_of_allOf cont hlf st h

/-- **A block whose only leaf calls `l`** (`panic_walk`), under any step relation `tr` that takes every step
reading only `Rd` and writing only `Wr`, which hold `env`'s regions. -/
theorem panic_walkR {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) {code : List Directive}
    {jt : List (Nat × Nat)} {cuts : List Nat} {env : Env} {S : SState} (hp : Placed code k)
    (hwf : env.WFRo) (hS : stFree none S = true) {j r : Nat} {cs : List (SBool × Bool)} {S' : SState}
    {l : Label} (hw : run code jt cuts j S = some [⟨cs, S', .call l r⟩]) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + j)) (hm : Match env S st.data)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      r ∉ env.roRegions → ∀ i < n, Wr (b + BitVec.ofNat 64 i)) :
    Eventually tr (fun s => s.pc = Kraken.Labels.label! l) st :=
  walk_thenR (env := { env with ret := (Host.addrOf (k + r)).toBitVec }) hlift hp hw
    ⟨hwf.noWrap, hwf.mapped, hwf.disjointOf⟩ ⟨rfl, trivial⟩ hRd hWr hpc (Match.ret hm hS)
    ⟨fun _ ⟨_, _, hpc'⟩ => .done _ hpc'.1, trivial⟩

/-- **`At2.call` under any step relation `tr`**: the callee's contract a `SpecR tr`. -/
theorem At2.callR {tr : MachineState → (MachineState → Prop) → Prop} {Out : BitVec 64 → Prop}
    {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {S : SState} (hA : At2 k m0 fsz Out H A P g st rel) {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    {Qc : MachineData → MachineData → Prop}
    {l : Label} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop}
    (hspec : SpecR tr (Kraken.Labels.label! l) Pc Qc) (hPc : Pc st1.data)
    (hi : B.i = i) {σ : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)} {cp : List (Nat × Nat × Nat)} {Rc : BitVec 64 → Prop}
    (hok : callOk2 σ res resM A B p S lim clim cp = true)
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      CallEff (A.envAt k g st.data) Out m0 B (gC σ res resM (A.envAt k g st.data) st2.data) p clim
        Rc st1.data st2.data rel ∧
      (∀ c ∈ cp, ∀ j < c.2.2, st2.data.dmem.get?
        ((B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base c.1 +
          BitVec.ofNat 64 j) =
        st1.data.dmem.get? ((A.envAt k g st.data).base c.2.1 + BitVec.ofNat 64 j)) ∧
      Fresh2 m0 st2.data Out B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases,
        q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds,
        (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat <
          q.2) ∧
      (∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ clim) a ∨ H g a →
        InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty a ∨
          H' (gC σ res resM (A.envAt k g st.data) st2.data) a ∨ Out a ∨ Unm m0 a) ∧
      P' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually tr (fun st2 => At2 k m0 fsz Out H' B P' (gC σ res resM (A.envAt k g st.data) st2.data) st2 rel)
      st1 :=
  call_leafR hpc hspec hPc fun _ hpc2 hsp2 hq =>
    .done _ (At2.call_result hA hm hi hok hpc2 hsp2 hq hB)

/-- `Cfg.spec2` under any step relation `tr`. -/
theorem Cfg.spec2R {tr : MachineState → (MachineState → Prop) → Prop} {Out : BitVec 64 → Prop}
    (node : Nat → Cut2) (heap : Nat → (Nat → BitVec 64) → BitVec 64 → Prop)
    (fact : Nat → (Nat → BitVec 64) → MachineData → Prop)
    (μ : Nat → (Nat → BitVec 64) → MachineData → Nat) {Q : MachineState → Prop}
    (step : ∀ j g st, At2 k m0 fsz Out (heap j) (node j) (fact j) g st rel →
      Eventually tr (fun st' => Q st' ∨ ∃ j' g',
        At2 k m0 fsz Out (heap j') (node j') (fact j') g' st' rel ∧ μ j' g' st'.data < μ j g st.data) st)
    {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (h : At2 k m0 fsz Out (heap j) (node j) (fact j) g st rel) : Eventually tr Q st :=
  loop (fun n st => ∃ j g, n = μ j g st.data ∧
      At2 k m0 fsz Out (heap j) (node j) (fact j) g st rel)
    (fun _ st ⟨j, g, hn, h⟩ => Eventually.monoR (step j g st h) fun _ h' =>
      h'.imp id fun ⟨j', g', h2, hlt⟩ => ⟨_, hn ▸ hlt, j', g', rfl, h2⟩) ⟨j, g, rfl, h⟩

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

end

end NativeRustcX64.Sym.Cfg
