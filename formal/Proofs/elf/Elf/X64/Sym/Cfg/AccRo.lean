module

public import Elf.X64.Sym.Cfg.Acc
public import Elf.X64.Sym.Cfg.Div

/-!
# A walk re-run with more read-only regions

The executor refuses a store to a read-only region (`SState.roRegions`) and reads the list nowhere else.
A walk run from `S` with more regions read-only (`runRo`: the run from `{S with roRegions := ro}`, its leaves'
read-only regions set back to `S`'s) that has the leaves of the run from `S` witnesses that no step of the
walk stores to the added regions: its steps write only the regions writable in `ro`.

- `run_reachesRo`: `run_reachesAcc` with `Wr` holding only the regions writable in `ro`;
- `walk_thenRo`, `At2.walkRo`, `panic_walkRo`: `walk_thenR`, `At2.walkR`, `panic_walkR` so;
- `Cut.roSub`, `Cut.In.rdRo`, `Cut.In.wrRo`: a cut's regions within `Rd` and `Wr`, `ro` read-only (`Cut.In` of the cut with
  `ro`).

Under `ro` the environment is `env` with `roRegions := ro`, whose symbolic values are `env`'s
(`eval_withRo`), so the state `S` describes in `env` it describes there (`Match.withRo`), and back.
-/

namespace NativeRustcX64.Sym

@[expose] public section

/-- A leaf with its state's read-only regions `ro`. -/
def Leaf.withRo (ro : List Nat) (lf : Leaf) : Leaf := { lf with S := { lf.S with roRegions := ro } }

/-- **The walk from `S` with the regions `ro` read-only**, its leaves' read-only regions set back to `S`'s. -/
def runRo (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat) (i : Nat) (S : SState)
    (ro : List Nat) (fuel : Nat := 100000) : Option (List Leaf) :=
  (run code jt cuts i { S with roRegions := ro } fuel).map (List.map (Leaf.withRo S.roRegions))

end

public section

variable [Kraken.Labels] {env : Env} (ro : List Nat)

mutual
/-- A symbolic value's value does not read the read-only regions. -/
theorem eval_withRo : ∀ s : Sym, s.eval { env with roRegions := ro } = s.eval env
  | .lit _ => rfl
  | .reg _ => rfl
  | .var _ => rfl
  | .ptr _ _ => rfl
  | .label _ => rfl
  | .load _ _ _ => rfl
  | .loadx r off idx n => by
    simp only [Sym.eval]
    rw [eval_withRo idx]
    rfl
  | .retAddr => rfl
  | .vreg _ _ => rfl
  | .bin op w a b => by
    simp only [Sym.eval]
    rw [eval_withRo a, eval_withRo b]
  | .un op w a => by
    simp only [Sym.eval]
    rw [eval_withRo a]
  | .tern op w a b c => by
    simp only [Sym.eval]
    rw [eval_withRo a, eval_withRo b, eval_withRo c]
  | .ite c a b => by
    simp only [Sym.eval]
    rw [evalB_withRo c, eval_withRo a, eval_withRo b]

/-- A symbolic boolean's value does not read the read-only regions. -/
theorem evalB_withRo : ∀ b : SBool, b.eval { env with roRegions := ro } = b.eval env
  | .lit _ => rfl
  | .not b => by
    simp only [SBool.eval]
    rw [evalB_withRo b]
  | .and b c => by
    simp only [SBool.eval]
    rw [evalB_withRo b, evalB_withRo c]
  | .or b c => by
    simp only [SBool.eval]
    rw [evalB_withRo b, evalB_withRo c]
  | .beq b c => by
    simp only [SBool.eval]
    rw [evalB_withRo b, evalB_withRo c]
  | .ite c a b => by
    simp only [SBool.eval]
    rw [evalB_withRo c, evalB_withRo a, evalB_withRo b]
  | .cmp op w a b => by
    simp only [SBool.eval]
    rw [eval_withRo a, eval_withRo b]
  | .msb w a => by
    simp only [SBool.eval]
    rw [eval_withRo a]
  | .flagCF => rfl
  | .flagZF => rfl
  | .flagSF => rfl
  | .flagOF => rfl
end

variable {ro}

/-- **A state describes the machine with any read-only regions**, the environment's and the state's the same. -/
theorem Match.withRo {S : SState} {m : MachineData} (hm : Match env S m) :
    Match { env with roRegions := ro } { S with roRegions := ro } m where
  regs r v h := (hm.regs r v h).trans (eval_withRo ro v).symm
  flags := by
    obtain ⟨h1, h2, h3, h4⟩ := hm.flags
    exact ⟨fun b hb => (h1 b hb).trans (evalB_withRo ro b).symm,
      fun b hb => (h2 b hb).trans (evalB_withRo ro b).symm,
      fun b hb => (h3 b hb).trans (evalB_withRo ro b).symm,
      fun b hb => (h4 b hb).trans (evalB_withRo ro b).symm⟩
  regions := hm.regions
  mem r b n hb i hi := by
    rw [hm.mem r b n hb i hi]
    unfold memByte
    cases findWrite r i S.mem with
    | none => rfl
    | some p => simp only [eval_withRo]
  labels := hm.labels
  bounds x n h := by rw [eval_withRo]; exact hm.bounds x n h
  aliases x r o h := by rw [eval_withRo]; exact hm.aliases x r o h
  outside := hm.outside
  known w hw i hi := by rw [eval_withRo]; exact hm.known w hw i hi
  roRegions := rfl
  vregs r ls h i hi := by rw [eval_withRo]; exact hm.vregs r ls h i hi
  df := hm.df

omit [Kraken.Labels] in
/-- With more read-only regions, an environment stays well formed. -/
theorem Env.WFRo.withRo (hwf : env.WFRo) (hsub : ∀ r ∈ env.roRegions, r ∈ ro) :
    ({ env with roRegions := ro } : Env).WFRo :=
  ⟨hwf.noWrap, hwf.mapped, fun r r' b b' n n' hr hne h1 h2 =>
    hwf.disjointOf r r' b b' n n' (fun h => hr (hsub r h)) hne h1 h2⟩

end

public section

variable [Host] {env : Env} {Rd Wr : BitVec 64 → Prop}
variable {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}

/-- A leaf of the walk with the regions `ro` read-only holds in `env` once its read-only regions are
`env`'s. -/
theorem Leaf.Holds.ofRo {ro : List Nat} {lf : Leaf} {st : MachineState}
    (h : lf.Holds { env with roRegions := ro } k st) : (lf.withRo env.roRegions).Holds env k st := by
  obtain ⟨hm, hc, hs⟩ := h
  refine ⟨hm.withRo (ro := env.roRegions), ?_, ?_⟩
  · show CondsOk env lf.conds
    simpa only [CondsOk, evalB_withRo] using hc
  · show lf.stop.Ok env k st
    cases hst : lf.stop with
    | callAt t i => rw [hst] at hs; simpa only [Stop.Ok, eval_withRo] using hs
    | jmpAt t => rw [hst] at hs; simpa only [Stop.Ok, eval_withRo] using hs
    | ret a => rw [hst] at hs; simpa only [Stop.Ok, eval_withRo] using hs
    | _ => rw [hst] at hs; exact hs

/-- **A walk's leaves, reached, writing only the regions writable in `ro`**: `run_reachesAcc` for the leaves
of the walk from `S` with the regions `ro` read-only (`runRo`), `ro` holding `env`'s. -/
theorem run_reachesRo (hp : Placed code k) {i : Nat} {S : SState} {ro : List Nat} {lv : List Leaf}
    {fuel : Nat} (hw : runRo code jt cuts i S ro fuel = some lv) (hwf : env.WFRo)
    (hsub : ∀ r ∈ env.roRegions, r ∈ ro) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) {m : MachineData}
    (hm : Match env S m)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      r ∉ ro → ∀ i < n, Wr (b + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st ↦ ∃ lf ∈ lv, lf.Holds env k st)
      ⟨m, Host.addrOf (k + i)⟩ := by
  obtain ⟨lv', hw', rfl⟩ := Option.map_eq_some_iff.mp hw
  rw [hm.roRegions] at hret ⊢
  refine (run_reachesAcc (env := { env with roRegions := ro }) hp hw' (hwf.withRo hsub)
    (fun lf hlf => hret (lf.withRo env.roRegions) (List.mem_map_of_mem hlf)) hm.withRo hRd hWr).monoR fun st ⟨lf, hlf, h⟩ =>
      ⟨_, List.mem_map_of_mem hlf, h.ofRo⟩

/-- `walk_thenR` for the walk with the regions `ro` read-only (`run_reachesRo`). -/
theorem walk_thenRo {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) (hp : Placed code k) {i : Nat} {S : SState}
    {ro : List Nat} {lv : List Leaf} (hw : runRo code jt cuts i S ro = some lv) (hwf : env.WFRo)
    (hsub : ∀ r ∈ env.roRegions, r ∈ ro) (hret : AllOf (fun lf => lf.stop.RetOk env k) lv)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      r ∉ ro → ∀ i < n, Wr (b + BitVec.ofNat 64 i))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data)
    {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds env k st' → Eventually tr R st') lv) :
    Eventually tr R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  exact Eventually.thenR hlift (run_reachesRo hp hw hwf hsub (fun _ h => mem_of_allOf hret h) hm hRd hWr)
    fun st ⟨lf, hlf, h⟩ => mem_of_allOf cont hlf st h

/-- The read-only regions of `c`'s environment are within `ro` if `c`'s are. -/
theorem Cfg.Cut.roSub {c : Cfg.Cut} {ro : List Nat} (h : ∀ r ∈ c.ro, r ∈ ro) (k : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : ∀ r ∈ (c.envAt k g d).roRegions, r ∈ ro :=
  h

/-- The regions of `c`'s environment are within `Rd`, by `Cut.In` with the regions `ro` read-only. -/
theorem Cfg.Cut.In.rdRo {c : Cfg.Cut} {ro : List Nat} {g : Nat → BitVec 64}
    (h : Cfg.Cut.In Rd Wr { c with ro := ro } g) (k : Nat) (d : MachineData) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.envAt k g d).regions[r]? = some (b, n) →
      ∀ i < n, Rd (b + BitVec.ofNat 64 i) :=
  fun r b n hb i hi => (h r b n hb i hi).1

/-- The regions of `c`'s environment writable in `ro` are within `Wr`, by `Cut.In` with the regions `ro`
read-only. -/
theorem Cfg.Cut.In.wrRo {c : Cfg.Cut} {ro : List Nat} {g : Nat → BitVec 64}
    (h : Cfg.Cut.In Rd Wr { c with ro := ro } g) (k : Nat) (d : MachineData) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.envAt k g d).regions[r]? = some (b, n) → r ∉ ro →
      ∀ i < n, Wr (b + BitVec.ofNat 64 i) :=
  fun r b n hb hr i hi => (h r b n hb i hi).2 hr

/-- `Cfg.At2.walkR` for the walk with the regions `ro` read-only (`run_reachesRo`), the cut's regions
within `Rd` and `Wr` with `ro` read-only. -/
theorem Cfg.At2.walkRo {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) {m0 : MachineData} {fsz : Nat}
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cfg.Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hp : Placed code k) {rel : Option (BitVec 64 → Prop)}
    (hA : Cfg.At2 k m0 fsz Out H A P g st rel) {ro : List Nat}
    (hsub : ∀ r ∈ A.ro, r ∈ ro) (hin : Cfg.Cut.In Rd Wr { A.toCut with ro := ro } g) {lv : List Leaf}
    (hw : runRo code jt cuts A.i A.S ro = some lv)
    (hret : AllOf (fun lf => lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually tr R st') lv) :
    Eventually tr R st :=
  walk_thenRo hlift hp hw hA.wf hsub hret (hin.rdRo k st.data) (hin.wrRo k st.data) hA.pc hA.m cont

/-- `panic_walkR` for the walk with the regions `ro` read-only (`run_reachesRo`). -/
theorem panic_walkRo {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) (hp : Placed code k)
    (hwf : env.WFRo) {S : SState} (hS : stFree none S = true) {ro : List Nat}
    (hsub : ∀ r ∈ env.roRegions, r ∈ ro) {j r : Nat} {cs : List (SBool × Bool)} {S' : SState}
    {l : Label} (hw : runRo code jt cuts j S ro = some [⟨cs, S', .call l r⟩]) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + j)) (hm : Match env S st.data)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      r ∉ ro → ∀ i < n, Wr (b + BitVec.ofNat 64 i)) :
    Eventually tr (fun s => s.pc = Kraken.Labels.label! l) st :=
  walk_thenRo (env := { env with ret := (Host.addrOf (k + r)).toBitVec }) hlift hp hw
    ⟨hwf.noWrap, hwf.mapped, hwf.disjointOf⟩ hsub ⟨rfl, trivial⟩ hRd hWr hpc (Match.ret hm hS)
    ⟨fun _ ⟨_, _, hpc'⟩ => .done _ hpc'.1, trivial⟩

end

end NativeRustcX64.Sym
