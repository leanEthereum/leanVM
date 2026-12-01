module

public import X86.Sym.Run
meta import Lean.Elab.Deriving.ToExpr

/-!
# Walks: a function run from one cut to the next

`run code jt cuts i S` runs the symbolic executor over the function `code` from its directive `i`, one environment for
the whole walk: through fall-throughs, jumps and both sides of each conditional branch, until each path reaches a cut
(a directive index in `cuts`, typically a loop's head), a call, a return, a jump out of the function or a directive the
executor cannot run (`ud2` on a panic path, which the proof shows unreachable from the path's conditions). It gives the
leaves: each path's state, the branch conditions it took and where it stopped. `jt` maps the index of each branch to
its target label's index (`X86.Code.F.*.jumps`, written by `lake exe ingest`); the walk checks each target is that
label, so `jt` is only a hint.

`walk_then`: from a machine state at directive `i` that `S` describes, the machine reaches one of the leaves. The
proof continues from each leaf in turn: `cont` is a conjunction over the literal leaves, one goal each.

`sym_walk name := run ...` (`X86.Sym.WalkCmd`) adds `name : run ... = some leaves`, the leaves literal, checked by the kernel; each
distinct state of the leaves is a definition, `name.S0`, `name.S1`, ...; `walk_conds` reads a leaf's conditions.
-/

namespace X86.Sym

@[expose] public section

/-- Where a path of a walk stops. -/
inductive Stop
  /-- At directive `i`, a cut. -/
  | at (i : Nat)
  /-- `call l`, returning to directive `i`. -/
  | call (l : Label) (i : Nat)
  /-- `ret` to the address `a` it popped. -/
  | ret (a : Sym)
  /-- A jump to `l`, a label outside the jump table. -/
  | out (l : Label)
  /-- At directive `i`, which the executor cannot run (`ud2`, an unsupported instruction). -/
  | stuck (i : Nat)
  deriving DecidableEq, Repr, Lean.ToExpr

/-- A path of a walk: the branch conditions it took (each with its value, newest first), its state and its stop. -/
structure Leaf where
  conds : List (SBool × Bool)
  S : SState
  stop : Stop
  deriving DecidableEq, Repr, Lean.ToExpr

/-- Continue at directive `j`: a leaf at a cut, else `rec`. -/
def goOn (cuts : List Nat) (rec : List (SBool × Bool) → Nat → List Directive → SState → Option (List Leaf))
    (cs : List (SBool × Bool)) (j : Nat) (ds : List Directive) (S : SState) : Option (List Leaf) :=
  if cuts.contains j then some [⟨cs, S, .at j⟩] else rec cs j ds S

/-- Continue at `l`, the target of the branch at directive `i`. -/
def goTo (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat)
    (rec : List (SBool × Bool) → Nat → List Directive → SState → Option (List Leaf))
    (cs : List (SBool × Bool)) (i : Nat) (l : Label) (S : SState) : Option (List Leaf) :=
  match jt.lookup i with
  | none => some [⟨cs, S, .out l⟩]
  | some j =>
    match code[j]? with
    | some (.label l') => if l' = l then goOn cuts rec cs j (code.drop j) S else none
    | _ => none

/-- The leaves of the walk from directive `i`, `ds` the suffix of `code` from it, `cs` the conditions so far, at most
`fuel` directives along each path. -/
def walk (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat) :
    Nat → List (SBool × Bool) → Nat → List Directive → SState → Option (List Leaf)
  | 0, _, _, _, _ => none
  | _ + 1, _, _, [], _ => none
  | fuel + 1, cs, i, d :: ds, S =>
    match stepD d S with
    | some (S', .fall) => goOn cuts (walk code jt cuts fuel) cs (i + 1) ds S'
    | some (S', .jump l) => goTo code jt cuts (walk code jt cuts fuel) cs i l S'
    | some (S', .cond (.lit true) l) => goTo code jt cuts (walk code jt cuts fuel) cs i l S'
    | some (S', .cond (.lit false) _) => goOn cuts (walk code jt cuts fuel) cs (i + 1) ds S'
    | some (S', .cond c l) => do
      let a ← goTo code jt cuts (walk code jt cuts fuel) ((c, true) :: cs) i l S'
      let b ← goOn cuts (walk code jt cuts fuel) ((c, false) :: cs) (i + 1) ds S'
      some (a ++ b)
    | some (S', .call l) => some [⟨cs, S', .call l (i + 1)⟩]
    | some (S', .ret a) => some [⟨cs, S', .ret a⟩]
    | none => some [⟨cs, S, .stuck i⟩]

/-- **The walk** from directive `i` of `code` to the cuts, at most `fuel` directives along a path: a branch whose
condition the executor folds to a constant takes one side, so loops of constant trip count unroll. Unchecked: `run`
for `exemptL`'s own code, in a host of traps (`run_reachesU`). -/
def runU (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat) (i : Nat) (S : SState)
    (fuel : Nat := 100000) : Option (List Leaf) :=
  walk code jt cuts fuel [] i (code.drop i) S

/-- **The walk** (`runU`) of a function whose code starts with a label and holds no `exemptL` (`noExempt`), so that it
is sound in a view host (`walk_then`); `none` for other code. -/
def run (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat) (i : Nat) (S : SState)
    (fuel : Nat := 100000) : Option (List Leaf) :=
  if noExempt code then runU code jt cuts i S fuel else none

theorem run_eq {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {i : Nat} {S : SState}
    {fuel : Nat} {lv : List Leaf} (hw : run code jt cuts i S fuel = some lv) :
    noExempt code = true ∧ walk code jt cuts fuel [] i (code.drop i) S = some lv := by
  unfold run at hw
  split at hw
  · exact ⟨‹_›, hw⟩
  · cases hw

/-- The conditions hold. -/
def CondsOk [Labels] (env : Env) (cs : List (SBool × Bool)) : Prop := AllOf (fun p => p.1.eval env = p.2) cs

section
variable [XHost0]

/-- The machine state is where the stop says, `code` placed at `k`. -/
def Stop.Ok (env : Env) (k : Nat) (st : MachineState) : Stop → Prop
  | .at i => st.pc = Host.addrOf (k + i)
  | .call l i => st.pc = Labels.label l ∧ retOf st.data = Host.addrOf (k + i)
  | .ret a => st.pc = Int64.ofBitVec (a.eval env)
  | .out l => st.pc = Labels.label l
  | .stuck i => st.pc = Host.addrOf (k + i)

/-- A call pushes the environment's return address, which must be the one after it. -/
def Stop.RetOk (env : Env) (k : Nat) : Stop → Prop
  | .call _ i => env.ret = (Host.addrOf (k + i)).toBitVec
  | _ => True

/-- The machine state is at the leaf: its state describes it, its conditions hold, at its stop. -/
def Leaf.Holds (env : Env) (k : Nat) (lf : Leaf) (st : MachineState) : Prop :=
  Match env lf.S st.data ∧ CondsOk env lf.conds ∧ lf.stop.Ok env k st

variable {env : Env} {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}

/-- The walk's claim from directive `i`, for the leaves `lv`. -/
abbrev Reaches (env : Env) (k : Nat) (lv : List Leaf) (i : Nat) (m : MachineData) : Prop :=
  Eventually (stepX) (fun st => ∃ lf ∈ lv, lf.Holds env k st) ⟨m, Host.addrOf (k + i)⟩

/-- What a sound continuation `rec` gives. -/
abbrev RecOk (env : Env) (code : List Directive) (k : Nat)
    (rec : List (SBool × Bool) → Nat → List Directive → SState → Option (List Leaf)) : Prop :=
  ∀ cs j ds S lv, rec cs j ds S = some lv → code.drop j = ds → (∀ lf ∈ lv, lf.stop.RetOk env k) →
    CondsOk env cs → ∀ m, Match env S m → Reaches env k lv j m

theorem goOn_ok {rec} (hrec : RecOk env code k rec) {cs j ds S lv} (h : goOn cuts rec cs j ds S = some lv)
    (hds : code.drop j = ds) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) (hcs : CondsOk env cs) {m : MachineData}
    (hm : Match env S m) : Reaches env k lv j m := by
  unfold goOn at h
  split at h
  · cases h
    exact .done _ ⟨_, List.mem_singleton_self _, hm, hcs, rfl⟩
  · exact hrec cs j ds S lv h hds hret hcs m hm

theorem goTo_ok (hp : Placed code k) {rec} (hrec : RecOk env code k rec) {cs i l S lv}
    (h : goTo code jt cuts rec cs i l S = some lv) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) (hcs : CondsOk env cs)
    {st : MachineState} (hm : Match env S st.data) (hpc : st.pc = Labels.label l) :
    Eventually (stepX) (fun st => ∃ lf ∈ lv, lf.Holds env k st) st := by
  unfold goTo at h
  split at h
  · cases h
    exact .done _ ⟨_, List.mem_singleton_self _, hm, hcs, hpc⟩
  · rename_i j _
    split at h
    · rename_i l' hl
      split at h
      · rename_i hll
        subst hll
        obtain ⟨d, pc⟩ := st
        simp only at hpc
        rw [hp.label hl] at hpc
        subst hpc
        exact goOn_ok hrec h rfl hret hcs hm
      · cases h
    · cases h

/-- **The walk is sound.** -/
theorem walk_ok (hp : Placed code k) (hxo : ∀ i < code.length, ExtOkAt (k + i)) (hwf : env.WF) :
    ∀ fuel, RecOk env code k (walk code jt cuts fuel) := by
  intro fuel
  induction fuel with
  | zero => intro cs j ds S lv h; simp [walk] at h
  | succ fuel ih =>
    intro cs i ds S lv h hds hret hcs m hm
    cases ds with
    | nil => simp [walk] at h
    | cons d ds =>
      have hk : (d :: ds).IsInfixAt Host.prog (k + i) :=
        List.IsInfixAt.trans ⟨[], by rw [hds, List.append_nil]⟩ hp.1 (List.cons_ne_nil _ _)
      have hds' : code.drop (i + 1) = ds := List.drop_succ_of hds
      have hxi : ExtOkAt (k + i) := hxo i (by
        have := congrArg List.length hds
        simp only [List.length_drop, List.length_cons] at this
        omega)
      simp only [walk] at h
      split at h
      · rename_i S' hd
        refine eventually_trans _ _ _ _ (stepD_ok hk hxi hwf hm hd nofun) fun st ⟨hm1, hpc⟩ => ?_
        obtain ⟨m1, pc⟩ := st
        simp only [PcOk] at hpc
        subst hpc
        exact goOn_ok ih h hds' hret hcs hm1
      · rename_i S' l hd
        exact eventually_trans _ _ _ _ (stepD_ok hk hxi hwf hm hd nofun) fun st ⟨hm1, hpc⟩ =>
          goTo_ok hp ih h hret hcs hm1 hpc
      · rename_i S' l hd
        exact eventually_trans _ _ _ _ (stepD_ok hk hxi hwf hm hd nofun) fun st ⟨hm1, hpc⟩ =>
          goTo_ok hp ih h hret hcs hm1 (by simpa only [PcOk, SBool.eval, ↓reduceIte] using hpc)
      · rename_i S' l hd
        refine eventually_trans _ _ _ _ (stepD_ok hk hxi hwf hm hd nofun) fun st ⟨hm1, hpc⟩ => ?_
        obtain ⟨m1, pc⟩ := st
        simp only [PcOk, SBool.eval, Bool.false_eq_true, ↓reduceIte] at hpc
        subst hpc
        exact goOn_ok ih h hds' hret hcs hm1
      · rename_i S' c l hc1 hc2 hd
        cases ha : goTo code jt cuts (walk code jt cuts fuel) ((c, true) :: cs) i l S' with
        | none => simp [ha] at h
        | some a =>
          cases hb : goOn cuts (walk code jt cuts fuel) ((c, false) :: cs) (i + 1) ds S' with
          | none => simp [ha, hb] at h
          | some b =>
            simp only [ha, hb] at h
            cases h
            refine eventually_trans _ _ _ _ (stepD_ok hk hxi hwf hm hd nofun) fun st ⟨hm1, hpc⟩ => ?_
            simp only [PcOk] at hpc
            cases hc : c.eval env
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpc
              obtain ⟨m1, pc⟩ := st
              simp only at hpc
              subst hpc
              exact Eventually.mono (goOn_ok ih hb hds' (fun lf h => hret lf (List.mem_append_right _ h))
                ⟨hc, hcs⟩ hm1) fun _ ⟨lf, hlf, h⟩ => ⟨lf, List.mem_append_right _ hlf, h⟩
            · simp only [hc, ↓reduceIte] at hpc
              exact Eventually.mono (goTo_ok hp ih ha (fun lf h => hret lf (List.mem_append_left _ h))
                ⟨hc, hcs⟩ hm1 hpc) fun _ ⟨lf, hlf, h⟩ => ⟨lf, List.mem_append_left _ hlf, h⟩
      · rename_i S' l hd
        cases h
        exact Eventually.mono (stepD_ok hk hxi hwf hm hd fun _ _ => hret _ (List.mem_singleton_self _))
          fun st ⟨hm1, hpc⟩ => ⟨_, List.mem_singleton_self _, hm1, hcs, hpc⟩
      · rename_i S' a hd
        cases h
        exact Eventually.mono (stepD_ok hk hxi hwf hm hd nofun)
          fun st ⟨hm1, hpc⟩ => ⟨_, List.mem_singleton_self _, hm1, hcs, hpc⟩
      · cases h
        exact .done _ ⟨_, List.mem_singleton_self _, hm, hcs, rfl⟩

end

section
variable [XHostV]
variable {env : Env} {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}

/-- **A walk run from a machine state**: from a state `S` describes at directive `i`, the machine reaches one of the
leaves, and `cont` goes on from each. -/
theorem walk_then (hp : Placed code k) {i : Nat} {S : SState} {lv : List Leaf}
    (hw : run code jt cuts i S = some lv)
    (hwf : env.WF) (hret : AllOf (fun lf => lf.stop.RetOk env k) lv) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds env k st' → Eventually (stepX) R st') lv) :
    Eventually (stepX) R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  obtain ⟨hne, hw⟩ := run_eq hw
  exact Eventually.bind (walk_ok hp (fun _ hi => ExtOkAt.of_code hp.1 hne hi) hwf _ [] i _ S lv hw rfl
    (fun _ h => mem_of_allOf hret h) trivial d hm)
    fun st ⟨lf, hlf, h⟩ => mem_of_allOf cont hlf st h

/-- **A walk run, its leaves by a property**: as `walk_then`, the continuation given for every leaf at once, for a walk
whose leaves are not known one by one (one walk of a decided family). -/
theorem walk_cases (hp : Placed code k) {i : Nat} {S : SState} {lv : List Leaf}
    (hw : run code jt cuts i S = some lv)
    (hwf : env.WF) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st', lf.Holds env k st' → Eventually (stepX) R st') :
    Eventually (stepX) R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  obtain ⟨hne, hw⟩ := run_eq hw
  exact Eventually.bind (walk_ok hp (fun _ hi => ExtOkAt.of_code hp.1 hne hi) hwf _ [] i _ S lv hw rfl hret trivial d
    hm) fun st ⟨lf, hlf, h⟩ => cont lf hlf st h

/-- **A walk's leaves, reached**: from a state `S` describes at directive `i`, the machine reaches one of them. -/
theorem run_reaches (hp : Placed code k) {i : Nat} {S : SState} {lv : List Leaf} {fuel : Nat}
    (hw : run code jt cuts i S fuel = some lv) (hwf : env.WF) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k)
    {m : MachineData} (hm : Match env S m) :
    Eventually (stepX) (fun st => ∃ lf ∈ lv, lf.Holds env k st) ⟨m, Host.addrOf (k + i)⟩ :=
  walk_ok hp (fun _ hi => ExtOkAt.of_code hp.1 (run_eq hw).1 hi) hwf _ [] i _ S lv (run_eq hw).2 rfl hret trivial m hm

/-- **A call leaf**: the callee's contract takes the machine to the directive after the call, with RSP 8 above, and
`cont` from there. -/
theorem call_leaf {l : Label} {i : Nat} {st : MachineState} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} {R : MachineState → Prop} (hpc : Stop.Ok env k st (.call l i))
    (hspec : Spec (Labels.label l) P Q) (hP : P st.data)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 → Q st.data st'.data →
      Eventually (stepX) R st') :
    Eventually (stepX) R st :=
  call_then (env := env) hpc hspec hP cont

end

section
variable [XHost0] [TrapHost] {env : Env} {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}

/-- **An unchecked walk's leaves, reached**, in a host of traps: `run_reaches` for `runU` (`exemptL`'s own code). -/
theorem run_reachesU (hp : Placed code k) {i : Nat} {S : SState} {lv : List Leaf} {fuel : Nat}
    (hw : runU code jt cuts i S fuel = some lv) (hwf : env.WF) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k)
    {m : MachineData} (hm : Match env S m) :
    Eventually (stepX) (fun st => ∃ lf ∈ lv, lf.Holds env k st) ⟨m, Host.addrOf (k + i)⟩ :=
  walk_ok hp (fun _ _ => ExtOkAt.of_trapH _) hwf _ [] i _ S lv hw rfl hret trivial m hm

end

end

/-! ## Tactics -/

/-- Closes `walk_then`'s side condition on calls' return addresses, the environment's `ret` a literal. -/
macro "walk_ret" : tactic =>
  `(tactic| (simp only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true, true_and]) <;> rfl)

/-- A leaf's branch conditions, `h : CondsOk env cs`, as plain facts over the environment's registers. -/
macro "walk_conds" " at " h:ident : tactic =>
  `(tactic| simp only [CondsOk, AllOf, Sym.eval, SBool.eval, BinOp.apply, UnOp.apply, CmpOp.apply, low_W64, ext_W64,
    Env.ofMachine_regs, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq,
    beq_eq_false_iff_ne, and_true, ne_eq]
    at $h:ident)

end X86.Sym
