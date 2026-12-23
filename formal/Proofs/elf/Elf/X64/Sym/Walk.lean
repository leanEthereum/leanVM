module

public import Elf.X64.Sym.Sound
public import Elf.X64.Sym.Run
public import Elf.X64.Sym.Exec
meta import Lean.Elab.Deriving.ToExpr

/-!
# Walks: a function run from one cut to the next

`run code jt cuts i S` runs the symbolic executor over the function `code` from its directive `i`,
one environment for the whole walk: through fall-throughs, jumps and both sides of each conditional
branch, until each path reaches a cut (a directive index in `cuts`, typically a loop's head), a
call, a return, a jump out of the function or a directive the executor cannot run (`ud2` on a panic
path, which the proof shows unreachable from the path's conditions). It gives the leaves: each
path's state, the branch conditions it took and where it stopped. `jt` maps the index of each branch
to its target label's index; the walk checks each target is that label, so `jt` is only a hint
(`jumpTable` computes one). The kernel computes `jumpTable code` by a search of the code per jump,
which in a function of thousands of directives costs seconds to gigabytes per walk; an ingested
prover function carries its table written out, `F.jumpTargets`, which a walk takes instead
(`run F.code F.jumpTargets ...`): it needs no proof, being only a hint.

`walk_then`: from a machine state at directive `i` that `S` describes, the machine reaches one of
the leaves. `run_reachesE`: each step on the way reads only bytes of the environment's regions and
writes only bytes of its writable regions (`step1Env`); `Elf.X64.Sym.WalkAcc` and
`Elf.X64.Sym.WalkIn` restate it for any sets holding those bytes. The proof continues from each leaf in turn: `cont` is a conjunction over the literal
leaves, one goal each.

`sym_walk name := run ...` (`Elf.X64.Sym.WalkCmd`) adds `name : run ... = some leaves`, the leaves
literal, checked by the kernel; each distinct state of the leaves is a definition `name.S0`,
`name.S1`, ...

Ported from the walk of Tom Wambsgans's pull request 909 (`X86.Sym.Walk`), onto this executor.
-/

namespace NativeRustcX64.Sym

@[expose] public section

/-- Where a path of a walk stops. -/
inductive Stop
  /-- At directive `i`, a cut. -/
  | at (i : Nat)
  /-- `call l`, returning to directive `i`. -/
  | call (l : Label) (i : Nat)
  /-- `call` through a target that is the value `t` (`callq *40(%r8)`), returning to directive `i`. -/
  | callAt (t : Sym) (i : Nat)
  /-- `jmp` through a target that is the value `t` (a tail call `jmpq *40(%r8)`). -/
  | jmpAt (t : Sym)
  /-- `ret` to the address `a` it popped. -/
  | ret (a : Sym)
  /-- A jump to `l`, a label outside the jump table. -/
  | out (l : Label)
  /-- At directive `i`, which the executor cannot run (`ud2`, an unsupported instruction). -/
  | stuck (i : Nat)
  deriving DecidableEq, Repr, Lean.ToExpr

/-- A path of a walk: the branch conditions it took (each with its value, newest first), its state
and its stop. -/
structure Leaf where
  conds : List (SBool × Bool)
  S : SState
  stop : Stop
  deriving DecidableEq, Repr, Lean.ToExpr

/-- Continue at directive `j`: a leaf at a cut, else `rec`. -/
def goOn (cuts : List Nat)
    (rec : List (SBool × Bool) → Nat → List Directive → SState → Option (List Leaf))
    (cs : List (SBool × Bool)) (j : Nat) (ds : List Directive) (S : SState) : Option (List Leaf) :=
  if cuts.contains j then some [⟨cs, S, .at j⟩] else rec cs j ds S

/-- `l.drop n` (`dropN_eq`), by `Nat.rec` on a function that takes the list apart one cell at a
time: the kernel evaluates it in a loop of a few steps per element, a fraction of `List.drop`'s
compiled structural recursion. A walk drops into the code at its start and at each jump. -/
def dropN (n : Nat) (l : List Directive) : List Directive :=
  Nat.rec (motive := fun _ => List Directive → List Directive) id
    (fun _ f l => List.casesOn (motive := fun _ => List Directive) l [] fun _ t => f t) n l

theorem dropN_eq (n : Nat) (l : List Directive) : dropN n l = l.drop n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => cases l <;> simp only [dropN, List.drop] at ih ⊢; exact ih _

/-- Continue at `l`, the target of the branch at directive `i`, `ds` the code after it: the code from
the target's index (a forward target's from `ds`, a backward one's from the start), which must start
with the label `l`. -/
def goTo (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat)
    (rec : List (SBool × Bool) → Nat → List Directive → SState → Option (List Leaf))
    (cs : List (SBool × Bool)) (i : Nat) (ds : List Directive) (l : Label) (S : SState) :
    Option (List Leaf) :=
  match jt.lookup i with
  | none => some [⟨cs, S, .out l⟩]
  | some j =>
    match if i + 1 ≤ j then dropN (j - (i + 1)) ds else dropN j code with
    | .label l' :: rest => if l' = l then goOn cuts rec cs j (.label l' :: rest) S else none
    | _ => none

/-- The labels a jump through the value `t` may go to, if `t` is `L + sext32 (word of a table)` (`jmpq *%rcx`
after `leaq .LJTI(%rip), %rax; movslq (%rax,%rdi,4), %rcx; addq %rax, %rcx`): of the known words (`S.known`)
of the table's region, each `T - L` (`.long .LT - .LJTI`), the label `T`. The labels are candidates only:
`jmpFork` checks each by comparing the value. -/
def jtCands (S : SState) : Sym → List Label
  | .bin .add .W64 (.label l) (.un (.sext .W32) .W64 (.loadx r _ _ 4)) =>
    (S.known.filterMap fun w =>
      if w.r = r ∧ w.n = 4 then
        match w.v with
        | .bin .sub .W64 (.label t) (.label l') => if l' = l then some t else none
        | _ => none
      else none).eraseDups
  | _ => []

/-- A jump through the value `t`, at the state `S`, with the candidate targets `ls`: for each candidate
label that is a directive of `code`, the path where `t` is that label's address goes on there; the
last path, where `t` is none of them, stops at `Stop.jmpAt t`. -/
def jmpFork (code : List Directive) (cuts : List Nat)
    (rec : List (SBool × Bool) → Nat → List Directive → SState → Option (List Leaf))
    (t : Sym) (S : SState) : List (SBool × Bool) → List Label → Option (List Leaf)
  | cs, [] => some [⟨cs, S, .jmpAt t⟩]
  | cs, l :: ls =>
    match code.findIdx? (· = .label l) with
    | some j =>
      if code[j]? = some (.label l) then do
        let a ← goOn cuts rec ((SBool.cmp .eq .W64 t (.label l), true) :: cs) j (code.drop j) S
        let b ← jmpFork code cuts rec t S ((SBool.cmp .eq .W64 t (.label l), false) :: cs) ls
        some (a ++ b)
      else jmpFork code cuts rec t S cs ls
    | none => jmpFork code cuts rec t S cs ls

/-- The leaves of the walk from directive `i`, `ds` the suffix of `code` from it, `cs` the
conditions so far, at most `fuel` directives along each path. -/
def walk (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat) :
    Nat → List (SBool × Bool) → Nat → List Directive → SState → Option (List Leaf)
  | 0, _, _, _, _ => none
  | _ + 1, _, _, [], _ => none
  | fuel + 1, cs, i, d :: ds, S =>
    match stepD d S with
    | some (S', .fall) => goOn cuts (walk code jt cuts fuel) cs (i + 1) ds S'
    | some (S', .jump l) => goTo code jt cuts (walk code jt cuts fuel) cs i ds l S'
    | some (S', .cond (.lit true) l) => goTo code jt cuts (walk code jt cuts fuel) cs i ds l S'
    | some (S', .cond (.lit false) _) => goOn cuts (walk code jt cuts fuel) cs (i + 1) ds S'
    | some (S', .cond c l) => do
      let a ← goTo code jt cuts (walk code jt cuts fuel) ((c, true) :: cs) i ds l S'
      let b ← goOn cuts (walk code jt cuts fuel) ((c, false) :: cs) (i + 1) ds S'
      some (a ++ b)
    | some (S', .call l) => some [⟨cs, S', .call l (i + 1)⟩]
    | some (S', .ret a) => some [⟨cs, S', .ret a⟩]
    | none =>
      match stepCmpxchg d S with
      | some (St, Sf, c) => do
        let a ← goOn cuts (walk code jt cuts fuel) ((c, true) :: cs) (i + 1) ds St
        let b ← goOn cuts (walk code jt cuts fuel) ((c, false) :: cs) (i + 1) ds Sf
        some (a ++ b)
      | none =>
      match stepCallVal d S with
      | some (S', t) => some [⟨cs, S', .callAt t (i + 1)⟩]
      | none =>
        match stepJmpVal d S with
        | some t => jmpFork code cuts (walk code jt cuts fuel) t S cs (jtCands S t)
        | none => some [⟨cs, S, .stuck i⟩]

/-- **The walk** from directive `i` of `code` to the cuts, at most `fuel` directives along a path:
a branch whose condition the executor folds to a constant takes one side, so loops of constant
trip count unroll. -/
def run (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat) (i : Nat) (S : SState)
    (fuel : Nat := 100000) : Option (List Leaf) :=
  walk code jt cuts fuel [] i (dropN i code) S

/-- A jump table for `code`: the index of each `jmp`/`jcc` directive with the index of the first
`.label` directive it names, when there is one. Only a hint to `walk`, which checks each target. -/
def jumpTable (code : List Directive) : List (Nat × Nat) :=
  code.zipIdx.filterMap fun (d, i) =>
    match d with
    | .instr (.regular _ _ (.jcc _ l)) => (code.findIdx? (· = .label l)).map (i, ·)
    | .instr (.regular _ _ (.jmp t)) =>
      (relTarget t).bind fun l => (code.findIdx? (· = .label l)).map (i, ·)
    | _ => none

/-- The conditions hold. -/
def CondsOk [Kraken.Labels] (env : Env) (cs : List (SBool × Bool)) : Prop :=
  AllOf (fun p => p.1.eval env = p.2) cs

section
variable [Host]

/-- The machine state is where the stop says, `code` placed at `k`. -/
def Stop.Ok (env : Env) (k : Nat) (st : MachineState) : Stop → Prop
  | .at i => st.pc = Host.addrOf (k + i)
  | .call l i => st.pc = Kraken.Labels.label! l ∧ retOf st.data = Host.addrOf (k + i)
  | .callAt t i => st.pc = Int64.ofBitVec (t.eval env) ∧ retOf st.data = Host.addrOf (k + i)
  | .jmpAt t => st.pc = Int64.ofBitVec (t.eval env)
  | .ret a => st.pc = Int64.ofBitVec (a.eval env)
  | .out l => st.pc = Kraken.Labels.label! l
  | .stuck i => st.pc = Host.addrOf (k + i)

/-- A call pushes the environment's return address, which must be the one after it. -/
def Stop.RetOk (env : Env) (k : Nat) : Stop → Prop
  | .call _ i => env.ret = (Host.addrOf (k + i)).toBitVec
  | .callAt _ i => env.ret = (Host.addrOf (k + i)).toBitVec
  | _ => True

/-- The machine state is at the leaf: its state describes it, its conditions hold, at its stop. -/
def Leaf.Holds (env : Env) (k : Nat) (lf : Leaf) (st : MachineState) : Prop :=
  Match env lf.S st.data ∧ CondsOk env lf.conds ∧ lf.stop.Ok env k st

variable {env : Env} {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}

/-- The walk's claim from directive `i`, for the leaves `lv`, under the step relation `R`. -/
abbrev ReachesR (R : MachineState → (MachineState → Prop) → Prop) (env : Env) (k : Nat)
    (lv : List Leaf) (i : Nat) (m : MachineData) : Prop :=
  Eventually R (fun st => ∃ lf ∈ lv, lf.Holds env k st) ⟨m, Host.addrOf (k + i)⟩

/-- The walk's claim from directive `i`, for the leaves `lv`. -/
abbrev Reaches (env : Env) (k : Nat) (lv : List Leaf) (i : Nat) (m : MachineData) : Prop :=
  ReachesR (step1 Host.exe) env k lv i m

/-- What a sound continuation `rec` gives, under the step relation `R`. -/
abbrev RecOkR (R : MachineState → (MachineState → Prop) → Prop) (env : Env)
    (code : List Directive) (k : Nat)
    (rec : List (SBool × Bool) → Nat → List Directive → SState → Option (List Leaf)) : Prop :=
  ∀ cs j ds S lv, rec cs j ds S = some lv → code.drop j = ds →
    (∀ lf ∈ lv, lf.stop.RetOk env k) → CondsOk env cs → ∀ m, Match env S m →
      ReachesR R env k lv j m

/-- What a sound continuation `rec` gives. -/
abbrev RecOk (env : Env) (code : List Directive) (k : Nat)
    (rec : List (SBool × Bool) → Nat → List Directive → SState → Option (List Leaf)) : Prop :=
  RecOkR (step1 Host.exe) env code k rec

theorem goOn_ok {R : MachineState → (MachineState → Prop) → Prop} {rec}
    (hrec : RecOkR R env code k rec) {cs j ds S lv}
    (h : goOn cuts rec cs j ds S = some lv) (hds : code.drop j = ds)
    (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) (hcs : CondsOk env cs) {m : MachineData}
    (hm : Match env S m) : ReachesR R env k lv j m := by
  unfold goOn at h
  split at h
  · cases h
    exact .done _ ⟨_, List.mem_singleton_self _, hm, hcs, rfl⟩
  · exact hrec cs j ds S lv h hds hret hcs m hm

theorem goTo_ok (hp : Placed code k) {R : MachineState → (MachineState → Prop) → Prop} {rec}
    (hrec : RecOkR R env code k rec) {cs i ds l S lv}
    (hds : code.drop (i + 1) = ds)
    (h : goTo code jt cuts rec cs i ds l S = some lv) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k)
    (hcs : CondsOk env cs) {st : MachineState} (hm : Match env S st.data)
    (hpc : st.pc = Kraken.Labels.label! l) :
    Eventually R (fun st => ∃ lf ∈ lv, lf.Holds env k st) st := by
  unfold goTo at h
  split at h
  · cases h
    exact .done _ ⟨_, List.mem_singleton_self _, hm, hcs, hpc⟩
  · rename_i j _
    generalize hx : (if i + 1 ≤ j then dropN (j - (i + 1)) ds else dropN j code) = x at h
    have hdj : code.drop j = x := by
      rw [← hx]
      split
      · rw [dropN_eq, ← hds, List.drop_drop]
        congr 1
        omega
      · rw [dropN_eq]
    rcases x with _ | ⟨_ | l', rest⟩ <;> try cases h
    dsimp only at h
    split at h
    · rename_i hll
      subst hll
      have hl : code[j]? = some (.label l') := by rw [← List.head?_drop, hdj]; rfl
      obtain ⟨d, pc⟩ := st
      simp only at hpc
      rw [hp.label hl] at hpc
      subst hpc
      exact goOn_ok hrec h hdj hret hcs hm
    · cases h

/-- **A fork over a jump's candidate targets is sound**: the machine is at the address `t`'s value is. -/
theorem jmpFork_ok (hp : Placed code k) {R : MachineState → (MachineState → Prop) → Prop} {rec}
    (hrec : RecOkR R env code k rec) {t : Sym} {S : SState}
    :
    ∀ (ls : List Label) {cs lv}, jmpFork code cuts rec t S cs ls = some lv →
      (∀ lf ∈ lv, lf.stop.RetOk env k) → CondsOk env cs → ∀ {st : MachineState},
      Match env S st.data → st.pc = Int64.ofBitVec (t.eval env) →
      Eventually R (fun st => ∃ lf ∈ lv, lf.Holds env k st) st := by
  intro ls
  induction ls with
  | nil =>
    intro cs lv h hret hcs st hm hpc
    simp only [jmpFork, Option.some.injEq] at h
    subst h
    exact .done _ ⟨_, List.mem_singleton_self _, hm, hcs, hpc⟩
  | cons l ls ih =>
    intro cs lv h hret hcs st hm hpc
    simp only [jmpFork] at h
    split at h
    · rename_i j hj
      split at h
      · rename_i hcode
        cases ha : goOn cuts rec ((SBool.cmp .eq .W64 t (.label l), true) :: cs) j (code.drop j) S with
        | none => simp [ha] at h
        | some a =>
          cases hb : jmpFork code cuts rec t S ((SBool.cmp .eq .W64 t (.label l), false) :: cs) ls with
          | none => simp [ha, hb] at h
          | some b =>
            simp only [ha, hb] at h
            cases h
            cases hc : (SBool.cmp .eq .W64 t (.label l)).eval env
            · exact Eventually.monoR (ih hb (fun lf h => hret lf (List.mem_append_right _ h))
                ⟨hc, hcs⟩ hm hpc) fun _ ⟨lf, hlf, h⟩ => ⟨lf, List.mem_append_right _ hlf, h⟩
            · have hl : Kraken.Labels.label! l = Host.addrOf (k + j) := hp.label hcode
              have hpc' : st.pc = Host.addrOf (k + j) := by
                rw [← hl, hpc]
                have he : Sym.eval env t = (Kraken.Labels.label! l).toBitVec := by
                  simpa [SBool.eval, CmpOp.apply, low_W64, Sym.eval] using hc
                rw [he]
                rfl
              obtain ⟨d, pc⟩ := st
              simp only at hpc'
              subst hpc'
              exact Eventually.monoR (goOn_ok hrec ha rfl
                (fun lf h => hret lf (List.mem_append_left _ h)) ⟨hc, hcs⟩ hm)
                fun _ ⟨lf, hlf, h⟩ => ⟨lf, List.mem_append_left _ hlf, h⟩
      · exact ih h hret hcs hm hpc
    · exact ih h hret hcs hm hpc

/-- **The walk is sound**, its accesses in `env`'s regions. -/
theorem walk_okE (hp : Placed code k) (hwf : env.WFRo) :
    ∀ fuel, RecOkR (step1Env env Host.exe) env code k (walk code jt cuts fuel) := by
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
      have hds' : code.drop (i + 1) = ds := by
        have h1 : ds = (code.drop i).drop 1 := by rw [hds]; rfl
        rw [h1, List.drop_drop]
        try simp [Nat.add_comm]
      simp only [walk] at h
      split at h
      · rename_i S' hd
        refine eventually_trans _ _ _ _ (stepD_okE hk hwf hm hd nofun) fun st ⟨hm1, hpc⟩ => ?_
        obtain ⟨m1, pc⟩ := st
        simp only [PcOk] at hpc
        subst hpc
        exact goOn_ok ih h hds' hret hcs hm1
      · rename_i S' l hd
        exact eventually_trans _ _ _ _ (stepD_okE hk hwf hm hd nofun) fun st ⟨hm1, hpc⟩ =>
          goTo_ok hp ih hds' h hret hcs hm1 hpc
      · rename_i S' l hd
        exact eventually_trans _ _ _ _ (stepD_okE hk hwf hm hd nofun) fun st ⟨hm1, hpc⟩ =>
          goTo_ok hp ih hds' h hret hcs hm1 (by simpa only [PcOk, SBool.eval, ↓reduceIte] using hpc)
      · rename_i S' l hd
        refine eventually_trans _ _ _ _ (stepD_okE hk hwf hm hd nofun) fun st ⟨hm1, hpc⟩ => ?_
        obtain ⟨m1, pc⟩ := st
        simp only [PcOk, SBool.eval, Bool.false_eq_true, ↓reduceIte] at hpc
        subst hpc
        exact goOn_ok ih h hds' hret hcs hm1
      · rename_i S' c l hc1 hc2 hd
        cases ha : goTo code jt cuts (walk code jt cuts fuel) ((c, true) :: cs) i ds l S' with
        | none => simp [ha] at h
        | some a =>
          cases hb : goOn cuts (walk code jt cuts fuel) ((c, false) :: cs) (i + 1) ds S' with
          | none => simp [ha, hb] at h
          | some b =>
            simp only [ha, hb] at h
            cases h
            refine eventually_trans _ _ _ _ (stepD_okE hk hwf hm hd nofun) fun st ⟨hm1, hpc⟩ => ?_
            simp only [PcOk] at hpc
            cases hc : c.eval env
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpc
              obtain ⟨m1, pc⟩ := st
              simp only at hpc
              subst hpc
              exact Eventually.monoR (goOn_ok ih hb hds'
                (fun lf h => hret lf (List.mem_append_right _ h)) ⟨hc, hcs⟩ hm1)
                fun _ ⟨lf, hlf, h⟩ => ⟨lf, List.mem_append_right _ hlf, h⟩
            · simp only [hc, ↓reduceIte] at hpc
              exact Eventually.monoR (goTo_ok hp ih hds' ha
                (fun lf h => hret lf (List.mem_append_left _ h)) ⟨hc, hcs⟩ hm1 hpc)
                fun _ ⟨lf, hlf, h⟩ => ⟨lf, List.mem_append_left _ hlf, h⟩
      · rename_i S' l hd
        cases h
        exact Eventually.monoR (stepD_okE hk hwf hm hd fun _ _ => hret _ (List.mem_singleton_self _))
          fun st ⟨hm1, hpc⟩ => ⟨_, List.mem_singleton_self _, hm1, hcs, hpc⟩
      · rename_i S' a hd
        cases h
        exact Eventually.monoR (stepD_okE hk hwf hm hd nofun)
          fun st ⟨hm1, hpc⟩ => ⟨_, List.mem_singleton_self _, hm1, hcs, hpc⟩
      · rename_i hd
        cases hx : stepCmpxchg d S with
        | some r =>
          obtain ⟨St, Sf, c⟩ := r
          simp only [hx] at h
          cases ha : goOn cuts (walk code jt cuts fuel) ((c, true) :: cs) (i + 1) ds St with
          | none => simp [ha] at h
          | some a =>
            cases hb : goOn cuts (walk code jt cuts fuel) ((c, false) :: cs) (i + 1) ds Sf with
            | none => simp [ha, hb] at h
            | some b =>
              simp only [ha, hb] at h
              cases h
              refine eventually_trans _ _ _ _ (stepCmpxchg_okE hk hwf hm hx) fun st ⟨hmm, hpc⟩ => ?_
              obtain ⟨m1, pc⟩ := st
              simp only at hpc
              subst hpc
              rcases hmm with ⟨hm1, hc⟩ | ⟨hm1, hc⟩
              · exact Eventually.monoR (goOn_ok ih ha hds'
                  (fun lf h => hret lf (List.mem_append_left _ h)) ⟨hc, hcs⟩ hm1)
                  fun _ ⟨lf, hlf, h⟩ => ⟨lf, List.mem_append_left _ hlf, h⟩
              · exact Eventually.monoR (goOn_ok ih hb hds'
                  (fun lf h => hret lf (List.mem_append_right _ h)) ⟨hc, hcs⟩ hm1)
                  fun _ ⟨lf, hlf, h⟩ => ⟨lf, List.mem_append_right _ hlf, h⟩
        | none =>
        simp only [hx] at h
        cases hc : stepCallVal d S with
        | some r =>
          obtain ⟨S', t⟩ := r
          simp only [hc] at h
          cases h
          exact Eventually.monoR (stepCallVal_okE hk hwf hm hc
              (hret _ (List.mem_singleton_self _)))
            fun st ⟨hm1, hpc, hr⟩ => ⟨_, List.mem_singleton_self _, hm1, hcs, hpc, hr⟩
        | none =>
          cases hj : stepJmpVal d S with
          | some t =>
            simp only [hc, hj] at h
            exact eventually_trans _ _ _ _ (stepJmpVal_okE hk hwf hm hj) fun st ⟨hm1, hpc⟩ =>
              jmpFork_ok hp ih (jtCands S t) h hret hcs hm1 hpc
          | none =>
            simp only [hc, hj] at h
            cases h
            exact .done _ ⟨_, List.mem_singleton_self _, hm, hcs, rfl⟩

/-- **The walk is sound.** -/
theorem walk_ok (hp : Placed code k) (hwf : env.WFRo) :
    ∀ fuel, RecOk env code k (walk code jt cuts fuel) :=
  fun fuel cs j ds S lv h hds hret hcs m hm =>
    (walk_okE hp hwf fuel cs j ds S lv h hds hret hcs m hm).step1

/-- **A walk's leaves, reached, its accesses in `env`'s regions**: from a state `S` describes at
directive `i`, the machine reaches one of them, reading only bytes of `env`'s regions and writing only
bytes of its writable regions. -/
theorem run_reachesE (hp : Placed code k) {i : Nat} {S : SState} {lv : List Leaf} {fuel : Nat}
    (hw : run code jt cuts i S fuel = some lv) (hwf : env.WFRo)
    (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) {m : MachineData} (hm : Match env S m) :
    Eventually (step1Env env Host.exe) (fun st => ∃ lf ∈ lv, lf.Holds env k st)
      ⟨m, Host.addrOf (k + i)⟩ :=
  walk_okE hp hwf _ [] i _ S lv hw (dropN_eq i code).symm hret trivial m hm

/-- **A walk's leaves, reached**: from a state `S` describes at directive `i`, the machine reaches
one of them. -/
theorem run_reaches (hp : Placed code k) {i : Nat} {S : SState} {lv : List Leaf} {fuel : Nat}
    (hw : run code jt cuts i S fuel = some lv) (hwf : env.WFRo)
    (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) {m : MachineData} (hm : Match env S m) :
    Eventually (step1 Host.exe) (fun st => ∃ lf ∈ lv, lf.Holds env k st)
      ⟨m, Host.addrOf (k + i)⟩ :=
  (run_reachesE hp hw hwf hret hm).step1

/-- **A walk run from a machine state**: from a state `S` describes at directive `i`, the machine
reaches one of the leaves, and `cont` goes on from each. -/
theorem walk_then (hp : Placed code k) {i : Nat} {S : SState} {lv : List Leaf}
    (hw : run code jt cuts i S = some lv) (hwf : env.WFRo)
    (hret : AllOf (fun lf => lf.stop.RetOk env k) lv) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds env k st' → Eventually (step1 Host.exe) R st') lv) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  exact Eventually.bind (run_reaches hp hw hwf (fun _ h => mem_of_allOf hret h) hm)
    fun st ⟨lf, hlf, h⟩ => mem_of_allOf cont hlf st h

/-- **A walk run, its leaves by a property**: as `walk_then`, the continuation given for every leaf
at once, for a walk whose leaves are not known one by one. -/
theorem walk_cases (hp : Placed code k) {i : Nat} {S : SState} {lv : List Leaf}
    (hw : run code jt cuts i S = some lv) (hwf : env.WFRo)
    (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st', lf.Holds env k st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  exact Eventually.bind (run_reaches hp hw hwf hret hm) fun st ⟨lf, hlf, h⟩ => cont lf hlf st h

/-- **A call leaf**: the callee's contract takes the machine to the directive after the call, with
RSP 8 above, and `cont` from there. -/
theorem call_leaf {l : Label} {i : Nat} {st : MachineState} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} {R : MachineState → Prop}
    (hpc : Stop.Ok env k st (.call l i)) (hspec : Spec (Kraken.Labels.label! l) P Q)
    (hP : P st.data)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 →
      Q st.data st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  call_then (env := env) hpc hspec hP cont

/-- **A call leaf whose callee may stop**: its contract takes the machine to the directive after the
call with RSP 8 above, or to a state of `Stp` (a panic or abort entry); `cont` from the return,
`hstop` from a stop. -/
theorem call_leafS {l : Label} {i : Nat} {st : MachineState} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} {R Stp : MachineState → Prop}
    (hpc : Stop.Ok env k st (.call l i))
    (hspec : ∀ m, P m → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ Stp st)
      ⟨m, Kraken.Labels.label! l⟩)
    (hP : P st.data)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 →
      Q st.data st'.data → Eventually (step1 Host.exe) R st')
    (hstop : ∀ st', Stp st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨m, pc⟩ := st
  have h1 : pc = Kraken.Labels.label! l := hpc.1
  subst h1
  exact Eventually.bind (hspec m hP) fun st' h =>
    h.elim (fun h => cont st' (h.1.trans hpc.2) h.2.1 h.2.2) (hstop st')

/-- **A call leaf through a symbolic target**: the target's value `t.eval env` is a callee whose
contract is `hspec`, given the fact that the value is the label's address (`ht`, typically a word of
the precondition, a vtable slot). The contract takes the machine to the directive after the call,
with RSP 8 above, and `cont` from there. -/
theorem callAt_leaf {t : Sym} {l : Label} {i : Nat} {st : MachineState} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} {R : MachineState → Prop}
    (hpc : Stop.Ok env k st (.callAt t i)) (ht : Int64.ofBitVec (t.eval env) = Kraken.Labels.label! l)
    (hspec : Spec (Kraken.Labels.label! l) P Q) (hP : P st.data)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 →
      Q st.data st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  call_leaf (env := env) (l := l) (i := i) ⟨hpc.1.trans ht, hpc.2⟩ hspec hP cont

/-- **A call leaf through a symbolic target, the contract for the value**: `hspec` is the contract
of whatever address the target has (`Spec (Int64.ofBitVec (t.eval env))`). -/
theorem callAt_leaf' {t : Sym} {i : Nat} {st : MachineState} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} {R : MachineState → Prop}
    (hpc : Stop.Ok env k st (.callAt t i)) (hspec : Spec (Int64.ofBitVec (t.eval env)) P Q)
    (hP : P st.data)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 →
      Q st.data st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  Eventually.bind (Spec.apply hspec hpc.1 hP) fun st' h => cont st' (h.1.trans hpc.2) h.2.1 h.2.2

/-- **A jump leaf through a symbolic target** (a tail call): the value is the label's address, and
the callee's contract holds for the caller's return. -/
theorem Stop.Ok.jmpAt_pc {env : Env} {k : Nat} {st : MachineState} {t : Sym} {l : Label}
    (hpc : Stop.Ok env k st (.jmpAt t)) (ht : Int64.ofBitVec (t.eval env) = Kraken.Labels.label! l) :
    st.pc = Kraken.Labels.label! l := hpc.trans ht

/-- **A leaf that calls a stop entry** ends the path at a stop: the machine is at the label. -/
theorem Stop.Ok.call_stop {env : Env} {k : Nat} {st : MachineState} {l : Label} {i : Nat}
    (hpc : Stop.Ok env k st (.call l i)) {Stp : MachineState → Prop}
    (h : ∀ st, st.pc = Kraken.Labels.label! l → Stp st) : Stp st :=
  h st hpc.1

/-- **A leaf that jumps to a stop entry** (a tail call) ends the path at a stop. -/
theorem Stop.Ok.out_stop {env : Env} {k : Nat} {st : MachineState} {l : Label}
    (hpc : Stop.Ok env k st (.out l)) {Stp : MachineState → Prop}
    (h : ∀ st, st.pc = Kraken.Labels.label! l → Stp st) : Stp st :=
  h st hpc

end

/-! ## Tactics -/

/-- Closes `walk_then`'s side condition on calls' return addresses, the environment's `ret` a
literal. -/
macro "walk_ret" : tactic =>
  `(tactic| (simp only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true, true_and]) <;> rfl)

end

end NativeRustcX64.Sym
