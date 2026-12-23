module

public import ProverAsm.Layout.X64.Build.D1Inline

/-!
# `g_powers`' inline path (D1): the loops

The steps of `Build.D1Inline` chained: the seed's loop (`c436`, `c444`) by the exponent, the remainder loop (`c479`)
by `4 - j`, the unrolled loop (`c501`) by `4096 - j`, and the tasks' loop (`c377`) by `2^64 - t`. From the tasks'
loop's head at task `0` the inline path reaches `split_stack`'s start (`c339`) with every word of the buffer written
(`inline_run`), with the dispatch's facts after `drain` (`PJ`, `pj_of_inline`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **At an inline cut** `A` with `PD` and the cut's facts `Q`. -/
abbrev AtI (k : Nat) (rt : Runtime) (S : Nat) (σs : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (tb : BitVec 64) (m0 : MachineData) (A : Cut2) (Q : (Nat → BitVec 64) → MachineData → Prop)
    (st : MachineState) : Prop :=
  ∃ g, At2 k m0 8 (OutI S σs pool wp T sc tb m0) (fun _ _ => False) A
    (fun g d => PDI rt σs T pool wp cell sc k tb m0 g d ∧ Q g d) g st

/-- **Past task `t`**: the tasks' loop's head at task `t + 1`, or `split_stack`'s start with every word written. -/
abbrev NextI (k : Nat) (rt : Runtime) (S : Nat) (σs : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (tb : BitVec 64) (m0 : MachineData) (t : Nat) (st : MachineState) : Prop :=
  AtI k rt S σs T pool wp cell sc tb m0 c377 (TaskAt (t + 1)) st ∨
    AtI k rt S σs T pool wp cell sc tb m0 c339 (fun g d => Done g d (nOf g)) st

/-- **The seed's loop** (`c436`, `c444`) ends at the fill's start, by the exponent. -/
theorem seed_run (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) (t : Nat) :
    ∀ n e st, e < n → AtI k rt S σs T pool wp cell sc tb m0 c436 (Sd t e) st →
      Eventually (step1 Host.exe) (AtI k rt S σs T pool wp cell sc tb m0 c466 (Seeded t)) st := by
  intro n
  induction n with
  | zero => intro e st he; omega
  | succ n ih =>
    intro e st he ⟨g, hA⟩
    have he0 : 0 < e := hA.p.2.2.2.1
    have hlt : e / 2 < n := by omega
    refine (c436_step hp h hS8 hA).bind fun s hs => ?_
    rcases hs with hs | ⟨g', hA'⟩
    · exact ih _ s hlt hs
    · refine (c444_step hp h hS8 hA').bind fun s' hs' => ?_
      rcases hs' with hs' | hs'
      · exact ih _ s' hlt hs'
      · exact .done _ hs'

/-- **The unrolled loop** (`c501`) ends past its task, by `4096 - j`. -/
theorem unr_run (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) (t : Nat) :
    ∀ n j st, 4096 - j < n → AtI k rt S σs T pool wp cell sc tb m0 c501 (Unr t j) st →
      Eventually (step1 Host.exe) (NextI k rt S σs T pool wp cell sc tb m0 t) st := by
  intro n
  induction n with
  | zero => intro j st hj; omega
  | succ n ih =>
    intro j st hj ⟨g, hA⟩
    have hjl : j < 4096 := Nat.lt_of_lt_of_le hA.p.2.2.2.2.2.2.1 (lenOf_le _ _)
    refine (c501_step hp h hS8 hA).bind fun s hs => ?_
    rcases hs with hs | hs | hs
    · exact ih _ s (by omega) hs
    · exact .done _ (.inl hs)
    · exact .done _ (.inr hs)

/-- **The remainder loop** (`c479`) ends past its task, by `4 - j`. -/
theorem rem_run (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) (t : Nat) :
    ∀ n j st, 4 - j < n → AtI k rt S σs T pool wp cell sc tb m0 c479 (Rem t j) st →
      Eventually (step1 Host.exe) (NextI k rt S σs T pool wp cell sc tb m0 t) st := by
  intro n
  induction n with
  | zero => intro j st hj; omega
  | succ n ih =>
    intro j st hj ⟨g, hA⟩
    have hj4 : j < 4 := Nat.lt_of_lt_of_le hA.p.2.2.2.2.2.2.1 (Nat.le_of_lt (Nat.mod_lt _ (by decide)))
    refine (c479_step hp h hS8 hA).bind fun s hs => ?_
    rcases hs with hs | hs | hs | hs
    · exact ih _ s (by omega) hs
    · exact unr_run hp h hS8 t _ _ s (Nat.lt_succ_self _) hs
    · exact .done _ (.inl hs)
    · exact .done _ (.inr hs)

/-- **A task** from the tasks' loop's head: its seed, then its chunk's words. -/
theorem task_run (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) {t : Nat} {st : MachineState} (hA : AtI k rt S σs T pool wp cell sc tb m0 c377 (TaskAt t) st) :
    Eventually (step1 Host.exe) (NextI k rt S σs T pool wp cell sc tb m0 t) st := by
  obtain ⟨g, hA⟩ := hA
  have fill : ∀ s, AtI k rt S σs T pool wp cell sc tb m0 c466 (Seeded t) s →
      Eventually (step1 Host.exe) (NextI k rt S σs T pool wp cell sc tb m0 t) s := fun s ⟨g, hA⟩ =>
    (c466_step hp h hS8 hA).bind fun s hs => by
      rcases hs with hs | hs | hs | hs
      · exact rem_run hp h hS8 t _ _ s (Nat.lt_succ_self _) hs
      · exact unr_run hp h hS8 t _ _ s (Nat.lt_succ_self _) hs
      · exact .done _ (.inl hs)
      · exact .done _ (.inr hs)
  refine (c377_step hp h hS8 hA).bind fun s hs => ?_
  rcases hs with ⟨e, hs⟩ | hs
  · exact (seed_run hp h hS8 t _ e s (Nat.lt_succ_self _) hs).bind fill
  · exact fill s hs

/-- **The tasks' loop** from task `t` ends at `split_stack`'s start with every word written, by `2^64 - t`. -/
theorem tasks_run (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) :
    ∀ n t st, 2 ^ 64 - t < n → AtI k rt S σs T pool wp cell sc tb m0 c377 (TaskAt t) st →
      Eventually (step1 Host.exe)
        (AtI k rt S σs T pool wp cell sc tb m0 c339 (fun g d => Done g d (nOf g))) st := by
  intro n
  induction n with
  | zero => intro t st ht; omega
  | succ n ih =>
    intro t st ht hA
    have ht64 : t < 2 ^ 64 := hA.choose_spec.p.2.1
    refine (task_run hp h hS8 hA).bind fun s hs => ?_
    rcases hs with hs | hs
    · exact ih _ s (by omega) hs
    · exact .done _ hs

omit [Host] in
/-- **Task `0` at the tasks' loop's head**: ghost 93 `0`, no word written yet. -/
theorem taskAt_zero {g : Nat → BitVec 64} {d : MachineData} (h93 : g 93 = 0) : TaskAt 0 g d := by
  refine ⟨by decide, h93, ?_, fun i hi => ?_⟩
  · by_cases hn : nOf g = 0
    · exact .inr hn
    · exact .inl (by unfold nTasks; omega)
  · rw [Nat.mul_zero, Nat.zero_min] at hi
    exact absurd hi (Nat.not_lt_zero _)

/-- **The inline path's facts are the dispatch's after `drain`** (`PJ`): `RunB` is `RunW`. -/
theorem pj_of_inline {g : Nat → BitVec 64} {d : MachineData}
    (h : PDI rt σs T pool wp cell sc k tb m0 g d ∧ GBuf g d) :
    PJ rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0 g d := by
  obtain ⟨⟨⟨⟨hB, σ, hr, hb⟩, h23⟩, h83, h86, hT, h87⟩, hG⟩ := h
  exact ⟨⟨⟨⟨hB, σ, hr.toW, hb⟩, h23⟩, h83, h86, hT, h87⟩, hG⟩

/-- **The inline path**: from the tasks' loop's head with ghost 93 `0` to `split_stack`'s start, every word of the
buffer `gWord`, with the dispatch's facts after `drain` (`PJ`). -/
theorem inline_run (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutI S σs pool wp T sc tb m0) (fun _ _ => False) c377
      (fun g d => PDI rt σs T pool wp cell sc k tb m0 g d ∧ g 93 = 0) g st) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g, At2 k m0 8 (OutI S σs pool wp T sc tb m0) (fun _ _ => False) c339
      (PJ rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g st2) st :=
  (tasks_run hp h hS8 _ 0 st (Nat.lt_succ_self _) ⟨g, { hA with p := ⟨hA.p.1, taskAt_zero hA.p.2⟩ }⟩).mono
    fun _ ⟨g, hA⟩ => ⟨g, { hA with p := pj_of_inline hA.p }⟩

end

end

end ProverAsm.Layout.X64.Build
