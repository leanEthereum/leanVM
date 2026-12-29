module

public import Bridge.ProverAsm.Statement.Runtime.Machine
public import Elf.X64.Sym.Access
public import Elf.X64.Sym.Cfg.Step1

/-! # Steps that realize a model are safe on the machine

`CodeSteps`: a trampoline's code runs, segment by segment, the steps of a model. `CodeSteps.safe`: then the job is safe on
the machine of `Statement/Runtime/Machine.lean`, and its end meets the client's `Post`. `CodeStepsG`: the same with an auxiliary state. Nothing here is trusted: a wrong
field can only make a proof fail. -/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- One whole segment of a claim of the dispatch whose range is apart from `c`'s. -/
def OtherSeg {Loc : Type} (T n : Nat) (segs : Claim → List (List (DataMem × Loc → DataMem × Loc))) (c c' : Claim)
    (s s' : DataMem × (Claim → Loc)) : Prop :=
  ClaimOf T n c' ∧ RangesApart c c' ∧ ∃ i, s' = runSteps (((segs c').getD i []).map (liftStep c')) s

/-- The model's state after the claims `cs` ran, their steps interleaved. -/
def RanTo {Loc : Type} (T : Nat) (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc)
    (d : DataMem) (cs : List Claim) (s : DataMem × (Claim → Loc)) : Prop :=
  ∃ ι, Interleaving (workerSteps steps T cs) ι ∧ s = runSteps ι (d, l0)

/-- **The trampoline's run of a claim is its steps in the model, segment by segment.** `Rep` relates the shared memory
and the ghost state to the model's state; `At c m0 i` holds of a claim entered from `m0` at its boundary `i`, with the call of `Once::call` it has open; `Rd` and
`Wr` are its footprint there; `Priv` the shared bytes that it needs unchanged while it waits at
that boundary; `Fin c` what a claim that
has returned leaves behind for the end, and `Keep` the shared bytes that this needs. `seg` is told the words `held` on which
another claim has a call of `Once::call` open, and where each other claim is that has taken a step: so a claim that finds a word
RUNNING can show that its holder runs. `Mv` is what a claim that waits may know of another claim's segment besides
`GhostStep`. `start` is told that the claims taken before are on earlier tasks, and that those of the same worker have
returned. `A` says that no segment unmaps memory: then the claims that wait may use it (`False` promises nothing). -/
structure CodeSteps [Host] (D : Disp) (A : Prop) {Loc : Type} (steps : Claim → List (DataMem × Loc → DataMem × Loc))
    (l0 : Claim → Loc) (Inv : DataMem → Prop) (Ready : Claim → DataMem → Prop) (Post : Ghost → DataMem → Prop)
    (Rep : DataMem → Ghost → DataMem × (Claim → Loc) → Prop)
    (Priv : Claim → MachineData → Nat → Ghost → Option OnceRun → MachineState → BitVec 64 → Prop)
    (Rd Wr : Claim → MachineData → Nat → Ghost → DataMem × (Claim → Loc) → BitVec 64 → Prop)
    (segs : Claim → List (List (DataMem × Loc → DataMem × Loc)))
    (At : Claim → MachineData → Nat → Ghost → Option OnceRun → MachineState → DataMem × (Claim → Loc) → Prop)
    (Keep : Claim → Ghost → BitVec 64 → Prop)
    (Fin : Claim → Ghost → DataMem → DataMem × (Claim → Loc) → Prop)
    (Mv : Claim → Ghost → DataMem × (Claim → Loc) → Ghost → Prop) : Prop where
  init : Rep D.mem ⟨D.σ, fun w ↦ lineTok (D.lines w), fun _ ↦ False⟩ (D.mem, l0)
  ghost : ∀ M γ s, Rep M γ s → GhostOk D.rt D.T γ M ∧ ∀ q, D.Local q → (M.get? q).isSome
  pool : ∀ M M' γ s, Rep M γ s → D.View M M' →
    Rep M' γ s ∧ ∀ w < D.T, AtRest D.tbs D.off γ M w → AtRest D.tbs D.off γ M' w
  flat : ∀ c, (segs c).flatten = steps c
  start : ∀ c m0 γ s, ClaimOf D.T D.job.tasks c → D.first ≤ c.start →
    ClaimPre D.S D.job D.cell (fun _ ↦ True) (fun _ ↦ False) (fun _ _ ↦ True) c m0 →
    rspOf m0 = D.stk c.worker →
    (D.idsOk → WordAt m0.dmem (D.idAt c.worker) 8 c.worker) → Rep m0.dmem γ s →
    AtRest D.tbs D.off γ m0.dmem c.worker → s.2 c = l0 c → Inv s.1 → Ready c s.1 →
    (∀ c', s.2 c' ≠ l0 c' → c'.stop ≤ c.start ∧ (c'.worker = c.worker → Fin c' γ m0.dmem s)) →
    At c m0 0 γ none ⟨m0, D.job.entry⟩ s
  rep : ∀ c m0 i γ on st s, At c m0 i γ on st s → Rep st.data.dmem γ s
  foot : ∀ c m0 i γ on st s q, At c m0 i γ on st s → Rd c m0 i γ s q ∨ Wr c m0 i γ s q →
    (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q ∧ ¬ D.Barred q ∧
      (D.Local q → D.Stk c.worker q ∨ InRange (D.idAt c.worker) 8 q) ∧ (Wr c m0 i γ s q → ¬ D.Fixed q)
  seg : ∀ c m0 i γ on st s (held : BitVec 64 → Prop), i < (segs c).length → At c m0 i γ on st s →
    (∀ a, held a → ∃ c' m0' i' o st', Concurrent c c' ∧ At c' m0' i' γ (some o) st' s ∧ reg o.m .rdi = a) →
    (∀ c', s.2 c' ≠ l0 c' → c' = c ∨ Fin c' γ st.data.dmem s ∨ ∃ m0' i' on' st', Concurrent c c' ∧
      At c' m0' i' γ on' st' s ∧ ∀ o, on' = some o → held (reg o.m .rdi)) →
    let s' := runSteps (((segs c).getD i []).map (liftStep c)) s
    let oth := fun (F : Claim → MachineData → Nat → Ghost → DataMem × (Claim → Loc) → BitVec 64 → Prop) q ↦
      ∃ c' m0' i' on' st', Concurrent c c' ∧ At c' m0' i' γ on' st' s ∧
        (∀ p, ¬ D.Local p → st'.data.dmem.get? p = st.data.dmem.get? p) ∧ F c' m0' i' γ s q
    Eventually (RunStepIn Host.exe D.rt (Rd c m0 i γ s) (Wr c m0 i γ s))
      (fun st₁ ↦ D.stop st₁ ∨ SegEnd Host.exe (D.rt.at γ.rt) (D.tbs c.worker) on (Rd c m0 i γ s) (Wr c m0 i γ s) (oth Rd) (oth Wr)
        held
        (fun q ↦ ¬ D.Local q ∧ (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q ∧ ¬ D.Barred q ∧
          ¬ D.Fixed q) st₁ fun fr on' st' ↦
          ∃ γ', At c m0 (i + 1) γ' on' st' s' ∧ GhostStep c.worker γ γ' st.data.dmem st'.data.dmem ∧
            Mv c γ s γ' ∧ (∀ q, fr q → γ'.gone q) ∧ (A → Kept st.data.dmem st'.data.dmem) ∧
            (∀ w < D.T, w ≠ c.worker → AtRest D.tbs D.off γ st.data.dmem w → AtRest D.tbs D.off γ' st'.data.dmem w) ∧
            ∀ c', RangesApart c c' → ∀ q, ¬ D.Local q →
              ((c.worker ≠ c'.worker ∧ ∃ m0' i' on₂ st₂, At c' m0' i' γ on₂ st₂ s ∧
                (∀ p, ¬ D.Local p → st₂.data.dmem.get? p = st.data.dmem.get? p) ∧
                  Priv c' m0' i' γ on₂ st₂ q) ∨ Keep c' γ q) →
              st'.data.dmem.get? q = st.data.dmem.get? q) st
  excl : ∀ c c' m0 m0' i i' γ on on' st st' s q, Concurrent c c' → At c m0 i γ on st s → At c' m0' i' γ on' st' s →
    (∀ p, ¬ D.Local p → st'.data.dmem.get? p = st.data.dmem.get? p) → Wr c m0 i γ s q → ¬ D.Local q → ¬ Rd c' m0' i' γ s q ∧ ¬ Wr c' m0' i' γ s q
  held : ∀ c c' m0 m0' i i' γ o on st st' s q, c' = c ∨ Concurrent c c' → At c m0 i γ (some o) st s → At c' m0' i' γ on st' s →
    InRange (reg o.m .rdi) 4 q → ¬ Rd c' m0' i' γ s q ∧ ¬ Wr c' m0' i' γ s q
  keep : ∀ c c' m0 i γ γ' on st s s' q, At c m0 i γ on st s → OtherSeg D.T D.job.tasks segs c c' s s' →
    c.worker ≠ c'.worker → γ'.tok c.worker = γ.tok c.worker →
    (Rd c m0 i γ s q → Rd c m0 i γ' s' q) ∧ (Wr c m0 i γ s q → Wr c m0 i γ' s' q)
  stable : ∀ c c' m0 i γ γ' on st s s' M', At c m0 i γ on st s → OtherSeg D.T D.job.tasks segs c c' s s' →
    (∃ m0' i' on' st', i' < (segs c').length ∧ At c' m0' i' γ on' st' s ∧
      s' = runSteps (((segs c').getD i' []).map (liftStep c')) s) → Mv c' γ s γ' →
    c.worker ≠ c'.worker → Rep M' γ' s' → GhostStep c'.worker γ γ' st.data.dmem M' →
    (A → Kept st.data.dmem M') →
    (∀ q, D.Local q ∨ Priv c m0 i γ on st q → M'.get? q = st.data.dmem.get? q) →
    At c m0 i γ' on ⟨{ st.data with dmem := M' }, st.pc⟩ s'
  done : ∀ c m0 γ on st s, At c m0 (segs c).length γ on st s →
    (on = none ∧ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      (∀ g, calleeSaved g = true → st.data.regs.get64 g = m0.regs.get64 g) ∧ st.data.df = false ∧
      AtRest D.tbs D.off γ st.data.dmem c.worker) ∧ Fin c γ st.data.dmem s
  finView : ∀ c M M' γ s, Rep M γ s → Fin c γ M s → D.View M M' → Fin c γ M' s
  finStable : ∀ c c' γ γ' M M' s s', Fin c γ M s → Rep M γ s → OtherSeg D.T D.job.tasks segs c c' s s' →
    Rep M' γ' s' → GhostStep c'.worker γ γ' M M' → (A → Kept M M') →
    (∀ q, ¬ D.Local q → Keep c γ q → M'.get? q = M.get? q) → Fin c γ' M' s'
  final : ∀ M γ s cs, Rep M γ s → (∀ w < D.T, AtRest D.tbs D.off γ M w) →
    (∀ q, D.Id q → M.get? q = D.mem.get? q) → Tiles D.T D.first D.job.tasks cs →
    (∀ c ∈ cs, Fin c γ M s) → (∀ c, s.2 c ≠ l0 c → c ∈ cs) → RanTo D.T steps l0 D.mem cs s → Post γ M

/-- **`CodeSteps` with an auxiliary state in `G`**: what the segments did that neither the memory's bytes nor the ghost state tell, such as which claim
runs the initializer of a `Once` word. It starts at `g0`, and a segment moves it as `Mv` says: the other claims' footprints may only grow with it (`keep`). -/
structure CodeStepsG [Host] (D : Disp) (A : Prop) {Loc G : Type} (g0 : G) (steps : Claim → List (DataMem × Loc → DataMem × Loc))
    (l0 : Claim → Loc) (Inv : DataMem → Prop) (Ready : Claim → DataMem → Prop) (Post : Ghost → DataMem → Prop)
    (Rep : DataMem → Ghost → G → DataMem × (Claim → Loc) → Prop)
    (Priv : Claim → MachineData → Nat → Ghost → G → Option OnceRun → MachineState → BitVec 64 → Prop)
    (Rd Wr : Claim → MachineData → Nat → Ghost → G → DataMem × (Claim → Loc) → BitVec 64 → Prop)
    (segs : Claim → List (List (DataMem × Loc → DataMem × Loc)))
    (At : Claim → MachineData → Nat → Ghost → G → Option OnceRun → MachineState → DataMem × (Claim → Loc) → Prop)
    (Keep : Claim → Ghost → G → BitVec 64 → Prop)
    (Fin : Claim → Ghost → G → DataMem → DataMem × (Claim → Loc) → Prop)
    (Mv : Claim → Ghost → G → DataMem × (Claim → Loc) → Ghost → G → Prop) : Prop where
  init : Rep D.mem ⟨D.σ, fun w ↦ lineTok (D.lines w), fun _ ↦ False⟩ g0 (D.mem, l0)
  ghost : ∀ M γ g s, Rep M γ g s → GhostOk D.rt D.T γ M ∧ ∀ q, D.Local q → (M.get? q).isSome
  pool : ∀ M M' γ g s, Rep M γ g s → D.View M M' →
    Rep M' γ g s ∧ ∀ w < D.T, AtRest D.tbs D.off γ M w → AtRest D.tbs D.off γ M' w
  flat : ∀ c, (segs c).flatten = steps c
  start : ∀ c m0 γ g s, ClaimOf D.T D.job.tasks c → D.first ≤ c.start →
    ClaimPre D.S D.job D.cell (fun _ ↦ True) (fun _ ↦ False) (fun _ _ ↦ True) c m0 →
    rspOf m0 = D.stk c.worker →
    (D.idsOk → WordAt m0.dmem (D.idAt c.worker) 8 c.worker) → Rep m0.dmem γ g s →
    AtRest D.tbs D.off γ m0.dmem c.worker → s.2 c = l0 c → Inv s.1 → Ready c s.1 →
    (∀ c', s.2 c' ≠ l0 c' → c'.stop ≤ c.start ∧ (c'.worker = c.worker → Fin c' γ g m0.dmem s)) →
    At c m0 0 γ g none ⟨m0, D.job.entry⟩ s
  rep : ∀ c m0 i γ g on st s, At c m0 i γ g on st s → Rep st.data.dmem γ g s
  foot : ∀ c m0 i γ g on st s q, At c m0 i γ g on st s → Rd c m0 i γ g s q ∨ Wr c m0 i γ g s q →
    (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q ∧ ¬ D.Barred q ∧
      (D.Local q → D.Stk c.worker q ∨ InRange (D.idAt c.worker) 8 q) ∧ (Wr c m0 i γ g s q → ¬ D.Fixed q)
  seg : ∀ c m0 i γ g on st s (held : BitVec 64 → Prop), i < (segs c).length → At c m0 i γ g on st s →
    (∀ a, held a → ∃ c' m0' i' o st', Concurrent c c' ∧ At c' m0' i' γ g (some o) st' s ∧ reg o.m .rdi = a) →
    (∀ c', s.2 c' ≠ l0 c' → c' = c ∨ Fin c' γ g st.data.dmem s ∨ ∃ m0' i' on' st', Concurrent c c' ∧
      At c' m0' i' γ g on' st' s ∧ ∀ o, on' = some o → held (reg o.m .rdi)) →
    let s' := runSteps (((segs c).getD i []).map (liftStep c)) s
    let oth := fun (F : Claim → MachineData → Nat → Ghost → G → DataMem × (Claim → Loc) → BitVec 64 → Prop) q ↦
      ∃ c' m0' i' on' st', Concurrent c c' ∧ At c' m0' i' γ g on' st' s ∧
        (∀ p, ¬ D.Local p → st'.data.dmem.get? p = st.data.dmem.get? p) ∧ F c' m0' i' γ g s q
    Eventually (RunStepIn Host.exe D.rt (Rd c m0 i γ g s) (Wr c m0 i γ g s))
      (fun st₁ ↦ D.stop st₁ ∨ SegEnd Host.exe (D.rt.at γ.rt) (D.tbs c.worker) on (Rd c m0 i γ g s) (Wr c m0 i γ g s) (oth Rd) (oth Wr)
        held
        (fun q ↦ ¬ D.Local q ∧ (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q ∧ ¬ D.Barred q ∧
          ¬ D.Fixed q) st₁ fun fr on' st' ↦
          ∃ γ' g', At c m0 (i + 1) γ' g' on' st' s' ∧ GhostStep c.worker γ γ' st.data.dmem st'.data.dmem ∧
            Mv c γ g s γ' g' ∧ (∀ q, fr q → γ'.gone q) ∧ (A → Kept st.data.dmem st'.data.dmem) ∧
            (∀ w < D.T, w ≠ c.worker → AtRest D.tbs D.off γ st.data.dmem w → AtRest D.tbs D.off γ' st'.data.dmem w) ∧
            ∀ c', RangesApart c c' → ∀ q, ¬ D.Local q →
              ((c.worker ≠ c'.worker ∧ ∃ m0' i' on₂ st₂, At c' m0' i' γ g on₂ st₂ s ∧
                (∀ p, ¬ D.Local p → st₂.data.dmem.get? p = st.data.dmem.get? p) ∧
                  Priv c' m0' i' γ g on₂ st₂ q) ∨ Keep c' γ g q) →
              st'.data.dmem.get? q = st.data.dmem.get? q) st
  excl : ∀ c c' m0 m0' i i' γ g on on' st st' s q, Concurrent c c' → At c m0 i γ g on st s → At c' m0' i' γ g on' st' s →
    (∀ p, ¬ D.Local p → st'.data.dmem.get? p = st.data.dmem.get? p) → Wr c m0 i γ g s q → ¬ D.Local q → ¬ Rd c' m0' i' γ g s q ∧ ¬ Wr c' m0' i' γ g s q
  held : ∀ c c' m0 m0' i i' γ g o on st st' s q, c' = c ∨ Concurrent c c' → At c m0 i γ g (some o) st s → At c' m0' i' γ g on st' s →
    InRange (reg o.m .rdi) 4 q → ¬ Rd c' m0' i' γ g s q ∧ ¬ Wr c' m0' i' γ g s q
  keep : ∀ c c' m0 i γ γ' g g' on st s s' q, At c m0 i γ g on st s → OtherSeg D.T D.job.tasks segs c c' s s' →
    Mv c' γ g s γ' g' → c.worker ≠ c'.worker → γ'.tok c.worker = γ.tok c.worker →
    (Rd c m0 i γ g s q → Rd c m0 i γ' g' s' q) ∧ (Wr c m0 i γ g s q → Wr c m0 i γ' g' s' q)
  stable : ∀ c c' m0 i γ γ' g g' on st s s' M', At c m0 i γ g on st s → OtherSeg D.T D.job.tasks segs c c' s s' →
    (∃ m0' i' on' st', i' < (segs c').length ∧ At c' m0' i' γ g on' st' s ∧
      s' = runSteps (((segs c').getD i' []).map (liftStep c')) s) → Mv c' γ g s γ' g' →
    c.worker ≠ c'.worker → Rep M' γ' g' s' → GhostStep c'.worker γ γ' st.data.dmem M' →
    (A → Kept st.data.dmem M') →
    (∀ q, D.Local q ∨ Priv c m0 i γ g on st q → M'.get? q = st.data.dmem.get? q) →
    At c m0 i γ' g' on ⟨{ st.data with dmem := M' }, st.pc⟩ s'
  done : ∀ c m0 γ g on st s, At c m0 (segs c).length γ g on st s →
    (on = none ∧ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      (∀ r, calleeSaved r = true → st.data.regs.get64 r = m0.regs.get64 r) ∧ st.data.df = false ∧
      AtRest D.tbs D.off γ st.data.dmem c.worker) ∧ Fin c γ g st.data.dmem s
  finView : ∀ c M M' γ g s, Rep M γ g s → Fin c γ g M s → D.View M M' → Fin c γ g M' s
  finStable : ∀ c c' γ γ' g g' M M' s s', Fin c γ g M s → Rep M γ g s → OtherSeg D.T D.job.tasks segs c c' s s' →
    Mv c' γ g s γ' g' → Rep M' γ' g' s' → GhostStep c'.worker γ γ' M M' → (A → Kept M M') →
    (∀ q, ¬ D.Local q → Keep c γ g q → M'.get? q = M.get? q) → Fin c γ' g' M' s'
  final : ∀ M γ g s cs, Rep M γ g s → (∀ w < D.T, AtRest D.tbs D.off γ M w) →
    (∀ q, D.Id q → M.get? q = D.mem.get? q) → Tiles D.T D.first D.job.tasks cs →
    (∀ c ∈ cs, Fin c γ g M s) → (∀ c, s.2 c ≠ l0 c → c ∈ cs) → RanTo D.T steps l0 D.mem cs s → Post γ M

/-! ## Monotonicity -/

theorem allIn_mono {Rd Wr Rd' Wr' : BitVec 64 → Prop} {P Q : MachineState → Prop} (hr : ∀ q, Rd q → Rd' q)
    (hw : ∀ q, Wr q → Wr' q) (h : ∀ st, P st → Q st) (e : Effects) (he : AllIn Rd Wr P e) : AllIn Rd' Wr' Q e := by
  induction e with
  | done => exact h _ he
  | undefined _ ih => exact fun v ↦ ih v (he v)
  | require_read_access _ _ ih => exact ⟨fun a h1 h2 ↦ hr _ (he.1 a h1 h2), ih _ he.2⟩
  | require_write_access _ _ ih => exact ⟨fun a h1 h2 ↦ hw _ (he.1 a h1 h2), ih _ he.2⟩
  | require_exec_access _ _ ih => exact ih _ he
  | _ => exact he.elim

theorem RtCallIn.mono [Kraken.Labels] {rt : Runtime} {tb : BitVec 64} {Rd Wr : BitVec 64 → Prop} {st : MachineState}
    {P P' : MachineState → Prop} (hP : ∀ st', P st' → P' st') (h : RtCallIn rt tb Rd Wr st P) : RtCallIn rt tb Rd Wr st P' := by
  rcases h with ⟨S, σ, h1, h2, h3, h4, h5, h6, h7, h8, h⟩ | ⟨S, σ, h1, h2, h3, h4, h5, h⟩ | ⟨S, σ, h1, h2, h3, h4, h5, h6, h⟩ |
    ⟨S, σ, h1, h2, h3, h4, h5, h6, h⟩ | ⟨S, σ, h1, h2, h3, h4, h5, h6, h⟩
  · exact .inl ⟨S, σ, h1, h2, h3, h4, h5, h6, h7, h8, fun st' h' ↦ hP _ (h st' h')⟩
  · exact .inr (.inl ⟨S, σ, h1, h2, h3, h4, h5, fun st' h' ↦ hP _ (h st' h')⟩)
  · exact .inr (.inr (.inl ⟨S, σ, h1, h2, h3, h4, h5, h6, fun st' h' ↦ hP _ (h st' h')⟩))
  · exact .inr (.inr (.inr (.inl ⟨S, σ, h1, h2, h3, h4, h5, h6, fun st' h' ↦ hP _ (h st' h')⟩)))
  · exact .inr (.inr (.inr (.inr ⟨S, σ, h1, h2, h3, h4, h5, h6, fun st' h' ↦ hP _ (h st' h')⟩)))

theorem SegEnd.mono [Host] {rt : Runtime} {tb : BitVec 64} {on : Option OnceRun}
    {Rd Wr oR oW oR' oW' held held' Sh Sh' : BitVec 64 → Prop} {st : MachineState}
    {G G' : (BitVec 64 → Prop) → Option OnceRun → MachineState → Prop} (hR : ∀ q, Sh q → oR' q → oR q)
    (hW : ∀ q, Sh q → oW' q → oW q) (hO : ∀ a, held a → held' a) (hO' : ∀ a, held' a → held a) (hS : ∀ q, Sh q → Sh' q)
    (hG : ∀ fr on st', G fr on st' → G' fr on st')
    (h : SegEnd Host.exe rt tb on Rd Wr oR oW held Sh st G) :
    SegEnd Host.exe rt tb on Rd Wr oR' oW' held' Sh' st G' := by
  have word : ∀ a : BitVec 64, (∀ q, InRange a 4 q → Sh q ∧ ¬ oW q) → ∀ q, InRange a 4 q → Sh' q ∧ ¬ oW' q :=
    fun a h q hq ↦ ⟨hS q (h q hq).1, fun ho ↦ (h q hq).2 (hW q (h q hq).1 ho)⟩
  have shut : ∀ q, ((∀ a, held a → ¬ InRange a 4 q) ∧ ∀ o, on = some o → ¬ InRange (reg o.m .rdi) 4 q) →
      (∀ a, held' a → ¬ InRange a 4 q) ∧ ∀ o, on = some o → ¬ InRange (reg o.m .rdi) 4 q :=
    fun q h ↦ ⟨fun a ha ↦ h.1 a (hO' a ha), h.2⟩
  have quiet : ∀ a : BitVec 64, (∀ q, InRange a 4 q → Sh q ∧ ¬ oW q) → (∀ q, InRange a 4 q → ¬ oR q) →
      ∀ q, InRange a 4 q → ¬ oR' q := fun a h h' q hq ho ↦ h' q hq (hR q (h q hq).1 ho)
  rcases h with h | ⟨a, ha, hq, hat, h⟩ | ⟨S, σ, n, hb, h1, h2, h3, h4, h5⟩ |
    ⟨S, σ, n, hb, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ | h | ⟨h1, h2, h3, S, σ, f, h4, h5, h6, h7, h8, h⟩ |
    ⟨o, h1, h2, h3, h⟩ | ⟨h2, S, σ, f, h4, h5, h6, h7, h8, h⟩ | ⟨h1, h2, h3, h4⟩
  · exact .inl (hG _ _ _ h)
  · refine .inr (.inl ⟨a, ha, fun q hi ↦ ⟨hS q (hq q hi).1, fun ho ↦ (hq q hi).2 (hW q (hq q hi).1 ho)⟩, hat, ?_⟩)
    rcases h with ⟨h1, h⟩ | h
    · exact .inl ⟨fun q hi ↦ ⟨fun ho ↦ (h1 q hi).1 (hR q (hq q hi).1 ho), shut q (h1 q hi).2⟩, step1_mono h fun st' h ↦ hG _ _ _ h⟩
    · exact .inr (allIn_mono (fun _ h ↦ h) (fun _ h ↦ h) (fun st' h ↦ hG _ _ _ h) _ h)
  · exact .inr (.inr (.inl ⟨S, σ, n, hb, h1, h2, h3, h4, fun st' h ↦ hG _ _ _ (h5 st' h)⟩))
  · exact .inr (.inr (.inr (.inl ⟨S, σ, n, hb, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun st' h ↦ hG _ _ _ (h10 st' h)⟩)))
  · exact .inr (.inr (.inr (.inr (.inl (h.mono fun _ h ↦ hG _ _ _ h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨h1, word _ h2, quiet _ h2 h3, S, σ, f, h4, h5, h6, h7, h8,
      fun m1 a b ↦ hG _ _ _ (h m1 a b)⟩)))))
  · obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, h⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨o, h1, word _ h2, quiet _ h2 h3, k1, k2, k3, k4, k5, k6, k7, k8,
      fun st' a b c d e f g i ↦ hG _ _ _ (h st' a b c d e f g i)⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨word _ h2, S, σ, f, h4, h5, h6, h7, h8,
      fun st' h' ↦ hG _ _ _ (h st' h')⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨h1, hO _ h2, word _ h3, h4⟩)))))))

/-- `CodeSteps` is the case with no auxiliary state. -/
theorem CodeSteps.toG [Host] {D : Disp} {A : Prop} {Loc : Type} {steps : Claim → List (DataMem × Loc → DataMem × Loc)}
    {l0 : Claim → Loc} {Inv : DataMem → Prop} {Ready : Claim → DataMem → Prop} {Post : Ghost → DataMem → Prop}
    {Rep : DataMem → Ghost → DataMem × (Claim → Loc) → Prop}
    {Priv : Claim → MachineData → Nat → Ghost → Option OnceRun → MachineState → BitVec 64 → Prop}
    {Rd Wr : Claim → MachineData → Nat → Ghost → DataMem × (Claim → Loc) → BitVec 64 → Prop}
    {segs : Claim → List (List (DataMem × Loc → DataMem × Loc))}
    {At : Claim → MachineData → Nat → Ghost → Option OnceRun → MachineState → DataMem × (Claim → Loc) → Prop}
    {Keep : Claim → Ghost → BitVec 64 → Prop} {Fin : Claim → Ghost → DataMem → DataMem × (Claim → Loc) → Prop}
    {Mv : Claim → Ghost → DataMem × (Claim → Loc) → Ghost → Prop}
    (h : CodeSteps D A steps l0 Inv Ready Post Rep Priv Rd Wr segs At Keep Fin Mv) :
    CodeStepsG D A () steps l0 Inv Ready Post (fun M γ _ ↦ Rep M γ) (fun c m i γ _ ↦ Priv c m i γ) (fun c m i γ _ ↦ Rd c m i γ)
      (fun c m i γ _ ↦ Wr c m i γ) segs (fun c m i γ _ ↦ At c m i γ) (fun c γ _ ↦ Keep c γ) (fun c γ _ ↦ Fin c γ)
      (fun c γ _ s γ' _ ↦ Mv c γ s γ') where
  init := h.init
  ghost M γ _ := h.ghost M γ
  pool M M' γ _ := h.pool M M' γ
  flat := h.flat
  start c m0 γ _ := h.start c m0 γ
  rep c m0 i γ _ := h.rep c m0 i γ
  foot c m0 i γ _ := h.foot c m0 i γ
  seg c m0 i γ _ on st s held hi hat h1 h2 := Eventually.monoR (h.seg c m0 i γ on st s held hi hat h1 h2) fun _ h ↦ h.imp_right fun h ↦
    SegEnd.mono (fun _ _ h ↦ h) (fun _ _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ _ _ ⟨γ', h⟩ ↦ ⟨γ', (), h⟩) h
  excl c c' m0 m0' i i' γ _ := h.excl c c' m0 m0' i i' γ
  held c c' m0 m0' i i' γ _ := h.held c c' m0 m0' i i' γ
  keep c c' m0 i γ γ' _ _ on st s s' q h1 h2 _ := h.keep c c' m0 i γ γ' on st s s' q h1 h2
  stable c c' m0 i γ γ' _ _ := h.stable c c' m0 i γ γ'
  done c m0 γ _ := h.done c m0 γ
  finView c M M' γ _ := h.finView c M M' γ
  finStable c c' γ γ' _ _ M M' s s' h1 h2 h3 _ := h.finStable c c' γ γ' M M' s s' h1 h2 h3
  final M γ _ := h.final M γ

/-! ## The model's run -/

theorem runSteps_append {σ : Type} (a b : List (σ → σ)) (d : σ) : runSteps (a ++ b) d = runSteps b (runSteps a d) := by
  induction a generalizing d with
  | nil => rfl
  | cons f a ih => exact ih (f d)

theorem runLift_other {Loc : Type} {c c' : Claim} (h : c' ≠ c) (l : List (DataMem × Loc → DataMem × Loc)) :
    ∀ s, (runSteps (l.map (liftStep c)) s).2 c' = s.2 c' := by
  induction l with
  | nil => exact fun _ ↦ rfl
  | cons f l ih => exact fun s ↦ (ih _).trans (by simp [liftStep, h])

/-- A labelled run is an interleaving of each worker's part of it. -/
theorem interleaving_labels {α : Type} {T : Nat} : ∀ h : List (Nat × α), (∀ x ∈ h, x.1 < T) →
    Interleaving ((List.range T).map fun w ↦ (h.filter (·.1 == w)).map Prod.snd) (h.map Prod.snd)
  | [], _ => .nil (by simp)
  | (v, x) :: h, hT => by
    have hv : v < T := hT _ List.mem_cons_self
    have ih := interleaving_labels h fun y hy ↦ hT y (List.mem_cons_of_mem _ hy)
    refine .step v (x := x) (rest := (h.filter (·.1 == v)).map Prod.snd) (by simp [hv]) ?_
    have e : ((List.range T).map fun w ↦ (((v, x) :: h).filter (·.1 == w)).map Prod.snd).set v
        ((h.filter (·.1 == v)).map Prod.snd) = (List.range T).map fun w ↦ (h.filter (·.1 == w)).map Prod.snd := by
      refine List.ext_getElem (by simp) fun w h1 h2 ↦ ?_
      by_cases e : v = w
      · subst e; simp
      · simp [e]
    rw [e]
    exact ih

theorem labels_self {α : Type} (v : Nat) (l : List α) :
    ((l.map fun f ↦ (v, f)).filter (·.1 == v)).map Prod.snd = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa using ih

/-! ## The machine's invariant -/

section
variable {D : Disp} {Loc G : Type} {g0 : G} {steps : Claim → List (DataMem × Loc → DataMem × Loc)}
  {l0 : Claim → Loc} {Inv : DataMem → Prop} {Ready : Claim → DataMem → Prop} {Post : Ghost → DataMem → Prop}
  {Rep : DataMem → Ghost → G → DataMem × (Claim → Loc) → Prop}
  {Priv : Claim → MachineData → Nat → Ghost → G → Option OnceRun → MachineState → BitVec 64 → Prop}
  {Rd Wr : Claim → MachineData → Nat → Ghost → G → DataMem × (Claim → Loc) → BitVec 64 → Prop}
  {segs : Claim → List (List (DataMem × Loc → DataMem × Loc))}
  {At : Claim → MachineData → Nat → Ghost → G → Option OnceRun → MachineState → DataMem × (Claim → Loc) → Prop}
  {Keep : Claim → Ghost → G → BitVec 64 → Prop} {Fin : Claim → Ghost → G → DataMem → DataMem × (Claim → Loc) → Prop}
  {Mv : Claim → Ghost → G → DataMem × (Claim → Loc) → Ghost → G → Prop}

/-- The steps a worker has left. -/
def remSteps (segs : Claim → List (List (DataMem × Loc → DataMem × Loc))) :
    Option Running → List (DataMem × (Claim → Loc) → DataMem × (Claim → Loc))
  | none => []
  | some r => ((segs r.c).drop ((segs r.c).length - r.left)).flatten.map (liftStep r.c)

/-- The footprints at the auxiliary state `g` and the model's state `s`. -/
def feet (Rd Wr : Claim → MachineData → Nat → Ghost → G → DataMem × (Claim → Loc) → BitVec 64 → Prop)
    (segs : Claim → List (List (DataMem × Loc → DataMem × Loc))) (g : G)
    (s : DataMem × (Claim → Loc)) (C : Conf) (w : Nat) : Foot :=
  match C.thr w with
  | none => ⟨fun _ ↦ False, fun _ ↦ False⟩
  | some r => ⟨Rd r.c r.m0 ((segs r.c).length - r.left) C.gh g s, Wr r.c r.m0 ((segs r.c).length - r.left) C.gh g s⟩

/-- Worker `w`, at `r`, is at a boundary of its claim. -/
structure RunOk (D : Disp) (segs : Claim → List (List (DataMem × Loc → DataMem × Loc)))
    (At : Claim → MachineData → Nat → Ghost → G → Option OnceRun → MachineState → DataMem × (Claim → Loc) → Prop)
    (g : G) (s : DataMem × (Claim → Loc)) (C : Conf) (w : Nat) (r : Running) : Prop where
  worker : r.c.worker = w
  of : ClaimOf D.T D.job.tasks r.c
  taken : r.c.stop ≤ C.next
  view : D.View C.mem r.st.data.dmem
  left : r.left ≤ (segs r.c).length
  at_ : At r.c r.m0 ((segs r.c).length - r.left) C.gh g r.once r.st s

/-- **The invariant**: the claims taken so far are `cs`; the model's state `s` is reached by the steps `h`, each with its
worker; `Q` is the model's run invariant. -/
structure MInv (D : Disp) (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc)
    (Ready : Claim → DataMem → Prop) (Q : DataMem × (Claim → Loc) → Prop)
    (Rep : DataMem → Ghost → G → DataMem × (Claim → Loc) → Prop)
    (segs : Claim → List (List (DataMem × Loc → DataMem × Loc)))
    (At : Claim → MachineData → Nat → Ghost → G → Option OnceRun → MachineState → DataMem × (Claim → Loc) → Prop)
    (Fin : Claim → Ghost → G → DataMem → DataMem × (Claim → Loc) → Prop)
    (g : G) (s : DataMem × (Claim → Loc)) (C : Conf) (cs : List Claim)
    (h : List (Nat × (DataMem × (Claim → Loc) → DataMem × (Claim → Loc)))) : Prop where
  rep : Rep C.mem C.gh g s
  run : ∀ w r, C.thr w = some r → RunOk D segs At g s C w r
  apart : ∀ w w' r r', w ≠ w' → C.thr w = some r → C.thr w' = some r' → RangesApart r.c r'.c
  rest : ∀ w < D.T, C.thr w = none → AtRest D.tbs D.off C.gh C.mem w
  fresh : ∀ c, ClaimOf D.T D.job.tasks c → C.next ≤ c.start → s.2 c = l0 c ∧ Ready c s.1
  q : Q s
  first : D.first ≤ C.next
  of : ∀ c ∈ cs, ClaimOf D.T D.job.tasks c ∧ c.stop ≤ C.next
  tile : ∀ ks, Tiles D.T C.next D.job.tasks ks → Tiles D.T D.first D.job.tasks (cs ++ ks)
  fin : ∀ c ∈ cs, (∃ r, C.thr c.worker = some r ∧ r.c = c) ∨ Fin c C.gh g C.mem s
  runApart : ∀ w r, C.thr w = some r → ∀ c ∈ cs, c = r.c ∨ RangesApart c r.c
  mem : ∀ w r, C.thr w = some r → r.c ∈ cs
  ran : ∀ c, s.2 c ≠ l0 c → c ∈ cs
  hist : s = runSteps (h.map Prod.snd) (D.mem, l0)
  label : ∀ x ∈ h, x.1 < D.T
  split : ∀ w < D.T, (h.filter (·.1 == w)).map Prod.snd ++ remSteps segs (C.thr w) =
    (cs.filter (·.worker == w)).flatMap fun c ↦ (steps c).map (liftStep c)

theorem rangesApart_symm {a b : Claim} (h : RangesApart a b) : RangesApart b a := h.symm

/-- Two views of one memory, both mapped in `Local`, are mapped at the same bytes. -/
theorem view_isSome {D : Disp} {d d' : DataMem} (h : D.View d d') (hm : ∀ q, D.Local q → (d.get? q).isSome) (q : BitVec 64) :
    (d'.get? q).isSome = (d.get? q).isSome := by
  by_cases hq : D.Local q
  · rw [hm q hq, (h q).2 hq]
  · rw [(h q).1 hq]

theorem ghostStep_congr {w : Nat} {γ γ' : Ghost} {d d' e e' : DataMem} (h : GhostStep w γ γ' d d')
    (h1 : ∀ q, (e.get? q).isSome = (d.get? q).isSome) (h2 : ∀ q, (e'.get? q).isSome = (d'.get? q).isSome) :
    GhostStep w γ γ' e e' := by
  have hn : ∀ q, (e.get? q).isNone = (d.get? q).isNone := fun q ↦ by
    rw [← Option.not_isSome, ← Option.not_isSome, h1 q]
  obtain ⟨a, b, c, f, g, i, j⟩ := h
  refine ⟨fun p hp hs ↦ (h2 p).trans (a p hp ((h1 p).symm.trans hs)), b, c, fun q hq ↦ ?_, fun x hx hn' q hq ↦ ?_, i, j⟩
  · show _ ∨ (e.get? q).isNone = true ∨ _
    rw [hn]; exact f q hq
  · show _ ∨ (e.get? q).isNone = true ∨ _
    rw [hn]; exact g x hx hn' q hq

theorem ext_get {d d' : DataMem} (h : ∀ q, d'.get? q = d.get? q) : d' = d :=
  Std.ExtHashMap.ext_getElem? fun p ↦ by
    rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    exact h p

/-- `feet` of a running worker. -/
theorem feet_some {g : G} {s : DataMem × (Claim → Loc)} {C : Conf} {w : Nat} {r : Running} (h : C.thr w = some r) :
    feet Rd Wr segs g s C w = ⟨Rd r.c r.m0 ((segs r.c).length - r.left) C.gh g s,
      Wr r.c r.m0 ((segs r.c).length - r.left) C.gh g s⟩ := by
  unfold feet; rw [h]

/-- A move that changes no shared byte and no ghost state leaves each other worker as it was. -/
theorem moved_same {C C' : Conf} {w : Nat} {x : Option Running} {d : DataMem} {n : Nat}
    (hm : C.Moved D w x d C.gh n C') (hd : D.View C.mem d) (hr : ∀ v r, C.thr v = some r → D.View C.mem r.st.data.dmem)
    {v : Nat} (hv : v ≠ w) : C'.thr v = C.thr v := by
  obtain ⟨-, -, h1, -, h2⟩ := hm
  cases e : C.thr v with
  | none => exact (h2 v hv).1 e
  | some r =>
    obtain ⟨M, hM, hq⟩ := (h2 v hv).2 r e
    have : M = r.st.data.dmem := ext_get fun q ↦ by
      by_cases hl : D.Local q
      · exact (hq q).2 hl
      · rw [(hq q).1 hl, (h1 q).1 hl, (hd q).1 hl, ((hr v r e) q).1 hl]
    rw [hM, this]

theorem view_trans {D : Disp} {a b c : DataMem} (h : D.View a b) (h' : D.View b c) : D.View a c :=
  fun q ↦ ⟨fun hq ↦ ((h' q).1 hq).trans ((h q).1 hq), (h' q).2⟩

theorem view_symm {D : Disp} {a b : DataMem} (h : D.View a b) (hm : ∀ q, D.Local q → (a.get? q).isSome) : D.View b a :=
  fun q ↦ ⟨fun hq ↦ ((h q).1 hq).symm, hm q⟩

theorem view_refl {D : Disp} {a : DataMem} (hm : ∀ q, D.Local q → (a.get? q).isSome) : D.View a a :=
  fun q ↦ ⟨fun _ ↦ rfl, hm q⟩

/-- **Steps that realize a model with an auxiliary state are safe on the machine.** -/
theorem CodeStepsG.safe [Host] {A : Prop}
    (h : CodeStepsG D A g0 steps l0 Inv Ready Post Rep Priv Rd Wr segs At Keep Fin Mv)
    {Pre : DataMem → Prop} (hrs : ReadySteps Pre Inv l0 Ready steps D.job.tasks) (hpre : Pre D.mem)
    (hrd : ∀ c, ClaimOf D.T D.job.tasks c → D.first ≤ c.start → Ready c D.mem)
    (hrest : ∀ w < D.T, AtRest D.tbs D.off ⟨D.σ, fun w ↦ lineTok (D.lines w), fun _ ↦ False⟩ D.mem w) :
    ∃ Q, Safe D Post (fun (x : G × (DataMem × (Claim → Loc))) C ↦ ∃ cs h, MInv D steps l0 Ready Q Rep segs At Fin x.1 x.2 C cs h)
      (fun x ↦ feet Rd Wr segs x.1 x.2) := by
  obtain ⟨Q, hq0, hqi, hqs, hqr⟩ := hrs
  refine ⟨Q, ?_⟩
  have hmem : ∀ c i, ∀ f ∈ (segs c).getD i [], f ∈ steps c := by
    intro c i f hf
    rw [← h.flat c]
    by_cases hi : i < (segs c).length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hf
      exact List.mem_flatten.2 ⟨_, List.getElem_mem hi, hf⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hf
      simp at hf
  -- a run of some of a claim's steps keeps `Q`, and the readiness of a claim apart
  have hrun : ∀ c, c.stop ≤ D.job.tasks → ∀ l : List (DataMem × Loc → DataMem × Loc), (∀ f ∈ l, f ∈ steps c) →
      ∀ s, Q s → Q (runSteps (l.map (liftStep c)) s) ∧ ∀ c', c'.stop ≤ D.job.tasks → RangesApart c' c → Ready c' s.1 →
        Ready c' (runSteps (l.map (liftStep c)) s).1 := by
    intro c hc l
    induction l with
    | nil => exact fun _ s hs ↦ ⟨hs, fun _ _ _ h ↦ h⟩
    | cons f l ih =>
      intro hl s hs
      have hf := hl f List.mem_cons_self
      have := ih (fun g hg ↦ hl g (List.mem_cons_of_mem _ hg)) _ (hqs c hc f hf s hs)
      exact ⟨this.1, fun c' hc' ha hr ↦ this.2 c' hc' ha (hqr c' c hc' hc ha f hf s hs hr)⟩
  constructor
  case init =>
    intro C hM hγ hn hthr
    refine ⟨(g0, D.mem, l0), [], [], ?_⟩
    constructor
    case rep => rw [hM, hγ]; exact h.init
    case rest => intro w hw _; rw [hM, hγ]; exact hrest w hw
    case fresh => intro c hc hs; exact ⟨rfl, hrd c hc (hn ▸ hs)⟩
    case q => exact hq0 _ hpre
    case first => exact hn ▸ Nat.le_refl _
    case tile => intro ks hk; rw [hn] at hk; exact hk
    case hist => rfl
    case split => intro w _; simp [hthr, remSteps]
    all_goals simp [hthr]
  case good =>
    rintro ⟨g, s⟩ C ⟨cs, hh, I⟩
    refine ⟨(h.ghost _ _ _ _ I.rep).1, fun w r hr ↦ ?_⟩
    have R := I.run w r hr
    rw [feet_some hr]
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ (h.foot _ _ _ _ _ _ _ _ q R.at_ (.inr hq)).2.2.2.2.2 hq, fun o ho v r' hr' q hq ↦ ?_, fun v r' hv hr' q hq hl ↦ ?_⟩
    · obtain ⟨a, b, c, d, e, -⟩ := h.foot _ _ _ _ _ _ _ _ q R.at_ hq
      exact ⟨a, b, c, d, R.worker ▸ e⟩
    · rw [feet_some hr']
      have R' := I.run v r' hr'
      refine h.held r.c r'.c _ _ _ _ _ _ o _ _ _ _ q ?_ (ho ▸ R.at_) R'.at_ hq
      by_cases hv : v = w
      · subst hv
        exact .inl (congrArg Running.c (Option.some.inj (hr.symm.trans hr'))).symm
      · exact .inr ⟨by rw [R.worker, R'.worker]; exact Ne.symm hv, I.apart w v r r' (Ne.symm hv) hr hr'⟩
    · rw [feet_some hr']
      have R' := I.run v r' hr'
      exact h.excl _ _ _ _ _ _ _ _ _ _ _ _ _ q ⟨by rw [R.worker, R'.worker]; exact Ne.symm hv,
        I.apart w v r r' (Ne.symm hv) hr hr'⟩ R.at_ R'.at_
        (fun p hp ↦ ((R'.view p).1 hp).trans ((R.view p).1 hp).symm) hq hl
  case start =>
    rintro ⟨g, s⟩ C c m0 ⟨cs, hh, I⟩ hthr hc hs hcp hstk hid hview
    refine ⟨(segs c).length, fun C' hm ↦ ⟨(g, s), ?_, ?_⟩⟩
    · have hloc := (h.ghost _ _ _ _ I.rep).2
      have hsame := fun v hv ↦ moved_same hm (view_refl hloc) (fun v r hr ↦ (I.run v r hr).view) (v := v) hv
      obtain ⟨hγ, hn, hV, hw, -⟩ := hm
      have hpool := h.pool _ _ _ _ _ I.rep hV
      have hpool0 := h.pool _ _ _ _ _ I.rep hview
      have hV0 : D.View C'.mem m0.dmem := view_trans (view_symm hV hloc) hview
      have hfr := I.fresh c hc (hs ▸ Nat.le_refl _)
      have hat : At c m0 0 C.gh g none ⟨m0, D.job.entry⟩ s := h.start c m0 C.gh g s hc (hs ▸ I.first) hcp hstk hid hpool0.1
        (hpool0.2 _ hc.2.2 (I.rest _ hc.2.2 hthr)) hfr.1 (hqi s I.q) hfr.2
        fun c' hc' ↦ ⟨hs ▸ (I.of c' (I.ran c' hc')).2, fun hw' ↦ h.finView _ _ _ _ _ _ I.rep
          ((I.fin c' (I.ran c' hc')).resolve_left fun ⟨r, hr, _⟩ ↦ by rw [hw', hthr] at hr; cases hr) hview⟩
      have hlt := hc.1
      have hrun' : ∀ w r, C'.thr w = some r → RunOk D segs At g s C' w r ∧ (w = c.worker ∧ r.c = c ∨
          w ≠ c.worker ∧ C.thr w = some r) := by
        intro w r hr
        by_cases e : w = c.worker
        · subst e
          rw [hw] at hr
          obtain rfl := Option.some.inj hr
          exact ⟨⟨rfl, hc, hn ▸ Nat.le_refl _, hV0, Nat.le_refl _, by rw [hγ]; simpa using hat⟩, .inl ⟨rfl, rfl⟩⟩
        · rw [hsame w e] at hr
          have R := I.run w r hr
          have := R.taken
          exact ⟨⟨R.worker, R.of, by omega, view_trans (view_symm hV hloc) R.view, R.left, hγ ▸ R.at_⟩, .inr ⟨e, hr⟩⟩
      refine ⟨cs ++ [c], hh, ?_⟩
      constructor
      case rep => rw [hγ]; exact hpool.1
      case run => exact fun w r hr ↦ (hrun' w r hr).1
      case apart =>
        intro w w' r r' hne hr hr'
        rcases (hrun' w r hr).2 with ⟨e, e1⟩ | ⟨e, e1⟩ <;> rcases (hrun' w' r' hr').2 with ⟨e', e1'⟩ | ⟨e', e1'⟩
        · exact absurd (e.trans e'.symm) hne
        · have := (I.run _ _ e1').taken
          rw [e1]; exact .inr (by omega)
        · have := (I.run _ _ e1).taken
          rw [e1']; exact .inl (by omega)
        · exact I.apart w w' r r' hne e1 e1'
      case rest =>
        intro w hwT hr
        by_cases e : w = c.worker
        · subst e; rw [hw] at hr; cases hr
        · rw [hγ]; exact hpool.2 w hwT (I.rest w hwT (hsame w e ▸ hr))
      case fresh => exact fun c' hc' hs' ↦ I.fresh c' hc' (by omega)
      case q => exact I.q
      case first => have := I.first; omega
      case of =>
        intro c' hc'
        rcases List.mem_append.1 hc' with h1 | h1
        · have := I.of c' h1
          exact ⟨this.1, by omega⟩
        · obtain rfl := List.mem_singleton.1 h1
          exact ⟨hc, by omega⟩
      case tile =>
        intro ks hk
        rw [List.append_assoc]
        refine I.tile _ ⟨hs, by have := hc.1; omega, hc.2.1, hc.2.2, ?_⟩
        rw [← hn]; exact hk
      case fin =>
        intro c' hc'
        rcases List.mem_append.1 hc' with h1 | h1
        · rcases I.fin c' h1 with ⟨r, hr, e⟩ | hf
          · have hne : c'.worker ≠ c.worker := fun e' ↦ by rw [e', hthr] at hr; cases hr
            exact .inl ⟨r, (hsame _ hne).trans hr, e⟩
          · exact .inr (hγ ▸ h.finView _ _ _ _ _ _ I.rep hf hV)
        · obtain rfl := List.mem_singleton.1 h1
          exact .inl ⟨_, hw, rfl⟩
      case runApart =>
        intro w r hr c' hc'
        rcases (hrun' w r hr).2 with ⟨e, e1⟩ | ⟨e, e1⟩ <;> rcases List.mem_append.1 hc' with h1 | h1
        · have := (I.of c' h1).2
          rw [e1]; exact .inr (.inl (by omega))
        · exact .inl ((List.mem_singleton.1 h1).trans e1.symm)
        · exact I.runApart w r e1 c' h1
        · have := (I.run _ _ e1).taken
          rw [List.mem_singleton.1 h1]; exact .inr (.inr (by omega))
      case mem =>
        intro w r hr
        rcases (hrun' w r hr).2 with ⟨-, e1⟩ | ⟨-, e1⟩
        · exact List.mem_append_right _ (List.mem_singleton.2 e1)
        · exact List.mem_append_left _ (I.mem w r e1)
      case ran => exact fun c' hc' ↦ List.mem_append_left _ (I.ran c' hc')
      case hist => exact I.hist
      case label => exact I.label
      case split =>
        intro w hwT
        by_cases e : w = c.worker
        · subst e
          have := I.split _ hwT
          rw [hthr] at this
          rw [hw, List.filter_append, List.flatMap_append, ← this]
          simp [remSteps, h.flat]
        · rw [hsame w e, I.split w hwT, List.filter_append]
          simp [Ne.symm e]
    · have hloc := (h.ghost _ _ _ _ I.rep).2
      intro v hv
      have := moved_same hm (view_refl hloc) (fun v r hr ↦ (I.run v r hr).view) (v := v) hv
      unfold feet
      rw [this, hm.1]
      exact ⟨fun _ h ↦ h, fun _ h ↦ h⟩
  case ret =>
    rintro ⟨g, s⟩ C w r ⟨cs, hh, I⟩ hr h0
    have R := I.run w r hr
    have hat := R.at_
    rw [h0, Nat.sub_zero] at hat
    have hd := h.done _ _ _ _ _ _ _ hat
    have hloc := (h.ghost _ _ _ _ I.rep).2
    have hvs := view_symm R.view hloc
    refine ⟨by have := hd.1; rw [R.worker] at this; exact this, fun C' hm ↦ ⟨(g, s), ?_, ?_⟩⟩
    · have hsame := fun v hv ↦ moved_same hm (view_refl hloc) (fun v r hr ↦ (I.run v r hr).view) (v := v) hv
      obtain ⟨hγ, hn, hV, hw, -⟩ := hm
      have hpool := h.pool _ _ _ _ _ I.rep hV
      have hVr : D.View r.st.data.dmem C'.mem := view_trans hvs hV
      have hwT : w < D.T := R.worker ▸ R.of.2.2
      have hold : ∀ v r', C'.thr v = some r' → v ≠ w ∧ C.thr v = some r' := by
        intro v r' hr'
        have hv : v ≠ w := fun e ↦ by subst e; rw [hw] at hr'; cases hr'
        exact ⟨hv, hsame v hv ▸ hr'⟩
      refine ⟨cs, hh, ?_⟩
      constructor
      case rep => rw [hγ]; exact hpool.1
      case run =>
        intro v r' hr'
        have R' := I.run v r' (hold v r' hr').2
        exact ⟨R'.worker, R'.of, hn ▸ R'.taken, view_trans (view_symm hV hloc) R'.view, R'.left, hγ ▸ R'.at_⟩
      case apart => exact fun v v' a b hne ha hb ↦ I.apart v v' a b hne (hold v a ha).2 (hold v' b hb).2
      case rest =>
        intro v hvT hv
        rw [hγ]
        by_cases e : v = w
        · subst e
          have := hd.1.2.2.2.2.2
          rw [R.worker] at this
          exact (h.pool _ _ _ _ _ (h.rep _ _ _ _ _ _ _ _ hat) hVr).2 _ hvT this
        · exact hpool.2 v hvT (I.rest v hvT (hsame v e ▸ hv))
      case fresh => rw [hn]; exact I.fresh
      case q => exact I.q
      case first => rw [hn]; exact I.first
      case of => rw [hn]; exact I.of
      case tile => rw [hn]; exact I.tile
      case fin =>
        intro c' hc'
        rw [hγ]
        rcases I.fin c' hc' with ⟨r', hr', e⟩ | hf
        · by_cases e' : c'.worker = w
          · rw [e', hr] at hr'
            obtain rfl := Option.some.inj hr'
            exact .inr (e ▸ h.finView _ _ _ _ _ _ (h.rep _ _ _ _ _ _ _ _ hat) hd.2 hVr)
          · exact .inl ⟨r', (hsame _ e').trans hr', e⟩
        · exact .inr (h.finView _ _ _ _ _ _ I.rep hf hV)
      case runApart => exact fun v r' hr' ↦ I.runApart v r' (hold v r' hr').2
      case mem => exact fun v r' hr' ↦ I.mem v r' (hold v r' hr').2
      case ran => exact I.ran
      case hist => exact I.hist
      case label => exact I.label
      case split =>
        intro v hvT
        by_cases e : v = w
        · subst e
          have := I.split _ hvT
          rw [hr] at this
          rw [hw, ← this]
          simp [remSteps, h0]
        · rw [hsame v e]; exact I.split v hvT
    · intro v hv
      have := moved_same hm (view_refl hloc) (fun v r hr ↦ (I.run v r hr).view) (v := v) hv
      unfold feet
      rw [this, hm.1]
      exact ⟨fun _ h ↦ h, fun _ h ↦ h⟩
  case fin =>
    rintro ⟨g, s⟩ C ⟨cs, hh, I⟩ hidle hn M hV hcell
    have hpool := h.pool _ _ _ _ _ I.rep hV
    refine h.final M C.gh g s cs hpool.1 (fun w hw ↦ hpool.2 w hw (I.rest w hw (hidle w))) hcell ?_ (fun c hc ↦ ?_) I.ran ?_
    · have := I.tile [] hn
      simpa using this
    · rcases I.fin c hc with ⟨r, hr, -⟩ | hf
      · rw [hidle] at hr; cases hr
      · exact h.finView _ _ _ _ _ _ I.rep hf hV
    · refine ⟨hh.map Prod.snd, ?_, I.hist⟩
      have := interleaving_labels hh I.label
      have e : workerSteps steps D.T cs = (List.range D.T).map fun w ↦ (hh.filter (·.1 == w)).map Prod.snd := by
        refine List.map_congr_left fun w hw ↦ ?_
        have := I.split w (List.mem_range.1 hw)
        rw [hidle] at this
        simpa [remSteps] using this.symm
      rw [e]
      exact this
  case move =>
    rintro ⟨g, s⟩ C w r k ⟨cs, hh, I⟩ hr hk
    have R := I.run w r hr
    have hloc := (h.ghost _ _ _ _ I.rep).2
    have hlen := R.left
    have hvs := view_symm R.view hloc
    have hlocr := (h.ghost _ _ _ _ (h.rep _ _ _ _ _ _ _ _ R.at_)).2
    have hat0 := R.at_
    rw [feet_some hr]
    obtain ⟨i, hi⟩ : ∃ i, i = (segs r.c).length - r.left := ⟨_, rfl⟩
    rw [← hi] at hat0 ⊢
    have hilt : i < (segs r.c).length := by omega
    have hseg := h.seg _ _ _ _ _ _ _ _ (C.held w) hilt hat0
      (fun a ⟨v, r', o, hv, hr', ho, ha⟩ ↦ by
        have R' := I.run v r' hr'
        exact ⟨r'.c, r'.m0, _, o, r'.st, ⟨by rw [R.worker, R'.worker]; exact Ne.symm hv,
          I.apart w v r r' (Ne.symm hv) hr hr'⟩, ho ▸ R'.at_, ha⟩)
      (fun c' hc' ↦ by
        rcases I.fin c' (I.ran c' hc') with ⟨r', hr', e⟩ | hf
        · by_cases hv : c'.worker = w
          · rw [hv, hr] at hr'
            exact .inl (e.symm.trans (congrArg Running.c (Option.some.inj hr').symm))
          · have R' := I.run _ r' hr'
            exact .inr (.inr ⟨r'.m0, _, r'.once, r'.st, e ▸ ⟨by rw [R.worker, R'.worker]; exact Ne.symm hv,
              I.apart w _ r r' (Ne.symm hv) hr hr'⟩, e ▸ R'.at_, fun o ho ↦ ⟨_, r', o, hv, hr', ho, rfl⟩⟩)
        · exact .inr (.inl (h.finView _ _ _ _ _ _ I.rep hf R.view)))
    rw [R.worker] at hseg
    refine Eventually.monoR hseg fun st₁ hs₁ ↦ hs₁.imp id fun hs₁ ↦ ?_
    refine SegEnd.mono (fun q _ ↦ ?_) (fun q _ ↦ ?_) (fun _ h ↦ h) (fun _ h ↦ h) (fun q hq ↦ ?_) (fun fr on' st' hG ↦ ?_) hs₁
    · rintro ⟨v, r', hv, hr', hq⟩
      rw [feet_some hr'] at hq
      have R' := I.run v r' hr'
      exact ⟨r'.c, r'.m0, _, r'.once, r'.st, ⟨by rw [R.worker, R'.worker]; exact Ne.symm hv,
        I.apart w v r r' (Ne.symm hv) hr hr'⟩, R'.at_, fun p hp ↦ ((R'.view p).1 hp).trans ((R.view p).1 hp).symm, hq⟩
    · rintro ⟨v, r', hv, hr', hq⟩
      rw [feet_some hr'] at hq
      have R' := I.run v r' hr'
      exact ⟨r'.c, r'.m0, _, r'.once, r'.st, ⟨by rw [R.worker, R'.worker]; exact Ne.symm hv,
        I.apart w v r r' (Ne.symm hv) hr hr'⟩, R'.at_, fun p hp ↦ ((R'.view p).1 hp).trans ((R.view p).1 hp).symm, hq⟩
    · exact ⟨hq.1, by rw [← (R.view q).1 hq.1]; exact hq.2.1, hq.2.2⟩
    obtain ⟨γ', g', hat, hgs, hmv, hfr, hka, hrst, hkeep⟩ := hG
    refine ⟨γ', hgs, hfr, fun C' hm ↦ ⟨(g', runSteps (((segs r.c).getD i []).map (liftStep r.c)) s), ?_, ?_⟩⟩
    all_goals
      obtain ⟨hγ, hn, hV, hw, hoth⟩ := hm
      have hrep' := h.rep _ _ _ _ _ _ _ _ hat
      have hloc' := (h.ghost _ _ _ _ hrep').2
      have hpool := h.pool _ _ _ _ _ hrep' hV
      have hstop : r.c.stop ≤ D.job.tasks := R.of.2.1
      have hrn := hrun r.c hstop _ (hmem r.c i) s I.q
      have hkM : A → Kept C.mem C'.mem := fun ha q hq ↦ by
        rw [view_isSome hV hloc']; exact hka ha q (by rw [view_isSome R.view hloc]; exact hq)
      have hgsM : GhostStep w C.gh γ' C.mem C'.mem := ghostStep_congr hgs
        (fun q ↦ (view_isSome R.view hloc q).symm) (view_isSome hV hloc')
    · -- the other running claims
      have hrunO : ∀ v r', v ≠ w → C'.thr v = some r' → ∃ r₀, C.thr v = some r₀ ∧ r'.c = r₀.c ∧ r'.left = r₀.left ∧
          r'.m0 = r₀.m0 ∧ RunOk D segs At g' (runSteps (((segs r.c).getD i []).map (liftStep r.c)) s) C' v r' := by
        intro v r' hv hr'
        cases e : C.thr v with
        | none => rw [(hoth v hv).1 e] at hr'; cases hr'
        | some r₀ =>
          obtain ⟨M, hM, hq⟩ := (hoth v hv).2 r₀ e
          rw [hM] at hr'
          obtain rfl := Option.some.inj hr'
          have R₀ := I.run v r₀ e
          have hap := I.apart v w r₀ r hv e hr
          have hne : r₀.c.worker ≠ r.c.worker := by rw [R₀.worker, R.worker]; exact hv
          have hVM : D.View C'.mem M := fun q ↦ ⟨(hq q).1, fun hl ↦ by rw [(hq q).2 hl]; exact (R₀.view q).2 hl⟩
          have hlocM := (h.ghost _ _ _ _ hpool.1).2
          refine ⟨r₀, rfl, rfl, rfl, rfl, R₀.worker, R₀.of, by rw [hn]; exact R₀.taken, hVM, R₀.left, ?_⟩
          rw [hγ]
          refine h.stable _ r.c _ _ _ _ _ _ _ _ _ _ M R₀.at_ ⟨R.of, hap, i, rfl⟩
            ⟨r.m0, i, r.once, r.st, hilt, hat0, rfl⟩ hmv hne (h.pool _ _ _ _ _ hpool.1 hVM).1 ?_ ?_ ?_
          · rw [R.worker]
            exact ghostStep_congr hgsM (view_isSome R₀.view hloc) (view_isSome hVM hlocM)
          · intro ha q hq
            rw [view_isSome hVM hlocM]
            exact hkM ha q (by rw [← view_isSome R₀.view hloc]; exact hq)
          · intro q hq'
            by_cases hl : D.Local q
            · exact (hq q).2 hl
            · have hp := hq'.resolve_left hl
              rw [(hq q).1 hl, (hV q).1 hl, hkeep r₀.c (rangesApart_symm hap) q hl (.inl ⟨fun e' ↦ hv (R₀.worker.symm.trans e'.symm),
                _, _, _, _, R₀.at_, fun p hp' ↦ ((R₀.view p).1 hp').trans ((R.view p).1 hp').symm, hp⟩),
                (R.view q).1 hl, (R₀.view q).1 hl]
      have hself : RunOk D segs At g' (runSteps (((segs r.c).getD i []).map (liftStep r.c)) s) C' w
          { r with left := k, st := st', once := on' } :=
        ⟨R.worker, R.of, by rw [hn]; exact R.taken, view_symm hV hloc', by show k ≤ (segs r.c).length; omega, by
          rw [hγ]
          have : (segs r.c).length - k = i + 1 := by omega
          show At r.c r.m0 ((segs r.c).length - k) γ' g' on' st' _
          rw [this]; exact hat⟩
      have hwT : w < D.T := R.worker ▸ R.of.2.2
      refine ⟨cs, hh ++ (((segs r.c).getD i []).map (liftStep r.c)).map fun f ↦ (w, f), ?_⟩
      constructor
      case rep => rw [hγ]; exact hpool.1
      case run =>
        intro v r' hr'
        by_cases e : v = w
        · subst e
          rw [hw] at hr'
          obtain rfl := Option.some.inj hr'
          exact hself
        · obtain ⟨_, -, -, -, -, hok⟩ := hrunO v r' e hr'
          exact hok
      case apart =>
        have key : ∀ v r', C'.thr v = some r' → ∃ r₀, C.thr v = some r₀ ∧ r'.c = r₀.c := by
          intro v r' hr'
          by_cases e : v = w
          · subst e
            rw [hw] at hr'
            obtain rfl := Option.some.inj hr'
            exact ⟨r, hr, rfl⟩
          · obtain ⟨r₀, h1, h2, -⟩ := hrunO v r' e hr'
            exact ⟨r₀, h1, h2⟩
        intro v v' a b hne ha hb
        obtain ⟨a₀, h1, h2⟩ := key v a ha
        obtain ⟨b₀, h3, h4⟩ := key v' b hb
        rw [h2, h4]; exact I.apart v v' _ _ hne h1 h3
      case rest =>
        intro v hvT hv
        have hne : v ≠ w := fun e ↦ by subst e; rw [hw] at hv; cases hv
        have hv0 : C.thr v = none := by
          cases e : C.thr v with
          | none => rfl
          | some r₀ => obtain ⟨M, hM, -⟩ := (hoth v hne).2 r₀ e; rw [hM] at hv; cases hv
        rw [hγ]
        exact hpool.2 v hvT (hrst v hvT hne
          ((h.pool _ _ _ _ _ I.rep R.view).2 v hvT (I.rest v hvT hv0)))
      case fresh =>
        intro c' hc' hs'
        rw [hn] at hs'
        have hf := I.fresh c' hc' hs'
        have ht := R.taken
        have hap : RangesApart c' r.c := .inr (by omega)
        have hne : c' ≠ r.c := fun e ↦ by have := hc'.1; rw [e] at hs' this; omega
        exact ⟨(runLift_other hne _ s).trans hf.1, hrn.2 c' hc'.2.1 hap hf.2⟩
      case q => exact hrn.1
      case first => rw [hn]; exact I.first
      case of => rw [hn]; exact I.of
      case tile => rw [hn]; exact I.tile
      case fin =>
        intro c' hc'
        rcases I.fin c' hc' with ⟨r₀, hr₀, e⟩ | hf
        · by_cases e' : c'.worker = w
          · rw [e', hr] at hr₀
            obtain rfl := Option.some.inj hr₀
            exact .inl ⟨{ r with left := k, st := st', once := on' }, by rw [e']; exact hw, e⟩
          · obtain ⟨M, hM, -⟩ := (hoth _ e').2 r₀ hr₀
            exact .inl ⟨_, hM, e⟩
        · rcases I.runApart w r hr c' hc' with e | hap
          · exact .inl ⟨{ r with left := k, st := st', once := on' }, by rw [e, R.worker]; exact hw, e.symm⟩
          · refine .inr ?_
            rw [hγ]
            refine h.finStable c' r.c _ _ _ _ _ _ _ _ hf I.rep ⟨R.of, hap, i, rfl⟩ hmv hpool.1 (by rw [R.worker]; exact hgsM) hkM
              fun q hl hq ↦ ?_
            rw [(hV q).1 hl, hkeep c' (rangesApart_symm hap) q hl (.inr hq), (R.view q).1 hl]
      case runApart =>
        intro v r' hr' c' hc'
        by_cases e : v = w
        · subst e
          rw [hw] at hr'
          obtain rfl := Option.some.inj hr'
          exact I.runApart _ r hr c' hc'
        · obtain ⟨r₀, h1, h2, -⟩ := hrunO v r' e hr'
          rw [h2]; exact I.runApart v r₀ h1 c' hc'
      case mem =>
        intro v r' hr'
        by_cases e : v = w
        · subst e
          rw [hw] at hr'
          obtain rfl := Option.some.inj hr'
          exact I.mem _ r hr
        · obtain ⟨r₀, h1, h2, -⟩ := hrunO v r' e hr'
          rw [h2]; exact I.mem v r₀ h1
      case ran =>
        intro c' hc'
        by_cases e : c' = r.c
        · rw [e]; exact I.mem w r hr
        · exact I.ran c' fun h1 ↦ hc' ((runLift_other e _ s).trans h1)
      case hist =>
        rw [List.map_append, runSteps_append, ← I.hist]
        simp [Function.comp_def]
      case label =>
        intro x hx
        rcases List.mem_append.1 hx with h1 | h1
        · exact I.label x h1
        · obtain ⟨f, -, rfl⟩ := List.mem_map.1 h1
          exact hwT
      case split =>
        intro v hvT
        have hold := I.split v hvT
        by_cases e : v = w
        · subst e
          rw [hr] at hold
          rw [hw, ← hold, List.filter_append, List.map_append, List.append_assoc]
          congr 1
          have h1 : (segs r.c).drop i = (segs r.c).getD i [] :: (segs r.c).drop (i + 1) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt]
            exact List.drop_eq_getElem_cons hilt
          have h2 : (segs r.c).length - k = i + 1 := by omega
          rw [labels_self]
          simp only [remSteps, h2, ← hi]
          rw [h1, List.flatten_cons, List.map_append]
        · have hrem : remSteps segs (C'.thr v) = remSteps segs (C.thr v) := by
            cases e0 : C.thr v with
            | none => rw [(hoth v e).1 e0]
            | some r₀ => obtain ⟨M, hM, -⟩ := (hoth v e).2 r₀ e0; rw [hM]; rfl
          rw [hrem, ← hold, List.filter_append]
          simp [List.filter_map, Function.comp_def, Ne.symm e]
    · intro v hv
      unfold feet
      cases e : C.thr v with
      | none => rw [(hoth v hv).1 e]; exact ⟨fun _ h ↦ h, fun _ h ↦ h⟩
      | some r₀ =>
        obtain ⟨M, hM, -⟩ := (hoth v hv).2 r₀ e
        have R₀ := I.run v r₀ e
        have hap := I.apart v w r₀ r hv e hr
        rw [hM, hγ]
        have hne : r₀.c.worker ≠ r.c.worker := by rw [R₀.worker, R.worker]; exact hv
        have hk := fun q ↦ h.keep _ r.c _ _ _ γ' _ g' _ _ _ _ q R₀.at_ ⟨R.of, hap, i, rfl⟩ hmv hne
          (by rw [R₀.worker]; exact hgs.2.1 v hv)
        exact ⟨fun q ↦ (hk q).1, fun q ↦ (hk q).2⟩

end

/-- **Steps that realize a model are safe on the machine.** -/
theorem CodeSteps.safe [Host] {D : Disp} {A : Prop} {Loc : Type} {steps : Claim → List (DataMem × Loc → DataMem × Loc)}
    {l0 : Claim → Loc} {Inv : DataMem → Prop} {Ready : Claim → DataMem → Prop} {Post : Ghost → DataMem → Prop}
    {Rep : DataMem → Ghost → DataMem × (Claim → Loc) → Prop}
    {Priv : Claim → MachineData → Nat → Ghost → Option OnceRun → MachineState → BitVec 64 → Prop}
    {Rd Wr : Claim → MachineData → Nat → Ghost → DataMem × (Claim → Loc) → BitVec 64 → Prop}
    {segs : Claim → List (List (DataMem × Loc → DataMem × Loc))}
    {At : Claim → MachineData → Nat → Ghost → Option OnceRun → MachineState → DataMem × (Claim → Loc) → Prop}
    {Keep : Claim → Ghost → BitVec 64 → Prop} {Fin : Claim → Ghost → DataMem → DataMem × (Claim → Loc) → Prop}
    {Mv : Claim → Ghost → DataMem × (Claim → Loc) → Ghost → Prop}
    (h : CodeSteps D A steps l0 Inv Ready Post Rep Priv Rd Wr segs At Keep Fin Mv)
    {Pre : DataMem → Prop} (hrs : ReadySteps Pre Inv l0 Ready steps D.job.tasks) (hpre : Pre D.mem)
    (hrd : ∀ c, ClaimOf D.T D.job.tasks c → D.first ≤ c.start → Ready c D.mem)
    (hrest : ∀ w < D.T, AtRest D.tbs D.off ⟨D.σ, fun w ↦ lineTok (D.lines w), fun _ ↦ False⟩ D.mem w) :
    ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot), Safe D Post Inv fp :=
  let ⟨_, h⟩ := h.toG.safe hrs hpre hrd hrest
  ⟨_, _, _, h⟩

end

end ProverAsm.Runtime
