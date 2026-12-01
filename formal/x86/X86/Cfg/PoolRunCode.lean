module

public import X86.Cfg.PoolRunMain
public import X86.Cfg.PoolRunDone

/-!
# The pool's obligation `PoolCode2R`

`poolCode2R`: the pool's code meets `PoolCode2R` for the pool model `poolM e` and the entry ghost `entryG`, from
`pool_runs` with the entry (`entry_IA`), the return (`done_post`) and the bytes the pool writes (`local_writes`). The
dispatch's context is `ctxOf`: the environment, the family, the entry state and registry, `NUM_THREADS`'s value, the
stack bound, the idle workers. Its hypotheses: `CtxOk` and `PoolSegs` for every such context (`hctx`). At `done`
each worker owns no byte outside its own (`RelP.wOwn_done`).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool

@[expose] public section

/-- **A dispatch's context** from its entry `σ`, `t`, the idle workers `ws` and `NUM_THREADS`'s value `T`. -/
def ctxOf (e : Env) (F : TaskFamily) (D : Nat) (σ : CState) (t : Thread) (ws : List WkD) (T : Nat) : Ctx :=
  { toEnv := e, F := F, m0 := dstate σ t, L0 := σ.live, T := T, D := D, ws0 := ws }

variable [Host]

/-- The pool model's oracle for the environment `e`, `O2` the other external functions. -/
def poolO (e : Env) (O2 : Oracle) : Oracle := (poolOracleR e.stk e.img e.errno e.ostack binPoolExt).join O2

/-- **At `done`, each worker owns only its bytes**: it is outside its drain. -/
theorem RelP.wOwn_done {c : Ctx} {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (h : RelP c x ps a f)
    (hinv : Inv c.F.n c.T ps) (hd : ps.d = .done) :
    ∀ d ∈ a.ws, ∀ p, x.1.2.own p = .thread d.tid → wRegion c.toEnv d p := fun d hdm p ho ↦ by
  obtain ⟨k, w, hk, hw⟩ := h.wkAt hdm
  have hwok := hinv.wok w (List.mem_of_getElem? hw)
  rw [hd] at hwok
  exact h.wOwn k d w hk hw (idle_work (idle_of_post_false hwok).2).1 p ho

/-- **The pool's obligation.** -/
theorem poolCode2R {e : Env} {O2 : Oracle} {F : TaskFamily} {D : Nat} {R0 : MachineData → BitVec 64 → Option Nat}
    (he : EnvOk e (poolO e O2)) (hX : ExtTraps (poolO e O2)) (hok : ProgStoresOk)
    (hctx : ∀ σ t ws wk pub qw (T : Nat), DispatchPre (poolM e) F D σ e.i0 t → IdleP e σ ws wk pub qw →
      Mem.loadInt σ.mem numThreadsAddr 8 = some (T : Int) → T ≤ 2 ^ 32 →
      CtxOk (ctxOf e F D σ t ws T) ∧ PoolSegs (ctxOf e F D σ t ws T)) :
    PoolCode2R (poolM e) (poolO e O2) e.errno D F (entryG e F R0) (IdleOwn e) := by
  intro σ i t g hpre hG
  obtain ⟨ws, wk, pub, qw, hI, hown, -, -⟩ := hG
  obtain rfl := dispatchPre_main he hpre
  obtain ⟨T, -, hT32, hTl, -⟩ := hI.num
  obtain ⟨hc, hs⟩ := hctx σ t ws wk pub qw T hpre hI hTl hT32
  let c := ctxOf e F D σ t ws T
  have hUp : ∀ p, (poolB p ∨ c.m0.dmem.get? p = Option.none) →
      poolU (poolM e) F D σ t p ∧ ¬ c.F.out 0 c.F.n c.m0 p := by
    rintro p (hb | hn)
    · exact ⟨⟨.inl (.inl hb), (hc.poolApart p hb).1 ∘ .inl⟩, (hc.poolApart p hb).1 ∘ .inr⟩
    · refine ⟨⟨.inr (.inr hn), fun hr ↦ ?_⟩, fun ho ↦ ?_⟩
      · have := hc.roMapped p hr
        rw [show c.m0.dmem.get? p = Option.none from hn] at this
        cases this
      · have := hc.outMapped p ho
        rw [show c.m0.dmem.get? p = Option.none from hn] at this
        cases this
  obtain ⟨m, f, hIA⟩ := entry_IA (c := c) he hc hs rfl rfl hpre hI hown
  refine pool_runs (c := c) hs he hc hX hok hUp
    (fun x ps a f h ↦ local_writes hc rfl hpre hI h) (fun x hab ↦ .inr hab) ?_ _ m f hIA
  intro x ps a f r hinv h hd hr hat
  obtain ⟨⟨hpost, hIdle⟩, hidle⟩ := done_post hc rfl rfl hpre hI hinv h hd hr hat (h.wOwn_done hinv hd)
  exact .inl ⟨hpost, ⟨_, _, _, _, hIdle, h.entryOwn_done hd⟩, hidle⟩


/-- **The owners between dispatches pass to the real machine** (`QNorm`). -/
theorem qNorm_idleOwn (e : Env) : QNorm (IdleOwn e) := by
  intro σ σ' g g' hm _ ht hdi ho ⟨ws, wk, pub, qw, hI, hown⟩
  have hk : ∀ p, (σ.mem.get? p).isSome → g'.own p = g.own p := fun p hp ↦
    (ho p).resolve_right fun ⟨hn, _⟩ ↦ by rw [hn] at hp; cases hp
  refine ⟨ws, wk, pub, qw, idleP_norm hm ht hI, fun p hp ↦ ?_, fun p hn ↦ ?_, fun j ↦ by rw [hdi]; exact hown.2.2 j⟩
  · rw [hm] at hp
    rw [hk p hp]
    exact hown.1 p hp
  · rw [hm] at hn
    rcases ho p with e | ⟨-, e⟩
    · rw [e]; exact hown.2.1 p hn
    · exact e

end

end X86.Conc.Rel
