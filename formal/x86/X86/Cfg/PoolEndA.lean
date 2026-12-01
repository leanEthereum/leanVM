module

public import X86.Cfg.PoolCtxOk

/-!
# The pool's obligation keeping data memory, and the entry ghost

`poolMA e A fs U0`: `poolM e` whose invariant also holds the bytes `A` data memory, the dispatcher's `%fs` base `fs`,
and the pool's bytes among `U0` or outside `A`. `poolCode2R_A` / `poolCode2R_ofA`: `PoolCode2R` for it, as
`poolCode2R` / `poolCode2R_of` (the pool's run keeps every byte of data memory, `RelP.mapped`; the dispatcher returns
with its `%fs` base, `dGoal .done`; the pool's bytes at the return were the pool's at the entry or no data memory,
`usesFn_done`), so `dispatch`'s return (`DispatchPostA`) keeps the bytes data memory at its entry when `A` is them,
and adds to the pool's bytes only bytes that were no data memory when `U0` is the entry's.

`usesFn_done` needs a worker's depth to be a function of its pc (`WDepthFun`): then a byte of another thread's in
`usesFn` is an idle worker's (`IdleP.wk_of_uses`, the converse of `usesFn_of_idle`).

The pool's run ends with the owners between dispatches (`IdleOwn`, `RelP.entryOwn_done`). `entryGhost`: an explicit
ghost meeting `EntryOwn` with the idle pool (`entryOwn_ghost`, `idleOwn_ghost`); `entryGX` (`entryG` without its
no-zero-sized-block clause, which only allocating families need) holds of every `IdleOwn` ghost with the entry's
registry (`entryGX_of`); `entryRX_entryGX`: the lift's `EntryRX` of `entryGX` for tasks that do not allocate;
`entryR_entryG`: the lift's `EntryR` of `entryG`.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool

@[expose] public section

variable [Host]

/-! ## Keeping data memory -/

/-- **The entry ghost's predicate without its no-zero-sized-block clause**: `entryG` for families that do not
allocate. -/
def entryGX (e : Env) (F : TaskFamily) (R0 : MachineData → BitVec 64 → Option Nat) (σ : CState) (t : Thread)
    (g : Ghost) : Prop :=
  ∃ ws wk pub qw, IdleP e σ ws wk pub qw ∧ EntryOwn e σ g ws ∧
    ∀ q, (F.ro (dstate σ t) q ∨ F.out 0 F.n (dstate σ t) q) → (σ.mem.get? q).isSome → σ.live q = R0 (dstate σ t) q

/-- **The pool's model keeping `A` data memory and the dispatcher's `%fs` base `fs`**, its bytes among `U0` or
outside `A`. -/
def poolMA (e : Env) (A : BitVec 64 → Prop) (fs : BitVec 64) (U0 : BitVec 64 → Prop) : PoolModel where
  Inv σ := (poolM e).Inv σ ∧ (∀ p, A p → (σ.mem.get? p).isSome) ∧ (∀ t, σ.threads e.i0 = some t → t.fs = fs) ∧
    ∀ p, usesFn e σ p → U0 p ∨ ¬ A p
  uses := usesFn e

theorem invNorm_poolMA (e : Env) (A : BitVec 64 → Prop) (fs : BitVec 64) (U0 : BitVec 64 → Prop) :
    InvNorm (poolMA e A fs U0) := fun σ σ' hm hl ht ↦ by
  obtain ⟨h1, h2⟩ := invNorm_poolM e σ σ' hm hl ht
  refine ⟨fun h ↦ ⟨h1 h.1, fun p hp ↦ by rw [hm]; exact h.2.1 p hp, fun t' ht' ↦ ?_,
    fun p hp ↦ h.2.2.2 p (usesFn_norm (fun j ↦ (ht j).symm) hp)⟩, h2⟩
  obtain ⟨u, hu, -, -, hfs, -⟩ := normT_inv (ht e.i0).symm ht'
  rw [← hfs]
  exact h.2.2.1 u hu

theorem dispatchPre_ofA {e : Env} {A : BitVec 64 → Prop} {fs : BitVec 64} {U0 : BitVec 64 → Prop} {F : TaskFamily}
    {D : Nat} {σ : CState} {i : Nat} {t : Thread} (h : DispatchPre (poolMA e A fs U0) F D σ i t) :
    DispatchPre (poolM e) F D σ i t :=
  { h with inv := h.inv.1 }

/-! ## The pool's bytes at the return -/

/-- **A worker's depth is a function of its pc.** -/
def WDepthFun (e : Env) : Prop := ∀ pc o o', wDepth e pc o → wDepth e pc o' → o = o'

/-- **A byte of another thread's in `usesFn` is an idle worker's** (the converse of `usesFn_of_idle`). -/
theorem IdleP.wk_of_uses {e : Env} {σ : CState} {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat}
    (h : IdleP e σ ws wk pub qw) (hf : WDepthFun e) {p : BitVec 64} {j : Nat} {t : Thread} {o : Nat}
    (hj : j ≠ e.i0) (ht : σ.threads j = some t) (hdo : wDepth e t.pc o)
    (hw : wRegion e ⟨j, rspOf t.cpu + BitVec.ofNat 64 o, t.fs⟩ p) : ∃ d ∈ ws, wRegion e d p := by
  by_cases hd : ∃ d ∈ ws, d.tid = j
  · obtain ⟨d, hd, rfl⟩ := hd
    obtain ⟨t', o', ht', hdo', hsp, hfs⟩ := h.frame hd
    obtain rfl : t = t' := Option.some.inj (ht.symm.trans ht')
    obtain rfl := hf _ _ _ hdo hdo'
    refine ⟨d, hd, ?_⟩
    show InRange (d.sp - _) _ p ∨ InRange (d.fs - _) _ p
    rw [hsp, hfs]
    exact hw
  · rw [h.none j hj fun d hd' he ↦ hd ⟨d, hd', he⟩] at ht
    cases ht

/-- **The pool's bytes at a dispatch's return** (`σ`, the workers `ws`) were the pool's at its entry (`σ0`, the workers
`ws0`) or no data memory: a new worker's bytes were not, the main thread keeps its `%fs` base. -/
theorem usesFn_done {e : Env} (hf : WDepthFun e) {σ0 σ : CState} {ws0 ws : List WkD} {wk0 wk : List Wk}
    {pub0 pub : Nat} {qw0 qw : Nat → Nat} (hI0 : IdleP e σ0 ws0 wk0 pub0 qw0) (hI : IdleP e σ ws wk pub qw)
    (hnew : ∀ d ∈ ws, d ∈ ws0 ∨ ∀ p, wRegion e d p → σ0.mem.get? p = none)
    (hfs : ∀ t, σ.threads e.i0 = some t → ∃ t0, σ0.threads e.i0 = some t0 ∧ t0.fs = t.fs) {p : BitVec 64}
    (hp : usesFn e σ p) : usesFn e σ0 p ∨ σ0.mem.get? p = none := by
  rcases hp with hb | ⟨t, ht, hit⟩ | ⟨j, t, o, hj, ht, hdo, hw⟩
  · exact .inl (.inl hb)
  · obtain ⟨t0, ht0, he⟩ := hfs t ht
    exact .inl (.inr (.inl ⟨t0, ht0, by rw [he]; exact hit⟩))
  · obtain ⟨d, hd, hwd⟩ := hI.wk_of_uses hf hj ht hdo hw
    rcases hnew d hd with h0 | hn
    · exact .inl (usesFn_of_idle hI0 h0 hwd)
    · exact .inr (hn p hwd)

/-- **The pool's obligation keeping `A` data memory and `fs`** (`poolCode2R`'s proof, `A` from `RelP.mapped`). -/
theorem poolCode2R_A {e : Env} {O2 : Oracle} {F : TaskFamily} {D : Nat} {R0 : MachineData → BitVec 64 → Option Nat}
    (A : BitVec 64 → Prop) (fs : BitVec 64) (U0 : BitVec 64 → Prop) (he : EnvOk e (poolO e O2))
    (hX : ExtTraps (poolO e O2)) (hok : ProgStoresOk) (hfun : WDepthFun e)
    (hctx : ∀ σ t ws wk pub qw (T : Nat), DispatchPre (poolM e) F D σ e.i0 t → IdleP e σ ws wk pub qw →
      Mem.loadInt σ.mem numThreadsAddr 8 = some (T : Int) → T ≤ 2 ^ 32 →
      CtxOk (ctxOf e F D σ t ws T) ∧ PoolSegs (ctxOf e F D σ t ws T)) :
    PoolCode2R (poolMA e A fs U0) (poolO e O2) e.errno D F (entryGX e F R0) (IdleOwn e) := by
  intro σ i t g hpreA hG
  have hpre := dispatchPre_ofA hpreA
  obtain ⟨ws, wk, pub, qw, hI, hown, -⟩ := hG
  obtain rfl := dispatchPre_main he hpre
  obtain ⟨T, -, hT32, hTl, -⟩ := hI.num
  obtain ⟨hc, hs⟩ := hctx σ t ws wk pub qw T hpre hI hTl hT32
  let c := ctxOf e F D σ t ws T
  have hUp : ∀ p, (poolB p ∨ c.m0.dmem.get? p = Option.none) →
      poolU (poolMA e A fs U0) F D σ t p ∧ ¬ c.F.out 0 c.F.n c.m0 p := by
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
  obtain ⟨⟨⟨t', h1, h2, h3, h4, h5, h6, hInv, h7, h8, h9⟩, hIdle⟩, hidle⟩ :=
    done_post hc rfl rfl hpre hI hinv h hd hr hat (h.wOwn_done hinv hd)
  have hfsK : ∀ u, x.1.1.threads e.i0 = some u → u.fs = fs := fun u hu ↦ by
    obtain ⟨t'', ht'', -, hrun⟩ := h.disp
    obtain ⟨r', hr', hs', hg', -⟩ := hrun.1 (hidle c.i0)
    rw [hr] at hr'
    cases hr'
    have hgo : dGoal c .done a.qd (locOf x.1.1 x.1.2 c.i0 t'') := by rw [← hd, ← hg', ← hs']; exact hat
    obtain ⟨-, -, -, hfs, -⟩ := hgo
    obtain rfl : t'' = u := Option.some.inj (ht''.symm.trans hu)
    rw [← hpreA.inv.2.2.1 t hpreA.thread]
    unfold Thread.fs
    exact congrArg _ hfs
  have hU : ∀ p, usesFn e x.1.1 p → U0 p ∨ ¬ A p := fun p hp ↦ by
    rcases usesFn_done hfun hI hIdle h.newW (fun u hu ↦ ⟨t, hpreA.thread, by
        rw [hpreA.inv.2.2.1 t hpreA.thread, hfsK u hu]⟩) hp with h0 | hn
    · exact hpreA.inv.2.2.2 p h0
    · exact .inr fun hA ↦ by
        have := hpreA.inv.2.1 p hA
        rw [hn] at this
        cases this
  exact .inl ⟨⟨t', h1, h2, h3, h4, h5, h6, ⟨hInv, fun p hp ↦ h.mapped p (hpreA.inv.2.1 p hp), hfsK, hU⟩, h7, h8,
    h9⟩, ⟨_, _, _, _, hIdle, h.entryOwn_done hd⟩, hidle⟩

/-- **`poolCode2R_A` from the context's sources** (as `poolCode2R_of`). -/
theorem poolCode2R_ofA {e : Env} {O2 : Oracle} {F : TaskFamily} {D : Nat}
    {R0 : MachineData → BitVec 64 → Option Nat} (A : BitVec 64 → Prop) (fs : BitVec 64) (U0 : BitVec 64 → Prop)
    (he : EnvOk e (poolO e O2)) (hX : ExtTraps (poolO e O2)) (hok : ProgStoresOk) (hfun : WDepthFun e)
    (hf : FamCtx e F D)
    (hent : ∀ σ t, DispatchPre (poolM e) F D σ e.i0 t → EntryCtx F D (dstate σ t) ∧ StaticsCtx e F D σ t)
    (hseg : ∀ c : Ctx, c.toEnv = e → CtxOk c → PoolSegs c) :
    PoolCode2R (poolMA e A fs U0) (poolO e O2) e.errno D F (entryGX e F R0) (IdleOwn e) :=
  poolCode2R_A A fs U0 he hX hok hfun (fun σ t ws _ _ _ _ hpre _ hTl hT32 ↦
    have hc := ctxOk_of hf hpre (hent σ t hpre).1 (hent σ t hpre).2 ws hTl hT32
    ⟨hc, hseg _ rfl hc⟩)

/-- `StaticsCtx` depends only on the dispatcher's state. -/
theorem StaticsCtx.congr {e : Env} {F : TaskFamily} {D : Nat} {σ σ' : CState} {t t' : Thread}
    (h : StaticsCtx e F D σ t) (hd : dstate σ' t' = dstate σ t) : StaticsCtx e F D σ' t' := by
  have hm : σ'.mem = σ.mem := congrArg MachineData.dmem hd
  have hfs : t'.fs = t.fs := by
    show t'.cpu.regs.fsBase.toBitVec = t.cpu.regs.fsBase.toBitVec
    have e1 := congrArg MachineData.regs hd
    have e2 : t'.cpu.regs = t.cpu.regs := e1
    rw [e2]
  exact ⟨fun p hp ↦ by rw [hm]; exact h.poolMapped p hp, fun p hp ↦ by rw [hd]; exact h.numApart p hp,
    fun p hp ↦ h.statics p (by rw [← hfs]; exact hp),
    fun p hp ↦ by rw [hm]; exact h.errMapped p (by rw [← hfs]; exact hp)⟩

/-! ## The entry ghost -/

open Classical in
/-- The thread of the first of the workers `ws` whose bytes hold `p`, `i0` if none. -/
noncomputable def wTid (e : Env) (ws : List WkD) (i0 : Nat) (p : BitVec 64) : Nat :=
  ((ws.find? fun d ↦ decide (wRegion e d p)).map WkD.tid).getD i0

omit [Host] in
open Classical in
theorem wTid_of {e : Env} {ws : List WkD} {i0 : Nat} {p : BitVec 64} {d : WkD} (hd : d ∈ ws) (hw : wRegion e d p)
    (hu : ∀ d' ∈ ws, wRegion e d' p → d'.tid = d.tid) : wTid e ws i0 p = d.tid := by
  unfold wTid
  cases hf : ws.find? (fun d ↦ decide (wRegion e d p)) with
  | none => exact absurd hw (by simpa using List.find?_eq_none.mp hf d hd)
  | some d' =>
    have h1 : decide (wRegion e d' p) = true := List.find?_some (p := fun d ↦ decide (wRegion e d p)) hf
    exact hu d' (List.mem_of_find?_eq_some hf) (of_decide_eq_true h1)

omit [Host] in
open Classical in
theorem wTid_none {e : Env} {ws : List WkD} {i0 : Nat} {p : BitVec 64} (h : ∀ d ∈ ws, ¬ wRegion e d p) :
    wTid e ws i0 p = i0 := by
  unfold wTid
  rw [List.find?_eq_none.mpr fun d hd ↦ by simpa using h d hd]
  rfl

open Classical in
/-- **The owners between dispatches** for the workers `ws` at `σ`: bytes that are not data memory `free`, `POOL`
`shared`, `NUM_THREADS` `ro`, each worker's bytes its own, every other byte the main thread's; no thread dirty. -/
noncomputable def entryGhost (e : Env) (σ : CState) (ws : List WkD) : Ghost where
  own p := if σ.mem.get? p = none then .free else if poolB p then .shared
    else if InRange numThreadsAddr 8 p then .ro else .thread (wTid e ws e.i0 p)
  dirty _ := false

/-- **The entry ghost meets `EntryOwn`** with the idle pool, `POOL` apart from `NUM_THREADS`. -/
theorem entryOwn_ghost {e : Env} {σ : CState} {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat}
    (hI : IdleP e σ ws wk pub qw) (hPN : ∀ p, poolB p → ¬ InRange numThreadsAddr 8 p) :
    EntryOwn e σ (entryGhost e σ ws) ws := by
  refine ⟨fun p hm ↦ ?_, fun p hn ↦ by simp only [entryGhost, hn, ↓reduceIte], fun _ ↦ rfl⟩
  have hm' : ¬ σ.mem.get? p = none := fun h ↦ by rw [h] at hm; cases hm
  refine ⟨fun hb ↦ by simp only [entryGhost, hm', hb, ↓reduceIte], fun hn ↦ ?_, fun d hd hw ↦ ?_,
    fun h1 h2 h4 ↦ ?_⟩
  · have hb : ¬ poolB p := fun hb ↦ hPN p hb hn
    simp only [entryGhost, hm', hb, hn, ↓reduceIte]
  · have hw' := hI.wapart d hd p hw
    simp only [entryGhost, hm', hw'.1, hw'.2.1, ↓reduceIte]
    exact congrArg Owner.thread (wTid_of hd hw hw'.2.2)
  · simp only [entryGhost, hm', h1, h2, ↓reduceIte]
    exact congrArg Owner.thread (wTid_none h4)

/-- **The owners between dispatches exist** for the idle pool. -/
theorem idleOwn_ghost {e : Env} {σ : CState} {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat}
    (hI : IdleP e σ ws wk pub qw) (hPN : ∀ p, poolB p → ¬ InRange numThreadsAddr 8 p) :
    IdleOwn e σ (entryGhost e σ ws) :=
  ⟨ws, wk, pub, qw, hI, entryOwn_ghost hI hPN⟩

/-- **`entryGX` from the owners between dispatches**, the registry the entry's. -/
theorem entryGX_of {e : Env} {F : TaskFamily} {σ : CState} {t : Thread} {g : Ghost} (h : IdleOwn e σ g) :
    entryGX e F (fun _ ↦ σ.live) σ t g := by
  obtain ⟨ws, wk, pub, qw, hI, hown⟩ := h
  exact ⟨ws, wk, pub, qw, hI, hown, fun _ _ _ ↦ rfl⟩

/-- **The lift's entry facts of `entryGX`**, for tasks that do not allocate (no allocator entry). -/
theorem entryRX_entryGX (e : Env) (F : TaskFamily) (R0 : MachineData → BitVec 64 → Option Nat) :
    EntryRX (fun _ ↦ none) F R0 (entryGX e F R0) := by
  rintro σ t g ⟨ws, wk, pub, qw, -, hown, hR⟩
  exact ⟨fun p k hn ho ↦ (by rw [hown.2.1 p hn] at ho; cases ho), fun ⟨_, h⟩ ↦ absurd h Bool.false_ne_true,
    hR⟩

/-- **The lift's entry facts of `entryG`.** -/
theorem entryR_entryG (e : Env) (F : TaskFamily) (R0 : MachineData → BitVec 64 → Option Nat) :
    EntryR F R0 (entryG e F R0) := by
  rintro σ t g ⟨ws, wk, pub, qw, -, hown, hz, hR⟩
  exact ⟨fun p k hn ho ↦ (by rw [hown.2.1 p hn] at ho; cases ho), hz, hR⟩

end

end X86.Conc.Rel
