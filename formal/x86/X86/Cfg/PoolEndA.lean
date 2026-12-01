module

public import X86.Cfg.PoolCtxOk

/-!
# The pool's obligation keeping data memory, and the entry ghost

`poolMA e A fs`: `poolM e` whose invariant also holds the bytes `A` data memory and the dispatcher's `%fs` base `fs`.
`poolCode2R_A` / `poolCode2R_ofA`: `PoolCode2R` for it, as `poolCode2R` / `poolCode2R_of` (the pool's run keeps every
byte of data memory, `RelP.mapped`, and the dispatcher returns with its `%fs` base, `dGoal .done`), so `dispatch`'s
return (`DispatchPostA`) keeps the bytes data memory at its entry when `A` is them.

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

/-- **The pool's model keeping `A` data memory and the dispatcher's `%fs` base `fs`.** -/
def poolMA (e : Env) (A : BitVec 64 → Prop) (fs : BitVec 64) : PoolModel where
  Inv σ := (poolM e).Inv σ ∧ (∀ p, A p → (σ.mem.get? p).isSome) ∧ ∀ t, σ.threads e.i0 = some t → t.fs = fs
  uses := usesFn e

theorem invNorm_poolMA (e : Env) (A : BitVec 64 → Prop) (fs : BitVec 64) : InvNorm (poolMA e A fs) :=
  fun σ σ' hm hl ht ↦ by
  obtain ⟨h1, h2⟩ := invNorm_poolM e σ σ' hm hl ht
  refine ⟨fun h ↦ ⟨h1 h.1, fun p hp ↦ by rw [hm]; exact h.2.1 p hp, fun t' ht' ↦ ?_⟩, h2⟩
  obtain ⟨u, hu, -, -, hfs, -⟩ := normT_inv (ht e.i0).symm ht'
  rw [← hfs]
  exact h.2.2 u hu

theorem dispatchPre_ofA {e : Env} {A : BitVec 64 → Prop} {fs : BitVec 64} {F : TaskFamily} {D : Nat} {σ : CState}
    {i : Nat} {t : Thread} (h : DispatchPre (poolMA e A fs) F D σ i t) : DispatchPre (poolM e) F D σ i t :=
  { h with inv := h.inv.1 }

/-- **The pool's obligation keeping `A` data memory and `fs`** (`poolCode2R`'s proof, `A` from `RelP.mapped`). -/
theorem poolCode2R_A {e : Env} {O2 : Oracle} {F : TaskFamily} {D : Nat} {R0 : MachineData → BitVec 64 → Option Nat}
    (A : BitVec 64 → Prop) (fs : BitVec 64) (he : EnvOk e (poolO e O2)) (hX : ExtTraps (poolO e O2))
    (hok : ProgStoresOk)
    (hctx : ∀ σ t ws wk pub qw (T : Nat), DispatchPre (poolM e) F D σ e.i0 t → IdleP e σ ws wk pub qw →
      Mem.loadInt σ.mem numThreadsAddr 8 = some (T : Int) → T ≤ 2 ^ 32 →
      CtxOk (ctxOf e F D σ t ws T) ∧ PoolSegs (ctxOf e F D σ t ws T)) :
    PoolCode2R (poolMA e A fs) (poolO e O2) e.errno D F (entryGX e F R0) (IdleOwn e) := by
  intro σ i t g hpreA hG
  have hpre := dispatchPre_ofA hpreA
  obtain ⟨ws, wk, pub, qw, hI, hown, -⟩ := hG
  obtain rfl := dispatchPre_main he hpre
  obtain ⟨T, -, hT32, hTl, -⟩ := hI.num
  obtain ⟨hc, hs⟩ := hctx σ t ws wk pub qw T hpre hI hTl hT32
  let c := ctxOf e F D σ t ws T
  have hUp : ∀ p, (poolB p ∨ c.m0.dmem.get? p = Option.none) →
      poolU (poolMA e A fs) F D σ t p ∧ ¬ c.F.out 0 c.F.n c.m0 p := by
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
    rw [← hpreA.inv.2.2 t hpreA.thread]
    unfold Thread.fs
    exact congrArg _ hfs
  exact .inl ⟨⟨t', h1, h2, h3, h4, h5, h6, ⟨hInv, fun p hp ↦ h.mapped p (hpreA.inv.2.1 p hp), hfsK⟩, h7, h8, h9⟩,
    ⟨_, _, _, _, hIdle, h.entryOwn_done hd⟩, hidle⟩

/-- **`poolCode2R_A` from the context's sources** (as `poolCode2R_of`). -/
theorem poolCode2R_ofA {e : Env} {O2 : Oracle} {F : TaskFamily} {D : Nat}
    {R0 : MachineData → BitVec 64 → Option Nat} (A : BitVec 64 → Prop) (fs : BitVec 64) (he : EnvOk e (poolO e O2))
    (hX : ExtTraps (poolO e O2)) (hok : ProgStoresOk) (hf : FamCtx e F D)
    (hent : ∀ σ t, DispatchPre (poolM e) F D σ e.i0 t → EntryCtx F D (dstate σ t) ∧ StaticsCtx e F D σ t)
    (hseg : ∀ c : Ctx, c.toEnv = e → CtxOk c → PoolSegs c) :
    PoolCode2R (poolMA e A fs) (poolO e O2) e.errno D F (entryGX e F R0) (IdleOwn e) :=
  poolCode2R_A A fs he hX hok (fun σ t ws _ _ _ _ hpre _ hTl hT32 ↦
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
