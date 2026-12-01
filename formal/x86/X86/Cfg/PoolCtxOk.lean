module

public import X86.Cfg.PoolRunCode

/-!
# The dispatch's context from its sources

`ctxOk_of`: `CtxOk` of a dispatch's context (`ctxOf`) from what the family and stack bound give every dispatch
(`FamCtx`, with `TileDisjoint`), the footprint at the entry (`EntryCtx`), the statics at the entry (`StaticsCtx`),
`DispatchPre` and the idle pool (`NUM_THREADS`'s value). `poolCode2R_of`: the pool's obligation with these hypotheses
in place of `CtxOk`, `PoolSegs` from every context meeting `CtxOk` (stage 3).

`idleP_start`: the idle pool at the start of a run (only the main thread, `POOL`'s idle bytes and `published` zero,
`started` clear). `wk_win`: a worker's bytes miss the dispatcher's stack window.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW

@[expose] public section

variable [Host]

/-- **What the family `F` and the stack bound `D` give every dispatch**: the task's entry outside the pool's code and
its external entries, the counts within 64 bits for any thread count up to `2^32`, the stacks within their bounds,
the task's result keeping the callee-saved registers and DF, the ranges' outputs within the whole range's and apart. -/
structure FamCtx (e : Env) (F : TaskFamily) (D : Nat) : Prop where
  fn : ∀ pc, poolPc e pc → pc ≠ F.fn
  extFn : ∀ pc, binPoolExt pc ≠ none → pc ≠ F.fn
  nT : F.n + 4096 * 2 ^ 32 < 2 ^ 64
  dStk : 152 + F.stack ≤ D
  stk : 88 + F.stack ≤ e.stk
  ostkW : e.ostack + 88 ≤ e.stk
  ostkD : e.ostack + 152 ≤ D
  fam : FamOk F
  tiles : TileDisjoint F

/-- **The footprint at a dispatch's entry `m0`**: data memory, apart from the stack window; no output an input. -/
structure EntryCtx (F : TaskFamily) (D : Nat) (m0 : MachineData) : Prop where
  outMapped : ∀ p, F.out 0 F.n m0 p → (m0.dmem.get? p).isSome
  roMapped : ∀ p, F.ro m0 p → (m0.dmem.get? p).isSome
  winApart : ∀ p, InRange (stackWin D m0) (D + 8) p → ¬ (F.ro m0 p ∨ F.out 0 F.n m0 p)
  outRo : ∀ p, F.out 0 F.n m0 p → ¬ F.ro m0 p

/-- **The statics at a dispatch's entry** `σ`, `t`: `POOL` data memory, `NUM_THREADS` apart from the window and the
outputs, the main thread's `IN_TASK` and `errno` apart from `POOL` and `NUM_THREADS`, `errno` data memory. -/
structure StaticsCtx (e : Env) (F : TaskFamily) (D : Nat) (σ : CState) (t : Thread) : Prop where
  poolMapped : ∀ p, poolB p → (σ.mem.get? p).isSome
  numApart : ∀ p, InRange numThreadsAddr 8 p →
    ¬ InRange (stackWin D (dstate σ t)) (D + 8) p ∧ ¬ F.out 0 F.n (dstate σ t) p
  statics : ∀ p, (p = inTaskOf t.fs ∨ e.errno t.fs p) → ¬ poolB p ∧ ¬ InRange numThreadsAddr 8 p
  errMapped : ∀ p, e.errno t.fs p → (σ.mem.get? p).isSome

/-- **`CtxOk` from its sources.** -/
theorem ctxOk_of {e : Env} {F : TaskFamily} {D : Nat} (hf : FamCtx e F D) {σ : CState} {t : Thread}
    (hpre : DispatchPre (poolM e) F D σ e.i0 t) (hen : EntryCtx F D (dstate σ t)) (hst : StaticsCtx e F D σ t)
    (ws : List WkD) {T : Nat} (hTl : Mem.loadInt σ.mem numThreadsAddr 8 = some (T : Int)) (hT32 : T ≤ 2 ^ 32) :
    CtxOk (ctxOf e F D σ t ws T) := by
  have hU : ∀ p, (p = inTaskOf t.fs ∨ e.errno t.fs p) → usesFn e σ p := fun p h ↦ .inr (.inl ⟨t, hpre.thread, h⟩)
  have hap := hpre.apart
  have htl := hf.tiles _ hpre.dpre
  exact
    { fn := hf.fn
      nT := Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 4096 hT32) _) hf.nT
      T32 := hT32
      D := hf.dStk
      stk := hf.stk
      sub := fun s e' p h1 h2 ho ↦ (htl.1 s e' p h1 h2 ho).1
      outMapped := hen.outMapped
      roMapped := hen.roMapped
      winApart := hen.winApart
      poolApart := fun p hb ↦ ⟨fun h ↦ hap p (h.elim .inl (.inr ∘ .inl)) (.inl hb), hst.poolMapped p hb⟩
      fam := hf.fam
      disj := htl.2
      nro := fun s e' p h1 h2 ho ↦ (htl.1 s e' p h1 h2 ho).2
      dstk := hpre.stack
      dal := hpre.align
      winIT := fun hw ↦ hap _ (.inr (.inr hw)) (hU _ (.inl rfl))
      winErr := fun p hp hw ↦ hap p (.inr (.inr hw)) (hU p (.inr hp))
      errOut := fun p hp ho ↦ hap p (.inr (.inl ho)) (hU p (.inr hp))
      errMapped := hst.errMapped
      ostkW := hf.ostkW
      ostkD := hf.ostkD
      extFn := hf.extFn
      num := hTl
      numApart := hst.numApart
      statics := hst.statics
      outRo := hen.outRo }

/-- **The pool's obligation from the context's sources**: the family's facts, the entry's footprint and statics at
every dispatch entry, the pool's segments for every context meeting `CtxOk` (stage 3), and `hwo`. -/
theorem poolCode2R_of {e : Env} {O2 : Oracle} {F : TaskFamily} {D : Nat}
    {R0 : MachineData → BitVec 64 → Option Nat} (he : EnvOk e (poolO e O2)) (hX : ExtTraps (poolO e O2))
    (hok : ProgStoresOk) (hf : FamCtx e F D)
    (hent : ∀ σ t, DispatchPre (poolM e) F D σ e.i0 t → EntryCtx F D (dstate σ t) ∧ StaticsCtx e F D σ t)
    (hseg : ∀ c : Ctx, c.toEnv = e → CtxOk c → PoolSegs c)
    (hwo : ∀ (c : Ctx) x ps a f, c.toEnv = e → Inv c.F.n c.T ps → RelP c x ps a f → ps.d = .done →
      ∀ d ∈ a.ws, ∀ p, x.1.2.own p = .thread d.tid → wRegion e d p) :
    PoolCode2R (poolM e) (poolO e O2) e.errno D F (entryG e F R0) :=
  poolCode2R he hX hok (fun σ t ws _ _ _ _ hpre _ hTl hT32 ↦
    have hc := ctxOk_of hf hpre (hent σ t hpre).1 (hent σ t hpre).2 ws hTl hT32
    ⟨hc, hseg _ rfl hc⟩) hwo

/-! ## The idle pool at the start -/

omit [Host] in
/-- A load of bytes all zero. -/
theorem loadInt_zeros {m : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, m.get? (a + BitVec.ofNat 64 i) = some 0) :
    Mem.loadInt m a n = some (Int.ofBytes ((List.range n).map fun _ ↦ 0)) :=
  X86.Sym.loadInt_of_get? m a n (fun _ ↦ 0) h

/-- A pool word whose bytes are zero. -/
theorem wordIs_zero {m : DataMem} {off : Int64} {n : Nat} (hn : n = 1 ∨ n = 4 ∨ n = 8)
    (h : ∀ i < n, m.get? (poolA off + BitVec.ofNat 64 i) = some 0) : wordIs m off n 0 := by
  unfold wordIs
  rw [loadInt_zeros h]
  rcases hn with rfl | rfl | rfl <;> decide

/-- **The idle pool at the start of a run**: the main thread alone and running with `IN_TASK` clear, `POOL`'s idle
bytes (`panic`, the lock, `sleeping`, `running`, `started`) and `published` zero, `counter` readable, `NUM_THREADS` a
count of at most `2^32`. `hpub` is the end statement's missing fact (`published` is not among `poolIdleOff`). -/
theorem idleP_start {e : Env} {σ : CState} {t : Thread} (ht : σ.threads e.i0 = some t) (hrun : t.status = .run)
    (hit : σ.mem.get? (inTaskOf t.fs) = some 0) (hnone : ∀ j, j ≠ e.i0 → σ.threads j = none)
    (hidle : ∀ i, poolIdleOff i → σ.mem.get? (poolAddr + BitVec.ofNat 64 i) = some 0)
    (hpub : ∀ i < 4, σ.mem.get? (poolAddr + BitVec.ofNat 64 (0x34 + i)) = some 0)
    (hctr : ∃ v, v < 2 ^ 64 ∧ wordIs σ.mem 32 8 v) {T : Nat} (hT : T ≤ 2 ^ 32)
    (hnum : Mem.loadInt σ.mem numThreadsAddr 8 = some (T : Int)) (qw : Nat → Nat) :
    IdleP e σ [] [] 0 qw := by
  have hpa : ∀ (o : Nat) i, o < 2 ^ 63 → poolA (Int64.ofNat o) + BitVec.ofNat 64 i =
      poolAddr + BitVec.ofNat 64 (o + i) := fun o i ho ↦ by
    unfold poolA poolAddr
    rw [Int64.toBitVec_add, show poolL = poolLabel from rfl]
    have : (Int64.ofNat o).toBitVec = BitVec.ofNat 64 o := rfl
    rw [this, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hz : ∀ (o : Nat) n, o < 2 ^ 63 → (∀ i < n, poolIdleOff (o + i)) →
      ∀ i < n, σ.mem.get? (poolA (Int64.ofNat o) + BitVec.ofNat 64 i) = some 0 := fun o n ho hi i hlt ↦ by
    rw [hpa o i ho]
    exact hidle _ (hi i hlt)
  refine
    { len := rfl
      nodup := List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
      lock := wordIs_zero (off := Int64.ofNat 48) (.inr (.inl rfl))
        (hz 48 4 (by decide) fun i hi ↦ .inl (by omega))
      pubW := wordIs_zero (off := Int64.ofNat 52) (.inr (.inl rfl)) fun i hi ↦ by
        rw [hpa 52 i (by decide)]; exact hpub i hi
      sleeping := wordIs_zero (off := Int64.ofNat 56) (.inr (.inl rfl))
        (hz 56 4 (by decide) fun i hi ↦ .inr (by omega))
      running := wordIs_zero (off := Int64.ofNat 60) (.inr (.inl rfl))
        (hz 60 4 (by decide) fun i hi ↦ .inr (by omega))
      panic := wordIs_zero (off := Int64.ofNat 40) (.inr (.inr rfl))
        (hz 40 8 (by decide) fun i hi ↦ .inl (by omega))
      counter := hctr
      num := ⟨T, false, hT, hnum, wordIs_zero (off := Int64.ofNat 64) (.inl rfl)
        (hz 64 1 (by decide) fun i hi ↦ .inr (by omega)), fun h ↦ (by cases h), fun _ ↦ ⟨rfl, rfl⟩⟩
      main := ⟨t, ht, hrun, hit, fun _ h ↦ by cases h⟩
      wks := fun k d w hk ↦ by simp at hk
      none := fun j hj _ ↦ hnone j hj
      wstk := fun _ h ↦ by cases h
      wmap := fun _ h ↦ by cases h }

/-! ## Workers and the dispatcher's window -/

/-- **A worker's bytes miss the dispatcher's stack window**: an entry worker's are the pool's (`DispatchPre.apart`),
a new worker's were not data memory at the entry (the window was). -/
theorem wk_win {c : Ctx} (hc : CtxOk c) {σ0 : CState} {t0 : Thread} (hm0 : c.m0 = dstate σ0 t0)
    (hpre : DispatchPre (poolM c.toEnv) c.F c.D σ0 c.i0 t0) {wk0 : List Wk} {pub0 : Nat} {qw0 : Nat → Nat}
    (hI0 : IdleP c.toEnv σ0 c.ws0 wk0 pub0 qw0) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (h : RelP c x ps a f) {d : WkD} (hd : d ∈ a.ws) {p : BitVec 64} (hp : wRegion c.toEnv d p) :
    ¬ InRange (stackWin c.D c.m0) (c.D + 8) p := by
  intro hw
  rcases h.newW d hd with h0 | hn
  · have hap := hpre.apart
    rw [← hm0] at hap
    exact hap p (.inr (.inr hw)) (usesFn_of_idle hI0 h0 hp)
  · have := mapped_inR hc.dstk.2.2 hw
    rw [hn p hp] at this
    cases this

end

end X86.Conc.Rel
