module

public import X86.Pilot.T0LiftMain
public import X86.Cfg.EndOracleFacts
public import X86.Cfg.ConcLiftRErrno
public import X86.Cfg.PoolEndA

/-!
# Thread 0's allocator call: the pool's side (gap G4)

Facts for lifting an allocator call of thread 0 between dispatches:

* `prot_mapped`: the pool's bytes and `NUM_THREADS` are data memory in an idle pool, so an allocation (fresh bytes) and
  `free` (thread 0's bytes) leave them alone.
* `idleP_move`: the idle pool survives a move of thread 0 that keeps its run state and `%fs` base, the other threads,
  and the bytes the idle pool reads (`POOL`, `NUM_THREADS`, thread 0's `IN_TASK`, the workers' bytes).
* `ownFrame_entry`: the owners between dispatches of the state after the call (`entryGhost`) are an external call's
  ghost update from those before, the call unmapping only thread 0's bytes.
* `newIn_cases`: a byte of a block a call makes live was not data memory, or is in the block it frees or moves.
* `libc_pre`: what `Alloc.Libc`'s preconditions give at the call.
-/

namespace X86.Pilot.T0AllocKit

open Std X86 X86.End X86.Conc X86.Conc.Rel X86.Conc.Pool X86.Conc.SitesW X86.Pilot.PoolEnd X86.Pilot.T0Rel

@[expose] public section

section
variable [Host]

/-- **The pool's bytes and `NUM_THREADS` are data memory** in an idle pool. -/
theorem prot_mapped {e : Env} {fs : BitVec 64} {σ : CState} {ws : List WkD} {wk : List Wk} {pub : Nat}
    {qw : Nat → Nat} (hI : IdleP e σ ws wk pub qw) (hM : MTInv e fs σ) (hf : WDepthFun e) {p : BitVec 64}
    (hp : usesFn e σ p ∨ InRange numThreadsAddr 8 p) : (σ.mem.get? p).isSome := by
  rcases hp with (hb | ⟨t, ht, hit | her⟩ | ⟨j, t, o, hj, ht, hdo, hw⟩) | hn
  · exact hM.poolMapped p hb
  · obtain ⟨u, hu, -, hin, -⟩ := hI.main
    rw [hu] at ht
    cases ht
    rw [hit, hin]
    rfl
  · exact hM.errMapped p (hM.fsEq t ht ▸ her)
  · obtain ⟨d, hd, hw'⟩ := hI.wk_of_uses hf hj ht hdo hw
    exact hI.wmap d hd p hw'
  · obtain ⟨T, st, -, hl, -⟩ := hI.num
    exact isSome_of_loadIntR hl hn

/-- **The idle pool after a move of thread 0** keeping its run state and `%fs` base, the other threads, and the
bytes the idle pool reads. -/
theorem idleP_move {e : Env} {σ σ' : CState} {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat}
    (h : IdleP e σ ws wk pub qw) (h0 : e.i0 = 0) (hth : ∀ j, j ≠ 0 → σ'.threads j = σ.threads j) {t t' : Thread}
    (ht : σ.threads 0 = some t) (ht' : σ'.threads 0 = some t') (hst : t'.status = t.status) (hfs : t'.fs = t.fs)
    (hm : ∀ p, poolB p ∨ p = inTaskOf t.fs ∨ (∃ d ∈ ws, wRegion e d p) ∨ InRange numThreadsAddr 8 p →
      σ'.mem.get? p = σ.mem.get? p) :
    IdleP e σ' ws wk pub qw := by
  have hmI : ∀ p, poolB p ∨ p = inTaskOf t.fs ∨ (∃ d ∈ ws, wRegion e d p) ∨ InRange numThreadsAddr 8 p →
      σ'.mem[p]? = σ.mem[p]? := fun p hp ↦ by
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]; exact hm p hp
  have hpw : ∀ (off : Int64) (n : Nat), off.toBitVec.toNat + n ≤ 65 → ∀ q, InRange (poolA off) n q →
      σ'.mem[q]? = σ.mem[q]? := fun off n ho q hq ↦ hmI q (.inl (poolB_of hq ho))
  have htid : ∀ d ∈ ws, d.tid ≠ 0 := fun d hd he ↦ by
    have := h.nodup
    rw [List.nodup_cons] at this
    exact this.1 (h0 ▸ he ▸ List.mem_map.mpr ⟨d, hd, rfl⟩)
  obtain ⟨T, st, hT, hl, hw, h1, h2⟩ := h.num
  obtain ⟨v, hv, hcw⟩ := h.counter
  refine
    { len := h.len, nodup := h.nodup, wstk := h.wstk, wapart := h.wapart
      lock := wordIs_congr (by decide) (hpw 48 4 (by decide)) h.lock
      pubW := wordIs_congr (by decide) (hpw 52 4 (by decide)) h.pubW
      sleeping := wordIs_congr (by decide) (hpw 56 4 (by decide)) h.sleeping
      running := wordIs_congr (by decide) (hpw 60 4 (by decide)) h.running
      panic := wordIs_congr (by decide) (hpw 40 8 (by decide)) h.panic
      counter := ⟨v, hv, wordIs_congr (by decide) (hpw 32 8 (by decide)) hcw⟩
      num := ⟨T, st, hT, by rw [loadInt_agree (by decide) fun q hq ↦ hmI q (.inr (.inr (.inr hq)))]; exact hl,
        wordIs_congr (by decide) (hpw 64 1 (by decide)) hw, h1, h2⟩
      wmap := fun d hd p hp ↦ by rw [hm p (.inr (.inr (.inl ⟨d, hd, hp⟩)))]; exact h.wmap d hd p hp
      main := ?_, wks := ?_, none := ?_ }
  · obtain ⟨u, hu, hrun, hit, hws⟩ := h.main
    rw [h0, ht] at hu
    cases hu
    refine ⟨t', by rw [h0]; exact ht', hst.trans hrun, ?_, fun d hd ↦ by rw [hfs]; exact hws d hd⟩
    rw [hfs, hm _ (.inr (.inl rfl))]
    exact hit
  · intro k d w hd hw
    obtain ⟨hc1, hc2, hc3, u, hu, hus, c, hc, r, hrs, hr⟩ := h.wks k d w hd hw
    have hdm : d ∈ ws := List.mem_of_getElem? hd
    refine ⟨hc1, hc2, hc3, u, by rw [hth _ (htid d hdm)]; exact hu, hus, c, hc, r, ?_, hr⟩
    rw [hrs, restrict_congr fun p hp ↦ hmI p (.inr (.inr (.inl ⟨d, hdm, hp⟩)))]
  · intro j hj hd
    rw [hth j (by rw [← h0]; exact hj)]
    exact h.none j hj hd

/-- Two owner maps between dispatches with the same workers agree on bytes data memory in both. -/
theorem entryOwn_same {e : Env} {σ σ' : CState} {g g' : Ghost} {ws : List WkD} (h : EntryOwn e σ g ws)
    (h' : EntryOwn e σ' g' ws) {p : BitVec 64} (hs : (σ.mem.get? p).isSome) (hs' : (σ'.mem.get? p).isSome) :
    g'.own p = g.own p := by
  obtain ⟨a1, a2, a3, a4⟩ := h.1 p hs
  obtain ⟨b1, b2, b3, b4⟩ := h'.1 p hs'
  by_cases hb : poolB p
  · rw [a1 hb, b1 hb]
  by_cases hn : InRange numThreadsAddr 8 p
  · rw [a2 hn, b2 hn]
  by_cases hw : ∃ d ∈ ws, wRegion e d p
  · obtain ⟨d, hd, hw⟩ := hw
    rw [a3 d hd hw, b3 d hd hw]
  · have hw' : ∀ d ∈ ws, ¬ wRegion e d p := fun d hd h ↦ hw ⟨d, hd, h⟩
    rw [a4 hb hn hw', b4 hb hn hw']

/-- **The owners between dispatches after a call of thread 0** are an external call's ghost update from those
before, the call unmapping only thread 0's bytes. -/
theorem ownFrame_entry {e : Env} {σ σ' : CState} {g : Ghost} {ws : List WkD} {wk : List Wk} {pub : Nat}
    {qw : Nat → Nat} (h0 : e.i0 = 0) (hI : IdleP e σ ws wk pub qw) (hO : EntryOwn e σ g ws)
    (hI' : IdleP e σ' ws wk pub qw) (hPN : ∀ p, poolB p → ¬ InRange numThreadsAddr 8 p)
    (hfree : ∀ p, (σ.mem.get? p).isSome → σ'.mem.get? p = none → g.own p = .thread 0) :
    ownFrame σ g (entryGhost e σ' ws) 0 := by
  have hO' := entryOwn_ghost hI' hPN
  refine ⟨fun p hne ↦ ?_, rfl, fun j _ ↦ (hO.2.2 j).symm⟩
  have hgs : ∀ {m : DataMem}, (m[p]?) = m.get? p := fun {_} ↦ ExtHashMap.get?_eq_getElem?.symm
  cases h1 : σ.mem.get? p with
  | none =>
    have hf : g.own p = .free := hO.2.1 p h1
    refine ⟨.inr ⟨hf, by rw [hgs]; exact h1⟩, ?_⟩
    cases h2 : σ'.mem.get? p with
    | none => exact .inr (.inl (hO'.2.1 p h2))
    | some v =>
      have hs' : (σ'.mem.get? p).isSome := by rw [h2]; rfl
      obtain ⟨b1, b2, b3, b4⟩ := hO'.1 p hs'
      by_cases hb : poolB p
      · exact .inl (.inr (.inl (b1 hb)))
      by_cases hn : InRange numThreadsAddr 8 p
      · exact .inl (.inr (.inr (b2 hn)))
      have hw : ∀ d ∈ ws, ¬ wRegion e d p := fun d hd hw ↦ by
        have := hI.wmap d hd p hw
        rw [h1] at this
        cases this
      exact .inl (.inl (by rw [b4 hb hn hw, h0]))
  | some v =>
    have hs : (σ.mem.get? p).isSome := by rw [h1]; rfl
    cases h2 : σ'.mem.get? p with
    | none => exact ⟨.inl (.inl (hfree p hs h2)), .inr (.inl (hO'.2.1 p h2))⟩
    | some v' => exact absurd (entryOwn_same hO hO' hs (by rw [h2]; rfl)) hne

end

/-! ## The allocator's new blocks -/

/-- **A byte of a block a call makes live** was not data memory, or lies in the block the call frees or moves. -/
theorem newIn_cases {f : AllocFn} {σ σ' : CState} {m m' : MachineData} (he : AllocEffect f σ σ' m m')
    {p : BitVec 64} (hn : X86.Conc.NewIn σ σ' p) : σ.mem[p]? = none ∨ freedFp σ.live f m p := by
  obtain ⟨q, n, hq, hne, hin⟩ := hn
  have fresh : ∀ a k, FreshBlock σ σ' a k → q = a → σ.mem[p]? = none := fun a k hF hqa ↦ by
    subst hqa
    rw [hF.2.2.2.2] at hq
    cases hq
    exact (hF.2.1 p hin).1
  cases f with
  | malloc =>
    rcases he with ⟨-, hl⟩ | ⟨hF, -, hk⟩
    · rw [hl] at hq; exact absurd hq hne
    · by_cases hqa : q = reg m' .rax
      · exact .inl (fresh _ _ hF hqa)
      · rw [hk q hqa] at hq; exact absurd hq hne
  | calloc =>
    rcases he with ⟨-, hl⟩ | ⟨-, hF, -, -, hk⟩
    · rw [hl] at hq; exact absurd hq hne
    · by_cases hqa : q = reg m' .rax
      · exact .inl (fresh _ _ hF hqa)
      · rw [hk q hqa] at hq; exact absurd hq hne
  | posixMemalign =>
    rcases he with ⟨-, hl⟩ | ⟨a, -, hF, -, hk, -⟩
    · rw [hl] at hq; exact absurd hq hne
    · by_cases hqa : q = a
      · exact .inl (fresh _ _ hF hqa)
      · rw [hk q hqa] at hq; exact absurd hq hne
  | realloc =>
    rcases he with ⟨-, hl⟩ | ⟨hM, hk⟩
    · rw [hl] at hq; exact absurd hq hne
    obtain ⟨-, -, -, hcase⟩ := hM
    by_cases hqa : q = reg m' .rax
    · subst hqa
      rcases hcase with ⟨hap, -, hl', hx⟩ | ⟨-, hF, -⟩
      · rw [hap, hl'] at hq
        cases hq
        rw [hap] at hin
        by_cases hk0 : InRange (reg m .rdi) (sizeAt σ.live (reg m .rdi)) p
        · refine .inr ?_
          unfold sizeAt at hk0
          cases hl0 : σ.live (reg m .rdi) with
          | none =>
            rw [hl0] at hk0
            exact absurd hk0 (Nat.not_lt_zero _)
          | some k0 =>
            rw [hl0] at hk0
            exact ⟨k0, hl0, hk0⟩
        · exact .inl (hx p hin hk0).1
      · exact .inl (fresh _ _ hF rfl)
    · by_cases hqr : q = reg m .rdi
      · rcases hcase with ⟨hap, -⟩ | ⟨-, -, hnone⟩
        · exact absurd (hqr.trans hap.symm) hqa
        · rw [hqr, hnone] at hq; cases hq
      · rw [hk q hqa hqr] at hq; exact absurd hq hne
  | free =>
    rcases he with ⟨-, hl⟩ | ⟨n0, -, -, hl⟩
    · rw [hl] at hq; exact absurd hq hne
    · rw [hl] at hq
      by_cases hqr : q = reg m .rdi
      · simp only [hqr, ↓reduceIte] at hq; cases hq
      · simp only [hqr, ↓reduceIte] at hq; exact absurd hq hne

/-! ## `Alloc.Libc`'s preconditions -/

section
variable [XHost0] [AllocModel]

/-- **What `Alloc.Libc`'s precondition gives** at an allocator label: the call's stack, `posix_memalign`'s word, and
for `free` and `realloc` null or a live block. -/
theorem libc_pre (hlibc : Alloc.Libc) {a : Int64} {f : AllocFn} (ha : binAllocExt a = some f) {c : Contract}
    (hc : XHost0.ext a = some c) {m : MachineData} (hp : c.pre m) :
    Alloc.Base m ∧ (f = .posixMemalign → Mapped m.dmem (reg m .rdi) 8 ∧ NoWrap (reg m .rdi) 8 ∧
      Apart (reg m .rdi) 8 AllocModel.base AllocModel.size) ∧
      ((f = .free ∨ f = .realloc) → reg m .rdi = 0 ∨ ∃ n, Alloc.Owned m (reg m .rdi) n) := by
  have hl := binAllocExt_label ha
  cases f with
  | malloc =>
    rw [hl, hlibc.mallocC] at hc
    cases hc
    exact ⟨hp, nofun, fun h ↦ by rcases h with h | h <;> cases h⟩
  | calloc =>
    rw [hl, hlibc.callocC] at hc
    cases hc
    exact ⟨hp, nofun, fun h ↦ by rcases h with h | h <;> cases h⟩
  | posixMemalign =>
    rw [hl, hlibc.posixMemalignC] at hc
    cases hc
    exact ⟨hp.call, fun _ ↦ ⟨hp.pMap, hp.pNw, hp.pG⟩, fun h ↦ by rcases h with h | h <;> cases h⟩
  | realloc =>
    rw [hl, hlibc.reallocC] at hc
    cases hc
    exact ⟨hp.1, nofun, fun _ ↦ hp.2.2⟩
  | free =>
    rw [hl, hlibc.freeC] at hc
    cases hc
    exact ⟨hp.1, nofun, fun _ ↦ hp.2⟩

end

end

end X86.Pilot.T0AllocKit
