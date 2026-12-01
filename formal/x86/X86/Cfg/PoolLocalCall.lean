module

public import X86.Cfg.ConcLiftR
public import X86.Cfg.ConcLiftOxPool
public import X86.Cfg.TsoRed3Kit
public import X86.Cfg.PoolDexec

/-!
# The pool's futex and attr calls are local (`LocalCallR`), a pool step's frame (`PoolStepA`)

A futex call (`syscall`, `poolOracleR`'s `.syscall`) by thread `i` reads only its word, its stack window with the return
address and its `errno` bytes (`futexFp`), the caller's registers and the other threads' run states (a wake), and writes
only its stack window, its `errno` bytes and the threads. Two states that agree there and on the caller, whose other
threads are equal up to their carried memory or both running (`FutexAgree`), have corresponding outcomes, moved alike
(`futex_move`). From `UnseenR` (the two-phase machine's locality over tasks' allocations) when the word is no other
thread's and mapped and the stack window and `errno` are the caller's: `localCallR_futex`; likewise the attr calls
(`attr_move`, `localCallR_attr`); through `Oracle.join`: `localCallR_join`. A pool step's frame: `poolStepA_regs`,
`poolStepA_store`.
-/

namespace X86.Conc

open Std

@[expose] public section

/-- What a futex call reads or writes in memory: its word, its stack window and return address, `errno`. -/
def futexFp (errno : BitVec 64 → BitVec 64 → Prop) (stack : Nat) (t : Thread) (p : BitVec 64) : Prop :=
  InRange (reg t.cpu .rsi) 4 p ∨ InRange (rspOf t.cpu - BitVec.ofNat 64 stack) (stack + 8) p ∨ errno t.fs p

/-- **Two states a futex call by thread `i` (at `t` in `σ`) cannot tell apart.** -/
structure FutexAgree (errno : BitVec 64 → BitVec 64 → Prop) (stack : Nat) (i : Nat) (t : Thread) (σ σ2 : CState) :
    Prop where
  thr : normThreads σ2.threads i = normThreads σ.threads i
  oth : ∀ j, j ≠ i → normThreads σ2.threads j = normThreads σ.threads j ∨
    ((∃ u, σ.threads j = some u ∧ u.status = .run) ∧ ∃ u, σ2.threads j = some u ∧ u.status = .run)
  mem : ∀ p, futexFp errno stack t p → σ2.mem[p]? = σ.mem[p]?

theorem sameMoveA_symm {σ σ' σ2 σ2' : CState} (h : SameMoveA σ σ' σ2 σ2') : SameMoveA σ2 σ2' σ σ' := by
  obtain ⟨hl, ht, hm⟩ := h
  refine ⟨fun q ↦ ⟨fun e ↦ ((hl q).1 e.symm).symm, fun e ↦ ?_⟩, fun j ↦ ⟨fun e ↦ ((ht j).1 e.symm).symm,
    fun e ↦ ?_⟩, fun p ↦ ⟨fun e ↦ ((hm p).1 e.symm).symm, fun e ↦ ?_⟩⟩
  · exact ((hl q).2 fun e' ↦ e e'.symm).symm
  · exact ((ht j).2 fun e' ↦ e e'.symm).symm
  · exact ((hm p).2 fun e' ↦ e e'.symm).symm

theorem normThreads_wake {ts ts' : Nat → Option Thread} {j : Nat} (a : BitVec 64)
    (h : normThreads ts j = normThreads ts' j) :
    normThreads (wakeThreads a ts) j = normThreads (wakeThreads a ts') j := by
  unfold normThreads wakeThreads at *
  cases h1 : ts j with
  | none =>
    cases h2 : ts' j with
    | none => rfl
    | some _ => rw [h1, h2] at h; cases h
  | some u =>
    cases h2 : ts' j with
    | none => rw [h1, h2] at h; cases h
    | some u' =>
      rw [h1, h2] at h
      simp only [Option.map_some, Option.some.injEq]
      rw [Thread.eq_of_norm (Option.some.inj h)]
      rfl

theorem normThreads_setThread {ts ts' : Nat → Option Thread} {i j : Nat} {t : Thread}
    (h : j ≠ i → normThreads ts j = normThreads ts' j) :
    normThreads (setThread ts i t) j = normThreads (setThread ts' i t) j := by
  unfold normThreads setThread
  by_cases hj : j = i
  · simp only [hj, ↓reduceIte]
  · simp only [hj, ↓reduceIte]
    exact h hj

theorem normThreads_some_of {ts : Nat → Option Thread} {i : Nat} {t : Thread}
    (h : normThreads ts i = some t.norm) : ∃ t2, ts i = some t2 ∧ t2.norm = t.norm := by
  cases h2 : ts i with
  | none => simp [normThreads, h2] at h
  | some t2 => simp only [normThreads, h2, Option.map_some, Option.some.injEq] at h; exact ⟨t2, rfl, h⟩

/-- The same loaded bytes, from agreeing memories. -/
theorem loadInt_agree {m m' : DataMem} {a : BitVec 64} {n : Nat} (hn : n ≤ 8)
    (h : ∀ p, InRange a n p → m'[p]? = m[p]?) : Mem.loadInt m' a n = Mem.loadInt m a n :=
  loadInt_congr' fun k hk ↦ by
    rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]
    exact h _ (inRange_ofNat hk hn)

theorem mapped_agree' {m m' : DataMem} {a : BitVec 64} {n : Nat} (hm : Mapped m a n)
    (h : ∀ p, InRange a n p → m'[p]? = m[p]?) : Mapped m' a n := fun k hk ↦ by
  rw [ExtHashMap.get?_eq_getElem?, h _ (inRange_of_lt hk), ← ExtHashMap.get?_eq_getElem?]
  exact hm k hk

/-- A byte of the scratch `poolOracleR` gives lies in the caller's stack window with its return address, or in its
`errno`. -/
theorem rScratch_sub {errno : BitVec 64 → BitVec 64 → Prop} {stack : Nat} {t : Thread} {p : BitVec 64}
    (h : rScratch errno stack t p) :
    InRange (rspOf t.cpu - BitVec.ofNat 64 stack) (stack + 8) p ∨ errno t.fs p :=
  h.imp_left fun h ↦ InRange.mono h (by omega)

theorem mapped_agree {m m' : DataMem} {a : BitVec 64} {n : Nat} (hn : n ≤ 8) (hm : Mapped m a n)
    (h : ∀ p, InRange a n p → m'[p]? = m[p]?) : Mapped m' a n := fun k hk ↦ by
  rw [ExtHashMap.get?_eq_getElem?, h _ (inRange_ofNat hk hn), ← ExtHashMap.get?_eq_getElem?]
  exact hm k hk

/-- **A futex call on an agreeing state**: an outcome there, moved alike. -/
theorem futex_move {stk : Nat} {img : List UInt8} {errno : BitVec 64 → BitVec 64 → Prop} {stack : Nat}
    {ext : Int64 → Option PoolFn} {a : Int64} (ha : ext a = some .syscall) {σ σ2 σ' : CState} {i : Nat}
    {t : Thread} (ht : σ.threads i = some t) (hA : FutexAgree errno stack i t σ σ2)
    (hc : (poolOracleR stk img errno stack ext).call a i σ σ') :
    ∃ σ2', (poolOracleR stk img errno stack ext).call a i σ2 σ2' ∧ SameMoveA σ σ' σ2 σ2' := by
  obtain ⟨⟨f, t0, hf, ht0, heff⟩, t1, ht1, hmap, herr⟩ := hc
  rw [ha] at hf
  obtain rfl := Option.some.inj hf
  have e0 : t0 = t := Option.some.inj (ht0.symm.trans ht)
  have e1 : t1 = t := Option.some.inj (ht1.symm.trans ht)
  rw [e0] at heff
  rw [e1] at hmap herr
  obtain ⟨t2, ht2, hn⟩ := normThreads_some_of (t := t) (hA.thr.trans (by simp [normThreads, ht]))
  have e2 : t2 = t.withDmem t2.cpu.dmem := Thread.eq_of_norm hn
  rw [e2] at ht2
  obtain ⟨hdi, hw, hcase⟩ := heff
  let E := rScratch errno stack t
  have hE : ∀ p, E p → σ2.mem[p]? = σ.mem[p]? := fun p hp ↦ hA.mem p (.inr (rScratch_sub hp))
  have hwin : ∀ p, InRange (rspOf t.cpu - BitVec.ofNat 64 stack) (stack + 8) p → σ2.mem[p]? = σ.mem[p]? :=
    fun p hp ↦ hA.mem p (.inr (.inl hp))
  have hret : ∀ p, InRange (rspOf t.cpu) 8 p → σ2.mem[p]? = σ.mem[p]? := fun p hp ↦ hwin p (inRange_ret' _ stack hp)
  have hwd : ∀ p, InRange (reg t.cpu .rsi) 4 p → σ2.mem[p]? = σ.mem[p]? := fun p hp ↦ hA.mem p (.inl hp)
  have hrt : retOf (tdata t σ2.mem) = retOf (tdata t σ.mem) := by
    show Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt σ2.mem (rspOf t.cpu) 8).getD 0)) =
      Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt σ.mem (rspOf t.cpu) 8).getD 0))
    rw [loadInt_agree (le_refl 8) hret]
  let M2 := liftView σ2.mem E (restrictTo σ'.mem E)
  have hM2E : ∀ p, E p → M2[p]? = σ'.mem[p]? := fun p hp ↦ by
    rw [liftView_get_of hp, getElem?_restrictTo_of hp]
  have hM2n : ∀ p, ¬ E p → M2[p]? = σ2.mem[p]? := fun p hp ↦ liftView_get_not hp (getElem?_restrictTo_of_not hp)
  have hw2 : WritesIn E σ2 ⟨M2, σ2.threads, σ2.live⟩ := ⟨rfl, fun p hp ↦ hM2n p hp, fun p hp ↦ by
    show (M2[p]?).isSome ↔ _
    rw [hM2E p hp, hE p hp]
    exact hw.2.2 p hp⟩
  have hmem : ∀ p, (σ2.mem[p]? = σ.mem[p]? → M2[p]? = σ'.mem[p]?) ∧
      (σ2.mem[p]? ≠ σ.mem[p]? → M2[p]? = σ2.mem[p]? ∧ σ'.mem[p]? = σ.mem[p]?) := fun p ↦ by
    by_cases hp : E p
    · exact ⟨fun _ ↦ hM2E p hp, fun hne ↦ absurd (hE p hp) hne⟩
    · exact ⟨fun he ↦ by rw [hM2n p hp, he, hw.2.1 p hp], fun _ ↦ ⟨hM2n p hp, hw.2.1 p hp⟩⟩
  have hmap2 : Mapped σ2.mem (rspOf t.cpu - BitVec.ofNat 64 stack) (stack + 8) := mapped_agree' hmap hwin
  have herr2 : ∀ p, errno t.fs p → (σ2.mem.get? p).isSome := fun p hp ↦ by
    rw [ExtHashMap.get?_eq_getElem?, hE p (.inr hp), ← ExtHashMap.get?_eq_getElem?]
    exact herr p hp
  have hthr : ∀ (T T' : Nat → Option Thread) (t' : Thread), σ'.threads = setThread T i t' →
      (∀ j, j ≠ i → normThreads σ2.threads j = normThreads σ.threads j → normThreads T' j = normThreads T j) →
      (∀ j, j ≠ i → normThreads σ2.threads j ≠ normThreads σ.threads j → T' j = σ2.threads j ∧ T j = σ.threads j) →
      ∀ j, (normThreads σ2.threads j = normThreads σ.threads j →
        normThreads (setThread T' i t') j = normThreads σ'.threads j) ∧
      (normThreads σ2.threads j ≠ normThreads σ.threads j →
        setThread T' i t' j = σ2.threads j ∧ σ'.threads j = σ.threads j) := by
    intro T T' t' hT hta htb j
    rw [hT]
    by_cases hj : j = i
    · subst hj
      exact ⟨fun _ ↦ by simp [normThreads, setThread], fun hne ↦ absurd hA.thr hne⟩
    · refine ⟨fun he ↦ normThreads_setThread fun _ ↦ hta j hj he, fun hne ↦ ?_⟩
      rw [setThread_ne hj, setThread_ne hj]
      exact htb j hj hne
  have hlive : ∀ q, (σ2.live q = σ.live q → σ2.live q = σ'.live q) ∧
      (σ2.live q ≠ σ.live q → σ2.live q = σ2.live q ∧ σ'.live q = σ.live q) := fun q ↦
    ⟨fun e ↦ by rw [hw.1]; exact e, fun _ ↦ ⟨rfl, by rw [hw.1]⟩⟩
  rcases hcase with ⟨hrdx, hr8, v, hv, t', hT', hsame, hdiff⟩ | ⟨hrdx, hrcx, t', hT', hrt'⟩
  · refine ⟨⟨M2, setThread σ2.threads i t', σ2.live⟩, ⟨⟨.syscall, t.withDmem t2.cpu.dmem, ha, ht2, hdi, hw2,
      .inl ⟨hrdx, hr8, v, ?_, t', rfl, fun he ↦ ?_, fun hne ↦ ?_⟩⟩, t.withDmem t2.cpu.dmem, ht2, hmap2, herr2⟩,
      hlive, hthr σ.threads σ2.threads t' hT' (fun _ _ e ↦ e) (fun _ _ _ ↦ ⟨rfl, rfl⟩), hmem⟩
    · show Mem.loadInt σ2.mem (reg t.cpu .rsi) 4 = some v
      rw [loadInt_agree (by decide) hwd]
      exact hv
    · rcases hsame he with ⟨hr, hax⟩ | ⟨hsp, hr, hax⟩
      · exact .inl ⟨retThread_tr hrt hr, hax⟩
      · exact .inr ⟨hsp, retThread_tr hrt hr, hax⟩
    · obtain ⟨hr, hax⟩ := hdiff hne
      exact ⟨retThread_tr hrt hr, hax⟩
  · refine ⟨⟨M2, setThread (wakeThreads (reg t.cpu .rsi) σ2.threads) i t', σ2.live⟩,
      ⟨⟨.syscall, t.withDmem t2.cpu.dmem, ha, ht2, hdi, hw2, .inr ⟨hrdx, hrcx, t', rfl, retThread_tr hrt hrt'⟩⟩,
        t.withDmem t2.cpu.dmem, ht2, hmap2, herr2⟩,
      hlive, hthr _ _ t' hT' (fun _ _ e ↦ normThreads_wake _ e) (fun j hj hne ↦ ?_), hmem⟩
    rcases hA.oth j hj with e | ⟨⟨u, hu, hr⟩, ⟨u2, hu2, hr2⟩⟩
    · exact absurd e hne
    · exact ⟨(wakeThreads_run hu2 hr2).trans hu2.symm, (wakeThreads_run hu hr).trans hu.symm⟩

/-- **A futex call is local** over tasks' allocations (`LocalCallR`): its word no other thread's and mapped, its
stack window (with the return address) and `errno` the caller's, and an outcome. -/
theorem localCallR_futex {stk : Nat} {img : List UInt8} {errno : BitVec 64 → BitVec 64 → Prop} {stack : Nat}
    {ext : Int64 → Option PoolFn} {a : Int64} (ha : ext a = some .syscall) {σ : CState} {g : Ghost} {i : Nat}
    {t : Thread} (ht : σ.threads i = some t)
    (hown : ∀ p, (InRange (rspOf t.cpu - BitVec.ofNat 64 stack) (stack + 8) p ∨ errno t.fs p) →
      g.own p = .thread i)
    (hword : ∀ p, InRange (reg t.cpu .rsi) 4 p → (∀ j, j ≠ i → g.own p ≠ .thread j) ∧ (σ.mem.get? p).isSome)
    (hex : ∃ σ', (poolOracleR stk img errno stack ext).call a i σ σ') :
    LocalCallR (poolOracleR stk img errno stack ext) a σ g i := by
  intro σ2 hu
  have hA : FutexAgree errno stack i t σ σ2 := by
    refine ⟨hu.2.1, hu.2.2.1, fun p hp ↦ ?_⟩
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]
    rcases hu.2.2.2 p with e | ⟨j, hj, hjo⟩ | ⟨hn, hno⟩
    · exact e
    · rcases hp with hp | hp
      · exact absurd hjo ((hword p hp).1 j hj)
      · rw [hown p hp] at hjo
        exact absurd (Owner.thread.inj hjo).symm hj
    · rcases hp with hp | hp
      · have := (hword p hp).2
        rw [hn] at this
        cases this
      · exact absurd (hown p hp) hno
  obtain ⟨t2, ht2, hn⟩ := normThreads_some_of (t := t) (hA.thr.trans (by simp [normThreads, ht]))
  have e2 : t2 = t.withDmem t2.cpu.dmem := Thread.eq_of_norm hn
  have hA2 : FutexAgree errno stack i t2 σ2 σ := by
    refine ⟨hA.thr.symm, fun j hj ↦ ?_, fun p hp ↦ ?_⟩
    · rcases hA.oth j hj with e | ⟨h1, h2⟩
      · exact .inl e.symm
      · exact .inr ⟨h2, h1⟩
    · rw [e2] at hp
      exact (hA.mem p hp).symm
  obtain ⟨σ', hc⟩ := hex
  refine ⟨(futex_move ha ht hA hc).imp fun _ h ↦ h.1, fun σ2' hc2 ↦ ?_, fun σ' hc' ↦ futex_move ha ht hA hc'⟩
  obtain ⟨σ'', hc'', hm⟩ := futex_move ha ht2 hA2 hc2
  exact ⟨σ'', hc'', sameMoveA_symm hm⟩

/-- **A call local for the first of two joined oracles** is local for the join. -/
theorem localCallR_join {O1 O2 : Oracle} {a : Int64} {σ : CState} {g : Ghost} {i : Nat} (h1 : O1.isExt a)
    (h : LocalCallR O1 a σ g i) : LocalCallR (O1.join O2) a σ g i := by
  have e : ∀ σa σb, (O1.join O2).call a i σa σb ↔ O1.call a i σa σb := fun _ _ ↦
    ⟨fun hc ↦ hc.1 h1, fun hc ↦ ⟨fun _ ↦ hc, fun hn ↦ absurd h1 hn⟩⟩
  intro σ2 hu
  obtain ⟨hex, hb, hf⟩ := h σ2 hu
  refine ⟨hex.imp fun _ hc ↦ (e _ _).2 hc, fun σ2' hc ↦ ?_, fun σ' hc ↦ ?_⟩
  · obtain ⟨σ', hc', hm⟩ := hb σ2' ((e _ _).1 hc)
    exact ⟨σ', (e _ _).2 hc', hm⟩
  · obtain ⟨σ2', hc', hm⟩ := hf σ' ((e _ _).1 hc)
    exact ⟨σ2', (e _ _).2 hc', hm⟩

theorem binPoolExt_syscall [Labels] : binPoolExt (Labels.label "syscall") = some .syscall := by
  simp [binPoolExt]

/-! ## The attr calls -/

/-- What an attr call reads or writes in memory: the attr, its stack window and return address, `errno`. -/
def attrFp (errno : BitVec 64 → BitVec 64 → Prop) (stack : Nat) (t : Thread) (p : BitVec 64) : Prop :=
  InRange (reg t.cpu .rdi) attrSize p ∨ InRange (rspOf t.cpu - BitVec.ofNat 64 stack) (stack + 8) p ∨ errno t.fs p

/-- **A call writing only `E`, moved to a state agreeing on `E`**: the moved memory and the memory clause of
`SameMoveA`. -/
theorem writesIn_move {E : BitVec 64 → Prop} {σ σ' σ2 : CState} (T : Nat → Option Thread) (hw : WritesIn E σ σ')
    (hE : ∀ p, E p → σ2.mem[p]? = σ.mem[p]?) :
    WritesIn E σ2 ⟨liftView σ2.mem E (restrictTo σ'.mem E), T, σ2.live⟩ ∧
      ∀ p : BitVec 64, (σ2.mem[p]? = σ.mem[p]? → (liftView σ2.mem E (restrictTo σ'.mem E))[p]? = σ'.mem[p]?) ∧
        (σ2.mem[p]? ≠ σ.mem[p]? → (liftView σ2.mem E (restrictTo σ'.mem E))[p]? = σ2.mem[p]? ∧
          σ'.mem[p]? = σ.mem[p]?) := by
  have hM2E : ∀ p, E p → (liftView σ2.mem E (restrictTo σ'.mem E))[p]? = σ'.mem[p]? := fun p hp ↦ by
    rw [liftView_get_of hp, getElem?_restrictTo_of hp]
  have hM2n : ∀ p, ¬ E p → (liftView σ2.mem E (restrictTo σ'.mem E))[p]? = σ2.mem[p]? := fun p hp ↦
    liftView_get_not hp (getElem?_restrictTo_of_not hp)
  refine ⟨⟨rfl, fun p hp ↦ hM2n p hp, fun p hp ↦ ?_⟩, fun p ↦ ?_⟩
  · show ((liftView σ2.mem E (restrictTo σ'.mem E))[p]?).isSome ↔ _
    rw [hM2E p hp, hE p hp]
    exact hw.2.2 p hp
  · by_cases hp : E p
    · exact ⟨fun _ ↦ hM2E p hp, fun hne ↦ absurd (hE p hp) hne⟩
    · exact ⟨fun he ↦ by rw [hM2n p hp, he, hw.2.1 p hp], fun _ ↦ ⟨hM2n p hp, hw.2.1 p hp⟩⟩

/-- **The threads after a call that sets the caller**, moved to a state agreeing on the caller. -/
theorem threads_move {σ σ' σ2 : CState} {i : Nat} (hthr : normThreads σ2.threads i = normThreads σ.threads i)
    {T T' : Nat → Option Thread} {t' : Thread} (hT : σ'.threads = setThread T i t')
    (hta : ∀ j, j ≠ i → normThreads σ2.threads j = normThreads σ.threads j → normThreads T' j = normThreads T j)
    (htb : ∀ j, j ≠ i → normThreads σ2.threads j ≠ normThreads σ.threads j → T' j = σ2.threads j ∧
      T j = σ.threads j) :
    ∀ j, (normThreads σ2.threads j = normThreads σ.threads j →
        normThreads (setThread T' i t') j = normThreads σ'.threads j) ∧
      (normThreads σ2.threads j ≠ normThreads σ.threads j →
        setThread T' i t' j = σ2.threads j ∧ σ'.threads j = σ.threads j) := by
  intro j
  rw [hT]
  by_cases hj : j = i
  · subst hj
    exact ⟨fun _ ↦ by simp [normThreads, setThread], fun hne ↦ absurd hthr hne⟩
  · refine ⟨fun he ↦ normThreads_setThread fun _ ↦ hta j hj he, fun hne ↦ ?_⟩
    rw [setThread_ne hj, setThread_ne hj]
    exact htb j hj hne

/-- **An attr call on an agreeing state**: an outcome there, moved alike. -/
theorem attr_move {stk : Nat} {img : List UInt8} {errno : BitVec 64 → BitVec 64 → Prop} {stack : Nat}
    {ext : Int64 → Option PoolFn} {a : Int64} {f : PoolFn} (ha : ext a = some f)
    (hf : f = .attrInit ∨ f = .attrDestroy ∨ f = .attrSetStack) {σ σ2 σ' : CState} {i : Nat} {t : Thread}
    (ht : σ.threads i = some t) (hthr : normThreads σ2.threads i = normThreads σ.threads i)
    (hmem : ∀ p, attrFp errno stack t p → σ2.mem[p]? = σ.mem[p]?)
    (hc : (poolOracleR stk img errno stack ext).call a i σ σ') :
    ∃ σ2', (poolOracleR stk img errno stack ext).call a i σ2 σ2' ∧ SameMoveA σ σ' σ2 σ2' := by
  obtain ⟨⟨f0, t0, hf0, ht0, heff⟩, t1, ht1, hmap, herr⟩ := hc
  rw [ha] at hf0
  obtain rfl := Option.some.inj hf0
  have e0 : t0 = t := Option.some.inj (ht0.symm.trans ht)
  have e1 : t1 = t := Option.some.inj (ht1.symm.trans ht)
  rw [e0] at heff
  rw [e1] at hmap herr
  obtain ⟨t2, ht2, hn⟩ := normThreads_some_of (t := t) (hthr.trans (by simp [normThreads, ht]))
  have e2 : t2 = t.withDmem t2.cpu.dmem := Thread.eq_of_norm hn
  rw [e2] at ht2
  have hwin : ∀ p, InRange (rspOf t.cpu - BitVec.ofNat 64 stack) (stack + 8) p → σ2.mem[p]? = σ.mem[p]? :=
    fun p hp ↦ hmem p (.inr (.inl hp))
  have hret : ∀ p, InRange (rspOf t.cpu) 8 p → σ2.mem[p]? = σ.mem[p]? := fun p hp ↦ hwin p (inRange_ret' _ stack hp)
  have hrt : retOf (tdata t σ2.mem) = retOf (tdata t σ.mem) := by
    show Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt σ2.mem (rspOf t.cpu) 8).getD 0)) =
      Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt σ.mem (rspOf t.cpu) 8).getD 0))
    rw [loadInt_agree (le_refl 8) hret]
  have hmap2 : Mapped σ2.mem (rspOf t.cpu - BitVec.ofNat 64 stack) (stack + 8) := mapped_agree' hmap hwin
  have herr2 : ∀ p, errno t.fs p → (σ2.mem.get? p).isSome := fun p hp ↦ by
    rw [ExtHashMap.get?_eq_getElem?, hmem p (.inr (.inr hp)), ← ExtHashMap.get?_eq_getElem?]
    exact herr p hp
  have hattr : Mapped σ.mem (reg t.cpu .rdi) attrSize → Mapped σ2.mem (reg t.cpu .rdi) attrSize := fun hm k hk ↦ by
    have h56 : attrSize = 56 := rfl
    have hin : InRange (reg t.cpu .rdi) attrSize (reg t.cpu .rdi + BitVec.ofNat 64 k) := by
      unfold InRange
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hk
    rw [ExtHashMap.get?_eq_getElem?, hmem _ (.inl hin), ← ExtHashMap.get?_eq_getElem?]
    exact hm k hk
  have hE : ∀ p, poolFp (rScratch errno stack) f t p → σ2.mem[p]? = σ.mem[p]? := by
    intro p hp
    rcases hf with rfl | rfl | rfl <;> rcases hp with hp | hp
    all_goals first | exact hmem p (.inr (rScratch_sub hp)) | exact hmem p (.inl hp)
  have hlive : ∀ q, (σ2.live q = σ.live q → σ2.live q = σ'.live q) ∧
      (σ2.live q ≠ σ.live q → σ2.live q = σ2.live q ∧ σ'.live q = σ.live q) := by
    have hl : σ'.live = σ.live := by
      rcases hf with rfl | rfl | rfl
      · exact heff.2.1.1
      · exact heff.2.1.1
      · exact heff.2.2.1.1
    exact fun q ↦ ⟨fun e ↦ by rw [hl]; exact e, fun _ ↦ ⟨rfl, by rw [hl]⟩⟩
  rcases hf with rfl | rfl | rfl
  · obtain ⟨hm, hw, t', hT', hr, hax⟩ := heff
    obtain ⟨hw2, hmv⟩ := writesIn_move (σ2 := σ2) (setThread σ2.threads i t') hw hE
    exact ⟨_, ⟨⟨.attrInit, t.withDmem t2.cpu.dmem, ha, ht2, hattr hm, hw2, t', rfl, retThread_tr hrt hr, hax⟩,
      t.withDmem t2.cpu.dmem, ht2, hmap2, herr2⟩, hlive, threads_move hthr hT' (fun _ _ e ↦ e)
        (fun _ _ _ ↦ ⟨rfl, rfl⟩), hmv⟩
  · obtain ⟨hm, hw, t', hT', hr, hax⟩ := heff
    obtain ⟨hw2, hmv⟩ := writesIn_move (σ2 := σ2) (setThread σ2.threads i t') hw hE
    exact ⟨_, ⟨⟨.attrDestroy, t.withDmem t2.cpu.dmem, ha, ht2, hattr hm, hw2, t', rfl, retThread_tr hrt hr, hax⟩,
      t.withDmem t2.cpu.dmem, ht2, hmap2, herr2⟩, hlive, threads_move hthr hT' (fun _ _ e ↦ e)
        (fun _ _ _ ↦ ⟨rfl, rfl⟩), hmv⟩
  · obtain ⟨hst, hm, hw, t', hT', hr, hax⟩ := heff
    obtain ⟨hw2, hmv⟩ := writesIn_move (σ2 := σ2) (setThread σ2.threads i t') hw hE
    exact ⟨_, ⟨⟨.attrSetStack, t.withDmem t2.cpu.dmem, ha, ht2, hst, hattr hm, hw2, t', rfl, retThread_tr hrt hr,
      hax⟩, t.withDmem t2.cpu.dmem, ht2, hmap2, herr2⟩, hlive, threads_move hthr hT' (fun _ _ e ↦ e)
        (fun _ _ _ ↦ ⟨rfl, rfl⟩), hmv⟩

/-- **An attr call is local** over tasks' allocations (`LocalCallR`): the attr, its stack window and `errno` the
caller's, and an outcome. -/
theorem localCallR_attr {stk : Nat} {img : List UInt8} {errno : BitVec 64 → BitVec 64 → Prop} {stack : Nat}
    {ext : Int64 → Option PoolFn} {a : Int64} {f : PoolFn} (ha : ext a = some f)
    (hf : f = .attrInit ∨ f = .attrDestroy ∨ f = .attrSetStack) {σ : CState} {g : Ghost} {i : Nat} {t : Thread}
    (ht : σ.threads i = some t) (hown : ∀ p, attrFp errno stack t p → g.own p = .thread i)
    (hex : ∃ σ', (poolOracleR stk img errno stack ext).call a i σ σ') :
    LocalCallR (poolOracleR stk img errno stack ext) a σ g i := by
  intro σ2 hu
  have hmem : ∀ p, attrFp errno stack t p → σ2.mem[p]? = σ.mem[p]? := by
    intro p hp
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]
    rcases hu.2.2.2 p with e | ⟨j, hj, hjo⟩ | ⟨_, hno⟩
    · exact e
    · rw [hown p hp] at hjo
      exact absurd (Owner.thread.inj hjo).symm hj
    · exact absurd (hown p hp) hno
  obtain ⟨t2, ht2, hn⟩ := normThreads_some_of (t := t) (hu.2.1.trans (by simp [normThreads, ht]))
  have e2 : t2 = t.withDmem t2.cpu.dmem := Thread.eq_of_norm hn
  have hmem2 : ∀ p, attrFp errno stack t2 p → σ.mem[p]? = σ2.mem[p]? := fun p hp ↦ by
    rw [e2] at hp
    exact (hmem p hp).symm
  obtain ⟨σ', hc⟩ := hex
  refine ⟨(attr_move ha hf ht hu.2.1 hmem hc).imp fun _ h ↦ h.1, fun σ2' hc2 ↦ ?_,
    fun σ' hc' ↦ attr_move ha hf ht hu.2.1 hmem hc'⟩
  obtain ⟨σ'', hc'', hm⟩ := attr_move ha hf ht2 hu.2.1.symm hmem2 hc2
  exact ⟨σ'', hc'', sameMoveA_symm hm⟩

/-! ## A pool step's frame (`PoolStepA`) -/

/-- **A pool instruction that changes no memory**: its frame, the ghost moved only away from inputs and unmapped
bytes. -/
theorem poolStepA_regs {F : TaskFamily} {m0 : MachineData} {U : BitVec 64 → Prop} {σ : CState} {g g' : Ghost}
    {i : Nat} {t : Thread} {c : MachineData} {pc : Int64} {b : Nat → Bool} (hro : RoOwnB F m0 b g)
    (hg : ∀ p, g'.own p ≠ g.own p → ¬ F.ro m0 p ∧ (σ.mem.get? p).isSome) :
    PoolStepA F m0 U b (σ, g) (σ.after i t ⟨{ c with dmem := σ.mem }, pc⟩, g') := by
  refine ⟨fun _ _ ↦ rfl, fun j hj p hp hm ↦ ?_, rfl, fun p k hn ho ↦ ⟨hn, ?_⟩⟩
  · by_cases e : g'.own p = g.own p
    · rw [e]; exact hro j hj p hp hm
    · exact absurd hp (hg p e).1
  · by_cases e : g'.own p = g.own p
    · rw [← e]; exact ho
    · have := (hg p e).2
      have hn' : σ.mem.get? p = none := hn
      rw [hn'] at this
      cases this

/-- **A pool store to bytes of `U` that are no output**: its frame, the ghost moved only away from inputs and
unmapped bytes. -/
theorem poolStepA_store {F : TaskFamily} {m0 : MachineData} {U : BitVec 64 → Prop} {σ : CState} {g g' : Ghost}
    {i : Nat} {t : Thread} {c : MachineData} {pc : Int64} {A : BitVec 64} {n : Nat} {v : Int} (hn : n ≤ 8)
    (hU : ∀ p, InRange A n p → U p ∧ ¬ F.out 0 F.n m0 p) {b : Nat → Bool} (hro : RoOwnB F m0 b g)
    (hg : ∀ p, g'.own p ≠ g.own p → ¬ F.ro m0 p ∧ (σ.mem.get? p).isSome) :
    PoolStepA F m0 U b (σ, g) (σ.after i t ⟨{ c with dmem := Mem.storeInt σ.mem A n v }, pc⟩, g') := by
  have hs : ∀ p, ¬ InRange A n p → (Mem.storeInt σ.mem A n v).get? p = σ.mem.get? p := fun p hp ↦ by
    rw [Sym.get?_storeInt _ _ _ _ _ hn]
    simp only [show ¬ (p - A).toNat < n from hp, ↓reduceIte]
  refine ⟨fun p hp ↦ hs p fun h ↦ hp (hU p h), fun j hj p hp hm0 ↦ ?_, rfl, fun p k hnone ho ↦ ?_⟩
  · by_cases e : g'.own p = g.own p
    · rw [e]; exact hro j hj p hp hm0
    · exact absurd hp (hg p e).1
  · have hx : σ.mem.get? p = none := by
      by_cases hr : InRange A n p
      · have h2 : ((Mem.storeInt σ.mem A n v).get? p).isSome := by
          rw [Sym.get?_storeInt _ _ _ _ _ hn]
          simp only [show (p - A).toNat < n from hr, ↓reduceIte]
          rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hr)]
          rfl
        have h3 : (Mem.storeInt σ.mem A n v).get? p = none := hnone
        rw [h3] at h2
        cases h2
      · rw [← hs p hr]; exact hnone
    refine ⟨hx, ?_⟩
    by_cases e : g'.own p = g.own p
    · rw [← e]; exact ho
    · have := (hg p e).2
      rw [hx] at this
      cases this

end

end X86.Conc
