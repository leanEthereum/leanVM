module

public import X86.Cfg.ConcLiftOx
public import X86.Cfg.ConcLiftStart
public import X86.Cfg.TsoKrakenSim

/-!
# The pool's oracle meets `OracleExtendI` (`oracleExtendI_poolOracleR`)

`pthread_create` is the `idle` function. A futex or attr call on the larger state reads only bytes the call on the
smaller one found mapped (the futex word, the attr, the stack window, the return address and `errno`, which
`poolOracleR` asks mapped), so they are not added bytes and hold the same values: its outcomes are the same up to the
added bytes, which it does not write (`back_mem`). A `pthread_create` call is one with no added bytes: the two states
differ only in the threads' memory field and in other running threads, which the call neither reads nor changes.
-/

namespace X86.Conc

open Std

@[expose] public section

theorem normT_some {o : Option Thread} {t : Thread} (h : normT o = normT (some t)) :
    ∃ d, o = some { t with cpu := { t.cpu with dmem := d } } := by
  cases o with
  | none => cases h
  | some tr =>
    refine ⟨tr.cpu.dmem, ?_⟩
    obtain ⟨hc, hpc, hst, -, hsp⟩ := normT_eq h tr.cpu.dmem
    have hc' : tr.cpu = { t.cpu with dmem := tr.cpu.dmem } := hc
    obtain ⟨c, pc, st, sp⟩ := tr
    obtain rfl : pc = t.pc := hpc
    obtain rfl : st = t.status := hst
    obtain rfl : sp = t.spur := hsp
    exact congrArg (fun c' ↦ some (⟨c', t.pc, t.status, t.spur⟩ : Thread)) hc'

theorem isSome_of_mapped {d : DataMem} {a p : BitVec 64} {n : Nat} (h : Mapped d a n) (hp : InRange a n p) :
    (d.get? p).isSome := by
  have hq : a + BitVec.ofNat 64 (p - a).toNat = p := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [← hq]; exact h _ hp

theorem normT_wake {ts ts' : Nat → Option Thread} {j : Nat} (a : BitVec 64) (h : normT (ts j) = normT (ts' j)) :
    normT (wakeThreads a ts j) = normT (wakeThreads a ts' j) := by
  unfold wakeThreads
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
      exact congrArg (fun v : Thread ↦ some { v with status := wakeStatus a v.status }) (Option.some.inj h)

theorem retOf_tdata {t : Thread} {m m' : DataMem} (hm : Mapped m (rspOf t.cpu) 8)
    (h : ∀ p, (m.get? p).isSome → m'.get? p = m.get? p) : retOf (tdata t m') = retOf (tdata t m) := by
  show Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt m' (rspOf t.cpu) 8).getD 0)) =
    Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt m (rspOf t.cpu) 8).getD 0))
  rw [loadInt_congr' fun k hk ↦ h _ (hm k hk)]

theorem retThread_tr {σ σ' : CState} {t t' : Thread} {st : Status}
    (h : retOf (tdata t σ'.mem) = retOf (tdata t σ.mem)) (hr : RetThread σ t t' st) : RetThread σ' t t' st :=
  ⟨hr.1.trans h.symm, hr.2⟩

theorem futexWord_tr {m m' : DataMem} {a : BitVec 64} {v : Int} (hv : futexWord m a = some v)
    (h : ∀ p, (m.get? p).isSome → m'.get? p = m.get? p) : futexWord m' a = some v := by
  unfold futexWord at hv ⊢
  rw [loadInt_congr' fun k hk ↦ h _ (isSome_of_loadInt hv k hk)]; exact hv

theorem mapped_tr {m m' : DataMem} {a : BitVec 64} {n : Nat} (hm : Mapped m a n)
    (h : ∀ p, (m.get? p).isSome → m'.get? p = m.get? p) : Mapped m' a n :=
  fun k hk ↦ by rw [h _ (hm k hk)]; exact hm k hk

theorem rScratch_mapped {errno : BitVec 64 → BitVec 64 → Prop} {stack : Nat} {d : DataMem} {t : Thread}
    (hw : Mapped d (rspOf t.cpu - BitVec.ofNat 64 stack) (stack + 8)) (he : ∀ p, errno t.fs p → (d.get? p).isSome) :
    ∀ p, rScratch errno stack t p → (d.get? p).isSome
  | p, .inl h => isSome_of_mapped hw (InRange.mono h (by omega))
  | p, .inr h => he p h

/-- **A call on the larger state seen on the smaller one**: its memory with the added bytes removed. -/
theorem back_mem {fp X : BitVec 64 → Prop} {σ σr σr' : CState} {T : Nat → Option Thread}
    (hl : σr.live = σ.live) (hXn : ∀ p, X p → σ.mem.get? p = none)
    (hnX : ∀ p, ¬ X p → σr.mem.get? p = σ.mem.get? p) (hfp : ∀ p, fp p → (σ.mem.get? p).isSome)
    (hw : WritesIn fp σr σr') :
    WritesIn fp σ ⟨restrictTo σr'.mem (fun p ↦ ¬ X p), T, σr'.live⟩ ∧
      (∀ p, X p → σr'.mem.get? p = σr.mem.get? p ∧ (restrictTo σr'.mem (fun p ↦ ¬ X p)).get? p = none) ∧
      ∀ p, ¬ X p → σr'.mem.get? p = (restrictTo σr'.mem (fun p ↦ ¬ X p)).get? p := by
  have hnf : ∀ p, X p → ¬ fp p := fun p hx hp ↦ by have := hfp p hp; rw [hXn p hx] at this; cases this
  refine ⟨⟨hw.1.trans hl, fun p hp ↦ ?_, fun p hp ↦ ?_⟩, fun p hx ↦ ⟨hw.2.1 p (hnf p hx),
    getElem?_restrictTo_of_not fun h ↦ h hx⟩, fun p hx ↦ (getElem?_restrictTo_of hx).symm⟩
  · show (restrictTo σr'.mem (fun p ↦ ¬ X p))[p]? = σ.mem.get? p
    by_cases hx : X p
    · rw [getElem?_restrictTo_of_not fun h ↦ h hx, hXn p hx]
    · rw [getElem?_restrictTo_of hx, hw.2.1 p hp]; exact hnX p hx
  · have hx : ¬ X p := fun hx ↦ hnf p hx hp
    show ((restrictTo σr'.mem (fun p ↦ ¬ X p))[p]?).isSome ↔ (σ.mem.get? p).isSome
    rw [getElem?_restrictTo_of hx, hw.2.2 p hp]
    show (σr.mem.get? p).isSome ↔ _
    rw [hnX p hx]

/-- **The pool's oracle does not see bytes it is not given**, `pthread_create` called with none added. -/
theorem oracleExtendI_poolOracleR (stk : Nat) (img : List UInt8) (errno : BitVec 64 → BitVec 64 → Prop) (stack : Nat)
    (ext : Int64 → Option PoolFn) :
    OracleExtendI (poolOracleR stk img errno stack ext) (fun a ↦ ext a = some .create) := by
  intro a k σ σr X hl hk hj hXn hnX _ hid ⟨σ0, ⟨f, t, hf, ht, he⟩, t1, ht1, hwin, herr⟩
  rw [ht] at ht1; cases ht1
  rw [ht] at hk
  obtain ⟨d, htr⟩ := normT_some hk
  have hsame : ∀ p, (σ.mem.get? p).isSome → σr.mem.get? p = σ.mem.get? p := fun p hp ↦
    hnX p fun hx ↦ by rw [hXn p hx] at hp; cases hp
  have hretr := retOf_tdata (t := t) (mapped_ret_of_win hwin) hsame
  have hsc := rScratch_mapped hwin herr
  have hR : ∃ t, σr.threads k = some t ∧ Mapped σr.mem (rspOf t.cpu - BitVec.ofNat 64 stack) (stack + 8) ∧
      ∀ p, errno t.fs p → (σr.mem.get? p).isSome :=
    ⟨_, htr, mapped_tr hwin hsame, fun p hp ↦ by rw [hsame p (herr p hp)]; exact herr p hp⟩
  cases f with
  | create =>
    have hX0 : ∀ p, ¬ X p := hid hf
    have hm : σr.mem = σ.mem := mem_ext fun p ↦ hnX p (hX0 p)
    have hn1 : ∀ j, j ≠ k → σ.threads j = none → σr.threads j = none := fun j hjk h0 ↦ by
      rcases hj j hjk with h | ⟨⟨u0, hu0, _⟩, _⟩
      · rw [h0] at h
        cases h1 : σr.threads j with
        | none => rfl
        | some _ => rw [h1] at h; cases h
      · rw [h0] at hu0; cases hu0
    have hn2 : ∀ j, j ≠ k → σr.threads j = none → σ.threads j = none := fun j hjk h0 ↦ by
      rcases hj j hjk with h | ⟨_, ⟨u0, hu0, _⟩⟩
      · rw [h0] at h
        cases h1 : σ.threads j with
        | none => rfl
        | some _ => rw [h1] at h; cases h
      · rw [h0] at hu0; cases hu0
    obtain ⟨mr, thr, lr⟩ := σr
    obtain rfl : mr = σ.mem := hm
    obtain rfl : lr = σ.live := hl
    obtain ⟨hmp, hcr⟩ := he
    refine ⟨?_, ?_⟩
    · rcases hcr with ⟨hlv, kk, t', u, hkk, hnone, hth, hrt, hrax, hnew, hfp, hfr⟩ | rfl
      · exact ⟨⟨σ0.mem, setThread (setThread thr k t') kk u, σ0.live⟩, ⟨.create, _, hf, htr, hmp, .inl ⟨hlv, kk,
          t', u, hkk, hn1 kk hkk hnone, rfl, hrt, hrax, ⟨hnew.pc, hnew.arg, hnew.run, hnew.df, hnew.align,
          hnew.stackNw, hnew.tlsNw, hnew.apart, hnew.stack, hnew.tlsFresh, hnew.tls⟩, hfp, hfr⟩⟩, hR⟩
      · exact ⟨abortAt ⟨σ.mem, thr, σ.live⟩ k _, ⟨.create, _, hf, htr, hmp, .inr rfl⟩, hR⟩
    rintro σr' ⟨⟨f', tr', hf', htr', he'⟩, -⟩
    rw [hf] at hf'; cases hf'
    rw [htr] at htr'; cases htr'
    obtain ⟨hmp', hcr'⟩ := he'
    rcases hcr' with ⟨hlv', kk, t', u, hkk, hnone', hth', hrt', hrax', hnew', hfp', hfr'⟩ | rfl
    · refine ⟨⟨σr'.mem, setThread (setThread σ.threads k t') kk u, σr'.live⟩, ⟨⟨.create, t, hf, ht, hmp', .inl ⟨hlv',
        kk, t', u, hkk, hn2 kk hkk hnone', rfl, hrt', hrax', ⟨hnew'.pc, hnew'.arg, hnew'.run, hnew'.df, hnew'.align,
        hnew'.stackNw, hnew'.tlsNw, hnew'.apart, hnew'.stack, hnew'.tlsFresh, hnew'.tls⟩, hfp', hfr'⟩⟩, t, ht, hwin,
        herr⟩, rfl, ?_, fun j hjk hn ↦ ?_, fun p hx ↦ absurd hx (hX0 p), fun _ _ ↦ rfl⟩
      · rw [hth']
        show normT (setThread (setThread thr k t') kk u k) = normT (setThread (setThread σ.threads k t') kk u k)
        rw [setThread_ne (Ne.symm hkk), setThread_ne (Ne.symm hkk)]
        simp [setThread]
      · rw [hth']
        show normT (setThread (setThread thr k t') kk u j) = normT (setThread (setThread σ.threads k t') kk u j)
        by_cases hjkk : j = kk
        · subst hjkk; simp [setThread]
        · rw [setThread_ne hjkk, setThread_ne hjkk, setThread_ne hjk, setThread_ne hjk]; exact hn
    · refine ⟨abortAt σ k t, ⟨⟨.create, t, hf, ht, hmp', .inr rfl⟩, t, ht, hwin, herr⟩, rfl, ?_,
        fun j hjk hn ↦ ?_, fun p hx ↦ absurd hx (hX0 p), fun _ _ ↦ rfl⟩
      · simp [abortAt, setThread, normT]
      · dsimp only [abortAt]
        rw [setThread_ne hjk, setThread_ne hjk]; exact hn
  | syscall =>
    obtain ⟨h0, -, hbr⟩ := he
    refine ⟨?_, ?_⟩
    · rcases hbr with ⟨h1, h2, v, hv, -⟩ | ⟨h1, h2, -⟩
      · obtain ⟨σr', hc⟩ := futexWait_total (stk := stk) (img := img) (scratch := rScratch errno stack) hf htr h0 h1 h2
          (futexWord_tr hv hsame)
        exact ⟨σr', hc, hR⟩
      · obtain ⟨σr', hc⟩ := futexWake_total (stk := stk) (img := img) (scratch := rScratch errno stack) hf htr h0 h1 h2
        exact ⟨σr', hc, hR⟩
    rintro σr' ⟨⟨f', tr', hf', htr', he'⟩, -⟩
    rw [hf] at hf'; cases hf'
    rw [htr] at htr'; cases htr'
    obtain ⟨-, hw', hbr'⟩ := he'
    rcases hbr' with ⟨h1, h2, v', hv', t', hth', hc1, hc2⟩ | ⟨h1, h2, t', hth', hrt⟩
    · obtain ⟨v, hv⟩ : ∃ v, futexWord σ.mem (reg t.cpu .rsi) = some v := by
        rcases hbr with ⟨_, _, v, hv, -⟩ | ⟨h1', -, -⟩
        · exact ⟨v, hv⟩
        · exact absurd (h1.symm.trans h1') (by decide)
      obtain rfl : v = v' := Option.some.inj ((futexWord_tr hv hsame).symm.trans hv')
      obtain ⟨hW, hX1, hX2⟩ := back_mem (T := setThread σ.threads k t') hl hXn hnX hsc hw'
      refine ⟨_, ⟨⟨.syscall, t, hf, ht, h0, hW, .inl ⟨h1, h2, v, hv, t', rfl,
        fun he ↦ (hc1 he).imp (fun h ↦ ⟨retThread_tr hretr.symm h.1, h.2⟩)
          fun h ↦ ⟨h.1, retThread_tr hretr.symm h.2.1, h.2.2⟩,
        fun he ↦ ⟨retThread_tr hretr.symm (hc2 he).1, (hc2 he).2⟩⟩⟩, t, ht, hwin, herr⟩,
        rfl, ?_, fun j hjk hn ↦ ?_, hX1, hX2⟩
      · rw [hth']; simp [setThread]
      · rw [hth']
        show normT (setThread σr.threads k t' j) = normT (setThread σ.threads k t' j)
        rw [setThread_ne hjk, setThread_ne hjk]; exact hn
    · obtain ⟨hW, hX1, hX2⟩ := back_mem (T := setThread (wakeThreads (reg t.cpu .rsi) σ.threads) k t') hl hXn hnX
        hsc hw'
      refine ⟨_, ⟨⟨.syscall, t, hf, ht, h0, hW, .inr ⟨h1, h2, t', rfl, retThread_tr hretr.symm hrt⟩⟩, t, ht, hwin,
        herr⟩, rfl, ?_, fun j hjk hn ↦ ?_, hX1, hX2⟩
      · rw [hth']; simp [setThread]
      · rw [hth']
        show normT (setThread (wakeThreads (reg t.cpu .rsi) σr.threads) k t' j) =
          normT (setThread (wakeThreads (reg t.cpu .rsi) σ.threads) k t' j)
        rw [setThread_ne hjk, setThread_ne hjk]; exact normT_wake _ hn
  | attrInit =>
    obtain ⟨hm, -, -⟩ := he
    have hfp : ∀ p, poolFp (rScratch errno stack) .attrInit t p → (σ.mem.get? p).isSome := fun p hp ↦ by
      rcases hp with h | h
      · exact hsc p h
      · exact isSome_of_mapped hm h
    refine ⟨?_, ?_⟩
    · obtain ⟨σr', hc⟩ := attr_total (stk := stk) (img := img) (scratch := rScratch errno stack) hf (by simp) htr
        (mapped_tr hm hsame) (fun h ↦ by cases h)
      exact ⟨σr', hc, hR⟩
    rintro σr' ⟨⟨f', tr', hf', htr', he'⟩, -⟩
    rw [hf] at hf'; cases hf'
    rw [htr] at htr'; cases htr'
    obtain ⟨-, hw', t', hth', hrt, hrax⟩ := he'
    obtain ⟨hW, hX1, hX2⟩ := back_mem (T := setThread σ.threads k t') hl hXn hnX hfp hw'
    refine ⟨_, ⟨⟨.attrInit, t, hf, ht, hm, hW, t', rfl, retThread_tr hretr.symm hrt, hrax⟩, t, ht, hwin, herr⟩,
      rfl, ?_, fun j hjk hn ↦ ?_, hX1, hX2⟩
    · rw [hth']; simp [setThread]
    · rw [hth']
      show normT (setThread σr.threads k t' j) = normT (setThread σ.threads k t' j)
      rw [setThread_ne hjk, setThread_ne hjk]; exact hn
  | attrDestroy =>
    obtain ⟨hm, -, -⟩ := he
    have hfp : ∀ p, poolFp (rScratch errno stack) .attrDestroy t p → (σ.mem.get? p).isSome := fun p hp ↦ by
      rcases hp with h | h
      · exact hsc p h
      · exact isSome_of_mapped hm h
    refine ⟨?_, ?_⟩
    · obtain ⟨σr', hc⟩ := attr_total (stk := stk) (img := img) (scratch := rScratch errno stack) hf (by simp) htr
        (mapped_tr hm hsame) (fun h ↦ by cases h)
      exact ⟨σr', hc, hR⟩
    rintro σr' ⟨⟨f', tr', hf', htr', he'⟩, -⟩
    rw [hf] at hf'; cases hf'
    rw [htr] at htr'; cases htr'
    obtain ⟨-, hw', t', hth', hrt, hrax⟩ := he'
    obtain ⟨hW, hX1, hX2⟩ := back_mem (T := setThread σ.threads k t') hl hXn hnX hfp hw'
    refine ⟨_, ⟨⟨.attrDestroy, t, hf, ht, hm, hW, t', rfl, retThread_tr hretr.symm hrt, hrax⟩, t, ht, hwin, herr⟩,
      rfl, ?_, fun j hjk hn ↦ ?_, hX1, hX2⟩
    · rw [hth']; simp [setThread]
    · rw [hth']
      show normT (setThread σr.threads k t' j) = normT (setThread σ.threads k t' j)
      rw [setThread_ne hjk, setThread_ne hjk]; exact hn
  | attrSetStack =>
    obtain ⟨hs, hm, -, -⟩ := he
    have hfp : ∀ p, poolFp (rScratch errno stack) .attrSetStack t p → (σ.mem.get? p).isSome := fun p hp ↦ by
      rcases hp with h | h
      · exact hsc p h
      · exact isSome_of_mapped hm h
    refine ⟨?_, ?_⟩
    · obtain ⟨σr', hc⟩ := attr_total (stk := stk) (img := img) (scratch := rScratch errno stack) hf (by simp) htr
        (mapped_tr hm hsame) (fun _ ↦ hs)
      exact ⟨σr', hc, hR⟩
    rintro σr' ⟨⟨f', tr', hf', htr', he'⟩, -⟩
    rw [hf] at hf'; cases hf'
    rw [htr] at htr'; cases htr'
    obtain ⟨-, -, hw', t', hth', hrt, hrax⟩ := he'
    obtain ⟨hW, hX1, hX2⟩ := back_mem (T := setThread σ.threads k t') hl hXn hnX hfp hw'
    refine ⟨_, ⟨⟨.attrSetStack, t, hf, ht, hs, hm, hW, t', rfl, retThread_tr hretr.symm hrt, hrax⟩, t, ht, hwin,
      herr⟩, rfl, ?_, fun j hjk hn ↦ ?_, hX1, hX2⟩
    · rw [hth']; simp [setThread]
    · rw [hth']
      show normT (setThread σr.threads k t' j) = normT (setThread σ.threads k t' j)
      rw [setThread_ne hjk, setThread_ne hjk]; exact hn

end

end X86.Conc
