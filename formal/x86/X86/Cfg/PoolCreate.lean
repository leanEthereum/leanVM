module

public import X86.Cfg.PoolLocalCall

/-!
# `pthread_create` is local where the caller's view is the machine's (`LocalCall3`)

A `pthread_create` call (`poolOracleR`'s `.create`) by thread `i` reads its id slot, its stack window with the return
address and `errno` (`createFp`), and makes data memory of a fresh stack and TLS block. On a state that differs from `σ`
only at other threads' bytes, their mappedness kept (`Unseen3`), a fresh byte is fresh in `σ` too, so each outcome there
is an outcome on `σ` moved alike (`create_move`): the call is local at every state with its footprint the caller's and
data memory (`localCall3_create`), and through `Oracle.join` (`localCall3_join`). The lift uses this form at a state
with no task in progress (`athreadStepR`'s second arm), where the two-phase state is the real one.
-/

namespace X86.Conc

open Std

@[expose] public section

/-- What a `pthread_create` call reads or writes in memory: the id slot, its stack window and return address,
`errno`. -/
def createFp (errno : BitVec 64 → BitVec 64 → Prop) (stack : Nat) (t : Thread) (p : BitVec 64) : Prop :=
  InRange (reg t.cpu .rdi) 8 p ∨ InRange (rspOf t.cpu - BitVec.ofNat 64 stack) (stack + 8) p ∨ errno t.fs p

theorem inRange_ofNat' {A : BitVec 64} {n j : Nat} (hj : j < n) (hn : n ≤ 2 ^ 64) :
    InRange A n (A + BitVec.ofNat 64 j) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hj

theorem bytesAt_agree {m m' : DataMem} {a : BitVec 64} {bs : List UInt8} (hb : BytesAt m a bs)
    (hn : bs.length ≤ 2 ^ 64) (h : ∀ p, InRange a bs.length p → m'[p]? = m[p]?) : BytesAt m' a bs := fun k hk ↦ by
  rw [ExtHashMap.get?_eq_getElem?, h _ (inRange_ofNat' hk hn), ← ExtHashMap.get?_eq_getElem?]
  exact hb k hk

theorem normThreads_norm {ts : Nat → Option Thread} {j : Nat} {t t' : Thread} (h : t.norm = t'.norm)
    (h1 : ts j = some t) : normThreads ts j = some t'.norm := by
  simp [normThreads, h1, h]

/-- The caller after Abort, on states whose caller agrees up to carried memory. -/
theorem norm_aborted {t t' : Thread} (h : t.norm = t'.norm) :
    ({ t with status := .aborted } : Thread).norm = ({ t' with status := .aborted } : Thread).norm := by
  have e := Thread.eq_of_norm h
  generalize t.cpu.dmem = d at e
  subst e
  rfl

section
variable {stk : Nat} {img : List UInt8} {errno : BitVec 64 → BitVec 64 → Prop} {stack : Nat}
  {ext : Int64 → Option PoolFn} {a : Int64}

/-- **A `pthread_create` outcome on an unseen state is one on `σ`**, moved alike. -/
theorem create_move (ha : ext a = some .create) {σ σ2 σ2' : CState} {g : Ghost} {i : Nat} {t : Thread}
    (ht : σ.threads i = some t) (hu : Unseen3 g i σ σ2) (hown : ∀ p, createFp errno stack t p → g.own p = .thread i)
    (hc : (poolOracleR stk img errno stack ext).call a i σ2 σ2') :
    ∃ σ', (poolOracleR stk img errno stack ext).call a i σ σ' ∧ SameMove3 σ σ' σ2 σ2' := by
  obtain ⟨⟨f, t0, hf, ht0, heff⟩, t1, ht1, hmap, herr⟩ := hc
  rw [ha] at hf
  obtain rfl := Option.some.inj hf
  obtain ⟨t2, ht2, hn⟩ := normThreads_some_of (t := t) (hu.2.1.trans (by simp [normThreads, ht]))
  have e2 : t2 = t.withDmem t2.cpu.dmem := Thread.eq_of_norm hn
  have e0 : t0 = t2 := Option.some.inj (ht0.symm.trans ht2)
  have e1 : t1 = t2 := Option.some.inj (ht1.symm.trans ht2)
  rw [e0] at heff
  rw [e1] at hmap herr
  generalize t2.cpu.dmem = d0 at e2
  subst e2
  have hag : ∀ p, createFp errno stack t p → σ.mem[p]? = σ2.mem[p]? := fun p hp ↦ by
    rcases hu.2.2.2 p with e | ⟨⟨j, hj, hjo⟩, -⟩
    · exact e.symm
    · rw [hown p hp] at hjo
      exact absurd (Owner.thread.inj hjo).symm hj
  have hnone : ∀ p, σ2.mem[p]? = none → σ.mem[p]? = none := fun p h ↦ by
    rcases hu.2.2.2 p with e | ⟨-, hm⟩
    · rw [← e]; exact h
    · exact ExtHashMap.getElem?_eq_none fun hp ↦ by
        have := hm.mpr hp
        rw [ExtHashMap.mem_iff_isSome_getElem?, h] at this; cases this
  have hrt : retOf (tdata t σ.mem) = retOf (tdata t σ2.mem) := by
    show Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt σ.mem (rspOf t.cpu) 8).getD 0)) =
      Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt σ2.mem (rspOf t.cpu) 8).getD 0))
    rw [loadInt_agree (le_refl 8) fun p hp ↦ hag p (.inr (.inl (inRange_ret' _ stack hp)))]
  have hmapσ : Mapped σ.mem (rspOf t.cpu - BitVec.ofNat 64 stack) (stack + 8) :=
    mapped_agree' hmap fun p hp ↦ hag p (.inr (.inl hp))
  have herrσ : ∀ p, errno t.fs p → (σ.mem.get? p).isSome := fun p hp ↦ by
    rw [ExtHashMap.get?_eq_getElem?, hag p (.inr (.inr hp)), ← ExtHashMap.get?_eq_getElem?]
    exact herr p hp
  obtain ⟨hid, heff⟩ := heff
  have hidσ : Mapped σ.mem (reg t.cpu .rdi) 8 := mapped_agree (le_refl 8) hid fun p hp ↦ hag p (.inl hp)
  rcases heff with ⟨hl, k, t', u, hki, hk2, hT, hr, hax, hnew, hfp, hout⟩ | rfl
  · have hkσ : σ.threads k = none := by
      rcases hu.2.2.1 k hki with e | ⟨-, u2, hu2, -⟩
      · simpa [normThreads, hk2] using e.symm
      · rw [hk2] at hu2; cases hu2
    let E : BitVec 64 → Prop := fun p ↦ poolFp (rScratch errno stack) .create t p ∨ newBytes stk img u p
    have hE : ∀ p, E p → σ2.mem[p]? = σ.mem[p]? := by
      rintro p (hp | hp)
      · rcases hp with hp | hp
        · exact (hag p (.inr (rScratch_sub hp))).symm
        · exact (hag p (.inl hp)).symm
      · have h2 : σ2.mem[p]? = none := by
          rcases hp with hp | hp
          · exact (hnew.stack p hp).1
          · exact hnew.tlsFresh p hp
        rw [h2, hnone p h2]
    let M := liftView σ.mem E (restrictTo σ2'.mem E)
    have hME : ∀ p, E p → M[p]? = σ2'.mem[p]? := fun p hp ↦ by
      rw [liftView_get_of hp, getElem?_restrictTo_of hp]
    have hMn : ∀ p, ¬ E p → M[p]? = σ.mem[p]? := fun p hp ↦
      liftView_get_not hp (getElem?_restrictTo_of_not hp)
    have h2n : ∀ p, ¬ E p → σ2'.mem[p]? = σ2.mem[p]? := fun p hp ↦ hout p (fun h ↦ hp (.inl h)) fun h ↦ hp (.inr h)
    refine ⟨⟨M, setThread (setThread σ.threads i t') k u, σ.live⟩, ⟨⟨.create, t, ha, ht, hidσ, .inl ⟨rfl, k, t', u,
      hki, hkσ, rfl, retThread_tr hrt hr, hax, ?_, fun p hp ↦ ?_, fun p h1 h2 ↦ hMn p fun h ↦ h.elim h1 h2⟩⟩,
      t, ht, hmapσ, herrσ⟩, ?_, fun j ↦ ⟨fun he ↦ ?_, fun hne ↦ ?_⟩, fun p ↦ ⟨fun he ↦ ?_, fun hne ↦ ?_⟩⟩
    · exact { hnew with
        stack := fun p hp ↦ ⟨hnone p (hnew.stack p hp).1, by
          show (M[p]?).isSome
          rw [hME p (.inr (.inl hp))]; exact (hnew.stack p hp).2⟩
        tlsFresh := fun p hp ↦ hnone p (hnew.tlsFresh p hp)
        tls := bytesAt_agree hnew.tls (by have := hnew.tlsNw; have := u.fs.isLt; omega) fun p hp ↦
          hME p (.inr (.inr hp)) }
    · show (M[p]?).isSome ↔ (σ.mem[p]?).isSome
      rw [hME p (.inl hp), ← hE p (.inl hp)]
      exact hfp p hp
    · show σ2'.live = σ.live
      rw [hl]; exact hu.1
    · rw [hT]
      show normThreads (setThread (setThread σ2.threads i t') k u) j =
        normThreads (setThread (setThread σ.threads i t') k u) j
      exact normThreads_setThread fun hjk ↦ normThreads_setThread fun _ ↦ he
    · have hji : j ≠ i := fun h ↦ hne (by rw [h]; exact hu.2.1)
      have hjk : j ≠ k := fun h ↦ hne (by rw [h]; simp [normThreads, hk2, hkσ])
      rw [hT]
      exact ⟨by rw [setThread_ne hjk, setThread_ne hji], by
        show setThread (setThread σ.threads i t') k u j = σ.threads j
        rw [setThread_ne hjk, setThread_ne hji]⟩
    · show σ2'.mem[p]? = M[p]?
      by_cases hp : E p
      · rw [hME p hp]
      · rw [hMn p hp, h2n p hp, he]
    · have hp : ¬ E p := fun h ↦ hne (hE p h)
      exact ⟨h2n p hp, hMn p hp⟩
  · refine ⟨abortAt σ i t, ⟨⟨.create, t, ha, ht, hidσ, .inr rfl⟩, t, ht, hmapσ, herrσ⟩, hu.1, fun j ↦ ⟨fun he ↦ ?_,
      fun hne ↦ ?_⟩, fun p ↦ ⟨fun he ↦ he, fun _ ↦ ⟨rfl, rfl⟩⟩⟩
    · show normThreads (setThread σ2.threads i _) j = normThreads (setThread σ.threads i _) j
      unfold normThreads setThread
      by_cases hj : j = i
      · simp only [hj, ↓reduceIte, Option.map_some, Option.some.injEq]
        exact norm_aborted (by simp [Thread.norm, Thread.withDmem])
      · simp only [hj, ↓reduceIte]
        exact he
    · have hji : j ≠ i := fun h ↦ hne (by rw [h]; exact hu.2.1)
      exact ⟨setThread_ne hji, setThread_ne hji⟩

/-- **`pthread_create` is local** at a state whose call footprint is the caller's and data memory. -/
theorem localCall3_create (ha : ext a = some .create) {σ : CState} {g : Ghost} {i : Nat} {t : Thread}
    (ht : σ.threads i = some t) (hown : ∀ p, createFp errno stack t p → g.own p = .thread i)
    (hmap : ∀ p, createFp errno stack t p → (σ.mem.get? p).isSome) :
    LocalCall3 (poolOracleR stk img errno stack ext) a σ g i := by
  intro σ2 hu
  refine ⟨?_, fun σ2' hc ↦ create_move ha ht hu hown hc⟩
  obtain ⟨t2, ht2, hn⟩ := normThreads_some_of (t := t) (hu.2.1.trans (by simp [normThreads, ht]))
  have e2 : t2 = t.withDmem t2.cpu.dmem := Thread.eq_of_norm hn
  rw [e2] at ht2
  have hag : ∀ p, createFp errno stack t p → (σ2.mem.get? p).isSome := fun p hp ↦ by
    rcases hu.2.2.2 p with e | ⟨⟨j, hj, hjo⟩, -⟩
    · rw [ExtHashMap.get?_eq_getElem?, e, ← ExtHashMap.get?_eq_getElem?]; exact hmap p hp
    · rw [hown p hp] at hjo
      exact absurd (Owner.thread.inj hjo).symm hj
  have hm8 : ∀ A, (∀ p, InRange A 8 p → createFp errno stack t p) → Mapped σ2.mem A 8 := fun A hA k hk ↦
    hag _ (hA _ (inRange_ofNat hk (le_refl 8)))
  exact ⟨abortAt σ2 i (t.withDmem t2.cpu.dmem), ⟨.create, _, ha, ht2, hm8 _ fun p hp ↦ .inl hp, .inr rfl⟩,
    _, ht2, fun k hk ↦ hag _ (.inr (.inl (inRange_of_lt hk))), fun p hp ↦ hag p (.inr (.inr hp))⟩


open Classical in
/-- The ghost after `pthread_create` made thread `k` at `u`: its stack and TLS block are `k`'s, the caller is clean. -/
noncomputable def newG (stk : Nat) (img : List UInt8) (g : Ghost) (i k : Nat) (u : Thread) : Ghost :=
  ⟨fun p ↦ if newBytes stk img u p then .thread k else g.own p, fun j ↦ if j = i then false else g.dirty j⟩

/-- **`pthread_create`'s outcomes on the disciplined machine**: the caller writes only its bytes and bytes that were
not data memory; Abort, or a new thread `k` whose bytes the ghost gives it (`ownFrame`), when unmapped bytes are
`free`. -/
theorem create_ext (ha : ext a = some .create) {σ σ' : CState} {g : Ghost} {i : Nat} {t : Thread}
    (ht : σ.threads i = some t) (hown : ∀ p, createFp errno stack t p → g.own p = .thread i)
    (hunm : ∀ p, σ.mem[p]? = none → g.own p = .free) (hc : (poolOracleR stk img errno stack ext).call a i σ σ') :
    (∀ p, σ'.mem[p]? ≠ σ.mem[p]? → g.own p = .thread i ∨ σ.mem[p]? = none) ∧
    (σ' = abortAt σ i t ∨ ∃ k t' u, k ≠ i ∧ σ.threads k = none ∧
      σ'.threads = setThread (setThread σ.threads i t') k u ∧ RetThread σ t t' .run ∧ reg t'.cpu .rax = 0 ∧
      NewThread stk img σ σ' t u ∧ σ'.live = σ.live ∧ ownFrame σ g (newG stk img g i k u) i) := by
  obtain ⟨⟨f, t0, hf, ht0, heff⟩, -⟩ := hc
  rw [ha] at hf
  obtain rfl := Option.some.inj hf
  obtain rfl := Option.some.inj (ht0.symm.trans ht)
  obtain ⟨-, ⟨hl, k, t', u, hki, hk, hT, hr, hax, hnew, -, hout⟩ | rfl⟩ := heff
  · refine ⟨fun p hne ↦ ?_, .inr ⟨k, t', u, hki, hk, hT, hr, hax, hnew, hl, fun p hne ↦ ?_, by simp [newG],
      fun j hj ↦ by simp [newG, hj]⟩⟩
    · by_cases hp : poolFp (rScratch errno stack) .create t0 p
      · refine .inl (hown p ?_)
        rcases hp with hp | hp
        · exact .inr (rScratch_sub hp)
        · exact .inl hp
      · by_cases hn : newBytes stk img u p
        · right
          rcases hn with hn | hn
          · exact (hnew.stack p hn).1
          · exact hnew.tlsFresh p hn
        · exact absurd (hout p hp hn) hne
    · have hn : newBytes stk img u p := Classical.byContradiction fun hn ↦ hne (by simp [newG, hn])
      have hσ : σ.mem[p]? = none := by
        rcases hn with hn | hn
        · exact (hnew.stack p hn).1
        · exact hnew.tlsFresh p hn
      refine ⟨.inr ⟨hunm p hσ, hσ⟩, .inr (.inr ⟨k, by simp [newG, hn], hk⟩)⟩
  · exact ⟨fun p hne ↦ absurd rfl hne, .inl rfl⟩

end

/-- **A call local for the first of two joined oracles** is local for the join. -/
theorem localCall3_join {O1 O2 : Oracle} {a : Int64} {σ : CState} {g : Ghost} {i : Nat} (h1 : O1.isExt a)
    (h : LocalCall3 O1 a σ g i) : LocalCall3 (O1.join O2) a σ g i := by
  have e : ∀ σa σb, (O1.join O2).call a i σa σb ↔ O1.call a i σa σb := fun _ _ ↦
    ⟨fun hc ↦ hc.1 h1, fun hc ↦ ⟨fun _ ↦ hc, fun hn ↦ absurd h1 hn⟩⟩
  intro σ2 hu
  obtain ⟨hex, hb⟩ := h σ2 hu
  refine ⟨hex.imp fun _ hc ↦ (e _ _).2 hc, fun σ2' hc ↦ ?_⟩
  obtain ⟨σ', hc', hm⟩ := hb σ2' ((e _ _).1 hc)
  exact ⟨σ', (e _ _).2 hc', hm⟩

end

end X86.Conc
