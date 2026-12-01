module

public import X86.Cfg.ConcLiftR

/-!
# The allocator keeping the domain: totality, locality, a machine call as a view call

* `allocOracleD_total`: a call has an outcome, a failed allocation (null, or a nonzero `posix_memalign` result) for
  every function but `free`, and `free` of a live block (its bytes leave data memory, nothing else does).
* `localCall3_allocOracleD`: `localCall3_allocOracle` for `allocOracleD`; that a call unmaps only its freed block
  moves with the outcome (`keepDom_transfer`).
* Abort: `allocOracleA` has an outcome (`allocOracleA_total`), is local where `allocOracleD` is
  (`localCall3_allocOracleA`) and keeps other running threads (`keepsRunning_allocOracleA`).
* `callR_of_call`: a machine call by a thread whose run's memory is the machine's on its domain, under `ReqR` and a
  registry whose entries are the machine's and in the run's domain, is a call of the run (`callR`) to the machine's
  memory on the run's domain and on the bytes that were not data memory; the run's registry moves as the machine's
  (`RegMove`).
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

/-! ## A call has an outcome -/

/-- The registers after a failed allocation: returned, RAX `v`. -/
def failRegs (m : MachineData) (v : BitVec 64) : Reg64s := (retRegs m).set64 .rax v

theorem failRegs_rsp (m : MachineData) (v : BitVec 64) : (failRegs m v).get64 .rsp = rspOf m + 8#64 := by
  simp [failRegs, retRegs, rspOf, Reg64s.get64, Reg64s.set64]

theorem failRegs_rax (m : MachineData) (v : BitVec 64) : (failRegs m v).get64 .rax = v := by
  simp [failRegs, Reg64s.get64, Reg64s.set64]

theorem failRegs_ne (m : MachineData) (v : BitVec 64) {r : Reg64} (h1 : r ≠ .rsp) (h2 : r ≠ .rax) :
    (failRegs m v).get64 r = m.regs.get64 r := by
  cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl

/-- The thread after a failed allocation. -/
def failT (σ : CState) (t : Thread) (v : BitVec 64) : Thread :=
  ⟨{ t.cpu with regs := failRegs t.cpu v }, retOf (tdata t σ.mem), .run, t.spur⟩

theorem allocOracleD_fail (stack : Nat) (ext : Int64 → Option AllocFn) {a : Int64} {f : AllocFn}
    (ha : ext a = some f) {σ : CState} {i : Nat} {t : Thread} (ht : σ.threads i = some t) (v : BitVec 64)
    (he : AllocEffect f σ ⟨σ.mem, setThread σ.threads i (failT σ t v), σ.live⟩ (tdata t σ.mem)
      (tdata (failT σ t v) σ.mem)) :
    ∃ σ', (allocOracleD stack ext).call a i σ σ' := by
  refine ⟨⟨σ.mem, setThread σ.threads i (failT σ t v), σ.live⟩, ⟨f, t, failT σ t v, ha, ht, rfl,
    ⟨rfl, rfl, failRegs_rsp t.cpu v, fun r hr ↦ failRegs_ne t.cpu v ?_ ?_, rfl⟩, he, fun _ _ _ ↦ rfl,
    fun _ _ _ ↦ rfl⟩, fun _ _ _ _ p hs hn ↦ ?_, fun t0 t1 h0 h1 ↦ ?_⟩
  · intro h; subst h; simp [calleeSaved] at hr
  · intro h; subst h; simp [calleeSaved] at hr
  · change σ.mem[p]? = none at hn
    rw [hn] at hs; cases hs
  · rw [ht] at h0; cases h0
    change setThread σ.threads i (failT σ t v) i = some t1 at h1
    simp only [setThread, ↓reduceIte, Option.some.injEq] at h1
    rw [← h1]; exact ⟨rfl, rfl⟩

/-- **Every allocator call has an outcome**, `free` of a live block. -/
theorem allocOracleD_total (stack : Nat) (ext : Int64 → Option AllocFn) {a : Int64} {f : AllocFn}
    (ha : ext a = some f) {σ : CState} {i : Nat} {t : Thread} (ht : σ.threads i = some t)
    (hfree : f = .free → ∃ n, σ.live (reg t.cpu .rdi) = some n) : ∃ σ', (allocOracleD stack ext).call a i σ σ' := by
  cases f with
  | malloc => exact allocOracleD_fail stack ext ha ht 0 (.inl ⟨failRegs_rax _ _, rfl⟩)
  | calloc => exact allocOracleD_fail stack ext ha ht 0 (.inl ⟨failRegs_rax _ _, rfl⟩)
  | realloc => exact allocOracleD_fail stack ext ha ht 0 (.inl ⟨failRegs_rax _ _, rfl⟩)
  | posixMemalign =>
    refine allocOracleD_fail stack ext ha ht 1 (.inl ⟨?_, rfl⟩)
    show ((failRegs t.cpu 1).get64 .rax).toNat % 2 ^ 32 ≠ 0
    rw [failRegs_rax]; decide
  | free =>
    obtain ⟨n, hl⟩ := hfree rfl
    let b := reg t.cpu .rdi
    let t' : Thread := ⟨{ t.cpu with regs := retRegs t.cpu }, retOf (tdata t σ.mem), .run, t.spur⟩
    let σ' : CState := ⟨restrictTo σ.mem (fun p ↦ ¬ InRange b n p), setThread σ.threads i t',
      fun q ↦ if q = b then none else σ.live q⟩
    have hfp : ∀ p, InRange b n p → allocFp stack σ.live .free (tdata t σ.mem) p :=
      fun p hp ↦ .inr ⟨n, hl, hp⟩
    refine ⟨σ', ⟨.free, t, t', ha, ht, rfl, ⟨rfl, rfl, ?_, fun r hr ↦ ?_, rfl⟩,
      .inr ⟨n, hl, fun p hp ↦ ?_, rfl⟩, fun p hp _ ↦ ?_, fun p _ hp ↦ ?_⟩, fun f' t0 ha' ht0 p hs hn ↦ ?_,
      fun t0 t1 h0 h1 ↦ ?_⟩
    · show (retRegs t.cpu).get64 .rsp = _
      simp [retRegs, rspOf, tdata, Reg64s.get64, Reg64s.set64]
    · exact get64_retRegs_ne t.cpu (by cases r <;> simp_all [calleeSaved])
    · exact getElem?_restrictTo_of_not fun h ↦ h hp
    · exact getElem?_restrictTo_of fun hp' ↦ hp (hfp p hp')
    · exact getElem?_restrictTo_of fun hp' ↦ hp ⟨n, hl, hp'⟩
    · rw [ha] at ha'; cases ha'
      rw [ht] at ht0; cases ht0
      refine ⟨⟨n, hl, Classical.byContradiction fun hin ↦ ?_⟩, by simp [σ', b, hl]⟩
      have : σ'.mem[p]? = σ.mem[p]? := getElem?_restrictTo_of hin
      rw [this] at hn; rw [hn] at hs; cases hs
    · rw [ht] at h0; cases h0
      change setThread σ.threads i t' i = some t1 at h1
      simp only [setThread, ↓reduceIte, Option.some.injEq] at h1
      rw [← h1]
      exact ⟨rfl, rfl⟩

/-! ## Locality -/

theorem freedFp_regs {live : Reg} {f : AllocFn} {m m' : MachineData} (h : m.regs = m'.regs) {p : BitVec 64} :
    freedFp live f m p ↔ freedFp live f m' p := by
  simp only [freedFp, reg, h]

/-- That a call unmaps only its freed block moves with the outcome to an agreeing state. -/
theorem keepDom_transfer {stack : Nat} {ext : Int64 → Option AllocFn} {a : Int64} {f : AllocFn} {i : Nat}
    {σ σ' σ2 σ2' : CState} (ha : ext a = some f) (hag : AllocAgree stack f i σ σ2)
    (hk : ∀ f t, ext a = some f → σ.threads i = some t →
      ∀ p, (σ.mem[p]?).isSome → σ'.mem[p]? = none → freedFp σ.live f (tdata t σ.mem) p ∧
        σ'.live (reg t.cpu .rdi) ≠ σ.live (reg t.cpu .rdi))
    (hsm : SameMove3 σ σ' σ2 σ2') :
    ∀ f t, ext a = some f → σ2.threads i = some t →
      ∀ p, (σ2.mem[p]?).isSome → σ2'.mem[p]? = none → freedFp σ2.live f (tdata t σ2.mem) p ∧
        σ2'.live (reg t.cpu .rdi) ≠ σ2.live (reg t.cpu .rdi) := by
  intro f' t2 ha' ht2 p hs hn
  rw [ha] at ha'; cases ha'
  obtain ⟨t, ht, htn⟩ := thread_of_norm hag.thr.symm ht2
  by_cases he : σ2.mem[p]? = σ.mem[p]?
  · rw [(hsm.2.2 p).1 he] at hn
    have h := hk f t ha ht p (he ▸ hs) hn
    have hr : reg t2.cpu .rdi = reg t.cpu .rdi := by
      have e := congrArg MachineData.regs (tdata_of_norm htn.symm σ2.mem); exact congrArg (·.get64 .rdi) e
    rw [hag.live, tdata_of_norm htn.symm, hsm.1, hr]
    exact ⟨(freedFp_regs rfl).mp h.1, h.2⟩
  · rw [((hsm.2.2 p).2 he).1] at hn; rw [hn] at hs; cases hs

/-- That a call keeps the caller's `%fs` and budget moves with the outcome to an agreeing state. -/
theorem fs_transfer {stack : Nat} {f : AllocFn} {i : Nat} {σ σ' σ2 σ2' : CState}
    (hag : AllocAgree stack f i σ σ2)
    (hk : ∀ t t', σ.threads i = some t → σ'.threads i = some t' → t'.fs = t.fs ∧ t'.spur = t.spur)
    (hsm : SameMove3 σ σ' σ2 σ2') (hi : ∃ t', σ'.threads i = some t') :
    ∀ t t', σ2.threads i = some t → σ2'.threads i = some t' → t'.fs = t.fs ∧ t'.spur = t.spur := by
  intro t2 t2' ht2 ht2'
  obtain ⟨t, ht, htn⟩ := thread_of_norm hag.thr.symm ht2
  obtain ⟨t', ht'⟩ := hi
  have e := (hsm.2.1 i).1 hag.thr
  unfold normThreads at e
  rw [ht2', ht'] at e
  have e' := Option.some.inj e
  have h1 : t2'.fs = t'.fs := by have := congrArg Thread.fs e'; exact this
  have h2 : t.fs = t2.fs := by have := congrArg Thread.fs htn; exact this
  have s1 : t2'.spur = t'.spur := by have := congrArg Thread.spur e'; exact this
  have s2 : t.spur = t2.spur := by have := congrArg Thread.spur htn; exact this
  exact ⟨by rw [h1, (hk t t' ht ht').1, ← h2], by rw [s1, (hk t t' ht ht').2, ← s2]⟩

theorem call_thread {stack : Nat} {ext : Int64 → Option AllocFn} {a : Int64} {i : Nat} {σ σ' : CState}
    (h : (allocOracle stack ext).call a i σ σ') : ∃ t', σ'.threads i = some t' := by
  obtain ⟨_, _, t', _, _, hth, _⟩ := h
  exact ⟨t', by rw [hth]; simp [setThread]⟩

/-- **`allocOracleD`'s calls are local** where the caller owns the footprint and the call has an outcome. -/
theorem localCall3_allocOracleD (stack : Nat) (ext : Int64 → Option AllocFn) {a : Int64} {f : AllocFn}
    (ha : ext a = some f) {σ : CState} {g : Ghost} {i : Nat} {t : Thread} (ht : σ.threads i = some t)
    (hfp : ∀ p, allocFp stack σ.live f (tdata t σ.mem) p → g.own p = .thread i)
    (hex : ∃ σ', (allocOracleD stack ext).call a i σ σ') : LocalCall3 (allocOracleD stack ext) a σ g i := by
  intro σ2 hu
  have hag := agree_of_unseen3 ht hfp hu
  obtain ⟨σ', hc, hk, hfs⟩ := hex
  refine ⟨?_, fun σ2' hc2 ↦ ?_⟩
  · obtain ⟨σ2', hc2, hsm⟩ := alloc_transfer ha hag hc
    exact ⟨σ2', hc2, keepDom_transfer ha hag hk hsm, fs_transfer hag hfs hsm (call_thread hc)⟩
  · obtain ⟨σ'', hc', hsm⟩ := alloc_transfer ha hag.symm hc2.1
    exact ⟨σ'', ⟨hc', keepDom_transfer ha hag.symm hc2.2.1 hsm, fs_transfer hag.symm hc2.2.2 hsm
      (call_thread hc2.1)⟩, hsm.symm⟩

/-! ## Abort -/

theorem allocOk_regs {f : AllocFn} {m m' : MachineData} (h : m.regs = m'.regs) (hk : AllocOk f m) :
    AllocOk f m' := by
  cases f <;> simp_all [AllocOk, reg]

/-- **A call of `allocOracleA` has an outcome** where it has what it needs: Abort, or for `free` `allocOracleD`'s. -/
theorem allocOracleA_total (stack : Nat) (ext : Int64 → Option AllocFn) {a : Int64} {f : AllocFn}
    (ha : ext a = some f) {σ : CState} {i : Nat} {t : Thread} (ht : σ.threads i = some t)
    (hn : AllocNeeds stack f σ t) (hex : f = .free → ∃ σ', (allocOracleD stack ext).call a i σ σ') :
    ∃ σ', (allocOracleA stack ext).call a i σ σ' := by
  have hN : ∃ f t, ext a = some f ∧ σ.threads i = some t ∧ AllocNeeds stack f σ t := ⟨f, t, ha, ht, hn⟩
  cases f with
  | free =>
    obtain ⟨σ', hc⟩ := hex rfl
    exact ⟨σ', hN, .inl ⟨hc, fun f' _ hf' _ ↦ by rw [ha] at hf'; cases hf'; trivial⟩⟩
  | malloc => exact ⟨_, hN, .inr ⟨_, t, ha, nofun, ht, rfl⟩⟩
  | calloc => exact ⟨_, hN, .inr ⟨_, t, ha, nofun, ht, rfl⟩⟩
  | posixMemalign => exact ⟨_, hN, .inr ⟨_, t, ha, nofun, ht, rfl⟩⟩
  | realloc => exact ⟨_, hN, .inr ⟨_, t, ha, nofun, ht, rfl⟩⟩

theorem normThreads_eq_some {ts : Nat → Option Thread} {i : Nat} {t : Thread}
    (h : normThreads ts i = some t.norm) :
    ∃ t2, ts i = some t2 ∧ t2.norm = t.norm := by
  cases h2 : ts i with
  | none => simp [normThreads, h2] at h
  | some t2 => simp only [normThreads, h2, Option.map_some, Option.some.injEq] at h; exact ⟨t2, rfl, h⟩

/-- **`allocOracleA`'s calls are local** where `allocOracleD`'s are: a success moves as `allocOracleD`'s, Abort only
marks the caller. -/
theorem localCall3_allocOracleA {stack : Nat} {ext : Int64 → Option AllocFn} {a : Int64} {f : AllocFn}
    (ha : ext a = some f) {σ : CState} {g : Ghost} {i : Nat} {t : Thread} (ht : σ.threads i = some t)
    (hneed : AllocNeeds stack f σ t) (hrd : f = .posixMemalign → ∀ p, InRange (reg t.cpu .rdi) 8 p →
      g.own p = .thread i)
    (hwin : ∀ p, InRange (rspOf t.cpu - BitVec.ofNat 64 stack) (stack + 8) p → g.own p = .thread i)
    (hD : LocalCall3 (allocOracleD stack ext) a σ g i) : LocalCall3 (allocOracleA stack ext) a σ g i := by
  intro σ2 hu
  obtain ⟨hex2, hcorr⟩ := hD σ2 hu
  have hn2 : normThreads σ2.threads i = some t.norm := by rw [hu.2.1]; simp [normThreads, ht]
  obtain ⟨t2, ht2, htn⟩ := normThreads_eq_some hn2
  have hag : ∀ p, g.own p = .thread i → σ2.mem[p]? = σ.mem[p]? := fun p ho ↦ by
    rcases hu.2.2.2 p with h | ⟨⟨j, hj, hjo⟩, -⟩
    · exact h
    · rw [ho] at hjo; exact absurd (Owner.thread.inj hjo).symm hj
  have hregs : t2.cpu.regs = t.cpu.regs := by
    have e := congrArg (fun u : Thread ↦ u.cpu.regs) htn; exact e
  have hneed2 : AllocNeeds stack f σ2 t2 := by
    have hr : ∀ r, reg t2.cpu r = reg t.cpu r := fun r ↦ by simp only [reg, hregs]
    refine ⟨fun k hk ↦ ?_, fun hp k hk ↦ ?_⟩
    · have hin := inRange_of_lt (p := rspOf t.cpu - BitVec.ofNat 64 stack) hk
      rw [show rspOf t2.cpu = rspOf t.cpu from hr .rsp, ExtHashMap.get?_eq_getElem?, hag _ (hwin _ hin),
        ← ExtHashMap.get?_eq_getElem?]
      exact hneed.1 k hk
    · have hin := inRange_of_lt (p := reg t.cpu .rdi) hk
      rw [hr, ExtHashMap.get?_eq_getElem?, hag _ (hrd hp _ hin), ← ExtHashMap.get?_eq_getElem?]
      exact hneed.2 hp k hk
  refine ⟨?_, fun σ2' hc2 ↦ ?_⟩
  · obtain ⟨σ2', hc⟩ := hex2
    exact allocOracleA_total stack ext ha ht2 hneed2 fun _ ↦ ⟨σ2', hc⟩
  obtain ⟨-, hc2⟩ := hc2
  rcases hc2 with ⟨hc2, hok⟩ | ⟨f', t2', hf', hnf, ht2', rfl⟩
  · obtain ⟨σ', hc, hsm⟩ := hcorr σ2' hc2
    refine ⟨σ', ⟨⟨f, t, ha, ht, hneed⟩, .inl ⟨hc, fun f1 t' hf1 ht' ↦ ?_⟩⟩, hsm⟩
    have hn' := (hsm.2.1 i).1 hu.2.1
    rw [show normThreads σ'.threads i = some t'.norm by simp [normThreads, ht']] at hn'
    obtain ⟨t3, ht3, h3⟩ := normThreads_eq_some hn'
    exact allocOk_regs (by have e := congrArg (fun u : Thread ↦ u.cpu.regs) h3; exact e) (hok f1 t3 hf1 ht3)
  · rw [ht2] at ht2'; cases ht2'
    refine ⟨abortAt σ i t, ⟨⟨f, t, ha, ht, hneed⟩, .inr ⟨f', t, hf', hnf, ht, rfl⟩⟩, ⟨hu.1, fun j ↦ ⟨fun hj0 ↦ ?_,
      fun hne ↦ ?_⟩,
      fun p ↦ ⟨fun h ↦ h, fun _ ↦ ⟨rfl, rfl⟩⟩⟩⟩
    · by_cases hj : j = i
      · subst hj
        show (setThread σ2.threads j _ j).map Thread.norm = (setThread σ.threads j _ j).map Thread.norm
        simp only [setThread, ↓reduceIte, Option.map_some, Option.some.injEq]
        exact congrArg (fun u : Thread ↦ { u with status := .aborted }) htn
      · show (setThread σ2.threads i _ j).map Thread.norm = (setThread σ.threads i _ j).map Thread.norm
        simp only [setThread, hj, ↓reduceIte]
        exact hj0
    · by_cases hj : j = i
      · subst hj; exact absurd hu.2.1 hne
      · exact ⟨by simp [abortAt, setThread, hj], by simp [abortAt, setThread, hj]⟩

/-- `allocOracleA` keeps other running threads: a success is `allocOracle`'s, Abort marks only the caller. -/
theorem keepsRunning_allocOracleA (stack : Nat) (ext : Int64 → Option AllocFn) :
    KeepsRunning (allocOracleA stack ext) := by
  rintro a i σ σ' ⟨-, ⟨hc, -⟩ | ⟨f, t, -, -, -, rfl⟩⟩ k hk u hu hr
  · exact keepsRunning_allocOracle stack ext a i σ σ' hc.1 k hk u hu hr
  · show setThread σ.threads i _ k = some u
    rw [setThread_ne hk, hu]

/-! ## A machine call as a call of the run -/

/-- **The run's registry moves as the machine's**: every entry the machine changes the run takes, every entry the run
changes is the machine's new one; a new or resized entry is a nonzero block whose bytes are data memory, those past
the old entry's block were not, and a new one (no entry before) starts in no live block; one new or resized entry at
most; a dropped entry was the run's; a changed machine entry is a changed run entry. -/
structure RegMove (L L' : Reg) (σ σ' : CState) : Prop where
  real : ∀ q, σ'.live q ≠ σ.live q → L' q = σ'.live q
  mirror : ∀ q, L' q ≠ L q → L' q = σ'.live q ∧ σ'.live q ≠ σ.live q
  new : ∀ q n, L' q ≠ L q → L' q = some n → 0 < n ∧
    (∀ p, InRange q n p → (σ'.mem[p]?).isSome ∧ (¬ InRange q (sizeAt L q) p → σ.mem[p]? = none)) ∧
    (L q = none → ∀ r m, σ.live r = some m → ¬ InRange r m q)
  one : ∀ q q', L' q ≠ L q → L' q' ≠ L q' → L' q ≠ none → L' q' ≠ none → q = q'
  gone : ∀ q, L' q ≠ L q → L' q = none → ∃ n, L q = some n
  chg : ∀ q, σ'.live q ≠ σ.live q → L' q ≠ L q

theorem RegMove.same {L : Reg} {σ σ' : CState} (h : σ'.live = σ.live) : RegMove L L σ σ' :=
  ⟨fun q hq ↦ absurd (congrFun h q) hq, fun _ h ↦ absurd rfl h, fun _ _ h ↦ absurd rfl h,
    fun _ _ h ↦ absurd rfl h, fun _ h ↦ absurd rfl h, fun q hq ↦ absurd (congrFun h q) hq⟩

/-- A new entry (none before): its bytes were not data memory and are, and it starts in no live block. -/
theorem RegMove.new0 {L L' : Reg} {σ σ' : CState} (h : RegMove L L' σ σ') {q : BitVec 64} {n : Nat}
    (hq : L' q ≠ L q) (hn : L' q = some n) (h0 : L q = none) :
    0 < n ∧ (∀ p, InRange q n p → σ.mem[p]? = none ∧ (σ'.mem[p]?).isSome) ∧
      ∀ r m, σ.live r = some m → ¬ InRange r m q := by
  obtain ⟨hpos, hb, hnot⟩ := h.new q n hq hn
  have hs : sizeAt L q = 0 := by simp [sizeAt, h0]
  refine ⟨hpos, fun p hp ↦ ⟨(hb p hp).2 (by rw [hs]; unfold InRange; omega), (hb p hp).1⟩, hnot h0⟩

theorem inRange_self_pos {a : BitVec 64} {n : Nat} (h : 0 < n) : InRange a n a := by
  unfold InRange; rw [BitVec.sub_self]; simpa using h

theorem inRange_pos {a p : BitVec 64} {n : Nat} (h : InRange a n p) : 0 < n := by
  unfold InRange at h; omega

/-- The live-block condition of `FreshBlock` from the machine's registry to one whose entries are its. -/
theorem fresh_live {L : Reg} {σ : CState} (hreal : ∀ q n, L q = some n → σ.live q = some n) {b : BitVec 64}
    (h : ∀ q, σ.live q = some 0 ∨ σ.live q = none ∨ ¬ InRange q (σ.live q).get! b) :
    ∀ q, L q = some 0 ∨ L q = none ∨ ¬ InRange q (L q).get! b := by
  intro q
  cases hq : L q with
  | none => exact .inr (.inl rfl)
  | some n =>
    have := hreal q n hq
    rcases h q with h | h | h
    · rw [this] at h; cases h; exact .inl rfl
    · rw [this] at h; cases h
    · rw [this] at h; exact .inr (.inr h)

/-- A fresh block's address holds no block of positive size. -/
theorem fresh_not_in {σ : CState} {b : BitVec 64}
    (h : ∀ q, σ.live q = some 0 ∨ σ.live q = none ∨ ¬ InRange q (σ.live q).get! b) :
    ∀ r m, σ.live r = some m → ¬ InRange r m b := by
  intro r m hr hin
  rcases h r with h | h | h
  · rw [hr] at h; cases h; exact absurd (inRange_pos hin) (by omega)
  · rw [hr] at h; cases h
  · rw [hr] at h; exact h hin

end

end X86.Conc
