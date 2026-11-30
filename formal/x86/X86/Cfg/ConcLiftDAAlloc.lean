module

public import X86.Cfg.ConcLiftOxPool
public import X86.Cfg.ConcLiftDKit

/-!
# The allocator's calls are local (`LocalCall3`) where the caller owns their footprint

An allocating task's allocator calls are steps of the disciplined machine (`dexec3`), which asks each call to be local
(`LocalCall3`): on every state that differs only in bytes other threads own (`Unseen3`), the call has outcomes, and
each is one of the call's on the current state moved alike (`SameMove3`). `localCall3_allocOracle` proves it for
`allocOracle` where the calling thread owns the call's footprint (`allocFp`: its stack window with the return
address, the block it frees or moves, the word `posix_memalign` writes) and the call has an outcome.

A call reads only the registry, its thread's registers, which bytes are data memory and the footprint's bytes
(`AllocAgree`), all of which an `Unseen3` state keeps (`agree_of_unseen3`). On a state agreeing so, the call's
outcome moved to it (`moveMem`: the outcome's bytes where the two agree, its own elsewhere) is an outcome
(`alloc_transfer`): a block fresh in one is fresh in the other, the freed block and the written word are footprint
bytes, the return address is read from the footprint. Agreement is symmetric, so outcomes transfer both ways.
-/

namespace X86.Conc

open Std

@[expose] public section

/-- `σ2` agrees with `σ` where thread `i`'s call of `f` looks: the registry, the thread up to its carried memory,
which bytes are data memory, the footprint's bytes. -/
structure AllocAgree (stack : Nat) (f : AllocFn) (i : Nat) (σ σ2 : CState) : Prop where
  live : σ2.live = σ.live
  thr : normThreads σ2.threads i = normThreads σ.threads i
  dom : ∀ p : BitVec 64, (σ2.mem[p]?).isSome = (σ.mem[p]?).isSome
  fp : ∀ t, σ.threads i = some t → ∀ p, allocFp stack σ.live f (tdata t σ.mem) p → σ2.mem[p]? = σ.mem[p]?

theorem allocFp_regs {stack : Nat} {live : BitVec 64 → Option Nat} {f : AllocFn} {m m' : MachineData}
    (h : m.regs = m'.regs) {p : BitVec 64} : allocFp stack live f m p ↔ allocFp stack live f m' p := by
  simp only [allocFp, rspOf, reg, h]

/-- Threads equal up to their carried memory have the same registers over any memory. -/
theorem tdata_of_norm {t t2 : Thread} (h : t2.norm = t.norm) (m : DataMem) : tdata t2 m = tdata t m := by
  have e := congrArg (fun u : Thread ↦ ({ u.cpu with dmem := m } : MachineData)) h
  exact e

theorem thread_of_norm {σ σ2 : CState} {i : Nat} {t : Thread} (h : normThreads σ2.threads i = normThreads σ.threads i)
    (ht : σ.threads i = some t) : ∃ t2, σ2.threads i = some t2 ∧ t2.norm = t.norm := by
  unfold normThreads at h
  rw [ht] at h
  exact Option.map_eq_some_iff.mp h

theorem AllocAgree.symm {stack : Nat} {f : AllocFn} {i : Nat} {σ σ2 : CState} (h : AllocAgree stack f i σ σ2) :
    AllocAgree stack f i σ2 σ := by
  refine ⟨h.live.symm, h.thr.symm, fun p ↦ (h.dom p).symm, fun t2 ht2 p hp ↦ ?_⟩
  obtain ⟨t, ht, htn⟩ := thread_of_norm h.thr.symm ht2
  rw [h.live] at hp
  have hp' : allocFp stack σ.live f (tdata t σ.mem) p :=
    (allocFp_regs (m := tdata t2 σ2.mem) (m' := tdata t σ.mem)
      (by have e := congrArg MachineData.regs (tdata_of_norm htn.symm σ2.mem); exact e)).mp hp
  exact (h.fp t ht p hp').symm

theorem SameMove3.symm {σ σ' σ2 σ2' : CState} (h : SameMove3 σ2 σ2' σ σ') : SameMove3 σ σ' σ2 σ2' :=
  ⟨h.1.symm, fun j ↦ ⟨fun hj ↦ ((h.2.1 j).1 hj.symm).symm, fun hj ↦ ((h.2.1 j).2 (Ne.symm hj)).symm⟩,
    fun p ↦ ⟨fun hE ↦ ((h.2.2 p).1 hE.symm).symm, fun hE ↦ ((h.2.2 p).2 (Ne.symm hE)).symm⟩⟩

/-- `σ2` moved as `σ` moved to `σ'`: `σ'`'s bytes where `σ2` agrees with `σ`, `σ2`'s elsewhere. -/
noncomputable def moveMem (σ σ' σ2 : CState) : DataMem :=
  restrictTo σ'.mem (fun p ↦ σ2.mem[p]? = σ.mem[p]?) ∪ restrictTo σ2.mem (fun p ↦ σ2.mem[p]? ≠ σ.mem[p]?)

theorem moveMem_eq {σ σ' σ2 : CState} {p : BitVec 64} (h : σ2.mem[p]? = σ.mem[p]?) :
    (moveMem σ σ' σ2)[p]? = σ'.mem[p]? := by
  unfold moveMem
  rw [ExtHashMap.getElem?_union, getElem?_restrictTo_of_not (fun h' ↦ h' h), Option.none_or,
    getElem?_restrictTo_of h]

theorem moveMem_ne {σ σ' σ2 : CState} {p : BitVec 64} (h : σ2.mem[p]? ≠ σ.mem[p]?) :
    (moveMem σ σ' σ2)[p]? = σ2.mem[p]? := by
  unfold moveMem
  rw [ExtHashMap.getElem?_union, getElem?_restrictTo_of h, getElem?_restrictTo_of_not h, Option.or_none]

/-- The return address lies in a call's stack window. -/
theorem inRange_ret (rsp : BitVec 64) (stack : Nat) {k : Nat} (hk : k < 8) :
    InRange (rsp - BitVec.ofNat 64 stack) (stack + 8) (rsp + BitVec.ofNat 64 k) := by
  unfold InRange
  have e : rsp + BitVec.ofNat 64 k - (rsp - BitVec.ofNat 64 stack) = BitVec.ofNat 64 k + BitVec.ofNat 64 stack := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem inRange_add (x : BitVec 64) {k : Nat} (hk : k < 8) : InRange x 8 (x + BitVec.ofNat 64 k) := by
  unfold InRange
  have e : x + BitVec.ofNat 64 k - x = BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [e, BitVec.toNat_ofNat]
  omega

section
variable {stack : Nat} {ext : Int64 → Option AllocFn} {a : Int64} {f : AllocFn} {i : Nat} {σ σ' σ2 : CState}

theorem fresh_tr (hag : AllocAgree stack f i σ σ2) {T : Nat → Option Thread} {b : BitVec 64} {n : Nat}
    (h : FreshBlock σ σ' b n) :
    FreshBlock σ2 ⟨moveMem σ σ' σ2, T, σ'.live⟩ b n := by
  obtain ⟨hnw, hb, hl, hn⟩ := h
  refine ⟨hnw, fun p hp ↦ ?_, by rw [hag.live]; exact hl, hn⟩
  obtain ⟨h0, h1⟩ := hb p hp
  have h2 : σ2.mem[p]? = none := by
    have := hag.dom p
    rw [h0] at this
    exact Option.not_isSome_iff_eq_none.mp (by rw [this]; simp)
  exact ⟨h2, by show (moveMem σ σ' σ2)[p]?.isSome; rw [moveMem_eq (h2.trans h0.symm)]; exact h1⟩

/-- **An allocator call's outcome, moved to an agreeing state, is an outcome there**, the two moves alike. -/
theorem alloc_transfer (ha : ext a = some f) (hag : AllocAgree stack f i σ σ2)
    (hc : (allocOracle stack ext).call a i σ σ') :
    ∃ σ2', (allocOracle stack ext).call a i σ2 σ2' ∧ SameMove3 σ σ' σ2 σ2' := by
  obtain ⟨f', t, t', hf, ht, hth, hret, heff, hfr⟩ := hc
  rw [ha] at hf
  cases hf
  obtain ⟨t2, ht2, htn⟩ := thread_of_norm hag.thr ht
  have hfp := hag.fp t ht
  have hE : ∀ p, allocFp stack σ.live f (tdata t σ.mem) p → (moveMem σ σ' σ2)[p]? = σ'.mem[p]? :=
    fun p hp ↦ moveMem_eq (hfp p hp)
  let σ2' : CState := ⟨moveMem σ σ' σ2, setThread σ2.threads i t', σ'.live⟩
  have hrt : retOf (tdata t σ2.mem) = retOf (tdata t σ.mem) := by
    show Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt σ2.mem (rspOf t.cpu) 8).getD 0)) =
      Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt σ.mem (rspOf t.cpu) 8).getD 0))
    rw [loadInt_congr' (d := σ.mem) (d' := σ2.mem) fun k hk ↦ by
      (try rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?])
      exact hfp _ (.inl (inRange_ret _ stack hk))]
  have hnfp : ∀ p, ¬ allocFp stack σ.live f (tdata t σ.mem) p → σ2.mem[p]? ≠ σ.mem[p]? →
      σ'.mem[p]? = σ.mem[p]? := by
    intro p hn hne
    refine hfr p hn ?_
    cases h0 : σ.mem[p]? with
    | some _ => rfl
    | none =>
      exfalso
      have := hag.dom p
      rw [h0] at this
      exact hne (by rw [h0]; exact Option.not_isSome_iff_eq_none.mp (by rw [this]; simp))
  refine ⟨σ2', ⟨f, t2, t', ha, ht2, rfl, ?_, ?_, ?_⟩, ?_⟩
  · rw [tdata_of_norm htn]
    exact ⟨hret.1, hret.2.1.trans hrt.symm, hret.2.2.1, hret.2.2.2.1, hret.2.2.2.2⟩
  · rw [tdata_of_norm htn]
    cases f with
    | malloc | calloc =>
      rcases heff with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h1, by rw [hag.live]; exact h2⟩
      · exact .inr ⟨fresh_tr hag h1, fun q hq ↦ by rw [hag.live]; exact h2 q hq⟩
    | posixMemalign =>
      rcases heff with ⟨h1, h2⟩ | ⟨b, h1, h2, h3, h4⟩
      · exact .inl ⟨h1, by rw [hag.live]; exact h2⟩
      · refine .inr ⟨b, h1, fresh_tr hag h2, fun q hq ↦ by rw [hag.live]; exact h3 q hq, fun k hk ↦ ?_⟩
        rw [← h4 k hk]
        (try rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?])
        have hl : k < 8 := by rw [Int.toBytes_length] at hk; exact hk
        exact hE _ (.inr (inRange_add _ hl))
    | realloc =>
      rcases heff with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · exact .inl ⟨h1, by rw [hag.live]; exact h2⟩
      · exact .inr ⟨fresh_tr hag h1, h2, fun q h1 h2 ↦ by rw [hag.live]; exact h3 q h1 h2⟩
    | free =>
      rcases heff with ⟨h1, h2⟩ | ⟨n, h1, h2, h3⟩
      · exact .inl ⟨h1, by rw [hag.live]; exact h2⟩
      · refine .inr ⟨n, by rw [hag.live]; exact h1, fun p hp ↦ ?_, by rw [hag.live]; exact h3⟩
        show (moveMem σ σ' σ2)[p]? = none
        rw [hE p (.inr ⟨n, h1, hp⟩)]
        exact h2 p hp
  · intro p hn hs
    rw [tdata_of_norm htn, hag.live] at hn
    have hn' : ¬ allocFp stack σ.live f (tdata t σ.mem) p := hn
    show (moveMem σ σ' σ2)[p]? = σ2.mem[p]?
    by_cases he : σ2.mem[p]? = σ.mem[p]?
    · rw [moveMem_eq he, he]
      exact hfr p hn' (by rw [← he]; exact hs)
    · exact moveMem_ne he
  · refine ⟨rfl, fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩, fun p ↦ ⟨fun he ↦ moveMem_eq he, fun he ↦ ?_⟩⟩
    · show normThreads (setThread σ2.threads i t') j = normThreads σ'.threads j
      rw [hth]
      by_cases hji : j = i
      · subst hji; simp [normThreads, setThread]
      · rw [normThreads, normThreads, setThread_ne hji, setThread_ne hji]; exact hj
    · have hji : j ≠ i := fun h ↦ hj (by subst h; exact hag.thr)
      exact ⟨setThread_ne hji, by rw [hth]; exact setThread_ne hji⟩
    · refine ⟨moveMem_ne he, hnfp p (fun hp ↦ he (hfp p hp)) he⟩

end

/-- An `Unseen3` state agrees with the current one where a call looks, the caller owning the footprint. -/
theorem agree_of_unseen3 {stack : Nat} {f : AllocFn} {g : Ghost} {i : Nat} {σ σ2 : CState} {t : Thread}
    (ht : σ.threads i = some t) (hfp : ∀ p, allocFp stack σ.live f (tdata t σ.mem) p → g.own p = .thread i)
    (hu : Unseen3 g i σ σ2) : AllocAgree stack f i σ σ2 := by
  obtain ⟨hl, hth, -, hm⟩ := hu
  refine ⟨hl, hth, fun p ↦ ?_, fun t0 ht0 p hp ↦ ?_⟩
  · rcases hm p with h | ⟨-, h⟩
    · rw [h]
    · refine Bool.eq_iff_iff.mpr ?_
      rw [← ExtHashMap.mem_iff_isSome_getElem?, ← ExtHashMap.mem_iff_isSome_getElem?]
      exact h
  · rw [ht] at ht0
    cases ht0
    rcases hm p with h | ⟨⟨j, hj, ho⟩, -⟩
    · exact h
    · rw [hfp p hp] at ho
      exact absurd (Owner.thread.inj ho).symm hj

/-- **The allocator's calls are local** where the caller owns the call's footprint and the call has an outcome. -/
theorem localCall3_allocOracle (stack : Nat) (ext : Int64 → Option AllocFn) {a : Int64} {f : AllocFn}
    (ha : ext a = some f) {σ : CState} {g : Ghost} {i : Nat} {t : Thread} (ht : σ.threads i = some t)
    (hfp : ∀ p, allocFp stack σ.live f (tdata t σ.mem) p → g.own p = .thread i)
    (hex : ∃ σ', (allocOracle stack ext).call a i σ σ') : LocalCall3 (allocOracle stack ext) a σ g i := by
  intro σ2 hu
  have hag := agree_of_unseen3 ht hfp hu
  obtain ⟨σ', hc⟩ := hex
  refine ⟨(alloc_transfer ha hag hc).imp fun _ h ↦ h.1, fun σ2' hc2 ↦ ?_⟩
  obtain ⟨σ'', hc', hsm⟩ := alloc_transfer ha hag.symm hc2
  exact ⟨σ'', hc', hsm.symm⟩

end

end X86.Conc
