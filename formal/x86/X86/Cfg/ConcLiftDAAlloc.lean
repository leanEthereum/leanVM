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

theorem inRange_of_lt {p : BitVec 64} {k i : Nat} (hi : i < k) : InRange p k (p + BitVec.ofNat 64 i) := by
  unfold InRange; rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

/-- A fresh block seen on states `τ`, `τ'` whose registries hold entries of `σ`'s and agree with `σ'`'s at the block,
agreeing with `σ`, `σ'` at the bytes that were not data memory. -/
theorem FreshBlock.tr {σ σ' τ τ' : CState} {b : BitVec 64} {n : Nat} (h : FreshBlock σ σ' b n)
    (hreal : ∀ q k, τ.live q = some k → σ.live q = some k) (hl' : τ'.live b = σ'.live b)
    (hnone : ∀ x : BitVec 64, σ.mem[x]? = none → τ.mem[x]? = none)
    (hdst : ∀ x : BitVec 64, σ.mem[x]? = none → τ'.mem[x]? = σ'.mem[x]?) : FreshBlock τ τ' b n := by
  obtain ⟨hnw, hb, hq, hn0, hn⟩ := h
  refine ⟨hnw, fun x hx ↦ ?_, fun q ↦ ?_, ?_, by rw [hl']; exact hn⟩
  · obtain ⟨h0, h1⟩ := hb x hx
    exact ⟨hnone x h0, by rw [hdst x h0]; exact h1⟩
  · cases hτ : τ.live q with
    | none => exact .inr (.inl rfl)
    | some k =>
      have e := hreal q k hτ
      rcases hq q with h | h | h
      · rw [e] at h; cases h; exact .inl rfl
      · rw [e] at h; cases h
      · rw [e] at h; exact .inr (.inr h)
  · cases hτ : τ.live b with
    | none => rfl
    | some k => rw [hreal b k hτ] at hn0; cases hn0

/-- `realloc`'s new block seen on states `τ`, `τ'` as in `FreshBlock.tr`, agreeing with `σ` at the old block and with
`σ'` after at the old block and the bytes that were not data memory. -/
theorem Moved.tr {σ σ' τ τ' : CState} {p a : BitVec 64} {k n : Nat} (h : Moved σ σ' p k a n)
    (hreal : ∀ q k, τ.live q = some k → σ.live q = some k) (hla : τ'.live a = σ'.live a)
    (hlp : τ'.live p = σ'.live p) (hsrc : ∀ x, InRange p k x → τ.mem[x]? = σ.mem[x]?)
    (hnone : ∀ x : BitVec 64, σ.mem[x]? = none → τ.mem[x]? = none)
    (hdst : ∀ x, (InRange p k x ∨ σ.mem[x]? = none) → τ'.mem[x]? = σ'.mem[x]?) : Moved τ τ' p k a n := by
  obtain ⟨hal, hcp, hold, hcase⟩ := h
  refine ⟨hal, fun i hi ↦ ?_, fun x hx hx' ↦ by rw [hdst x (.inl hx)]; exact hold x hx hx', ?_⟩
  · have hik : i < k := Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
    have hin : i < n := Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
    rw [hsrc _ (inRange_of_lt hik), ← hcp i hi]
    refine hdst _ ?_
    rcases hcase with ⟨rfl, -⟩ | ⟨-, hfb, -⟩
    · exact .inl (inRange_of_lt hik)
    · exact .inr (hfb.2.1 _ (inRange_of_lt hin)).1
  · rcases hcase with ⟨rfl, hnw, hlv, hg⟩ | ⟨hne, hfb, hlv⟩
    · refine .inl ⟨rfl, hnw, by rw [hlp]; exact hlv, fun x hx hx' ↦ ?_⟩
      obtain ⟨h0, h1⟩ := hg x hx hx'
      exact ⟨hnone x h0, by rw [hdst x (.inr h0)]; exact h1⟩
    · exact .inr ⟨hne, FreshBlock.tr hfb hreal hla hnone fun x hx ↦ hdst x (.inr hx), by rw [hlp]; exact hlv⟩

/-- A byte of the return address lies in a call's stack window. -/
theorem inRange_ret' (rsp : BitVec 64) (stack : Nat) {p : BitVec 64} (hp : InRange rsp 8 p) :
    InRange (rsp - BitVec.ofNat 64 stack) (stack + 8) p := by
  have e : p = rsp + BitVec.ofNat 64 (p - rsp).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [e]; exact inRange_ret rsp stack hp

section
variable {stack : Nat} {ext : Int64 → Option AllocFn} {a : Int64} {f : AllocFn} {i : Nat} {σ σ' σ2 : CState}

/-- A byte that was not data memory reads alike in agreeing states. -/
theorem none_tr (hag : AllocAgree stack f i σ σ2) {p : BitVec 64} (h : σ.mem[p]? = none) : σ2.mem[p]? = σ.mem[p]? := by
  have := hag.dom p
  rw [h] at this ⊢
  exact Option.not_isSome_iff_eq_none.mp (by rw [this]; simp)

theorem fresh_tr (hag : AllocAgree stack f i σ σ2) {T : Nat → Option Thread} {b : BitVec 64} {n : Nat}
    (h : FreshBlock σ σ' b n) :
    FreshBlock σ2 ⟨moveMem σ σ' σ2, T, σ'.live⟩ b n :=
  FreshBlock.tr h (fun q k hq ↦ by rw [← hag.live]; exact hq) rfl (fun _ hx ↦ (none_tr hag hx).trans hx)
    fun _ hx ↦ moveMem_eq (none_tr hag hx)

/-- **An allocator call's outcome, moved to an agreeing state, is an outcome there**, the two moves alike. -/
theorem alloc_transfer (ha : ext a = some f) (hag : AllocAgree stack f i σ σ2)
    (hc : (allocOracle stack ext).call a i σ σ') :
    ∃ σ2', (allocOracle stack ext).call a i σ2 σ2' ∧ SameMove3 σ σ' σ2 σ2' := by
  obtain ⟨f', t, t', hf, ht, hth, hret, heff, hfr, hra⟩ := hc
  rw [ha] at hf
  cases hf
  obtain ⟨t2, ht2, htn⟩ := thread_of_norm hag.thr ht
  have hfp := hag.fp t ht
  have hE : ∀ p, allocFp stack σ.live f (tdata t σ.mem) p → (moveMem σ σ' σ2)[p]? = σ'.mem[p]? :=
    fun p hp ↦ moveMem_eq (hfp p hp)
  have hE' : ∀ x, σ2.mem[x]? = σ.mem[x]? → (moveMem σ σ' σ2)[x]? = σ'.mem[x]? := fun x hx ↦ moveMem_eq hx
  have hnone : ∀ x, σ.mem[x]? = none → σ2.mem[x]? = σ.mem[x]? := fun x hx ↦ none_tr hag hx
  have hz : ∀ {b : BitVec 64} {n : Nat}, FreshBlock σ σ' b n → ∀ p, InRange b n p →
      (moveMem σ σ' σ2)[p]? = σ'.mem[p]? := fun hb p hp ↦ hE' p (hnone p (hb.2.1 p hp).1)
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
  refine ⟨σ2', ⟨f, t2, t', ha, ht2, rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [tdata_of_norm htn]
    exact ⟨hret.1, hret.2.1.trans hrt.symm, hret.2.2.1, hret.2.2.2.1, hret.2.2.2.2⟩
  · rw [tdata_of_norm htn]
    cases f with
    | malloc =>
      rcases heff with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · exact .inl ⟨h1, by rw [hag.live]; exact h2⟩
      · exact .inr ⟨fresh_tr hag h1, h2, fun q hq ↦ by rw [hag.live]; exact h3 q hq⟩
    | calloc =>
      rcases heff with ⟨h1, h2⟩ | ⟨h0, h1, hzr, h2, h3⟩
      · exact .inl ⟨h1, by rw [hag.live]; exact h2⟩
      · refine .inr ⟨h0, fresh_tr hag h1, fun p hp ↦ ?_, h2, fun q hq ↦ by rw [hag.live]; exact h3 q hq⟩
        show (moveMem σ σ' σ2)[p]? = some 0
        rw [hz h1 p hp]; exact hzr p hp
    | posixMemalign =>
      rcases heff with ⟨h1, h2⟩ | ⟨b, h1, h2, hal, h3, h4⟩
      · exact .inl ⟨h1, by rw [hag.live]; exact h2⟩
      · refine .inr ⟨b, h1, fresh_tr hag h2, hal, fun q hq ↦ by rw [hag.live]; exact h3 q hq, fun k hk ↦ ?_⟩
        rw [← h4 k hk]
        (try rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?])
        have hl : k < 8 := by rw [Int.toBytes_length] at hk; exact hk
        exact hE _ (.inr (inRange_add _ hl))
    | realloc =>
      rcases heff with ⟨h1, h2⟩ | ⟨h1, h3⟩
      · exact .inl ⟨h1, by rw [hag.live]; exact h2⟩
      · refine .inr ⟨?_, fun q h1 h2 ↦ by rw [hag.live]; exact h3 q h1 h2⟩
        rw [hag.live]
        have hold : ∀ x, InRange (reg t.cpu .rdi) (sizeAt σ.live (reg t.cpu .rdi)) x →
            allocFp stack σ.live .realloc (tdata t σ.mem) x := by
          intro x hx
          refine .inr ?_
          change InRange (reg t.cpu .rdi) ((σ.live (reg t.cpu .rdi)).getD 0) x at hx
          show ∃ n, σ.live (reg t.cpu .rdi) = some n ∧ InRange (reg t.cpu .rdi) n x
          cases hl : σ.live (reg t.cpu .rdi) with
          | none => rw [hl] at hx; exact absurd hx (by unfold InRange; simp)
          | some n => rw [hl] at hx; exact ⟨n, rfl, hx⟩
        exact Moved.tr h1 (fun q k hq ↦ by rw [← hag.live]; exact hq) rfl rfl (fun x hx ↦ hfp x (hold x hx))
          (fun x hx ↦ (hnone x hx).trans hx)
          fun x hx ↦ hE' x (hx.elim (fun h ↦ hfp x (hold x h)) (hnone x))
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
  · intro p hp hnf
    rw [tdata_of_norm htn, hag.live] at hnf
    have hrs : rspOf t2.cpu = rspOf t.cpu := by have e := congrArg rspOf (tdata_of_norm htn σ.mem); exact e
    rw [hrs] at hp
    have hin := hfp p (.inl (inRange_ret' _ stack hp))
    show (moveMem σ σ' σ2)[p]? = σ2.mem[p]?
    rw [moveMem_eq hin, hin, hra p hp hnf]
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
