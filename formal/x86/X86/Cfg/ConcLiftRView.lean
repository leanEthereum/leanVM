module

public import X86.Cfg.ConcLiftRAlloc

/-!
# A machine call of the allocator as a call of the task's run (`callR_of_call`)

A busy thread's successful allocator call on the machine, its run's memory the machine's on the run's domain, the
run's registry entries the machine's and in the run's domain, and the call meeting `ReqR`: the outcome on the run's
domain and on the bytes that were not data memory is a `callR` outcome of the run, whose registry moves as the
machine's (`RegMove`).
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

/-! ## The registry's moves -/

section
variable {L : Reg} {σ σ' : CState}

theorem regMove_fresh {b : BitVec 64} {n : Nat} (hn : 0 < n) (hfb : FreshBlock σ σ' b n) (hbn : L b = none)
    (hkeep : ∀ q, q ≠ b → σ'.live q = σ.live q) : RegMove L (fun q ↦ if q = b then some n else L q) σ σ' := by
  obtain ⟨_, hbytes, hl, hlb⟩ := hfb
  have hnot := fresh_not_in hl
  have hne : σ'.live b ≠ σ.live b := fun h ↦ hnot b n (by rw [← h, hlb]) (inRange_self_pos hn)
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, fun q m hq hm ↦ ?_, fun q q' hq hq' _ _ ↦ ?_, fun q hq hn' ↦ ?_,
    fun q hq ↦ ?_⟩
  · by_cases hqb : q = b
    · subst hqb; simp [hlb]
    · exact absurd (hkeep q hqb) hq
  · by_cases hqb : q = b
    · subst hqb; simp only [↓reduceIte]; exact ⟨hlb.symm, hne⟩
    · simp [hqb] at hq
  · by_cases hqb : q = b
    · subst hqb; simp only [↓reduceIte, Option.some.injEq] at hm; subst hm
      exact ⟨hn, hbytes, hnot⟩
    · simp [hqb] at hq
  · by_cases hqb : q = b
    · by_cases hqb' : q' = b
      · rw [hqb, hqb']
      · simp [hqb'] at hq'
    · simp [hqb] at hq
  · by_cases hqb : q = b
    · subst hqb; simp at hn'
    · simp [hqb] at hq
  · by_cases hqb : q = b
    · subst hqb; simp [hbn]
    · exact absurd (hkeep q hqb) hq

theorem regMove_free {r : BitVec 64} {m : Nat} (hL : L r = some m) (hl : σ.live r = some m)
    (h' : σ'.live = fun q ↦ if q = r then none else σ.live q) :
    RegMove L (fun q ↦ if q = r then none else L q) σ σ' := by
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, fun q n hq hn ↦ ?_, fun q q' hq _ hn _ ↦ ?_, fun q hq _ ↦ ?_,
    fun q hq ↦ ?_⟩
  · by_cases hqr : q = r
    · subst hqr; simp [h']
    · rw [h'] at hq; simp [hqr] at hq
  · by_cases hqr : q = r
    · subst hqr; rw [h']; simp [hl]
    · simp [hqr] at hq
  · by_cases hqr : q = r
    · subst hqr; simp at hn
    · simp [hqr] at hq
  · by_cases hqr : q = r
    · subst hqr; simp at hn
    · simp [hqr] at hq
  · by_cases hqr : q = r
    · subst hqr; exact ⟨m, hL⟩
    · simp [hqr] at hq
  · by_cases hqr : q = r
    · subst hqr; simp [hL]
    · rw [h'] at hq; simp [hqr] at hq

theorem regMove_realloc {b r : BitVec 64} {n m : Nat} (hbr : b ≠ r) (hn : 0 < n) (hbn : L b = none) (hL : L r = some m)
    (hl : σ.live r = some m) (hfb : FreshBlock σ σ' b n) (hr' : σ'.live r = none)
    (hkeep : ∀ q, q ≠ b → q ≠ r → σ'.live q = σ.live q) :
    RegMove L (fun q ↦ if q = b then some n else if q = r then none else L q) σ σ' := by
  obtain ⟨_, hbytes, hlv, hlb⟩ := hfb
  have hnot := fresh_not_in hlv
  have hne : σ'.live b ≠ σ.live b := fun h ↦ hnot b n (by rw [← h, hlb]) (inRange_self_pos hn)
  have hrb : r ≠ b := fun h ↦ hbr h.symm
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, fun q k hq hk ↦ ?_, fun q q' hq hq' hn1 hn2 ↦ ?_, fun q hq hn' ↦ ?_,
    fun q hq ↦ ?_⟩
  · by_cases hqb : q = b
    · subst hqb; simp [hlb]
    · by_cases hqr : q = r
      · subst hqr; simp [hqb, hr']
      · exact absurd (hkeep q hqb hqr) hq
  · by_cases hqb : q = b
    · subst hqb; simp only [↓reduceIte]; exact ⟨hlb.symm, hne⟩
    · by_cases hqr : q = r
      · subst hqr; simp only [hqb, ↓reduceIte]; exact ⟨hr'.symm, by rw [hr', hl]; simp⟩
      · simp [hqb, hqr] at hq
  · by_cases hqb : q = b
    · subst hqb; simp only [↓reduceIte, Option.some.injEq] at hk; subst hk
      exact ⟨hn, hbytes, hnot⟩
    · by_cases hqr : q = r
      · subst hqr; simp [hqb] at hk
      · simp [hqb, hqr] at hq
  · have e : ∀ x, (if x = b then some n else if x = r then none else L x) ≠ L x →
        (if x = b then some n else if x = r then none else L x) ≠ none → x = b := by
      intro x h1 h2
      by_cases hxb : x = b
      · exact hxb
      · by_cases hxr : x = r
        · rw [hxr] at h2; simp [hrb] at h2
        · simp [hxb, hxr] at h1
    rw [e q hq hn1, e q' hq' hn2]
  · by_cases hqb : q = b
    · subst hqb; simp at hn'
    · by_cases hqr : q = r
      · subst hqr; exact ⟨m, hL⟩
      · simp [hqb, hqr] at hq
  · by_cases hqb : q = b
    · subst hqb; simp [hbn]
    · by_cases hqr : q = r
      · subst hqr; simp [hqb, hL]
      · exact absurd (hkeep q hqb hqr) hq

end

/-! ## The call -/

theorem allocFp_live {stack : Nat} {f : AllocFn} {m : MachineData} {L L' : Reg}
    (h : f = .free ∨ f = .realloc → L (reg m .rdi) = L' (reg m .rdi)) (p : BitVec 64) :
    allocFp stack L f m p ↔ allocFp stack L' f m p := by
  cases f <;> simp_all [allocFp]

theorem freedFp_live {f : AllocFn} {m : MachineData} {L L' : Reg}
    (h : f = .free ∨ f = .realloc → L (reg m .rdi) = L' (reg m .rdi)) (p : BitVec 64) :
    freedFp L f m p ↔ freedFp L' f m p := by
  cases f <;> simp_all [freedFp]

theorem single_set (t t' : Thread) : setThread (single t) 0 t' = single t' := by
  funext j; by_cases hj : j = 0 <;> simp [setThread, single, hj]

/-- **A machine call of the allocator by a busy thread is a call of its run.** -/
theorem callR_of_call {stack : Nat} {ext : Int64 → Option AllocFn} {a : Int64} {f : AllocFn} (ha : ext a = some f)
    {σ σ' : CState} {k : Nat} {tr : Thread} (htr : σ.threads k = some tr)
    (hc : (allocOracleD stack ext).call a k σ σ') (hok : ∀ t', σ'.threads k = some t' → AllocOk f t'.cpu)
    {s : MachineState} {L : Reg} (hpc : s.pc = a)
    (hdata : { tr.cpu with dmem := s.data.dmem } = s.data)
    (hV : ∀ p, (s.data.dmem.get? p).isSome → σ.mem.get? p = s.data.dmem.get? p)
    {W Fr : BitVec 64 → Prop} (hreq : ReqR stack L f s.data W Fr) (hreal : ∀ q n, L q = some n → σ.live q = some n)
    (hdom : ∀ q, L q ≠ none → (s.data.dmem.get? q).isSome) :
    ∃ t' L', σ'.threads k = some t' ∧ callR stack ext (s, L) (⟨tdata t' (restrictTo σ'.mem fun p ↦
      (s.data.dmem.get? p).isSome ∨ σ.mem[p]? = none), t'.pc⟩, L') ∧ RegMove L L' σ σ' ∧
      ∀ q, L' q ≠ L q → L' q = none → q = reg tr.cpu .rdi ∧ (f = .free ∨ f = .realloc) := by
  obtain ⟨⟨f', t0, t', hf, ht0, hth, hret, heff, hfr⟩, hkd, hkfs⟩ := hc
  rw [ha] at hf; cases hf
  rw [htr] at ht0; cases ht0
  have hregs : s.data.regs = tr.cpu.regs := by have e := congrArg MachineData.regs hdata; exact e.symm
  have hreg : ∀ r, reg s.data r = reg tr.cpu r := fun r ↦ by simp only [reg, hregs]
  have hrsp : rspOf s.data = rspOf tr.cpu := hreg .rsp
  let V : BitVec 64 → Prop := fun p ↦ (s.data.dmem.get? p).isSome
  have hsr : ∀ p, V p → σ.mem[p]? = s.data.dmem[p]? := fun p hp ↦ by
    have := hV p hp; rwa [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?] at this
  have hsn : ∀ p, ¬ V p → s.data.dmem[p]? = none := fun p hp ↦ by
    rw [← ExtHashMap.get?_eq_getElem?]; simpa [V] using hp
  have hfs : ∀ p, σ.mem[p]? = none → s.data.dmem[p]? = none := fun p h ↦ by
    by_cases hp : V p
    · rw [← hsr p hp, h]
    · exact hsn p hp
  -- the registry agrees at a freed or moved block, the footprint lies in the run's domain
  have hrdi : f = .free ∨ f = .realloc → L (reg tr.cpu .rdi) = σ.live (reg tr.cpu .rdi) := by
    intro hfr'
    rcases hfr' with rfl | rfl
    · obtain ⟨_, n, hL, -⟩ := hreq; rw [hreg] at hL; rw [hL, hreal _ _ hL]
    · obtain ⟨_, _, n, hL, -⟩ := hreq; rw [hreg] at hL; rw [hL, hreal _ _ hL]
  have hfpV : ∀ p, allocFp stack σ.live f (tdata tr σ.mem) p → V p := by
    intro p hp
    rcases hp with hp | hp
    · exact (hreq.1 p (by rw [hrsp]; exact hp)).2
    · cases f with
      | malloc | calloc => exact hp.elim
      | posixMemalign => exact (hreq.2.2 p (by rw [hreg]; exact hp)).2
      | free =>
        obtain ⟨n, hl, hin⟩ := hp
        obtain ⟨_, n', hL, _, hb⟩ := hreq
        rw [hreg] at hL
        have e := hreal _ _ hL; change σ.live (reg tr.cpu .rdi) = some n at hl; rw [hl] at e; cases e
        exact (hb p (by rw [hreg]; exact hin)).2
      | realloc =>
        obtain ⟨n, hl, hin⟩ := hp
        obtain ⟨_, _, n', hL, _, hb⟩ := hreq
        rw [hreg] at hL
        have e := hreal _ _ hL; change σ.live (reg tr.cpu .rdi) = some n at hl; rw [hl] at e; cases e
        exact (hb p (by rw [hreg]; exact hin)).2
  -- the view's threads and memories
  let tv : Thread := { tr with cpu := { tr.cpu with dmem := s.data.dmem } }
  let mv' : DataMem := restrictTo σ'.mem fun p ↦ V p ∨ σ.mem[p]? = none
  let tv' : Thread := { t' with cpu := tdata t' mv' }
  have hfpL : ∀ p, allocFp stack L f (tdata tv s.data.dmem) p ↔ allocFp stack σ.live f (tdata tr σ.mem) p :=
    fun p ↦ allocFp_live (m := tdata tr σ.mem) hrdi p
  have hmv : ∀ p, V p → mv'[p]? = σ'.mem[p]? := fun p hp ↦ getElem?_restrictTo_of (.inl hp)
  have hfresh : ∀ {b : BitVec 64} {n : Nat} {L' : Reg}, FreshBlock σ σ' b n → L' b = some n →
      FreshBlock ⟨s.data.dmem, single tv, L⟩ ⟨mv', single tv', L'⟩ b n := by
    intro b n L' ⟨hnw, hb, hl, _⟩ hL'
    refine ⟨hnw, fun p hp ↦ ⟨hfs p (hb p hp).1, ?_⟩, fresh_live hreal hl, hL'⟩
    show (mv'[p]?).isSome
    rw [getElem?_restrictTo_of (.inr (hb p hp).1)]; exact (hb p hp).2
  have hth' : σ'.threads k = some t' := by rw [hth]; simp [setThread]
  have build : ∀ L', AllocEffect f ⟨s.data.dmem, single tv, L⟩ ⟨mv', single tv', L'⟩ (tdata tv s.data.dmem)
      (tdata tv' mv') → (∀ q, L' q ≠ L q → L' q = none ∨ L q = none) → RegMove L L' σ σ' →
      (∀ q, L' q ≠ L q → L' q = none → q = reg tr.cpu .rdi ∧ (f = .free ∨ f = .realloc)) →
      ∃ t' L', σ'.threads k = some t' ∧ callR stack ext (s, L) (⟨tdata t' mv', t'.pc⟩, L') ∧
        RegMove L L' σ σ' ∧ ∀ q, L' q ≠ L q → L' q = none → q = reg tr.cpu .rdi ∧ (f = .free ∨ f = .realloc) := by
    intro L' heff' hnn hrm hgone
    refine ⟨t', L', hth', ⟨tv, tv', hdata, rfl, rfl,
      ⟨⟨f, tv, tv', by rw [hpc]; exact ha, rfl, (single_set tv tv').symm, ?_, heff', fun p hn hs ↦ ?_⟩,
        fun f1 t1 ha1 ht1 p hs hn ↦ ?_, fun t1 t2 h1 h2 ↦ ?_⟩, hnn, fun f1 hf1 ↦ ?_⟩, hrm, hgone⟩
    · have hrt : retOf (tdata tv s.data.dmem) = retOf (tdata tr σ.mem) := by
        show Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt s.data.dmem (rspOf tr.cpu) 8).getD 0)) =
          Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt σ.mem (rspOf tr.cpu) 8).getD 0))
        rw [loadInt_congr' (d := σ.mem) (d' := s.data.dmem) fun j hj ↦ by
          (try rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?])
          exact (hsr _ (hfpV _ (.inl (inRange_ret _ stack hj)))).symm]
      exact ⟨hret.1, hret.2.1.trans hrt.symm, hret.2.2.1, hret.2.2.2.1, hret.2.2.2.2⟩
    · have hv : V p := by simpa [V, ExtHashMap.get?_eq_getElem?] using hs
      change mv'[p]? = s.data.dmem[p]?
      rw [hmv p hv, ← hsr p hv]
      exact hfr p (fun h ↦ hn ((hfpL p).mpr h)) (by rw [hsr p hv]; exact hs)
    · rw [hpc, ha] at ha1; cases ha1
      have ht1' : single tv 0 = some t1 := ht1
      simp only [single, ↓reduceIte, Option.some.injEq] at ht1'; subst ht1'
      have hv : V p := by simpa [V, ExtHashMap.get?_eq_getElem?] using hs
      change mv'[p]? = none at hn
      rw [hmv p hv] at hn
      have h := hkd f tr ha htr p (by rw [hsr p hv]; exact hs) hn
      refine ⟨(freedFp_live (m := tdata tr σ.mem) hrdi p).mpr h.1, ?_⟩
      show L' (reg tr.cpu .rdi) = none
      have hne : σ'.live (reg tr.cpu .rdi) ≠ σ.live (reg tr.cpu .rdi) := by
        rw [h.2]; intro e
        have h1 := h.1
        cases f <;> simp only [freedFp] at h1
        all_goals (obtain ⟨n, hn', _⟩ := h1; change σ.live (reg tr.cpu .rdi) = some n at hn'; rw [hn'] at e; cases e)
      rw [hrm.real _ hne, h.2]
    · have e1 : single tv 0 = some t1 := h1
      have e2 : single tv' 0 = some t2 := h2
      simp only [single, ↓reduceIte, Option.some.injEq] at e1 e2
      rw [← e1, ← e2]
      exact hkfs tr t' htr hth'
    · change ext s.pc = some f1 at hf1
      rw [hpc, ha] at hf1; cases hf1
      exact hok t' hth'
  cases f with
  | malloc | calloc =>
    have hn : 0 < (reg tr.cpu .rdi).toNat := by have := hreq.2; rwa [hreg] at this
    rcases heff with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact build L (.inl ⟨h1, rfl⟩) (fun _ h ↦ absurd rfl h) (RegMove.same h2) (fun _ h ↦ absurd rfl h)
    · have hbn : L (reg (tdata t' σ'.mem) .rax) = none := Classical.byContradiction fun h ↦ by
        have hv := hdom _ h
        have := (h1.2.1 _ (inRange_self_pos hn)).1
        rw [hsr _ hv] at this
        simp [ExtHashMap.get?_eq_getElem?, this] at hv
      have hLb : (fun q ↦ if q = reg (tdata t' σ'.mem) .rax then some (reg tr.cpu .rdi).toNat else L q)
          (reg (tdata t' σ'.mem) .rax) = some (reg tr.cpu .rdi).toNat := by simp
      refine build (fun q ↦ if q = reg (tdata t' σ'.mem) .rax then some (reg tr.cpu .rdi).toNat else L q)
        (.inr ⟨hfresh h1 hLb, fun q hq ↦ by
          have hq' : q ≠ reg (tdata t' σ'.mem) .rax := hq; simp [hq']⟩) (fun q hq ↦ ?_) (regMove_fresh hn h1 hbn h2)
        (fun q hq hq' ↦ ?_)
      · by_cases hqb : q = reg (tdata t' σ'.mem) .rax
        · subst hqb; exact .inr hbn
        · simp [hqb] at hq
      · by_cases hqb : q = reg (tdata t' σ'.mem) .rax
        · subst hqb; simp at hq'
        · simp [hqb] at hq
  | posixMemalign =>
    have hn : 0 < (reg tr.cpu .rdx).toNat := by have := hreq.2.1; rwa [hreg] at this
    rcases heff with ⟨h1, h2⟩ | ⟨b, h0, h1, h2, h3⟩
    · exact build L (.inl ⟨h1, rfl⟩) (fun _ h ↦ absurd rfl h) (RegMove.same h2) (fun _ h ↦ absurd rfl h)
    · have hbn : L b = none := Classical.byContradiction fun h ↦ by
        have hv := hdom _ h
        have := (h1.2.1 _ (inRange_self_pos hn)).1
        rw [hsr _ hv] at this
        simp [ExtHashMap.get?_eq_getElem?, this] at hv
      have hLb : (fun q ↦ if q = b then some (reg tr.cpu .rdx).toNat else L q) b = some (reg tr.cpu .rdx).toNat := by
        simp
      refine build (fun q ↦ if q = b then some (reg tr.cpu .rdx).toNat else L q)
        (.inr ⟨b, h0, hfresh h1 hLb, fun q hq ↦ by simp [hq], fun j hj ↦ ?_⟩) (fun q hq ↦ ?_)
        (regMove_fresh hn h1 hbn h2) (fun q hq hq' ↦ ?_)
      · rw [← h3 j hj]
        (try rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?])
        have hl : j < 8 := by rw [Int.toBytes_length] at hj; exact hj
        exact hmv _ (hfpV _ (.inr (inRange_add _ hl)))
      · by_cases hqb : q = b
        · subst hqb; exact .inr hbn
        · simp [hqb] at hq
      · by_cases hqb : q = b
        · subst hqb; simp at hq'
        · simp [hqb] at hq
  | realloc =>
    obtain ⟨_, hn, m, hL, hm, hblk⟩ := hreq
    rw [hreg] at hn hL
    have hl := hreal _ _ hL
    rcases heff with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact build L (.inl ⟨h1, rfl⟩) (fun _ h ↦ absurd rfl h) (RegMove.same h2) (fun _ h ↦ absurd rfl h)
    · have hbn : L (reg (tdata t' σ'.mem) .rax) = none := Classical.byContradiction fun h ↦ by
        have hv := hdom _ h
        have := (h1.2.1 _ (inRange_self_pos hn)).1
        rw [hsr _ hv] at this
        simp [ExtHashMap.get?_eq_getElem?, this] at hv
      have hbr : reg (tdata t' σ'.mem) .rax ≠ reg tr.cpu .rdi := by
        intro he
        have hv : V (reg tr.cpu .rdi) := (hblk _ (by rw [hreg]; exact inRange_self_pos hm)).2
        have := (h1.2.1 _ (inRange_self_pos hn)).1
        rw [he, hsr _ hv] at this
        change (s.data.dmem.get? _).isSome = true at hv
        rw [ExtHashMap.get?_eq_getElem?, this] at hv; cases hv
      have hLb : (fun q ↦ if q = reg (tdata t' σ'.mem) .rax then some (reg tr.cpu .rsi).toNat
          else if q = reg tr.cpu .rdi then none else L q) (reg (tdata t' σ'.mem) .rax) =
          some (reg tr.cpu .rsi).toNat := by simp
      have hLr : (fun q ↦ if q = reg (tdata t' σ'.mem) .rax then some (reg tr.cpu .rsi).toNat
          else if q = reg tr.cpu .rdi then none else L q) (reg tr.cpu .rdi) = none := by simp [hbr.symm]
      refine build (fun q ↦ if q = reg (tdata t' σ'.mem) .rax then some (reg tr.cpu .rsi).toNat
          else if q = reg tr.cpu .rdi then none else L q)
        (.inr ⟨hfresh h1 hLb, hLr, fun q h1' h2' ↦ by
        have h1'' : q ≠ reg (tdata t' σ'.mem) .rax := h1'
        have h2'' : q ≠ reg tr.cpu .rdi := h2'
        simp [h1'', h2'']⟩)
        (fun q hq ↦ ?_) (regMove_realloc hbr hn hbn hL hl h1 h2 h3) (fun q hq hq' ↦ ?_)
      · by_cases hqb : q = reg (tdata t' σ'.mem) .rax
        · subst hqb; exact .inr hbn
        · by_cases hqr : q = reg tr.cpu .rdi
          · subst hqr; left; simp [hqb]
          · simp [hqb, hqr] at hq
      · by_cases hqb : q = reg (tdata t' σ'.mem) .rax
        · subst hqb; simp at hq'
        · by_cases hqr : q = reg tr.cpu .rdi
          · exact ⟨hqr, .inr rfl⟩
          · simp [hqb, hqr] at hq
  | free =>
    obtain ⟨_, m, hL, hm, hblk⟩ := hreq
    rw [hreg] at hL
    have hl := hreal _ _ hL
    rcases heff with ⟨h1, h2⟩ | ⟨n, h1, h2, h3⟩
    · exact build L (.inl ⟨h1, rfl⟩) (fun _ h ↦ absurd rfl h) (RegMove.same h2) (fun _ h ↦ absurd rfl h)
    · change σ.live (reg tr.cpu .rdi) = some n at h1
      rw [hl] at h1; cases h1
      refine build (fun q ↦ if q = reg tr.cpu .rdi then none else L q) (.inr ⟨m, hL, fun p hp ↦ ?_, rfl⟩)
        (fun q hq ↦ ?_) (regMove_free hL hl h3) (fun q hq _ ↦ ?_)
      · change mv'[p]? = none
        rw [hmv p (hfpV p (.inr ⟨m, hl, hp⟩))]; exact h2 p hp
      · by_cases hqr : q = reg tr.cpu .rdi
        · subst hqr; left; simp
        · simp [hqr] at hq
      · by_cases hqr : q = reg tr.cpu .rdi
        · exact ⟨hqr, .inl rfl⟩
        · simp [hqr] at hq

end

end X86.Conc
