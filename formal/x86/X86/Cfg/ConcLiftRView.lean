module

public import X86.Cfg.ConcLiftRAlloc

/-!
# A machine call of the allocator as a call of the task's run (`callR_of_call`)

A busy thread's successful allocator call on the machine, its run's memory the machine's on the run's domain, the
run's registry entries the machine's and in the run's domain, and the call meeting `ReqR`: the outcome on the run's
domain and on the bytes that were not data memory is a `callR` outcome of the run, whose registry moves as the
machine's (`RegMove`; `realloc` may resize its block in place, `regMove_resize`), and only the freed or moved entry of
the run changes among those it had.
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

/-! ## The registry's moves -/

section
variable {L : Reg} {σ σ' : CState}

theorem regMove_fresh {b : BitVec 64} {n : Nat} (hn : 0 < n) (hfb : FreshBlock σ σ' b n) (hbn : L b = none)
    (hkeep : ∀ q, q ≠ b → σ'.live q = σ.live q) : RegMove L (fun q ↦ if q = b then some n else L q) σ σ' := by
  obtain ⟨_, hbytes, hl, _, hlb⟩ := hfb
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
      exact ⟨hn, fun p hp ↦ ⟨(hbytes p hp).2, fun _ ↦ (hbytes p hp).1⟩, fun _ ↦ hnot⟩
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

/-- `realloc` resizing the run's block at `r` in place, from `m` bytes to `n`. -/
theorem regMove_resize {r : BitVec 64} {n m : Nat} (hn : 0 < n) (hL : L r = some m) (hl : σ.live r = some m)
    (hr' : σ'.live r = some n) (hkeep : ∀ q, q ≠ r → σ'.live q = σ.live q)
    (hbytes : ∀ x, InRange r n x → (σ'.mem[x]?).isSome ∧ (¬ InRange r m x → σ.mem[x]? = none)) :
    RegMove L (fun q ↦ if q = r then some n else L q) σ σ' := by
  have hsz : sizeAt L r = m := by simp [sizeAt, hL]
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, fun q k hq hk ↦ ?_, fun q q' hq hq' _ _ ↦ ?_, fun q hq hn' ↦ ?_,
    fun q hq ↦ ?_⟩
  · by_cases hqr : q = r
    · subst hqr; simp [hr']
    · exact absurd (hkeep q hqr) hq
  · by_cases hqr : q = r
    · subst hqr
      simp only [↓reduceIte] at hq ⊢
      refine ⟨hr'.symm, ?_⟩
      rw [hr', hl]; rw [hL] at hq; exact hq
    · simp [hqr] at hq
  · by_cases hqr : q = r
    · subst hqr; simp only [↓reduceIte, Option.some.injEq] at hk; subst hk
      exact ⟨hn, fun x hx ↦ by rw [hsz]; exact hbytes x hx, fun h ↦ by rw [hL] at h; cases h⟩
    · simp [hqr] at hq
  · by_cases hqr : q = r
    · by_cases hqr' : q' = r
      · rw [hqr, hqr']
      · simp [hqr'] at hq'
    · simp [hqr] at hq
  · by_cases hqr : q = r
    · subst hqr; simp at hn'
    · simp [hqr] at hq
  · by_cases hqr : q = r
    · subst hqr
      simp only [↓reduceIte]
      rw [hL]; intro h; rw [hr', hl] at hq; exact hq (by rw [h])
    · exact absurd (hkeep q hqr) hq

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
  obtain ⟨_, hbytes, hlv, _, hlb⟩ := hfb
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
      exact ⟨hn, fun p hp ↦ ⟨(hbytes p hp).2, fun _ ↦ (hbytes p hp).1⟩, fun _ ↦ hnot⟩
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

theorem eq_add_sub (r x : BitVec 64) : x = r + BitVec.ofNat 64 (x - r).toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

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
      ∀ q, L' q ≠ L q → L q ≠ none → q = reg tr.cpu .rdi ∧ (f = .free ∨ f = .realloc) := by
  obtain ⟨⟨f', t0, t', hf, ht0, hth, hret, heff, hfr, hra⟩, hkd, hkfs⟩ := hc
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
  have hmvn : ∀ p, σ.mem[p]? = none → mv'[p]? = σ'.mem[p]? := fun p hp ↦ getElem?_restrictTo_of (.inr hp)
  have hreal' : ∀ q n, (⟨s.data.dmem, single tv, L⟩ : CState).live q = some n → σ.live q = some n := hreal
  have hfresh : ∀ {b : BitVec 64} {n : Nat} {L' : Reg}, FreshBlock σ σ' b n → L' b = some n →
      FreshBlock ⟨s.data.dmem, single tv, L⟩ ⟨mv', single tv', L'⟩ b n := by
    intro b n L' hb hL'
    exact FreshBlock.tr hb hreal' (by rw [hb.2.2.2.2]; exact hL') hfs hmvn
  have hth' : σ'.threads k = some t' := by rw [hth]; simp [setThread]
  have build : ∀ L', AllocEffect f ⟨s.data.dmem, single tv, L⟩ ⟨mv', single tv', L'⟩ (tdata tv s.data.dmem)
      (tdata tv' mv') → RegMove L L' σ σ' →
      (∀ q, L' q ≠ L q → L q ≠ none → q = reg tr.cpu .rdi ∧ (f = .free ∨ f = .realloc)) →
      ∃ t' L', σ'.threads k = some t' ∧ callR stack ext (s, L) (⟨tdata t' mv', t'.pc⟩, L') ∧
        RegMove L L' σ σ' ∧ ∀ q, L' q ≠ L q → L q ≠ none → q = reg tr.cpu .rdi ∧ (f = .free ∨ f = .realloc) := by
    intro L' heff' hrm hgone
    refine ⟨t', L', hth', ⟨tv, tv', hdata, rfl, rfl,
      ⟨⟨f, tv, tv', by rw [hpc]; exact ha, rfl, (single_set tv tv').symm, ?_, heff', fun p hn hs ↦ ?_,
        fun p hp hnf ↦ ?_⟩, fun f1 t1 ha1 ht1 p hs hn ↦ ?_, fun t1 t2 h1 h2 ↦ ?_⟩, fun f1 hf1 ↦ ?_⟩, hrm,
      hgone⟩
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
    · have hv : V p := hfpV p (.inl (inRange_ret' _ stack hp))
      change mv'[p]? = s.data.dmem[p]?
      rw [hmv p hv, ← hsr p hv]
      exact hra p hp fun h ↦ hnf ((freedFp_live (m := tdata tr σ.mem) hrdi p).mpr h)
    · rw [hpc, ha] at ha1; cases ha1
      have ht1' : single tv 0 = some t1 := ht1
      simp only [single, ↓reduceIte, Option.some.injEq] at ht1'; subst ht1'
      have hv : V p := by simpa [V, ExtHashMap.get?_eq_getElem?] using hs
      change mv'[p]? = none at hn
      rw [hmv p hv] at hn
      have h := hkd f tr ha htr p (by rw [hsr p hv]; exact hs) hn
      exact ⟨(freedFp_live (m := tdata tr σ.mem) hrdi p).mpr h.1, hrm.chg _ h.2⟩
    · have e1 : single tv 0 = some t1 := h1
      have e2 : single tv' 0 = some t2 := h2
      simp only [single, ↓reduceIte, Option.some.injEq] at e1 e2
      rw [← e1, ← e2]
      exact hkfs tr t' htr hth'
    · change ext s.pc = some f1 at hf1
      rw [hpc, ha] at hf1; cases hf1
      exact hok t' hth'
  have hnew : ∀ {b : BitVec 64} {n : Nat}, 0 < n → FreshBlock σ σ' b n → L b = none := fun hn hb ↦
    Classical.byContradiction fun h ↦ by
      have hv := hdom _ h
      have := (hb.2.1 _ (inRange_self_pos hn)).1
      rw [hsr _ hv] at this
      simp [ExtHashMap.get?_eq_getElem?, this] at hv
  have hadd : ∀ {b : BitVec 64} {n : Nat}, L b = none →
      ∀ q, (fun q ↦ if q = b then some n else L q) q ≠ L q → L q ≠ none →
        q = reg tr.cpu .rdi ∧ (f = .free ∨ f = .realloc) := by
    intro b n hbn q hq hq'
    by_cases hqb : q = b
    · subst hqb; exact absurd hbn hq'
    · simp [hqb] at hq
  cases f with
  | malloc =>
    have hn : 0 < (reg tr.cpu .rdi).toNat := by have := hreq.2; rwa [hreg] at this
    rcases heff with ⟨h1, h2⟩ | ⟨h1, hal, h2⟩
    · exact build L (.inl ⟨h1, rfl⟩) (RegMove.same h2) (fun _ h ↦ absurd rfl h)
    · have hbn := hnew hn h1
      let L' : Reg := fun q ↦ if q = reg (tdata t' σ'.mem) .rax then some (reg tr.cpu .rdi).toNat else L q
      have hLb : L' (reg (tdata t' σ'.mem) .rax) = some (reg tr.cpu .rdi).toNat := by simp [L']
      refine build L' (.inr ⟨hfresh h1 hLb, hal, fun q hq ↦ by
          have hq' : q ≠ reg (tdata t' σ'.mem) .rax := hq; simp [L', hq']⟩)
        (regMove_fresh hn h1 hbn h2) (hadd hbn)
  | calloc =>
    have hn : 0 < (reg tr.cpu .rdi).toNat * (reg tr.cpu .rsi).toNat := by have := hreq.2; rwa [hreg, hreg] at this
    rcases heff with ⟨h1, h2⟩ | ⟨hlt, h1, hz, hal, h2⟩
    · exact build L (.inl ⟨h1, rfl⟩) (RegMove.same h2) (fun _ h ↦ absurd rfl h)
    · have hbn := hnew hn h1
      let L' : Reg := fun q ↦ if q = reg (tdata t' σ'.mem) .rax then
          some ((reg tr.cpu .rdi).toNat * (reg tr.cpu .rsi).toNat) else L q
      have hLb : L' (reg (tdata t' σ'.mem) .rax) = some ((reg tr.cpu .rdi).toNat * (reg tr.cpu .rsi).toNat) := by
        simp [L']
      refine build L' (.inr ⟨hlt, hfresh h1 hLb, fun p hp ↦ ?_, hal, fun q hq ↦ by
          have hq' : q ≠ reg (tdata t' σ'.mem) .rax := hq; simp [L', hq']⟩)
        (regMove_fresh hn h1 hbn h2) (hadd hbn)
      show mv'[p]? = some 0
      rw [hmvn p (h1.2.1 p hp).1]; exact hz p hp
  | posixMemalign =>
    have hn : 0 < (reg tr.cpu .rdx).toNat := by have := hreq.2.1; rwa [hreg] at this
    rcases heff with ⟨h1, h2⟩ | ⟨b, h0, h1, hal, h2, h3⟩
    · exact build L (.inl ⟨h1, rfl⟩) (RegMove.same h2) (fun _ h ↦ absurd rfl h)
    · have hbn := hnew hn h1
      let L' : Reg := fun q ↦ if q = b then some (reg tr.cpu .rdx).toNat else L q
      have hLb : L' b = some (reg tr.cpu .rdx).toNat := by simp [L']
      refine build L' (.inr ⟨b, h0, hfresh h1 hLb, hal, fun q hq ↦ by simp [L', hq], fun j hj ↦ ?_⟩)
        (regMove_fresh hn h1 hbn h2) (hadd hbn)
      rw [← h3 j hj]
      (try rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?])
      have hl : j < 8 := by rw [Int.toBytes_length] at hj; exact hj
      exact hmv _ (hfpV _ (.inr (inRange_add _ hl)))
  | realloc =>
    obtain ⟨_, hn, m, hL, hm, hblk⟩ := hreq
    rw [hreg] at hn hL
    have hl := hreal _ _ hL
    have hsz : sizeAt σ.live (reg tr.cpu .rdi) = m := by simp [sizeAt, hl]
    have hszL : sizeAt L (reg tr.cpu .rdi) = m := by simp [sizeAt, hL]
    have hold : ∀ x, InRange (reg tr.cpu .rdi) m x → V x := fun x hx ↦ (hblk x (by rw [hreg]; exact hx)).2
    rcases heff with ⟨h1, h2⟩ | ⟨h1, h3⟩
    · exact build L (.inl ⟨h1, rfl⟩) (RegMove.same h2) (fun _ h ↦ absurd rfl h)
    · change Moved σ σ' (reg tr.cpu .rdi) (sizeAt σ.live (reg tr.cpu .rdi)) (reg (tdata t' σ'.mem) .rax)
        (reg tr.cpu .rsi).toNat at h1
      rw [hsz] at h1
      have hmoved : ∀ L' : Reg, L' (reg (tdata t' σ'.mem) .rax) = σ'.live (reg (tdata t' σ'.mem) .rax) →
          L' (reg tr.cpu .rdi) = σ'.live (reg tr.cpu .rdi) →
          Moved ⟨s.data.dmem, single tv, L⟩ ⟨mv', single tv', L'⟩ (reg tr.cpu .rdi) m (reg (tdata t' σ'.mem) .rax)
            (reg tr.cpu .rsi).toNat := fun L' hla hlp ↦
        Moved.tr h1 hreal' hla hlp (fun x hx ↦ (hsr x (hold x hx)).symm) hfs
          fun x hx ↦ hx.elim (fun h ↦ hmv x (hold x h)) (hmvn x)
      obtain ⟨-, hcp, -, hcase⟩ := h1
      rcases hcase with ⟨hpa, hnw, hlv, hg⟩ | ⟨hbr, hfb, hlv⟩
      · -- resized in place
        have hbytes : ∀ x, InRange (reg tr.cpu .rdi) (reg tr.cpu .rsi).toNat x → (σ'.mem[x]?).isSome ∧
            (¬ InRange (reg tr.cpu .rdi) m x → σ.mem[x]? = none) := by
          intro x hx
          by_cases hxm : InRange (reg tr.cpu .rdi) m x
          · refine ⟨?_, fun h ↦ absurd hxm h⟩
            have e := eq_add_sub (reg tr.cpu .rdi) x
            have hc := hcp (x - reg tr.cpu .rdi).toNat (Nat.lt_min.mpr ⟨hxm, hx⟩)
            rw [hpa, ← e] at hc
            rw [hc, hsr x (hold x hxm), ← ExtHashMap.get?_eq_getElem?]
            exact hold x hxm
          · exact ⟨(hg x hx hxm).2, fun _ ↦ (hg x hx hxm).1⟩
        have hkeep : ∀ q, q ≠ reg tr.cpu .rdi → σ'.live q = σ.live q := fun q hq ↦ h3 q (by rw [hpa]; exact hq) hq
        have hlv' : σ'.live (reg tr.cpu .rdi) = some (reg tr.cpu .rsi).toNat := hlv
        let L' : Reg := fun q ↦ if q = reg tr.cpu .rdi then some (reg tr.cpu .rsi).toNat else L q
        have hmv' := hmoved L' (by rw [hpa]; simp [L', hlv']) (by simp [L', hlv'])
        rw [← hszL] at hmv'
        refine build L' (.inr ⟨hmv', fun q h1' h2' ↦ ?_⟩)
          (regMove_resize hn hL hl hlv' hkeep hbytes) (fun q hq _ ↦ ?_)
        · have h2'' : q ≠ reg tr.cpu .rdi := h2'
          simp [L', h2'']
        · by_cases hqr : q = reg tr.cpu .rdi
          · exact ⟨hqr, .inr rfl⟩
          · simp [L', hqr] at hq
      · -- moved to a fresh block
        have hbn : L (reg (tdata t' σ'.mem) .rax) = none := hnew hn hfb
        have hlb : σ'.live (reg (tdata t' σ'.mem) .rax) = some (reg tr.cpu .rsi).toNat := hfb.2.2.2.2
        let L' : Reg := fun q ↦ if q = reg (tdata t' σ'.mem) .rax then some (reg tr.cpu .rsi).toNat
          else if q = reg tr.cpu .rdi then none else L q
        have hLb : L' (reg (tdata t' σ'.mem) .rax) = σ'.live (reg (tdata t' σ'.mem) .rax) := by simp [L', hlb]
        have hLr : L' (reg tr.cpu .rdi) = σ'.live (reg tr.cpu .rdi) := by simp [L', Ne.symm hbr, hlv]
        have hmv' := hmoved L' hLb hLr
        rw [← hszL] at hmv'
        refine build L' (.inr ⟨hmv', fun q h1' h2' ↦ by
          have h1'' : q ≠ reg (tdata t' σ'.mem) .rax := h1'
          have h2'' : q ≠ reg tr.cpu .rdi := h2'
          simp [L', h1'', h2'']⟩)
          (regMove_realloc hbr hn hbn hL hl hfb hlv fun q h1 h2 ↦ h3 q h1 h2) (fun q hq hq' ↦ ?_)
        · by_cases hqb : q = reg (tdata t' σ'.mem) .rax
          · subst hqb; exact absurd hbn hq'
          · by_cases hqr : q = reg tr.cpu .rdi
            · exact ⟨hqr, .inr rfl⟩
            · simp [L', hqb, hqr] at hq
  | free =>
    obtain ⟨_, m, hL, hm, hblk⟩ := hreq
    rw [hreg] at hL
    have hl := hreal _ _ hL
    rcases heff with ⟨h1, h2⟩ | ⟨n, h1, h2, h3⟩
    · exact build L (.inl ⟨h1, rfl⟩) (RegMove.same h2) (fun _ h ↦ absurd rfl h)
    · change σ.live (reg tr.cpu .rdi) = some n at h1
      rw [hl] at h1; cases h1
      refine build (fun q ↦ if q = reg tr.cpu .rdi then none else L q) (.inr ⟨m, hL, fun p hp ↦ ?_, rfl⟩)
        (regMove_free hL hl h3) (fun q hq _ ↦ ?_)
      · change mv'[p]? = none
        rw [hmv p (hfpV p (.inr ⟨m, hl, hp⟩))]; exact h2 p hp
      · by_cases hqr : q = reg tr.cpu .rdi
        · exact ⟨hqr, .inl rfl⟩
        · simp [hqr] at hq

end

end X86.Conc
