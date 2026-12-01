module

public import X86.Cfg.ConcLiftRPoolIdle

/-!
# The lifting theorem for allocating families (`dispatchLiftR`), and `dispatch` on x86-TSO

`PoolCode2R` (the two-phase machine reaches `dispatch`'s return, tasks allocating) and the tasks' contracts with their
registry carried (`TaskSpecsSR`) give `dispatch`'s contract on the disciplined SC machine, its return reached or Abort
(`ConcDispatchR`), and so, by `tsoReduction3`, on x86-TSO (`tsoDispatchR`).

The proof (`lift_mainR`) is `lift_mainD`'s simulation with `RelR`: an outer induction on the two-phase machine's run,
and inside each of its steps an induction over the runs of the tasks in progress (`funEv`). A returned run ends
(`finishR`), a thread at the task's entry starts one (`startR`), both on the two-phase machine alone; otherwise every
enabled real thread's disciplined step is a step of its task's run (`stutterR` at an instruction, `allocR` at an
allocator call, where Abort ends the run in the goal, the two-phase machine standing still) or the same step as the
two-phase machine's (`poolLockedR`, `poolUnlockedR`, `poolExtR`).

**Open.** The pool's obligation for the ingested pool code (`dispatch`, its drain, the worker loop) is not proved
yet (`pool-ingest-notes.md`'s plan).
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

section
variable [Host] {stack : Nat} {ext : Int64 → Option AllocFn}
  {errno : BitVec 64 → BitVec 64 → Prop} {F : TaskFamily} {R0 : MachineData → Reg}

/-- **At `dispatch`'s entry** the machines are related, no task in progress. -/
theorem relR_init (σ : CState) (t : Thread) (g : Ghost)
    (hu : ∀ p k, σ.mem.get? p = none → g.own p ≠ .thread k) (hz : HasAlloc ext → ∀ q, σ.live q ≠ some 0)
    (he : ∀ q, (F.ro (dstate σ t) q ∨ F.out 0 F.n (dstate σ t) q) → (σ.mem.get? q).isSome →
      σ.live q = R0 (dstate σ t) q) :
    RelR stack ext errno F (dstate σ t) R0 ((σ, g), fun _ ↦ false) σ g (fun _ ↦ none) 0 :=
  ⟨fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ h ↦ (by cases h), fun _ _ _ ↦ rfl, fun _ ↦ .inl rfl,
    fun _ ↦ .inl rfl, rfl, fun _ _ _ ↦ rfl, fun _ h ↦ (by cases h), fun _ _ h ↦ (by cases h), hu, hz, fun _ _ _ _ h ↦
        (by cases h),
    fun r h1 h2 ↦ ⟨h2, he r h1 h2⟩, fun _ _ h ↦ (by cases h),
    fun _ _ h ↦ (by cases h), fun _ _ h ↦ (by cases h)⟩

/-- With no busy thread the real ghost is the two-phase one, but at bytes that are not data memory, which it may
free. -/
theorem RelR.own_idle {m0 : MachineData} {x : DState} {σr : CState} {gr : Ghost} {pf : Nat → Option PendRun}
    {N : Nat} (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) (hpf : ∀ j, pf j = none) (p : BitVec 64) :
    gr.own p = x.1.2.own p ∨ (x.1.1.mem.get? p = none ∧ gr.own p = .free) := by
  rcases hrel.own p with e | ⟨hx, -, h3 | ⟨j, q, hq, -⟩⟩
  · exact .inl e
  · exact .inr ⟨hx, h3⟩
  · rw [hpf j] at hq; cases hq

/-- **The goal**: with no busy thread the machines agree up to the threads' memory field. -/
theorem goal_ofR {P : PoolModel} {D : Nat} {σ : CState} {i : Nat} {t : Thread} {m0 : MachineData} {x : DState}
    {σr : CState} {gr : Ghost} {pf : Nat → Option PendRun} {N : Nat} (hN : InvNorm P)
    (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) (hnb : ∀ j, x.2 j = false)
    {Q : CState → Ghost → Prop} (hQN : QNorm Q) (hQ : Q x.1.1 x.1.2)
    (hg : DispatchPostA P F D σ i t x.1.1) : DispatchPostA P F D σ i t σr ∧ Q σr gr := by
  have hpf : ∀ j, pf j = none := fun j ↦ by
    have := hrel.busy j; rw [hnb j] at this
    cases h : pf j with
    | none => rfl
    | some _ => rw [h] at this; cases this
  have hmem : σr.mem = x.1.1.mem := mem_ext fun p ↦
    hrel.out p (fun j q hq ↦ by rw [hpf j] at hq; cases hq) fun j q hq ↦ by rw [hpf j] at hq; cases hq
  have hlive : σr.live = x.1.1.live := funext fun r ↦ by
    rcases hrel.live r with e | ⟨j, q, hq, _⟩
    · exact e
    · rw [hpf j] at hq; cases hq
  have hthr : ∀ j, normT (σr.threads j) = normT (x.1.1.threads j) := fun j ↦ hrel.thr j (hpf j)
  obtain ⟨hinv, huses⟩ := hN x.1.1 σr hmem hlive hthr
  refine ⟨?_, hQN x.1.1 σr x.1.2 gr hmem hlive hthr hrel.dirty (hrel.own_idle hpf) hQ⟩
  obtain ⟨t', ht', hst, hpc, hrsp, hcs, hdf, hI, hJ, hL, hfr⟩ := hg
  have hi := hthr i
  rw [ht'] at hi
  cases hti : σr.threads i with
  | none => rw [hti] at hi; cases hi
  | some t'' =>
    rw [hti] at hi
    obtain ⟨hcpu, hpc', hst', _⟩ := normT_eq hi x.1.1.mem
    have hreg : t''.cpu.regs = t'.cpu.regs := by have e := congrArg MachineData.regs hcpu; exact e
    have hdf' : t''.cpu.df = t'.cpu.df := by have e := congrArg MachineData.df hcpu; exact e
    refine ⟨t'', hti, by rw [hst']; exact hst, by rw [hpc']; exact hpc, ?_, fun r hr ↦ ?_, by rw [hdf']; exact hdf,
      hinv hI, ?_, by rw [hlive]; exact hL, fun p hp hno ↦ ?_⟩
    · show t''.cpu.regs.get64 .rsp = _; rw [hreg]; exact hrsp
    · rw [hreg]; exact hcs r hr
    · have : dstate σr t'' = dstate x.1.1 t' := by
        show ({ t''.cpu with dmem := σr.mem } : MachineData) = { t'.cpu with dmem := x.1.1.mem }
        rw [hmem]; exact hcpu
      rw [this]; exact hJ
    · rw [hmem]
      refine hfr p hp fun h ↦ hno ?_
      rcases h with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr ((huses p).mpr h)))

/-- **Abort carries over**: a thread aborted on the two-phase machine is aborted on the real one (a task in progress
runs on both). -/
theorem RelR.aborted {m0 : MachineData} {x : DState} {σr : CState} {gr : Ghost} {pf : Nat → Option PendRun}
    {N : Nat} (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) (h : Aborted x.1.1) : Aborted σr := by
  obtain ⟨k, ta, hta, hab⟩ := h
  cases hk : pf k with
  | none =>
    have hn := hrel.thr k hk
    rw [hta] at hn
    cases htr : σr.threads k with
    | none => rw [htr] at hn; cases hn
    | some tr =>
      rw [htr] at hn
      exact ⟨k, tr, htr, by rw [(normT_eq hn ∅).2.2.1]; exact hab⟩
  | some q =>
    obtain ⟨ta', _, hp⟩ := hrel.pend k q hk
    rw [hp.hta] at hta; cases hta
    rw [hp.run] at hab; cases hab

omit [Host] in
/-- **The lift's goal**: `dispatch`'s return with the ghost in `Q`, no zero-sized block when tasks may allocate, or
Abort. -/
abbrev GoalRZ (ext : Int64 → Option AllocFn) (P : PoolModel) (Q : CState → Ghost → Prop) (F : TaskFamily) (D : Nat)
    (σ : CState) (i : Nat) (t : Thread) (y : CState × Ghost) : Prop :=
  (DispatchPostA P F D σ i t y.1 ∧ Q y.1 y.2 ∧ (HasAlloc ext → ∀ q, y.1.live q ≠ some 0)) ∨ Aborted y.1

/-- **The simulation**. -/
theorem lift_mainR {P : PoolModel} {O : Oracle} {D : Nat} (hK : KrakenFrame) (hDm : KrakenSameDom)
    (hS : KrakenStores) (hX : ExtTraps O) (hKR : KeepsRunning O) (hN : InvNorm P)
    (hAI : AllocInA O stack ext errno) (hT : TaskSpecsSR stack ext R0 F) (hTD : TileDisjoint F) {σ : CState} {i : Nat}
    {t : Thread} (hpre : DispatchPre P F D σ i t) {Q : CState → Ghost → Prop} (hQN : QNorm Q) :
    ∀ x, Eventually (astepR O errno F (dstate σ t) (poolU P F D σ t))
      (fun x ↦ (DispatchPostA P F D σ i t x.1.1 ∧ Q x.1.1 x.1.2 ∧ ∀ j, x.2 j = false) ∨ Aborted x.1.1) x →
      ∀ pf N σr gr, RelR stack ext errno F (dstate σ t) R0 x σr gr pf N →
        DEventually3 O (GoalRZ ext P Q F D σ i t) (σr, gr) := by
  have hd : F.dpre (dstate σ t) := hpre.dpre
  have hU : ∀ p, F.ro (dstate σ t) p → ¬ poolU P F D σ t p := fun _ hro hu ↦ hu.2 hro
  intro x hx
  induction hx with
  | done x hg =>
    intro pf N σr gr hrel
    rcases hg with hg | hg
    · obtain ⟨h1, h2⟩ := goal_ofR hN hrel hg.2.2 hQN hg.2.1 hg.1
      exact .done _ (.inl ⟨h1, h2, hrel.nozero⟩)
    · exact .done _ (.inr (hrel.aborted hg))
  | step x mid hstep _ ih =>
  intro pf N σr gr hrel
  refine funEv (step := pstepR stack ext F (dstate σ t)) (Q := pQR F)
    (fun pf ↦ ∀ σr gr, RelR stack ext errno F (dstate σ t) R0 x σr gr pf N →
      DEventually3 O (GoalRZ ext P Q F D σ i t) (σr, gr))
    ?_ N pf hrel.bound
    (fun k q hq ↦ by obtain ⟨_, _, hp⟩ := hrel.pend k q hq; exact hp.ev) σr gr hrel
  intro pf _ hst σr gr hrel
  by_cases hdone : ∃ k q, pf k = some q ∧ pQR F q
  · obtain ⟨k, q, hk, hq⟩ := hdone
    obtain ⟨ta, _, hp⟩ := hrel.pend k q hk
    have hb : x.2 k = true := by rw [hrel.busy, hk]; rfl
    obtain ⟨x', hx', hrel'⟩ := finishR hTD hd hrel hk hq fun ta' hta' ↦ by
      rw [hp.hta] at hta'; cases hta'
      exact ((hstep.2 k ⟨ta, hp.hta, hp.run⟩) ta hp.hta hp.run).1 hb
    exact ih x' hx' _ _ σr gr hrel'
  by_cases hstart : ∃ k ta, pf k = none ∧ x.1.1.threads k = some ta ∧ ta.status = .run ∧ ta.pc = F.fn
  · obtain ⟨k, ta, hk, hta, hrun, hpc⟩ := hstart
    have hb : x.2 k = false := by rw [hrel.busy, hk]; rfl
    have hsd := ((hstep.2 k ⟨ta, hta, hrun⟩) ta hta hrun).2.1 hb hpc
    obtain ⟨x', _, hx', hrel', -⟩ := startR hT hTD hd hrel hk hta hrun hpc hsd.1 hsd.2.1 hsd.2.2
    exact ih x' hx' _ _ σr gr hrel'
  have hnd : ∀ k q, pf k = some q → ¬ pQR F q := fun k q hk hq ↦ hdone ⟨k, q, hk, hq⟩
  refine .step (σr, gr)
    (DEventually3 O (GoalRZ ext P Q F D σ i t))
    ⟨?_, fun k hen ↦ ?_⟩ fun _ h ↦ h
  · obtain ⟨j, ta, hta, hrun⟩ := hstep.1
    cases hpj : pf j with
    | none =>
      have hn := hrel.thr j hpj
      rw [hta] at hn
      cases htr : σr.threads j with
      | none => rw [htr] at hn; cases hn
      | some tr =>
        rw [htr] at hn
        exact ⟨j, tr, htr, by rw [(normT_eq hn ∅).2.2.1]; exact hrun⟩
    | some q =>
      obtain ⟨_, tr, hp⟩ := hrel.pend j q hpj
      exact ⟨j, tr, hp.htr, hp.status_eq⟩
  cases hpk : pf k with
  | some q =>
    rcases hst k q hpk with hq | ⟨_, hs, hm⟩
    · exact absurd hq (hnd k q hpk)
    obtain ⟨_, tr0, hp⟩ := hrel.pend k q hpk
    unfold pstepR stepRA at hs
    cases hf : ext q.2.1.pc with
    | none =>
      rw [hf] at hs
      obtain ⟨hst', hw⟩ := hs
      refine ⟨fun tr htr _ ↦ ?_, fun tr htr _ hext ↦ ?_⟩
      · obtain ⟨hne, h1⟩ := stutterR hK hDm hS hX hTD hd hrel hpk htr hst' hw
        refine ⟨fun he ↦ absurd he hne, fun _ _ ↦ step1_imp h1 ?_, fun _ _ ↦ step1_imp h1 ?_⟩
        · rintro s' ⟨hw', -, y, hy, hrel'⟩
          refine ⟨fun p hp ↦ .inl (hw' p ?_), gr, ⟨fun p h ↦ absurd rfl h, by rw [hrel.dirty]; exact hrel.clean k q hpk,
            fun _ _ ↦ rfl⟩, (hm y hy).2 _ _ (hrel' (hm y hy).1)⟩
          rwa [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]
        · rintro s' ⟨-, hoe, y, hy, hrel'⟩
          refine ⟨.inl hoe, ?_⟩
          rw [setDirty_owned hoe]
          exact (hm y hy).2 _ _ (hrel' (hm y hy).1)
      · exact absurd hext (stutterR hK hDm hS hX hTD hd hrel hpk htr hst' hw).1
    | some f =>
      rw [hf] at hs
      obtain ⟨hreq, hall⟩ := hs
      refine ⟨fun tr htr _ ↦ ?_, fun tr htr _ _ ↦ ?_⟩
      · obtain ⟨hext, -, hex, hout⟩ := allocR hAI hTD hd hrel hpk htr hf hreq hall
        refine ⟨fun _ ↦ ⟨hex, fun σr' hc ↦ ?_⟩, fun hn ↦ absurd hext hn, fun hn ↦ absurd hext hn⟩
        obtain ⟨hchg, hab | ⟨g', hof, y, hy, hrel'⟩⟩ := hout σr' hc
        · refine ⟨hchg, gr, ⟨fun p h ↦ (h rfl).elim, ?_, fun _ _ ↦ rfl⟩, .done _ (.inr hab)⟩
          rw [hrel.dirty]; exact hrel.clean k q hpk
        · exact ⟨hchg, g', hof, (hm y hy).2 _ _ (hrel' (hm y hy).1)⟩
      · exact (allocR hAI hTD hd hrel hpk htr hf hreq hall).2.1
  | none =>
    have hn := hrel.thr k hpk
    cases hta : x.1.1.threads k with
    | none =>
      obtain ⟨tr, htr, _⟩ := hen
      rw [htr, hta] at hn; cases hn
    | some ta =>
    rw [hta] at hn
    obtain ⟨d, hd'⟩ := normT_some hn
    have hrun' : ta.status = .run := by
      obtain ⟨tr, htr, hr⟩ := hen
      rw [hd'] at htr; cases htr; exact hr
    have hb : x.2 k = false := by rw [hrel.busy, hpk]; rfl
    have hfn : ta.pc ≠ F.fn := fun h ↦ hstart ⟨k, ta, hpk, hta, hrun', h⟩
    obtain ⟨hloc, hdx⟩ := ((hstep.2 k ⟨ta, hta, hrun'⟩) ta hta hrun').2.2 hb hfn
    obtain ⟨hdE, hdL, hdU⟩ := hdx ta hta hrun'
    have hQ : ∀ x', mid x' → ∀ σr' gr', RelR stack ext errno F (dstate σ t) R0 x' σr' gr' pf N →
        DEventually3 O (GoalRZ ext P Q F D σ i t) (σr', gr') :=
      fun x' hx' σr' gr' hr ↦ ih x' hx' pf N σr' gr' hr
    have hidle : (∀ j, x.2 j = false) → ∀ j, pf j = none := fun h j ↦ by
      have := hrel.busy j
      rw [h j] at this
      cases hp : pf j with
      | none => rfl
      | some _ => rw [hp] at this; cases this
    refine ⟨fun tr htr _ ↦ ?_, fun tr htr _ hext ↦ ?_⟩
    · rw [hd'] at htr; cases htr
      refine ⟨fun he ↦ ?_, fun hne hlk ↦ poolLockedR (d := d) hrel hpk hU hQ (hdL hne hlk),
        fun hne hlk ↦ poolUnlockedR (d := d) hS hrel hpk hU hQ (hdU hne hlk)⟩
      rcases hloc he with hl | ⟨hid, hl⟩
      · exact (poolExtR hKR hrel hpk hU hQ hl (hdE he).2).1
      · exact (poolExtR0 hrel (hidle hid) hU hQ hl (hdE he).2).1
    · rw [hd'] at htr; cases htr
      rcases hloc hext with hl | ⟨hid, hl⟩
      · exact (poolExtR hKR hrel hpk hU hQ hl (hdE hext).2).2
      · exact (poolExtR0 hrel (hidle hid) hU hQ hl (hdE hext).2).2

end

variable [Host]

/-- **The lifting theorem for allocating families, the registry carried**, from Kraken's frame, domain and store
lemmas (proved). -/
theorem dispatchLiftR (P : PoolModel) (O : Oracle) (errno : BitVec 64 → BitVec 64 → Prop) (D stack : Nat)
    (ext : Int64 → Option AllocFn) : DispatchLiftR P O errno D stack ext := by
  intro F G R0 hok hX hKR hN hAI hT hTD hE Q hC σ i t g hpre hg
  have hev : Eventually (astepR O errno F (dstate σ t) (poolU P F D σ t))
      (fun x ↦ (DispatchPostA P F D σ i t x.1.1 ∧ True ∧ ∀ j, x.2 j = false) ∨ Aborted x.1.1) ((σ, g), fun _ ↦ false) :=
    eventually_weaken _ _ _ _ (fun _ h ↦ h.imp_left fun h ↦ ⟨h.1, trivial, h.2.2⟩) (hC σ i t g hpre hg)
  obtain ⟨hu, hz, he⟩ := hE σ t g hg
  exact eventually_weaken _ _ _ _ (fun _ h ↦ h.imp_left And.left) (lift_mainR krakenFrame krakenSameDom
    (krakenStores hok) hX hKR hN hAI hT hTD hpre (Q := fun _ _ ↦ True) (fun _ _ _ _ _ _ _ _ _ h ↦ h) _ hev
    (fun _ ↦ none) 0 σ g (relR_init σ t g hu (fun _ ↦ hz) he))

/-- **The lifting theorem, no zero-sized block asked of families that do not allocate**: `dispatchLiftR` from `EntryRX`,
the real registry's `RelR.nozero` at the return. -/
theorem dispatchLiftRZ {P : PoolModel} {O : Oracle} {errno : BitVec 64 → BitVec 64 → Prop} {D stack : Nat}
    {ext : Int64 → Option AllocFn} {F : TaskFamily} {G : CState → Thread → Ghost → Prop} {R0 : MachineData → Reg}
    (hok : ProgStoresOk) (hX : ExtTraps O) (hKR : KeepsRunning O) (hN : InvNorm P) (hAI : AllocInA O stack ext errno)
    (hT : TaskSpecsSR stack ext R0 F) (hTD : TileDisjoint F) (hE : EntryRX ext F R0 G) {Q : CState → Ghost → Prop}
    (hQN : QNorm Q) (hC : PoolCode2R P O errno D F G Q) {σ : CState} {i : Nat} {t : Thread} {g : Ghost}
    (hpre : DispatchPre P F D σ i t) (hg : G σ t g) : DEventually3 O (GoalRZ ext P Q F D σ i t) (σ, g) := by
  obtain ⟨hu, hz, he⟩ := hE σ t g hg
  exact lift_mainR krakenFrame krakenSameDom (krakenStores hok) hX hKR hN hAI hT hTD hpre hQN _ (hC σ i t g hpre hg)
    (fun _ ↦ none) 0 σ g (relR_init σ t g hu hz he)

/-- **`dispatch` on x86-TSO, tasks allocating**: from the pool's code on the two-phase machine, every schedule of the
TSO machine from `dispatch`'s entry reaches a state coupled to an SC replay passing through `dispatch`'s return or
Abort. -/
theorem tsoDispatchR {P : PoolModel} {O : Oracle} {errno : BitVec 64 → BitVec 64 → Prop} {D stack : Nat}
    {ext : Int64 → Option AllocFn} {F : TaskFamily} {G : CState → Thread → Ghost → Prop} {R0 : MachineData → Reg}
    (hok : ProgStoresOk) (hX : ExtTraps O) (hKR : KeepsRunning O) (hN : InvNorm P) (hAI : AllocInA O stack ext errno)
    (hT : TaskSpecsSR stack ext R0 F) (hTD : TileDisjoint F) (hE : EntryR F R0 G) {Q : CState → Ghost → Prop}
    (hC : PoolCode2R P O errno D F G Q) {σ : CState} {i : Nat} {t : Thread}
    {g : Ghost} (hpre : DispatchPre P F D σ i t) (hg : G σ t g) :
    TEventually O (TsoGoal3 O (fun σ' ↦ DispatchPostA P F D σ i t σ' ∨ Aborted σ')) σ.toT :=
  tsoReduction3 hKR krakenFrame krakenFrameConv krakenKeeps (krakenStores hok) _ σ g
    (dispatchLiftR P O errno D stack ext F G R0 hok hX hKR hN hAI hT hTD hE Q hC σ i t g hpre hg)

end

end X86.Conc
