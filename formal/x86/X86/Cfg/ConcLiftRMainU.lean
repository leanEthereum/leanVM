module

public import X86.Cfg.ConcLiftRMain
public import X86.Cfg.UntilKit

/-!
# The lifting theorem in Until form, the registry kept by tasks that do not allocate

`PoolCode2RU`: `PoolCode2R` in Until form, every step of the two-phase machine from a state of `I2 σ t`.
`lift_mainRU`: `lift_mainR` in Until form, every real step from a state related to a step state of the two-phase
derivation (so in `Ir` by `hIr`); its goal (`GoalRL`) also keeps the real registry `L` when tasks do not allocate:
the real machine changes the registry only at an allocator call of a task, and a pool call moves it as the two-phase
one (`SameMoveA`, `SameMove3`), which the pool's steps keep (`PoolStepA`). `dispatchLiftRU`: from `PoolCode2RU`.
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

section
variable [Host] {stack : Nat} {ext : Int64 → Option AllocFn}
  {errno : BitVec 64 → BitVec 64 → Prop} {F : TaskFamily} {R0 : MachineData → Reg}

/-- **The pool's code in Until form**: `PoolCode2R`, every step from a state of `I2 σ t`. -/
def PoolCode2RU (P : PoolModel) (O : Oracle) (errno : BitVec 64 → BitVec 64 → Prop) (D : Nat) (F : TaskFamily)
    (G : CState → Thread → Ghost → Prop) (Q : CState → Ghost → Prop) (I2 : CState → Thread → DState → Prop) : Prop :=
  ∀ σ i t g, DispatchPre P F D σ i t → G σ t g →
    EventuallyU (astepR O errno F (dstate σ t) (poolU P F D σ t)) (I2 σ t)
      (fun x ↦ (DispatchPostA P F D σ i t x.1.1 ∧ Q x.1.1 x.1.2 ∧ ∀ j, x.2 j = false) ∨ Aborted x.1.1)
      ((σ, g), fun _ ↦ false)

omit [Host] in
/-- **The lift's goal, the registry `L` kept by tasks that do not allocate.** -/
abbrev GoalRL (ext : Int64 → Option AllocFn) (P : PoolModel) (Q : CState → Ghost → Prop) (F : TaskFamily) (D : Nat)
    (σ : CState) (i : Nat) (t : Thread) (L : BitVec 64 → Option Nat) (y : CState × Ghost) : Prop :=
  (DispatchPostA P F D σ i t y.1 ∧ Q y.1 y.2 ∧ (HasAlloc ext → ∀ q, y.1.live q ≠ some 0) ∧
    (¬ HasAlloc ext → y.1.live = L)) ∨ Aborted y.1

omit [Host] in
theorem sameMoveA_live {σ σ' σ2 σ2' : CState} (h : SameMoveA σ σ' σ2 σ2') (hl : σ'.live = σ.live) :
    σ2'.live = σ2.live := by
  funext q
  by_cases e : σ2.live q = σ.live q
  · rw [(h.1 q).1 e, hl, e]
  · exact ((h.1 q).2 e).1

/-- A pool call of a thread not in a task keeps the real registry, the two-phase one kept. -/
theorem ext_liveR {O : Oracle} {m0 : MachineData} {x : DState} {σr : CState} {gr : Ghost}
    {pf : Nat → Option PendRun} {N : Nat} (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) {k : Nat}
    (hk : pf k = none) {a : Int64} (hloc : LocalCallR O a x.1.1 x.1.2 k)
    (hex : ∀ σ', O.call a k x.1.1 σ' → σ'.live = x.1.1.live) {σr' : CState} (hc : O.call a k σr σr') :
    σr'.live = σr.live := by
  obtain ⟨σ', hc', hsm⟩ := (hloc σr (hrel.unseen hk)).2.1 σr' hc
  exact sameMoveA_live hsm (hex σ' hc')

/-- A pool call with no task in progress keeps the real registry, the two-phase one kept. -/
theorem ext_liveR0 {O : Oracle} {m0 : MachineData} {x : DState} {σr : CState} {gr : Ghost}
    {pf : Nat → Option PendRun} {N : Nat} (hrel : RelR stack ext errno F m0 R0 x σr gr pf N)
    (hid : ∀ j, pf j = none) {k : Nat} {a : Int64}
    (hloc : ∀ σ2, Unseen3 x.1.2 k x.1.1 σ2 → LocalCall3 O a σ2 x.1.2 k)
    (hex : ∀ σ', O.call a k x.1.1 σ' → σ'.live = x.1.1.live) {σr' : CState} (hc : O.call a k σr σr') :
    σr'.live = σr.live := by
  obtain ⟨σ', hc', hsm⟩ := (hloc x.1.1 (unseen3_refl _ _ _) σr (hrel.idle_unseen hid k)).2 σr' hc
  rw [hsm.1, hex σ' hc', hrel.idle_live hid]

/-- **The simulation in Until form.** -/
theorem lift_mainRU {P : PoolModel} {O : Oracle} {D : Nat} (hK : KrakenFrame) (hDm : KrakenSameDom)
    (hS : KrakenStores) (hX : ExtTraps O) (hKR : KeepsRunning O) (hN : InvNorm P)
    (hAI : AllocInA O stack ext errno) (hT : TaskSpecsSR stack ext R0 F) (hTD : TileDisjoint F) {σ : CState} {i : Nat}
    {t : Thread} (hpre : DispatchPre P F D σ i t) {Q : CState → Ghost → Prop} (hQN : QNorm Q)
    {I2 : DState → Prop} {Ir : CState × Ghost → Prop}
    (hIr : ∀ x pf N σr gr, I2 x → RelR stack ext errno F (dstate σ t) R0 x σr gr pf N → Ir (σr, gr))
    (L : BitVec 64 → Option Nat) :
    ∀ x, EventuallyU (astepR O errno F (dstate σ t) (poolU P F D σ t)) I2
      (fun x ↦ (DispatchPostA P F D σ i t x.1.1 ∧ Q x.1.1 x.1.2 ∧ ∀ j, x.2 j = false) ∨ Aborted x.1.1) x →
      ∀ pf N σr gr, RelR stack ext errno F (dstate σ t) R0 x σr gr pf N → (¬ HasAlloc ext → σr.live = L) →
        EventuallyU (dstep3 O) Ir (GoalRL ext P Q F D σ i t L) (σr, gr) := by
  have hd : F.dpre (dstate σ t) := hpre.dpre
  have hU : ∀ p, F.ro (dstate σ t) p → ¬ poolU P F D σ t p := fun _ hro hu ↦ hu.2 hro
  intro x hx
  induction hx with
  | done x hg =>
    intro pf N σr gr hrel hL
    rcases hg with hg | hg
    · obtain ⟨h1, h2⟩ := goal_ofR hN hrel hg.2.2 hQN hg.2.1 hg.1
      exact .done _ (.inl ⟨h1, h2, hrel.nozero, hL⟩)
    · exact .done _ (.inr (hrel.aborted hg))
  | step x mid hI2 hstep _ ih =>
  intro pf N σr gr hrel hL
  refine funEv (step := pstepR stack ext F (dstate σ t)) (Q := pQR F)
    (fun pf ↦ ∀ σr gr, RelR stack ext errno F (dstate σ t) R0 x σr gr pf N → (¬ HasAlloc ext → σr.live = L) →
      EventuallyU (dstep3 O) Ir (GoalRL ext P Q F D σ i t L) (σr, gr))
    ?_ N pf hrel.bound
    (fun k q hq ↦ by obtain ⟨_, _, hp⟩ := hrel.pend k q hq; exact hp.ev) σr gr hrel hL
  intro pf _ hst σr gr hrel hL
  by_cases hdone : ∃ k q, pf k = some q ∧ pQR F q
  · obtain ⟨k, q, hk, hq⟩ := hdone
    obtain ⟨ta, _, hp⟩ := hrel.pend k q hk
    have hb : x.2 k = true := by rw [hrel.busy, hk]; rfl
    obtain ⟨x', hx', hrel'⟩ := finishR hTD hd hrel hk hq fun ta' hta' ↦ by
      rw [hp.hta] at hta'; cases hta'
      exact ((hstep.2 k ⟨ta, hp.hta, hp.run⟩) ta hp.hta hp.run).1 hb
    exact ih x' hx' _ _ σr gr hrel' hL
  by_cases hstart : ∃ k ta, pf k = none ∧ x.1.1.threads k = some ta ∧ ta.status = .run ∧ ta.pc = F.fn
  · obtain ⟨k, ta, hk, hta, hrun, hpc⟩ := hstart
    have hb : x.2 k = false := by rw [hrel.busy, hk]; rfl
    have hsd := ((hstep.2 k ⟨ta, hta, hrun⟩) ta hta hrun).2.1 hb hpc
    obtain ⟨x', _, hx', hrel', -⟩ := startR hT hTD hd hrel hk hta hrun hpc hsd.1 hsd.2.1 hsd.2.2
    exact ih x' hx' _ _ σr gr hrel' hL
  have hnd : ∀ k q, pf k = some q → ¬ pQR F q := fun k q hk hq ↦ hdone ⟨k, q, hk, hq⟩
  refine .step (σr, gr)
    (fun y ↦ (¬ HasAlloc ext → y.1.live = L) ∧ EventuallyU (dstep3 O) Ir (GoalRL ext P Q F D σ i t L) y)
    (hIr x pf N σr gr hI2 hrel) ⟨?_, fun k hen ↦ ?_⟩ fun _ h ↦ h.2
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
            fun _ _ ↦ rfl⟩, hL, (hm y hy).2 _ _ (hrel' (hm y hy).1) hL⟩
          rwa [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]
        · rintro s' ⟨-, hoe, y, hy, hrel'⟩
          refine ⟨.inl hoe, ?_⟩
          rw [setDirty_owned hoe]
          exact ⟨hL, (hm y hy).2 _ _ (hrel' (hm y hy).1) hL⟩
      · exact absurd hext (stutterR hK hDm hS hX hTD hd hrel hpk htr hst' hw).1
    | some f =>
      rw [hf] at hs
      have hZ : HasAlloc ext := ⟨_, by rw [hf]; rfl⟩
      obtain ⟨hreq, hall⟩ := hs
      refine ⟨fun tr htr _ ↦ ?_, fun tr htr _ _ ↦ ?_⟩
      · obtain ⟨hext, -, hex, hout⟩ := allocR hAI hTD hd hrel hpk htr hf hreq hall
        refine ⟨fun _ ↦ ⟨hex, fun σr' hc ↦ ?_⟩, fun hn ↦ absurd hext hn, fun hn ↦ absurd hext hn⟩
        obtain ⟨hchg, hab | ⟨g', hof, y, hy, hrel'⟩⟩ := hout σr' hc
        · refine ⟨hchg, gr, ⟨fun p h ↦ (h rfl).elim, ?_, fun _ _ ↦ rfl⟩, fun hn ↦ absurd hZ hn, .done _ (.inr hab)⟩
          rw [hrel.dirty]; exact hrel.clean k q hpk
        · exact ⟨hchg, g', hof, fun hn ↦ absurd hZ hn,
            (hm y hy).2 _ _ (hrel' (hm y hy).1) fun hn ↦ absurd hZ hn⟩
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
    let Qm : CState × Ghost → Prop := fun y ↦
      (¬ HasAlloc ext → y.1.live = L) → EventuallyU (dstep3 O) Ir (GoalRL ext P Q F D σ i t L) y
    have hQ : ∀ x', mid x' → ∀ σr' gr', RelR stack ext errno F (dstate σ t) R0 x' σr' gr' pf N → Qm (σr', gr') :=
      fun x' hx' σr' gr' hr hl ↦ ih x' hx' pf N σr' gr' hr hl
    have hidle : (∀ j, x.2 j = false) → ∀ j, pf j = none := fun h j ↦ by
      have := hrel.busy j
      rw [h j] at this
      cases hp : pf j with
      | none => rfl
      | some _ => rw [hp] at this; cases this
    have hexL : ∀ (he : O.isExt ta.pc) σ', O.call ta.pc k x.1.1 σ' → σ'.live = x.1.1.live := fun he σ' hc ↦ by
      obtain ⟨-, _, -, hPS, -⟩ := (hdE he).2 σ' hc
      exact hPS.2.2.1
    refine ⟨fun tr htr _ ↦ ?_, fun tr htr _ hext ↦ ?_⟩
    · rw [hd'] at htr; cases htr
      refine ⟨fun he ↦ ?_, fun hne hlk ↦ step1_imp (poolLockedR (d := d) (Q := Qm) hrel hpk hU hQ (hdL hne hlk))
          fun _ ⟨h1, g', hg, hq⟩ ↦ ⟨h1, g', hg, hL, hq hL⟩,
        fun hne hlk ↦ step1_imp (poolUnlockedR (d := d) (Q := Qm) hS hrel hpk hU hQ (hdU hne hlk))
          fun _ ⟨h1, hq⟩ ↦ ⟨h1, hL, hq hL⟩⟩
      have hlv : ∀ σr', O.call ta.pc k σr σr' → σr'.live = σr.live := fun σr' hc ↦ by
        rcases hloc he with hl | ⟨hid, hl⟩
        · exact ext_liveR hrel hpk hl (hexL he) hc
        · exact ext_liveR0 hrel (hidle hid) hl (hexL he) hc
      have hres : ((∃ σr', O.call ta.pc k σr σr') ∧ ∀ σr', O.call ta.pc k σr σr' →
          (∀ p, σr'.mem[p]? ≠ σr.mem[p]? → gr.own p = .thread k ∨ σr.mem[p]? = none) ∧
          ∃ g', ownFrame σr gr g' k ∧ Qm (σr', g')) := by
        rcases hloc he with hl | ⟨hid, hl⟩
        · exact (poolExtR (Q := Qm) hKR hrel hpk hU hQ hl (hdE he).2).1
        · exact (poolExtR0 (Q := Qm) hrel (hidle hid) hU hQ hl (hdE he).2).1
      refine ⟨hres.1, fun σr' hc ↦ ?_⟩
      obtain ⟨hch, g', hof, hq⟩ := hres.2 σr' hc
      have hl' : ¬ HasAlloc ext → σr'.live = L := fun hn ↦ (hlv σr' hc).trans (hL hn)
      exact ⟨hch, g', hof, hl', hq hl'⟩
    · rw [hd'] at htr; cases htr
      rcases hloc hext with hl | ⟨hid, hl⟩
      · exact (poolExtR (Q := Qm) hKR hrel hpk hU hQ hl (hdE hext).2).2
      · exact (poolExtR0 (Q := Qm) hrel (hidle hid) hU hQ hl (hdE hext).2).2

end

variable [Host]

/-- **The lift in Until form, no zero-sized block asked of families that do not allocate**: `dispatchLiftRZ` from
`PoolCode2RU`, every real step from a state related to a step state of the two-phase run, the registry kept when
tasks do not allocate. -/
theorem dispatchLiftRU {P : PoolModel} {O : Oracle} {errno : BitVec 64 → BitVec 64 → Prop} {D stack : Nat}
    {ext : Int64 → Option AllocFn} {F : TaskFamily} {G : CState → Thread → Ghost → Prop} {R0 : MachineData → Reg}
    (hok : ProgStoresOk) (hX : ExtTraps O) (hKR : KeepsRunning O) (hN : InvNorm P) (hAI : AllocInA O stack ext errno)
    (hT : TaskSpecsSR stack ext R0 F) (hTD : TileDisjoint F) (hE : EntryRX ext F R0 G) {Q : CState → Ghost → Prop}
    (hQN : QNorm Q) {I2 : CState → Thread → DState → Prop} (hC : PoolCode2RU P O errno D F G Q I2) {σ : CState}
    {i : Nat} {t : Thread} {g : Ghost} (hpre : DispatchPre P F D σ i t) (hg : G σ t g)
    {Ir : CState × Ghost → Prop}
    (hIr : ∀ x pf N σr gr, I2 σ t x → RelR stack ext errno F (dstate σ t) R0 x σr gr pf N → Ir (σr, gr)) :
    EventuallyU (dstep3 O) Ir (GoalRL ext P Q F D σ i t σ.live) (σ, g) := by
  obtain ⟨hu, hz, he⟩ := hE σ t g hg
  exact lift_mainRU krakenFrame krakenSameDom (krakenStores hok) hX hKR hN hAI hT hTD hpre hQN hIr σ.live _
    (hC σ i t g hpre hg) (fun _ ↦ none) 0 σ g (relR_init σ t g hu hz he) fun _ ↦ rfl

end

end X86.Conc
