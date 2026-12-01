module

public import X86.Pilot.T0IdleLocal

/-!
# An idle worker at a site of its loop

The idle loop's shared accesses from thread 0's level, no job published: `spin`'s and `check`'s loads of
`published` (it holds the worker's `seen`, so the spin counts down to the check, and the check goes to sleep),
`lock incl sleeping` (`inc` to `wait`), `lock decl sleeping` (`dec` to `check`). Each is a disciplined step keeping
thread 0's relation and the measured idle workers, the measure lower (`Lower`), the worker's run after it from its
segment (`seg_w*`).

`idle_after`: the common end, from the state after the access and the segment's derivation.
-/

namespace X86.Pilot.T0Idle

open Std X86 X86.End X86.Conc X86.Conc.Rel X86.Conc.Pool X86.Conc.SitesW X86.Pilot.PoolEnd X86.Pilot.T0Rel
  X86.Pilot.T0Around

@[expose] public section

section
variable [Host] [AllocModel]

/-- What thread 0's relation and the measured idle workers ask of the other threads' steps. -/
abbrev Goal0 (e : Env) (fs : BitVec 64) (N : DataMem) (V : BitVec 64 → Prop) (s : MachineState) (c : Nat)
    (f : Nat → Option Run) (M : Nat → Run → Prop) : CState × Ghost → Prop :=
  Lower Run.at (fun y c f ↦ Rel0 e fs N V s y ∧ IdleW e y c f) c f M

/-- `POOL` is `shared`. -/
theorem pool_shared {e : Env} {fs : BitVec 64} {N : DataMem} {V : BitVec 64 → Prop} {s : MachineState} {σ : CState}
    {g : Ghost}
    (hR : Rel0 e fs N V s (σ, g)) {ws : List WkD} (hO : EntryOwn e σ g ws) (q : BitVec 64) (hb : poolB q) :
    g.own q = .shared := by
  obtain ⟨-, -, -, -, -, -, hI0⟩ := hR
  exact (hO.1 q (hI0.mt.poolMapped q hb)).1 hb

/-- **The end of a site's step**: the worker's step to `s1`, the ghost `g'`, the worker at `w'` with the segment's
run, its rank lower. -/
theorem idle_after {e : Env} (hf : WDepthFun e) {fs : BitVec 64} {N : DataMem} {V : BitVec 64 → Prop} {s : MachineState}
    {σ : CState} {g g' : Ghost} (hR : Rel0 e fs N V s (σ, g)) {ws : List WkD} {wk : List Wk} {pub : Nat}
    {qw : Nat → Nat} {f : Nat → Option Run} (hI : IdleP e σ ws wk pub qw) (hO : EntryOwn e σ g ws)
    (hRu : Runs e σ ws wk pub qw f) {k : Nat} {d : WkD} {w w' : Wk} (hd : ws[k]? = some d) (hw : wk[k]? = some w)
    {t : Thread} (ht : σ.threads d.tid = some t) {s1 : MachineState}
    (hmem : ∀ p, s1.data.dmem.get? p ≠ σ.mem.get? p → wRegion e d p ∨ InRange (poolA 56) 4 p)
    (hdom : ∀ p, (s1.data.dmem.get? p).isSome = (σ.mem.get? p).isSome)
    (hown : ∀ p, g'.own p = g.own p) (hdirty : ∀ j, g'.dirty j = false)
    (hsl : wordIs s1.data.dmem 56 4 ((wk.set k w').countP fun w ↦ w.ph.sleep))
    (hcur : w'.cur = true) (hidle : w'.ph.idle = true) (hspin : ∀ b, w'.ph = .spin b → 1 ≤ b)
    (hst1 : t.status = wStatus w'.ph) (c : Ctx) (hc : c.toEnv = e) {q' : Nat}
    (hfr : wFr e d (locOf (σ.after d.tid t s1) g' d.tid { t with cpu := s1.data, pc := s1.pc }))
    (hev : Eventually (lstep e) Run.at ⟨locOf (σ.after d.tid t s1) g' d.tid { t with cpu := s1.data, pc := s1.pc },
      wGoal c d (seenOf pub w') w'.ph q', wW e d, wFr e d⟩)
    (hlt : phRank w'.ph < phRank w.ph) (M : Nat → Run → Prop) :
    Goal0 e fs N V s (measOf σ ws wk) f M (σ.after d.tid t s1, g') := by
  have hdm : d ∈ ws := List.mem_of_getElem? hd
  have hreg : ownOf g' d.tid = wRegion e d :=
    funext fun p ↦ propext (by unfold ownOf; rw [hown]; exact own_iff hI hO hdm p)
  let t1 : Thread := { t with cpu := s1.data, pc := s1.pc }
  have hthr : (σ.after d.tid t s1).threads = setThread σ.threads d.tid t1 := rfl
  have hloc : t1.view (restrictTo (σ.after d.tid t s1).mem (wRegion e d)) = locOf (σ.after d.tid t s1) g' d.tid t1 := by
    unfold locOf; rw [hreg]
  obtain ⟨h1, h2⟩ := idle_move hf hR hI hO hRu hd hw hthr rfl hmem hdom hown hdirty hsl hcur hidle hspin hst1
    (r' := ⟨locOf (σ.after d.tid t s1) g' d.tid t1, _, _, _⟩) ⟨t1, by simp [CState.after, setThread, t1],
      hloc.symm, ⟨c, hc, rfl⟩, rfl, rfl, hfr, hev⟩
  exact ⟨_, _, ⟨h1, h2⟩, .inl (meas_lt (idle_tids hI) hd hw ht hthr (by simp only [t1]; omega))⟩

end

section
variable [Host]

/-- A worker's call slot is its own data memory. -/
theorem wk_map {e : Env} {σ : CState} {g : Ghost} {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat}
    (hI : IdleP e σ ws wk pub qw) (hO : EntryOwn e σ g ws) (hstk : 80 ≤ e.stk) {d : WkD} (hdm : d ∈ ws)
    (t : Thread) : Mapped (locOf σ g d.tid t).data.dmem (d.sp - 80#64) 8 := by
  obtain ⟨-, hsp, -, -⟩ := hI.wstk d hdm
  intro i hi
  have hp : wRegion e d (d.sp - 80#64 + BitVec.ofNat 64 i) :=
    .inl ((inWin2' hsp hstk (by omega : i < 80)).mono (Nat.le_add_right _ _))
  show (restrictTo σ.mem (ownOf g d.tid)).get? _ |>.isSome
  rw [rget_of ((own_iff hI hO hdm _).mpr hp)]
  exact hI.wmap d hdm _ hp

/-- A worker's call slot does not wrap. -/
theorem wk_nw {e : Env} {σ : CState} {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat}
    (hI : IdleP e σ ws wk pub qw) (hstk : 80 ≤ e.stk) {d : WkD} (hdm : d ∈ ws) : NoWrap (d.sp - 80#64) 8 := by
  obtain ⟨-, hsp, hsp8, -⟩ := hI.wstk d hdm
  unfold NoWrap
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

/-- A worker's call slot misses its `IN_TASK` byte. -/
theorem wk_noIT {O : Oracle} {e : Env} (he : EnvOk e O) {σ : CState} {ws : List WkD} {wk : List Wk} {pub : Nat}
    {qw : Nat → Nat} (hI : IdleP e σ ws wk pub qw) (hstk : 80 ≤ e.stk) {d : WkD} (hdm : d ∈ ws) :
    ¬ InRange (d.sp - 80#64) 8 (inTaskOf d.fs) := fun hin ↦ by
  obtain ⟨-, hsp, -, hap⟩ := hI.wstk d hdm
  obtain ⟨i, hi, e⟩ := inRange_ex hin
  exact hap _ (by rw [e]; exact (inWin2' hsp hstk (by omega : i < 80)).mono (Nat.le_add_right _ _)) (he.itIn d.fs)

/-- **A worker at its site**: its thread and the site's facts on its local state. -/
theorem site_of {e : Env} {σ : CState} {g : Ghost} {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat}
    (hI : IdleP e σ ws wk pub qw) (hO : EntryOwn e σ g ws) {k : Nat} {d : WkD} {w : Wk} (hdm : d ∈ ws)
    {r : Run} (hir : IRun e σ pub (qw k) d w r) (hat : r.at) :
    ∃ t c, σ.threads d.tid = some t ∧ c.toEnv = e ∧ wGoal c d (seenOf pub w) w.ph (qw k) (locOf σ g d.tid t) := by
  obtain ⟨t, ht, hrs, ⟨c, hc, hrg⟩, -⟩ := hir
  refine ⟨t, c, ht, hc, ?_⟩
  have h : r.goal r.s := hat
  rw [hrg, hrs, loc_eq hI hO hdm] at h
  exact h

end

section
variable [Host] [AllocModel]

/-- **`spin`'s load of `published`** (directive 16): `published` is the worker's `seen`, so the spin counts down. -/
theorem idle_spin {O : Oracle} {e : Env} (he : EnvOk e O) (hstk : 80 ≤ e.stk) (hf : WDepthFun e) {fs : BitVec 64}
    {N : DataMem}
    {V : BitVec 64 → Prop} {s : MachineState} {σ : CState} {g : Ghost} (hR : Rel0 e fs N V s (σ, g))
    {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat} {f : Nat → Option Run}
    (hI : IdleP e σ ws wk pub qw) (hO : EntryOwn e σ g ws) (hRu : Runs e σ ws wk pub qw f) {k : Nat} {d : WkD}
    {w : Wk} (hd : ws[k]? = some d) (hw : wk[k]? = some w) {b : Nat} (hph : w.ph = .spin b) {r : Run}
    (hir : IRun e σ pub (qw k) d w r) (hat : r.at) (M : Nat → Run → Prop) :
    dexec3 O σ g d.tid (Goal0 e fs N V s (measOf σ ws wk) f M) := by
  have hdm : d ∈ ws := List.mem_of_getElem? hd
  obtain ⟨t, c, ht, hc, hg⟩ := site_of hI hO hdm hir hat
  rw [hph] at hg
  obtain ⟨hpc, hB, hax, hbl⟩ := hg
  obtain ⟨hcur, -, hsp1, u, hu, hus, -⟩ := hI.wks k d w hd hw
  rw [ht] at hu
  cases hu
  have hb1 := hsp1 b hph
  subst hc
  have hpool : poolPc c.toEnv (Host.addrOf (c.kw + 16)) := .inr (.inl ⟨16, by decide, rfl⟩)
  have hpc' : t.pc = Host.addrOf (c.kw + 16) := hpc
  have hx := he.noExt _ hpool
  refine ⟨w_load he.pw code16 hx ht hpc' (hO.2.2 _) (fun q hq ↦ pool_shared hR hO q (poolB_of hq (by decide)))
    hI.pubW ?_, fun t1 ht1 _ hx' ↦ by rw [ht] at ht1; cases ht1; exact absurd (hpc' ▸ hx') hx⟩
  have hv : pub % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hfr : ∀ s : MachineState, s.data.regs = (t.cpu.regs.set64 .rcx
      ((BitVec.ofInt 32 ((pub % 2 ^ 32 : Nat) : Int)).zeroExtend 64)) → s.pc = wA c.toEnv 17 →
      wFr c.toEnv d s := fun s hs hp ↦
    ⟨by rw [hs]; exact hB.fs, 72, .inr (.inr (.inr (.inr (.inl ⟨17, by decide, hp, rfl⟩)))),
      by show s.data.regs.get64 .rsp = _; rw [hs]; exact (Sym.get64_set64_ne _ _ (by decide)).trans hB.rsp⟩
  refine idle_after hf hR hI hO hRu hd hw (w' := ⟨if w.cur = false ∨ b ≤ 1 then .check else .spin (b - 1), w.cur⟩)
    (q' := if w.cur = false ∨ b ≤ 1 then 35 else 16) ht ?_ ?_ ?_ hO.2.2 ?_ hcur ?_ ?_ ?_ c rfl ?_ ?_ ?_ M
  · exact fun p h ↦ absurd rfl h
  · exact fun _ ↦ rfl
  · exact fun _ ↦ rfl
  · rw [countP_set hw (by rw [hph]; simp only; split <;> rfl)]
    exact hI.sleeping
  · simp only [hcur, Bool.true_eq_false, false_or]
    split <;> rfl
  · intro b' hb'
    simp only [hcur, Bool.true_eq_false, false_or] at hb'
    split at hb' <;> simp_all
    omega
  · rw [hus, hph]
    simp only [hcur, Bool.true_eq_false, false_or]
    split <;> rfl
  · exact hfr _ rfl rfl
  · exact seg_wSpin hstk he.pw d pub w b hb1 _ (hfr _ rfl rfl) rfl
      ⟨(Sym.get64_set64_ne _ _ (by decide)).trans hB.rsp, hB.fs, hB.df, hB.inTask,
        (Sym.get64_set64_ne _ _ (by decide)).trans hB.r15, (Sym.get64_set64_ne _ _ (by decide)).trans hB.rbx⟩
      ((Sym.get64_set64_ne _ _ (by decide)).trans hax) hbl
      ((Sym.get64_set64_self t.cpu.regs .rcx _).trans (zext_ofInt hv))
  · simp only [hcur, Bool.true_eq_false, false_or, hph]
    split <;> simp only [phRank] <;> omega

/-- **`check`'s load of `published`** (directive 35): `published` is the worker's `seen`, so it goes to sleep. -/
theorem idle_check {O : Oracle} {e : Env} (he : EnvOk e O) (hstk : 80 ≤ e.stk) (hf : WDepthFun e)
    {fs : BitVec 64} {N : DataMem} {V : BitVec 64 → Prop} {s : MachineState} {σ : CState} {g : Ghost}
        (hR : Rel0 e fs N V s (σ, g))
    {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat} {f : Nat → Option Run}
    (hI : IdleP e σ ws wk pub qw) (hO : EntryOwn e σ g ws) (hRu : Runs e σ ws wk pub qw f) {k : Nat} {d : WkD}
    {w : Wk} (hd : ws[k]? = some d) (hw : wk[k]? = some w) (hph : w.ph = .check) {r : Run}
    (hir : IRun e σ pub (qw k) d w r) (hat : r.at) (M : Nat → Run → Prop) :
    dexec3 O σ g d.tid (Goal0 e fs N V s (measOf σ ws wk) f M) := by
  have hdm : d ∈ ws := List.mem_of_getElem? hd
  obtain ⟨t, c, ht, hc, hg⟩ := site_of hI hO hdm hir hat
  rw [hph] at hg
  obtain ⟨hpc, hB⟩ := hg
  obtain ⟨hcur, -, -, u, hu, hus, -⟩ := hI.wks k d w hd hw
  rw [ht] at hu
  cases hu
  subst hc
  have hpool : poolPc c.toEnv (Host.addrOf (c.kw + 35)) := .inr (.inl ⟨35, by decide, rfl⟩)
  have hpc' : t.pc = Host.addrOf (c.kw + 35) := hpc
  have hx := he.noExt _ hpool
  refine ⟨w_load he.pw code35 hx ht hpc' (hO.2.2 _) (fun q hq ↦ pool_shared hR hO q (poolB_of hq (by decide)))
    hI.pubW ?_, fun t1 ht1 _ hx' ↦ by rw [ht] at ht1; cases ht1; exact absurd (hpc' ▸ hx') hx⟩
  have hv : pub % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hfr : ∀ s : MachineState, s.data.regs = (t.cpu.regs.set64 .rax
      ((BitVec.ofInt 32 ((pub % 2 ^ 32 : Nat) : Int)).zeroExtend 64)) → s.pc = wA c.toEnv 36 →
      wFr c.toEnv d s := fun s hs hp ↦
    ⟨by rw [hs]; exact hB.fs, 72, .inr (.inr (.inr (.inr (.inl ⟨36, by decide, hp, rfl⟩)))),
      by show s.data.regs.get64 .rsp = _; rw [hs]; exact (Sym.get64_set64_ne _ _ (by decide)).trans hB.rsp⟩
  refine idle_after hf hR hI hO hRu hd hw (w' := ⟨if w.cur then .inc else .pickup, w.cur⟩)
    (q' := if w.cur then 25 else 38) ht ?_ ?_ ?_ hO.2.2 ?_ hcur ?_ (fun b hb ↦ ?_) ?_ c rfl ?_ ?_ ?_ M
  · exact fun p h ↦ absurd rfl h
  · exact fun _ ↦ rfl
  · exact fun _ ↦ rfl
  · rw [countP_set hw (by rw [hph, hcur]; rfl)]
    exact hI.sleeping
  · simp only [hcur, ite_true]
    rfl
  · simp only [hcur, ite_true] at hb
    cases hb
  · rw [hus, hph]
    simp only [hcur, ite_true]
    rfl
  · exact hfr _ rfl rfl
  · exact seg_wCheck hstk he.pw d pub w _ (hfr _ rfl rfl) rfl
      ⟨(Sym.get64_set64_ne _ _ (by decide)).trans hB.rsp, hB.fs, hB.df, hB.inTask,
        (Sym.get64_set64_ne _ _ (by decide)).trans hB.r15, (Sym.get64_set64_ne _ _ (by decide)).trans hB.rbx⟩
      ((Sym.get64_set64_self t.cpu.regs .rax _).trans (zext_ofInt hv))
  · simp only [hcur, ite_true, hph]
    decide

end

end

end X86.Pilot.T0Idle
