module

public import X86.Cfg.PoolRelWkClaim

/-!
# A worker's claim, the site lemma

`site_wClaim` (directive 76, `lock xadd %rsi, counter`): `claim b` to `task` of `counter..min (counter + b) n`, its
outputs (those mapped) taken from `shared` and the range held by the worker, or to `fin` when `n <= counter`; its run
continues from 77 to the task's entry or to `lock decl running` (94).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW X86.Code.F.Stable_parallel_worker_main_b52f9916
open X86.Sym (get64_set64_ne get64_set64_self)

@[expose] public section

variable [Host]

/-- A step storing a pool word keeps every other byte. -/
theorem get_store_pool {m : DataMem} {o : Int64} {n : Nat} {x : Int} (hn : n ≤ 8) (ho : o.toBitVec.toNat + n ≤ 65)
    {p : BitVec 64} (hp : ¬ poolB p) : (Mem.storeInt m (poolA o) n x).get? p = m.get? p := by
  rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]
  exact Classical.byContradiction fun hne ↦ hp (poolB_store hn ho hne)

/-- **The worker's claim** (directive 76). -/
theorem site_wClaim {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    (hU : ∀ p, poolB p → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {k : Nat} {d : WkD} {w : Wk} {b : Nat}
    (hd : a.ws[k]? = some d) (hw : ps.ws[k]? = some w) (hph : w.ph = .claim b) {r : Run} (hr : f d.tid = some r)
    (hat : r.at)
    (hseg : ∀ s, wMap d s → wFr c.toEnv d s → s.pc = wA c.toEnv 77 → WBase d (seenOf a.pub w) 0 s → wDrain c true s →
      rq s .rsi = BitVec.ofNat 64 ps.counter → rq s .rax = BitVec.ofNat 64 b → 1 ≤ b → ps.counter + b < 2 ^ 64 →
      Eventually (lstep c.toEnv) Run.at ⟨s, wGoal c d (seenOf a.pub w)
        (if c.F.n ≤ ps.counter then .fin else .task ps.counter (min (ps.counter + b) c.F.n))
        (if c.F.n ≤ ps.counter then 94 else 54), wW c.toEnv d, wFr c.toEnv d⟩) {m2 : Nat} :
    athreadStepR O c.errno c.F c.m0 U x d.tid fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  obtain ⟨t, ht, hst, hbj, hg⟩ := h.wkSite hd hw hr hat
  rw [hph] at hg hst
  obtain ⟨hpc, hB, hdr, hrsi, hrax⟩ := hg
  have hdm : d ∈ a.ws := List.mem_of_getElem? hd
  have hne := h.wk_ne hdm
  have hpool : poolPc c.toEnv (Host.addrOf (c.kw + 76)) := .inr (.inl ⟨76, by decide, rfl⟩)
  refine athread_site fun t1 ht1 _ ↦ ?_
  rw [ht] at ht1
  cases ht1
  have hpc' : t.pc = Host.addrOf (c.kw + 76) := hpc
  refine ⟨hbj, hpc' ▸ hc.fn _ hpool, hpc' ▸ he.noExt _ hpool, ?_⟩
  have hwok := hinv.wok w (List.mem_of_getElem? hw)
  obtain ⟨hpo, hcur⟩ := WOk.of_work hwok (by rw [hph]; rfl)
  have hb1 : 1 ≤ b := hwok.claim b hph
  have hb : b ≤ 4096 := h.claimB b (.inr ⟨w, List.mem_of_getElem? hw, hph⟩)
  have hnp : ¬ (ps.d = .publish ∧ 94 < a.qd) := fun ⟨e, _⟩ ↦ by rw [e] at hpo; cases hpo
  have hctrw : wordIs x.1.1.mem 32 8 ps.counter := by
    have := h.words.counter
    simp only [hnp, ite_false] at this
    exact this
  -- the protocol's step
  have hcl : claimers { { ps with counter := ps.counter + b } with
      ws := ps.ws.set k ⟨if c.F.n ≤ ps.counter then .fin else .task ps.counter (min (ps.counter + b) c.F.n),
        w.cur⟩ } + 1 = claimers ps := by
    unfold claimers
    have := countP_set_off hw (p := fun w ↦ wClaim w.ph)
      (w' := ⟨if c.F.n ≤ ps.counter then .fin else .task ps.counter (min (ps.counter + b) c.F.n), w.cur⟩)
      (by simp [hph, wClaim]) (by dsimp only; split <;> rfl)
    simp only at this ⊢
    omega
  have hctr := h.ctr hpo
  have hnT := hc.nT
  have hlt64 : ps.counter + b < 2 ^ 64 := by omega
  -- the claimed bytes
  let A : BitVec 64 → Prop := fun p ↦ ps.counter < c.F.n ∧
    c.F.out ps.counter (min (ps.counter + b) c.F.n) c.m0 p ∧ (x.1.1.mem.get? p).isSome
  have hA : ∀ q, A q → x.1.2.own q = .shared := fun q ⟨h1, h2, h3⟩ ↦
    claim_shared hc hinv h.ghost h.hold hpo (by omega) (Nat.min_le_right _ _) h2 h3
  refine w_claim he.pw (he.noExt _ hpool) ht hpc' (fun q hq ↦ h.ghost.pool q (poolB_of hq (by decide))) hctrw
    (A := A) hA fun fl _ ↦ ?_
  have hrsi' : t.cpu.regs.get (.low .rsi .W64) = BitVec.ofNat 64 b := (getW64 _ _).trans hrsi
  have hx : (t.cpu.regs.get (.low .rsi .W64) + BitVec.ofInt 64 (ps.counter : Int)).toNat = ps.counter + b := by
    rw [hrsi', BitVec.ofInt_natCast, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have h1 : b < 2 ^ 64 := by omega
    have h2 := h.ctrLt
    show (b % 2 ^ 64 + ps.counter % 2 ^ 64) % 2 ^ 64 = ps.counter + b
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega)]
    omega
  have hσm : ∀ p, ¬ poolB p → (Mem.storeInt x.1.1.mem (poolA 32) 8
      (t.cpu.regs.get (.low .rsi .W64) + BitVec.ofInt 64 (ps.counter : Int)).toInt).get? p = x.1.1.mem.get? p :=
    fun p hp ↦ get_store_pool (by decide) (by decide) hp
  have hdom : ∀ p, ((Mem.storeInt x.1.1.mem (poolA 32) 8
      (t.cpu.regs.get (.low .rsi .W64) + BitVec.ofInt 64 (ps.counter : Int)).toInt).get? p).isSome =
      (x.1.1.mem.get? p).isSome := dom_store hctrw
  have hchg : ∀ p, (Mem.storeInt x.1.1.mem (poolA 32) 8
      (t.cpu.regs.get (.low .rsi .W64) + BitVec.ofInt 64 (ps.counter : Int)).toInt)[p]? ≠ x.1.1.mem[p]? → poolB p :=
    fun p hp ↦ poolB_store (o := 32) (n := 8) (by decide) (by decide) hp
  have hshr : ∀ p, x.1.2.own p ≠ .shared → (moveG x.1.2 d.tid A (.thread d.tid)).own p = x.1.2.own p :=
    fun p hp ↦ moveG_own_not fun hA' ↦ hp (hA p hA')
  -- the new extra state
  let a' : Aux := { a with
    qw := fun k' ↦ if k' = k then (if c.F.n ≤ ps.counter then 94 else 54) else a.qw k'
    hold := fun j ↦ if j = d.tid ∧ decide (ps.counter < c.F.n) = true then
      a.hold j ++ [(ps.counter, min (ps.counter + b) c.F.n)] else a.hold j }
  have hsup : ∀ j r', r' ∈ a.hold j → r' ∈ a'.hold j := fun j r' hr' ↦ by
    show r' ∈ (if j = d.tid ∧ decide (ps.counter < c.F.n) = true then
      a.hold j ++ [(ps.counter, min (ps.counter + b) c.F.n)] else a.hold j)
    split
    · exact List.mem_append_left _ hr'
    · exact hr'
  have hghost := ghost_take (ps' := { { ps with counter := ps.counter + b } with
      ws := ps.ws.set k ⟨if c.F.n ≤ ps.counter then .fin else .task ps.counter (min (ps.counter + b) c.F.n),
        w.cur⟩ }) (a' := a') (σ' := x.1.1.after d.tid t ⟨({ t.cpu with
        status := fl
        dmem := Mem.storeInt x.1.1.mem (poolA 32) 8
          (t.cpu.regs.get (.low .rsi .W64) + BitVec.ofInt 64 (ps.counter : Int)).toInt } :
          MachineData).setReg (.low .rsi .W64) (BitVec.ofInt _ (ps.counter : Int)), Host.addrOf (c.kw + 76 + 1)⟩)
    hc h.ghost hpo hpo hdom rfl hA
    (fun p ⟨h1, h2, _⟩ ↦ hc.sub _ _ p (by omega) (Nat.min_le_right _ _) h2) (fun p ⟨_, _, h3⟩ ↦ h3)
    (fun p ⟨h1, h2, _⟩ ↦ ⟨(ps.counter, min (ps.counter + b) c.F.n), by
      show _ ∈ (if d.tid = d.tid ∧ decide (ps.counter < c.F.n) = true then
        a.hold d.tid ++ [(ps.counter, min (ps.counter + b) c.F.n)] else a.hold d.tid)
      simp [h1], h2⟩) hsup (fun j r' hr' hn ↦ by
      have hr'' : r' ∈ (if j = d.tid ∧ decide (ps.counter < c.F.n) = true then
          a.hold j ++ [(ps.counter, min (ps.counter + b) c.F.n)] else a.hold j) := hr'
      split at hr''
      · rename_i hc'
        rcases List.mem_append.mp hr'' with h1 | h1
        · exact absurd h1 hn
        · rw [List.mem_singleton.mp h1]
          exact ⟨hc'.1, fun p ho hm ↦ ⟨by simpa using hc'.2, ho, hm⟩⟩
      · exact absurd hr'' hn)
  have hhold := hold_wclaim (ps' := { { ps with counter := ps.counter + b } with
      ws := ps.ws.set k ⟨if c.F.n ≤ ps.counter then .fin else .task ps.counter (min (ps.counter + b) c.F.n),
        w.cur⟩ }) (a' := a') h.hold hw hd (fun k' d' hd' he ↦ h.idx_unique hd hd' he) hpo (by rw [hph]; rfl)
    (by dsimp only; split <;> rfl) (new := decide (ps.counter < c.F.n))
    (r := (ps.counter, min (ps.counter + b) c.F.n)) (by
      dsimp only
      by_cases hle : c.F.n ≤ ps.counter
      · simp [hle, WPh.task?]
      · simp [hle, WPh.task?]) rfl rfl rfl rfl rfl
  have hown : ∀ p, x.1.2.own p = .thread d.tid → (moveG x.1.2 d.tid A (.thread d.tid)).own p = .thread d.tid :=
    fun p hp ↦ by rw [hshr p (by rw [hp]; exact fun e ↦ by cases e)]; exact hp
  have hwords : Words c { { ps with counter := ps.counter + b } with
      ws := ps.ws.set k ⟨if c.F.n ≤ ps.counter then .fin else .task ps.counter (min (ps.counter + b) c.F.n),
        w.cur⟩ } a' (Mem.storeInt x.1.1.mem (poolA 32) 8
          (t.cpu.regs.get (.low .rsi .W64) + BitVec.ofInt 64 (ps.counter : Int)).toInt) := by
    refine words_ctr h.words hpo ?_ ?_ ?_ ?_ ?_ ?_ ?_ h.ghost.pool h.ghost.num hx
    any_goals rfl
    · exact countP_set hw (p := fun w ↦ w.ph.sleep) (by rw [hph]; dsimp only; split <;> rfl)
    · exact countP_set hw (p := Wk.owes) (by simp only [Wk.owes, hph, hcur]; split <;> rfl)
  refine ⟨poolStepA_site (fun p hp ↦ hU p (hchg p (by
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]; exact hp))) (h.roB hinv hghost id) rfl
        hghost.free, ?_⟩
  refine I_act hinv
    (act_wk hw (s' := { ps with counter := ps.counter + b }) (by unfold wNext; rw [hph]; exact ⟨rfl, rfl⟩))
    (h.site (a' := a') (g' := moveG x.1.2 d.tid A (.thread d.tid)) (σ' := x.1.1.after d.tid t ⟨({ t.cpu with
            status := fl
            dmem := Mem.storeInt x.1.1.mem (poolA 32) 8
              (t.cpu.regs.get (.low .rsi .W64) + BitVec.ofInt 64 (ps.counter : Int)).toInt } :
              MachineData).setReg (.low .rsi .W64) (BitVec.ofInt _ (ps.counter : Int)), Host.addrOf (c.kw + 76 + 1)⟩)
      (t' := { t with
        cpu := ({ t.cpu with
          status := fl
          dmem := Mem.storeInt x.1.1.mem (poolA 32) 8
            (t.cpu.regs.get (.low .rsi .W64) + BitVec.ofInt 64 (ps.counter : Int)).toInt } :
            MachineData).setReg (.low .rsi .W64) (BitVec.ofInt _ (ps.counter : Int))
        pc := Host.addrOf (c.kw + 76 + 1) })
      (ps' := { { ps with counter := ps.counter + b } with
        ws := ps.ws.set k ⟨if c.F.n ≤ ps.counter then .fin else .task ps.counter (min (ps.counter + b) c.F.n),
          w.cur⟩ }) hc hinv ht hbj (.inr ⟨d, hdm, rfl, rfl⟩) rfl rfl
    rfl (fun p hp ↦ .inl (hchg p hp)) hdom
    (fun p k' hk' ↦ moveG_thread (fun q hq e ↦ by rw [hA q hq] at e; cases e)
      (fun e ↦ hk' (by cases e; rfl)) p) rfl (List.length_set ..) rfl rfl rfl (fun _ ↦ ⟨rfl, rfl⟩) ?_
    hwords
    hghost hhold ?_ hlt64 ?_
    (r' := ⟨_, wGoal c d (seenOf a.pub w) (if c.F.n ≤ ps.counter then .fin else
      .task ps.counter (min (ps.counter + b) c.F.n)) (if c.F.n ≤ ps.counter then 94 else 54), wW c.toEnv d,
      wFr c.toEnv d⟩) rfl ?_ (hseg _
        (hghost.wMap he hc hdm (h.wStk d hdm).2.1 _) ?_ rfl ?_ ?_ ?_ ?_ hb1 hlt64) (fun he ↦ absurd he hne) ?_
    (h.wOwnSet hd hw fun h' ↦ absurd h' (by dsimp only; split <;> simp [WPh.work])))
  · intro k' d' w'' hd' hdj hw''
    have hk : k' ≠ k := fun e ↦ by subst e; rw [hd] at hd'; cases hd'; exact hdj rfl
    rw [getElem?_set_ne' hk] at hw''
    exact ⟨w'', hw'', rfl, rfl, by simp [a', hk]⟩
  · intro b' hb'
    rcases hb' with hb' | ⟨w0, hw0, hph0⟩
    · exact h.claimB b' (.inl hb')
    · rcases List.mem_or_eq_of_mem_set hw0 with hw0 | rfl
      · exact h.claimB b' (.inr ⟨w0, hw0, hph0⟩)
      · revert hph0
        dsimp only
        split <;> intro e <;> cases e
  · intro _
    dsimp only at hcl ⊢
    omega
  · exact ⟨hB.fs, 72, .inr (.inr (.inr (.inr (.inl ⟨77, by decide, rfl, rfl⟩)))),
      (get64_set64_ne _ _ (by decide)).trans hB.rsp⟩
  · exact ⟨hB.fs, 72, .inr (.inr (.inr (.inr (.inl ⟨77, by decide, rfl, rfl⟩)))),
      (get64_set64_ne _ _ (by decide)).trans hB.rsp⟩
  · exact ⟨(get64_set64_ne _ _ (by decide)).trans hB.rsp, hB.fs, hB.df,
      locOf_get_keep hB.inTask (hown _) (fun hp ↦ hσm _ fun hb ↦ by rw [h.ghost.pool _ hb] at hp; cases hp),
      (get64_set64_ne _ _ (by decide)).trans hB.r15, (get64_set64_ne _ _ (by decide)).trans hB.rbx⟩
  · exact ⟨(get64_set64_ne _ _ (by decide)).trans hdr.1, (get64_set64_ne _ _ (by decide)).trans hdr.2.1,
      (get64_set64_ne _ _ (by decide)).trans hdr.2.2.1, (get64_set64_ne _ _ (by decide)).trans hdr.2.2.2⟩
  · exact (get64_set64_self _ .rsi _).trans (by rw [BitVec.ofInt_natCast])
  · exact (get64_set64_ne _ _ (by decide)).trans hrax
  · intro k' d' w'' hd' hdj hw''
    have hk := h.idx_unique hd hd' hdj
    subst hk
    rw [hd] at hd'
    cases hd'
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hw).1] at hw''
    cases hw''
    refine ⟨by rw [hst]; dsimp only; split <;> rfl, by simp [a', seenOf], rfl, rfl⟩

end

end X86.Conc.Rel
