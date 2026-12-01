module

public import X86.Cfg.PoolRelDClaim

/-!
# The dispatcher's claim, the site lemma

`site_dClaim` (directive 142).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW X86.Conc.SitesD X86.Code.F.Stable_parallel_dispatch_b14088d6
open X86.Sym (get64_set64_ne get64_set64_self)

@[expose] public section

/-- The protocol state after the dispatcher's claim of `b`. -/
def dcNext (n : Nat) (ps : PS) (b : Nat) : PS :=
  { ps with
    counter := ps.counter + b
    d := if n ≤ ps.counter then .spinR spinLimit else .task ps.counter (min (ps.counter + b) n) }

variable [Host]

/-- **The dispatcher's claim** (directive 142). -/
theorem site_dClaim {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    (hU : ∀ p, poolB p → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {b : Nat} (hph : ps.d = .claim b) {r : Run}
    (hr : f c.i0 = some r) (hat : r.at)
    (hseg : ∀ s, dMap c s → s.pc = dA c.toEnv 143 → DBase c 0 1 s → dJob c true s → rq s .r12 = 1#64 →
      rq s .rsi = BitVec.ofNat 64 ps.counter → rq s .rax = BitVec.ofNat 64 b → 1 ≤ b → ps.counter + b < 2 ^ 64 →
      Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c
        (if c.F.n ≤ ps.counter then .spinR spinLimit else .task ps.counter (min (ps.counter + b) c.F.n))
        (if c.F.n ≤ ps.counter then 162 else 120), dW c, fun _ ↦ True⟩) {m2 : Nat} :
    athreadStepR O c.errno c.F c.m0 U x c.i0 fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  obtain ⟨t, ht, hst, hbj, hg⟩ := h.dSite hr hat
  rw [hph] at hg hst
  obtain ⟨hpc, hB, hJ, h12, hrsi, hrax⟩ := hg
  have hpool : poolPc c.toEnv (Host.addrOf (c.kd + 142)) := .inl ⟨142, by decide, rfl⟩
  refine athread_site fun t1 ht1 _ ↦ ?_
  rw [ht] at ht1
  cases ht1
  have hpc' : t.pc = Host.addrOf (c.kd + 142) := hpc
  refine ⟨hbj, hpc' ▸ hc.fn _ hpool, hpc' ▸ he.noExt _ hpool, ?_⟩
  have hpo : ps.d.post = true := by rw [hph]; rfl
  have hnp : ps.d ≠ .publish := by rw [hph]; exact fun e ↦ by cases e
  have hb1 : 1 ≤ b := hinv.claimD b hph
  have hb : b ≤ 4096 := h.claimB b (.inl hph)
  have hctrw : wordIs x.1.1.mem 32 8 ps.counter := by
    have := h.words.counter
    simp only [hnp, false_and, ite_false] at this
    exact this
  have hcl : claimers (dcNext c.F.n ps b) + 1 =
      claimers ps := by
    unfold claimers dcNext
    rw [hph]
    dsimp only
    split <;> simp [dClaim] <;> omega
  have hctr := h.ctr hpo
  have hnT := hc.nT
  have hlt64 : ps.counter + b < 2 ^ 64 := by omega
  let A : BitVec 64 → Prop := fun p ↦ ps.counter < c.F.n ∧
    c.F.out ps.counter (min (ps.counter + b) c.F.n) c.m0 p ∧ (x.1.1.mem.get? p).isSome
  have hA : ∀ q, A q → x.1.2.own q = .shared := fun q ⟨h1, h2, h3⟩ ↦
    claim_shared hc hinv h.ghost h.hold hpo (by omega) (Nat.min_le_right _ _) h2 h3
  refine d_claim he.pd (he.noExt _ hpool) ht hpc' (fun q hq ↦ h.ghost.pool q (poolB_of hq (by decide))) hctrw
    (A := A) hA fun fl _ ↦ ?_
  have hrsi' : t.cpu.regs.get (.low .rsi .W64) = BitVec.ofNat 64 b := (getW64 _ _).trans hrsi
  have hx : (t.cpu.regs.get (.low .rsi .W64) + BitVec.ofInt 64 (ps.counter : Int)).toNat = ps.counter + b := by
    rw [hrsi', BitVec.ofInt_natCast, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have h1 : b < 2 ^ 64 := by omega
    have h2 := h.ctrLt
    show (b % 2 ^ 64 + ps.counter % 2 ^ 64) % 2 ^ 64 = ps.counter + b
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega)]
    omega
  have hdom : ∀ p, ((Mem.storeInt x.1.1.mem (poolA 32) 8
      (t.cpu.regs.get (.low .rsi .W64) + BitVec.ofInt 64 (ps.counter : Int)).toInt).get? p).isSome =
      (x.1.1.mem.get? p).isSome := dom_store hctrw
  have hchg : ∀ p, (Mem.storeInt x.1.1.mem (poolA 32) 8
      (t.cpu.regs.get (.low .rsi .W64) + BitVec.ofInt 64 (ps.counter : Int)).toInt)[p]? ≠ x.1.1.mem[p]? → poolB p :=
    fun p hp ↦ poolB_store (o := 32) (n := 8) (by decide) (by decide) hp
  have hshr : ∀ p, x.1.2.own p ≠ .shared → (moveG x.1.2 c.i0 A (.thread c.i0)).own p = x.1.2.own p :=
    fun p hp ↦ moveG_own_not fun hA' ↦ hp (hA p hA')
  let a' : Aux := { a with
    qd := if c.F.n ≤ ps.counter then 162 else 120
    hold := fun j ↦ if j = c.i0 ∧ decide (ps.counter < c.F.n) = true then
      a.hold j ++ [(ps.counter, min (ps.counter + b) c.F.n)] else a.hold j }
  have hsup : ∀ j r', r' ∈ a.hold j → r' ∈ a'.hold j := fun j r' hr' ↦ by
    show r' ∈ (if j = c.i0 ∧ decide (ps.counter < c.F.n) = true then
      a.hold j ++ [(ps.counter, min (ps.counter + b) c.F.n)] else a.hold j)
    split
    · exact List.mem_append_left _ hr'
    · exact hr'
  have hpo' : (dcNext c.F.n ps b).d.post = true := by unfold dcNext; dsimp only; split <;> rfl
  have hghost := ghost_take (ps' := dcNext c.F.n ps b)
    (a' := a') (σ' := x.1.1.after c.i0 t ⟨({ t.cpu with
        status := fl
        dmem := Mem.storeInt x.1.1.mem (poolA 32) 8
          (t.cpu.regs.get (.low .rsi .W64) + BitVec.ofInt 64 (ps.counter : Int)).toInt } :
          MachineData).setReg (.low .rsi .W64) (BitVec.ofInt _ (ps.counter : Int)), Host.addrOf (c.kd + 142 + 1)⟩)
    hc h.ghost hpo hpo' hdom rfl hA
    (fun p ⟨h1, h2, _⟩ ↦ hc.sub _ _ p (by omega) (Nat.min_le_right _ _) h2) (fun p ⟨_, _, h3⟩ ↦ h3)
    (fun p ⟨h1, h2, _⟩ ↦ ⟨(ps.counter, min (ps.counter + b) c.F.n), by
      show _ ∈ (if c.i0 = c.i0 ∧ decide (ps.counter < c.F.n) = true then
        a.hold c.i0 ++ [(ps.counter, min (ps.counter + b) c.F.n)] else a.hold c.i0)
      simp [h1], h2⟩) hsup (fun j r' hr' hn ↦ by
      have hr'' : r' ∈ (if j = c.i0 ∧ decide (ps.counter < c.F.n) = true then
          a.hold j ++ [(ps.counter, min (ps.counter + b) c.F.n)] else a.hold j) := hr'
      split at hr''
      · rename_i hc'
        rcases List.mem_append.mp hr'' with h1 | h1
        · exact absurd h1 hn
        · rw [List.mem_singleton.mp h1]
          exact ⟨hc'.1, fun p ho hm ↦ ⟨by simpa using hc'.2, ho, hm⟩⟩
      · exact absurd hr'' hn)
  have hhold := hold_dclaim (ps' := dcNext c.F.n ps b)
    (a' := a') h.hold (fun k d hd ↦ h.wk_ne (List.mem_of_getElem? hd)) (by rw [hph]; rfl) hpo'
    (new := decide (ps.counter < c.F.n)) (r := (ps.counter, min (ps.counter + b) c.F.n)) (by
      unfold dcNext
      dsimp only
      by_cases hle : c.F.n ≤ ps.counter
      · simp [hle, DPh.task?]
      · simp [hle, DPh.task?]) rfl rfl rfl rfl
  have hwords : Words c (dcNext c.F.n ps b)
      a' (Mem.storeInt x.1.1.mem (poolA 32) 8
        (t.cpu.regs.get (.low .rsi .W64) + BitVec.ofInt 64 (ps.counter : Int)).toInt) :=
    words_ctr' (ps' := dcNext c.F.n ps b) (a' := a') h.words hnp
      (by unfold dcNext; dsimp only; split <;> exact fun e ↦ by cases e) rfl rfl rfl rfl rfl rfl h.ghost.pool
      h.ghost.num hx
  refine ⟨poolStepA_site (fun p hp ↦ hU p (hchg p (by
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]; exact hp))) (h.roB hinv
        hghost fun _ ↦ DPh.locked_of_post hpo') rfl
    hghost.free, ?_⟩
  refine I_act hinv (i := .disp) (ps' := dcNext c.F.n ps b)
    (by show dNext _ _ _ _; unfold dNext; rw [hph]; rfl)
    (h.dstep hc hinv ht hbj (a' := a') (g' := moveG x.1.2 c.i0 A (.thread c.i0)) rfl rfl rfl
      (fun p hp ↦ .inl (hchg p hp)) hdom
      (fun p k hk ↦ moveG_thread (fun q hq e ↦ by rw [hA q hq] at e; cases e) (fun e ↦ hk (by cases e; rfl)) p)
      rfl rfl rfl rfl rfl rfl rfl hwords hghost hhold ?_ hlt64 ?_
      (by
        rw [hst, dStatus_run (fun e ↦ by cases e),
          dStatus_run (by unfold dcNext; dsimp only; split <;> exact fun e ↦ by cases e)])
      ?_)
  · intro b' hb'
    rcases hb' with hb' | hb'
    · revert hb'
      unfold dcNext
      dsimp only
      split <;> intro e <;> cases e
    · exact h.claimB b' (.inr hb')
  · intro _
    unfold dcNext at hcl ⊢
    dsimp only at hcl ⊢
    omega
  · have hB' := hB.keep (s' := locOf (x.1.1.after c.i0 t ⟨({ t.cpu with
        status := fl
        dmem := Mem.storeInt x.1.1.mem (poolA 32) 8
          (t.cpu.regs.get (.low .rsi .W64) + BitVec.ofInt 64 (ps.counter : Int)).toInt } :
          MachineData).setReg (.low .rsi .W64) (BitVec.ofInt _ (ps.counter : Int)), Host.addrOf (c.kd + 142 + 1)⟩)
        (moveG x.1.2 c.i0 A (.thread c.i0)) c.i0 { t with
          cpu := ({ t.cpu with
            status := fl
            dmem := Mem.storeInt x.1.1.mem (poolA 32) 8
              (t.cpu.regs.get (.low .rsi .W64) + BitVec.ofInt 64 (ps.counter : Int)).toInt } :
              MachineData).setReg (.low .rsi .W64) (BitVec.ofInt _ (ps.counter : Int))
          pc := Host.addrOf (c.kd + 142 + 1) }) hc (get64_set64_ne (r := .rsi) (r' := .rsp) _ _ (by decide)) rfl
        rfl fun p hp ↦ by
      have ho : x.1.2.own p = .thread c.i0 := h.ghost.disp p (by
        rcases hp with hp | hp
        · exact .inl hp
        · exact .inr (.inl hp))
      refine locOf_get_eq ho (by rw [hshr p (by rw [ho]; exact fun e ↦ by cases e)]; exact ho) ?_
      exact get_store_pool (by decide) (by decide) fun hb ↦ by rw [h.ghost.pool p hb] at ho; cases ho
    exact hseg _ (h.dMapD hc (fun p _ ↦ dom_store h.words.counter p)
      (fun p _ ho ↦ by by_cases hA : A p <;> simp [moveG, hA, ho]) _) rfl hB'
      ⟨(get64_set64_ne (r := .rsi) (r' := .rbx) _ _ (by decide)).trans hJ.1,
        (get64_set64_ne (r := .rsi) (r' := .r13) _ _ (by decide)).trans hJ.2.1,
        (get64_set64_ne (r := .rsi) (r' := .r14) _ _ (by decide)).trans hJ.2.2.1,
        (get64_set64_ne (r := .rsi) (r' := .r15) _ _ (by decide)).trans hJ.2.2.2⟩
      ((get64_set64_ne (r := .rsi) (r' := .r12) _ _ (by decide)).trans h12)
      ((get64_set64_self _ .rsi _).trans (by rw [BitVec.ofInt_natCast]))
      ((get64_set64_ne (r := .rsi) (r' := .rax) _ _ (by decide)).trans hrax) hb1 hlt64

end

end X86.Conc.Rel
