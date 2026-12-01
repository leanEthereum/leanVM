module

public import X86.Cfg.PoolRelDPub

/-!
# The dispatcher's plain stores, the site lemmas

`site_dPubStore`: `publish`'s six plain stores (90..94, 96), stuttering sites, each to the next (`PubCase`).
`site_dSetStarted` (86, `movb $1, started`): `setStarted` to `publish`, at the job's first store (90).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW X86.Conc.SitesD X86.Code.F.Stable_parallel_dispatch_b14088d6

@[expose] public section

theorem get_lo64 (regs : Reg64s) (r : Reg64) : regs.get (.low r .W64) = regs.get64 r :=
  (X86.Sym.get_low _ _ _).trans (X86.Sym.low_W64 _)

variable [Host]

/-- **`publish`'s plain stores** (directives 90..94, 96). -/
theorem site_dPubStore {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    (hU : ∀ p, poolB p → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) (hph : ps.d = .publish) {q q' : Nat}
    (hq : (q = 90 ∧ q' = 91) ∨ (q = 91 ∧ q' = 92) ∨ (q = 92 ∧ q' = 93) ∨ (q = 93 ∧ q' = 94) ∨
      (q = 94 ∧ q' = 96) ∨ (q = 96 ∧ q' = 97))
    (hqa : a.qd = q) {r : Run} (hr : f c.i0 = some r) (hat : r.at)
    (hseg : ∀ s, dMap c s → s.pc = dA c.toEnv (q + 1) → DBase c 0 1 s → dJob c false s →
      Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c .publish q', dW c, fun _ ↦ True⟩) :
    athreadStepR O c.errno c.F c.m0 U x c.i0
      fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, stut c ps a x.2) := by
  obtain ⟨t, ht, hst, hbj, hg⟩ := h.dSite hr hat
  rw [hph, hqa] at hg
  obtain ⟨hB, hJ, hg⟩ := hg
  have hq' : q ≠ 34 ∧ q < 211 := by omega
  have hpc : t.pc = Host.addrOf (c.kd + q) := by
    rcases hg with ⟨e, -⟩ | ⟨-, e⟩ | ⟨e1, e, -⟩
    · exact absurd e hq'.1
    · exact e
    · subst e1; exact e
  have hpool : poolPc c.toEnv (Host.addrOf (c.kd + q)) := .inl ⟨q, hq'.2, rfl⟩
  refine athread_site fun t1 ht1 _ ↦ ?_
  rw [ht] at ht1
  cases ht1
  have hx := he.noExt _ hpool
  refine ⟨hbj, hpc ▸ hc.fn _ hpool, hpc ▸ hx, ?_⟩
  have hsh : ∀ (o : Int64) (n : Nat), o.toBitVec.toNat + n ≤ 65 → ∀ p, InRange (poolA o) n p →
      x.1.2.own p = .shared := fun o n ho p hp ↦ h.ghost.pool p (poolB_of hp ho)
  have hnT := hc.nT
  have hT32 := hc.T32
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e0 : (Labels.label poolL).toBitVec = poolA 0 := by unfold poolA; rw [Int64.add_zero]
    refine dexec_storeReg (A := poolA 0) ht hpc (at_ he.pd dcode90) hx (e0 ▸ addrIs_rip0 poolL)
      (hsh 0 8 (by decide)) (poolA_al he (by decide)) (h.poolLoad hc (by decide))
      (dpub_cont hc hU hinv h hph (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
        hqa ht hbj hst hB hJ hseg ?_)
    have hv : t.cpu.regs.get (.low .rbx .W64) = c.F.fn.toBitVec :=
      (get_lo64 t.cpu.regs .rbx).trans hJ.1
    exact (loadInt_store64 _ _ _).trans (by rw [hv])
  · refine d_store he.pd dcode91 hx ht hpc (hsh 8 8 (by decide)) (poolA_al he (by decide))
      (h.poolLoad hc (by decide)) (dpub_cont hc hU hinv h hph (.inr (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))
        hqa ht hbj hst hB hJ hseg ?_)
    have hv : t.cpu.regs.get (.low .r13 .W64) = c.F.data :=
      (get_lo64 t.cpu.regs .r13).trans hJ.2.1
    exact (loadInt_store64 _ _ _).trans (by rw [hv])
  · refine d_store he.pd dcode92 hx ht hpc (hsh 16 8 (by decide)) (poolA_al he (by decide))
      (h.poolLoad hc (by decide)) (dpub_cont hc hU hinv h hph (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)))
        hqa ht hbj hst hB hJ hseg ?_)
    have hv : t.cpu.regs.get (.low .r14 .W64) = BitVec.ofNat 64 c.F.n :=
      (get_lo64 t.cpu.regs .r14).trans hJ.2.2.1
    exact (loadInt_store64 _ _ _).trans
      (by rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  · refine d_store he.pd dcode93 hx ht hpc (hsh 24 8 (by decide)) (poolA_al he (by decide))
      (h.poolLoad hc (by decide)) (dpub_cont hc hU hinv h hph (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))))
        hqa ht hbj hst hB hJ hseg ?_)
    have hv : t.cpu.regs.get (.low .r15 .W64) = BitVec.ofNat 64 c.T :=
      (get_lo64 t.cpu.regs .r15).trans hJ.2.2.2
    exact (loadInt_store64 _ _ _).trans
      (by rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  · refine d_storeImm he.pd dcode94 hx ht hpc (hsh 32 8 (by decide)) (poolA_al he (by decide))
      (h.poolLoad hc (by decide))
      (dpub_cont hc hU hinv h hph (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)))))
        hqa ht hbj hst hB hJ hseg ?_)
    exact (loadInt_store64 _ _ _).trans (by decide)
  · have hrax : rq (locOf x.1.1 x.1.2 c.i0 t) .rax = BitVec.ofNat 64 (c.T - 1) := by
      rcases hg with ⟨e, -⟩ | ⟨hm, -⟩ | ⟨-, -, e⟩
      · exact absurd e (by decide)
      · simp at hm
      · exact e
    refine d_store he.pd dcode96 hx ht hpc (hsh 60 4 (by decide)) (poolA_al he (by decide))
      (h.poolLoad hc (by decide))
      (dpub_cont hc hU hinv h hph (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)))))
        hqa ht hbj hst hB hJ hseg ?_)
    have : t.cpu.regs.get64 .rax = BitVec.ofNat 64 (c.T - 1) := hrax
    refine (loadInt_store32 _ _ _).trans ?_
    rw [X86.Sym.get_low, this, X86.Sym.toNat_low, BitVec.toNat_ofNat]
    congr 2
    show (c.T - 1) % 2 ^ 64 % 2 ^ 32 = c.T - 1
    omega

/-- **`started = 1`** (directive 86): `setStarted` to `publish`, at the job's first store (90) after the reloads of
the job's function and data (87, 88). -/
theorem site_dSetStarted {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    (hU : ∀ p, poolB p → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) (hph : ps.d = .setStarted) {r : Run} (hr : f c.i0 = some r)
    (hat : r.at)
    (hseg : ∀ s, dMap c s → s.pc = dA c.toEnv 87 → DBase c 0 1 s → dSpawn c 0 s →
      Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c .publish 90, dW c, fun _ ↦ True⟩) {m2 : Nat} :
    athreadStepR O c.errno c.F c.m0 U x c.i0 fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  obtain ⟨t, ht, hst, hbj, hg⟩ := h.dSite hr hat
  rw [hph] at hg hst
  obtain ⟨hpc, hB, hS⟩ := hg
  have hpool : poolPc c.toEnv (Host.addrOf (c.kd + 86)) := .inl ⟨86, by decide, rfl⟩
  have hpc' : t.pc = Host.addrOf (c.kd + 86) := hpc
  refine athread_site fun t1 ht1 _ ↦ ?_
  rw [ht] at ht1
  cases ht1
  have hx := he.noExt _ hpool
  refine ⟨hbj, hpc' ▸ hc.fn _ hpool, hpc' ▸ hx, ?_⟩
  refine d_storeImm he.pd dcode86 hx ht hpc' (fun p hp ↦ h.ghost.pool p (poolB_of hp (by decide)))
    (poolA_al he (by decide)) (h.poolLoad hc (by decide)) ?_
  have hx8 : wordIs (Mem.storeInt x.1.1.mem (poolA 64) 1 (((1 : Int64).toBitVec.truncate 8).toInt)) 64 1 1 :=
    (loadInt_store8 _ _ _).trans (by decide)
  have hw := h.words
  have hnp : ∀ k, ¬ (ps.d = .publish ∧ k < a.qd) := fun k e ↦ by rw [hph] at e; cases e.1
  have hnq : ∀ k, 90 ≤ k → ¬ ((DPh.publish = .publish) ∧ k < ({ a with qd := 90 } : Aux).qd) :=
    fun k hk e ↦ by have := e.2; dsimp only at this; omega
  have hwords : Words c { ps with started := true, d := .publish } { a with qd := 90 }
      (Mem.storeInt x.1.1.mem (poolA 64) 1 (((1 : Int64).toBitVec.truncate 8).toInt)) :=
    { lock := wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) hw.lock
      pub := wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) hw.pub
      sleeping := wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) hw.sleeping
      started := ite_set rfl hx8
      panic := wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) hw.panic
      counter := ite_keep (iff_of_false (hnq 94 (by decide)) (hnp 94)) (by decide) (by decide) (by decide)
        (by decide) (by decide) hw.counter
      running := ite_keep (iff_of_false (hnq 96 (by decide)) (hnp 96)) (by decide) (by decide) (by decide)
        (by decide) (by decide) hw.running
      fn := fun e ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide)
        (hw.fn (.inl (e.resolve_right (hnq 90 (by decide)))))
      data := fun e ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide)
        (hw.data (.inl (e.resolve_right (hnq 91 (by decide)))))
      n := fun e ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide)
        (hw.n (.inl (e.resolve_right (hnq 92 (by decide)))))
      thr := fun e ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide)
        (hw.thr (.inl (e.resolve_right (hnq 93 (by decide)))))
      num := num_store (by decide) h.ghost.pool h.ghost.num (by decide) hw.num
      unpub := fun e ↦ by cases e }
  have hloc : ∀ s1 : MachineState, s1.data.dmem = Mem.storeInt x.1.1.mem (poolA 64) 1
      (((1 : Int64).toBitVec.truncate 8).toInt) →
      locOf (x.1.1.after c.i0 t s1) (gD x.1.2 c.i0) c.i0 { t with cpu := s1.data, pc := s1.pc } =
        locOf x.1.1 x.1.2 c.i0 { t with cpu := s1.data, pc := s1.pc } := fun s1 hs1 ↦
    locOf_congr _ (fun p hp ↦ by
      have : ¬ poolB p := fun hb ↦ by rw [h.ghost.pool p hb] at hp; cases hp
      rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]
      show (s1.data.dmem).get? p = _
      rw [hs1]
      exact get_store_pool (by decide) (by decide) this) (fun _ ↦ Iff.rfl)
  have h' := h.dstore (ps' := { ps with started := true, d := .publish }) hc hinv ht hbj (by decide) (by decide)
    (s1 := ⟨{ t.cpu with dmem := Mem.storeInt x.1.1.mem (poolA 64) 1 (((1 : Int64).toBitVec.truncate 8).toInt) },
      Host.addrOf (c.kd + 86 + 1)⟩) rfl rfl (q' := 90) (by decide) (by rw [hph]; rfl)
          (by rw [hph]; rfl) rfl rfl rfl rfl hwords
    (by rw [hst]; rfl)
    (by
      rw [hloc _ rfl]
      exact hseg _ (h.dMapL hc _) rfl ⟨hB.rsp, hB.saved, hB.ret, hB.fs, hB.df, hB.inTask⟩
        ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2⟩)
  refine ⟨poolStepA_site (fun p hp ↦ hU p (poolB_store (o := 64) (n := 1) (by decide) (by decide) (by
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]; exact hp))) (h.roB hinv
        h'.ghost fun _ ↦ rfl) rfl h'.ghost.free,
    I_act hinv (i := .disp) (by show dNext _ _ _ _; unfold dNext; rw [hph]) h'⟩

end

end X86.Conc.Rel
