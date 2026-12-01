module

public import X86.Cfg.PoolRelDFutex

/-!
# The dispatcher's attr calls

`site_dAttr`: `pthread_attr_init` (directive 52), `pthread_attr_setstacksize` (57) and `pthread_attr_destroy` (67)
in the spawn loop, stuttering sites: the call writes the attr (56 bytes at `dFrame + 32`, in the dispatcher's
window, below its saved registers and above the spawn loop's words) and its scratch; the run continues from the
return address to the next site `q'`.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW

@[expose] public section

theorem sub_add_ne {r : BitVec 64} {A i o j : Nat} (hA : A < 2 ^ 32) (ho : o < 2 ^ 32) (hi : i < 2 ^ 32)
    (hj : j < 2 ^ 32) (hne : A + j ≠ o + i) :
    r - BitVec.ofNat 64 A + BitVec.ofNat 64 i ≠ r - BitVec.ofNat 64 o + BitVec.ofNat 64 j := by
  intro e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at this
  omega

theorem inWin2 {r : BitVec 64} {D A i : Nat} (hD : D ≤ r.toNat) (hA : A ≤ D) (hi : i < A) :
    InRange (r - BitVec.ofNat 64 D) D (r - BitVec.ofNat 64 A + BitVec.ofNat 64 i) := by
  unfold InRange
  have hlt : D < 2 ^ 64 := Nat.lt_of_le_of_lt hD r.isLt
  have e : r - BitVec.ofNat 64 A + BitVec.ofNat 64 i - (r - BitVec.ofNat 64 D) = BitVec.ofNat 64 (D - A + i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e, BitVec.toNat_ofNat]
  omega

theorem inRange_ex {B p : BitVec 64} {n : Nat} (h : InRange B n p) : ∃ i, i < n ∧ p = B + BitVec.ofNat 64 i :=
  ⟨(p - B).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

variable [Host]

/-- **The attr's bytes** (56 at `dFrame + 32`): the dispatcher's window, not `IN_TASK`, none of its kept slots. -/
theorem attr_bytes {c : Ctx} (hc : CtxOk c) {p : BitVec 64} (hp : InRange (dFrame c + 32#64) attrSize p) :
    dW c p ∧ p ≠ inTaskOf c.m0.regs.fsBase.toBitVec ∧
      ∀ o j, dSlot o → j < 8 → p ≠ rspOf c.m0 - BitVec.ofNat 64 o + BitVec.ofNat 64 j := by
  obtain ⟨i, hi, rfl⟩ := inRange_ex hp
  have hi' : i < 56 := hi
  obtain ⟨hD0, -, -⟩ := hc.dstk
  have hD := hc.D
  rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, dFrame_add c 32 (by decide)]
  have hw := inWin2 (A := 136 - 32) hD0 (by omega) (by omega : i < 136 - 32)
  refine ⟨.inl hw, fun e ↦ hc.winIT (e ▸ hw.mono (Nat.le_add_right _ _)), fun o j ho hj ↦ ?_⟩
  unfold dSlot at ho
  exact sub_add_ne (by decide) (by omega) (by omega) (by omega) (by omega)

omit [Host] in
/-- An attr call's outcome: its writes, the caller returned with RAX 0. -/
theorem attr_out {stk : Nat} {img : List UInt8} {errno : BitVec 64 → BitVec 64 → Prop} {stack : Nat}
    {ext : Int64 → Option PoolFn} {a : Int64} {fn : PoolFn} (ha : ext a = some fn)
    (hf : fn = .attrInit ∨ fn = .attrDestroy ∨ fn = .attrSetStack) {σ σ' : CState} {i : Nat} {t : Thread}
    (ht : σ.threads i = some t) (hc : (poolOracleR stk img errno stack ext).call a i σ σ') :
    σ'.live = σ.live ∧ (∀ p, (σ'.mem.get? p).isSome = (σ.mem.get? p).isSome) ∧
      ∃ t', σ'.threads = setThread σ.threads i t' ∧ RetThread σ t t' .run ∧ reg t'.cpu .rax = 0 := by
  obtain ⟨⟨f0, t0, hf0, ht0, heff⟩, -⟩ := hc
  rw [ha] at hf0
  obtain rfl := Option.some.inj hf0
  obtain rfl := (Option.some.inj (ht0.symm.trans ht)).symm
  rcases hf with rfl | rfl | rfl
  · obtain ⟨-, hw, t', h1, h2, h3⟩ := heff
    exact ⟨hw.1, writesIn_dom hw, t', h1, h2, h3⟩
  · obtain ⟨-, hw, t', h1, h2, h3⟩ := heff
    exact ⟨hw.1, writesIn_dom hw, t', h1, h2, h3⟩
  · obtain ⟨-, -, hw, t', h1, h2, h3⟩ := heff
    exact ⟨hw.1, writesIn_dom hw, t', h1, h2, h3⟩

omit [Host] in
/-- A stuttering site of the dispatcher, its position moved to fewer sites left. -/
theorem stut_qd {c : Ctx} {ps : PS} {a : Aux} {b : Nat → Bool} (hb : b c.i0 = false) {q' : Nat}
    (h : stutD ps.d q' < stutD ps.d a.qd) : stut c ps { a with qd := q' } b < stut c ps a b := by
  unfold stut
  simp only [hb, Bool.false_eq_true, ite_false]
  omega

/-- **An attr call in the spawn loop** (directive `q`: 52, 57 or 67), a stuttering site. -/
theorem site_dAttr {O O2 : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    (hU : ∀ p, dW c p → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {k : Nat} (hph : ps.d = .spawn k) {q : Nat} (hq : a.qd = q)
    (hq3 : q = 52 ∨ q = 57 ∨ q = 67) {r : Run} (hr : f c.i0 = some r) (hat : r.at) {q' : Nat}
    (hst : stutD (.spawn k) q' < stutD (.spawn k) q)
    (hseg : ∀ s, dMap c s → s.pc = dA c.toEnv (q + 1) → DBase c 0 1 s → dSpawn c (if q = 67 then k + 1 else k) s →
      (q = 67 → rq s .rbp = 0#64) → (q ≠ 67 → rq s .rax = 0#64) →
      Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c (.spawn k) q', dW c, fun _ ↦ True⟩) :
    athreadStepR ((poolOracleR c.stk c.img c.errno c.ostack binPoolExt).join O2) c.errno c.F c.m0 U x c.i0
      fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, stut c ps a x.2) := by
  obtain ⟨t, ht, -, hbj, hg⟩ := h.dSite hr hat
  rw [hph, hq] at hg
  obtain ⟨hi, hs, hd, -⟩ := he.exts
  obtain ⟨l, fn, hl, hfn, hpc, hret, hB, hS, hrdi, hrsi, hbp⟩ : ∃ l fn, binPoolExt (lab l) = some fn ∧
      (fn = .attrInit ∨ fn = .attrDestroy ∨ fn = .attrSetStack) ∧ t.pc = lab l ∧
      retOf (locOf x.1.1 x.1.2 c.i0 t).data = dA c.toEnv (q + 1) ∧ DBase c 8 1 (locOf x.1.1 x.1.2 c.i0 t) ∧
      dSpawn c (if q = 67 then k + 1 else k) (locOf x.1.1 x.1.2 c.i0 t) ∧ reg t.cpu .rdi = dFrame c + 32#64 ∧
      (fn = .attrSetStack → reg t.cpu .rsi = 2097152#64) ∧ (q = 67 → reg t.cpu .rbp = 0#64) := by
    rcases hq3 with rfl | rfl | rfl
    · rcases hg with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e, -⟩ | ⟨-, -, ⟨h1, h2⟩, h3, h4, h5⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩
      all_goals first | exact absurd e (by decide) | exact ⟨_, _, hi, .inl rfl, h1, h2, h3, h4, h5, nofun, nofun⟩
    · rcases hg with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, -, ⟨h1, h2⟩, h3, h4, h5, h6⟩ | ⟨-, e, -⟩
      all_goals first
        | exact absurd e (by decide)
        | exact ⟨_, _, hs, .inr (.inr rfl), h1, h2, h3, h4, h5, fun _ ↦ h6, nofun⟩
    · rcases hg with ⟨e, -⟩ | ⟨-, ⟨h1, h2⟩, h3, h4, h5, h6⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩
      all_goals first
        | exact absurd e (by decide)
        | exact ⟨_, _, hd, .inr (.inl rfl), h1, h2, h3, h4, h5, nofun, fun _ ↦ h6⟩
  obtain ⟨hrsp0, hfs0, hf0, hown⟩ := h.dcallSite he hc hB hpc
  have hf : binPoolExt t.pc = some fn := hf0.trans hl
  have hmine : ∀ p, attrFp c.errno c.ostack t p → x.1.2.own p = .thread c.i0 := fun p hp ↦ by
    rcases hp with hp | hp | hp
    · rw [hrdi] at hp
      exact h.ghost.disp p (dW_dRegion (attr_bytes hc hp).1)
    · exact hown p (.inl hp)
    · exact hown p (.inr hp)
  have hex : ∃ σ', (poolOracleR c.stk c.img c.errno c.ostack binPoolExt).call t.pc c.i0 x.1.1 σ' := by
    obtain ⟨σ', hσ'⟩ := attr_total (stk := c.stk) (img := c.img)
      (scratch := fun t p ↦ InRange (rspOf t.cpu - BitVec.ofNat 64 c.ostack) c.ostack p ∨ c.errno t.fs p) hf hfn ht
      (fun k hk ↦ mapped_own h.ghost (hmine _ (.inl (inRange_of_lt hk))))
      (fun e ↦ by rw [hrsi e]; decide)
    exact ⟨σ', hσ', t, ht, fun k hk ↦ mapped_own h.ghost (hown _ (.inl (inRange_of_lt hk))),
      fun p hp ↦ mapped_own h.ghost (hown p (.inr hp))⟩
  refine athread_ext ht hbj (hc.extFn _ (by rw [hf]; simp)) (by simp [poolOracleR, hf])
    (localCallR_attr hf hfn ht hmine hex) hex fun σ' hcall ↦ ?_
  have hm := attr_frame hf hfn ht hcall
  have hmK : ∀ p, σ'.mem[p]? ≠ x.1.1.mem[p]? → dW c p ∧ p ≠ inTaskOf c.m0.regs.fsBase.toBitVec ∧
      ∀ o j, dSlot o → j < 8 → p ≠ rspOf c.m0 - BitVec.ofNat 64 o + BitVec.ofNat 64 j := fun p hp ↦ by
    rcases hm p hp with hp | hp | hp
    · rw [hrdi] at hp
      exact attr_bytes hc hp
    · obtain ⟨h1, h2, h3⟩ := d_scr he hc hrsp0 hfs0 (.inl hp)
      exact ⟨h1, h2, fun o j ho hj ↦ h3 o j (by unfold dSlot at ho; omega) hj⟩
    · exact d_scrK he hc hrsp0 hfs0 (.inr hp)
  obtain ⟨hlive, hdom, t', hthr, hr', hrax⟩ := attr_out hf hfn ht hcall
  refine ⟨fun p hp ↦ hmine p (hm p hp), ?_⟩
  have hnp : ps.d ≠ .publish := by rw [hph]; exact fun e ↦ by cases e
  exact d_callI (d' := ps.d) (q' := q') (bud := ps.budget) he hc hU hinv h ht hbj hB rfl rfl rfl hnp hnp
    (by rw [hph]; rfl) (by rw [hph]; rfl) (fun b hb ↦ by rw [hph] at hb; cases hb)
    (fun hp ↦ by rw [hph] at hp; cases hp) (by rw [hr'.2.2.2.2.2.2]) hr'
    (by rw [hr'.2.2.1, hph]; rfl) hthr hlive hmK hdom
    (fun s hs hm hpc' hB' hk ↦ by
      rw [hph]
      exact hseg s hm (hpc'.trans hret) hB' (dSpawn_keep hk hS) (fun e ↦ (hk.1 .rbp rfl).trans (hbp e))
        fun _ ↦ by subst hs; exact hrax)
    (.inr ⟨rfl, stut_qd hbj (by rw [hph, hq]; exact hst)⟩)

end

end X86.Conc.Rel
