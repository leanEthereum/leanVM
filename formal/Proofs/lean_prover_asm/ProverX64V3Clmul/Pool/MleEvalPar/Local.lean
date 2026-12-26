module

public import ProverX64V3Clmul.Pool.MleEvalPar.Head
public import ProverX64V3Clmul.Pool.MleEvalPar.Eval
public import ProverAsm.Heavy

/-!
# `mle_eval_par`'s dispatch from the pool's one contract (x86-64)

`mle_run`: the trampoline's confined walk (`ClaimRunTls`): the prologue, one call of `__tls_get_addr`, then the rows. A
claim reads its number in its own thread's block, the job's words and tables and its worker's slot, and writes only the
slot and its stack. `mle_dispatch`: the dispatch under `DrainSpecMachine`. That the sum of the slots does not
depend on how the rows are split among the workers is `mlePost_of_drain`.
-/

namespace ProverX64V3Clmul.Pool.MleEvalPar

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure1
open ProverAsm.Runtime

@[expose] public section

/-- What every claim reads and none writes: the tables, the words, the byte `low_vars`, the constant, the `tls_index`. -/
def MleR [Kraken.Labels] (y : MleLayout) (p : BitVec 64) : Prop :=
  y.Reads p ∨ (∃ w ∈ y.words, InRange w.1 8 p) ∨ InRange y.lvp 1 p ∨ InRange (addrOf mleConst) 16 p ∨
    InRange (addrOf mleTlsIndex) 16 p

/-- The job's bytes: the slots and what the claims read. -/
def MleJob [Kraken.Labels] (y : MleLayout) (p : BitVec 64) : Prop := y.Slots p ∨ MleR y p

/-- Worker `w`'s slot. -/
def mleV (y : MleLayout) (w : Nat) (p : BitVec 64) : Prop := w < y.T ∧ InRange (y.slot w) 32 p

end

public section

theorem mleJ_split [Kraken.Labels] {y : MleLayout} {cell p : BitVec 64} (h : MleJ y cell p) :
    MleJob y p ∨ InRange cell 8 p := by
  rcases h with h | h | h | h | h | h | h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr (.inl h))))
  · exact .inl (.inr (.inr (.inr (.inr (.inl h)))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr h)))))
  · exact .inr h

/-- What the claims read and none writes is no slot. -/
theorem mleR_notSlot [Kraken.Labels] {y : MleLayout} {d : DataMem} (h : MleInv y d) {p : BitVec 64} (hp : MleR y p) :
    ¬ y.Slots p :=
  hp.elim (fun hp hs ↦ h.ok.apart p hs hp) (inv_notSlot h)

variable [Host] {k S S' : Nat} {y : MleLayout}

/-- **The trampoline's confined walk**, with one call of `__tls_get_addr`. -/
theorem mle_run (hp : Placed code k) {kE : Nat} (hpE : Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kE)
    {rt : Runtime} (hb : rt.budget ≤ S') (hS' : 24 ≤ S') (hS : S' + 152 ≤ S) (tbs : Nat → BitVec 64) (vt cell : BitVec 64)
    (stop : MachineState → Prop) :
    ClaimRunTls rt S y.T tbs (mleJob y vt) cell (MleInv y) (MleJob y) (mleEff (mleEv y) y) (slotW (mleV y)) (fun _ ↦ MleR y)
      (fun _ ↦ 1) stop := by
  intro c hc m hm _ hn
  obtain ⟨hrdi, hrsi, hrdx, hst, hal, hJ, -, hinv, -, hdf⟩ := hm
  have hS152 : 152 ≤ S := by omega
  have h1 := hst.1
  have h2 := hst.2.1
  have hfb := fb_toNat (m := m) (by omega)
  have hx : Ctx S S' y (tbs c.worker + addrOf mleWorkerDtpoff) m c :=
    ⟨hS, hst, hal, hinv, hc, hn.word, hn.noWrap, fun i hi h ↦ hn.job _ (inRange_self_add hi (by decide)) (.inl h),
      fun p hs hp ↦ (mleJ_split hp).elim (hJ p hs) fun h ↦ hn.stack p h hs, hrsi, hrdx, hdf⟩
  -- The claim's own bytes hold what the trampoline accesses.
  have hmine : ∀ p, MleJ y (tbs c.worker + addrOf mleWorkerDtpoff) p → ¬ y.Slots p ∨ InRange (y.slot c.worker) 32 p →
      Mine S (tbs c.worker) (MleR y) (mleV y c.worker) m p := fun p hp hs ↦ by
    rcases mleJ_split hp with (h | h) | h
    · exact .inr (.inl ⟨hc.2.2, hs.resolve_left fun h' ↦ h' h⟩)
    · exact .inl h
    · exact .inr (.inr (.inr h))
  have ha : MleIn S y (tbs c.worker + addrOf mleWorkerDtpoff) c.worker m
      (Mine S (tbs c.worker) (MleR y) (mleV y c.worker) m) (fun q ↦ mleV y c.worker q ∨ scratchRet m S q) :=
    ⟨fun p hp hs ↦ hmine p hp (.inl hs), fun p h ↦ ⟨.inr (.inl ⟨hc.2.2, h⟩), .inl ⟨hc.2.2, h⟩⟩,
      fun p h ↦ ⟨.inr (.inr (.inl h)), .inr h⟩⟩
  have hdata : ∀ i < 16, MleR y (y.data + BitVec.ofNat 64 i) := fun i hi ↦ by
    rcases Nat.lt_or_ge i 8 with h | h
    · exact .inr (.inl ⟨(y.data, y.s.toNat), by simp [MleLayout.words], inRange_self_add h (by decide)⟩)
    · refine .inr (.inl ⟨(y.data + 8#64, y.cl.toNat), by simp [MleLayout.words], ?_⟩)
      have := inRange_self_add (a := y.data + 8#64) (n := 8) (i := i - 8) (by omega) (by decide)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at this
  have hrel : ∀ a p : BitVec 64, a + BitVec.ofNat 64 (p - a).toNat = p := fun a p ↦ by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have hfrS : ∀ p, InRange (fb m) 152 p → scratchRet m S p := fun p h ↦
    frame_inStack' hst hS152 (by unfold InRange at h ⊢; omega)
  show TlsGo _ _ _ _ _ _ _ _ _ 1 _
  rw [TlsGo]
  refine (Eventually.of_imp (fun _ _ h ↦ Or.inl (step1Acc_iff.mp h)) (entry_pro hp hS152 hst hrdi hinv
    (fun p hs h ↦ hJ p hs (.inr (hrel y.data p ▸ hdata _ h))) (fun i hi ↦ .inl (hdata i hi))
    fun i hi ↦ ha.stk _ (frame_inStack hst hS152 hi))).monoR fun st1 hat ↦ .inr ?_
  have hk1 := hat.kept
  obtain ⟨hstk1, hscr1⟩ := call_stack hS hst hat.rsp fun p hp ↦ hk1 _ (LocalJob.mapped_at hst.2.2 hp)
  refine ⟨⟨fun q hq ↦ hat.same q fun h ↦ hq (.inr (hfrS q h)), hk1⟩, S', ⟨hb, hat.pc, hstk1, hscr1,
    fun q hq ↦ .inr (.inr (.inr (.inr (hat.rdi ▸ hq)))), by rw [hat.rdi]; exact fun i hi ↦ hk1 _ (hinv.tls_mapped i hi),
    by rw [hat.rdi]; exact hinv.tls_noWrap, hat.df.trans hdf⟩, fun st' d' hback hag hJd ↦ ?_⟩
  -- The callee's stack is below the frame's words.
  have habove : ∀ o, 8 ≤ o → o < 160 → ¬ scratch st1.data S' (fb m + BitVec.ofNat 64 o) := fun o ho1 ho2 h ↦ by
    unfold scratch InRange at h
    rw [hat.rsp] at h
    unfold fb stackBelow at h
    bv_omega
  have hframe : ∀ o, 8 ≤ o → o < 160 → d'.get? (fb m + BitVec.ofNat 64 o) = st1.data.dmem.get? (fb m + BitVec.ofNat 64 o) :=
    fun o ho1 ho2 ↦
      have hs := (ha.stk _ (frame_inStack hst hS152 ho2)).1
      (hag _ hs).trans (hback.mem _ hs (habove o ho1 ho2))
  have hword : ∀ o v, 8 ≤ o → o + 8 ≤ 160 → WordAt st1.data.dmem (fb m + BitVec.ofNat 64 o) 8 v →
      WordAt d' (fb m + BitVec.ofNat 64 o) 8 v := fun o v ho1 ho2 hw ↦ hw.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hframe _ (by omega) (by omega)
  have hT : MemIn S y (tbs c.worker + addrOf mleWorkerDtpoff) c.worker m d' := by
    refine ⟨fun p hpJ hs ↦ ?_, fun p hpJ ↦ ?_, ?_, fun j hj ↦ ?_⟩
    · have hnot : ¬ scratchRet m S p := fun h ↦ hx.J p h hpJ
      rw [hag p (hmine p hpJ hs), hback.mem p (hmine p hpJ hs) fun h ↦ hnot (hscr1 p (BarFix.toRet h)),
        hat.same p fun h ↦ hnot (hfrS p h)]
    · have hmap : ∀ q, Mine S (tbs c.worker) (MleR y) (mleV y c.worker) m q → (m.dmem.get? q).isSome →
          (d'.get? q).isSome := fun q hq hm ↦ by rw [hag q hq]; exact hback.mapped q hq (hk1 q hm)
      rcases hpJ with h | h
      · exact hmap p (.inr (.inr (.inl h))) (LocalJob.mapped_at hst.2.2 h)
      · rcases mleJ_split h with h' | h'
        · exact hJd p h'
        · exact hmap p (.inr (.inr (.inr h'))) (J_mapped hx h)
    · obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hat.saves
      exact ⟨hword 104 _ (by decide) (by decide) s1, hword 112 _ (by decide) (by decide) s2,
        hword 120 _ (by decide) (by decide) s3, hword 128 _ (by decide) (by decide) s4,
        hword 136 _ (by decide) (by decide) s5, hword 144 _ (by decide) (by decide) s6⟩
    · have e : rspOf m + BitVec.ofNat 64 j = fb m + BitVec.ofNat 64 (152 + j) := by
        unfold fb stackBelow; bv_omega
      rw [e, hframe _ (by omega) (by omega), hat.same _ fun h ↦ by unfold InRange fb stackBelow at h; bv_omega]
  have hrax : reg st'.data .rax = tbs c.worker := by
    have hw : WordAt st1.data.dmem (addrOf mleTlsIndex + 8#64) 8 0 := hinv.tls_off.of_agree fun i hi ↦
      hat.same _ fun h ↦ hJ _ (hfrS _ h) (.inr (.inr (.inr (.inr (.inr (by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact inRange_self_add (by omega) (by decide)))))))
    rw [hback.rax, hat.rdi, hw.2]
    exact BitVec.add_zero _
  rw [TlsGo]
  refine Eventually.of_imp (fun _ _ h ↦ Or.inl (step1Acc_iff.mp h)) ?_
  refine Eventually.bindR (run_epi (cell := tbs c.worker + addrOf mleWorkerDtpoff) hp (Eval.eval_spec hpE hS') hx ha rfl
    (st := ⟨{ st'.data with dmem := d' }, st'.pc⟩) hT (hback.pc.trans hat.ret)
    (hback.rsp.trans (by rw [hat.rsp, BitVec.add_assoc]; rfl)) ((hback.regs .rbx rfl).trans hat.rbx)
    ((hback.regs .r15 rfl).trans hat.r15) ((hback.regs .r14 rfl).trans hat.r14) ((hback.regs .r12 rfl).trans hat.r12) hrax
    hback.df) fun st2 h2 ↦ (epi_run hx ha hT hp h2).monoR fun st3 ⟨hpc3, hsp3, hsv3, hsl3, hso3, hk3, hdf3⟩ ↦ .inr ?_
  refine ⟨⟨fun q hq ↦ ?_, fun q h ↦ hk3 q (h2.mid.2 q h)⟩, hpc3, hsp3, hsv3, hdf3, fun q hq ↦ ?_⟩
  · have hns : ¬ InRange (y.slot c.worker) 32 q := fun h ↦ hq (.inl ⟨hc.2.2, h⟩)
    refine (hso3 q hns).trans (h2.mid.1 q fun h ↦ h.elim (fun h ↦ hq (.inr ?_)) hns)
    unfold Low at h
    unfold scratchRet InRange at *
    omega
  · rw [get?_mleEff, ite_eq_left ⟨hc, hq.2⟩]
    have := hsl3 _ hq.2
    rwa [hrel] at this

/-- **The claims fold into the slots**: the slots are apart from each other and from what the claims read. -/
theorem mle_folds {cell : BitVec 64} (hok : MleOk y)
    (hcell : ∀ i < 8, ¬ y.Slots (cell + BitVec.ofNat 64 i) ∧ ¬ MleR y (cell + BitVec.ofNat 64 i))
    (happ : ∀ p, MleR y p → ¬ y.Slots p) :
    Folds y.T y.rows cell (MleInv y) (MleJob y) (mleEff (mleEv y) y) (mleV y) (fun _ ↦ MleR y) := by
  have hc := mle_confined (mleEv y) (cell := cell) (mleEv_local hok)
    (fun i hi ↦ ⟨(hcell i hi).1, fun h ↦ (hcell i hi).2 (.inl h)⟩) hok
  refine ⟨⟨hc.1, fun c d d' hdd ↦ hc.2.1 c d d' fun p hp ↦ hdd p (hp.elim (fun h ↦ h.imp_left .inl) .inr),
      fun c i hi ↦ ⟨(hc.2.2 c i hi).1, (hcell i hi).2⟩⟩,
    fun w w' q h h' ↦ ?_, fun _ _ q _ h h' ↦ happ q h (slot_in hok h'.1 h'.2), fun _ _ _ h ↦ .inl (slot_in hok h.1 h.2),
    fun c d h ↦ mle_invFrame y d _ h (mle_kept _ y c d) fun q hq ↦ hc.1 c d q fun h ↦ hq ⟨c, h⟩,
    fun d0 h0 c d _ hag hm ↦ mleInv_of_mapped h0 (fun p hp ↦ hm p ?_) fun p hp ↦ hag p (.inl (.inr hp))⟩
  · exact Classical.byContradiction fun hne ↦
      mle_raceFree hok ⟨0, 0, w⟩ ⟨0, 0, w'⟩ ⟨hne, .inl (Nat.le_refl 0)⟩ q h (.inr h')
  · rcases hp with hp | hp | hp | hp
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inr (.inr (.inl hp))))
    · exact .inr (.inr (.inr (.inr (.inr hp))))

/-- **`mle_eval_par`'s dispatch from the pool's one contract**, from the opening of the dispatch to the end of the site's wait. The claims
read their own threads' numbers, which do not wrap around (`PoolReady`). -/
theorem mle_dispatch (hp : Placed code k) {kE : Nat} (hpE : Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kE)
    {rt : Runtime} {off : Nat} {cell wp : BitVec 64} (hd : DrainSpecMachine rt S cell off) (hb : rt.budget ≤ S') (hS' : 24 ≤ S')
    (hS : S' + 152 ≤ S) {σ : RtState} {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {vt : BitVec 64}
    {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop}
    (hA : DispatchAt rt S y.T tbs off (mleJob y vt) cell σ lines wp o m slot priv out J₀ I stop) (hinv : MleInv y m.dmem)
    (hcell : ∀ i < 8, ¬ y.Slots (cell + BitVec.ofNat 64 i) ∧ ¬ MleR y (cell + BitVec.ofNat 64 i))
    (hJ : ∀ stk mem, JobOk (dispOf rt S y.T tbs off (mleJob y vt) cell σ lines 0 m slot priv stop stk mem) (MleJob y)
      (fun _ ↦ MleR y) (slotW (mleV y)))
    (hnw : ∀ w < y.T, NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S y.T (mleJob y vt) 0 (mleEff (mleEv y) y) (LateFree σ wp y.T tbs) rt σ tbs off lines m
        { m with dmem := st.data.dmem } σ' lines') ∧ Woken y.T wp σ.thr m.dmem st.data.dmem) o :=
  (mle_run hp hpE hb hS' hS tbs vt cell stop).dispatch hd hA (mle_folds hinv.ok hcell fun _ ↦ mleR_notSlot hinv) hJ hnw hinv

#guard_axioms mle_dispatch

end

end ProverX64V3Clmul.Pool.MleEvalPar
