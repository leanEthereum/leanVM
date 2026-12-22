module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitJoinWalk
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitJoin

/-!
# `Witness::prove`'s inline dispatches: the dispatch's end (x86-64)

`done_of`: whichever way a dispatch went (the pool's path, the trampoline's call, no task), the
machine at `DispSite.done` is at the dispatch's end (`AtDone`), when the publication kept memory as
`PubKeep` says (to the call's entry `m`), the call (`m → m'`) stepped the runtime and wrote only its
stack (the frame's lowest `16` bytes and the callees' stack below the frame), the pool's bytes
`X`, the output's bytes `Bf` and the memory the runtime may change, and the join (`m' → st`) wrote
only `IN_TASK` (cleared) and the `Pool`, leaving the pool between two dispatches.

`rtStep_refl` gives the call of a dispatch with no task: nothing.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverAsm.Statement.TranscriptTier (Region)

public section

variable [Host] {K : DispSite} {k : Nat} {c : Call} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st0 : MachineState}
  {W : BitVec 64 → Prop} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {σc : RtState}
  {n : Nat} {sh : MachineState}

/-- The head's slots are among the site's slots. -/
@[expose] def hslotsOk (K : DispSite) : Bool := K.hslots.all fun s ↦ decide (s ∈ K.slots)

/-- **The runtime stepped by nothing.** -/
theorem rtStep_refl {d : MachineData} (hrun : RunAt c lines bl (sp1 c) σc d) :
    RtStep c.rt c.X.T c.X.tbs c.X.off σc lines σc lines d d :=
  ⟨⟨hrun.frame.2.1, hrun.frame.2.2.1, hrun.frame.2.2.2.2.2⟩, hrun.disp.tls,
    fun i hi _ hp ↦ .inr (.inr ⟨i, hi, hp⟩), fun _ hb _ ↦ hb, fun _ hp ↦ .inl hp,
    fun _ hb hn ↦ absurd hb hn⟩

/-- A frame byte from region `0`'s `16`: on the call's stack, in neither the frame's lowest `16`
bytes nor the callees' stack below the frame. -/
theorem frame_hi (he : Entry c) {o : Nat} (h16 : 16 ≤ o) (ho : o < 2016) :
    scratchRet c.m0 c.n (c.base + BitVec.ofNat 64 o) ∧
      ¬ InRange c.base 16 (c.base + BitVec.ofNat 64 o) ∧
      ¬ InRange c.lo (c.S - 8) (c.base + BitVec.ofNat 64 o) := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hb : (c.base + BitVec.ofNat 64 o).toNat = c.base.toNat + o := toNat_add_ofNat _ _ (by omega)
  refine ⟨he.frame_stack ho, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hb] at h
    omega
  · have := (he.out_stack h).2
    omega

/-- The frame's lowest `16` bytes are the frame's. -/
theorem low_frame {q : BitVec 64} (he : Entry c) (h : InRange c.base 16 q) : InRange c.base 2016 q := by
  have := he.rsp_toNat
  unfold InRange at h ⊢; omega

/-- **The dispatch's end.** -/
theorem done_of (he : Entry c) (hh : AtHead K k c A P g st0 W lines bl σc n sh)
    (hsl : slotsOk K = true) (hhs : hslotsOk K = true) (hpos : ∀ b ∈ bl, 0 < b.2) {Bf : BitVec 64 → Prop}
    (hBf : ∀ q, Bf q → ∃ b ∈ bl, InRange b.1 b.2 q)
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    {sl : List (Nat × Nat × DVal)} (hsub : ∀ s ∈ K.hslots, s ∈ sl) {m m' : MachineData}
    {st : MachineState} (hk1 : PubKeep K c sl sh.data m.dmem) {σ' : RtState}
    {lines' : Nat → BitVec 64 × Nat} (hst : RtStep c.rt c.X.T c.X.tbs c.X.off σc lines σ' lines' m m')
    (hk2 : Kept m.dmem m'.dmem) {S : Nat} {X : BitVec 64 → Prop}
    (hs2 : SameOutside m.dmem m'.dmem
      (fun q ↦ scratch m S q ∨ X q ∨ Bf q ∨ RtMem σc c.X.T lines m.dmem q))
    (hS : ∀ q, scratch m S q → InRange c.base 16 q ∨ InRange c.lo (c.S - 8) q)
    (hX : ∀ q, X q → 2 ≤ c.X.T ∧ InRange c.X.p poolBytes q)
    (hval : Val σc lines σ' lines' m m') (hk3 : Kept m'.dmem st.data.dmem)
    (hs3 : SameOutside m'.dmem st.data.dmem
      (fun q ↦ q = c.X.it ∨ (2 ≤ c.X.T ∧ InRange c.X.p poolBytes q)))
    (hit : st.data.dmem.get? c.X.it = some 0)
    (hpool : 2 ≤ c.X.T → PoolAt c.X.p c.X.wp c.X.T st.data.dmem)
    (harr : 2 ≤ c.X.T → ∀ q, InRange c.X.wp (workerBytes * c.X.T) q →
      st.data.dmem.get? q = sh.data.dmem.get? q)
    (hpc : st.pc = Host.addrOf (k + K.done)) (hrsp : rspOf st.data = c.base + 16#64)
    (hdf : st.data.df = false) (hregs : ∀ r ∈ K.outRegs, reg st.data r.1 = r.2.eval c sh.data) :
    AtDone K k c A P g st0 W lines bl σc Bf Val sh.data σ' lines' st := by
  set d0 := sh.data with hd0
  have hrun := hh.away.run
  have hdisp := hrun.disp
  obtain ⟨h1, h2, h3, h4, hn, hS0⟩ := he.rsp_toNat
  have hstS : ∀ q, scratchRet c.m0 c.n q → ¬ c.X.Shared lines d0.dmem q := fun q hq ↦
    hrun.stackX q (.inl hq)
  have hkm : Kept d0.dmem m.dmem := hk1.kept
  -- A stack byte off the lowest `16` and the callees' stack: kept by the call and the join.
  have hcall : ∀ q, scratchRet c.m0 c.n q → ¬ InRange c.base 16 q → ¬ InRange c.lo (c.S - 8) q →
      m'.dmem.get? q = m.dmem.get? q := fun q hq h16 hlo ↦ hs2 q fun hx ↦ by
    rcases hx with hx | hx | hx | hx
    · exact (hS q hx).elim h16 hlo
    · exact hstS q hq (.inl (.inl ⟨(hX q hx).1, .inl (hX q hx).2⟩))
    · obtain ⟨b, hb, hin⟩ := hBf q hx
      exact he.block_not_stack hrun hb hin hq
    · rcases hx with hx | hx | ⟨i, hi, hin⟩
      · exact KeccakGkr.Frame.not_own he.rt hrun.frame (fun _ hp ↦ (he.oldLine_off hp).1) hq hx
      · exact KeccakGkr.not_isNone_of_isSome (hkm q (hh.away.kept _ (hh.away.at0.kept _
          (he.stack_mapped hq)))) hx
      · exact hstS q hq (.inl (.inr (.inr ⟨i, hi, hin⟩)))
  have hjoin : ∀ q, scratchRet c.m0 c.n q → st.data.dmem.get? q = m'.dmem.get? q :=
    fun q hq ↦ hs3 q fun hx ↦ hx.elim (fun he' ↦ hstS q hq (shared_it he'))
      fun hp ↦ hstS q hq (.inl (.inl ⟨hp.1, .inl hp.2⟩))
  have hsl8 : ∀ s ∈ K.slots, 16 ≤ s.1 ∧ s.1 + s.2.1 ≤ 2008 ∧ 0 < s.2.1 := fun s hs ↦ by
    have := List.all_eq_true.mp hsl s hs
    simp only [decide_eq_true_eq] at this
    omega
  -- The bytes a dispatch writes are outer memory or the frame's.
  have hDW : ∀ q, DispW K c d0 q → InRange c.base 2008 q ∨ Out c q ∨ Unm c.m0 q := fun q hq ↦ by
    rcases hq with hq | hq | ⟨s, hs, hin⟩ | ⟨hT, hq⟩ | hq
    · exact .inr (.inl (.inr (.inr (.inr (.inl (by
        rw [hq]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _))))))
    · exact .inl (by unfold InRange at hq ⊢; omega)
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hin
      have := hsl8 s hs
      have hb := toNat_add_ofNat c.base s.1 (by omega)
      have hb' := toNat_add_ofNat (c.base + BitVec.ofNat 64 s.1) j (by rw [hb]; omega)
      refine .inl ?_
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hb', hb]
      omega
    · exact .inr (.inl (.inr (.inr (.inl ⟨hT, (ProverX64V3Clmul.Runtime.poolMem_congr (hrun.arr hT) q).mp hq⟩))))
    · exact .inr (.inl (.inr (.inl hq)))
  have hDWS : ∀ q, (q = c.X.it ∨ (2 ≤ c.X.T ∧ InRange c.X.p poolBytes q)) → DispW K c d0 q :=
    fun q hq ↦ hq.elim .inl fun ⟨hT, hp⟩ ↦ .inr (.inr (.inr (.inl ⟨hT, .inl hp⟩)))
  -- Memory since the head: changed only in `DispW`, `Bf` and the runtime's memory at the head.
  have hsame : SameOutside d0.dmem st.data.dmem
      (fun q ↦ DispW K c d0 q ∨ Bf q ∨ RtMem σc c.X.T lines d0.dmem q) := fun q hq ↦ by
    have e3 := hs3 q fun hx ↦ hq (.inl (hDWS q hx))
    have e2 := hs2 q fun hx ↦ by
      rcases hx with hx | hx | hx | hx
      · rcases hS q hx with h' | h'
        · exact hq (.inl (.inr (.inl h')))
        · exact hq (.inl (.inr (.inr (.inr (.inr h')))))
      · exact hq (.inl (.inr (.inr (.inr (.inl ⟨(hX q hx).1, .inl (hX q hx).2⟩)))))
      · exact hq (.inr (.inl hx))
      · rcases hx with hx | hx | hx
        · exact hq (.inr (.inr (.inl hx)))
        · exact hq (.inr (.inr (.inr (.inl (isNone_of_kept hkm hx)))))
        · exact hq (.inr (.inr (.inr (.inr hx))))
    refine e3.trans (e2.trans ?_)
    by_cases hin : InRange c.base 2016 q
    · exact hk1.frame q (fun h ↦ hq (.inl h)) hin
    · exact hk1.same q fun hx ↦ by
        rcases hx with hx | hx | hx | hx
        · exact hq (.inl (.inl hx))
        · exact hin hx
        · exact hq (.inl (.inr (.inr (.inr (.inl hx)))))
        · exact hq (.inl (.inr (.inr (.inr (.inr hx)))))
  have hkst : Kept d0.dmem st.data.dmem := fun q hq ↦ hk3 q (hk2 q (hkm q hq))
  have hW1 : ∀ q, (q = c.X.it ∨ InRange c.base 2016 q ∨
      (2 ≤ c.X.T ∧ PoolMem c.X.p c.X.wp c.X.T d0.dmem q) ∨ InRange c.lo (c.S - 8) q) → PubW c d0 q :=
    fun q hq ↦ by
      rcases hq with hq | hq | hq | hq
      · exact .inr (.inr (by rw [hq]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _))
      · exact .inl (frame_scratch he hq)
      · exact .inr (.inl hq)
      · exact .inl (he.out_stack hq).1
  have hit0 : d0.dmem.get? c.X.it = some 0 := by
    have := (ProverX64V3Clmul.Runtime.wordAt_zero_iff.mp hdisp.pub.inTask) 0 (by decide)
    rwa [BitVec.add_zero] at this
  refine ⟨hpc, hrsp, hdf, hregs, ⟨m, m', hval, fun q hq ↦ hs3 q fun hx ↦ hq (hDWS q hx)⟩,
    fun s hs ↦ ?_, ⟨hkst, hsame⟩, fun nb hnb ↦ ?_⟩
  · -- the head's slots
    have hs' := hsl8 s (List.all_eq_true.mp hhs s hs |> of_decide_eq_true)
    refine (hk1.slots s (hsub s hs)).of_agree fun i hi ↦ ?_
    rw [add_add_ofNat]
    obtain ⟨f1, f2, f3⟩ := frame_hi he (o := s.1 + i) (by omega) (by omega)
    exact (hjoin _ f1).trans (hcall _ f1 f2 f3)
  · -- away from the cuts
    have hrun' := RunAt.of_disp he hrun hkm hk1.same hW1 hst hk2 hs2
      (fun q hq ↦ (hS q hq).elim (fun h ↦ frame_scratch he (low_frame he h)) fun h ↦ (he.out_stack h).1)
      (fun q hq ↦ ⟨(hX q hq).1, .inl (hX q hq).2⟩) hBf hk3 hs3
      (fun q hq ↦ hq.elim (fun h ↦ .inr (.inr (by rw [h]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)))
        fun ⟨hT, hp⟩ ↦ .inr (.inl ⟨hT, .inl hp⟩))
      hpool (hit.trans hit0.symm) harr hpos hnb
    refine hh.away.step hkst hsame (W' := InRange c.base 2008) (fun q hq ↦ ?_) (fun q hq ↦ .inl hq)
      hrun' hdf
    rcases hq with hq | hq | hq
    · exact hDW q hq
    · obtain ⟨b, hb, hin⟩ := hBf q hq
      exact .inr (hrun.block_out hb hin)
    · rcases hq with hq | hq | ⟨i, hi, hin⟩
      · exact .inr (hrun.born_out (.inl hq))
      · exact .inr (hrun.born_out (.inr hq))
      · rcases hrun.linesFrom i hi q hin with h' | h' | h'
        · exact .inr (.inl (.inl h'))
        · exact .inr (.inr h')
        · exact .inr (.inl (.inr (.inr (.inr (.inr h')))))

end

end ProverX64V3Clmul.KeccakGkr.Prove
