module

public import ProverX64V3Clmul.Mle.FillTab.Task

/-!
# The run's state across the dispatch's claims

Between `IN_TASK`'s set and its clear the machine's memory `M` is the run's `dz` but at `IN_TASK`.
The claims, run by `drain` or by the inline call of the trampoline, take the runtime from `σc` with
the scratches `linesc` to `σ'` and `lines'` (`RtStep`) and change `M` only at bytes the run may
write (`A`) and at the memory the runtime may change (`RtMem`). With the run's memory `dz'` after
them (`M'` but at `IN_TASK`) holding the dispatch's shared memory again, the run's state holds
there (`Mid.of_rtStep`).
-/

namespace ProverX64V3Clmul.Mle.FillTab

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr (Frame)

public section

variable [Kraken.Labels] {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {r : List E} {m0 : MachineData} {σc : RtState}
  {linesc : Nat → BitVec 64 × Nat}

/-- `d` with `IN_TASK` cleared. -/
def clearIt (X : Disp) (d : DataMem) : DataMem := d.insert X.it 0

theorem clearIt_get? (X : Disp) (d : DataMem) (q : BitVec 64) :
    (clearIt X d).get? q = if X.it = q then some 0 else d.get? q := by
  unfold clearIt
  simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]

theorem clearIt_ne {X : Disp} {d : DataMem} {q : BitVec 64} (hq : q ≠ X.it) :
    (clearIt X d).get? q = d.get? q := by
  rw [clearIt_get?, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hq)]

theorem clearIt_it (X : Disp) (d : DataMem) : (clearIt X d).get? X.it = some 0 := by
  rw [clearIt_get?, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

theorem kept_clearIt {X : Disp} {d : DataMem} : Kept d (clearIt X d) := fun q hq ↦ by
  rw [clearIt_get?]; split <;> simp_all

/-- **The run's state after the claims**: the claims' step `mM` to `mM'` writes `A` and the
runtime's memory and leaves the hole alone; before it and after it the machine's memory is `dz` and
`dz'` but at `IN_TASK` and the mapped bytes `B` (the pool's publication and join, the frame's words,
the wake's stack). -/
theorem Mid.of_rtStep {m m' mM mM' : MachineData} {dz dz' : DataMem} {B : BitVec 64 → Prop}
    (h : Mid rt S σ X lines r m0 σc linesc m) (hpre : FillTabPre rt S Sc σ X lines r m0)
    (hdz : m.dmem = dz) (hag : ∀ q, q ≠ X.it → ¬ B q → mM.dmem.get? q = dz.get? q)
    (hkM : Kept dz mM.dmem) {σ' : RtState} {lines' : Nat → BitVec 64 × Nat}
    (hst : RtStep rt X.T X.tbs X.off σc linesc σ' lines' mM mM')
    (hk : KeptOff (RtMem σc X.T linesc mM.dmem) mM.dmem mM'.dmem)
    (hhk : HoleKept mM mM') (hBm : ∀ q, B q → (dz.get? q).isSome)
    {A : BitVec 64 → Prop}
    (hso : SameOutside mM.dmem mM'.dmem (fun q ↦ A q ∨ RtMem σc X.T linesc mM.dmem q))
    (hA : ∀ q, A q → Wf S σ X lines r m0 q ∧ GotApart q 1 ∧ ¬ σc.own q ∧
      ¬ InRange (fb m0 + BitVec.ofNat 64 192) 56 q)
    (hB : ∀ q, B q → Wf S σ X lines r m0 q ∧ GotApart q 1 ∧ ¬ σ'.own q ∧
      ¬ InRange (fb m0 + BitVec.ofNat 64 192) 56 q)
    (hdz' : m'.dmem = dz') (hag' : ∀ q, q ≠ X.it → ¬ B q → dz'.get? q = mM'.dmem.get? q)
    (hk' : Kept mM'.dmem dz') (hdisp : DispAt X σ' lines' dz')
    (hsi : 2 ≤ X.T → CallSince X.T X.p X.wp [] σc linesc dz σc linesc dz') :
    Mid rt S σ X lines r m0 σ' lines' m' := by
  subst hdz hdz'
  obtain ⟨hrt', -, hnl, hlv, hown, -, hthr⟩ := hst
  have hitS : ∀ {d : DataMem} {ls : Nat → BitVec 64 × Nat}, X.Shared ls d X.it := fun {d ls} ↦
    .inr (.inl (.inr (.inl (inRange_self _))))
  have hitW : Wf S σ X lines r m0 X.it := .inr (.inr (.inl (.inr (.inl (inRange_self _)))))
  have hitM : (m.dmem.get? X.it).isSome := h.disp.mapped _ hitS
  have hitGot : GotApart X.it 1 := h.disp.pub.itGot
  have hkk : KeptOff (fun q ↦ σc.own q ∨ ∃ i < X.T, InRange (lineBlock (linesc i)).1 (lineBlock (linesc i)).2 q)
      m.dmem m'.dmem :=
    KeptOff.trans_kept (KeptOff.trans_off (R := fun _ ↦ False) (Kept.off hkM) hk (fun _ h ↦ h.elim) fun q h ↦ by
      rcases h with h | h | h
      · exact .inl (.inl h)
      · exact .inr (KeccakGkr.isNone_of_kept hkM h)
      · exact .inl (.inr h)) hk'
  -- The step's own `Frame`, from `m` to `m'`.
  have hf2 : Frame rt σc σ' (fun q ↦ A q ∨ B q ∨ q = X.it)
      (fun q ↦ ∃ i < X.T, InRange (lineBlock (linesc i)).1 (lineBlock (linesc i)).2 q) m m' := by
    refine ⟨hkk, rt.inv_frame σ' _ _ hrt'.1 fun q hq ↦ ?_, LiveApart.of_kept hrt'.2.1 hk',
      fun q hq ↦ ?_, fun q hq ↦ ?_, GotSlots.of_sameOutside hrt'.2.2 (W := fun q ↦ B q ∨ q = X.it)
        (fun q hq ↦ hag' q (fun he ↦ hq (.inr he)) fun hb ↦ hq (.inl hb)) fun l hl i hi he ↦
          he.elim (fun hb ↦ (hB _ hb).2.1 l hl i hi (inRange_self _))
            fun he ↦ hitGot l hl i hi (by rw [he]; exact inRange_self _), hthr⟩
    · exact hag' q (fun he ↦ (hdisp.own q (he ▸ hitS)).1 hq) fun hb ↦ (hB q hb).2.2.1 hq
    · by_cases hqi : q = X.it
      · exact absurd (.inr (.inl (.inr (.inr hqi))) : _) hq
      have hqB : ¬ B q := fun hb ↦ hq (.inr (.inl (.inr (.inl hb))))
      rw [hag' q hqi hqB, hso q fun h' ↦ ?_, hag q hqi hqB]
      rcases h' with h' | h' | h' | h'
      · exact hq (.inr (.inl (.inl h')))
      · exact hq (.inl h')
      · exact hq (.inr (.inr (.inr (KeccakGkr.isNone_of_kept hkM h'))))
      · exact hq (.inr (.inr (.inl h')))
    · rcases hown q hq with h' | h' | h'
      · exact .inl h'
      · exact .inr (.inl (KeccakGkr.isNone_of_kept hkM h'))
      · exact .inr (.inr h')
  have hlivec : ∀ b ∈ σ.live, 0 < b.2 → (∀ i < X.T, b ≠ lineBlock (lines i)) → b ∈ σ'.live :=
    fun b hb hpos hne ↦ hlv b (h.live b hb hpos hne) (h.live_ne_line hpre hb hpos hne)
  have hfr : Frame rt σ σ' (Wf S σ X lines r m0) (Gf σ X lines m0) m0 m' :=
    (h.frame.trans hf2).mono
      (fun q hq ↦ hq.elim id fun hq ↦ hq.elim (fun hq ↦ (hA q hq).1) fun hq ↦ hq.elim (fun hq ↦ (hB q hq).1) fun hq ↦ hq ▸ hitW)
      fun q hq ↦ hq.elim id fun ⟨i, hi, hq⟩ ↦ h.newLines i hi q hq
  have hnl' : ∀ i < X.T, ∀ q, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q → Gf σ X lines m0 q := fun i hi q hq ↦ by
    rcases hnl i hi q hq with h' | h' | h'
    · rcases h.frame.2.2.2.2.1 q h' with h2 | h2 | h2
      · exact .inr (.inl h2)
      · exact .inr (.inr h2)
      · exact h2
    · exact h.gf_of_none (KeccakGkr.isNone_of_kept hkM h')
    · exact h.newLines _ h'.choose_spec.1 q h'.choose_spec.2
  refine ⟨hfr, hlivec, hnl', hdisp, fun hT ↦ since_next ((h.since hT).trans (hsi hT)) hfr hnl', h.saves.of_agree fun q hq ↦ ?_,
    fun q hq hn ↦ ?_⟩
  · -- The saved words: on the stack, not the runtime's, not shared, not `A`'s.
    obtain ⟨hS, -, hR, hR8, hfb, hsb⟩ := hpre.geo
    unfold levelBytes at hS
    have h240 : 240 ≤ 240 * (r.length / 10 + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have hq0 : scratchRet m0 S q := by
      rw [hpre.scratchRet_iff]
      rw [Runtime.inRange_iff (by rw [EqTabSer.toNat_add (by omega), hfb]; omega),
        EqTabSer.toNat_add (by omega), hfb] at hq
      omega
    obtain ⟨hmq, hoq, hsq, -⟩ := h.stack hpre hq0
    have hqi : q ≠ X.it := fun he ↦ hsq (he ▸ hitS)
    have hqB : ¬ B q := fun hb ↦ (hB q hb).2.2.2 hq
    rw [hag' q hqi hqB, hso q fun h' ↦ ?_, hag q hqi hqB]
    rcases h' with h' | h' | h' | h'
    · exact (hA q h').2.2.2 hq
    · exact hoq h'
    · exact KeccakGkr.not_isNone_of_isSome hmq (KeccakGkr.isNone_of_kept hkM h')
    · exact hsq (.inl (.inr (.inr h')))
  · -- The hole: `IN_TASK`'s byte and `B`'s are mapped, the rest is the claims'.
    have hn1 := h.hole q hq hn
    have hqi : q ≠ X.it := fun he ↦ KeccakGkr.not_isNone_of_isSome hitM (by rw [← he]; exact hn1)
    have hqB : ¬ B q := fun hb ↦ KeccakGkr.not_isNone_of_isSome (hBm q hb) hn1
    rw [hag' q hqi hqB]
    exact hhk q hq (by rw [hag q hqi hqB]; exact hn1)

end

end ProverX64V3Clmul.Mle.FillTab
