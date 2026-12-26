module

public import ProverX64V3Clmul.Mle.EvalPar.TailRun
public import ProverX64V3Clmul.Mle.EvalPar.Layout
public import ProverX64V3Clmul.Mle.FillTab.Claims
public import ProverX64V3Clmul.Mle.FillTab.Step
public import ProverAsm.Runtime.Sites.MleEvalParModel

/-!
# `mle_eval_par`'s dispatch, after the claims (x86-64)

Both paths of the dispatch, the inline one and the pool's, end the same way: from `AtGo`'s memory
`dz` the dispatch writes its own bytes `B` (the return slot; on the pool's path also the frame's low
words, the futex wake's stack, the `Pool` and the started workers' parker words), the claims run in
index order from `d1` to `d2` outside `K` (the callee's stack, the `Pool`'s counter, the runtime's
memory) with the runtime stepped, and the dispatch writes `B` again before the combine (directive
340). `claims_done` gives the tail's state `AtDone` there, the run's memory `IN_TASK` cleared.

- `Mid.of_rtStep`: the run's state across the claims' runtime step, as `FillTab.Mid.of_rtStep`.
- `slots_ran`, `slots_ran_empty`: the slots after the claims combine to their combine before XOR
  the rows' values; from clear tags, to the rows' values.
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 LeanVM.Parameters ProverX64V3Clmul.Runtime
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.MleEvalPar (mleValue)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt Area Born Gf clearIt)
open ProverX64V3Clmul.KeccakGkr (Frame)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add eq_add_of_inRange)

/-! ## The slots after the claims -/

public section

/-- **The slots after the claims**: claims of a tiling of the rows, run in index order from `d0`,
outside bytes `X` apart from the slots, leave the slots combining to their combine at `d0` XOR the
rows' values. -/
theorem slots_ran {ev : DataMem → Nat → BitVec 192} {y : MleLayout} (hok : MleOk y) (hev : EvLocal y ev)
    {d0 d : DataMem} {X : BitVec 64 → Prop} (h : RanInOrder y.T y.rows (mleEff ev y) Eq d0 X d)
    (hf : ∀ p, y.Slots p → ¬ X p) :
    combine (fun a b ↦ a ^^^ b) 0 y.T (slotVals y d) =
      combine (fun a b ↦ a ^^^ b) 0 y.T (slotVals y d0) ^^^
        fold (fun a b ↦ a ^^^ b) 0 ((List.range y.rows).map (ev d0)) := by
  obtain ⟨cs, d', ht, hd', hso⟩ := h
  subst hd'
  have hcs : ∀ c ∈ cs, ClaimOf y.T y.rows c := ht.claimOf
  have hvals : slotVals y d = slotVals y (runClaims (mleEff ev y) cs d0) := by
    funext w
    simp only [slotVals]
    split
    · exact slotVal_congr fun i hi ↦ hso _ fun hx ↦
        hf _ (slot_in hok (by assumption) (inRange_slot (by omega))) hx
    · rfl
  rw [hvals, slotVals_runClaims ev hok hev d0 cs d0 hcs (fun _ _ ↦ rfl),
    ht.combine_reduce (commOp_xor 192), Nat.sub_zero, ← List.range_eq_range',
    fold_eq (commOp_xor 192)]

/-- **From clear tags**, the slots after the claims combine to the rows' values. -/
theorem slots_ran_empty {ev : DataMem → Nat → BitVec 192} {y : MleLayout} (hok : MleOk y)
    (hev : EvLocal y ev) {d0 d : DataMem} {X : BitVec 64 → Prop}
    (h : RanInOrder y.T y.rows (mleEff ev y) Eq d0 X d) (hf : ∀ p, y.Slots p → ¬ X p)
    (hempty : ∀ w < y.T, wordOf d0 (y.slot w) 8 % 2 = 0) :
    combine (fun a b ↦ a ^^^ b) 0 y.T (slotVals y d) =
      fold (fun a b ↦ a ^^^ b) 0 ((List.range y.rows).map (ev d0)) := by
  have h0 : slotVals y d0 = fun _ ↦ 0 := by
    funext w
    simp only [slotVals, slotVal]
    split
    · rw [ite_eq_right (by have := hempty w (by assumption); omega)]
    · rfl
  rw [slots_ran hok hev h hf, h0, combine, fold_const (commOp_xor 192)]
  exact (commOp_xor 192).e_op _

end

/-! ## The run's state across the claims -/

public section

variable [Kraken.Labels] {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {m0 : MachineData} {σc : RtState}
  {linesc : Nat → BitVec 64 × Nat}

/-- **The run's state after the claims**: the claims' step `mM` to `mM'` writes `A` and the
runtime's memory and leaves the hole alone; before it and after it the machine's memory is `dz` and
`dz'` but at `IN_TASK` and the mapped bytes `B` (the pool's publication and join, the frame's low
words, the wake's stack). -/
theorem Mid.of_rtStep {m m' mM mM' : MachineData} {dz dz' : DataMem} {B : BitVec 64 → Prop}
    (h : Mid rt S σ X lines m0 σc linesc m) (hb0 : Base rt S Sc σ X lines m0)
    (hdz : m.dmem = dz) (hag : ∀ q, q ≠ X.it → ¬ B q → mM.dmem.get? q = dz.get? q)
    (hkM : Kept dz mM.dmem) {σ' : RtState} {lines' : Nat → BitVec 64 × Nat}
    (hst : RtStep rt X.T X.tbs X.off σc linesc σ' lines' mM mM')
    (hk : KeptOff (RtMem σc X.T linesc mM.dmem) mM.dmem mM'.dmem)
    (hhk : HoleKept mM mM') (hBm : ∀ q, B q → (dz.get? q).isSome)
    {A : BitVec 64 → Prop}
    (hso : SameOutside mM.dmem mM'.dmem (fun q ↦ A q ∨ RtMem σc X.T linesc mM.dmem q))
    (hA : ∀ q, A q → Wf S σ X lines m0 q ∧ GotApart q 1 ∧ ¬ σc.own q ∧
      ¬ InRange (fb m0 + BitVec.ofNat 64 256) 56 q)
    (hB : ∀ q, B q → Wf S σ X lines m0 q ∧ GotApart q 1 ∧ ¬ σ'.own q ∧
      ¬ InRange (fb m0 + BitVec.ofNat 64 256) 56 q)
    (hdz' : m'.dmem = dz') (hag' : ∀ q, q ≠ X.it → ¬ B q → dz'.get? q = mM'.dmem.get? q)
    (hk' : Kept mM'.dmem dz') (hdisp : DispAt X σ' lines' dz')
    (hsi : 2 ≤ X.T → CallSince X.T X.p X.wp [] σc linesc dz σc linesc dz') :
    Mid rt S σ X lines m0 σ' lines' m' := by
  subst hdz hdz'
  obtain ⟨hrt', -, hnl, hlv, hown, -, hthr⟩ := hst
  have hitS : ∀ {d : DataMem} {ls : Nat → BitVec 64 × Nat}, X.Shared ls d X.it := fun {d ls} ↦
    .inr (.inl (.inr (.inl (FillTab.inRange_self _))))
  have hitW : Wf S σ X lines m0 X.it := .inr (.inr (.inl (.inr (.inl (FillTab.inRange_self _)))))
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
          he.elim (fun hb ↦ (hB _ hb).2.1 l hl i hi (FillTab.inRange_self _))
            fun he ↦ hitGot l hl i hi (by rw [he]; exact FillTab.inRange_self _), hthr⟩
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
    fun b hb hpos hne ↦ hlv b (h.live b hb hpos hne) (h.live_ne_line hb0 hb hpos hne)
  have hfr : Frame rt σ σ' (Wf S σ X lines m0) (Gf σ X lines m0) m0 m' :=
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
  refine ⟨hfr, hlivec, hnl', hdisp, fun hT ↦ FillTab.since_next ((h.since hT).trans (hsi hT)) hfr hnl',
    h.saves.of_agree fun q hq ↦ ?_, fun q hq hn ↦ ?_⟩
  · -- The saved words: on the stack, not the runtime's, not shared, not `A`'s.
    obtain ⟨hS, h1, h2, h5, -⟩ := hb0.geo
    unfold stackNeed at hS
    have hq0 : scratchRet m0 S q := by
      rw [hb0.scratchRet_iff]
      rw [Runtime.inRange_iff (by rw [toNat_add (by omega), h5]; omega), toNat_add (by omega), h5] at hq
      omega
    obtain ⟨hmq, hoq, hsq, -⟩ := h.stack hb0 hq0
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

/-! ## At the dispatch's end -/

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {m0 : MachineData} {table : List K} {pt : List E}

/-- **After the claims**, on either path: from `AtGo`'s memory `dz`, the dispatch's own writes `B`
before (`d1`) and after (`st2`) the claims, the claims of the job `mleY` run in index order from
`d1` to `d2` outside `K` with the runtime stepped, the pool between two dispatches again (`hpool`), its workers'
entries as `CallSince` says (`hsi`); at the
dispatch's end (directive 340) with R14 `IN_TASK`, RBX `T` and R13 the slots, `AtDone`, the run's
memory `st2`'s with `IN_TASK` cleared. -/
theorem claims_done (hb0 : Base rt S Sc σ X lines m0) (he : Ent rt S Sc σ X lines m0 table pt)
    {i : Nat} {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {p hi sl : BitVec 64} {dz : DataMem}
    {st : MachineState} (h : AtGo i k rt S σ X lines m0 σc linesc pt table.length p hi sl dz st)
    {B K : BitVec 64 → Prop}
    (hB : ∀ q, B q → (scratch m0 S q ∧ q.toNat < (fb m0).toNat + 64) ∨ X.PoolW dz q)
    {d1 d2 : MachineData} (hag1 : ∀ q, q ≠ X.it → ¬ B q → d1.dmem.get? q = dz.get? q)
    (hk1 : Kept dz d1.dmem)
    (hK : ∀ q, K q → (scratch m0 S q ∧ q.toNat < (fb m0).toNat) ∨ X.PoolW dz q ∨
      RtMem σc X.T linesc d1.dmem q)
    (hran : RanInOrder X.T (mleY m0 pt table.length p hi sl X.T).rows
      (mleEff (mleEv (mleY m0 pt table.length p hi sl X.T)) (mleY m0 pt table.length p hi sl X.T)) Eq
      d1.dmem K d2.dmem)
    {σ' : RtState} {lines' : Nat → BitVec 64 × Nat}
    (hstep : RtStep rt X.T X.tbs X.off σc linesc σ' lines' d1 d2)
    (hnew : NewLiveIn σc σ' X.T linesc lines' [])
    (hk12 : KeptOff (RtMem σc X.T linesc d1.dmem) d1.dmem d2.dmem) (hhk : HoleKept d1 d2)
    {st2 : MachineState} (hag2 : ∀ q, q ≠ X.it → ¬ B q → st2.data.dmem.get? q = d2.dmem.get? q)
    (hk2 : Kept d2.dmem st2.data.dmem) {σp : RtState} (hpool : 2 ≤ X.T → PoolPre X.p X.wp X.T X.it X.cell σp st2.data.dmem)
    (hsi : 2 ≤ X.T → CallSince X.T X.p X.wp [] σc linesc dz σc linesc st2.data.dmem)
    (hpc : st2.pc = Host.addrOf (k + 340)) (hrsp : rspOf st2.data = fb m0 + 8#64)
    (hdf : st2.data.df = false) (hr14 : reg st2.data .r14 = X.it)
    (hrbx : reg st2.data .rbx = BitVec.ofNat 64 X.T) (hr13 : reg st2.data .r13 = sl) :
    AtDone k rt S σ X lines m0 σ' lines' pt table p hi sl (clearIt X st2.data.dmem) st2 := by
  obtain ⟨hS, h1, h2, h5, -⟩ := hb0.geo
  unfold stackNeed at hS
  have hFnw := hb0.fb_noWrap
  have hfbW : (fb m0).toNat + 312 ≤ 2 ^ 64 := hFnw
  have hmid := h.mid
  have hdisp := hmid.disp
  have hla := hmid.frame.2.2.1
  have hok := h.mleOk he
  set y := mleY m0 pt table.length p hi sl X.T with hy
  set M2 := st2.data.dmem with hM2
  set dz2 := clearIt X M2 with hdz2
  have hitS : ∀ {ls : Nat → BitVec 64 × Nat} {d : DataMem}, X.Shared ls d X.it :=
    .inr (.inl (.inr (.inl (FillTab.inRange_self _))))
  have hdzit : dz.get? X.it = some 0 := by
    have := hdisp.pub.inTask.byte (i := 0) (by decide)
    rwa [BitVec.add_zero] at this
  have hsr : ∀ {q : BitVec 64}, scratch m0 S q → scratchRet m0 S q := fun hq ↦
    FillTab.scratchRet_of_scratch hq
  have hPS : ∀ {q : BitVec 64}, X.PoolW dz q → X.Shared linesc dz q := fun hq ↦
    .inl (.inl hq)
  have hPF : ∀ {q : BitVec 64}, X.PoolW dz q → X.Fixed dz q := FillTab.Disp.fixed_of_poolW
  have hsave312 : ∀ q, InRange (fb m0 + BitVec.ofNat 64 256) 56 q → InRange (fb m0) 312 q := fun q hin ↦ by
    rw [Runtime.inRange_iff (by rw [fb_off hb0 (by omega)]; omega), fb_off hb0 (by omega)] at hin
    rw [Runtime.inRange_iff hFnw]
    omega
  -- A byte of a block of the run: `Gf`, off the stack, not shared.
  have hblkG : ∀ {a : BitVec 64} {n : Nat}, Blk σ X lines m0 σc linesc a n → ∀ {q}, InRange a n q →
      Gf σ X lines m0 q ∧ ¬ scratchRet m0 S q ∧ ¬ X.Shared linesc dz q := fun hb q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    exact ⟨hb.gf j hj, hb0.gf_not_stack (hb.gf j hj),
      hmid.gf_not_shared hb0 (hb.gf j hj) fun ⟨i', hi', hl⟩ ↦ hb.offLines i' hi' j hj hl⟩
  -- A byte off the stack and not shared at `dz` is none of `B`'s and not `IN_TASK`.
  have hnB : ∀ q, ¬ scratchRet m0 S q → ¬ X.Shared linesc dz q → ¬ B q ∧ q ≠ X.it := fun q hs hns ↦
    ⟨fun hb ↦ (hB q hb).elim (fun ⟨hsc, _⟩ ↦ hs (hsr hsc)) fun hpo ↦ hns (hPS hpo),
      fun he' ↦ hns (he' ▸ hitS)⟩
  have hag1' : ∀ q, ¬ scratchRet m0 S q → ¬ X.Shared linesc dz q → d1.dmem.get? q = dz.get? q :=
    fun q hs hns ↦ hag1 q (hnB q hs hns).2 (hnB q hs hns).1
  -- The claims write the slots; the rest of `K` is the stack's, the pool's or the runtime's.
  set A : BitVec 64 → Prop := fun q ↦ InRange sl (128 * X.T) q ∨
    (scratch m0 S q ∧ q.toNat < (fb m0).toNat) ∨ X.PoolW dz q with hA
  have hso12 : SameOutside d1.dmem d2.dmem (fun q ↦ A q ∨ RtMem σc X.T linesc d1.dmem q) := by
    classical
    obtain ⟨cs, d', -, hd', hso⟩ := hran
    subst hd'
    intro q hq
    rw [hso q fun h' ↦ hq ((hK q h').elim (fun h ↦ .inl (.inr (.inl h)))
      fun h ↦ h.elim (fun h ↦ .inl (.inr (.inr h))) .inr)]
    exact runClaims_get?_of (W := fun _ ↦ y.Slots) (fun c d q hq ↦ by
        rw [get?_mleEff, ite_eq_right_iff]; intro h; exact absurd (slot_in hok h.1.2.2 h.2) hq)
      (fun c hc ↦ hq (.inl (.inl hc))) _ _
  -- A byte mapped at `dz`, not the runtime's and in no line is not the runtime's at `σ'`.
  have hown' : ∀ q, (dz.get? q).isSome → ¬ σc.own q →
      ¬ (∃ j < X.T, InRange (lineBlock (linesc j)).1 (lineBlock (linesc j)).2 q) → ¬ σ'.own q :=
    fun q hm ho hl hq ↦ by
      rcases hstep.2.2.2.2.1 q hq with h' | h' | h'
      · exact ho h'
      · exact KeccakGkr.not_isNone_of_isSome (hk1 _ hm) h'
      · exact hl h'
  -- A fixed shared byte stays mapped across the claims: the runtime may not unmap it.
  have hkF : ∀ q, X.Fixed dz q → (d2.dmem.get? q).isSome := fun q hf ↦ by
    have hs : X.Shared linesc dz q := Disp.shared_iff.mpr (.inl hf)
    refine hk12 _ (fun hr ↦ ?_) (hk1 q (hdisp.mapped q hs))
    rcases hr with ho | hn | ⟨j, hj, hl⟩
    · exact (hdisp.own q hs).1 ho
    · exact KeccakGkr.not_isNone_of_isSome (hk1 _ (hdisp.mapped q hs)) hn
    · exact hdisp.linesApart j hj q hl hf
  -- A fixed shared byte, but the pool's own, is kept by everything before `st2`.
  have hfix : ∀ q, X.Fixed dz q → ¬ X.PoolW dz q → q ≠ X.it → M2.get? q = dz.get? q :=
    fun q hf hpo hqi ↦ by
      have hs : X.Shared linesc dz q := Disp.shared_iff.mpr (.inl hf)
      have hnB' : ¬ B q := fun hb ↦
        (hB q hb).elim (fun ⟨hsc, _⟩ ↦ (hmid.stack hb0 (hsr hsc)).2.2.1 hs) hpo
      rw [hag2 q hqi hnB', hso12 q fun h' ↦ ?_, hag1 q hqi hnB']
      rcases h' with (hsl | ⟨hsc, -⟩ | hp') | hrm
      · exact (hblkG h.slots hsl).2.2 hs
      · exact (hmid.stack hb0 (hsr hsc)).2.2.1 hs
      · exact hpo hp'
      · rcases hrm with ho | hn | ⟨j, hj, hl⟩
        · exact (hdisp.own q hs).1 ho
        · exact KeccakGkr.not_isNone_of_isSome (hk1 _ (hdisp.mapped q hs)) hn
        · exact hdisp.linesApart j hj q hl hf
  -- A stack byte above the dispatch's frame words is kept by everything before `st2`.
  have hstk : ∀ q, scratchRet m0 S q → (fb m0).toNat + 64 ≤ q.toNat → dz2.get? q = dz.get? q :=
    fun q hq hle ↦ by
      obtain ⟨hmq, hoq, hsq, -⟩ := hmid.stack hb0 hq
      have hqi : q ≠ X.it := fun he' ↦ hsq (he' ▸ hitS)
      have hnB' : ¬ B q := fun hb ↦ (hB q hb).elim (fun ⟨_, hlt⟩ ↦ by omega) fun hpo ↦ hsq (hPS hpo)
      rw [FillTab.clearIt_ne hqi, hag2 q hqi hnB', hso12 q fun h' ↦ ?_, hag1 q hqi hnB']
      rcases h' with (hsl | ⟨_, hlt⟩ | hp') | hrm
      · exact (hblkG h.slots hsl).2.1 hq
      · omega
      · exact hsq (hPS hp')
      · rcases hrm with h1' | h1' | h1'
        · exact hoq h1'
        · exact KeccakGkr.not_isNone_of_isSome (hk1 _ hmq) h1'
        · exact hsq (Disp.shared_iff.mpr (.inr h1'))
  have hpp2 : 2 ≤ X.T → PoolPre X.p X.wp X.T X.it X.cell σp dz2 := fun hT ↦
    (hpool hT).of_agree hT (d' := dz2) (σ' := σp) (fun q hq ↦ FillTab.clearIt_ne fun he' ↦ by
      subst he'
      exact hq.elim (hpool hT).itApart hdisp.pub.itStatics) (hpool hT).own
  -- The entries of the workers' array are as at `st2`, where some may have been published since `dz`.
  have hsi2 : 2 ≤ X.T → CallSince X.T X.p X.wp [] σc linesc dz σc linesc dz2 := fun hT ↦
    (hsi hT).trans (.write FillTab.kept_clearIt (PoolAt.array (hdisp.pool hT).pool).2 fun q hq ↦ FillTab.clearIt_ne fun he' ↦
      (hdisp.pool hT).itApart (he' ▸ hq.elim (fun h ↦ ⟨hT, .inl (BarFix.sub h (show poolWorkers + 8 ≤ poolBytes by decide)
        (show poolBytes ≤ 2 ^ 32 by decide))⟩) fun h ↦ ⟨hT, .inr (.inl h)⟩))
  have hk2z : Kept d2.dmem dz2 := fun q hq ↦ FillTab.kept_clearIt q (hk2 q hq)
  have hso2z : SameOutside d2.dmem dz2 (fun q ↦ B q ∨ q = X.it) := fun q hq ↦
    (FillTab.clearIt_ne fun he' ↦ hq (.inr he')).trans (hag2 q (fun he' ↦ hq (.inr he')) fun hb ↦ hq (.inl hb))
  have hcellB : ∀ j < X.T, ∀ q, InRange (scratchCell (X.tbs j) X.off) scratchCellBytes q →
      ¬ (B q ∨ q = X.it) := fun j hj q hq h' ↦ by
    have hs : X.Shared linesc dz q := .inr (.inr (.inr (.inl ⟨j, hj, hq⟩)))
    rcases h' with hb | he'
    · rcases hB q hb with ⟨hsc, -⟩ | hpo
      · exact (hmid.stack hb0 (hsr hsc)).2.2.1 hs
      · exact (hdisp.apart q (.inl hpo)).2.2.2.1 j hj hq
    · exact (hdisp.apart _ (.inr (.inl (FillTab.inRange_self _)))).2.2.2.1 j hj (he' ▸ hq)
  have hdisp2 : DispAt X σ' lines' dz2 := by
    refine hdisp.of_step_pool hstep.2.2.2.2.2.2 (fun q hf ↦ hk2z q (hkF q hf)) (fun q hf hnp ↦ ?_)
      (fun hT ↦ .of_since (hsi2 hT) hdisp.thr) hpp2
      (fun q hf ↦ hown' q (hdisp.mapped q (Disp.shared_iff.mpr (.inl hf)))
        (hdisp.own q (Disp.shared_iff.mpr (.inl hf))).1 fun ⟨j, hj, hl⟩ ↦ hdisp.linesApart j hj q hl hf)
      (FillTab.TlsScratch.of_sameOutside hstep.2.1 hk2z hso2z hcellB)
      (fun j hj q hq ↦ (hstep.2.2.1 j hj q hq).imp_right
        (Or.imp_left (KeccakGkr.isNone_of_kept hk1)))
      (LiveApart.of_kept hstep.1.2.1 hk2z)
      (GotSlots.of_sameOutside hstep.1.2.2 hso2z fun l hl j hj h' ↦ ?_)
    · by_cases hqi : q = X.it
      · subst hqi; rw [FillTab.clearIt_it, hdzit]
      · rw [FillTab.clearIt_ne hqi]
        exact hfix q hf hnp hqi
    · rcases h' with hb | he'
      · rcases hB _ hb with ⟨hsc, -⟩ | hpo
        · exact (hmid.stack hb0 (hsr hsc)).2.2.2 l hl j hj (FillTab.inRange_self _)
        · exact (hdisp.own_W (.inl hpo)).2 l hl j hj (FillTab.inRange_self _)
      · exact hdisp.pub.itGot l hl j hj (by rw [← he']; exact FillTab.inRange_self _)
  -- What the dispatch and the claims write is the run's.
  have hnsave : ∀ q, X.Shared linesc dz q → ¬ InRange (fb m0 + BitVec.ofNat 64 256) 56 q :=
    fun q hs hin ↦ (hmid.stack hb0 (hb0.fb_scratch (hsave312 q hin))).2.2.1 hs
  have hpoW : ∀ q, X.PoolW dz q → Wf S σ X lines m0 q := fun q hpo ↦
    .inr (.inr (.inl (.inl (FillTab.Disp.poolW_since hmid.started hpo))))
  have hscW : ∀ q, scratch m0 S q → q.toNat < (fb m0).toNat + 64 →
      Wf S σ X lines m0 q ∧ GotApart q 1 ∧ ¬ σc.own q ∧
        ¬ InRange (fb m0 + BitVec.ofNat 64 256) 56 q := fun q hsc hlt ↦ by
    obtain ⟨-, h2', -, h4⟩ := hmid.stack hb0 (hsr hsc)
    refine ⟨.inl hsc, h4, h2', fun hin ↦ ?_⟩
    rw [Runtime.inRange_iff (by rw [fb_off hb0 (by omega)]; omega), fb_off hb0 (by omega)] at hin
    omega
  have hslW : ∀ q, InRange sl (128 * X.T) q → Wf S σ X lines m0 q ∧ GotApart q 1 ∧ ¬ σc.own q ∧
      ¬ InRange (fb m0 + BitVec.ofNat 64 256) 56 q := fun q hq ↦ by
    obtain ⟨hg, hns, -⟩ := hblkG h.slots hq
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    refine ⟨?_, FillTab.gotApart_byte ((hmid.frame.2.2.2.2.2.1).2.1 _ h.slots.live)
        (hla.2.2 _ h.slots.live).2.1 hj, hla.1 _ h.slots.live j hj,
      fun hin ↦ hns (hb0.fb_scratch (hsave312 _ hin))⟩
    rcases hg with hl | hb
    · exact .inr (.inr (.inl (.inr (.inr hl))))
    · exact .inr (.inr (.inr hb))
  have hmid2 : Mid rt S σ X lines m0 σ' lines' { st2.data with dmem := dz2 } := by
    refine hmid.of_rtStep hb0 (mM := d1) (mM' := d2) (B := B) rfl hag1 hk1 hstep hk12 hhk
      (fun q hq ↦ (hB q hq).elim (fun h' ↦ (hmid.stack hb0 (hsr h'.1)).1) fun h' ↦
        hdisp.mapped q (hPS h')) hso12
      (fun q hq ↦ ?_) (fun q hq ↦ ?_) rfl (fun q hq hb ↦ hso2z q fun h' ↦ h'.elim hb hq) hk2z hdisp2
      hsi2
    · rcases hq with hsl | ⟨hsc, hlt⟩ | hpo
      · exact hslW q hsl
      · exact hscW q hsc (by omega)
      · exact ⟨hpoW q hpo, (hdisp.own_W (.inl hpo)).2, (hdisp.own q (hPS hpo)).1,
          hnsave q (hPS hpo)⟩
    · rcases hB q hq with ⟨hsc, hlt⟩ | hpo
      · obtain ⟨h1', h2', h3', h4'⟩ := hscW q hsc hlt
        obtain ⟨hmq, -, hsq, -⟩ := hmid.stack hb0 (hsr hsc)
        exact ⟨h1', h2', hown' q hmq h3' fun hl ↦ hsq (Disp.shared_iff.mpr (.inr hl)), h4'⟩
      · exact ⟨hpoW q hpo, (hdisp.own_W (.inl hpo)).2,
          hown' q (hdisp.mapped q (hPS hpo)) (hdisp.own q (hPS hpo)).1
            (fun ⟨j, hj, hl⟩ ↦ hdisp.linesApart j hj q hl (hPF hpo)), hnsave q (hPS hpo)⟩
  -- The blocks after the claims.
  have hla1 : LiveApart σc d1.dmem := LiveApart.of_kept hla hk1
  have hblk : ∀ {a : BitVec 64} {n : Nat}, Blk σ X lines m0 σc linesc a n →
      Blk σ X lines m0 σ' lines' a n := fun hb ↦
    hb.step hla1 (hstep.2.2.2.1 _ hb.live fun j hj he' ↦ hb.ne_line hj he'.symm) hstep.2.2.1
  -- The tail's words.
  have hwords : ∀ w ∈ doneWords m0 pt p hi X.T, WordAt dz2 w.1 8 w.2 := fun w hw ↦ by
    obtain ⟨hgo, o, ho1, ho2, he'⟩ := doneWords_go (sl := sl) (tl := table.length) hw
    have hw0 := h.words w hgo
    rw [he'] at hw0 ⊢
    exact hw0.of_agree fun j hj ↦ by
      rw [FillDbl.addr_ofNat_add]
      exact hstk _ (hb0.fb_scratch (FillTab.inRange_add_of_lt (by omega)))
        (by rw [fb_off hb0 (by omega)]; omega)
  -- The value: the slots combine to the rows' values, read at `d1`.
  have hslB : ∀ q, InRange sl (128 * X.T) q → ¬ B q ∧ q ≠ X.it := fun q hq ↦
    hnB q (hblkG h.slots hq).2.1 (hblkG h.slots hq).2.2
  have hslK : ∀ q, y.Slots q → ¬ K q := fun q hq hk ↦ by
    obtain ⟨hg, hns, hsh⟩ := hblkG h.slots hq
    have hb1 := h.slots.byte hla1 hq
    rcases hK q hk with ⟨hsc, -⟩ | hpo | hrm
    · exact hns (hsr hsc)
    · exact hsh (hPS hpo)
    · rcases hrm with ho | hn | hl
      · exact hb1.1 ho
      · exact KeccakGkr.not_isNone_of_isSome hb1.2.1 hn
      · exact hb1.2.2 hl
  have hempty : ∀ w < y.T, wordOf d1.dmem (y.slot w) 8 % 2 = 0 := fun w hw ↦ by
    have ht := (h.tags w hw).of_agree (d' := d1.dmem) fun t ht ↦ by
      have hq : InRange sl (128 * X.T) (sl + BitVec.ofNat 64 (128 * w) + BitVec.ofNat 64 t) := by
        rw [FillDbl.addr_ofNat_add]
        exact FillTab.inRange_add_of_lt (by simp [hy, mleY] at hw; omega)
      exact hag1' _ (hblkG h.slots hq).2.1 (hblkG h.slots hq).2.2
    show wordOf d1.dmem (sl + BitVec.ofNat 64 (128 * w)) 8 % 2 = 0
    rw [ht.2]
  have hrows := slots_ran_empty hok (mleEv_local hok) hran hslK hempty
  have hcomb : accOf dz2 sl X.T = accOf d2.dmem sl X.T := accOf_congr fun w hw j hj ↦ by
    have hq : InRange sl (128 * X.T) (sl + BitVec.ofNat 64 (128 * w) + BitVec.ofNat 64 j) := by
      rw [FillDbl.addr_ofNat_add]
      exact FillTab.inRange_add_of_lt (by omega)
    exact hso2z _ fun h' ↦ h'.elim (hslB _ hq).1 (hslB _ hq).2
  -- The tables at `d1`, as at `dz` and the entry.
  have hblkD1 : ∀ {a : BitVec 64} {n : Nat}, Blk σ X lines m0 σc linesc a n → ∀ q, InRange a n q →
      d1.dmem.get? q = dz.get? q := fun hb q hq ↦ hag1' q (hblkG hb hq).2.1 (hblkG hb hq).2.2
  have hval : decE (accOf dz2 sl X.T) = mleValue table pt := by
    rw [hcomb, ← show combine (fun a b ↦ a ^^^ b) 0 y.T (slotVals y d2.dmem) = accOf d2.dmem sl X.T from
      combine_eq_accOf y d2.dmem, hrows, mleValue_eq_padTable]
    refine mle_fold_mleK (threads := X.T) (table := table.toArray) hok rfl (by simpa using he.big)
      (by simpa using he.len_ne) rfl (by simp [hy, mleY]) (by simpa using he.len_le)
      (by simpa [hy, mleY] using Nat.dvd_of_mod_eq_zero he.dvd) (fun x hx ↦ ?_) ?_ (fun x hx ↦ ?_)
    · -- `high`'s entries.
      have hx' : x < hOf pt := hx
      rw [ProverAsm.Mle.eqTableM_eq, ProverAsm.Mle.eqTable_getD _ (by
        show x < 2 ^ (pt.drop (lvOf pt)).length
        rw [length_drop_lv]; exact hx')]
      refine FillTab.word192_of_eAt (FillDbl.eAt_of_agree (h.highVal x hx') fun t ht ↦ ?_)
      rw [FillDbl.addr_ofNat_add]
      exact hblkD1 h.high _ (FillTab.inRange_add_of_lt (by omega))
    · -- `low`'s weights.
      show weightsAt d1.dmem p (w8Of pt) = ProverAsm.Mle.packedEq X.T (pt.take (lvOf pt))
      rw [← h.lowVal X.T]
      exact weightsAt_congr' fun j hj ↦ hblkD1 h.low _ (FillTab.inRange_add_of_lt hj)
    · -- The table's words, as at the entry.
      have hx' : x < table.length := hx
      have hw := MleEval.ksAt_word he.tbAt hx'
      have hw1 : WordAt d1.dmem (reg m0 .rsi + BitVec.ofNat 64 (8 * x)) 8 (table.getD x 0).lane.toNat :=
        hw.of_agree fun t ht ↦ by
          rw [FillDbl.addr_ofNat_add]
          have hj : 8 * x + t < 8 * table.length := by omega
          obtain ⟨o1, o2, o3⟩ := Area.off he.tbA hj
          rw [hag1' _ (he.tbA.2.2.1 _ hj) (hmid.not_shared o1 o2 o3)]
          exact hmid.area_keep he.tbA he.outTb _ hj
      show word64 d1.dmem (reg m0 .rsi + BitVec.ofNat 64 (8 * x)) = _
      have hgd : table.toArray.getD x 0 = table.getD x 0 := by
        simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
      rw [word64, hw1.2, hgd]
      exact BitVec.eq_of_toNat_eq (by simp)
  exact {
    pc := hpc
    rsp := hrsp
    df := hdf
    r14 := hr14
    rbx := hrbx
    r13 := hr13
    agree := fun q hq ↦ (FillTab.clearIt_ne hq).symm
    itMapped := hk2 _ (hkF _ (.inr (.inl (FillTab.inRange_self _))))
    T57 := h.T57
    mid := hmid2
    words := hwords
    low := hblk h.low
    high := hblk h.high
    slots := hblk h.slots
    slLow := h.slLow
    slHigh := h.slHigh
    lowHigh := h.lowHigh
    val := hval
    fresh := (h.fresh.trans hnew).weaken fun b hb _ ↦ by simpa using hb }

end

end ProverX64V3Clmul.Mle.EvalPar
