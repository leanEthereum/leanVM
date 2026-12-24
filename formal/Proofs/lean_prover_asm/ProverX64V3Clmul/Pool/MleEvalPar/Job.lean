module

public import ProverAsm.Runtime.Hole
public import ProverX64V3Clmul.Pool.MleEvalPar.Head
public import ProverX64V3Clmul.Pool.MleEvalPar.Eval
public import ProverAsm.Runtime.FirstDispatch
import ProverAsm.Heavy
import ProverX64V3Clmul.Runtime.Live

/-!
# The trampoline's contract (x86-64)

`mle_jobSpec`: `mle_eval_par`'s trampoline meets `JobSpec` for the job's effect `mleEff`, with the
row evaluation placed in the program, which meets its contract `EvalSpec` (`Eval.eval_spec`). A
claim's run: the entry and `__tls_get_addr` (`entry_run`), the first row (`head_pre`, `head_set` or
`head_clear`), the loop (`loop_run`), the epilogue (`epi_run`).
Memory outside the slot is as at the claim's start but for the scratch stack and what
`__tls_get_addr` changed (the runtime's memory, what was unmapped); `__tls_get_addr` keeps the live
blocks, so no block is new (`NewLive`), and the workers' scratches are untouched.
-/

namespace ProverX64V3Clmul.Pool.MleEvalPar

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure1
open ProverAsm.Runtime

public section
variable [Host] {k S S' : Nat} {y : MleLayout} {cell : BitVec 64}

/-- **The trampoline's contract** (`mle_eval_par`'s `drain_into_slots` closure): under
`__tls_get_addr`'s contract on the dispatcher's block `tb` (`WORKER_ID` at `tb + @DTPOFF`, the
word `cell`, which does not wrap around and is no slot's byte), its procedure linkage table entry
a jump through its GOT slot (`PltJmp`), and the row evaluation placed at `kE`, with `S'` bytes of
stack, `24 ≤ S'` and `S' + 152 ≤ S`; every claim keeps the live blocks (`KeepsLiveJob`:
`__tls_get_addr` keeps them, and the claim allocates nothing). -/
theorem mle_jobSpec_live (hp : Placed code k) {rt : Runtime} {T : Nat} {tbs : Nat → BitVec 64}
    {off : Nat} {vt tb : BitVec 64} (htls : TlsGetAddrSpec rt S' tb)
    (hplt : PltJmp "__tls_get_addr")
    (hcellE : tb + addrOf mleWorkerDtpoff = cell) (hcellNW : cell.toNat + 8 ≤ 2 ^ 64)
    (hcell : ∀ i < 8, ¬ y.Slots (cell + BitVec.ofNat 64 i)) (hS : S' + 152 ≤ S) {kE : Nat}
    (hpE : Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kE) (hS' : 24 ≤ S')
    (hTT : T = y.T) :
    KeepsLiveJob rt S T tbs off (mleJob y vt) cell (MleInv y) (MleJ y cell) (fun _ _ ↦ True)
      (mleEff (mleEv y) y) Eq (fun _ ↦ []) := by
  subst hTT
  have hev : EvalSpec S' := Eval.eval_spec hpE hS'
  rintro c hc σ lines m ⟨⟨hrdi, hrsi, hrdx, hst, hal, hJ, hcw, hinv, -, hdf⟩, -, hrt, hts, hoff⟩
  have hx : Ctx S S' y cell σ m c :=
    ⟨hS, hst, hal, hinv, hc, hcw, hcellNW, hcell, hJ, fun p hp ↦ (hoff p (.inl hp)).1, hrsi, hrdx, hdf⟩
  have hrel : ∀ {a p : BitVec 64}, p = a + BitVec.ofNat 64 (p - a).toNat := fun {a p} ↦ by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have hwd : ∀ j < 2, ∃ v, (y.data + BitVec.ofNat 64 (8 * j), v) ∈ y.words := fun j hj ↦ by
    interval_cases j
    · exact ⟨y.s.toNat, by simp [MleLayout.words]⟩
    · exact ⟨y.cl.toNat, by simp [MleLayout.words]⟩
  refine Eventually.bind (entry_run hp htls hplt hS hst hrdi hinv
    (fun p hp ↦ ⟨(hoff p (.inr hp)).1, (hoff p (.inr hp)).2.1⟩)
    (fun p hp ↦ ⟨fun h ↦ hJ p hp (by rw [hrel (a := y.data) (p := p)]; exact words_inJ hwd h),
      fun h ↦ hJ p hp (.inr (.inr (.inr (.inr (.inr (.inl h))))))⟩) hrt hdf)
    fun st1 ⟨hpc1, hsp1, hbx1, hr151, hr141, hr121, hrax1, hT, hH1, hdf1, σ', hinv', hlive', hgot',
      hkl, hown'⟩ ↦ ?_
  let dT := st1.data.dmem
  -- To the epilogue: the first row by the slot's tag bit, then the loop.
  have hepi : Eventually (step1 Host.exe) (EpiAt k S y c m dT) st1 := by
    have hafter : ∀ st4, LoopAt k S y c m dT (c.start + 1) st4 ∨ EpiAt k S y c m dT st4 →
        Eventually (step1 Host.exe) (EpiAt k S y c m dT) st4 := fun st4 h4 ↦
      h4.elim (fun hl ↦ loop_run hp hev hx hT _ _ _ rfl (Nat.le_succ _) hl) (fun he ↦ .done _ he)
    by_cases htag : wordOf dT (y.slot c.worker) 8 % 2 = 1
    · refine Eventually.bind (head_pre hp hx hcellE hT
        (Host.addrOf (k + b4Offset + b4.length)).toBitVec hpc1 hsp1 hbx1 hr151 hr141 hr121 hrax1)
        fun st3 ⟨hm3, hpc3⟩ ↦ ?_
      rw [ite_eq_left htag] at hpc3
      exact Eventually.bind (head_set hp hev hx hT hdf1 hbx1 hr151 htag hm3 hpc3) hafter
    · refine Eventually.bind (head_pre hp hx hcellE hT
        (Host.addrOf (k + b7Offset + b7.length)).toBitVec hpc1 hsp1 hbx1 hr151 hr141 hr121 hrax1)
        fun st3 ⟨hm3, hpc3⟩ ↦ ?_
      rw [ite_eq_right htag] at hpc3
      exact Eventually.bind (head_clear hp hev hx hT hdf1 hbx1 hr151 (Nat.mod_two_ne_one.mp htag) hm3 hpc3) hafter
  refine Eventually.bind hepi fun st2 h2 ↦ (epi_run hx hT hp h2).mono
    fun st' ⟨hpc', hsp', hsv', hsl', hso', hk', hdf'⟩ ↦ .inl ⟨hpc', hsp', σ', lines,
      ⟨⟨_, rfl, ?_⟩, ⟨hsv', ?_⟩, hdf', ?_⟩, ?_⟩
  all_goals
    have hmidE := h2.mid
    have hscRet : ∀ p, scratch m S p → scratchRet m S p := fun p h ↦ by
      unfold scratch scratchRet InRange at *; omega
    have hlowS : ∀ p, Low m S p → scratch m S p := fun p h ↦ by
      unfold Low scratch InRange at *; omega
    have hsome : ∀ p, ¬ (m.dmem.get? p).isNone → (m.dmem.get? p).isSome := fun p h ↦ by
      cases hq : m.dmem.get? p <;> simp_all
    have hslJ : ∀ p, InRange (y.slot c.worker) 32 p → MleJ y cell p := fun p h ↦
      .inl (slot_in hx.inv.ok hx.claim.2.2 h)
    have hout : ∀ p, ¬ InRange (y.slot c.worker) 32 p → ¬ scratch m S p → ¬ σ.own p →
        (m.dmem.get? p).isSome → st'.data.dmem.get? p = m.dmem.get? p := fun p hs hsc ho hm ↦
      (hso' p hs).trans ((hmidE.1 p fun h ↦ h.elim (fun hl ↦ hsc (hlowS p hl)) hs).trans
        (hT.same p hsc ho hm id))
    have hnoNew : ∀ p, ¬ NewLive σ σ' y.T lines lines p := fun p ⟨b, hb, hnew, hnl, _⟩ ↦
      hnew.elim (fun h ↦ h (hkl ▸ hb)) (fun ⟨i, hi, he⟩ ↦ hnl i hi he)
  · intro p hp
    rw [get?_mleEff]
    by_cases hs : InRange (y.slot c.worker) 32 p
    · rw [ite_eq_left ⟨hc, hs⟩]
      have := hsl' _ hs
      rwa [← hrel] at this
    · rw [ite_eq_right fun h ↦ hs h.2]
      refine hout p hs (fun h ↦ hp (.inl h)) (fun h ↦ hp (.inr ⟨.inl h, hnoNew p⟩))
        (hsome p fun hn ↦ hp (.inr ⟨.inr (.inl hn), hnoNew p⟩))
  · exact fun p hp ↦ hk' p (hmidE.2 p (hT.kept p hp))
  · -- The hole: the entry and `__tls_get_addr` leave it alone (`entry_run`); then the claim
    -- writes only its stack and its slot, data memory.
    refine hH1.trans (ProverAsm.Runtime.HoleKept.of_sameOutside (m := st1.data)
      (R := fun p ↦ Low m S p ∨ InRange (y.slot c.worker) 32 p)
      (fun p h ↦ (hso' p fun hs ↦ h (.inr hs)).trans (hmidE.1 p h)) fun p h ↦ hT.kept p ?_)
    rcases h with h | h
    · have h1 := hst.1
      have hi := hst.2.2 (p - (rspOf m - BitVec.ofNat 64 S)).toNat (by unfold Low InRange at h; omega)
      rwa [← hrel] at hi
    · exact J_mapped hx (hslJ p h)
  · -- The runtime's state: `σ'` after `__tls_get_addr`, the scratches' lines unchanged.
    have hlowM : ∀ p, Low m S p → ¬ σ.own p ∧ (m.dmem.get? p).isSome := fun p h ↦ by
      refine ⟨(hoff p (.inr (hscRet p (hlowS p h)))).1, ?_⟩
      have h1 := hst.1
      have hi := hst.2.2 (p - (rspOf m - BitVec.ofNat 64 S)).toNat (by unfold Low InRange at h; omega)
      rwa [← hrel] at hi
    have hslM : ∀ p, InRange (y.slot c.worker) 32 p → ¬ σ.own p ∧ (m.dmem.get? p).isSome :=
      fun p h ↦ ⟨(hoff p (.inl (hslJ p h))).1, J_mapped hx (hslJ p h)⟩
    have hW : ∀ p, σ'.own p → ¬ (Low m S p ∨ InRange (y.slot c.worker) 32 p) := fun p hp h ↦ by
      have hp' := hown' p hp
      rcases h with h | h <;>
        [obtain ⟨ho, hm⟩ := hlowM p h; obtain ⟨ho, hm⟩ := hslM p h] <;>
        rcases hp' with h' | h' <;> first | exact ho h' | simp_all
    have hRdT : SameOutside dT st'.data.dmem (fun p ↦ Low m S p ∨ InRange (y.slot c.worker) 32 p) :=
      fun p h ↦ (hso' p fun hs ↦ h (.inr hs)).trans (hmidE.1 p h)
    have hkT : Kept dT st'.data.dmem := fun p hp ↦ hk' p (hmidE.2 p hp)
    refine ⟨⟨⟨rt.inv_frame σ' dT _ hinv' fun p hp ↦ hRdT p (hW p hp),
      ProverX64V3Clmul.Runtime.LiveApart.of_kept hlive' hkT,
      ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgot' hRdT fun l hl i hi h ↦ ?_⟩,
      fun i hi ↦ ?_, fun i hi p hp ↦ .inr (.inr ⟨i, hi, hp⟩), fun b hb _ ↦ by rw [hkl]; exact hb,
      fun p hp ↦ (hown' p hp).elim .inl fun h ↦ .inr (.inl h), fun b hb hn ↦ absurd (hkl ▸ hb) hn⟩,
      fun _ h ↦ (nomatch h), hkl, .of_live_eq hkl⟩
    · have hq : InRange (gotAddr l + BitVec.ofNat 64 i) 1 (gotAddr l + BitVec.ofNat 64 i) := by
        simp [InRange]
      rcases h with h | h
      · exact (hoff _ (.inr (hscRet _ (hlowS _ h)))).2.1 l hl i hi hq
      · exact (hoff _ (.inl (hslJ _ h))).2.1 l hl i hi hq
    · obtain ⟨hsa, hlv, hdis, hcown⟩ := hts i hi
      have hcm := hsa.2.2.2.2.2.2.2.2.1
      have hin : ∀ q, InRange (scratchCell (tbs i) off) scratchCellBytes q →
          InScratch (scratchCell (tbs i) off) (lines i) q := fun q h ↦ .inl h
      refine ⟨ScratchAt.of_sameOutside hsa (fun p hp ↦ hk' p (hmidE.2 p (hT.kept p hp)))
        (R := fun p ↦ scratch m S p ∨ σ.own p ∨ (m.dmem.get? p).isNone ∨
          InRange (y.slot c.worker) 32 p)
        (fun p hp ↦ hout p (fun h ↦ hp (.inr (.inr (.inr h)))) (fun h ↦ hp (.inl h))
          (fun h ↦ hp (.inr (.inl h))) (hsome p fun h ↦ hp (.inr (.inr (.inl h)))))
        fun j hj hm h ↦ ?_, fun h ↦ by rw [hkl]; exact hlv h, hdis,
        fun q hq ↦ ⟨fun h ↦ ?_, (hcown q hq).2⟩⟩
      · have hj' := hin _ (inRange_self_add hj (by decide))
        rcases h with h | h | h | h
        · exact (hoff _ (.inr (hscRet _ h))).2.2 i hi hj'
        · exact (hcown _ (inRange_self_add hj (by decide))).1 h
        · simp_all
        · exact (hoff _ (.inl (hslJ _ h))).2.2 i hi hj'
      · rcases hown' q h with h | h
        · exact (hcown q hq).1 h
        · have := hcm (q - scratchCell (tbs i) off).toNat hq
          rw [← hrel] at this
          simp_all

/-- **The trampoline's contract** (`JobSpec`): `mle_jobSpec_live` without its live blocks' clause. -/
theorem mle_jobSpec (hp : Placed code k) {rt : Runtime} {T : Nat} {tbs : Nat → BitVec 64}
    {off : Nat} {vt tb : BitVec 64} (htls : TlsGetAddrSpec rt S' tb)
    (hplt : PltJmp "__tls_get_addr")
    (hcellE : tb + addrOf mleWorkerDtpoff = cell) (hcellNW : cell.toNat + 8 ≤ 2 ^ 64)
    (hcell : ∀ i < 8, ¬ y.Slots (cell + BitVec.ofNat 64 i)) (hS : S' + 152 ≤ S) {kE : Nat}
    (hpE : Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kE) (hS' : 24 ≤ S')
    (hTT : T = y.T) :
    JobSpec rt S T tbs off (mleJob y vt) cell (MleInv y) (MleJ y cell) (fun _ _ ↦ True)
      (mleEff (mleEv y) y) Eq (fun _ ↦ []) := fun c hc σ lines m hm ↦
  (mle_jobSpec_live hp htls hplt hcellE hcellNW hcell hS hpE hS' hTT c hc σ lines m hm).mono
    fun _ h ↦ h.imp_left fun ⟨h1, h2, σ', lines', h3, h4, h5, _⟩ ↦ ⟨h1, h2, σ', lines', h3, h4, h5⟩

end

#guard_axioms ProverX64V3Clmul.Pool.MleEvalPar.mle_jobSpec_live

end ProverX64V3Clmul.Pool.MleEvalPar
