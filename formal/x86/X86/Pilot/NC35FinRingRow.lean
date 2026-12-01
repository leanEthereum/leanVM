module

public import X86.Pilot.NC35FinRingKit

/-!
# `Terms::project`'s pool task (`New_call_35`): a write into the row

What a change keeps whose bytes are in the row's block (fresh at the task's head, apart from `q`'s and the runs'):
`PsMem` (`ps_row`) and `FB` (`fb_row`).
-/

namespace X86.Pilot.NC35FinRingRow

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7 X86.Pilot.NC35FinDefs X86.Pilot.NC35FinKit

@[expose] public section

theorem in_apart {a b q : BitVec 64} {n n' : Nat} (ha : NoWrap a n) (hb : NoWrap b n') (h : Apart a n b n')
    (hq : InRange a n q) : ¬InRange b n' q := by
  unfold NoWrap at ha hb
  unfold Apart at h
  rw [inRange_iff ha] at hq
  rw [inRange_iff hb]
  omega_only [hq, h]

variable [AllocModel]

/-- `PsMem` through a change in a block apart from `q`'s and the runs'. -/
theorem ps_row {m : MachineData} {t : Nat} {d0 d d' : DataMem} {A : Alc} {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hH : Heap m t d0 d A) {rp : BitVec 64} {n : Nat} (hrn : NoWrap rp n)
    (hX : ∀ q, X q → InRange rp n q) (hq : A.qc ≠ 0 → Apart rp n A.qp (16 * A.qc.toNat))
    (hr : rgN m ≠ 0 → Apart rp n A.rp (3136 * rgN m)) {s : PSt} (h : PsMem m t d A s) : PsMem m t d' A s := by
  have hqw : ∀ o, o + 8 ≤ 16 * nq m t → word d' (A.qp + BitVec.ofNat 64 o) = word d (A.qp + BitVec.ofNat 64 o) :=
    fun o ho => by
      have hc := hH.qcap
      have h0 : A.qc ≠ 0 := fun e => by rw [e] at hc; simp at hc; omega_only [ho, hc]
      exact nb_word (hH.qb h0) hf (fun q hx hin => in_apart hrn (hH.qb h0).nw (hq h0) (hX q hx) hin)
        (by omega_only [ho, hc])
  have hrw : ∀ r < rgN m, ∀ o, o + 8 ≤ 3136 → word d' (runA A r + BitVec.ofNat 64 o) =
      word d (runA A r + BitVec.ofNat 64 o) := fun r hr' o ho => by
    unfold runA
    rw [add_off]
    have hrb := hH.rb (by omega_only [hr'])
    exact nb_word hrb hf (fun q hx hin => in_apart hrn hrb.nw (hr (by omega_only [hr'])) (hX q hx) hin)
      (by omega_only [hr', ho])
  refine ⟨fun i hi => ?_, fun r hr' => ?_, fun r hr' ht i hi => ?_, fun r hr' i hi => ?_, fun r hr' i hi => ?_⟩
  · rw [hqw _ (by omega_only [hi])]; exact h.q i hi
  · have hrb := hH.rb (by omega_only [hr'])
    rw [hf _ fun hx => in_apart hrn hrb.nw (hr (by omega_only [hr'])) (hX _ hx)
      (by unfold runA; exact in_at hrb.nw (by omega_only [hr']))]
    exact h.tag r hr'
  · rw [hrw r hr' _ (by omega_only [hi])]; exact h.fold r hr' ht i hi
  · rw [hrw r hr' _ (by omega_only [hi])]; exact h.mass r hr' i hi
  · rw [hrw r hr' _ (by omega_only [hi])]; exact h.sig r hr' i hi

variable [XHostV]

/-- **`FB` through a change in the row's block.** -/
theorem fb_row {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {A : Alc} {rc rp : BitVec 64}
    {st st' : MachineState} (hF : FB m t d0 A rc rp st) (h0 : rc ≠ 0) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ q, X q → InRange rp (16 * rc.toNat) q)
    (hk : Kept st.data.dmem st'.data.dmem) (hdf : st'.data.df = st.data.df) (hsp : rspOf st'.data = G m)
    (hbp : st'.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (h15 : st'.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544) : FB m t d0 A rc rp st' := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hF.bd
  have hk0 := hB.k0
  have hrb := hF.rb h0
  have hs := hpre.sp
  have nz : ∀ q, X q → ¬InRange (Z m) (stack + 8200) q := fun q h hz => nb_out hpre hk0 hrb (.inl hz) (hX q h)
  have hlv : ∀ p, live st'.data.dmem p = live st.data.dmem p := MallocKit.live_eq hf fun i hi h =>
    nb_out hpre hk0 hrb (.inr (.inl (in_at AllocModel.base_nw hi))) (hX _ h)
  have hw : ∀ q, X q → (∃ w ∈ ([] : List (Nat × Nat)), (G m).toNat + w.1 ≤ q.toNat ∧
      q.toNat < (G m).toNat + w.2) ∨ q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat := fun q h => by
    have hn := nz q h
    rw [inRange_iff (by omega_only [g5])] at hn
    by_cases c : q.toNat < (Z m).toNat
    · exact .inr (.inl (by omega_only [c, g3]))
    · exact .inr (.inr (by omega_only [hn, c, g4, g0, g1, hs]))
  have hsv : ∀ p ∈ svWs m, ∀ j < 8, ¬X (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := fun p hp j hj h => by
    obtain ⟨i1, i2⟩ := sv_in hpre p hp j hj
    exact nz _ h (by rw [inRange_iff (by omega_only [g5])]; omega_only [i1, i2, g0, g1, hs])
  have hok : offOk [] = true := by decide
  have hH := hB.heap
  refine ⟨⟨hB.lo, hB.hi, h15, hsp, hbp, hB.cf.keep hf hsv hdf hk,
    ws_cst (ws_keep hpre (cst_ws hB.cst) hf [] hw _ rfl (offOk_c hok)),
    ws_keep hpre hB.ws hf [] hw tOffs rfl (offOk_t hok),
    ⟨hH.qcap, hH.q63, fun h => nb_keep (hH.qb h) hk (hlv _), fun h => nb_keep (hH.rb h) hk (hlv _), hH.ral, hH.qr,
      hH.rp0⟩,
    (hB.fr.trans hf).mono fun q h => h.elim id fun h => by
      obtain ⟨i, hi, rfl⟩ := in_off (hX q h); exact .inr (.inr (hrb.fresh i hi)),
    hB.kp.trans hk, fun q hq => (hlv q).trans (hB.lv q hq), hk0, hB.h0⟩,
    ws_keep hpre hF.ws hf [] hw fOffs rfl (offOk_f hok),
    ps_row hf hH hrb.nw hX (hF.rq h0) (hF.rr h0) hF.ps, hF.rcap, hF.r63,
    fun h => nb_keep (hF.rb h) hk (hlv _), hF.rq, hF.rr⟩

end

end X86.Pilot.NC35FinRingRow
