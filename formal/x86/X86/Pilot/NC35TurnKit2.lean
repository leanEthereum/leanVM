module

public import X86.Pilot.NC35TurnKit

/-!
# `Terms::project`'s pool task (`New_call_35`): the turn's kit for heap writes

A change that writes the stack below the saves (in decided frame windows) and bytes fresh at the head's memory `d0`
outside the registry (the task's blocks): `Body` (`bd_gen`, the new `CallFrame` given), `Tk`, `Fd` and frame words
(`fwd_gen`) kept.
-/

namespace X86.Pilot.NC35TurnKit2

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NC35Model X86.Pilot.NC35Body X86.Pilot.NC35Steps1
open X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit

@[expose] public section

variable [AllocModel]

/-- A change in the stack below the saves, inside frame windows `lim`, or in bytes fresh at `d0` outside the
registry. -/
def GX (m : MachineData) (d0 : DataMem) (lim : List (Nat × Nat)) (X : BitVec 64 → Prop) : Prop :=
  ∀ q, X q → (((Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat) ∧
    ((∃ w ∈ lim, (G m).toNat + w.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + w.2) ∨ q.toNat < (G m).toNat ∨
      (G m).toNat + 5888 ≤ q.toNat)) ∨ (d0.get? q = none ∧ ¬InRange base size q)

/-- The change's frame windows. -/
theorem gx_w {m : MachineData} (hpre : Pre m) {d0 : DataMem} (hk0 : Kept m.dmem d0) {lim : List (Nat × Nat)}
    {X : BitVec 64 → Prop} (hX : GX m d0 lim X) :
    ∀ q, X q → (∃ w ∈ lim, (G m).toNat + w.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + w.2) ∨
      q.toNat < (G m).toNat ∨
      (G m).toNat + 5888 ≤ q.toNat := fun q h => by
  rcases hX q h with ⟨_, h⟩ | ⟨h0, _⟩
  · exact h
  · obtain ⟨hmG, hnG⟩ := mapG0 hpre hk0
    have hn := hnG
    unfold NoWrap at hn
    by_cases a : (G m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat + 5888
    · exfalso
      have e : q = G m + BitVec.ofNat 64 (q.toNat - (G m).toNat) := BitVec.eq_of_toNat_eq (by
        rw [toNat_add_ofNat _ _ (by omega_only [a, hn])]; omega_only [a])
      have := hmG (q.toNat - (G m).toNat) (by omega_only [a])
      rw [← e, h0] at this
      exact absurd this (by decide)
    · exact .inr (by omega_only [a])

/-- The change misses the registry. -/
theorem gx_reg {m : MachineData} (hpre : Pre m) {d0 : DataMem} {lim : List (Nat × Nat)} {X : BitVec 64 → Prop}
    (hX : GX m d0 lim X) : ∀ i < size, ¬X (base + BitVec.ofNat 64 i) := fun i hi h => by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have kG := hpre.kG
  have hbw := AllocModel.base_nw
  unfold Apart at kG
  unfold NoWrap at hbw
  rcases hX _ h with ⟨a, _⟩ | ⟨_, b⟩
  · rw [toNat_add_ofNat _ _ (by omega_only [hbw, hi])] at a
    omega_only [a, kG, hi, g0, g1]
  · exact b (in_at hbw hi)

/-- The heap through a change `GX`. -/
theorem heap_gen {m : MachineData} (hpre : Pre m) {t : Nat} {d0 d d' : DataMem} {A : Alc} (hH : Heap m t d0 d A)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {lim : List (Nat × Nat)} (hX : GX m d0 lim X)
    (hk : Kept d d') : Heap m t d0 d' A :=
  ⟨hH.qcap, hH.q63, fun h => nb_keep (hH.qb h) hk (MallocKit.live_eq hf (gx_reg hpre hX) _),
    fun h => nb_keep (hH.rb h) hk (MallocKit.live_eq hf (gx_reg hpre hX) _), hH.ral, hH.qr, hH.rp0⟩

/-- **`Body` through a change** `GX`, the new `CallFrame` given. -/
theorem bd_gen {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {A : Alc} {st st' : MachineState}
    (hB : Body m t d0 A st) {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    {lim : List (Nat × Nat)} (hX : GX m d0 lim X) (hd : winOk lim = true)
    (hk : Kept st.data.dmem st'.data.dmem) (hcf : CallFrame m (SA m) (svWs m) st'.data) (hsp : rspOf st'.data = G m)
    (hbp : st'.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (h15 : st'.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544) : Body m t d0 A st' := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  unfold winOk at hd
  rw [List.all_append, Bool.and_eq_true] at hd
  have hw := gx_w hpre hB.k0 hX
  have hlv : ∀ p, live st'.data.dmem p = live st.data.dmem p := MallocKit.live_eq hf (gx_reg hpre hX)
  refine ⟨hB.lo, hB.hi, h15, hsp, hbp, hcf, ws_cst (ws_keep hpre (cst_ws hB.cst) hf lim hw _ rfl hd.1),
    ws_keep hpre hB.ws hf lim hw _ (tbl_o m t A) hd.2,
    ⟨hB.heap.qcap, hB.heap.q63, fun h => nb_keep (hB.heap.qb h) hk (hlv _),
      fun h => nb_keep (hB.heap.rb h) hk (hlv _), hB.heap.ral, hB.heap.qr, hB.heap.rp0⟩,
    (hB.fr.trans hf).mono fun q h => h.elim id fun h => ?_, hB.kp.trans hk,
    fun q hq => (hlv q).trans (hB.lv q hq), hB.k0, hB.h0⟩
  rcases hX q h with ⟨a, _⟩ | ⟨b, _⟩
  · exact .inl (by rw [inRange_iff (by omega_only [g5])]; omega_only [a, g4, g0, g1])
  · exact .inr (.inr b)

/-- **`Tk` through a change** `GX`. -/
theorem tk_gen {m : MachineData} (hpre : Pre m) {t h : Nat} {d0 : DataMem} {A : Alc} {st st' : MachineState}
    (hT : Tk m t h d0 A st) {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    {lim : List (Nat × Nat)} (hX : GX m d0 lim X) (hd : winOk lim = true)
    (hd' : ∀ w ∈ lim, w.2 ≤ 592 ∨ 600 ≤ w.1)
    (hk : Kept st.data.dmem st'.data.dmem) (hcf : CallFrame m (SA m) (svWs m) st'.data) (hsp : rspOf st'.data = G m)
    (hbp : st'.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (h15 : st'.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544)
    (h12 : st'.data.regs.get64 .r12 = BitVec.ofNat 64 h) : Tk m t h d0 A st' :=
  ⟨bd_gen hpre hT.bd hf hX hd hk hcf hsp hbp h15, hT.lo, hT.hi, h12,
    (fwd_win hpre hf (gx_w hpre hT.bd.k0 hX) hd' (by decide) (Nat.le_refl _) (Nat.le_refl _)).trans hT.w592⟩

end

end X86.Pilot.NC35TurnKit2
