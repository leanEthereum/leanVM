module

public import X86.Pilot.NC35FinKit

/-!
# `Terms::project`'s pool task (`New_call_35`): `finish`'s kit for calls

What a change keeps whose bytes are in the stack below the saves, the registry, bytes that were not data memory, or
(for `end_run`) the runs, with the live entries of data memory kept: `Body` (`body_gen`), and without the runs `FB`
(`fb_gen`) and the row's words (`row_gen`).
-/

namespace X86.Pilot.NC35FinKit2

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7 X86.Pilot.NC35FinDefs X86.Pilot.NC35FinKit

@[expose] public section

variable [AllocModel]

/-- A byte of the stack below the saves, the registry, or not data memory. -/
def Out (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  ((Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat) ∨ InRange base size q ∨ d.get? q = none

theorem out_nb {m : MachineData} (hpre : Pre m) {d0 d : DataMem} (hk0 : Kept m.dmem d0) {p : BitVec 64} {n : Nat}
    (h : NB d0 d p n) {q : BitVec 64} (hq : Out m d q) : ¬InRange p n q := by
  rcases hq with hq | hq | hq
  · exact nb_out hpre hk0 h (.inl (stk_z hpre (X := fun q => (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat)
      (fun _ h => h) hq))
  · exact nb_out hpre hk0 h (.inr (.inl hq))
  · exact nb_out hpre hk0 h (.inr (.inr hq))

/-- A block fresh at `d0` keeps its words through a change in `Out`. -/
theorem nb_gen {m : MachineData} (hpre : Pre m) {d0 d d' : DataMem} (hk0 : Kept m.dmem d0) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ q, X q → Out m d q) {p : BitVec 64} {n : Nat} (h : NB d0 d p n) {o : Nat}
    (ho : o + 8 ≤ n) : word d' (p + BitVec.ofNat 64 o) = word d (p + BitVec.ofNat 64 o) :=
  nb_word h hf (fun _ hq => out_nb hpre hk0 h (hX _ hq)) ho

/-- **The row's words through a change in `Out`.** -/
theorem row_gen {m : MachineData} (hpre : Pre m) {d0 d d' : DataMem} (hk0 : Kept m.dmem d0) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ q, X q → Out m d q) {rc rp : BitVec 64} (hcap : nT m ≤ rc.toNat)
    (hb : rc ≠ 0 → NB d0 d rp (16 * rc.toNat)) {row : Nat → BitVec 64} (h : RowAt m d rp row) :
    RowAt m d' rp row := by
  intro a ha
  have h0 : rc ≠ 0 := fun e => by rw [e] at hcap; simp at hcap; omega_only [ha, hcap]
  rw [nb_gen hpre hk0 hf hX (hb h0) (by omega_only [ha, hcap])]
  exact h a ha

/-- `PsMem` through a change in `Out`. -/
theorem ps_gen {m : MachineData} (hpre : Pre m) {t : Nat} {d0 d d' : DataMem} (hk0 : Kept m.dmem d0)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ q, X q → Out m d q) {A : Alc} (hH : Heap m t d0 d A)
    {s : PSt} (h : PsMem m t d A s) : PsMem m t d' A s := by
  have hq : ∀ o, o + 8 ≤ 16 * nq m t → word d' (A.qp + BitVec.ofNat 64 o) = word d (A.qp + BitVec.ofNat 64 o) :=
    fun o ho => by
      have hc := hH.qcap
      have h0 : A.qc ≠ 0 := fun e => by rw [e] at hc; simp at hc; omega_only [ho, hc]
      exact nb_gen hpre hk0 hf hX (hH.qb h0) (by omega_only [ho, hc])
  have hrw : ∀ r < rgN m, ∀ o, o + 8 ≤ 3136 → word d' (runA A r + BitVec.ofNat 64 o) =
      word d (runA A r + BitVec.ofNat 64 o) := fun r hr o ho => by
    unfold runA
    rw [add_off]
    exact nb_gen hpre hk0 hf hX (hH.rb (by omega_only [hr])) (by omega_only [hr, ho])
  refine ⟨fun i hi => ?_, fun r hr => ?_, fun r hr ht i hi => ?_, fun r hr i hi => ?_, fun r hr i hi => ?_⟩
  · rw [hq _ (by omega_only [hi])]; exact h.q i hi
  · have hrb := hH.rb (by omega_only [hr])
    rw [hf _ fun hx => out_nb hpre hk0 hrb (hX _ hx) (by unfold runA; exact in_at hrb.nw (by omega_only [hr]))]
    exact h.tag r hr
  · rw [hrw r hr _ (by omega_only [hi])]; exact h.fold r hr ht i hi
  · rw [hrw r hr _ (by omega_only [hi])]; exact h.mass r hr i hi
  · rw [hrw r hr _ (by omega_only [hi])]; exact h.sig r hr i hi

/-- A byte of the stack below the saves, outside the frame or in its windows `lim`. -/
def StkW (m : MachineData) (lim : List (Nat × Nat)) (q : BitVec 64) : Prop :=
  ((Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat) ∧
    ((∃ w ∈ lim, (G m).toNat + w.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + w.2) ∨ q.toNat < (G m).toNat ∨
      (G m).toNat + 5888 ≤ q.toNat)

variable [XHostV]

omit [XHostV] in
/-- `body_gen` with the body's table at the new state given (a change may rewrite a word with its value). -/
theorem body_genW {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {A : Alc} {st st' : MachineState}
    (hB : Body m t d0 A st) {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    {lim : List (Nat × Nat)} (hX : ∀ q, X q → StkW m lim q ∨ InRange base size q ∨ d0.get? q = none)
    (hws : WordsAt st'.data.dmem (G m) (tbl m t A)) (hokc : avoid cOffs lim = true)
    (hk : Kept st.data.dmem st'.data.dmem)
    (hlv : ∀ q, (st.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q)
    (hdf : st'.data.df = st.data.df) (hsp : rspOf st'.data = G m)
    (hbp : st'.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (h15 : st'.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544) : Body m t d0 A st' := by
  have hk0 := hB.k0
  have hw : ∀ q, X q → (∃ w ∈ lim, (G m).toNat + w.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + w.2) ∨
      q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat := fun q h => by
    rcases hX q h with h | h | h
    · exact h.2
    · exact .inr (out_frame hpre hk0 (.inr h))
    · exact .inr (out_frame hpre hk0 (.inl h))
  have hnb : ∀ {p : BitVec 64} {n : Nat}, 0 < n → NB d0 st.data.dmem p n → NB d0 st'.data.dmem p n :=
    fun hn h => nb_keep h hk (hlv _ (by have := h.map 0 hn; rwa [BitVec.add_zero] at this))
  have hH := hB.heap
  have hq0 : A.qc ≠ 0 → 0 < 16 * A.qc.toNat := fun h => by
    have : A.qc.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    omega_only [this]
  refine ⟨hB.lo, hB.hi, h15, hsp, hbp,
    hB.cf.keep hf (sv_safe hpre hk0 fun q h => ?_) hdf hk,
    ws_cst (ws_keep hpre (cst_ws hB.cst) hf lim hw _ rfl hokc),
    hws,
    ⟨hH.qcap, hH.q63, fun h => hnb (n := 16 * A.qc.toNat) (hq0 h) (hH.qb h),
      fun h => hnb (n := 3136 * rgN m) (by omega_only [h]) (hH.rb h), hH.ral, hH.qr, hH.rp0⟩,
    (hB.fr.trans hf).mono fun q h => h.elim id fun h => ?_, hB.kp.trans hk,
    fun q hq => (hlv q (hB.kp q hq)).trans (hB.lv q hq), hk0, hB.h0⟩
  · rcases hX q h with h | h | h
    · exact .inl h.1.2
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rcases hX q h with h | h | h
    · exact .inl (stk_z hpre (X := fun q => (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat) (fun _ h => h) h.1)
    · exact .inr (.inl h)
    · exact .inr (.inr h)

omit [XHostV] in
/-- **`Body` through a change** in the stack's windows (`StkW`, missing the tables' words by `offOk`), the registry,
or bytes that were not data memory at `d0` (missing the body's table and the constants), the live entries of data
memory kept. -/
theorem body_gen {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {A : Alc} {st st' : MachineState}
    (hB : Body m t d0 A st) {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    {lim : List (Nat × Nat)} (hX : ∀ q, X q → StkW m lim q ∨ InRange base size q ∨ d0.get? q = none)
    (hokt : avoid tOffs lim = true) (hokc : avoid cOffs lim = true) (hk : Kept st.data.dmem st'.data.dmem)
    (hlv : ∀ q, (st.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q)
    (hdf : st'.data.df = st.data.df) (hsp : rspOf st'.data = G m)
    (hbp : st'.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (h15 : st'.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544) : Body m t d0 A st' :=
  body_genW hpre hB hf hX (ws_keep hpre hB.ws hf lim (fun q h => by
    rcases hX q h with h | h | h
    · exact h.2
    · exact .inr (out_frame hpre hB.k0 (.inr h))
    · exact .inr (out_frame hpre hB.k0 (.inl h))) tOffs rfl hokt) hokc hk hlv hdf hsp hbp h15

/-- **`FB` through a change** in the stack's windows, the registry, or bytes that were not data memory, the live
entries of data memory kept. -/
theorem fb_gen {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {A : Alc} {rc rp : BitVec 64}
    {st st' : MachineState} (hF : FB m t d0 A rc rp st) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X) {lim : List (Nat × Nat)}
    (hX : ∀ q, X q → StkW m lim q ∨ InRange base size q ∨ st.data.dmem.get? q = none)
    (hok : offOk lim = true) (hk : Kept st.data.dmem st'.data.dmem)
    (hlv : ∀ q, (st.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q)
    (hdf : st'.data.df = st.data.df) (hsp : rspOf st'.data = G m)
    (hbp : st'.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (h15 : st'.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544) : FB m t d0 A rc rp st' := by
  have hB := hF.bd
  have hk0 := hB.k0
  have hr0 : rc ≠ 0 → (st.data.dmem.get? rp).isSome := fun h => by
    have : rc.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    have := (hF.rb h).map 0 (by omega_only [this])
    rwa [BitVec.add_zero] at this
  have hO : ∀ q, X q → Out m st.data.dmem q := fun q h => by
    rcases hX q h with h | h | h
    · exact .inl h.1
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  have hw : ∀ q, X q → (∃ w ∈ lim, (G m).toNat + w.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + w.2) ∨
      q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat := fun q h => by
    rcases hX q h with h | h | h
    · exact h.2
    · exact .inr (out_frame hpre hk0 (.inr h))
    · exact .inr (out_frame hpre (hk0.trans hB.kp) (.inl h))
  refine ⟨body_gen hpre hB hf (fun q h => ?_) (offOk_t hok) (offOk_c hok) hk hlv hdf hsp hbp h15,
    ws_keep hpre hF.ws hf lim hw fOffs rfl (offOk_f hok), ps_gen hpre hk0 hf hO hB.heap hF.ps, hF.rcap, hF.r63,
    fun h => nb_keep (hF.rb h) hk (hlv _ (hr0 h)), hF.rq, hF.rr⟩
  rcases hX q h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (by
      cases e : d0.get? q with
      | none => rfl
      | some v => have := hB.kp q (by rw [e]; rfl); rw [h] at this; exact absurd this (by decide)))


/-- `fb_gen` with the body's table at the new state given (a change may rewrite a word with its value). -/
theorem fb_genW {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {A : Alc} {rc rp : BitVec 64}
    {st st' : MachineState} (hF : FB m t d0 A rc rp st) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X) {lim : List (Nat × Nat)}
    (hX : ∀ q, X q → StkW m lim q ∨ InRange base size q ∨ st.data.dmem.get? q = none)
    (hws : WordsAt st'.data.dmem (G m) (tbl m t A)) (hokf : avoid fOffs lim = true) (hokc : avoid cOffs lim = true)
    (hk : Kept st.data.dmem st'.data.dmem)
    (hlv : ∀ q, (st.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q)
    (hdf : st'.data.df = st.data.df) (hsp : rspOf st'.data = G m)
    (hbp : st'.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (h15 : st'.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544) : FB m t d0 A rc rp st' := by
  have hB := hF.bd
  have hk0 := hB.k0
  have hr0 : rc ≠ 0 → (st.data.dmem.get? rp).isSome := fun h => by
    have : rc.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    have := (hF.rb h).map 0 (by omega_only [this])
    rwa [BitVec.add_zero] at this
  have hO : ∀ q, X q → Out m st.data.dmem q := fun q h => by
    rcases hX q h with h | h | h
    · exact .inl h.1
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  have hw : ∀ q, X q → (∃ w ∈ lim, (G m).toNat + w.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + w.2) ∨
      q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat := fun q h => by
    rcases hX q h with h | h | h
    · exact h.2
    · exact .inr (out_frame hpre hk0 (.inr h))
    · exact .inr (out_frame hpre (hk0.trans hB.kp) (.inl h))
  refine ⟨body_genW hpre hB hf (fun q h => ?_) hws hokc hk hlv hdf hsp hbp h15,
    ws_keep hpre hF.ws hf lim hw fOffs rfl hokf, ps_gen hpre hk0 hf hO hB.heap hF.ps, hF.rcap, hF.r63,
    fun h => nb_keep (hF.rb h) hk (hlv _ (hr0 h)), hF.rq, hF.rr⟩
  rcases hX q h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (by
      cases e : d0.get? q with
      | none => rfl
      | some v => have := hB.kp q (by rw [e]; rfl); rw [h] at this; exact absurd this (by decide)))

end

end X86.Pilot.NC35FinKit2
