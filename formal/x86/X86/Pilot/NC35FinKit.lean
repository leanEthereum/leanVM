module

public import X86.Pilot.NC35BodyPre7
public import X86.Pilot.NC35FinDefs

/-!
# `Terms::project`'s pool task (`New_call_35`): `finish`'s kit

What a change inside the stack below the saves keeps (a walk's frame writes, a callee's frame and windows of the
frame): `FB` (`fb_stk`), the row's words (`row_stk`), given that the change misses the frame's words of the body's
table, `finish`'s and the constants (`offOk`, decided).
-/

namespace X86.Pilot.NC35FinKit

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7 X86.Pilot.NC35FinDefs

@[expose] public section

/-- The body's table's offsets. -/
def tOffs : List Nat := [24, 32, 56, 64, 72, 80, 88, 312, 336, 368, 1112, 1120, 1128, 1136, 1144, 1152, 1160, 1168,
  1176]
/-- `finish`'s words' offsets. -/
def fOffs : List Nat := [192, 200, 208, 448, 480]
/-- The constants' offsets. -/
def cOffs : List Nat := [16, 48, 320, 328, 344, 352, 360]

/-- The offsets `os` miss the windows `lim`. -/
def avoid (os : List Nat) (lim : List (Nat × Nat)) : Bool :=
  os.all fun o => decide (o + 8 ≤ 5888) && lim.all fun w => decide (o + 8 ≤ w.1) || decide (w.2 ≤ o)

/-- The three tables' offsets miss the windows. -/
def offOk (lim : List (Nat × Nat)) : Bool := avoid tOffs lim && avoid fOffs lim && avoid cOffs lim

theorem offOk_t {lim : List (Nat × Nat)} (h : offOk lim = true) : avoid tOffs lim = true := by
  simp only [offOk, Bool.and_eq_true] at h; exact h.1.1

theorem offOk_f {lim : List (Nat × Nat)} (h : offOk lim = true) : avoid fOffs lim = true := by
  simp only [offOk, Bool.and_eq_true] at h; exact h.1.2

theorem offOk_c {lim : List (Nat × Nat)} (h : offOk lim = true) : avoid cOffs lim = true := by
  simp only [offOk, Bool.and_eq_true] at h; exact h.2

variable [AllocModel]

section
variable {m : MachineData} (hpre : Pre m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
  (hX : ∀ q, X q → (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat)
include hpre hf hX

/-- A block fresh at `d0` keeps its words through a change in the stack. -/
theorem nb_stk {d0 : DataMem} (hk0 : Kept m.dmem d0) {p : BitVec 64} {n : Nat} (h : NB d0 d p n) {o : Nat}
    (ho : o + 8 ≤ n) : word d' (p + BitVec.ofNat 64 o) = word d (p + BitVec.ofNat 64 o) :=
  nb_word h hf (fun _ hq => nb_out hpre hk0 h (.inl (stk_z hpre hX hq))) ho

/-- **The row's words through a change in the stack.** -/
theorem row_stk {d0 : DataMem} (hk0 : Kept m.dmem d0) {rc rp : BitVec 64} (hcap : nT m ≤ rc.toNat)
    (hb : rc ≠ 0 → NB d0 d rp (16 * rc.toNat)) {row : Nat → BitVec 64} (h : RowAt m d rp row) :
    RowAt m d' rp row := by
  intro a ha
  have h0 : rc ≠ 0 := fun e => by rw [e] at hcap; simp at hcap; omega_only [ha, hcap]
  rw [nb_stk hpre hf hX hk0 (hb h0) (by omega_only [ha, hcap])]
  exact h a ha

/-- `PsMem` through a change in the stack. -/
theorem ps_stk {t : Nat} {d0 : DataMem} (hk0 : Kept m.dmem d0) {A : Alc} (hH : Heap m t d0 d A) {s : PSt}
    (h : PsMem m t d A s) : PsMem m t d' A s := by
  have hq : ∀ o, o + 8 ≤ 16 * nq m t → word d' (A.qp + BitVec.ofNat 64 o) = word d (A.qp + BitVec.ofNat 64 o) :=
    fun o ho => by
      have hc := hH.qcap
      have h0 : A.qc ≠ 0 := fun e => by rw [e] at hc; simp at hc; omega_only [ho, hc]
      exact nb_stk hpre hf hX hk0 (hH.qb h0) (by omega_only [ho, hc])
  have hrw : ∀ r < rgN m, ∀ o, o + 8 ≤ 3136 → word d' (runA A r + BitVec.ofNat 64 o) =
      word d (runA A r + BitVec.ofNat 64 o) := fun r hr o ho => by
    unfold runA
    rw [add_off]
    exact nb_stk hpre hf hX hk0 (hH.rb (by omega_only [hr])) (by omega_only [hr, ho])
  refine ⟨fun i hi => ?_, fun r hr => ?_, fun r hr ht i hi => ?_, fun r hr i hi => ?_, fun r hr i hi => ?_⟩
  · rw [hq _ (by omega_only [hi])]; exact h.q i hi
  · have hrb := hH.rb (by omega_only [hr])
    have hn := nb_out hpre hk0 hrb (q := runA A r)
    rw [hf _ fun hx => hn (.inl (stk_z hpre hX hx)) (by
      unfold runA; exact in_at hrb.nw (by omega_only [hr]))]
    exact h.tag r hr
  · rw [hrw r hr _ (by omega_only [hi])]; exact h.fold r hr ht i hi
  · rw [hrw r hr _ (by omega_only [hi])]; exact h.mass r hr i hi
  · rw [hrw r hr _ (by omega_only [hi])]; exact h.sig r hr i hi

variable [XHostV]

/-- **`FB` through a change in the stack** missing the tables' words (`offOk`). -/
theorem fb_stk {t : Nat} {d0 : DataMem} {A : Alc} {rc rp : BitVec 64} {st st' : MachineState}
    (hd : st.data.dmem = d) (hd' : st'.data.dmem = d') (hF : FB m t d0 A rc rp st) (lim : List (Nat × Nat))
    (hw : ∀ q, X q → (∃ w ∈ lim, (G m).toNat + w.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + w.2) ∨
      q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat) (hok : offOk lim = true)
    (hk : Kept d d') (hdf : st'.data.df = st.data.df) (hsp : rspOf st'.data = G m)
    (hbp : st'.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (h15 : st'.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544) : FB m t d0 A rc rp st' := by
  subst hd hd'
  have hB := hF.bd
  have hlv := live_stk hpre hf hX
  have hk0 := hB.k0
  refine ⟨⟨hB.lo, hB.hi, h15, hsp, hbp,
    hB.cf.keep hf (sv_safe hpre (hk0.trans hB.kp) fun q h => .inl (hX q h).2) hdf hk,
    ws_cst (ws_keep hpre (cst_ws hB.cst) hf lim hw _ rfl (offOk_c hok)),
    ws_keep hpre hB.ws hf lim hw tOffs rfl (offOk_t hok), heap_stk hpre hf hX hB.heap hk,
    (hB.fr.trans hf).mono fun q h => h.elim id fun h => .inl (stk_z hpre hX h), hB.kp.trans hk,
    fun q hq => (hlv q).trans (hB.lv q hq), hk0, hB.h0⟩,
    ws_keep hpre hF.ws hf lim hw fOffs rfl (offOk_f hok), ps_stk hpre hf hX hk0 hB.heap hF.ps, hF.rcap, hF.r63,
    fun h => nb_keep (hF.rb h) hk (hlv _), hF.rq, hF.rr⟩

end

end

end X86.Pilot.NC35FinKit
