module

public import X86.Pilot.NC35BodyPre6
import all X86.Pilot.NC35BodyWalks

/-!
# `Terms::project`'s pool task (`New_call_35`): the `Projection`'s fields

Changes inside the stack below the saves keep the live registry, `q`, the heap and the runs (`live_stk`, `qh_stk`,
`heap_stk`, `init_stk`). From 104: the `Projection`'s fields stored and `words` zeroed (`memset`), back at 121
(`step104`).
-/

namespace X86.Pilot.NC35BodyPre7

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_77bcc9ac X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre5 X86.Pilot.NC35BodyPre6

@[expose] public section

variable [AllocModel]

theorem stk_z {m : MachineData} (hpre : Pre m) {X : BitVec 64 → Prop}
    (hX : ∀ q, X q → (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat) {q : BitVec 64} (h : X q) :
    InRange (Z m) (stack + 8200) q := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have := hX q h
  rw [inRange_iff (by omega_only [g5])]
  omega_only [this, g4, g0, g1]

section
variable {m : MachineData} (hpre : Pre m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
  (hX : ∀ q, X q → (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat)
include hpre hf hX

theorem live_stk : ∀ p, live d' p = live d p := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have kG := hpre.kG
  have hbw := AllocModel.base_nw
  unfold Apart at kG
  unfold NoWrap at hbw
  refine MallocKit.live_eq hf fun i hi h => ?_
  have := hX _ h
  rw [toNat_add_ofNat _ _ (by omega_only [hbw, hi])] at this
  omega_only [this, kG, hi, g0, g1]

theorem qh_stk {t : Nat} {d0 : DataMem} (hk0 : Kept m.dmem d0) {qc qp : BitVec 64} (hq : QH m t d0 d qc qp)
    (hk : Kept d d') : QH m t d0 d' qc qp := by
  refine ⟨hq.qcap, hq.q63, fun h0 => nb_keep (hq.qb h0) hk (live_stk hpre hf hX _), fun i hi => ?_⟩
  by_cases h0 : qc = 0
  · have hz : qc.toNat = 0 := by rw [h0]; rfl
    have := hq.qcap
    exfalso
    omega_only [hi, this, hz]
  · rw [nb_word (hq.qb h0) hf (fun q h => nb_out hpre hk0 (hq.qb h0) (.inl (stk_z hpre hX h)))
      (by have := hq.qcap; omega_only [this, hi])]
    exact hq.qz i hi

theorem heap_stk {t : Nat} {d0 : DataMem} {A : Alc} (hH : Heap m t d0 d A) (hk : Kept d d') :
    Heap m t d0 d' A :=
  ⟨hH.qcap, hH.q63, fun h => nb_keep (hH.qb h) hk (live_stk hpre hf hX _),
    fun h => nb_keep (hH.rb h) hk (live_stk hpre hf hX _), hH.ral, hH.qr, hH.rp0⟩

theorem init_stk {t : Nat} {d0 : DataMem} (hk0 : Kept m.dmem d0) {A : Alc} (hH : Heap m t d0 d A) {n : Nat}
    (hn : n ≤ rgN m) (hI : RunsInit d A.rp n) : RunsInit d' A.rp n := by
  intro r hr
  have hrb := hH.rb (by omega_only [hn, hr])
  have nx : ∀ j < 3136, ¬X (A.rp + BitVec.ofNat 64 (3136 * r + j)) := fun j hj h =>
    nb_out hpre hk0 hrb (.inl (stk_z hpre hX h)) (in_at hrb.nw (by omega_only [hn, hr, hj]))
  obtain ⟨h1, h2⟩ := hI r hr
  refine ⟨by rw [hf _ (by have := nx 0 (by decide); rwa [Nat.add_zero] at this)]; exact h1, fun i hi => ?_⟩
  rw [hf.word fun j hj => by
    rw [add_off, add_off, Nat.add_assoc]; exact nx (1056 + (8 * i + j)) (by omega_only [hi, hj])]
  exact h2 i hi

end

/-- The frame's words at 121: `t61`'s and the `Projection`'s fields. -/
def t121 (m : MachineData) (t : Nat) (A : Alc) : List (Nat × BitVec 64) :=
  t61 m t A.qc A.qp ++ [(1136, ew m (tmP m) 64), (1144, A.rp), (1152, ew m (tmP m) 64), (1160, tmP m),
    (1168, BitVec.ofNat 64 (bS m t)), (1176, BitVec.ofNat 64 (bE m t)), (592, 0)]

variable [XHostV]

/-- **`words` zeroed** (121): RBX `&Terms`, R12 and R14 the range. -/
structure A121 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (A : Alc) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 121)
  fx : Fx m t d0 st
  ws : WordsAt st.data.dmem (G m) (t121 m t A)
  qh : QH m t d0 st.data.dmem A.qc A.qp
  rbx : st.data.regs.get64 .rbx = tmP m
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (bS m t)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (bE m t)
  heap : Heap m t d0 st.data.dmem A
  init : RunsInit st.data.dmem A.rp (rgN m)

end

end X86.Pilot.NC35BodyPre7
