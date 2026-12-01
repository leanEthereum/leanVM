module

public import X86.Pilot.NC35BodyPre2
public import X86.Pilot.RustAllocNN
import all X86.Pilot.NC35BodyWalks

/-!
# `Terms::project`'s pool task (`New_call_35`): the prelude's kit for blocks, the rings' allocation

Blocks fresh at the head (`NB`) through writes elsewhere (`nb_keep`, `nb_out`, `nb_word`); `Fx` and `q` through a walk
writing the stack below the saves (`fx_walk`, `qh_walk`). The rings' allocation from 61: `posix_memalign` (to 73,
`A73`), or no rings (to 104, `C104`).
-/

namespace X86.Pilot.NC35BodyPre3

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_77bcc9ac X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1

@[expose] public section

theorem in_off {a q : BitVec 64} {n : Nat} (h : InRange a n q) : ∃ i < n, q = a + BitVec.ofNat 64 i :=
  ⟨(q - a).toNat, h, by rw [← toN, BitVec.add_comm, BitVec.sub_add_cancel]⟩

theorem in_at {p : BitVec 64} {n j : Nat} (hn : NoWrap p n) (hj : j < n) : InRange p n (p + BitVec.ofNat 64 j) := by
  unfold InRange
  rw [show p + BitVec.ofNat 64 j - p = BitVec.ofNat 64 j by rw [BitVec.add_comm, BitVec.add_sub_cancel],
    BitVec.toNat_ofNat]
  unfold NoWrap at hn
  omega

section
variable [AllocModel]

theorem nb_keep {d0 d d' : DataMem} {p : BitVec 64} {n : Nat} (h : NB d0 d p n) (hk : Kept d d')
    (hlv : live d' p = live d p) : NB d0 d' p n :=
  ⟨h.ne, h.nw, h.map.of_kept hk, h.rg, h.fresh, hlv.trans h.lv⟩

/-- A block fresh at the head misses the stack, the registry and bytes that are not data memory. -/
theorem nb_out {m : MachineData} (hpre : Pre m) {d0 d : DataMem} (hk0 : Kept m.dmem d0) {p : BitVec 64} {n : Nat}
    (h : NB d0 d p n) {q : BitVec 64}
    (hq : InRange (Z m) (stack + 8200) q ∨ InRange base size q ∨ d.get? q = none) : ¬InRange p n q := by
  intro hin
  obtain ⟨i, hi, rfl⟩ := in_off hin
  rcases hq with hz | hb | hn
  · have := hk0 _ (mapped_some hpre.kMap hz)
    rw [h.fresh i hi] at this
    exact absurd this (by decide)
  · have hr := h.rg
    have hw := h.nw
    have hbw := AllocModel.base_nw
    unfold Apart at hr
    unfold NoWrap at hw hbw
    rw [inRange_iff hbw, toNat_add_ofNat _ _ (by omega_only [hw, hi])] at hb
    omega_only [hr, hb, hi]
  · have := h.map i hi
    rw [hn] at this
    exact absurd this (by decide)

/-- A word of a block kept by a change that misses it. -/
theorem nb_word {d0 d d' : DataMem} {p : BitVec 64} {n : Nat} (h : NB d0 d p n) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ q, X q → ¬InRange p n q) {o : Nat} (ho : o + 8 ≤ n) :
    word d' (p + BitVec.ofNat 64 o) = word d (p + BitVec.ofNat 64 o) :=
  hf.word fun i hi hx => hX _ hx (by rw [add_off]; exact in_at h.nw (by omega_only [ho, hi]))

/-- A byte of the stack below the saves is not the registry's. -/
theorem stk_reg {m : MachineData} (hpre : Pre m) {q : BitVec 64}
    (h : (F m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat) : ¬InRange base size q := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have kG := hpre.kG
  have hbw := AllocModel.base_nw
  unfold Apart at kG
  unfold NoWrap at hbw
  intro hb
  rw [inRange_iff hbw] at hb
  omega_only [hb, h, kG, f1, g0, g1]

variable [XHostV]

omit [XHostV] in
/-- **`Fx` through a walk** writing the stack below the saves, the constants' words missed. -/
theorem fx_walk {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {st st' : MachineState}
    (hF : Fx m t d0 st) {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hin : ∀ q, X q → (F m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat) (lim : List (Nat × Nat))
    (hw : ∀ q, X q → (∃ w ∈ lim, (G m).toNat + w.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + w.2) ∨
      q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat)
    (hd : [16, 48, 320, 328, 344, 352, 360].all (fun o => decide (o + 8 ≤ 5888) &&
      lim.all fun w => decide (o + 8 ≤ w.1) || decide (w.2 ≤ o)) = true)
    (hk : Kept st.data.dmem st'.data.dmem) (hdf : st'.data.df = st.data.df) (hsp : rspOf st'.data = G m)
    (hbp : st'.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (h13 : st'.data.regs.get64 .r13 = m.regs.get64 .rdx)
    (h15 : st'.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544) : Fx m t d0 st' := by
  refine ⟨hF.lo, hF.hi, hF.h0, hF.k0, hsp, hbp, h13, h15,
    hF.cf.keep hf (sv_safe hpre (hF.k0.trans (hF.kp)) fun q h => .inl (hin q h).2) hdf hk,
    ws_cst (ws_keep hpre (cst_ws hF.cst) hf lim hw _ rfl hd),
    (hF.fr.trans hf).mono fun q h => h.elim id fun h => w0_frame hpre (by have := hin q h; omega_only [this]),
    hF.kp.trans hk, fun q hq => ?_⟩
  rw [MallocKit.live_eq hf (fun i _ h => stk_reg hpre (hin _ h) (in_at AllocModel.base_nw (by assumption))) q]
  exact hF.lv q hq

omit [XHostV] in
/-- `q`'s block through a walk writing the stack below the saves. -/
theorem qh_walk {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {st st' : MachineState}
    (hF : Fx m t d0 st) {qc qp : BitVec 64} (hq : QH m t d0 st.data.dmem qc qp) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hin : ∀ q, X q → (F m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat) (hk : Kept st.data.dmem st'.data.dmem) :
    QH m t d0 st'.data.dmem qc qp := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hX : ∀ q, X q → InRange (Z m) (stack + 8200) q := fun q h => by
    have := hin q h; rw [inRange_iff (by omega_only [g5])]; omega_only [this, f1, f2, g0, g1]
  have hlv : ∀ p, live st'.data.dmem p = live st.data.dmem p :=
    MallocKit.live_eq hf (fun i _ h => stk_reg hpre (hin _ h) (in_at AllocModel.base_nw (by assumption)))
  refine ⟨hq.qcap, hq.q63, fun h0 => nb_keep (hq.qb h0) hk (hlv _), fun i hi => ?_⟩
  by_cases h0 : qc = 0
  · have hz : qc.toNat = 0 := by rw [h0]; rfl
    have := hq.qcap
    exfalso
    omega_only [hi, this, hz]
  · rw [nb_word (hq.qb h0) hf (fun q h => nb_out hpre hF.k0 (hq.qb h0) (.inl (hX q h)))
      (by have := hq.qcap; omega_only [this, hi])]
    exact hq.qz i hi

omit [XHostV] in
/-- A byte that is not data memory, or the registry's, is outside the frame. -/
theorem out_frame {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {q : BitVec 64}
    (h : d.get? q = none ∨ InRange base size q) : q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨hmG, hnG⟩ := mapG0 hpre hk
  refine Decidable.byContradiction fun hn => ?_
  rcases h with h | h
  · have hs := hmG (q.toNat - (G m).toNat) (by omega_only [hn])
    rw [show G m + BitVec.ofNat 64 (q.toNat - (G m).toNat) = q from BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat _ _ (by omega_only [hn])]; omega_only [hn]), h] at hs
    exact absurd hs (by decide)
  · have kG := hpre.kG
    have hbw := AllocModel.base_nw
    unfold Apart at kG
    unfold NoWrap at hbw
    rw [inRange_iff hbw] at h
    omega_only [h, hn, kG, g3, g4, g0, g1]

omit [XHostV] in
/-- `Fx` from its parts at a later state. -/
theorem fx_of {m : MachineData} {t : Nat} {d0 : DataMem} {st st' : MachineState} (hF : Fx m t d0 st)
    (hsp : rspOf st'.data = G m) (hbp : st'.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (h13 : st'.data.regs.get64 .r13 = m.regs.get64 .rdx)
    (h15 : st'.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544) (hcf : CallFrame m (SA m) (svWs m) st'.data)
    (hcst : Cst m st'.data.dmem) {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ q, X q → W0 m d0 q) (hk : Kept st.data.dmem st'.data.dmem)
    (hlv : ∀ q, (d0.get? q).isSome → live st'.data.dmem q = live st.data.dmem q) : Fx m t d0 st' :=
  ⟨hF.lo, hF.hi, hF.h0, hF.k0, hsp, hbp, h13, h15, hcf, hcst,
    (hF.fr.trans hf).mono fun q h => h.elim id (hX q), hF.kp.trans hk, fun q hq => (hlv q hq).trans (hF.lv q hq)⟩

end

/-! ## The rings' allocation -/

/-- The frame's words at 104: `t61`'s, then the runs' `Vec` (1696, 1704, 1712). -/
def T104 (m : MachineData) (t : Nat) (A : Alc) : List (Nat × BitVec 64) :=
  t61 m t A.qc A.qp ++ [(1696, ew m (tmP m) 64), (1704, A.rp), (1712, 0)]

/-- Runs `r < n` from `rp` as `Projection::new` leaves them: the tag byte zero, the sums and the mass zero. -/
def RunsInit (d : DataMem) (rp : BitVec 64) (n : Nat) : Prop :=
  ∀ r < n, d.get? (rp + BitVec.ofNat 64 (3136 * r)) = some 0 ∧
    ∀ i < 258, word d (rp + BitVec.ofNat 64 (3136 * r) + BitVec.ofNat 64 (1056 + 8 * i)) = 0

section
variable [AllocModel] [XHostV]

/-- **Back from `posix_memalign`** (73): the runs' block `rp` (frame 1696), RBX the rings' count. -/
structure A73 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (qc qp rp : BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 73)
  fx : Fx m t d0 st
  ws : WordsAt st.data.dmem (G m) (t61 m t qc qp ++ [(1696, rp)])
  qh : QH m t d0 st.data.dmem qc qp
  rbx : st.data.regs.get64 .rbx = ew m (tmP m) 64
  rax : (st.data.regs.get64 .rax).toNat % 2 ^ 32 = 0
  rg0 : rgN m ≠ 0
  rp0 : rp ≠ 0
  rb : NB d0 st.data.dmem rp (3136 * rgN m)
  ral : rp.toNat % 32 = 0
  qr : qc ≠ 0 → Apart qp (16 * qc.toNat) rp (3136 * rgN m)

/-- **The runs initialized** (104): the frame's table, RBX the rings' count, RCX `&Terms`, the heap, `q` zero, every
run initialized. -/
structure C104 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (A : Alc) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 104)
  fx : Fx m t d0 st
  ws : WordsAt st.data.dmem (G m) (T104 m t A)
  qh : QH m t d0 st.data.dmem A.qc A.qp
  rbx : st.data.regs.get64 .rbx = ew m (tmP m) 64
  rcx : st.data.regs.get64 .rcx = tmP m
  heap : Heap m t d0 st.data.dmem A
  init : RunsInit st.data.dmem A.rp (rgN m)

end

end

end X86.Pilot.NC35BodyPre3
