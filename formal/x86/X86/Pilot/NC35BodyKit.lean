module

public import X86.Pilot.NC35Body
public import X86.Pilot.NC35Steps2
public import X86.Cfg.Tac2Kit
public import X86.Pilot.NC35BodyWalks

/-!
# `Terms::project`'s pool task (`New_call_35`): the prelude's kit

The prelude's walks see the frame from 32 below RSP (`F m`, 5920 bytes). What every point of the prelude keeps
(`Fx`): the task, the head's memory `d0` against the entry's, RSP, RBP, R13, R15, the caller's frame words, the
constants, and relative to `d0` the writes inside `W0` (the stack, the registry, bytes fresh at `d0`), `d0`'s data
memory and live blocks kept. The read-only objects keep their entry words (`ro_word`). The range's numbers as the
walks compute them (`bsS`, `beS`, `lenS`).
-/

namespace X86.Pilot.NC35BodyKit

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NC35Model X86.Pilot.NC35Body X86.Pilot.NC35Steps1
open X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks

@[expose] public section

/-- The walks' region 0: the frame from 32 below RSP. -/
def F (m : MachineData) : BitVec 64 := G m - BitVec.ofNat 64 32

/-- An alias at a frame word's value. -/
theorem alias_ld [Labels] {d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {r0 r : Nat} {B b : BitVec 64} {N n o : Nat} (h0 : R[r0]? = some (B, N)) (hmap : Mapped d.dmem B N)
    (ho : o + 8 ≤ N) (hr : R[r]? = some (b, n)) (hw : word d.dmem (B + BitVec.ofNat 64 o) = b) :
    (Sym.load r0 o 8).eval (Env.ofMachine d R vars ret) = (Env.ofMachine d R vars ret).base r + BitVec.ofInt 64 0 := by
  rw [Env.base_eq hr, show (Sym.load r0 o 8).eval (Env.ofMachine d R vars ret) =
    (Env.ofMachine d R vars ret).load r0 o 8 from rfl, load_eq h0 hmap ho, hw]
  simp

theorem f_g (m : MachineData) (o : Nat) : F m + BitVec.ofNat 64 (o + 32) = G m + BitVec.ofNat 64 o := by
  unfold F
  rw [Nat.add_comm, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

variable [AllocModel]

/-- What the prelude may write, relative to the head's memory `d0`. -/
def W0 (m : MachineData) (d0 : DataMem) (q : BitVec 64) : Prop :=
  InRange (Z m) (stack + 8200) q ∨ InRange base size q ∨ d0.get? q = none

theorem geoF {m : MachineData} (hpre : Pre m) :
    (F m).toNat = (G m).toNat - 32 ∧ (Z m).toNat + stack + 1968 ≤ (F m).toNat ∧
      (F m).toNat + 5920 ≤ (SA m).toNat := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  have hf : (F m).toNat = (G m).toNat - 32 := by
    unfold F; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega_only [h3]
  exact ⟨hf, by omega_only [h3, hf], by omega_only [h4, hf, h3]⟩

theorem f_add {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o ≤ 5920) :
    (F m + BitVec.ofNat 64 o).toNat = (F m).toNat + o := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  rw [toNat_add_ofNat _ _ (by omega_only [f2, h4, h0, ho, h5, h1])]

theorem mapF {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (F m) 5920 ∧ NoWrap (F m) 5920 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  exact part_ok hpre.kMap hpre.kNw hk (by omega_only [f1]) (by omega_only [f2, h0, h1])

/-- A read-only object's bytes are outside what the task and the prelude write. -/
theorem ro_out {m : MachineData} (hpre : Pre m) [XHostV] (hP : BP m) {o : Ob} (ho : o.ok m) {d0 : DataMem}
    (hk0 : Kept m.dmem d0) {t : Nat} (ht : t < eOf m) {j : Nat} (hj : j < (oAt m o).2) :
    ¬ XT m t ((oAt m o).1 + BitVec.ofNat 64 j) ∧ ¬ W0 m d0 ((oAt m o).1 + BitVec.ofNat 64 j) := by
  obtain ⟨hm, hn, hz, hg, hout⟩ := hP.ro o ho (by omega)
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := nums hpre
  unfold NoWrap at hn
  unfold Apart at hz hg hout
  have e : ((oAt m o).1 + BitVec.ofNat 64 j).toNat = (oAt m o).1.toNat + j :=
    toNat_add_ofNat _ _ (by omega_only [hn, hj])
  have hs : (m.dmem.get? ((oAt m o).1 + BitVec.ofNat 64 j)).isSome := hm j hj
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h | h | h | h
    · have hb : (outE m (sOf m)).toNat + 24 * (t - sOf m) ≤ 2 ^ 64 := by omega_only [n0, ht]
      rw [inRange_iff hb, e] at h
      omega_only [h, hout, hj, ht]
    · rw [inRange_iff (by omega_only [n2]), e] at h; omega_only [h, hg, hj]
    · rw [inRange_iff (by omega_only [n1]), e] at h; omega_only [h, hz, hj]
    · rw [h] at hs; exact absurd hs (by decide)
  · rcases h with h | h | h
    · rw [inRange_iff (by omega_only [n1]), e] at h; omega_only [h, hz, hj]
    · rw [inRange_iff (by omega_only [n2]), e] at h; omega_only [h, hg, hj]
    · have := hk0 _ hs; rw [h] at this; exact absurd this (by decide)

/-- **A read-only object's word**, at the entry's value in any memory reached by writes in `XT` then `W0`. -/
theorem ro_word {m : MachineData} (hpre : Pre m) [XHostV] (hP : BP m) {o : Ob} (ho : o.ok m) {d0 d : DataMem}
    (hk0 : Kept m.dmem d0) {t : Nat} (ht : t < eOf m) (h0 : SameOutside m.dmem d0 (XT m t))
    (hf : SameOutside d0 d (W0 m d0)) {j : Nat} (hj : j + 8 ≤ (oAt m o).2) :
    word d ((oAt m o).1 + BitVec.ofNat 64 j) = word m.dmem ((oAt m o).1 + BitVec.ofNat 64 j) := by
  rw [hf.word fun i hi => ?_, h0.word fun i hi => ?_]
  · rw [add_off]; exact (ro_out hpre hP ho hk0 ht (j := j + i) (by omega_only [hj, hi])).1
  · rw [add_off]; exact (ro_out hpre hP ho hk0 ht (j := j + i) (by omega_only [hj, hi])).2

/-- A read-only object is data memory in any memory `d0` keeps. -/
theorem ro_map {m : MachineData} [XHostV] (hP : BP m) {o : Ob} (ho : o.ok m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (oAt m o).1 (oAt m o).2 ∧ NoWrap (oAt m o).1 (oAt m o).2 := by
  rcases Nat.eq_zero_or_pos (oAt m o).2 with h0 | h0
  · have := (oAt m o).1.isLt
    rw [h0]; exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), by unfold NoWrap; omega⟩
  · exact ⟨(hP.ro o ho h0).1.of_kept hk, (hP.ro o ho h0).2.1⟩

section
variable [XHostV]

/-- **What every point of the prelude keeps.** -/
structure Fx (m : MachineData) (t : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  lo : sOf m ≤ t
  hi : t < eOf m
  h0 : SameOutside m.dmem d0 (XT m t)
  k0 : Kept m.dmem d0
  rsp : rspOf st.data = G m
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  r13 : st.data.regs.get64 .r13 = m.regs.get64 .rdx
  r15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544
  cf : CallFrame m (SA m) (svWs m) st.data
  cst : Cst m st.data.dmem
  fr : SameOutside d0 st.data.dmem (W0 m d0)
  kp : Kept d0 st.data.dmem
  lv : ∀ q, (d0.get? q).isSome → live st.data.dmem q = live d0 q

end

/-! ## The range's numbers -/

omit [AllocModel] in
theorem mulNX (a : Nat) (x : BitVec 64) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 a) x = BitVec.ofNat 64 (a * x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod]

omit [AllocModel] in
theorem mulXN (x : BitVec 64) (a : Nat) :
    BinOp.apply .mul .W64 x (BitVec.ofNat 64 a) = BitVec.ofNat 64 (x.toNat * a) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod]

section
variable [Labels]

omit [AllocModel] in
theorem range_vals {m : MachineData} {E : Env} {t : Nat} (ht : t < 2 ^ 64) (hb : E.regs .rbx = BitVec.ofNat 64 t)
    (h1 : E.load 1 0 8 = nrW m) (h2 : E.load 2 0 8 = perW m) (h3 : E.load 3 0 8 = nbW m)
    (hkp : (kOf m t + 1) * (perW m).toNat < 2 ^ 64) (hne : bS m t < bE m t) :
    kS.eval E = BitVec.ofNat 64 (kOf m t) ∧ bsS.eval E = BitVec.ofNat 64 (bS m t) ∧
      beS.eval E = BitVec.ofNat 64 (bE m t) ∧ lenS.eval E = BitVec.ofNat 64 (bL m t) := by
  have hk : kS.eval E = BitVec.ofNat 64 (kOf m t) := by
    show BinOp.apply .umod .W64 (E.regs .rbx) (E.load 1 0 8) = _
    rw [hb, h1, umodN ht]
    rfl
  have hnb : nbW m = BitVec.ofNat 64 (nbW m).toNat := toN _
  have hs : bsS.eval E = BitVec.ofNat 64 (bS m t) := by
    show BinOp.apply .mul .W64 (E.load 2 0 8) (kS.eval E) = _
    rw [hk, h2, mulXN, Nat.mul_comm]
    rfl
  have he1 : e1S.eval E = BitVec.ofNat 64 ((kOf m t + 1) * (perW m).toNat) := by
    show BinOp.apply .mul .W64 (BinOp.apply .add .W64 (kS.eval E) (BitVec.ofNat 64 1)) (E.load 2 0 8) = _
    rw [hk, addN, h2, mulNX]
  have hlt : ∀ a b : Nat, a < 2 ^ 64 → b < 2 ^ 64 →
      (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := fun a b ha hb => by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have hnb64 := (nbW m).isLt
  have he : beS.eval E = BitVec.ofNat 64 (bE m t) := by
    show (if !(CmpOp.apply .ult .W64 (e1S.eval E) (E.load 3 0 8)) then E.load 3 0 8 else e1S.eval E) = _
    rw [he1, h3, hnb]
    simp only [CmpOp.apply, low_W64, hlt _ _ hkp hnb64, bE]
    by_cases hc : (kOf m t + 1) * (perW m).toNat < (nbW m).toNat
    · simp [hc, Nat.min_eq_left (Nat.le_of_lt hc)]
    · simp [hc, Nat.min_eq_right (by omega : (nbW m).toNat ≤ (kOf m t + 1) * (perW m).toNat)]
  refine ⟨hk, hs, he, ?_⟩
  have hbs : bS m t < 2 ^ 64 := by unfold bE at hne; omega
  have hbe : bE m t < 2 ^ 64 := by unfold bE; omega
  show (if CmpOp.apply .ult .W64 (beS.eval E) (bsS.eval E) then (0 : BitVec 64) else
    BinOp.apply .sub .W64 (beS.eval E) (bsS.eval E)) = _
  rw [he, hs]
  simp only [CmpOp.apply, low_W64, hlt _ _ hbe hbs, show ¬ bE m t < bS m t by omega, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  exact subN (Nat.le_of_lt hne)

end

end

end X86.Pilot.NC35BodyKit
