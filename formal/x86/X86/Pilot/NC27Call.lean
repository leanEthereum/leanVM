module

public import X86.Pilot.NC27Entry
public import X86.Code.F.Transform_block_d4d1c2fa

/-!
# `New_call_27`: the head's environment, the frame above `transform_block`'s window
-/

namespace X86.Pilot.NC27

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_5cc2dc65 X86.Pilot.NC27Walks

@[expose] public section

def tfL : Label := X86.Code.F.Transform_block_d4d1c2fa.sym

theorem ofIn {a q : BitVec 64} {n : Nat} (h : InRange a n q) : ∃ i < n, q = a + BitVec.ofNat 64 i := by
  refine ⟨(q - a).toNat, h, ?_⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

section
variable [AllocModel] [XHostV]
variable {R : Nat}

/-- The head's environment: the frame (region 0), task `t`'s element (1), `num_ntts` (2), `split` (3), the return
address after the call. -/
abbrev EH (m d : MachineData) (t k : Nat) : Env :=
  Env.ofMachine d [(B m, 136), (ek m (cs m * t) 0, 32), (nnP m, 8), (spP m, 8)] (fun _ => 0)
    (Host.addrOf (k + 52)).toBitVec

theorem ek_nat {m : MachineData} (hpre : Pre R m) {t o : Nat} (ht : t < eOf m) (ho : o < 32) :
    (ek m (cs m * t) o).toNat = (bkB m).toNat + (32 * (cs m * t) + o) ∧ 32 * (cs m * t) + 32 ≤ 32 * tot m := by
  have hbk := hpre.bk.nw
  unfold NoWrap at hbk
  have hcs : cs m * t + cs m ≤ tot m := by
    have := Nat.mul_le_mul_left (cs m) (show t + 1 ≤ eOf m from ht)
    have := hpre.full
    rw [Nat.mul_succ] at *
    omega
  have hc0 := hpre.cs0
  exact ⟨toNat_add_ofNat _ _ (by omega_only [hbk, hcs, hc0, ho]), by omega⟩

theorem eh_wf {m d : MachineData} (hpre : Pre R m) (hk : Kept m.dmem d.dmem) {t : Nat} (ht : t < eOf m) (k : Nat) :
    (EH m d t k).WF := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  obtain ⟨fm, fn⟩ := frame_ok hpre hk
  obtain ⟨e0, e1⟩ := ek_nat hpre ht (o := 0) (by omega)
  have hbk := hpre.bk.nw
  unfold NoWrap at hbk
  have em : Mapped d.dmem (ek m (cs m * t) 0) 32 := by
    refine mapped_sub (hpre.bk.map.of_kept hk) hpre.bk.nw (by omega) (by omega)
  have nm := hpre.nnA.map.of_kept hk
  have sm := hpre.spA.map.of_kept hk
  have nn := hpre.nnA.nw
  have sn := hpre.spA.nw
  have bkK := hpre.bk.ks
  have nk := hpre.nnA.ks
  have sk := hpre.spA.ks
  have bn := hpre.bn
  have bs := hpre.bs
  have ns := hpre.ns
  unfold NoWrap at fn nn sn
  unfold Apart at bkK nk sk bn bs ns
  have h1 : (ek m (cs m * t) 0).toNat + 32 ≤ (B m).toNat ∨ (B m).toNat + 136 ≤ (ek m (cs m * t) 0).toNat := by
    omega_only [bkK, e0, e1, g0, g1, g2]
  have h2 : (nnP m).toNat + 8 ≤ (B m).toNat ∨ (B m).toNat + 136 ≤ (nnP m).toNat := by omega_only [nk, g0, g1, g2]
  have h3 : (spP m).toNat + 8 ≤ (B m).toNat ∨ (B m).toNat + 136 ≤ (spP m).toNat := by omega_only [sk, g0, g1, g2]
  have h4 : (ek m (cs m * t) 0).toNat + 32 ≤ (nnP m).toNat ∨ (nnP m).toNat + 8 ≤ (ek m (cs m * t) 0).toNat := by
    omega_only [bn, e0, e1]
  have h5 : (ek m (cs m * t) 0).toNat + 32 ≤ (spP m).toNat ∨ (spP m).toNat + 8 ≤ (ek m (cs m * t) 0).toNat := by
    omega_only [bs, e0, e1]
  have hen : (ek m (cs m * t) 0).toNat + 32 ≤ 2 ^ 64 := by omega_only [hbk, e0, e1]
  clear bkK nk sk bn bs
  env_auto

/-- Word `o` of task `t`'s element at a point where tasks `[s, t)` wrote: the entry's. -/
theorem elemW {m : MachineData} (hpre : Pre R m) {t : Nat} (ht : t < eOf m) {d : DataMem}
    (hf : SameOutside m.dmem d (Wr R m t)) {o : Nat} (ho : o + 8 ≤ 32) :
    word d (ek m (cs m * t) 0 + BitVec.ofNat 64 o) = word m.dmem (ek m (cs m * t) o) := by
  have e1 := (ek_nat hpre ht (o := 0) (by omega)).2
  have e : ek m (cs m * t) 0 + BitVec.ofNat 64 o = bkB m + BitVec.ofNat 64 (32 * (cs m * t) + o) := by
    unfold ek; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_zero]
  rw [e, ap_word hpre hpre.bk (Nat.le_of_lt ht) hf (by omega)]
  rfl

/-- A byte of the frame above `transform_block`'s window, the return address included: not in what it may write. -/
theorem frNot {m d : MachineData} {t : Nat} (hpre : Pre R m) (h : Args R m t d) {a : BitVec 64}
    (h1 : (B m).toNat + 8 ≤ a.toNat) (h2 : a.toNat < (B m).toNat + 136) : ¬TfB.Fr d a := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have kN := hpre.kNw
  unfold NoWrap at kN
  have hK : InRange (K R m) (wsz R + 136) a := by rw [inRange_iff kN]; omega_only [h1, h2, g0, g1, g2, g3]
  have hb := hpre.blk t h.lo h.lt
  have ho := hpre.out t h.lo h.lt
  rintro (hin | hin | hW | hG | hn)
  · rw [show TfB.blkOf d = bT m t from h.si, h.lenOf hpre] at hin
    obtain ⟨i, hi, e⟩ := ofIn hin
    rw [e] at hK
    exact not_inRange_of_apart hb.ks hb.nw hpre.kNw hi hK
  · rw [show TfB.outOf d = oT m t from h.cx, h.oN hpre] at hin
    obtain ⟨i, hi, e⟩ := ofIn hin
    rw [e] at hK
    exact not_inRange_of_apart ho.ks ho.nw hpre.kNw hi hK
  · rw [h.W hpre, h.wsz hpre, inRange_iff (hpre.kNw.mono (by omega))] at hW
    omega_only [hW, h1, g0, g1, g2]
  · obtain ⟨i, hi, e⟩ := ofIn hK
    rw [e] at hG
    exact not_inRange_of_apart hpre.kG hpre.kNw base_nw hi hG
  · obtain ⟨i, hi, e⟩ := ofIn hK
    have := (hpre.kMap.of_kept h.kept) i hi
    rw [← e, hn] at this
    exact absurd this (by decide)

end

end

end X86.Pilot.NC27
