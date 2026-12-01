module

public import X86.Pilot.NC35TurnDefs
public import X86.Pilot.NC35BodyPre3

/-!
# `Terms::project`'s pool task (`New_call_35`): a pattern's turn, the model

The state after pattern `p + 1` from pattern `p`'s (`pq_succ`); `active` from the claim scan (`act_true`,
`act_false`); `qStep`'s three cases; `q`'s store (`ps_store`). `dot_block` as the binary accumulates it: `oW j J` is
word
`J` of turn `j`'s products (`mul_base_unreduced` of `pi`'s elements `8 j ..` by `words`' elements `8 j ..`), `dA j J`
its sum over the first `j` turns, and the folded accumulators are `xs128`'s limbs (`comb`).
-/

namespace X86.Pilot.NC35TurnPatTM

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC35Model X86.Pilot.NC35Body X86.Pilot.NC35TurnDefs
open X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyPre3 X86.Pilot.FieldDot

@[expose] public section

section
variable [XHostV]

/-! ## The model's state -/

theorem pq_succ {m : MachineData} {t h p : Nat} :
    pq m t h (p + 1) = { pq m t h p with q := qStep m t h (blk m t h) (sm m t h) (pq m t h p).q p } := by
  unfold pq qP
  rw [List.range_succ, List.foldl_append]
  rfl

end

theorem act_true {m : MachineData} {p h i : Nat} (hi : i < pcN m p)
    (hc : cS m (pcl m p i) ≤ h ∧ h < cE m (pcl m p i)) : active m p h = true :=
  List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi, decide_eq_true hc⟩

theorem act_false {m : MachineData} {p h : Nat} (hc : ∀ i < pcN m p, ¬(cS m (pcl m p i) ≤ h ∧ h < cE m (pcl m p i))) :
    active m p h = false := by
  unfold active
  rw [Bool.eq_false_iff]
  intro ha
  obtain ⟨i, hi, hd⟩ := List.any_eq_true.mp ha
  exact hc i (List.mem_range.mp hi) (of_decide_eq_true hd)

theorem qs_inact {m : MachineData} {t h p : Nat} {w : Nat → BitVec 64} {s : Bool} {q : Nat → BitVec 64}
    (ha : active m p h = false) : qStep m t h w s q p = q := by
  unfold qStep; rw [ha]; rfl

theorem qs_copy {m : MachineData} {t h p : Nat} {w : Nat → BitVec 64} {s : Bool} {q : Nat → BitVec 64}
    (ha : active m p h = true) (hs : s = true) (ha' : active m p (h - 1) = true) :
    qStep m t h w s q p = upd2 q (p * bL m t + (h - bS m t))
      (fun c => q (2 * (p * bL m t + (h - bS m t) - 1) + c)) := by
  unfold qStep; rw [ha, hs, ha']; rfl

theorem qs_dot {m : MachineData} {t h p : Nat} {w : Nat → BitVec 64} {s : Bool} {q : Nat → BitVec 64}
    (ha : active m p h = true) (hd : (s && active m p (h - 1)) = false) :
    qStep m t h w s q p = upd2 q (p * bL m t + (h - bS m t)) (dotBlock (piW m p) w) := by
  unfold qStep; rw [ha, hd]; rfl

/-! ## `dot_block` as the binary accumulates it -/

section
variable [XHostV]

/-- Word `J` of turn `j`'s products: element `e = 2 (J / 8) + J / 2 % 2`, limb `J / 4 % 2` of `pi`, half `J % 2`. -/
def oW (m : MachineData) (t h p j J : Nat) : BitVec 64 :=
  (BitVec.clmul (piW m p (16 * j + 2 * (2 * (J / 8) + J / 2 % 2) + J / 4 % 2))
    (blk m t h (8 * j + (2 * (J / 8) + J / 2 % 2)))).extractLsb' (64 * (J % 2)) 64

/-- Word `J` summed over the first `j` turns. -/
def dA (m : MachineData) (t h p j J : Nat) : BitVec 64 := xs j fun j' => oW m t h p j' J

theorem dA_succ (m : MachineData) (t h p j J : Nat) : dA m t h p (j + 1) J = dA m t h p j J ^^^ oW m t h p j J :=
  rfl

theorem dA_zero (m : MachineData) (t h p J : Nat) : dA m t h p 0 J = 0 := rfl

end

theorem xs_add8 (k : Nat) (g : Nat → BitVec 64) : xs (k + 8) g = xs k g ^^^ xs 8 (fun e => g (k + e)) := by
  simp only [xs, Nat.add_zero, BitVec.zero_xor]
  ac_rfl

theorem xs_split (n : Nat) (g : Nat → BitVec 64) : xs (8 * n) g = xs n (fun t => xs 8 (fun e => g (8 * t + e))) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, xs_add8, ih]; rfl

theorem xs_split64 (g : Nat → BitVec 64) : xs 64 g = xs 8 (fun t => xs 8 (fun e => g (8 * t + e))) := xs_split 8 g

theorem xs128_ext (n : Nat) (F : Nat → BitVec 128) (s : Nat) :
    (xs128 n F).extractLsb' s 64 = xs n (fun x => (F x).extractLsb' s 64) := by
  induction n with
  | zero =>
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [xs128, xs]
  | succ n ih => simp only [xs128, xs, BitVec.extractLsb'_xor, ih]

section
variable [XHostV]

/-- Word `J (e, c, q)` of the sums is `xs128`'s words over the elements `8 t + e`. -/
theorem dA_J {m : MachineData} {t h p e c q : Nat} (hc : c < 2) (hq : q < 2) :
    dA m t h p 8 (8 * (e / 2) + 4 * c + 2 * (e % 2) + q) =
      xs 8 (fun t' =>
        (BitVec.clmul (piW m p (2 * (8 * t' + e) + c)) (blk m t h (8 * t' + e))).extractLsb' (64 * q) 64) := by
  unfold dA oW
  have e1 : 2 * ((8 * (e / 2) + 4 * c + 2 * (e % 2) + q) / 8) + (8 * (e / 2) + 4 * c + 2 * (e % 2) + q) / 2 % 2 =
      e := by
    omega
  have e2 : (8 * (e / 2) + 4 * c + 2 * (e % 2) + q) / 4 % 2 = c := by omega
  have e3 : (8 * (e / 2) + 4 * c + 2 * (e % 2) + q) % 2 = q := by omega
  rw [e1, e2, e3]
  refine congrArg (xs 8) (funext fun t' => ?_)
  rw [show 16 * t' + 2 * e + c = 2 * (8 * t' + e) + c by omega]

/-- **The folded accumulators** (lanes `2 + q` and `q` of chunks `2 + c`, `c`, `4 + c`, `6 + c`) are limb `c`'s word
`q` of `dot_block`'s unreduced sum. -/
theorem comb {m : MachineData} {t h p c q : Nat} (hc : c < 2) (hq : q < 2) :
    ((dA m t h p 8 (4 * (2 + c) + (2 + q)) ^^^ dA m t h p 8 (4 * c + (2 + q))) ^^^
      (dA m t h p 8 (4 * (4 + c) + (2 + q)) ^^^ dA m t h p 8 (4 * (6 + c) + (2 + q)))) ^^^
    ((dA m t h p 8 (4 * (2 + c) + q) ^^^ dA m t h p 8 (4 * c + q)) ^^^
      (dA m t h p 8 (4 * (4 + c) + q) ^^^ dA m t h p 8 (4 * (6 + c) + q))) =
    (xs128 64 fun x => BitVec.clmul (piW m p (2 * x + c)) (blk m t h x)).extractLsb' (64 * q) 64 := by
  rw [xs128_ext, xs_split64, xs8]
  rw [show 4 * (2 + c) + (2 + q) = 8 * (3 / 2) + 4 * c + 2 * (3 % 2) + q by omega, dA_J (e := 3) hc hq,
    show 4 * c + (2 + q) = 8 * (1 / 2) + 4 * c + 2 * (1 % 2) + q by omega, dA_J (e := 1) hc hq,
    show 4 * (4 + c) + (2 + q) = 8 * (5 / 2) + 4 * c + 2 * (5 % 2) + q by omega, dA_J (e := 5) hc hq,
    show 4 * (6 + c) + (2 + q) = 8 * (7 / 2) + 4 * c + 2 * (7 % 2) + q by omega, dA_J (e := 7) hc hq,
    show 4 * (2 + c) + q = 8 * (2 / 2) + 4 * c + 2 * (2 % 2) + q by omega, dA_J (e := 2) hc hq,
    show 4 * c + q = 8 * (0 / 2) + 4 * c + 2 * (0 % 2) + q by omega, dA_J (e := 0) hc hq,
    show 4 * (4 + c) + q = 8 * (4 / 2) + 4 * c + 2 * (4 % 2) + q by omega, dA_J (e := 4) hc hq,
    show 4 * (6 + c) + q = 8 * (6 / 2) + 4 * c + 2 * (6 % 2) + q by omega, dA_J (e := 6) hc hq]
  simp only [Nat.add_zero]
  ac_rfl

end

/-! ## `q`'s store -/

theorem upd2_lo (q : Nat → BitVec 64) (i : Nat) (v : Nat → BitVec 64) : upd2 q i v (2 * i) = v 0 := by
  simp [upd2]

theorem upd2_hi (q : Nat → BitVec 64) (i : Nat) (v : Nat → BitVec 64) : upd2 q i v (2 * i + 1) = v 1 := by
  simp [upd2]

theorem upd2_ne (q : Nat → BitVec 64) (i : Nat) (v : Nat → BitVec 64) {a : Nat} (h1 : a ≠ 2 * i)
    (h2 : a ≠ 2 * i + 1) : upd2 q i v a = q a := by
  simp [upd2, h1, h2]

section
variable [AllocModel]

/-- **`q[i]` stored**: the model's state with element `i` set, from a change of `q[i]`'s 16 bytes alone. -/
theorem ps_store {m : MachineData} {t : Nat} {d0 d d' : DataMem} {A : Alc} (hH : Heap m t d0 d A) {s : PSt}
    (hs : PsMem m t d A s) {i : Nat} (hi : i < nq m t) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → A.qp.toNat + 16 * i ≤ q.toNat ∧ q.toNat < A.qp.toNat + 16 * i + 16) {v : Nat → BitVec 64}
    (h0 : word d' (A.qp + BitVec.ofNat 64 (16 * i)) = v 0)
    (h1 : word d' (A.qp + BitVec.ofNat 64 (16 * i + 8)) = v 1) :
    PsMem m t d' A { s with q := upd2 s.q i v } := by
  have hcap := hH.qcap
  have hq0 : A.qc ≠ 0 := fun h => by
    have : A.qc.toNat = 0 := by rw [h]; rfl
    omega_only [hcap, this, hi]
  have qb := hH.qb hq0
  have qn := qb.nw
  unfold NoWrap at qn
  have rx : ∀ r < rgN m, ∀ o < 3136, ¬X (runA A r + BitVec.ofNat 64 o) := fun r hr o ho hx => by
    have hr0 : rgN m ≠ 0 := by omega_only [hr]
    have ap := hH.qr hq0 hr0
    have rn := (hH.rb hr0).nw
    unfold Apart at ap
    unfold NoWrap at rn
    have := hX _ hx
    unfold runA at this
    rw [add_off, toNat_add_ofNat _ _ (by omega_only [rn, hr, ho])] at this
    omega_only [this, ap, hr, ho, hcap, hi]
  have rw8 : ∀ r < rgN m, ∀ o, o + 8 ≤ 3136 → word d' (runA A r + BitVec.ofNat 64 o) =
      word d (runA A r + BitVec.ofNat 64 o) := fun r hr o ho =>
    hf.word fun j hj => by rw [add_off]; exact rx r hr (o + j) (by omega_only [ho, hj])
  refine ⟨fun a ha => ?_, fun r hr => ?_, fun r hr ht j hj => ?_, fun r hr j hj => ?_, fun r hr j hj => ?_⟩
  · show word d' (A.qp + BitVec.ofNat 64 (8 * a)) = upd2 s.q i v a
    by_cases e0 : a = 2 * i
    · subst e0; rw [upd2_lo, show 8 * (2 * i) = 16 * i by omega]; exact h0
    by_cases e1 : a = 2 * i + 1
    · subst e1; rw [upd2_hi, show 8 * (2 * i + 1) = 16 * i + 8 by omega]; exact h1
    rw [upd2_ne _ _ _ e0 e1, ← hs.q a ha]
    refine hf.word fun j hj hx => ?_
    have := hX _ hx
    rw [add_off, toNat_add_ofNat _ _ (by omega_only [qn, ha, hj, hcap])] at this
    omega_only [this, e0, e1, hj]
  · rw [hf _ (by have := rx r hr 0 (by decide); rwa [BitVec.add_zero] at this)]
    exact hs.tag r hr
  · rw [rw8 r hr _ (by omega_only [hj])]; exact hs.fold r hr ht j hj
  · rw [rw8 r hr _ (by omega_only [hj])]; exact hs.mass r hr j hj
  · rw [rw8 r hr _ (by omega_only [hj])]; exact hs.sig r hr j hj

end

end

end X86.Pilot.NC35TurnPatTM
