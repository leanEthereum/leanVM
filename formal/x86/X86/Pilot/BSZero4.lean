module

public import X86.Pilot.BSZero3
public import X86.Pilot.BSZeroPops

/-!
# `deferred::bytecode_sums`: the zero point's copy, its environment

The copy's turn (walk `w177`) runs over the frame, table word `t`, element `t` of the block and `out`
(`R177`); `wf177` its environment's `WF`; facts on the block's bytes (`fresh_none`) and the table's words through
`ZFix` (`tw_eq`); the exit test (`c8192`).
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums
open X86.Pilot.BSWalks

@[expose] public section

/-- The turn's regions. -/
def R177 (m : MachineData) (p : BitVec 64) (t : Nat) : List (BitVec 64 × Nat) :=
  [(B m, 240), (tP m + BitVec.ofNat 64 (8 * t), 8), (p + BitVec.ofNat 64 (16 * t), 16), (outOf m, 24)]

/-- Four regions pairwise apart. -/
theorem pw4 {a b c d : BitVec 64 × Nat} (h01 : Apart a.1 a.2 b.1 b.2) (h02 : Apart a.1 a.2 c.1 c.2)
    (h03 : Apart a.1 a.2 d.1 d.2) (h12 : Apart b.1 b.2 c.1 c.2) (h13 : Apart b.1 b.2 d.1 d.2)
    (h23 : Apart c.1 c.2 d.1 d.2) :
    List.Pairwise (fun e e' : BitVec 64 × Nat => Apart e.1 e.2 e'.1 e'.2) [a, b, c, d] :=
  List.Pairwise.cons (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact h01
      · exact h02
      · exact h03)
    (List.Pairwise.cons (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact h12
        · exact h13)
      (List.Pairwise.cons (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          subst hx
          exact h23)
        (List.Pairwise.cons (fun _ hx => by simp at hx) List.Pairwise.nil)))

/-- The exit test: `8 + 8 t` against `8192`. -/
theorem c8192 {t : Nat} (ht : t < 1024) :
    CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (BitVec.ofNat 64 (8 * t))) (BitVec.ofNat 64 8192) =
      decide (t = 1023) := by
  rw [eqN]
  apply decide_eq_decide.mpr
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

variable [AllocModel]

/-- A byte of a fresh block was not data memory. -/
theorem fresh_none {d d' : DataMem} {p q : BitVec 64} {n : Nat} (hF : Fresh d d' p n) (h1 : p.toNat ≤ q.toNat)
    (h2 : q.toNat < p.toNat + n) : d.get? q = none := by
  have hq : q = p + BitVec.ofNat 64 (q.toNat - p.toNat) := by
    apply BitVec.eq_of_toNat_eq
    have := hF.1
    unfold NoWrap at this
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  rw [hq]
  exact hF.2.1 _ (by omega)

variable [XHost]

/-- Table word `t` through `ZFix`'s frame. -/
theorem tw_eq {D : Nat} {m d : MachineData} (hpre : Pre D m) (hz : ZFix D m d) {t : Nat} (ht : t < tN m) :
    word d.dmem (tP m + BitVec.ofNat 64 (8 * t)) = tw m t := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  have tn := hpre.tNw
  have ta := hpre.tW
  have tg := hpre.tG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at tn b0
  unfold Apart at ta tg
  have e : ∀ i < 8, (tP m + BitVec.ofNat 64 (8 * t) + BitVec.ofNat 64 i).toNat = (tP m).toNat + 8 * t + i :=
    fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [tn, ht, hi])]
      omega_only []
  refine hz.fr.word fun i hi hX => ?_
  rcases hX with hX | hX | hX
  · rw [inRange_iff (by omega_only [hW, h0, h1]), hW, e i hi] at hX
    omega_only [hX, ta, hW, h0, h1, ht, hi]
  · rw [inRange_iff b0, e i hi] at hX
    omega_only [hX, tg, ht, hi]
  · have := hpre.tMap (8 * t + i) (by omega_only [ht, hi])
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hX
    rw [hX] at this
    exact absurd this (by decide)

/-- **The turn's environment.** -/
theorem wf177 {k D : Nat} {m : MachineData} (hpre : Pre D m) {p : BitVec 64} {t : Nat} {st : MachineState}
    (h : A177 k D m p t st) (vars : Nat → BitVec 64) (ret : BitVec 64) :
    (Env.ofMachine st.data (R177 m p t) vars ret).WF := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hk := h.zf.cf.kept
  have hF := h.bk.fresh
  have hFn := hF.1
  have hlt := h.lt
  have hbig := hpre.big
  have tn := hpre.tNw
  have hk0 : 232 ≤ Kw D + 224 := by unfold Kw; omega
  unfold NoWrap at hFn tn
  have e1 : (tP m + BitVec.ofNat 64 (8 * t)).toNat = (tP m).toNat + 8 * t :=
    toNat_add_ofNat _ _ (by omega_only [tn, hlt, hbig])
  have e2 : (p + BitVec.ofNat 64 (16 * t)).toNat = p.toNat + 16 * t := toNat_add_ofNat _ _ (by omega_only [hFn, hlt])
  obtain ⟨t1m, t1n⟩ := part_ok hpre.tMap hpre.tNw (Kept.refl _) (b := tP m + BitVec.ofNat 64 (8 * t)) (n := 8)
    (by omega_only [e1]) (by omega_only [e1, hlt, hbig])
  obtain ⟨b2m, b2n⟩ := part_ok hF.2.2.1 hF.1 (Kept.refl _) (b := p + BitVec.ofNat 64 (16 * t)) (n := 16)
    (by omega_only [e2]) (by omega_only [e2, hlt])
  have ta := hpre.tW
  have oa := hpre.oW
  have to := hpre.tO
  have pB := fresh_apart hF (by decide) hBm (by decide) hBn
  have pT := fresh_apart hF (by decide) t1m (by decide) t1n
  have pO := fresh_apart hF (by decide) hpre.oMap (by decide) hpre.oNw
  unfold Apart at ta oa to pB pT pO
  refine Env.wf_of ⟨⟨hBm.of_kept hk, hBn⟩, ⟨t1m.of_kept hk, t1n⟩, ⟨b2m, b2n⟩, ⟨hpre.oMap.of_kept hk, hpre.oNw⟩, trivial⟩
    (pw4 ?_ ?_ ?_ ?_ ?_ ?_)
  · show Apart (B m) 240 (tP m + BitVec.ofNat 64 (8 * t)) 8
    unfold Apart; rw [e1, hB]; omega_only [ta, hW, h0, h1, hk0, hlt, hbig]
  · show Apart (B m) 240 (p + BitVec.ofNat 64 (16 * t)) 16
    unfold Apart; rw [e2]; omega_only [pB, hlt]
  · show Apart (B m) 240 (outOf m) 24
    unfold Apart; rw [hB]; omega_only [oa, hW, h0, h1, hk0]
  · show Apart (tP m + BitVec.ofNat 64 (8 * t)) 8 (p + BitVec.ofNat 64 (16 * t)) 16
    unfold Apart; rw [e1, e2]; rw [e1] at pT; omega_only [pT, hlt]
  · show Apart (tP m + BitVec.ofNat 64 (8 * t)) 8 (outOf m) 24
    unfold Apart; rw [e1]; omega_only [to, hlt, hbig]
  · show Apart (p + BitVec.ofNat 64 (16 * t)) 16 (outOf m) 24
    unfold Apart; rw [e2]; omega_only [pO, hlt]

end

end X86.Pilot.BS
