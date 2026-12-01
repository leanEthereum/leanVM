module

public import X86.Pilot.BSFam

/-!
# `deferred::bytecode_sums`' dispatch: the task's precondition

`ro_mk`: an input range is `NC15Model.Ro` at the task's entry (its bytes as at the call, apart from the task's
stack, the outputs and the registry). `lo15`, `hi15`: the task's blocks are the model's (`loB`). `pre15`:
`NC15Model.Pre` at every range's entry.
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
open X86.End (stackWin)

@[expose] public section

section
variable [XHostV] [AllocModel] {D : Nat} {m d m1 : MachineData} {w bb : BitVec 64} {s e : Nat}

omit [XHostV] in
/-- A range's slots inside the slots' block. -/
theorem out_sub (hA : AtC D m w bb d) (he : e ≤ nB m) {p : BitVec 64}
    (h : InRange (bb + BitVec.ofNat 64 (24 * s)) (24 * (e - s)) p) : InRange bb (24 * nB m) p := by
  have hn := hA.bk.fresh.1
  unfold NoWrap at hn
  rcases Nat.lt_or_ge s e with hs | hs
  · have e1 : (bb + BitVec.ofNat 64 (24 * s)).toNat = bb.toNat + 24 * s := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [e1]; omega), e1] at h
    rw [inRange_iff (by omega)]
    omega
  · unfold InRange at h; rw [show e - s = 0 by omega] at h; omega

omit [XHostV] in
/-- The task's stack is its family's window. -/
theorem T_in {p : BitVec 64} (h : InRange (NC15Model.T m1) (stack + 312) p) :
    InRange (stackWin (stack + 304) m1) (stack + 304 + 8) p := by
  unfold InRange NC15Model.T at h
  show (p - (rspOf m1 - BitVec.ofNat 64 (stack + 304))).toNat < stack + 304 + 8
  exact Nat.lt_of_lt_of_le h (by omega)

/-- **An input range at the task's entry.** -/
theorem ro_mk (hpre : Pre D m) (hA : AtC D m w bb d) (hti : TaskInA (famB m w bb) d s e m1)
    (hS : Same15 m w bb s e m1) (hs : s < e) (he : e ≤ nB m) {x : BitVec 64} {n : Nat} (hn : 0 < n)
    (hro : ∀ p, InRange x n p → roB m w p) (hm : Mapped d.dmem x n) (hnw : NoWrap x n)
    (hg : Apart x n base size) : NC15Model.Ro m1 x n := by
  have hO : NC15Model.outE m1 (NC15Model.sOf m1) = bb + BitVec.ofNat 64 (24 * s) := by
    unfold NC15Model.outE; rw [hS.qout, hS.qs]
  have hE : 24 * (NC15Model.eOf m1 - NC15Model.sOf m1) = 24 * (e - s) := by rw [hS.qe, hS.qs]
  refine ⟨mapped_of_agree hm hnw fun p hp => hti.toIn.shared p (.inl (hro p hp)), hnw,
    apart_of_notIn hn (by omega) fun p hp hk => hti.toIn.apart p (T_in hk) (.inl (hro p hp)), ?_, hg⟩
  rw [hO, hE]
  exact apart_of_notIn hn (by omega) fun p hp ho => ro_out hpre hA (hro p hp) (out_sub hA he ho)

/-- The task's block `b` starts at the model's. -/
theorem lo15 (hpre : Pre D m) (hS : Same15 m w bb s e m1) {b : Nat} (hb : b ≤ 128) :
    NC15Model.loT m1 b = loB m b := by
  have hp := ps_lt hpre
  have hnb := nB_le m
  have h1 : nW m < 2 ^ 64 := by unfold nW; omega
  have h2 : b < 2 ^ 64 := by omega
  have h3 : nW m * b < 2 ^ 64 := by
    have := Nat.mul_le_mul_left (nW m) hb
    unfold nW at this ⊢
    omega
  have h4 : nB m < 2 ^ 64 := by omega
  unfold NC15Model.loT NC15Model.loW loB
  rw [hS.qnW, hS.qbkW, BitVec.toNat_udiv, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4]

/-- The task's block `b` ends at the model's block `b + 1`. -/
theorem hi15 (hpre : Pre D m) (hS : Same15 m w bb s e m1) {b : Nat} (hb : b < 128) :
    NC15Model.hiT m1 b = loB m (b + 1) := by
  have e1 := lo15 hpre hS (b := b + 1) hb
  unfold NC15Model.loT NC15Model.loW at e1
  unfold NC15Model.hiT NC15Model.hiW
  rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  exact e1

omit [XHostV] [AllocModel] in
/-- A block ends within the weights. -/
theorem loB_le (m : MachineData) {b : Nat} (hb : b + 1 ≤ nB m) : loB m (b + 1) ≤ nW m := by
  unfold loB
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_comm (nB m)]
  exact Nat.mul_le_mul_left _ hb

/-- **The task's precondition at every range's entry.** -/
theorem pre15 (hpre : Pre D m) (hA : AtC D m w bb d) (hti : TaskInA (famB m w bb) d s e m1) (hs : s < e)
    (he : e ≤ nB m) : NC15Model.Pre m1 := by
  have hS := same15 hpre hA hti hs he
  have hst := hti.toIn.stack
  have hk := hA.cf.kept
  have hz := hpre.nz hA.nz
  have hp := ps_lt hpre
  have hnb := nB_le m
  have hnw : 0 < 16 * nW m := by have := hz.ps0; unfold nW; omega
  have e8 : stack + 312 = stack + 304 + 8 := by omega
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  obtain ⟨-, nw16, -⟩ := frame_ok hpre hk (o := 16) (n := 168) (by decide) (by decide)
  have roF : ∀ o n, 16 ≤ o → o + n ≤ 184 → 0 < n → NC15Model.Ro m1 (B m + BitVec.ofNat 64 o) n :=
    fun o n h1 h2 hn => by
      obtain ⟨mm, nw, g⟩ := frame_ok hpre hk (o := o) (n := n) (by omega) hn
      refine ro_mk hpre hA hti hS hs he hn (fun p hp => .inl ?_) mm nw g
      rw [inRange_iff nw, fa0 hpre (by omega)] at hp
      rw [inRange_iff nw16, fa0 hpre (by decide)]
      omega
  have fA : ∀ o1 n1 o2 n2, o1 + n1 ≤ 240 → o2 + n2 ≤ 240 → 0 < n1 → 0 < n2 →
      o1 + n1 ≤ o2 ∨ o2 + n2 ≤ o1 → Apart (B m + BitVec.ofNat 64 o1) n1 (B m + BitVec.ofNat 64 o2) n2 :=
    fun o1 n1 o2 n2 h1 h2 p1 p2 h => by
    unfold Apart
    rw [fa0 hpre (by omega), fa0 hpre (by omega)]
    omega
  have wF : ∀ o n, o + n ≤ 240 → 0 < n → Apart (B m + BitVec.ofNat 64 o) n w (16 * nW m) := fun o n h hn => by
    obtain ⟨mm, nw, -⟩ := frame_ok hpre (Kept.refl _) (o := o) (n := n) h hn
    exact (fresh_apart hA.wts.bk.fresh hnw mm hn nw).symm
  have hO : NC15Model.outE m1 (NC15Model.sOf m1) = bb + BitVec.ofNat 64 (24 * s) := by
    unfold NC15Model.outE; rw [hS.qout, hS.qs]
  have hE : 24 * (NC15Model.eOf m1 - NC15Model.sOf m1) = 24 * (e - s) := by rw [hS.qe, hS.qs]
  have anw := hA.bk.fresh.1
  unfold NoWrap at anw
  have e1 : (bb + BitVec.ofNat 64 (24 * s)).toNat = bb.toNat + 24 * s := toNat_add_ofNat _ _ (by omega)
  obtain ⟨oM, oN⟩ := part_ok hA.bk.fresh.2.2.1 hA.bk.fresh.1 (Kept.refl _) (b := bb + BitVec.ofNat 64 (24 * s))
    (n := 24 * (e - s)) (by omega) (by omega)
  have rw' := rows_ok hpre
  have roW : NC15Model.Ro m1 w (16 * nW m) := ro_mk hpre hA hti hS hs he hnw (fun p hp => .inr (.inl hp))
    hA.wts.bk.fresh.2.2.1 hA.wts.bk.fresh.1 hA.wts.bk.fresh.2.2.2
  have roR : NC15Model.Ro m1 (rowsP m) (8 * (13312 * ps m)) := ro_mk hpre hA hti hS hs he
    (by have := hz.ps0; omega) (fun p hp => .inr (.inr hp)) (rw'.1.of_kept hk) rw'.2.1 rw'.2.2
  refine ⟨hst.1, hti.toIn.align, by rw [e8]; exact hst.2.2, by rw [e8]; exact stack_nw hst,
    by rw [e8]; exact hti.regApart, hti.toIn.df, ?_, by rw [hO, hE]; exact oN, ?_, ?_,
    by rw [hS.qcl]; exact roF 16 40 (by decide) (by decide) (by decide),
    by rw [hS.qc0]; exact roF 96 8 (by decide) (by decide) (by decide),
    by rw [hS.qwAP]; exact roF 176 8 (by decide) (by decide) (by decide),
    by rw [hS.qc8]; exact roF 88 8 (by decide) (by decide) (by decide),
    by rw [hS.qc16]; exact roF 104 8 (by decide) (by decide) (by decide),
    by rw [hS.qfc]; exact roF 112 40 (by decide) (by decide) (by decide),
    by rw [hS.qwFP]; exact roF 176 8 (by decide) (by decide) (by decide),
    by rw [hS.qwP, hS.qwlen]; exact roW, by rw [hS.qrP, hS.qrlen]; exact roR,
    by rw [hS.qc0, hS.qwAP]; exact fA 96 8 176 8 (by decide) (by decide) (by decide) (by decide) (by decide),
    by rw [hS.qc8, hS.qc16]; exact fA 88 8 104 8 (by decide) (by decide) (by decide) (by decide) (by decide),
    by rw [hS.qfc, hS.qwFP]
       exact fA 112 40 176 8 (by decide) (by decide) (by decide) (by decide) (by decide),
    by rw [hS.qfc, hS.qwP, hS.qwlen]; exact wF 112 40 (by decide) (by decide),
    by rw [hS.qwFP, hS.qwP, hS.qwlen]; exact wF 176 8 (by decide) (by decide), ?_,
    by rw [hS.qwA]; omega, fun b h1 h2 _ => ?_⟩
  · rw [hO, hE]
    exact mapped_of_agree oM oN fun p hp => hti.toIn.shared p (.inr ⟨he, hp⟩)
  · rw [hO, hE]
    exact apart_of_notIn (by omega) (by omega) fun p hp hk' => hti.toIn.apart p (T_in hk') (.inr ⟨he, hp⟩)
  · rw [hO, hE]
    have ag := hA.bk.fresh.2.2.2
    unfold Apart at ag ⊢
    rw [e1]
    omega
  · rw [hS.qbkW]
    intro h0
    have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nB m < 2 ^ 64)] at this
    change nB m = 0 at this
    have h0 := hz.ps0
    unfold nB nW at this
    omega
  · have hb2 : b < e := by rw [← hS.qe]; exact h2
    rw [hi15 hpre hS (by omega), hS.qwlen, hS.qwF, hS.qrlen]
    have h3 := loB_le m (b := b) (by omega)
    refine ⟨h3, ?_⟩
    unfold nW at h3
    omega

end

end

end X86.Pilot.BS
