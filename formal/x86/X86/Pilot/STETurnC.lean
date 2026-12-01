module

public import X86.Pilot.STETurnB7
public meta import X86.Code.F.Extend_1a6ad599
public meta import X86.Sym

/-!
# `Hints::extend`: from `grow_amortized`'s return to the copy's setup, and the copy

`turn53`: `w53` (`ud2` unless `grow_amortized` succeeded, which its contract gives) to the copy's setup (`P30`);
`turn30`: `w30` sets up and calls `memcpy` (to `P38`).
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Model X86.Pilot.STHPush X86.Pilot.STKAt X86.Code.F.Extend_1a6ad599

@[expose] public section

variable [AllocModel] {K : Nat} {o : BitVec 64} {hs os : List Strm} [XHostV]

omit [XHostV] in
/-- The frame apart from `self`'s stream `i`'s header. -/
theorem aFY_of (hK : 344 ≤ K) {m : MachineData} {t i : Nat} {d : DataMem} (hp : Pre K o hs os m)
    (ha : AH K o hs os m t i d) : (B m).toNat + 72 ≤ (sA d (selfOf m) i).toNat ∨
      (sA d (selfOf m) i).toNat + 24 ≤ (B m).toNat := by
  obtain ⟨g1, g2, g3, g4⟩ := geoW hK hp
  have hx := ha.hx
  have hi := ha.hi
  have mF := frame_ok hK hp hx
  have hB : (B m).toNat = (rspOf m).toNat - 64 := g4
  obtain ⟨-, -, hle, hb, mV, nV, gV, eS⟩ := hgeo hx.self hi
  obtain ⟨-, -, -, -, h5⟩ := sepx hx.sep
  have vW := (h5 _ (List.mem_append_left _ mem_blk0)).2.2
  rw [hb] at vW
  have vW' := vW (by dsimp only; omega) (by omega)
  unfold Apart at vW'
  dsimp only at vW'
  omega

omit [XHostV] in
/-- The frame still data memory with room. -/
theorem frame_room (hK : 344 ≤ K) {m : MachineData} {t i : Nat} {d d1 : DataMem} (hp : Pre K o hs os m)
    (ha : AH K o hs os m t i d)
    (hko : KeptOut d d1 (InRange (ptrAt d (sA d (selfOf m) i)) (blkAt d (sA d (selfOf m) i) 24))) :
    Mapped d1 (B m) 72 ∧ NoWrap (B m) 72 := by
  obtain ⟨g1, g2, g3, g4⟩ := geoW hK hp
  have mF := frame_ok hK hp ha.hx
  have hY : blkR d (sA d (selfOf m) i) 24 ∈ hBlksOf d (selfOf m) (H1 hs os t) ++ hBlksOf d o (oAt os t) :=
    List.mem_append_left _ (mem_O ha.hi)
  obtain ⟨b1, b2, -, -⟩ := hsx_bk ha.hx hY
  refine ⟨fun u hu => hko _ (fun h => ?_) (mF.1 u hu), mF.2⟩
  have h0 : blkAt d (sA d (selfOf m) i) 24 ≠ 0 := by unfold InRange at h; omega
  have mF2 := mF.2
  unfold NoWrap at mF2
  have qW : InRange (W K m) (stack + K + 8) (B m + BitVec.ofNat 64 u) := by
    rw [inRange_iff hp.stk.wNw, toNat_add_ofNat _ _ (by omega)]
    unfold B at mF2 ⊢
    omega
  exact not_both (b1 h0).2.1 hp.stk.wNw (b2 h0 (by omega)) h qW

/-- **From `grow_amortized`'s return to the copy's setup.** -/
theorem turn53 (hsz : 0 < size) (hK : 344 ≤ K) {k : Nat} (hp' : Placed code k) {m : MachineData}
    (hp : Pre K o hs os m) {t i : Nat} {d : DataMem} {st : MachineState} (hP : P53 K o hs os k m t i d st) :
    Eventually stepX (P30 K o hs os k m t i d) st := by
  have ha := hP.ah
  have g := ag_of hsz hp ha
  have aFY := aFY_of hK hp ha
  obtain ⟨rV, rL, -, -, -, -, -, rKo⟩ := hP.room
  have mF1 := frame_room hK hp ha rKo
  have yM : Mapped st.data.dmem (sA d (selfOf m) i) 24 := fun u hu => rKo _ (fun h => by
    have h0 : blkAt d (sA d (selfOf m) i) 24 ≠ 0 := by unfold InRange at h; omega
    have hc : capAt d (sA d (selfOf m) i) ≠ 0 := fun h' => h0 (by simp [blkAt, h'])
    obtain ⟨-, -, -, o4, -, o6⟩ := g.yv.own hc
    simp only [blkAt, hc, ↓reduceIte] at h
    exact not_both g.yN o4 o6.symm (inRange_self hu) h) (g.yM u hu)
  let E := Env.ofMachine st.data [(B m, 72), (sA d (selfOf m) i, 24)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [mF1, ⟨yM, g.yN⟩] [aFY]
  have hm : Match E S53 st.data := by match_with using [S53] [hP.rsp, hP.r15] []
  ok_split w53_ok with c0 k0 p0 m0 rg0 k1 s1 p1 mm1 rg1
  walk_open hp' w53 hwf hP.pc hm [hP.rax] [] as st1 hm1 hc1 hpc1
  · exfalso
    have hc := hc1.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply] at hc
    rw [show E.regs .rax = BitVec.allOnes 64 from hP.rax] at hc
    exact absurd hc (by decide)
  have hso : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
    (hm1.sameOutside_within hwf w53_w1).mono fun q ⟨p, hp1, _⟩ => absurd hp1 (by simp)
  refine .done _ ⟨hpc1, by reg_fast [] [], (reg_all hm1 k1 (by simp)).trans hP.rbx,
    (reg_all hm1 k1 (by simp)).trans hP.r14, (reg_all hm1 k1 (by simp)).trans hP.rbp,
    (reg_all hm1 k1 (by simp)).trans hP.r12, (reg_all hm1 k1 (by simp)).trans hP.r13,
    (reg_all hm1 k1 (by simp)).trans hP.r15, ?_, words_keep mF1.2 hP.words hso fun _ _ _ h => h,
    hm1.df.trans hP.df, ha, room_win g hP.room (hso.mono fun _ h => h.elim) (hm1.kept hwf), hP.pos⟩
  rw [reg_of hm1 s1]
  show E.load 1 16 8 = _
  rw [load_eq (r := 1) rfl yM (by decide), word_len, rL]

end

end X86.Pilot.STE
