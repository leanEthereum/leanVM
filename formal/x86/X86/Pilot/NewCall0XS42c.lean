module

public import X86.Pilot.NewCall0XS42b
public import X86.Pilot.NewCall0XKit11
public import X86.Pilot.BitsBaseKit

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's head (42 to 153), part 3

`h134`: the signatures' length checked (the panic refuted, `PX.jLt`), the tuple's address at frame 32. `h140`: the
tuple's leaf index (a `u32`, `idxN`) at frame 40, the index and windows vectors empty, to the index loop. `s42`: the
head to the index loop.
-/

namespace X86.Pilot.NewCall0XS42c

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.PushKit
  X86.Pilot.ADCallees X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel
  X86.Pilot.NewCall0XCuts
  X86.Pilot.NewCall0XComp X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit4
  X86.Pilot.NewCall0XKit11 X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0XW42 X86.Pilot.NewCall0XS42a
  X86.Pilot.NewCall0XS42b

@[expose] public section

theorem mul2468 (x : BitVec 64) :
    BinOp.apply .mul .W64 x (BitVec.ofNat 64 2468) = BitVec.ofNat 64 (2468 * x.toNat) := by
  have h := mulN x.toNat 2468
  rw [← toN] at h
  rw [h, Nat.mul_comm]

variable [AllocModel] {d0 : DataMem}

omit [AllocModel] in
/-- An empty vector. -/
theorem vat_empty [AllocModel] {d : DataMem} {v : BitVec 64} (hc : capAt d v = 0) (hl : lenAt d v = 0) :
    VAt d0 d v [] :=
  ⟨⟨Nat.le_of_eq (hl.trans hc.symm), by rw [hc]; decide, fun h => absurd hc h⟩, by simp [vecV, elV, hl],
    fun h => absurd hc h⟩

variable [XHost] {m : MachineData} {i : Nat}

/-- **134 to 140**: the signatures' length checked, the tuple's address at frame 32. -/
theorem h134 {k : Nat} (hp : Placed code k) (hpre : Pre m) (hx : PX m) (hi : nC m ≤ i ∧ i < nC m + nX m)
    (h0 : M0 m i d0) {st : MachineState} (hY : Y134 k m i d0 st) : Eventually (stepX) (Y140 k m i d0) st := by
  have hB := hY.xb
  have hkm : Kept m.dmem st.data.dmem := hB.k0.trans hB.kp
  have hro := hx.rxR
  have hj := hx.jLt i hi.1 hi.2
  let E := Env.ofMachine st.data [(R m, 3392), (rxV m, 24)] (fun _ => 0) 0
  have hwf : E.WF := env_ro hpre hkm hro _ _
  have hm : Match E (J 24 (.reg .rcx)) st.data := match_J hpre hB.rsp hY.rcx
  have hw : ∀ o, o + 8 ≤ 24 → E.load 1 o 8 = word m.dmem (rxV m + BitVec.ofNat 64 o) := fun o ho => by
    rw [load_eq (r := 1) rfl (hro.1.of_kept hkm) ho, ro_word hpre hro hB.fr h0 ho]
  have hlen : E.load 1 16 8 = BitVec.ofNat 64 (lenAt m.dmem (rxV m)) := (hw 16 (by decide)).trans (toN _)
  have hll : lenAt m.dmem (rxV m) < 2 ^ 64 := BitVec.isLt _
  have hxt : BinOp.apply .add .W64 (E.load 1 8 8) (BinOp.apply .mul .W64 (st.data.regs.get64 .rax)
      (BitVec.ofNat 64 2468)) = xT m i := by
    rw [hw 8 (by decide), hY.rax, mul2468]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  ok_split w134_ok with ax cx kp sp m32 ww rg
  walk_open hp w134 hwf hY.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    simp only [CondsOk, AllOf, SBool.eval, and_true] at hc1
    change (!(CmpOp.apply .ult .W64 (st.data.regs.get64 .rax) (E.load 1 16 8))) = true at hc1
    rw [hY.rax, hlen, toN (xJ m i), ult_ofNat (BitVec.isLt _) hll] at hc1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc1
    omega
  · refine .done _ ⟨hpc1, xb_walk hpre hB hm1 hwf ww rfl (by decide) ((reg_of hm1 sp).trans (eval_ptr rfl 16)),
      ?_, ?_⟩
    · rw [reg_of hm1 cx, reg_of hm1 ax]
      show E.load 1 8 8 + BinOp.apply .mul .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 2468) = _
      rw [← hxt]
      simp only [BinOp.apply, low_W64, ext_W64]
    · rw [sp_r]
      refine (hm1.word hwf (r := 0) (o := 16 + 16) (sz := 3392) (by rw [rg]; rfl) rfl (by omega)).trans ?_
      rw [m32]
      exact hxt

/-- **140 to 153**: the leaf index at frame 40, the two vectors empty, the loop's registers. -/
theorem h140 {k : Nat} (hp : Placed code k) (hpre : Pre m) (hx : PX m) (hi : nC m ≤ i ∧ i < nC m + nX m)
    (h0 : M0 m i d0) {st : MachineState} (hY : Y140 k m i d0 st) : Eventually (stepX) (X153 k m i d0 0) st := by
  have hB := hY.xb
  have hkm : Kept m.dmem st.data.dmem := hB.k0.trans hB.kp
  have hro : RO m (xT m i) 2468 := hx.tM i hi.1 hi.2
  let E := Env.ofMachine st.data [(R m, 3392), (xT m i, 2468)] (fun _ => 0) 0
  have hwf : E.WF := env_ro hpre hkm hro _ _
  have hm : Match E (J 2468 (.bin .add .W64 (.reg .rcx) (.reg .rax))) st.data := by
    refine match_J hpre hB.rsp ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (st.data.regs.get64 .rax) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    exact hY.tup
  have hidx : E.load 1 2464 4 = BitVec.ofNat 64 (idxN m.dmem (xT m i)) := by
    rw [load_eqN (r := 1) rfl (hro.1.of_kept hkm) (by decide), wordN_congr (d := m.dmem) fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ro_get hpre hro hB.fr h0 (by omega)]
    have hm4 : Mapped m.dmem (xT m i + BitVec.ofNat 64 2464) 4 := fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hro.1 _ (by omega)
    unfold idxN
    rw [Nat.mod_eq_of_lt (BitsBase.wordN4_lt hm4)]
    exact toN _
  obtain ⟨g0, -, -, -, -, -, g6⟩ := geo hpre
  ok_split w140_ok with bp r12 r13 r14 r15 sp m40 m840 m848 m856 m864 m872 m880 ww rg
  walk_open hp w140 hwf hY.pc hm [] [] as st1 hm1 hc1 hpc1
  have hB1 := xb_walk hpre hB hm1 hwf ww rfl (by decide) ((reg_of hm1 sp).trans (eval_ptr rfl 16))
  have hwd : ∀ o, o + 8 ≤ 3376 →
      word st1.data.dmem (SP m + BitVec.ofNat 64 o) = (loadSym w140.S0.mem 0 (16 + o) 8).eval E := fun o ho => by
    rw [sp_r]
    exact hm1.word hwf (r := 0) (o := 16 + o) (sz := 3392) (by rw [rg]; rfl) rfl (by omega)
  have hf := frR hm1 hwf ww (r := 0) rfl (by decide)
  have e16 : (SP m + BitVec.ofNat 64 16).toNat = (R m).toNat + 32 := by rw [sp_r]; exact r_off hpre (by decide)
  have h16 : word st1.data.dmem (SP m + BitVec.ofNat 64 16) = xT m i := by
    refine (keepW hf (by rw [e16]; omega_only [g0, g6]) fun p ⟨q, hq, h1, h2⟩ => ?_).trans hY.w16
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [e16]
    rcases hq with rfl | rfl <;> (dsimp only at h1 h2; omega)
  have hc848 : capAt st1.data.dmem (SP m + BitVec.ofNat 64 848) = 0 := by
    unfold capAt; rw [hwd 848 (by decide), m864]; rfl
  have hl848 : lenAt st1.data.dmem (SP m + BitVec.ofNat 64 848) = 0 := by
    unfold lenAt; rw [BitVec.add_assoc, ← BitVec.ofNat_add, hwd (848 + 16) (by decide), m880]; rfl
  have hc824 : capAt st1.data.dmem (SP m + BitVec.ofNat 64 824) = 0 := by
    unfold capAt; rw [hwd 824 (by decide), m840]; rfl
  have hl824 : lenAt st1.data.dmem (SP m + BitVec.ofNat 64 824) = 0 := by
    unfold lenAt; rw [BitVec.add_assoc, ← BitVec.ofNat_add, hwd (824 + 16) (by decide), m856]; rfl
  refine .done _ ⟨hpc1, hB1, by decide, fun p hp => ?_, reg_of hm1 r12,
    (reg_of hm1 r13).trans (by rw [hwd 848 (by decide), m864]),
    (reg_of hm1 r14).trans (by rw [hwd 856 (by decide), m872]), reg_of hm1 r15, (reg_of hm1 bp).trans hidx,
    by rw [List.take_zero]; exact vat_empty hc848 hl848, by rw [List.take_zero]; exact vat_empty hc824 hl824,
    ⟨by rw [hc848]; decide, by rw [hc824]; decide⟩, fun h _ => absurd hc848 h⟩
  simp only [tbT, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact h16
  · exact (hwd 24 (by decide)).trans (by rw [m40]; exact hidx)

/-- **To the index loop** (42 to 153). -/
theorem s42 {k : Nat} (hp : Placed code k) : S42 k := by
  intro m hpre hx i st hi hH
  have h0 : M0 m i st.data.dmem := ⟨hH.hi, hH.frame⟩
  exact (h42 hp hpre hx hi hH).bind fun _ h1 => (h123 hp hpre hx hi h0 h1).bind fun _ h2 =>
    (h128 hp hpre hx h0 h2).bind fun _ h3 => (h129 hp hpre hx hi h0 h3).bind fun _ h4 =>
    (h132 hp hpre hx hi h0 h4).bind fun _ h5 => (h134 hp hpre hx hi h0 h5).bind fun _ h6 =>
    h140 hp hpre hx hi h0 h6
end

end X86.Pilot.NewCall0XS42c
