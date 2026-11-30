module

public import X86.Pilot.NewCall0XKit4
public import X86.Pilot.NewCall0XSteps1
public import X86.Pilot.NewCall0XW42

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's head (42 to 153), part 1

The head reads the closure's objects in place (`NewCall0XModel.RO`): `ro_word` (a word of one as at the entry),
`env_ro` (the frame and one of them, an environment). The cuts between the walks of `NewCall0XW42`: `Y123` to `Y140`,
each with `XB` from the head's memory. `h42`: the head to 123 (the slot not a child's, its index stored at frame
1176); `h123`: to 128 (not a leanSPHINCS one).
-/

namespace X86.Pilot.NewCall0XS42a

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.PushKit
  X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts
  X86.Pilot.NewCall0XComp X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit4
  X86.Pilot.NewCall0XSteps1
  X86.Pilot.NewCall0XW42

@[expose] public section

theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem add0 (x : BitVec 64) : x + BitVec.ofNat 64 0 = x := BitVec.add_zero x

variable [AllocModel] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **A byte of an object read in place**, as at the entry. -/
theorem ro_get (hpre : Pre m) {p : BitVec 64} {n : Nat} (hro : RO m p n) {d : DataMem} (hfr : Fr m d0 d)
    (h0 : M0 m i d0) {o : Nat} (ho : o < n) :
    d.get? (p + BitVec.ofNat 64 o) = m.dmem.get? (p + BitVec.ofNat 64 o) :=
  m_st hfr h0.2 (hro.1 o ho) (fun h => not_inRange_of_apart hro.2.2.2.2 hro.2.1 hpre.oNw ho (out_le h0.1 h))
    (fun h => not_inRange_of_apart hro.2.2.2.1 hro.2.1 base_nw ho h)
    (fun h => not_inRange_of_apart hro.2.2.1 hro.2.1 hpre.kNw ho h)

/-- **A word of an object read in place**, as at the entry. -/
theorem ro_word (hpre : Pre m) {p : BitVec 64} {n : Nat} (hro : RO m p n) {d : DataMem} (hfr : Fr m d0 d)
    (h0 : M0 m i d0) {o : Nat} (ho : o + 8 ≤ n) :
    word d (p + BitVec.ofNat 64 o) = word m.dmem (p + BitVec.ofNat 64 o) :=
  word_congr fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ro_get hpre hro hfr h0 (by omega)

/-- **The frame and an object read in place**: an environment. -/
theorem env_ro (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) {p : BitVec 64} {n : Nat} (hro : RO m p n)
    (vars : Nat → BitVec 64) (ret : BitVec 64) : (Env.ofMachine d [(R m, 3392), (p, n)] vars ret).WF := by
  obtain ⟨g0, -, g2, g3, -, -, -⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨hmR, hnR⟩ := mapR hpre hk
  have hZ := hro.2.2.1
  unfold Apart at hZ
  exact Env.wf_of ⟨⟨hmR, hnR⟩, ⟨hro.1.of_kept hk, hro.2.1⟩, trivial⟩
    (List.pairwise_pair.mpr (by unfold Apart; omega_only [hZ, g0, g2, g3, hK]))

/-- The walk's start from a cut: the frame, region 1 at `p`, aliased to `x`. -/
theorem match_J [Labels] (hpre : Pre m) {d : MachineData} (hsp : rspOf d = SP m) {p : BitVec 64} {n : Nat}
    {x : Sym} {vars : Nat → BitVec 64} {ret : BitVec 64}
    (hx : x.eval (Env.ofMachine d [(R m, 3392), (p, n)] vars ret) = p) :
    Match (Env.ofMachine d [(R m, 3392), (p, n)] vars ret) (J n x) d := by
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have h0' : Match (Env.ofMachine d [(R m, 3392), (p, n)] vars ret) (init [3392, n] [(.rsp, .ptr 0 16)]) d :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  refine (h0'.withAlias ?_).withAlign (r := 0) (k := 4)
    (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  rw [hx, Env.base_eq (b := p) (n := n) rfl, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]

variable [XHost]

/-- **At 123**: the slot not a child's; RAX `i - nC`, RDX `nC`, RCX the leanXMSS count's address. -/
structure Y123 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 123)
  xb : XB m i d0 st
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 i
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (i - nC m)
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (nC m)
  rcx : st.data.regs.get64 .rcx = cw m 48

/-- **At 128**: not a leanSPHINCS slot; RCX the raw order's cell. -/
structure Y128 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 128)
  xb : XB m i d0 st
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (i - nC m)
  rcx : st.data.regs.get64 .rcx = cw m 64

/-- **At 129**: RCX the raw order's header. -/
structure Y129 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 129)
  xb : XB m i d0 st
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (i - nC m)
  rcx : st.data.regs.get64 .rcx = roX m

/-- **At 132**: RCX the raw order's block. -/
structure Y132 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 132)
  xb : XB m i d0 st
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (i - nC m)
  rcx : st.data.regs.get64 .rcx = ptrAt m.dmem (roX m)

/-- **At 134**: RAX the signature's index, RCX the signatures' header. -/
structure Y134 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 134)
  xb : XB m i d0 st
  rax : st.data.regs.get64 .rax = xJ m i
  rcx : st.data.regs.get64 .rcx = rxV m

/-- **At 140**: RCX plus RAX the tuple, at frame 32. -/
structure Y140 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 140)
  xb : XB m i d0 st
  tup : st.data.regs.get64 .rcx + st.data.regs.get64 .rax = xT m i
  w16 : word st.data.dmem (SP m + BitVec.ofNat 64 16) = xT m i

/-- **The head to 123**: the slot not a child's, its index stored at frame 1176. -/
theorem h42 {k : Nat} (hp : Placed code k) (hpre : Pre m) (hx : PX m) (hi : nC m ≤ i ∧ i < nC m + nX m)
    {st : MachineState} (hH : AtH k m i st) : Eventually (stepX) (Y123 k m i st.data.dmem) st := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hkm : Kept m.dmem st.data.dmem := hH.cf.kept
  have h0 : M0 m i st.data.dmem := ⟨hH.hi, hH.frame⟩
  have hro := hx.c0R
  have hcx := hx.nCX
  let E := Env.ofMachine st.data [(R m, 3392), (cw m 0, 8)] (fun _ => 0) 0
  have hwf : E.WF := env_ro hpre hkm hro _ _
  obtain ⟨hmR, -⟩ := mapR hpre hkm
  have hld : ∀ o, o + 8 ≤ 3392 → E.load 0 o 8 = fwd m st.data.dmem o := fun o ho => load_eq (r := 0) rfl hmR ho
  have hm : Match E (J 8 (.load 0 1160 8)) st.data :=
    match_J hpre hH.rsp ((hld 1160 (by decide)).trans hH.cst.c1160)
  have hnc : E.load 1 0 8 = BitVec.ofNat 64 (nC m) := by
    rw [load_eq (r := 1) rfl (hro.1.of_kept hkm) (by decide), ro_word hpre hro (SameOutside.refl _ _) h0 (o := 0)
      (by decide), add0]
    exact toN _
  have hncl : nC m < 2 ^ 64 := (word m.dmem (cw m 0)).isLt
  ok_split w42_ok with ax cx dx kp sp m1176 ww rg
  walk_open hp w42 hwf hH.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hf := frR hm1 hwf ww (r := 0) rfl (by decide)
    have kw : ∀ o, o + 8 ≤ 1176 → fwd m st1.data.dmem o = fwd m st.data.dmem o := fun o ho =>
      keepW hf (by rw [r_off hpre (by omega)]; omega_only [g0, g6, ho]) fun q ⟨p, hp, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        dsimp only at h1 h2
        rw [r_off hpre (by omega)]
        omega
    have c := hH.cst
    refine .done _ ⟨hpc1, ⟨hi, (reg_of hm1 sp).trans (eval_ptr rfl 16),
      hH.cf.keep hf (fun p hp j hj ⟨q, hq, h1, h2⟩ => ?_) hm1.df (hm1.kept hwf),
      ⟨(kw 832 (by decide)).trans c.c832, (kw 1072 (by decide)).trans c.c1072,
        (kw 1080 (by decide)).trans c.c1080, (kw 1088 (by decide)).trans c.c1088,
        (kw 1096 (by decide)).trans c.c1096, (kw 1104 (by decide)).trans c.c1104,
        (kw 1112 (by decide)).trans c.c1112, (kw 1120 (by decide)).trans c.c1120,
        (kw 1128 (by decide)).trans c.c1128, (kw 1136 (by decide)).trans c.c1136,
        (kw 1144 (by decide)).trans c.c1144, (kw 1152 (by decide)).trans c.c1152,
        (kw 1160 (by decide)).trans c.c1160, (kw 1168 (by decide)).trans c.c1168⟩, ?_,
      hf.mono fun q ⟨p, hp, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        dsimp only at h1 h2
        exact .inl (r_in_Z hpre (by omega_only [h1]) (by omega_only [h2])),
      hm1.kept hwf, fun q _ => by rw [live_walk hpre hf (by decide)], hkm⟩,
      (reg_all hm1 kp (q := .rsi) (by simp)).trans hH.rsi, (reg_of hm1 ax).trans ?_, (reg_of hm1 dx).trans hnc,
      (reg_of hm1 cx).trans ((hld 1136 (by decide)).trans c.c1136)⟩
    · obtain ⟨e, -⟩ := svWs_off hpre p hp j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      dsimp only at h1 h2
      omega
    · refine (hm1.word hwf (r := 0) (o := 1176) (sz := 3392) (by rw [rg]; rfl) rfl (by omega)).trans ?_
      rw [m1176]
      exact hH.rsi
    · show BinOp.apply .sub .W64 (st.data.regs.get64 .rsi) (E.load 1 0 8) = _
      rw [hH.rsi, hnc, subN hi.1]
  · exfalso
    simp only [CondsOk, AllOf, SBool.eval, and_true] at hc1
    change (!(CmpOp.apply .ult .W64 (st.data.regs.get64 .rsi) (E.load 1 0 8))) = false at hc1
    rw [hH.rsi, hnc, ult_ofNat (by omega) hncl] at hc1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hc1
    omega

/-- **123 to 128**: not a leanSPHINCS slot; the raw order's cell to RCX. -/
theorem h123 {k : Nat} (hp : Placed code k) (hpre : Pre m) (hx : PX m) (hi : nC m ≤ i ∧ i < nC m + nX m)
    (h0 : M0 m i d0) {st : MachineState} (hY : Y123 k m i d0 st) : Eventually (stepX) (Y128 k m i d0) st := by
  have hB := hY.xb
  have hkm : Kept m.dmem st.data.dmem := hB.k0.trans hB.kp
  have hro := hx.c48R
  have hcx := hx.nCX
  let E := Env.ofMachine st.data [(R m, 3392), (cw m 48, 8)] (fun _ => 0) 0
  have hwf : E.WF := env_ro hpre hkm hro _ _
  obtain ⟨hmR, -⟩ := mapR hpre hkm
  have hm : Match E (J 8 (.reg .rcx)) st.data := match_J hpre hB.rsp hY.rcx
  have hnx : E.load 1 0 8 = BitVec.ofNat 64 (nX m) := by
    rw [load_eq (r := 1) rfl (hro.1.of_kept hkm) (by decide), ro_word hpre hro hB.fr h0 (o := 0) (by decide), add0]
    exact toN _
  ok_split w123_ok with cx dx kp sp mem
  walk_open hp w123 hwf hY.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    simp only [CondsOk, AllOf, SBool.eval, and_true] at hc1
    change (!(CmpOp.apply .ult .W64 (st.data.regs.get64 .rsi)
      (BinOp.apply .add .W64 (E.load 1 0 8) (st.data.regs.get64 .rdx)))) = true at hc1
    rw [hY.rsi, hnx, hY.rdx, addN, ult_ofNat (by omega) (by omega)] at hc1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc1
    omega
  · have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem
    exact .done _ ⟨hpc1, xb_dmem hB he hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 16)),
      (reg_all hm1 kp (q := .rax) (by simp)).trans hY.rax,
      (reg_of hm1 cx).trans ((load_eq (r := 0) rfl hmR (by decide)).trans hB.cst.c832)⟩

end

end X86.Pilot.NewCall0XS42a
