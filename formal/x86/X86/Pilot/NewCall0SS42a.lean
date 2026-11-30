module

public import X86.Pilot.NewCall0XS42a
public import X86.Pilot.NewCall0SW42
public import X86.Pilot.NewCall0SKit
import all X86.Pilot.NewCall0XW42
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanSPHINCS slot's head (42 to `push_packed`), part 1

As `NewCall0XS42a` for a leanSPHINCS slot, `SB` in place of `XB`. The cuts between the walks: `Z123` (not a child's
slot), `Z492` (not a leanXMSS one), `Z495`, `Z499`, `Z501`. `h42S`: the head to 123, its index stored at frame 1176;
`h123S`: to the leanSPHINCS arm at 492 (`NewCall0XW42.w123`'s other leaf).
-/

namespace X86.Pilot.NewCall0SS42a

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.PushKit
  X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts
  X86.Pilot.NewCall0XComp X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit4
  X86.Pilot.NewCall0XW42 X86.Pilot.NewCall0XS42a X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts
  X86.Pilot.NewCall0SKit

theorem w123s_ok : (w123.S0.reg .rcx == some (.bin .sub .W64 (.reg .rsi) (.bin .add .W64 (.load 1 0 8) (.reg .rdx))) &&
    w123.S0.reg .rsp == some (.ptr 0 16) && w123.S0.mem == []) = true := by
  decide +kernel

@[expose] public section

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **At 123** on a leanSPHINCS slot: RSI `i`, RDX `nC`, RCX the leanXMSS count's address. -/
structure Z123 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 123)
  sb : SB m i d0 st
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 i
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (nC m)
  rcx : st.data.regs.get64 .rcx = cw m 48

/-- **At 492**: RCX the slot's place among the leanSPHINCS slots. -/
structure Z492 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 492)
  sb : SB m i d0 st
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (sI m i)

/-- **At 495**: RAX the leanSPHINCS raw order's header. -/
structure Z495 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 495)
  sb : SB m i d0 st
  rax : st.data.regs.get64 .rax = roS m
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (sI m i)

/-- **At 499**: RAX that order's block, R13 896. -/
structure Z499 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 499)
  sb : SB m i d0 st
  rax : st.data.regs.get64 .rax = ptrAt m.dmem (roS m)
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (sI m i)
  r13 : st.data.regs.get64 .r13 = SP m + BitVec.ofNat 64 896

/-- **At 501**: RAX the signature's index, RCX the signatures' header. -/
structure Z501 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 501)
  sb : SB m i d0 st
  rax : st.data.regs.get64 .rax = sJ m i
  rcx : st.data.regs.get64 .rcx = rsV m
  r13 : st.data.regs.get64 .r13 = SP m + BitVec.ofNat 64 896

/-- **The head to 123**: the slot not a child's, its index stored at frame 1176. -/
theorem h42S {k : Nat} (hp : Placed code k) (hpre : Pre m) (hx : PX m) (hi : nC m + nX m ≤ i)
    {st : MachineState} (hH : AtH k m i st) : Eventually (stepX) (Z123 k m i st.data.dmem) st := by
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
  have hil : i < 2 ^ 64 := by
    have := hH.hi
    have h2 : (m.regs.get64 .rdx).toNat < 2 ^ 64 := (m.regs.get64 .rdx).isLt
    unfold eOf at *
    omega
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
    refine .done _ ⟨hpc1, ⟨⟨hi, hH.hi⟩, (reg_of hm1 sp).trans (eval_ptr rfl 16),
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
      hm1.kept hwf, fun q _ => by rw [live_walk hpre hf (by decide)], hkm, hH.frame⟩,
      (reg_all hm1 kp (q := .rsi) (by simp)).trans hH.rsi, (reg_of hm1 dx).trans hnc,
      (reg_of hm1 cx).trans ((hld 1136 (by decide)).trans c.c1136)⟩
    · obtain ⟨e, -⟩ := svWs_off hpre p hp j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      dsimp only at h1 h2
      omega
    · refine (hm1.word hwf (r := 0) (o := 1176) (sz := 3392) (by rw [rg]; rfl) rfl (by omega)).trans ?_
      rw [m1176]
      exact hH.rsi
  · exfalso
    simp only [CondsOk, AllOf, SBool.eval, and_true] at hc1
    change (!(CmpOp.apply .ult .W64 (st.data.regs.get64 .rsi) (E.load 1 0 8))) = false at hc1
    rw [hH.rsi, hnc, ult_ofNat hil hncl] at hc1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hc1
    omega

/-- **123 to 492**: not a leanXMSS slot. -/
theorem h123S {k : Nat} (hp : Placed code k) (hpre : Pre m) (hx : PX m) (hi : nC m + nX m ≤ i)
    {st : MachineState} (hY : Z123 k m i d0 st) : Eventually (stepX) (Z492 k m i d0) st := by
  have hB := hY.sb
  have hkm : Kept m.dmem st.data.dmem := hB.k0.trans hB.kp
  have h0 : M0 m i d0 := ⟨hB.rng.2, hB.m0⟩
  have hro := hx.c48R
  have hcx := hx.nCX
  let E := Env.ofMachine st.data [(R m, 3392), (cw m 48, 8)] (fun _ => 0) 0
  have hwf : E.WF := env_ro hpre hkm hro _ _
  have hm : Match E (J 8 (.reg .rcx)) st.data := match_J hpre hB.rsp hY.rcx
  have hnx : E.load 1 0 8 = BitVec.ofNat 64 (nX m) := by
    rw [load_eq (r := 1) rfl (hro.1.of_kept hkm) (by decide), ro_word hpre hro hB.fr h0 (o := 0) (by decide), add0]
    exact toN _
  have hil : i < 2 ^ 64 := by
    have := hB.rng.2
    have h2 : (m.regs.get64 .rdx).toNat < 2 ^ 64 := (m.regs.get64 .rdx).isLt
    unfold eOf at *
    omega
  have hsum : BinOp.apply .add .W64 (E.load 1 0 8) (st.data.regs.get64 .rdx) = BitVec.ofNat 64 (nX m + nC m) := by
    rw [hnx, hY.rdx, addN]
  ok_split w123s_ok with cx sp mem
  walk_open hp w123 hwf hY.pc hm [] [] as st1 hm1 hc1 hpc1
  · have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem
    refine .done _ ⟨hpc1, sb_dmem hB he hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 16)), (reg_of hm1 cx).trans ?_⟩
    show BinOp.apply .sub .W64 (st.data.regs.get64 .rsi)
      (BinOp.apply .add .W64 (E.load 1 0 8) (st.data.regs.get64 .rdx)) = _
    rw [hsum, hY.rsi, subN (by omega)]
    unfold sI
    congr 1
    omega
  · exfalso
    simp only [CondsOk, AllOf, SBool.eval, and_true] at hc1
    change (!(CmpOp.apply .ult .W64 (st.data.regs.get64 .rsi)
      (BinOp.apply .add .W64 (E.load 1 0 8) (st.data.regs.get64 .rdx)))) = false at hc1
    rw [hY.rsi, hsum, ult_ofNat hil (by omega)] at hc1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hc1
    omega

end

end X86.Pilot.NewCall0SS42a
