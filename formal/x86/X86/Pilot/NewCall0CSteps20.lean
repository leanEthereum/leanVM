module

public import X86.Pilot.NewCall0CSteps19
import all X86.Pilot.NewCall0CW1661
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the bus's layers, a sample (1694)

`LyIn.keepK`: the samples' loop facts through `StkOk` writes missing frame 56, 80 and 104. `s1694`: `sample`.
-/

namespace X86.Pilot.NewCall0CSteps20

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1661 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CSteps12
  X86.Pilot.NewCall0CSteps17

@[expose] public section

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

omit [XHost] in
/-- **The samples' loop facts through `StkOk` writes** missing frame 56, 80 and 104. -/
theorem _root_.X86.Pilot.NewCall0CCuts.LyIn.keepK (hpre : Pre m) {t s l : Nat} {pt : List E} {x : WS}
    {r : List E × WS} {y : WS} {st st' : MachineState} (hB : CB m i d0 st) (h : LyIn m i d0 t s l pt x r y st)
    {Y : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem Y)
    (hY : ∀ q, Y q → StkOk m q ∧ ¬((R m).toNat + 56 ≤ q.toNat ∧ q.toNat < (R m).toNat + 64) ∧
      ¬((R m).toNat + 80 ≤ q.toNat ∧ q.toNat < (R m).toNat + 88) ∧
      ¬((R m).toNat + 104 ≤ q.toNat ∧ q.toNat < (R m).toNat + 112))
    (hk : Kept st.data.dmem st'.data.dmem) (hlv : live st'.data.dmem = live st.data.dmem)
    (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx) : LyIn m i d0 t s l pt x r y st' := by
  obtain ⟨g0, -, -, -, -, -, g6⟩ := geo hpre
  obtain ⟨h1, h2, h3, h4, h80, h56, h104, hV, hva⟩ := h
  have kw : ∀ o, (o = 56 ∨ o = 80 ∨ o = 104) → word st'.data.dmem (vA m o) = word st.data.dmem (vA m o) :=
    fun o ho => keepW hf (by unfold vA; rw [r_off hpre (by omega)]; omega) fun q hq => by
      have := hY q hq
      unfold vA
      rw [r_off hpre (by omega)]
      omega
  exact ⟨h1, h2, h3, h4, (kw 80 (by decide)).trans h80, (kw 56 (by decide)).trans h56,
    (kw 104 (by decide)).trans h104, hV.keepK hpre hB (by decide) hf (fun q hq => (hY q hq).1) hk hlv hbx,
    hva.keepK hpre hf fun q hq => (hY q hq).1⟩

/-- **A sample** (1694 to 1697). -/
theorem s1694 {k : Nat} (hp : Placed code k)
    (hsm : Spec (Labels.label X86.Code.F.Sample_2.sym) SpongeSample.PreImg SpongeSample.Post) : S1694 k := by
  intro m hpre hc i d0 ts st h0 hX
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1697)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1694c st.data := mS hpre hX.cb _
  obtain ⟨g0, -, g2, g3, -, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨l, pt, x, r, y, hin, h14, hbp, hV2, hT⟩ := hX.ly
  ok_split w1694c_ok with kp0 di0 sp0 ra0 rg0 ww0
  walk_open hp w1694c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 := frR hm1 hwf ww0 (r := 0) rfl (by decide)
  have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp0 (q := .rbx) (by simp)
  have h12 : st1.data.regs.get64 .r12 = st.data.regs.get64 .r12 := reg_all hm1 kp0 (q := .r12) (by simp)
  refine smp_call hsm hpre hc h0 hX.cb hT (lim := [(0, 8, 16)]) (by decide) hf1 (hm1.kept hwf)
    hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) ((reg_of hm1 di0).trans (eval_ptr rfl 1232)) hpc1
    fun st2 hpc2 hB2 hcs hf2 hf12 hk2 hlv2 hT2 hrr => .done _ ⟨hpc2, hB2, hX.lt,
      ⟨l, pt, x, r, y, hin.keepK hpre hX.cb hf2 (fun q hq => ⟨stk_skw hpre (by decide) hq, by
          rcases hq with hq | hq
          · have := inLim1 hq
            omega
          · unfold SkW at hq
            omega⟩) hk2 hlv2 ((hcs .rbx rfl).trans hbx),
        (hcs .r14 rfl).trans ((reg_all hm1 kp0 (q := .r14) (by simp)).trans h14),
        (hcs .rbp rfl).trans ((reg_all hm1 kp0 (q := .rbp) (by simp)).trans hbp),
        hV2.keepK hpre hX.cb (by decide) hf2 (fun q hq => stk_skw hpre (by decide) hq) hk2 hlv2
          ((hcs .rbx rfl).trans hbx), by rw [smps_snoc]; rw [smps_snd] at hT2; exact hT2, hrr⟩,
      hX.y4, hX.dp,
      hX.hs.keepK hpre hX.cb hf2 (fun q hq => stk_skw hpre (by decide) hq) hk2 hlv2 ((hcs .rbx rfl).trans hbx)
        ((hcs .r12 rfl).trans h12)⟩

end

end X86.Pilot.NewCall0CSteps20
