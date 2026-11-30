module

public import X86.Pilot.NewCall0CSteps16
public import X86.Pilot.NewCall0CSm
import all X86.Pilot.NewCall0CW1661
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the bus's layers, a layer's head (1661)

`s1661`: the layer to frame 80, its parity to R14, `sample`. `mS`, `mT`: the loop's walks' start states matched
(the frame, and R15 the transcript).
-/

namespace X86.Pilot.NewCall0CSteps17

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1661 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CSteps12

@[expose] public section

theorem and1 (x : BitVec 64) : BinOp.apply .and .W32 x (BitVec.ofNat 64 1) = BitVec.ofNat 64 (x.toNat % 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits,
    Nat.reducePow, Nat.reduceMod]
  rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

variable [AllocModel] [XHost]

/-- The loop's start state: the frame. -/
theorem mS {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem} {st : MachineState} (hB : CB m i d0 st)
    (ret : BitVec 64) :
    Match (Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) ret)
      ((init [3392] [(.rsp, .ptr 0 16)]).withAlign 0 4) st.data := by
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  have h0 : Match (Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) ret) (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])

/-- The loop's start state: the frame, R15 the transcript. -/
theorem mT {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem} {st : MachineState} (hB : CB m i d0 st)
    (h15 : st.data.regs.get64 .r15 = R m + BitVec.ofNat 64 1232) (ret : BitVec 64) :
    Match (Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) ret)
      ((init [3392] [(.r15, .ptr 0 1232), (.rsp, .ptr 0 16)]).withAlign 0 4) st.data := by
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  have h0 : Match (Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) ret)
      (init [3392] [(.r15, .ptr 0 1232), (.rsp, .ptr 0 16)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h15.trans (eval_ptr rfl 1232).symm, hB.rsp.trans (eval_ptr rfl 16).symm,
      trivial⟩ trivial trivial trivial
  exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])

/-- **A layer's head** (1661 to 1667): the layer to frame 80, its parity to R14, `sample`. -/
theorem s1661 {k : Nat} (hp : Placed code k)
    (hsm : Spec (Labels.label X86.Code.F.Sample_2.sym) SpongeSample.PreImg SpongeSample.Post) : S1661 k := by
  intro m hpre hc i d0 t st h0 hX
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1667)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1661c st.data := mS hpre hX.cb _
  obtain ⟨g0, -, -, -, -, -, g6⟩ := geo hpre
  obtain ⟨l, pt, x, hly, h14, hT, hV⟩ := hX.ly
  have hl64 : l < 2 ^ 64 := by
    obtain ⟨_, _, _, htl, _⟩ := hly
    have := hX.dp
    omega
  ok_split w1661c_ok with kp0 di0 r150 r140 sp0 ra0 rg0 w800 ww0
  walk_open hp w1661c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 := frR hm1 hwf ww0 (r := 0) rfl (by decide)
  have hr0 : w1661c.S0.regions[0]? = some 3392 := by rw [rg0]; rfl
  have h80 : word st1.data.dmem (R m + BitVec.ofNat 64 80) = BitVec.ofNat 64 l := by
    rw [Sym.Match.word hm1 hwf hr0 rfl (by decide), w800]
    exact h14
  have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp0 (q := .rbx) (by simp)
  have h12 : st1.data.regs.get64 .r12 = st.data.regs.get64 .r12 := reg_all hm1 kp0 (q := .r12) (by simp)
  refine smp_call hsm hpre hc h0 hX.cb hT (lim := [(0, 8, 16), (0, 80, 88)]) (by decide) hf1 (hm1.kept hwf)
    hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) ((reg_of hm1 di0).trans (eval_ptr rfl 1232)) hpc1
    fun st2 hpc2 hB2 hcs hf2 hf12 hk2 hlv2 hT2 _ => .done _ ⟨hpc2, hB2, hX.lt,
      (hcs .r15 rfl).trans ((reg_of hm1 r150).trans (eval_ptr rfl 1232)),
      ⟨l, pt, x, hly, ?_, ?_, hT2, hV.keepK hpre hX.cb (by decide) hf2 (fun q hq => stk_skw hpre (by decide) hq) hk2
        hlv2 ((hcs .rbx rfl).trans hbx)⟩, hX.y4, hX.dp,
      hX.hs.keepK hpre hX.cb hf2 (fun q hq => stk_skw hpre (by decide) hq) hk2 hlv2 ((hcs .rbx rfl).trans hbx)
        ((hcs .r12 rfl).trans h12)⟩
  · refine (hcs .r14 rfl).trans ((reg_of hm1 r140).trans ?_)
    show BinOp.apply .and .W32 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1) = _
    rw [and1, h14, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]
  · unfold vA
    rw [← h80]
    exact keepW hf12 (by rw [r_off hpre (by omega)]; omega) fun q hq => by
      rw [r_off hpre (by omega)]
      unfold SkW at hq
      omega

end

end X86.Pilot.NewCall0CSteps17
