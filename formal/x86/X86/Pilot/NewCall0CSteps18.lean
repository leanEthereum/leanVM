module

public import X86.Pilot.NewCall0CSteps17
public import X86.Pilot.NewCall0CRs
import all X86.Pilot.NewCall0CW1661
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the bus's layers, a layer's sumcheck (1667)

`s1667`: the challenges' vector empty (frame 592), `replay_sumcheck((4 >> parity) + 1, point.len, Some(&mut x))`.
-/

namespace X86.Pilot.NewCall0CSteps18

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1661 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CSteps12
  X86.Pilot.NewCall0CSteps17

@[expose] public section

/-- The sumcheck's count as the binary computes it: `(4 >> (l & 1)) + 1`. -/
theorem cnt_eq (l : Nat) : BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 4) (BitVec.ofNat 64 (l % 2)))
    (BitVec.ofNat 64 1) = BitVec.ofNat 64 (2 ^ stp l + 1) := by
  rcases stp_cases l with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide

variable [AllocModel] [XHost]

/-- **Back from `sample`** (1667 to 1678): `replay_sumcheck` with the challenges' vector. -/
theorem s1667 {k : Nat} (hp : Placed code k)
    (hrs : Spec (Labels.label X86.Code.F.Transcript_replay_sumcheck.sym) ReplaySc.PreImg ReplaySc.Post) :
    S1667 k := by
  intro m hpre hc i d0 t st h0 hX
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1678)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1667c st.data := mT hpre hX.cb hX.r15 _
  have hmR := (mapR hpre hX.cb.cf.kept).1
  obtain ⟨g0, -, g2, g3, -, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨l, pt, x, hly, h14, h80, hT, hV⟩ := hX.ly
  have hpl : pt.length ≤ 128 := by
    obtain ⟨_, _, _, htl, hpl, _⟩ := hly
    have := hX.dp
    omega
  ok_split w1667c_ok with kp0 ax0 cx0 dx0 si0 di0 r150 sp0 ra0 rg0 w592 w600 w608 ww0
  walk_open hp w1667c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 := frR hm1 hwf ww0 (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  have hlv1 := fw_lv hpre (lim := [(0, 8, 16), (0, 592, 616)]) (by decide) hf1
  have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp0 (q := .rbx) (by simp)
  have h12 : st1.data.regs.get64 .r12 = st.data.regs.get64 .r12 := reg_all hm1 kp0 (q := .r12) (by simp)
  have hs1 := hX.hs.keepF hpre hX.cb (lim := [(0, 8, 16), (0, 592, 616)]) (by decide) hf1 hk1 hlv1 hbx h12
  have hT1 := hT.keep hpre hf1 fun q hq =>
    .inl (by have := limL_in (lim := [(0, 8, 16), (0, 592, 616)]) (by decide) hq; omega)
  have hV1 : VF m d0 480 pt st1 := hV.keep hpre (by decide) hf1 (fun q hq => by
    have := inLim_two (m := m) hq
    exact ⟨by omega, by omega, fun h0 hi => fresh_Z hpre hX.cb (hV.blk h0).fresh hi ⟨by omega, by omega⟩⟩) hk1
    (fun q _ => congrFun hlv1 q) hbx
  have hr0 : w1667c.S0.regions[0]? = some 3392 := by rw [rg0]; rfl
  have hlen : word st.data.dmem (R m + BitVec.ofNat 64 496) = BitVec.ofNat 64 pt.length := by
    have e := hV.len
    unfold PushKit.lenAt vA at e
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at e
    apply BitVec.eq_of_toNat_eq
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine rs_call hrs hpre hc h0 hX.cb (lim := [(0, 8, 16), (0, 592, 616)]) (by decide) hf1 hk1 hm1.df hs1 hT1 hV1
    ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) ((reg_of hm1 di0).trans (eval_ptr rfl 1232))
    (c := 2 ^ stp l + 1) ((reg_of hm1 si0).trans (by
      show BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 4) (st.data.regs.get64 .r14))
        (BitVec.ofNat 64 1) = _
      rw [h14, cnt_eq])) (Nat.le_add_left 1 _) (by rcases stp_cases l with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> decide)
    (n := pt.length) ((reg_of hm1 dx0).trans ((load_eq (r := 0) rfl hmR (by decide)).trans hlen)) (by omega)
    ((reg_of hm1 cx0).trans (eval_ptr rfl 592))
    (by rw [Sym.Match.word hm1 hwf hr0 rfl (by decide), w592]; rfl)
    (by rw [Sym.Match.word hm1 hwf hr0 rfl (by decide), w608]; rfl) hpc1
    fun st2 hpc2 hB2 hcs hw hHL hV2 hVA hok her => .done _ ⟨hpc2, hB2, hX.lt,
      (hcs .r15 rfl).trans ((reg_of hm1 r150).trans (eval_ptr rfl 1232)),
      ⟨l, pt, x, hly, (hcs .r14 rfl).trans ((reg_all hm1 kp0 (q := .r14) (by simp)).trans h14), ?_, hV2, hVA,
        fun r h => hok r h, fun h => her h⟩, hX.y4, hX.dp, hHL⟩
  unfold vA at h80 ⊢
  rw [hw 80 (by decide) (by decide) (by decide), ← h80]
  exact keepW hf1 (by rw [r_off hpre (by omega)]; omega) fun q hq => by
    have := inLim_two (m := m) hq
    rw [r_off hpre (by omega)]
    omega

end

end X86.Pilot.NewCall0CSteps18
